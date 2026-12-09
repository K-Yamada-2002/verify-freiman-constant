// Search or verify V2 adoption tables by uniform overlap of child intervals.
#include "interval.hpp"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;

const string usage =
    "Usage: kernel input.dat output.json [adopted.alive.bin | --round-limit N]\n";

// The tag fixes the unit of every numerator; reject a different precision.
// Example: a D56 build reads 72057594037927936 as 1, not as 256.
const char* const input_format = MARKOV_INTERIOR_DYADIC_BITS == 48
    ? "FREIMAN_DYADIC_GRAPH_V2" : "FREIMAN_DYADIC_GRAPH_V2_D56";

struct Arguments {
    string input_path;
    string output_path;
    string alive_path;
    bool verification_only = false;
    int round_limit = 0;
};

struct Header {
    int state_count;
    int extension_count;
    int low;
    int high;
    int type_count;
    int pair_count;
    size_t bin_count;
    size_t row_count;
};

struct Row {
    int left_state_id;
    int right_state_id;
    int bin;
    int type_id;
};

struct ExtensionPair {
    int left_extension_id;
    int right_extension_id;
    int flag;
};

struct Transition {
    int child_id = -1;  // -1 means this extension is illegal.
    int tail_flag = 0;
    int constant_tag = 0;
    Interval scale;
    int lower_endpoint_id = -1;
    int upper_endpoint_id = -1;
};

struct StateData {
    Interval width;  // Full width divided by the derivative at the reference.
    int parity;
    Interval r_bounds;
    int anchor_id;
    vector<Interval> endpoints;  // Parent-tail coordinates, indexed by local ID.
    vector<Transition> transitions;  // Indexed by extension ID, including ''.
    vector<vector<Interval>> tail_differences;  // Prepared once for repeated comparisons.
};

struct InputData {
    Header header;
    vector<Interval> bands;
    vector<ExtensionPair> pairs;
    vector<Interval> ratio_cuts;
    vector<StateData> states;
};

struct ActiveChild {
    int left_extension_id;
    int right_extension_id;
    int left_state_id;
    int right_state_id;
    int first_bin;  // Inclusive labels, not zero-based bin indices.
    int last_bin;
    int type_id;
};

struct ChildInterval {
    int left_extension_id;
    int right_extension_id;
    Interval band;  // Exact relative coordinates inside this child's full interval.
};

struct Endpoint {
    int left_extension_id;
    int right_extension_id;
    int64_t position;  // t=position/D in lower_child + t*(upper_child-lower_child).
    // For example, {0,0,D/4} is the parent's quarter point; {0,0,0} is its left end.
};

struct EndpointTerm {
    int endpoint_id;
    int64_t coefficient;  // Numerator over D; coefficients of a difference sum to 0.
};

// Counts excluded rows over consecutive bins, separately for each state pair/type.
// For example, a prefix difference of zero certifies adoption in every bin -44..-43.
struct AdoptionIndex {
    const Header& header;
    vector<size_t> missing_prefix;

    AdoptionIndex(const Header& counts, const vector<char>& alive) : header(counts) {
        size_t groups = header.row_count / header.bin_count;
        if (groups > numeric_limits<size_t>::max() / (header.bin_count + 1)) {
            throw runtime_error("Adoption index is too large");
        }
        missing_prefix.resize(groups * (header.bin_count + 1));
        size_t state_pairs = size_t(header.state_count) * header.state_count;
        for (size_t pair = 0; pair < state_pairs; pair++) {
            for (int type = 0; type < header.type_count; type++) {
                size_t start = (pair * header.type_count + type) * (header.bin_count + 1);
                for (size_t bin = 0; bin < header.bin_count; bin++) {
                    size_t row = (pair * header.bin_count + bin) * header.type_count + type;
                    missing_prefix[start + bin + 1] = missing_prefix[start + bin] + (alive[row] != 1);
                }
            }
        }
    }

    bool available(size_t state_pair, size_t first_bin, size_t last_bin, int type) const {
        size_t start = (state_pair * header.type_count + type) * (header.bin_count + 1);
        return missing_prefix[start + first_bin] == missing_prefix[start + last_bin + 1];
    }
};

struct VerificationReport {
    bool closed_family_found = false;
    size_t adopted_rows = 0;
    size_t checked_rows = 0;
    size_t checked_cells = 0;
    bool has_failed_row = false;
    Row failed_row = {};
    vector<size_t> round_counts;  // Search only: initial count, then each round's count.
};

struct SearchResult {
    vector<char> alive;
    VerificationReport report;
};

struct ScanResult {
    size_t checked_rows = 0;
    size_t checked_cells = 0;
    vector<size_t> failed_rows;  // Byte offsets in the adoption array.
};

Arguments parse_args(int argc, char* argv[]) {
    // argc includes the program name: kernel input.dat report.json has argc=3.
    if (argc != 3 && argc != 4 && argc != 5) {
        throw runtime_error(usage);
    }
    Arguments args;
    args.input_path = argv[1];
    args.output_path = argv[2];
    if (argc == 4) {
        if (string(argv[3]) == "--round-limit") {
            throw runtime_error("--round-limit requires a positive integer");
        }
        args.verification_only = true;
        args.alive_path = argv[3];
    }
    else if (argc == 5) {
        if (string(argv[3]) != "--round-limit") {
            throw runtime_error(usage);
        }
        istringstream limit(argv[4]);
        // Reject non-integer text, nonpositive counts, and trailing characters.
        if (!(limit >> args.round_limit) || args.round_limit <= 0 || !limit.eof()) {
            throw runtime_error("Round limit must be a positive integer");
        }
    }
    return args;
}

Header read_header(istream& input) {
    // Example: FREIMAN_DYADIC_GRAPH_V2 22 91 -155 154 32 1824
    string line;
    getline(input, line);
    istringstream fields(line);
    string format;
    Header header;
    if (!(fields >> format >> header.state_count >> header.extension_count
                 >> header.low >> header.high >> header.type_count >> header.pair_count)
        || format != input_format) {
        throw runtime_error(string("Expected ") + input_format + " with six integer fields");
    }
    string extra;
    if (fields >> extra) {
        throw runtime_error("Unexpected extra field in V2 header");
    }
    if (header.state_count <= 0 || header.extension_count <= 0
        || header.type_count <= 0 || header.pair_count <= 0 || header.low > header.high) {
        throw runtime_error("Invalid counts or bin range in V2 header");
    }

    // Widen before subtraction: even valid int labels can have a large span.
    header.bin_count = static_cast<long long>(header.high) - header.low + 1;
    // One byte per (left state, right state, bin, type). Reject size overflow.
    size_t dimensions[] = {size_t(header.state_count), size_t(header.state_count),
                           header.bin_count, size_t(header.type_count)};
    header.row_count = 1;
    for (size_t count : dimensions) {
        if (header.row_count > numeric_limits<size_t>::max() / count) {
            throw runtime_error("Row count is too large");
        }
        header.row_count *= count;
    }
    return header;
}

istringstream read_record(istream& input, const string& description) {
    string line;
    if (!getline(input, line)) {
        throw runtime_error("Cannot read " + description);
    }
    return istringstream(line);
}

void finish_record(istringstream& fields, const string& description) {
    // Reject missing fields, non-integer text, and extra fields on this line.
    string extra;
    if (!fields || fields >> extra) {
        throw runtime_error("Invalid record: " + description);
    }
}

Interval read_interval(istream& input, const string& description) {
    // For example, '0 140737488355328' stores [0, 1/2].
    istringstream fields = read_record(input, description);
    int64_t lower, upper;
    fields >> lower >> upper;
    finish_record(fields, description);
    if (lower > upper) {
        throw runtime_error("Reversed interval: " + description);
    }
    return Interval::from_numerators(lower, upper);
}

StateData read_state(istream& input, const Header& header, int state_id) {
    string description = "state " + to_string(state_id);
    StateData state;
    state.width = read_interval(input, description + " width");
    if (state.width.lower_numerator() < 0 || state.width.upper_numerator() <= 0) {
        throw runtime_error("Invalid width: " + description);
    }

    // Example: '0 100526777396662 110142382191127 0 6' has six endpoints.
    istringstream fields = read_record(input, description + " header");
    int endpoint_count;
    int64_t r_lower, r_upper;
    fields >> state.parity >> r_lower >> r_upper
           >> state.anchor_id >> endpoint_count;
    finish_record(fields, description + " header");
    if ((state.parity != 0 && state.parity != 1)
        || r_lower < 0 || r_lower > r_upper || r_upper > DENOMINATOR
        || endpoint_count <= 0 || endpoint_count > 2LL * header.extension_count
        || state.anchor_id < 0 || state.anchor_id >= endpoint_count) {
        throw runtime_error("Invalid state header: " + description);
    }
    state.r_bounds = Interval::from_numerators(r_lower, r_upper);

    // Each legal extension contributes at most two distinct endpoints.
    for (int endpoint_id = 0; endpoint_id < endpoint_count; endpoint_id++) {
        string label = description + " endpoint " + to_string(endpoint_id);
        Interval endpoint = read_interval(input, label);
        if (endpoint.lower_numerator() < 0 || endpoint.upper_numerator() > DENOMINATOR) {
            throw runtime_error("Endpoint outside [0, 1]: " + label);
        }
        state.endpoints.push_back(endpoint);
    }

    for (int extension_id = 0; extension_id < header.extension_count; extension_id++) {
        string label = description + " extension " + to_string(extension_id);
        istringstream record = read_record(input, label);
        Transition transition;
        record >> transition.child_id;
        if (record && transition.child_id == -1) {
            // Illegal extensions have exactly one field: '-1'.
            finish_record(record, label);
            state.transitions.push_back(transition);
            continue;
        }
        // Example: '11 1 0 71969748764786 73068384612800 2 1'.
        // The last two IDs belong to this parent's endpoint list.
        int64_t scale_lower, scale_upper;
        record >> transition.tail_flag >> transition.constant_tag
               >> scale_lower >> scale_upper
               >> transition.lower_endpoint_id >> transition.upper_endpoint_id;
        finish_record(record, label);
        if (transition.child_id < 0 || transition.child_id >= header.state_count
            || (transition.tail_flag != 0 && transition.tail_flag != 1)
            || transition.constant_tag < 0
            || scale_lower < 0 || scale_upper <= 0 || scale_lower > scale_upper
            || transition.lower_endpoint_id < 0 || transition.lower_endpoint_id >= endpoint_count
            || transition.upper_endpoint_id < 0 || transition.upper_endpoint_id >= endpoint_count) {
            throw runtime_error("Invalid transition: " + label);
        }
        transition.scale = Interval::from_numerators(scale_lower, scale_upper);
        state.transitions.push_back(transition);
    }
    return state;
}

InputData read_input(istream& input) {
    InputData data;
    data.header = read_header(input);
    const Header& header = data.header;

    // 1. Relative intervals, in type-ID order; type 0 is the full [0, 1].
    for (int type_id = 0; type_id < header.type_count; type_id++) {
        string label = "relative interval " + to_string(type_id);
        Interval band = read_interval(input, label);
        if (band.lower_numerator() < 0 || band.lower_numerator() >= band.upper_numerator()
            || band.upper_numerator() > DENOMINATOR) {
            throw runtime_error("Invalid relative interval: " + label);
        }
        data.bands.push_back(band);
    }

    // 2. Candidate extension pairs; '0 1 0' appends '1' only on the right.
    for (int pair_id = 0; pair_id < header.pair_count; pair_id++) {
        string label = "extension pair " + to_string(pair_id);
        istringstream fields = read_record(input, label);
        ExtensionPair pair;
        fields >> pair.left_extension_id >> pair.right_extension_id >> pair.flag;
        finish_record(fields, label);
        if (pair.left_extension_id < 0 || pair.left_extension_id >= header.extension_count
            || pair.right_extension_id < 0 || pair.right_extension_id >= header.extension_count
            || (pair.left_extension_id == 0 && pair.right_extension_id == 0)
            || (pair.flag != 0 && pair.flag != 1)) {
            throw runtime_error("Invalid extension pair: " + label);
        }
        data.pairs.push_back(pair);
    }

    // 3. B+1 enclosing pairs for the cuts at bin labels low through high+1.
    for (size_t cut_id = 0; cut_id <= header.bin_count; cut_id++) {
        string label = "ratio cut " + to_string(cut_id);
        Interval cut = read_interval(input, label);
        if (cut.lower_numerator() < 0 || cut.upper_numerator() <= 0) {
            throw runtime_error("Invalid ratio cut: " + label);
        }
        if (!data.ratio_cuts.empty()
            && (cut.lower_numerator() < data.ratio_cuts.back().lower_numerator()
                || cut.upper_numerator() < data.ratio_cuts.back().upper_numerator())) {
            throw runtime_error("Ratio cuts are not ordered: " + label);
        }
        data.ratio_cuts.push_back(cut);
    }

    // 4. Each state supplies its width, r range, endpoints, and E transitions.
    for (int state_id = 0; state_id < header.state_count; state_id++) {
        data.states.push_back(read_state(input, header, state_id));
    }
    string extra;
    if (input >> extra) {
        throw runtime_error("Unexpected data after the last state");
    }
    if (!input.eof()) {
        throw runtime_error("Cannot finish reading numeric input");
    }
    return data;
}

Row decode_row(size_t row_index, const Header& header) {
    if (row_index >= header.row_count) {
        throw runtime_error("Row index is out of range");
    }
    // Reverse index = (((left*S + right)*B + (bin-low))*T + type).
    // In the example header, 1918883 gives (8, 17, -20, 3):
    // type=3, remaining=59965; bin offset=135, state pair=193.
    Row row;
    size_t remaining = row_index;
    row.type_id = remaining % header.type_count;
    remaining /= header.type_count;
    long long bin_offset = remaining % header.bin_count;
    row.bin = header.low + bin_offset;
    remaining /= header.bin_count;
    row.right_state_id = remaining % header.state_count;
    row.left_state_id = remaining / header.state_count;
    return row;
}

vector<ActiveChild> active_children(const Row& row, const InputData& data,
                                    const vector<char>& alive,
                                    const AdoptionIndex* adoption_index = nullptr) {
    // Inputs are a decoded row, parsed input, and its fixed Boolean adoption array.
    // The parent type does not affect child eligibility; it is used by coverage.
    const Header& header = data.header;
    const StateData& left_state = data.states[row.left_state_id];
    const StateData& right_state = data.states[row.right_state_id];
    size_t parent_bin_index = static_cast<long long>(row.bin) - header.low;
    Interval parent_ratio = hull(data.ratio_cuts[parent_bin_index].lower_point(),
                                 data.ratio_cuts[parent_bin_index + 1].upper_point());
    vector<ActiveChild> children;

    for (const ExtensionPair& pair : data.pairs) {
        const Transition& left = left_state.transitions[pair.left_extension_id];
        const Transition& right = right_state.transitions[pair.right_extension_id];
        if (left.child_id == -1 || right.child_id == -1) {
            continue;
        }
        if (pair.flag == 1 && (left.tail_flag == 0 || right.tail_flag == 0)) {
            continue;
        }

        // Equal positive tags mean identical constant scales: S_child = S_parent.
        // Keep exactly the parent bin, without widening its rounded boundaries.
        size_t first_bin_index = parent_bin_index;
        size_t last_bin_index = parent_bin_index;
        if (left.constant_tag == 0 || left.constant_tag != right.constant_tag) {
            // S_child = S_parent * right_scale / left_scale.
            // For S in [1,2], left in [2,4], right in [3,6], this gives [3/4,6].
            // Round the combined product/quotient once. Reject images that cannot
            // be certified inside the grid, including a zero lower divisor bound.
            Interval mapped;
            if (!multiply_divide_within(parent_ratio, right.scale, left.scale,
                                         data.ratio_cuts.front().upper_point(),
                                         data.ratio_cuts.back().lower_point(), mapped)) {
                continue;
            }
            // Uncertain cuts keep extra bins. An exact boundary contact can be
            // assigned to either neighboring bin, since both include that point.
            first_bin_index = 0;
            while (first_bin_index + 1 < header.bin_count
                   && data.ratio_cuts[first_bin_index + 1].upper_numerator() <= mapped.lower_numerator()) {
                first_bin_index++;
            }
            last_bin_index = header.bin_count - 1;
            while (last_bin_index > first_bin_index
                   && data.ratio_cuts[last_bin_index].lower_numerator() >= mapped.upper_numerator()) {
                last_bin_index--;
            }
        }
        size_t state_pair_id = size_t(left.child_id) * header.state_count + right.child_id;
        for (int type_id = 0; type_id < header.type_count; type_id++) {
            bool all_adopted;
            if (adoption_index != nullptr) {
                all_adopted = adoption_index->available(state_pair_id, first_bin_index,
                                                         last_bin_index, type_id);
            }
            else {
                // The direct loop remains useful when calling this helper on its own.
                all_adopted = true;
                for (size_t bin_index = first_bin_index; bin_index <= last_bin_index; bin_index++) {
                    size_t offset = (state_pair_id * header.bin_count + bin_index)
                                    * header.type_count + type_id;
                    if (alive[offset] != 1) {
                        all_adopted = false;
                        break;
                    }
                }
            }
            if (all_adopted) {
                ActiveChild child;
                child.left_extension_id = pair.left_extension_id;
                child.right_extension_id = pair.right_extension_id;
                child.left_state_id = left.child_id;
                child.right_state_id = right.child_id;
                child.first_bin = header.low + static_cast<long long>(first_bin_index);
                child.last_bin = header.low + static_cast<long long>(last_bin_index);
                child.type_id = type_id;
                children.push_back(child);
            }
        }
    }
    // Example in original: parent (8,17,-20,3) returns a child
    // {0,1,8,0,-44,-43,3}: append ''/'1', reach states 8/0, use type 3.
    // Both destination rows at bins -44 and -43 must be adopted.
    // Different types of the same extension pair remain separate entries.
    return children;
}

vector<ChildInterval> merge_child_bands(const vector<ActiveChild>& children,
                                       const vector<Interval>& bands) {
    // Input: active_children() for one parent, plus the relative type intervals.
    // Output: extension IDs and merged bands; types and bin ranges are no longer
    // needed here because adoption was checked before this step.
    vector<ChildInterval> intervals;
    for (const ActiveChild& child : children) {
        intervals.push_back({child.left_extension_id, child.right_extension_id,
                             bands[child.type_id]});
    }

    // Group by extension pair, then sort its bands from left to right.
    sort(intervals.begin(), intervals.end(),
         [](const ChildInterval& first, const ChildInterval& second) {
             if (first.left_extension_id != second.left_extension_id) {
                 return first.left_extension_id < second.left_extension_id;
             }
             if (first.right_extension_id != second.right_extension_id) {
                 return first.right_extension_id < second.right_extension_id;
             }
             if (first.band.lower_numerator() != second.band.lower_numerator()) {
                 return first.band.lower_numerator() < second.band.lower_numerator();
             }
             return first.band.upper_numerator() < second.band.upper_numerator();
         });

    vector<ChildInterval> merged;
    for (const ChildInterval& interval : intervals) {
        if (merged.empty()
            || interval.left_extension_id != merged.back().left_extension_id
            || interval.right_extension_id != merged.back().right_extension_id
            || interval.band.lower_numerator() > merged.back().band.upper_numerator()) {
            merged.push_back(interval);
        }
        else {
            // With grid=32, types 3 [2/32,4/32] and 4 [3/32,5/32]
            // become [2/32,5/32]. Touching ends also merge; a gap of 1/D remains.
            merged.back().band = hull(merged.back().band, interval.band);
        }
    }
    // Different extension pairs stay separate, even when their bands coincide.
    return merged;
}

Interval normalization_ratio(const StateData& state, int endpoint_id) {
    // R_x(r)=(1+r*xi)/(1+r*x), where xi is the parent's derivative reference.
    if (endpoint_id == state.anchor_id) {
        return Interval::point(1);  // R_xi is exactly 1.
    }
    const Interval& anchor = state.endpoints.at(state.anchor_id);
    const Interval& tail = state.endpoints.at(endpoint_id);
    Interval one = Interval::point(1);
    // For fixed xi,x, R_x is monotone in r. Its two endpoint bounds cover all r.
    Interval r_lower = state.r_bounds.lower_point();
    Interval r_upper = state.r_bounds.upper_point();
    Interval ratio_at_r_lower = (one + r_lower * anchor) / (one + r_lower * tail);
    Interval ratio_at_r_upper = (one + r_upper * anchor) / (one + r_upper * tail);
    return hull(ratio_at_r_lower, ratio_at_r_upper);
}

Interval normalized_tail_difference(const StateData& state, int first_id, int second_id) {
    if (!state.tail_differences.empty()) {
        return state.tail_differences.at(first_id).at(second_id);
    }
    // (F_w(x)-F_w(y))/|F_w'(xi)| = (-1)^parity * (x-y)*R_x(r)*R_y(r).
    // Bounds cover the whole state's r interval and both endpoint enclosures.
    if (first_id == second_id) {
        return Interval::point(0);  // Equal IDs cancel despite rounded bounds.
    }
    Interval difference = state.endpoints.at(first_id) - state.endpoints.at(second_id);
    Interval ratios = normalization_ratio(state, first_id) * normalization_ratio(state, second_id);
    Interval result = difference * ratios;
    if (state.parity == 1) {
        result = -result;
    }
    return result;
}

void prepare_tail_differences(InputData& data) {
    // The same tail-ID pairs occur in many rows. Reuse each R_x and difference.
    for (StateData& state : data.states) {
        vector<Interval> ratios;
        for (size_t id = 0; id < state.endpoints.size(); id++) {
            ratios.push_back(normalization_ratio(state, id));
        }
        size_t count = state.endpoints.size();
        state.tail_differences.assign(count, vector<Interval>(count));
        for (size_t first = 0; first < count; first++) {
            for (size_t second = 0; second < count; second++) {
                if (first == second) {
                    continue;  // Default [0,0] preserves exact equality.
                }
                Interval difference = (state.endpoints[first] - state.endpoints[second])
                                      * (ratios[first] * ratios[second]);
                if (state.parity == 1) {
                    difference = -difference;
                }
                state.tail_differences[first][second] = difference;
            }
        }
    }
}

void add_endpoint_term(vector<EndpointTerm>& terms, int endpoint_id, int64_t coefficient) {
    for (EndpointTerm& term : terms) {
        if (term.endpoint_id == endpoint_id) {
            term.coefficient += coefficient;
            return;
        }
    }
    terms.push_back({endpoint_id, coefficient});
}

Interval side_endpoint_difference(const StateData& state,
                                  int first_extension_id, int64_t first_position,
                                  int second_extension_id, int64_t second_position) {
    if (first_position < 0 || first_position > DENOMINATOR
        || second_position < 0 || second_position > DENOMINATOR) {
        throw runtime_error("Endpoint position must be between 0 and D");
    }
    const Transition& first = state.transitions.at(first_extension_id);
    const Transition& second = state.transitions.at(second_extension_id);
    if (first.child_id == -1 || second.child_id == -1) {
        throw runtime_error("Cannot compare an illegal extension's endpoint");
    }
    // Each endpoint is (1-t)*F(x0)+t*F(x1). Combine equal IDs before bounding.
    // For example, 3/4*F(x)+1/4*F(z) - (1/2*F(y)+1/2*F(z))
    // is 1/2*(F(x)-F(y)) + 1/4*(F(x)-F(z)). Shared z terms cancel first.
    vector<EndpointTerm> terms;
    terms.reserve(4);
    add_endpoint_term(terms, first.lower_endpoint_id, DENOMINATOR - first_position);
    add_endpoint_term(terms, first.upper_endpoint_id, first_position);
    add_endpoint_term(terms, second.lower_endpoint_id, second_position - DENOMINATOR);
    add_endpoint_term(terms, second.upper_endpoint_id, -second_position);

    // In default state 0, extension '1' and '' share upper endpoint ID 1.
    // Comparing those upper ends therefore returns exactly [0,0].
    WeightedIntervalSum sum;
    for (EndpointTerm& positive : terms) {
        if (positive.coefficient <= 0) {
            continue;
        }
        for (EndpointTerm& negative : terms) {
            if (negative.coefficient >= 0) {
                continue;
            }
            int64_t amount = min(positive.coefficient, -negative.coefficient);
            Interval difference = normalized_tail_difference(state, positive.endpoint_id,
                                                              negative.endpoint_id);
            sum.add(amount, difference);
            positive.coefficient -= amount;
            negative.coefficient += amount;
            if (positive.coefficient == 0) {
                break;
            }
        }
    }
    for (const EndpointTerm& term : terms) {
        if (term.coefficient != 0) {
            throw runtime_error("Unbalanced endpoint coefficients");
        }
    }
    // The arithmetic layer accumulates weights over D and rounds only once.
    return sum.value();
}

Interval endpoint_difference(const Endpoint& first, const Endpoint& second,
                             const Row& row, const InputData& data) {
    Interval left = side_endpoint_difference(data.states.at(row.left_state_id),
                                             first.left_extension_id, first.position,
                                             second.left_extension_id, second.position);
    Interval right = side_endpoint_difference(data.states.at(row.right_state_id),
                                              first.right_extension_id, first.position,
                                              second.right_extension_id, second.position);
    size_t bin_index = static_cast<long long>(row.bin) - data.header.low;
    Interval ratio = hull(data.ratio_cuts.at(bin_index).lower_point(),
                          data.ratio_cuts.at(bin_index + 1).upper_point());
    // Return (E_first-E_second)/|F_a'(xi_a)| = left + S*right.
    // S converts the right difference into the left parent's derivative units.
    return left + ratio * right;
}

bool endpoint_geq(const Endpoint& first, const Endpoint& second,
                   const Row& row, const InputData& data) {
    // True certifies E_first >= E_second throughout the parent parameter box.
    // False means this bound cannot certify the order; it need not be reversed.
    // For example, {0,0,D/4} >= {0,0,0} compares parent quarter and left end.
    return endpoint_difference(first, second, row, data).is_nonnegative();
}

struct KnotRange {
    int first;
    int last;
};

struct ParentGrid {
    vector<int64_t> knots;
    vector<KnotRange> types;

    explicit ParentGrid(const vector<Interval>& bands) {
        for (const Interval& band : bands) {
            knots.push_back(band.lower_numerator());
            knots.push_back(band.upper_numerator());
        }
        sort(knots.begin(), knots.end());
        knots.erase(unique(knots.begin(), knots.end()), knots.end());
        if (knots.size() > size_t(numeric_limits<int>::max())) {
            throw runtime_error("Too many parent knots");
        }
        for (const Interval& band : bands) {
            int first = lower_bound(knots.begin(), knots.end(), band.lower_numerator()) - knots.begin();
            int last = lower_bound(knots.begin(), knots.end(), band.upper_numerator()) - knots.begin();
            types.push_back({first, last});
        }
    }
};

struct ChildVertex {
    Endpoint lower;
    Endpoint upper;
    KnotRange knots;
};

struct Components {
    vector<size_t> parent;
    vector<size_t> size;
    vector<KnotRange> knots;

    explicit Components(const vector<ChildVertex>& vertices) : size(vertices.size(), 1) {
        for (size_t id = 0; id < vertices.size(); id++) {
            parent.push_back(id);
            knots.push_back(vertices[id].knots);
        }
    }

    size_t find(size_t id) {
        while (parent[id] != id) {
            parent[id] = parent[parent[id]];
            id = parent[id];
        }
        return id;
    }

    void join(size_t first, size_t second) {
        first = find(first);
        second = find(second);
        if (first == second) {
            return;
        }
        if (size[first] < size[second]) {
            swap(first, second);
        }
        parent[second] = first;
        size[first] += size[second];
        knots[first].first = min(knots[first].first, knots[second].first);
        knots[first].last = max(knots[first].last, knots[second].last);
    }

    vector<bool> covered_types(const ParentGrid& grid) const {
        vector<bool> covered(grid.types.size(), false);
        for (size_t id = 0; id < parent.size(); id++) {
            if (parent[id] != id) {
                continue;
            }
            for (size_t type = 0; type < grid.types.size(); type++) {
                if (knots[id].first <= grid.types[type].first
                    && grid.types[type].last <= knots[id].last) {
                    covered[type] = true;
                }
            }
        }
        return covered;
    }
};

bool covers_requested(const vector<bool>& covered, const vector<int>& requested) {
    for (int type : requested) {
        if (!covered[type]) {
            return false;
        }
    }
    return true;
}

vector<bool> check_cell(const Row& row, const InputData& data,
                        const vector<ChildInterval>& children, const ParentGrid& grid,
                        const vector<int>& requested) {
    // All types in one (left state, right state, bin) share the same child graph.
    vector<ChildVertex> vertices;
    for (const ChildInterval& child : children) {
        ChildVertex vertex = {{child.left_extension_id, child.right_extension_id,
                                child.band.lower_numerator()},
                               {child.left_extension_id, child.right_extension_id,
                                child.band.upper_numerator()},
                               {int(grid.knots.size()), -1}};
        // Find certified parent knots above the child's lower end and below its
        // upper end. Every saved index came from a true endpoint comparison;
        // uncertainty can miss a knot but cannot create an uncertified one.
        int first = 0;
        int last = grid.knots.size();
        while (first < last) {
            int middle = first + (last - first) / 2;
            Endpoint knot = {0, 0, grid.knots[middle]};
            if (endpoint_geq(knot, vertex.lower, row, data)) {
                vertex.knots.first = middle;
                last = middle;
            }
            else {
                first = middle + 1;
            }
        }
        first = 0;
        last = grid.knots.size();
        while (first < last) {
            int middle = first + (last - first) / 2;
            Endpoint knot = {0, 0, grid.knots[middle]};
            if (endpoint_geq(vertex.upper, knot, row, data)) {
                vertex.knots.last = middle;
                first = middle + 1;
            }
            else {
                last = middle;
            }
        }
        vertices.push_back(vertex);
    }

    Components components(vertices);
    vector<size_t> owner(grid.knots.size(), vertices.size());
    for (size_t id = 0; id < vertices.size(); id++) {
        // If two children both contain the same parent knot, they intersect
        // uniformly. Example: both containing the parent midpoint joins them.
        for (int knot = vertices[id].knots.first; knot <= vertices[id].knots.last; knot++) {
            if (owner[knot] == vertices.size()) {
                owner[knot] = id;
            }
            else {
                components.join(id, owner[knot]);
            }
        }
    }
    vector<bool> covered = components.covered_types(grid);
    if (covers_requested(covered, requested)) {
        return covered;
    }

    // Check the remaining pairs without truncating the vertex set. Both endpoint
    // inequalities are needed for overlap, and must hold over the whole box.
    for (size_t first = 0; first < vertices.size(); first++) {
        for (size_t second = 0; second < first; second++) {
            if (components.find(first) == components.find(second)) {
                continue;
            }
            if (endpoint_geq(vertices[first].upper, vertices[second].lower, row, data)
                && endpoint_geq(vertices[second].upper, vertices[first].lower, row, data)) {
                components.join(first, second);
                covered = components.covered_types(grid);
                if (covers_requested(covered, requested)) {
                    return covered;
                }
            }
        }
    }
    // A connected union of intervals has no gaps. Reaching the parent's two
    // target ends therefore proves coverage, even when different children do so.
    return covered;
}

ScanResult scan_rows(const InputData& data, const vector<char>& alive,
                     const ParentGrid& grid, bool stop_on_failure) {
    // Check one unchanged family. Return failed byte offsets, e.g. [0,3].
    // Verification stops at the first failure; search collects every failure.
    const Header& header = data.header;
    ScanResult result;
    AdoptionIndex adoption_index(header, alive);
    size_t state_pairs = size_t(header.state_count) * header.state_count;
    for (size_t pair = 0; pair < state_pairs; pair++) {
        for (size_t bin = 0; bin < header.bin_count; bin++) {
            size_t start = (pair * header.bin_count + bin) * header.type_count;
            vector<int> requested;
            for (int type = 0; type < header.type_count; type++) {
                if (alive[start + type] == 1) {
                    requested.push_back(type);
                }
            }
            if (requested.empty()) {
                continue;
            }
            Row row = decode_row(start, header);
            vector<ActiveChild> active = active_children(row, data, alive, &adoption_index);
            vector<ChildInterval> children = merge_child_bands(active, data.bands);
            vector<bool> covered = check_cell(row, data, children, grid, requested);
            result.checked_cells++;
            for (int type : requested) {
                result.checked_rows++;
                if (!covered[type]) {
                    result.failed_rows.push_back(start + type);
                    if (stop_on_failure) {
                        return result;
                    }
                }
            }
        }
        if ((pair + 1) % 16 == 0 || pair + 1 == state_pairs) {
            cerr << "State pairs " << pair + 1 << '/' << state_pairs
                 << ": checked " << result.checked_rows << " adopted rows.\n";
        }
    }
    return result;
}

VerificationReport verify_rows(InputData& data, const vector<char>& alive) {
    if (alive.size() != data.header.row_count) {
        throw runtime_error("Adoption-array size does not match the V2 header");
    }
    VerificationReport report;
    report.adopted_rows = count(alive.begin(), alive.end(), char(1));
    if (report.adopted_rows == 0) {
        throw runtime_error("The adoption family is empty");
    }
    prepare_tail_differences(data);
    ParentGrid grid(data.bands);
    ScanResult scan = scan_rows(data, alive, grid, true);
    report.checked_rows = scan.checked_rows;
    report.checked_cells = scan.checked_cells;
    if (!scan.failed_rows.empty()) {
        // Example: offset 1918883 decodes to the failed row (8,17,-20,3).
        report.has_failed_row = true;
        report.failed_row = decode_row(scan.failed_rows.front(), data.header);
        return report;  // Never delete or repair an adopted row in verification.
    }
    report.closed_family_found = true;
    return report;
}

SearchResult search_rows(InputData& data, int round_limit) {
    const Header& header = data.header;
    SearchResult result;
    result.alive.assign(header.row_count, 1);
    VerificationReport& report = result.report;
    report.adopted_rows = header.row_count;
    report.round_counts.push_back(report.adopted_rows);
    prepare_tail_differences(data);
    ParentGrid grid(data.bands);

    // Start with all candidates; 0 means no round limit. Rows are only deleted.
    for (size_t round = 0; round_limit == 0 || round < size_t(round_limit); round++) {
        cerr << "Round " << round + 1 << ": checking the current family.\n";
        ScanResult scan = scan_rows(data, result.alive, grid, false);
        report.checked_rows += scan.checked_rows;
        report.checked_cells += scan.checked_cells;

        // Only after the scan, delete every row whose cover was not certified.
        // Example: failed offsets [0,3] change [1,1,1,1] to [0,1,1,0].
        // Example: if B is deleted now, a parent using B is reconsidered next round.
        for (size_t index : scan.failed_rows) {
            result.alive[index] = 0;
        }
        size_t removed = scan.failed_rows.size();
        report.adopted_rows -= removed;
        report.round_counts.push_back(report.adopted_rows);
        cerr << "Round " << round + 1 << ": removed " << removed
             << ", remaining " << report.adopted_rows << ".\n";
        if (report.adopted_rows == 0) {
            return result;  // An empty family does not establish any interval.
        }
        if (removed == 0) {
            // Every remaining row was checked using this same, unchanged family.
            report.closed_family_found = true;
            return result;
        }
    }
    // Example: counts [9,4,1] after two rounds do not yet certify the last family.
    return result;
}

void check_output_paths(const Arguments& args) {
    vector<string> paths = {args.output_path};
    if (!args.verification_only) {
        paths.push_back(args.output_path + ".alive.bin");
    }
    // Refuse to replace inputs, including through symlinks or hard links.
    for (const string& path : paths) {
        if (filesystem::exists(path)) {
            if (filesystem::equivalent(path, args.input_path)
                || (args.verification_only && filesystem::equivalent(path, args.alive_path))) {
                throw runtime_error("Output path refers to an input file: " + path);
            }
        }
    }
    if (paths.size() == 2 && filesystem::exists(paths[0]) && filesystem::exists(paths[1])
        && filesystem::equivalent(paths[0], paths[1])) {
        throw runtime_error("Report and adoption output refer to the same file");
    }
}

void write_adoption_array(const Arguments& args, const vector<char>& alive) {
    // Same layout as the input: one 0/1 byte per row, with type varying fastest.
    // Example: [1,0,1] is three bytes and can be replayed in verification mode.
    string path = args.output_path + ".alive.bin";
    ofstream output(path, ios::binary);
    if (!output) {
        throw runtime_error("Cannot open adoption output: " + path);
    }
    output.write(alive.data(), alive.size());
    output.close();
    if (!output) {
        throw runtime_error("Cannot write adoption output: " + path);
    }
}

void write_report(const Arguments& args, const VerificationReport& report) {
    ofstream output(args.output_path);
    if (!output) {
        throw runtime_error("Cannot open report: " + args.output_path);
    }
    string mode = "search";
    string status = "round_limit";
    if (args.verification_only) {
        mode = "verify";
        status = "failed";
    }
    else if (report.adopted_rows == 0) {
        status = "empty";
    }
    if (report.closed_family_found) {
        status = "passed";
    }
    output << "{\n"
           << "  \"status\": \"" << status << "\",\n"
           << "  \"mode\": \"" << mode << "\",\n"
           << "  \"round_limit\": " << args.round_limit << ",\n"
           << "  \"adopted_rows\": " << report.adopted_rows << ",\n"
           << "  \"checked_rows\": " << report.checked_rows << ",\n"
           << "  \"checked_cells\": " << report.checked_cells << ",\n"
           << "  \"closed_family_found\": ";
    if (report.closed_family_found) {
        output << "true";
    }
    else {
        output << "false";
    }
    output << ",\n  \"failed_row\": ";
    if (report.has_failed_row) {
        const Row& row = report.failed_row;
        output << "{\"left_state_id\":" << row.left_state_id
               << ",\"right_state_id\":" << row.right_state_id
               << ",\"bin\":" << row.bin << ",\"type_id\":" << row.type_id << '}';
    }
    else {
        output << "null";
    }
    if (!args.verification_only) {
        // Example: [9,4,1,1] records three rounds, with the last proving stability.
        output << ",\n  \"round_counts\": [";
        for (size_t i = 0; i < report.round_counts.size(); i++) {
            if (i != 0) {
                output << ',';
            }
            output << report.round_counts[i];
        }
        output << ']';
    }
    output << "\n}\n";
    output.close();
    if (!output) {
        throw runtime_error("Cannot write report: " + args.output_path);
    }
}

int main(int argc, char* argv[]) {
    if (argc == 2 && string(argv[1]) == "--help") {
        cout << usage;
        return 0;
    }
    try {
        Arguments args = parse_args(argc, argv);
        check_output_paths(args);
        ifstream numeric_input(args.input_path);
        if (!numeric_input) {
            throw runtime_error("Cannot open numeric input: " + args.input_path);
        }
        InputData data = read_input(numeric_input);
        if (args.verification_only) {
            ifstream alive_input(args.alive_path, ios::binary);
            if (!alive_input) {
                throw runtime_error("Cannot open adoption array: " + args.alive_path);
            }
            vector<char> alive;
            char adopted;
            while (alive_input.get(adopted)) {
                if (adopted != 0 && adopted != 1) {
                    throw runtime_error("Adoption bytes must be 0 or 1");
                }
                alive.push_back(adopted);
            }
            if (!alive_input.eof()) {
                throw runtime_error("Cannot read adoption array: " + args.alive_path);
            }
            VerificationReport report = verify_rows(data, alive);
            write_report(args, report);
            if (report.closed_family_found) {
                return 0;
            }
            const Row& failed = report.failed_row;
            cerr << "Uncovered adopted row: (" << failed.left_state_id << ", "
                 << failed.right_state_id << ", " << failed.bin << ", " << failed.type_id << ").\n";
            return 1;
        }

        // Examples: input.dat report.json adopted.alive.bin selects verification;
        // input.dat report.json --round-limit 5 selects a search of at most 5 rounds.
        SearchResult result = search_rows(data, args.round_limit);
        write_adoption_array(args, result.alive);
        write_report(args, result.report);
        if (result.report.closed_family_found) {
            return 0;
        }
        if (result.report.adopted_rows == 0) {
            cerr << "No rows remain in this finite candidate search.\n";
            return 1;
        }
        cerr << "Round limit reached; closure has not been certified.\n";
        return 3;
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 2;
    }
}
