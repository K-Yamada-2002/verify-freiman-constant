// Test a single physical extension pair at a time. The adoption array stays fixed.
#define main original_kernel_main
#include "../../kernel.cpp"
#undef main
#include <iterator>
#include <set>

int main() {
    ifstream input("certificates/endpoint.dat");
    InputData data = read_input(input);
    ifstream bytes("certificates/endpoint.alive.bin", ios::binary);
    vector<char> alive((istreambuf_iterator<char>(bytes)), {});
    const Header& h = data.header;
    if (alive.size() != h.row_count) throw runtime_error("Unexpected adoption array");
    ParentGrid grid(data.bands);
    AdoptionIndex index(h, alive);
    vector<string> words(h.extension_count);
    for (auto& word : words)
        if (!(cin >> word)) throw runtime_error("Missing extension");
    int left, right;
    while (cin >> left >> right) {
        int count = 0;
        size_t start = (size_t(left) * h.state_count + right) * h.bin_count * h.type_count;
        for (size_t offset = start; offset < start + h.bin_count * h.type_count; ++offset) {
            if (!alive.at(offset)) continue;
            ++count;
            Row row = decode_row(offset, h);
            auto children = merge_child_bands(active_children(row, data, alive, &index), data.bands);
            auto passes = [&](const vector<ChildInterval>& subset) -> bool {
                return check_cell(row, data, subset, grid, {row.type_id})[row.type_id];
            };
            if (!passes(children)) throw runtime_error("Baseline check failed");
            auto label = [&](const ChildInterval& child) {
                return make_pair(words.at(child.left_extension_id), words.at(child.right_extension_id));
            };
            set<pair<string, string>> labels;
            for (auto& child : children) labels.insert(label(child));
            for (auto& omitted : labels) {
                vector<ChildInterval> remaining;
                for (auto& child : children)
                    if (label(child) != omitted) remaining.push_back(child);
                cout << left << ' ' << omitted.first << ' ' << omitted.second << ' '
                     << passes(remaining) << '\n';
            }
        }
        if (count != 1) throw runtime_error("Expected a unique special row");
    }
}
