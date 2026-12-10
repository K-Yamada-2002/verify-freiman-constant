#ifndef MARKOV_INTERIOR_INTERVAL_HPP
#define MARKOV_INTERIOR_INTERVAL_HPP

#include <algorithm>
#include <cstdint>
#include <initializer_list>
#include <limits>
#include <stdexcept>

#ifndef MARKOV_INTERIOR_DYADIC_BITS
#define MARKOV_INTERIOR_DYADIC_BITS 48
#endif
static_assert(MARKOV_INTERIOR_DYADIC_BITS == 48 || MARKOV_INTERIOR_DYADIC_BITS == 56,
              "Numeric V2 inputs use either 48 or 56 dyadic bits");
inline constexpr int64_t DENOMINATOR = int64_t(1) << MARKOV_INTERIOR_DYADIC_BITS;

// Closed intervals with outward rounding. The public interface fixes the input
// format, not the arithmetic backend: from_numerators(D/4,D/2) means [1/4,1/2].
class Interval {
public:
    Interval() = default;  // Exactly zero.

    static Interval from_numerators(int64_t lower, int64_t upper) {
        if (lower > upper) {
            throw std::runtime_error("Reversed interval bounds");
        }
        Interval result;
        result.lower_ = lower;
        result.upper_ = upper;
        return result;
    }

    static Interval point(int64_t integer) {
        return scaled_point(checked_integer(__int128_t(integer) * DENOMINATOR));
    }

    static Interval scaled_point(int64_t numerator) {
        return from_numerators(numerator, numerator);
    }

    // Outward integer bounds over D, for file I/O and exact relative coordinates.
    int64_t lower_numerator() const { return lower_; }
    int64_t upper_numerator() const { return upper_; }
    Interval lower_point() const { return scaled_point(lower_); }
    Interval upper_point() const { return scaled_point(upper_); }
    bool is_nonnegative() const { return lower_ >= 0; }

    friend Interval hull(const Interval& first, const Interval& second) {
        return from_numerators(std::min(first.lower_, second.lower_),
                               std::max(first.upper_, second.upper_));
    }

    friend Interval operator+(const Interval& first, const Interval& second) {
        return from_numerators(checked_integer(__int128_t(first.lower_) + second.lower_),
                               checked_integer(__int128_t(first.upper_) + second.upper_));
    }

    friend Interval operator-(const Interval& first, const Interval& second) {
        return from_numerators(checked_integer(__int128_t(first.lower_) - second.upper_),
                               checked_integer(__int128_t(first.upper_) - second.lower_));
    }

    friend Interval operator-(const Interval& interval) {
        return from_numerators(checked_integer(-__int128_t(interval.upper_)),
                               checked_integer(-__int128_t(interval.lower_)));
    }

    friend Interval operator*(const Interval& first, const Interval& second) {
        // All four corners are needed: [-2,1]*[3,4]=[-8,4].
        __int128_t products[] = {__int128_t(first.lower_) * second.lower_,
                                 __int128_t(first.lower_) * second.upper_,
                                 __int128_t(first.upper_) * second.lower_,
                                 __int128_t(first.upper_) * second.upper_};
        __int128_t lower = products[0];
        __int128_t upper = products[0];
        for (__int128_t product : products) {
            lower = std::min(lower, product);
            upper = std::max(upper, product);
        }
        return from_numerators(floor_quotient(lower, DENOMINATOR),
                               ceil_quotient(upper, DENOMINATOR));
    }

    friend Interval operator/(const Interval& numerator, const Interval& divisor) {
        // This verifier only divides by strictly positive intervals.
        if (divisor.lower_ <= 0) {
            throw std::runtime_error("Divisor interval must be strictly positive");
        }
        int64_t lower = std::numeric_limits<int64_t>::max();
        int64_t upper = std::numeric_limits<int64_t>::min();
        for (int64_t value : {numerator.lower_, numerator.upper_}) {
            for (int64_t bound : {divisor.lower_, divisor.upper_}) {
                lower = std::min(lower, floor_quotient(__int128_t(value) * DENOMINATOR, bound));
                upper = std::max(upper, ceil_quotient(__int128_t(value) * DENOMINATOR, bound));
            }
        }
        return from_numerators(lower, upper);
    }

    friend bool multiply_divide_within(const Interval& first, const Interval& second,
                                       const Interval& divisor, const Interval& lower_limit,
                                       const Interval& upper_limit, Interval& result) {
        // Compute first*second/divisor, rounding once, if it fits within the limits.
        // Example: [1,2]*[3,6]/[2,4] gives [3/4,6], so limits 1 and 5 reject it.
        // A false result leaves result unchanged; zero divisor bounds are unusable.
        if (first.lower_ < 0 || second.lower_ < 0 || divisor.lower_ < 0) {
            throw std::runtime_error("Product-quotient operands must be nonnegative");
        }
        if (divisor.lower_ == 0) {
            return false;
        }
        __int128_t lower_product = __int128_t(first.lower_) * second.lower_;
        __int128_t upper_product = __int128_t(first.upper_) * second.upper_;
        // Test the limits before division: an out-of-range image may exceed int64_t.
        if (lower_product < __int128_t(lower_limit.upper_) * divisor.upper_
            || upper_product > __int128_t(upper_limit.lower_) * divisor.lower_) {
            return false;
        }
        result = from_numerators(floor_quotient(lower_product, divisor.upper_),
                                 ceil_quotient(upper_product, divisor.lower_));
        return true;
    }

private:
    int64_t lower_ = 0;
    int64_t upper_ = 0;

    static int64_t checked_integer(__int128_t value) {
        if (value < std::numeric_limits<int64_t>::min()
            || value > std::numeric_limits<int64_t>::max()) {
            throw std::runtime_error("Dyadic numerator is too large");
        }
        return int64_t(value);
    }

    static int64_t floor_quotient(__int128_t numerator, int64_t divisor) {
        if (divisor <= 0) {
            throw std::runtime_error("Expected a positive divisor");
        }
        // C++ truncates toward zero: -1/3 is 0, but its floor is -1.
        __int128_t quotient = numerator / divisor;
        if (numerator % divisor < 0) {
            quotient--;
        }
        return checked_integer(quotient);
    }

    static int64_t ceil_quotient(__int128_t numerator, int64_t divisor) {
        if (divisor <= 0) {
            throw std::runtime_error("Expected a positive divisor");
        }
        __int128_t quotient = numerator / divisor;
        if (numerator % divisor > 0) {
            quotient++;
        }
        return checked_integer(quotient);
    }

    friend class WeightedIntervalSum;
};

// Sum weight/D * interval with nonnegative weights whose total is at most D.
// Keeping the unrounded sum preserves bounds when endpoint coefficients cancel.
class WeightedIntervalSum {
public:
    void add(int64_t weight, const Interval& interval) {
        if (weight < 0 || weight > DENOMINATOR - total_weight_) {
            throw std::runtime_error("Interval weights must have total at most D");
        }
        total_weight_ += weight;
        lower_sum_ += __int128_t(weight) * interval.lower_;
        upper_sum_ += __int128_t(weight) * interval.upper_;
    }

    Interval value() const {
        // Round only once: 1/2*(1/D) + 1/2*(1/D) is exactly 1/D.
        return Interval::from_numerators(Interval::floor_quotient(lower_sum_, DENOMINATOR),
                                         Interval::ceil_quotient(upper_sum_, DENOMINATOR));
    }

private:
    int64_t total_weight_ = 0;
    __int128_t lower_sum_ = 0;
    __int128_t upper_sum_ = 0;
};

#endif
