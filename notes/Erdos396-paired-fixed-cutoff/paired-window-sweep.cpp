#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

// A prime p > 17 dividing t = p*q with p > 2*q cannot divide the
// central binomial coefficient at any of t through t+8.
using U = std::uint64_t;

unsigned central_valuation(U endpoint, U prime) {
    U half = endpoint;
    U whole = 2 * endpoint;
    unsigned count = 0;
    while (whole >= prime) {
        half /= prime;
        whole /= prime;
        count += static_cast<unsigned>(whole - 2 * half);
    }
    return count;
}

struct Result {
    bool radical = true;
    bool full = true;
};

void check_factor(Result& result, U endpoint, U prime, unsigned exponent) {
    if (prime <= 17) return;
    const unsigned supplied = central_valuation(endpoint, prime);
    if (supplied == 0) result.radical = false;
    if (supplied < exponent) result.full = false;
}

Result check_start(U start, const std::vector<unsigned>& small_primes) {
    Result result;
    for (U endpoint : {start, start + 9}) {
        for (unsigned offset = 0; offset < 9; ++offset) {
            U value = endpoint - offset;
            for (const unsigned prime : small_primes) {
                if (U(prime) * prime > value) break;
                if (value % prime != 0) continue;
                unsigned exponent = 0;
                do {
                    value /= prime;
                    ++exponent;
                } while (value % prime == 0);
                check_factor(result, endpoint, prime, exponent);
            }
            if (value > 1) check_factor(result, endpoint, value, 1);
        }
    }
    return result;
}

void print_examples(const std::vector<U>& values) {
    std::cout << '[';
    for (std::size_t i = 0; i < values.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << values[i];
    }
    std::cout << ']';
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    std::vector<U> checkpoints;
    for (int i = 1; i < argc; ++i) {
        std::string_view text(argv[i]);
        U n = 0;
        auto parsed = std::from_chars(text.data(), text.data() + text.size(), n);
        if (parsed.ec != std::errc() || parsed.ptr != text.data() + text.size() ||
            n < 19 || n > 2000000000ULL || (!checkpoints.empty() && n <= checkpoints.back())) return 2;
        checkpoints.push_back(n);
    }
    const U highest = checkpoints.back() + 8;
    std::vector<bool> composite(highest / 2 + 1);
    std::vector<bool> forbidden(highest + 1);
    std::vector<unsigned> small_primes{2};
    for (U p = 3; p <= highest; p += 2) {
        if (composite[p / 2]) continue;
        if (p * p <= highest) {
            small_primes.push_back(static_cast<unsigned>(p));
            for (U x = p * p; x <= highest; x += 2 * p) composite[x / 2] = true;
        }
        if (p > 17) {
            const U count = std::min((p - 1) / 2, highest / p);
            for (U q = 1, x = p; q <= count; ++q, x += p) forbidden[x] = true;
        }
    }
    U run = 0, longest_after_18 = 0, screened = 0, radical = 0, full = 0;
    std::vector<U> first_screened, first_radical, first_full;
    std::size_t index = 0;
    for (U t = 1; t <= highest; ++t) {
        run = forbidden[t] ? 0 : run + 1;
        if (t > 18) longest_after_18 = std::max(longest_after_18, run);
        if (run >= 18) {
            const U m = t - 9;
            const Result actual = check_start(m, small_primes);
            ++screened;
            radical += actual.radical;
            full += actual.full;
            if (first_screened.size() < 20) first_screened.push_back(m);
            if (actual.radical && first_radical.size() < 20) first_radical.push_back(m);
            if (actual.full && first_full.size() < 20) first_full.push_back(m);
        }
        if (t == checkpoints[index] + 8) {
            std::cout << "{\"prefix\":" << checkpoints[index]
                      << ",\"eligible\":" << checkpoints[index] - 9
                      << ",\"smooth_screen_pass\":" << screened
                      << ",\"radical_pass\":" << radical << ",\"full_pass\":" << full
                      << ",\"longest_screened_run_after_18\":" << longest_after_18
                      << ",\"first_screened\":";
            print_examples(first_screened);
            std::cout << ",\"first_radical\":";
            print_examples(first_radical);
            std::cout << ",\"first_full\":";
            print_examples(first_full);
            std::cout << "}\n" << std::flush;
            if (++index == checkpoints.size()) break;
        }
    }
}

