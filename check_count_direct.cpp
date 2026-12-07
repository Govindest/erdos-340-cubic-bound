// Exact ordered-bin audit independent of the Lean two-pointer counter.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

using Integer = __int128_t;
constexpr int bins = 1500;

constexpr Integer cube(Integer x) {
    return x * x * x;
}

constexpr Integer ceil_div(Integer numerator, Integer denominator) {
    return (numerator + denominator - 1) / denominator;
}

int main() {
    constexpr Integer volume = cube(bins);
    constexpr std::int64_t threshold = 187 * 2 * volume / 250 - 1;
    std::array<std::int64_t, bins> lower{}, upper{};
    for (int b = 0; b < bins; ++b) {
        lower[b] = std::max(Integer{0}, 1000000 * cube(b) - 164 * volume) / 999836;
        upper[b] = 2 * cube(b + 1);
        if (b + 1 < bins) {
            const Integer remaining = bins - b - 1;
            const Integer cap = ceil_div(Integer{100000} * 164 * bins * bins,
                                         Integer{3000000} * remaining * remaining) + 1;
            if (cap < 100000) {
                const Integer rounded = volume + ceil_div(volume * cube(cap), cube(100000));
                upper[b] = std::min(Integer{upper[b]}, rounded);
            }
        }
    }

    std::int64_t ordered = 0;
    for (int i = 0; i < bins; ++i) {
        const auto required = threshold + lower[i];
        for (int j = i; j < bins; ++j) {
            for (int k = j; k < bins; ++k) {
                if (upper[j] + upper[k] >= required) {
                    ordered += j == k ? 1 : 2;
                }
            }
        }
    }
    std::cout << ordered << " ordered triples\n";
    return ordered == 283434636 ? 0 : 1;
}
