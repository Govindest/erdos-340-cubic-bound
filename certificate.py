from fractions import Fraction
from itertools import product
from bisect import bisect_right

bins = 100
threshold = 1_598_000
lower = [i**3 for i in range(bins)]
upper = [min(bins**3, 2 * (i + 1)**3) for i in range(bins)]

direct = sum(b + c >= threshold + a for a, b, c in product(lower, upper, upper))
rank_count = sum(bisect_right(lower, b + c - threshold) for b, c in product(upper, repeat=2))
assert direct == rank_count == 65_197

delta = Fraction(1, 10_000_000)
assert Fraction(2, 25) ** 3 < Fraction(8, 10_000)
assert Fraction(6, 25) / 1_500**2 > delta
assert 2 * Fraction(4, 10_000) + delta < Fraction(1, 1_000)
upper_count = 3 * Fraction(direct, bins**3) + Fraction(3, 1_500)
lower_count = (1 - delta) / 5
assert upper_count < lower_count
print(f"feasible bins {direct}; upper {upper_count}; lower {lower_count}")

bins = 300
scale = 2 * bins**3
cutoff = Fraction(19, 25)
delta = Fraction(1, 200_000)
prefix = Fraction(3, 20)
cap = Fraction(5017, 10_000)
slack = Fraction(6, 1_000_000)
threshold = (cutoff - slack) * scale
assert threshold.denominator == 1
upper_cap = cap * scale
assert upper_cap.denominator == 1
lower = [i**3 for i in range(bins)]
upper = [min(int(upper_cap), 2 * (i + 1)**3) for i in range(bins)]
rank_count = sum(bisect_right(lower, b + c - int(threshold)) for b, c in product(upper, repeat=2))

# Independent two-pointer count, with the negative rank held fixed.
direct = 0
for a in lower:
    k = bins - 1
    for b in upper:
        while k >= 0 and b + upper[k] >= int(threshold) + a:
            k -= 1
        direct += bins - 1 - k
assert direct == rank_count == 2_060_104
assert prefix**3 < 2 * cap - 1
assert delta == 3 * prefix / 300**2
assert delta < slack
upper_count = 3 * Fraction(direct, bins**3) + Fraction(3, 300)
lower_count = (1 - delta) * (1 - cutoff)
assert upper_count < lower_count
print(f"tuned feasible bins {direct}; upper {upper_count}; lower {lower_count}; margin {lower_count-upper_count}")
