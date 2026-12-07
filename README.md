# A 164 ppm improvement for the Mian–Chowla cubic coefficient

Let a₁ = 1 and let aₙ₊₁ be the least integer greater than aₙ for which the enlarged set is Sidon, allowing repeated summands in the Sidon condition. We prove
`limsup (6 aₙ/n³) < 1 − 164/1,000,000 = 0.999836`.
This is a normalized cubic coefficient result related to [Erdős Problem 340](https://www.erdosproblems.com/340). The growth exponent remains open. [The existing 5 ppm result](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000072&version=1) has its own preserved proof.

## Proof and verification

The Lean proof takes arbitrarily large near-limsup prefixes, bounds rank-dependent normalized heights using the Sidon witness inequalities and an overshoot count, and maps possible tail witnesses into ordered bin triples. The 1,500-bin inequalities are rational, with all rounding in integers. Eight proof shards establish the exact admissible count of 283,434,636. The finite count and the large-prefix estimate combine by a strict numerical margin to give the unconditional limsup bound.

Run `lake exe cache get` and `lake build` with the pinned Lean 4.36.0 toolchain and the committed Mathlib manifest. The only axioms in the solution dependency closure are `propext`, `Classical.choice` and `Quot.sound`. Run `lake comparator --config comparator.json` in a supported Linux sandbox to compare the theorem and replay the selected solution. The challenge contains the usual statement placeholder. The solution imports its proved counterpart and the complete certificate.

A separate direct counter uses signed 128-bit integers. Build and run it with `c++ -std=c++17 -O2 check_count_direct.cpp -o check_count_direct && ./check_count_direct`.

## Attribution and disclosure

The proof extends the earlier MathLab formalization. The greedy Sidon definitions retain the notice of the Formal Conjectures authors. The witness argument credits the antecedent by NoahPuckett-IO in Left to Solve PR #380. MathLab AI agents made substantive contributions to the mathematics, proof and certificate development, Lean implementation and audit. Independent automated replays and a direct count were performed. No human peer review is claimed.

The software is licensed under Apache-2.0, with applicable upstream notices preserved.
