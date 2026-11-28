# Verification record

The formal target in Main.lean is

~~~lean
theorem tunedCoefficient :
    Filter.limsup (fun n : ℕ => 6 * (Finset.greedySidon (n-1) : ℝ) / (n : ℝ)^3)
      Filter.atTop < 1 - (1 : ℝ)/200000
~~~

The verifier uses Lean 4.33.1 and Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Lean's axiom report for MathLab.Sidon.tunedCoefficient is [propext, Classical.choice, Quot.sound]. The standalone certificate gives 2,060,104 feasible ordered bin assignments. The two exact Python counting procedures agree. The appendix separately checks the numerical inequalities in the integral proof.

The finite proof counts both orders of the positive ranks, then divides the number of distinct-rank assignments by two. Repeated positive ranks have a separate quadratic bound. The bin map uses one-based ranks in right-closed bins. The tail starts above the rounded-down cutoff. The asymptotic proof establishes boundedness and selects arbitrarily large near-limsup prefixes with explicit uniform error bounds.

Claude independently reviewed the mathematical inequalities, checked that the exact Lean statement matches the manuscript, reproduced the bin count, and rebuilt the proof with the pinned dependencies.

This record reports local kernel verification. The exact coefficient theorem has no registered Left to Solve target at publication time.

## Snapshot digests

| File | SHA-256 |
| --- | --- |
| `Asymptotic.lean` | `a1520868cf726ed4761ed2aa4f7144f4687d418b5f3ac3d07d77fc9f12e1de8d` |
| `Bounds.lean` | `d76e7d4d88794d4d3a637f9a647da478ef6230b51840ce6b0559a5acf7f33e69` |
| `Certificate.lean` | `0cc6b3605721532a50405171ccf40ce0fed5356f8bb1cc91f4075d114b049bb6` |
| `Finite.lean` | `205e6fad2fa2e2085683ccbd99404ee073c95d3d79112c0082fbb10e53309942` |
| `ForwardWitness.lean` | `1ae0d0e2c1929bde99fdfdd914bab8694d3e284d59265aea374c2809835c4338` |
| `Main.lean` | `d8afefa2674bfe95bf03070bf094f00fe70ed8e8ffd04a2457957a040a04ff21` |
| `verify.sh` | `d12b76bae30cdcba13b40f25e7cb64575a5879a767d884588b54217a45d42a8b` |
| `certificate.py` | `c83fdd0d8710fbcf590ac15150768915923d22cffaa4283f41ab7e22d527bb92` |
| `manuscript.tex` | `d89fe3c9e47d799e2338ca8f02acdc0cb6ea4c40c2126c0815ab443269fe5ca5` |
| `manuscript.pdf` | `91bddfe6cf39d9f5c2095d6117f84e43c2fc1995cbbe7c757f4c103963b2bd81` |

Compare these digests with `shasum -a 256` on the release files.
