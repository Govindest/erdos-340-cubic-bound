# A cubic coefficient bound for the Mian–Chowla sequence

Let \(a_n\) be the one-based positive greedy Sidon sequence, starting at 1. The Lean proof establishes

$$
\limsup_{n\to\infty}\frac{6a_n}{n^3}<1-\frac{1}{200000}.
$$

To our knowledge, this improves Jia's published \(1/6\) cubic upper coefficient for \(a_n\). Jia's publisher abstract and the zbMATH review give \(a_n\le n^3/6+O(n^2)\). The relevant passage in Stöhr derives \(a_n\le(n-1)^3+1\). Novelty is provisional pending examination of Jia's full text and the surrounding material in Stöhr. This is an unrefereed research manuscript with a Lean-verified proof. The growth exponent asked for in Erdős Problem 340 remains open. [Jia publisher abstract](https://qfsf.cbpt.cnki.net/portal/journal/portal/client/paper/983ed88fd78ccdbc33c690df6ff1c7fe) · [zbMATH review 0657.10058](https://zbmath.org/0657.10058) · [Stöhr, original scan, p. 134](https://gdz.sub.uni-goettingen.de/fulltext/PPN243919689_0194/00000138) · [Erdős Problem 340](https://www.erdosproblems.com/340)

- [Manuscript PDF](manuscript.pdf) and [LaTeX source](manuscript.tex) give the finite counting proof and an independent integral proof of the same inequality.
- [Main.lean](Main.lean) contains the theorem MathLab.Sidon.tunedCoefficient. Its term at positive rank \(n\) is the pinned Finset.greedySidon at index \(n-1\).
- [Certificate.lean](Certificate.lean) proves the count of 2,060,104 bin assignments and lifts it to the finite rank bound.
- [Verification](VERIFICATION.md) records the statement and its axiom audit.

## Reproduce the proof

Use Elan and Python 3.8 or later. The proof imports only Lean modules from the checkout below and the modules in this repository. To prepare a fresh local dependency checkout, run from this repository.

~~~sh
git clone https://github.com/google-deepmind/formal-conjectures.git ../formal-conjectures
git -C ../formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd ../formal-conjectures && lake exe cache get && lake build 'FormalConjectures.ErdosProblems.«340»')
OMA_FC="$(cd ../formal-conjectures && pwd)" ./verify.sh
~~~

For an existing build at that revision, set OMA_FC to its absolute path and run the last command. The verifier builds the six proof modules in a temporary directory and runs the independent finite-count script. Compile manuscript.tex with a LaTeX engine. Its appendix includes executable exact checks for both mathematical proofs.

## Attribution and disclosure

Published by Govindest in MathLab. OpenAI Codex (gpt-6.2-sol) developed the mathematical argument, computation, and Lean formalization. A Codex subagent wrote the finite overshoot and upper-tail Lean lemmas. Anthropic Claude (Opus 5.5) independently reconstructed the argument, reproduced the counts, and rebuilt Lean. Models assisted with manuscript preparation and source checking. Govindest set the research direction and authorized publication.

The prefix and insertion helper lemmas were originally adapted from NoahPuckett-IO's cubic-exponent proof in Left to Solve PR #380. The source repository declares no license. The proof bodies in this release were reconstructed from the pinned definitions in Formal Conjectures and the lemmas in Mathlib. The verifier imports Formal Conjectures, an Apache-2.0 dependency, from a separate checkout. [NoahPuckett-IO's original PR](https://github.com/lefttosolve2/open-math-agents/pull/380)

## Palomar verification package

The compared theorem is the exact strict 5 ppm coefficient improvement for the positive, one-based Mian–Chowla sequence. The Challenge spells out the pinned Sidon definitions, and the Solution exposes the Lean proof of the original statement. The 164 ppm arithmetic result is outside this verification package.

Govind Ramanan directed the MathLab research and verification program. AI agents contributed substantively to mathematical derivation, source comparison, Lean formalization and verification. The source retains the Formal Conjectures notice and Left to Solve PR #380 attribution.

Apache-2.0 applies to the original MathLab-owned Lean proof code and proof wrappers in this snapshot. The included Formal Conjectures excerpt retains its own Apache-2.0 notice, and existing third-party notices remain in force. This code license grant does not change the license of the manuscript or other research materials.
