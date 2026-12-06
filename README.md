# A cubic coefficient bound for the Mian–Chowla sequence

Let \(a_n\) be the one-based positive greedy Sidon sequence, starting at 1. The Lean proof establishes

$$
\limsup_{n\to\infty}\frac{6a_n}{n^3}<1-\frac{1}{200000}.
$$

To our knowledge, this improves Jia's published \(1/6\) cubic upper coefficient for \(a_n\). Jia's publisher abstract and the zbMATH review give \(a_n\le n^3/6+O(n^2)\). The relevant passage in Stöhr derives \(a_n\le(n-1)^3+1\). Novelty is provisional pending examination of Jia's full text and the surrounding material in Stöhr. This is an unrefereed research manuscript with a Lean-verified proof. The growth exponent asked for in Erdős Problem 340 remains open. [Jia publisher abstract](https://qfsf.cbpt.cnki.net/portal/journal/portal/client/paper/983ed88fd78ccdbc33c690df6ff1c7fe) · [zbMATH review 0657.10058](https://zbmath.org/0657.10058) · [Stöhr, original scan, p. 134](https://gdz.sub.uni-goettingen.de/fulltext/PPN243919689_0194/00000138) · [Erdős Problem 340](https://www.erdosproblems.com/340)

The [mathematical manuscript](https://github.com/Govindest/erdos-340-cubic-bound/blob/253c277cb7b1a39d5a8b5022c00a768c3bcdc3d1/manuscript.pdf) and its original research artifacts are cited externally. This snapshot contains the standalone Lean formalization, the root Comparator configuration, and the files needed to build the proof with pinned dependencies.

## Attribution and disclosure

Published by Govindest in MathLab. OpenAI Codex (gpt-6.2-sol) developed the mathematical argument, computation, and Lean formalization. A Codex subagent wrote the finite overshoot and upper-tail Lean lemmas. Anthropic Claude (Opus 5.5) independently reconstructed the argument, reproduced the counts, and rebuilt Lean. Models assisted with manuscript preparation and source checking. Govindest set the research direction and authorized publication.

The prefix and insertion helper lemmas were originally adapted from NoahPuckett-IO's cubic-exponent proof in Left to Solve PR #380. The source repository declares no license. The proof bodies in this release were reconstructed from the pinned definitions in Formal Conjectures and the lemmas in Mathlib. The source retains the notices for the included Apache-2.0 Formal Conjectures excerpt. [NoahPuckett-IO's original PR](https://github.com/lefttosolve2/open-math-agents/pull/380)

## Palomar verification package

The compared theorem is the exact strict 5 ppm coefficient improvement for the positive, one-based Mian–Chowla sequence. The Challenge spells out the pinned Sidon definitions, and the Solution exposes the Lean proof of the original statement. The 164 ppm arithmetic result is outside this verification package.

Govind Ramanan directed the MathLab research and verification program. AI agents contributed substantively to mathematical derivation, source comparison, Lean formalization and verification. The source retains the Formal Conjectures notice and Left to Solve PR #380 attribution.

The Lean package in this snapshot is distributed under Apache-2.0. The included Formal Conjectures excerpt retains its original Apache-2.0 notice. The linked manuscript and auxiliary research artifacts are outside this snapshot and remain under their existing terms.
