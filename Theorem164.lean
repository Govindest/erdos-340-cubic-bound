module

public import Assemble164
public import FullCount

@[expose] public section

namespace MathLab.Sidon.Strong

/-- The strict 164 parts-per-million improvement for the normalized cubic
    limsup of the one-based positive Mian–Chowla greedy Sidon sequence. -/
theorem coefficient_164 :
    Filter.limsup (fun n : ℕ => 6 * (Finset.greedySidon (n-1) : ℝ) / (n : ℝ)^3)
      Filter.atTop < 1 - (164 : ℝ)/1000000 :=
  coefficient_164_of_count feasibleBins_card_exact

#print axioms coefficient_164

end MathLab.Sidon.Strong
