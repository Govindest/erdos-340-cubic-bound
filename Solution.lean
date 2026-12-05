module

public import Main

public section

namespace Erdos340Palomar
theorem strict_coefficient_bound :
    Filter.limsup (fun n : ℕ => 6 * (Finset.greedySidon (n-1) : ℝ) / (n : ℝ)^3)
      Filter.atTop < 1 - (1 : ℝ)/200000 :=
  MathLab.Sidon.tunedCoefficient
end Erdos340Palomar
#print axioms Erdos340Palomar.strict_coefficient_bound
