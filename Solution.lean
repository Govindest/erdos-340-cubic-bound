module

public import Theorem164

public section

namespace Erdos340Palomar
theorem strict_coefficient_bound :
    Filter.limsup (fun n : ℕ => 6 * (Finset.greedySidon (n-1) : ℝ) / (n : ℝ)^3)
      Filter.atTop < 1 - (164 : ℝ)/1000000 := MathLab.Sidon.Strong.coefficient_164
end Erdos340Palomar
#print axioms Erdos340Palomar.strict_coefficient_bound
