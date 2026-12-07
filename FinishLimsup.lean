module

public import Mathlib

@[expose] public section

namespace MathLab.Sidon.Strong

theorem exact_positive_margin :
    (1 - (187 : ℚ) / 250) * (1 - (164 : ℚ) / 1000000) -
      3 * (283434636 : ℚ) / 1500^3 = 629 / 37500000 := by
  norm_num

/-- Normalize the finite tail cover and absorb the prefix, diagonal and bin-width errors. -/
theorem normalized_tail_of_coverage (m N : ℝ) (hm : 10^12 ≤ m)
    (hcover : 2 * (1 - 187 / 250) * N ≤
      2*m + 2*m^2 + 283434636*(m/1500+1)^3) :
    (1 - 187 / 250) * (6*N/m^3) ≤ 3*283434636 / 1500^3 + 1/10^6 := by
  have hm0 : 0 < m := by linarith
  have hm3 : 0 < m^3 := pow_pos hm0 _
  have hbin : m/1500 + 1 ≤ m*(1/1500 + 1/10^12) := by
    nlinarith only [hm]
  have hcube := pow_le_pow_left₀ (show 0 ≤ m/1500 + 1 by positivity) hbin 3
  rw [mul_pow] at hcube
  have hscaled := mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 3*283434636)
  have herr : 6*m + 6*m^2 ≤ m^3 / (2*10^6) := by
    have h1 : m ≤ m^2 := by nlinarith only [mul_nonneg hm0.le (show 0 ≤ m-1 by linarith)]
    have h2 := mul_nonneg (sq_nonneg m) (show 0 ≤ m-24000000 by linarith)
    nlinarith only [h1, h2]
  have hconst : (3*283434636 : ℝ)*(1/1500+1/10^12)^3 ≤
      3*283434636 / 1500^3 + 1/(2*10^6) := by norm_num
  have hconst' := mul_le_mul_of_nonneg_right hconst hm3.le
  calc
    (1 - 187 / 250) * (6*N/m^3) = (6*(1 - 187/250)*N)/m^3 := by ring
    _ ≤ 3*283434636 / 1500^3 + 1/10^6 :=
      (div_le_iff₀ hm3).mpr (by nlinarith only [hcover, hscaled, herr, hconst'])

/-- The limiting contradiction once the rank-dependent tail estimate has been proved.
The upper estimate needs to hold only at a sufficiently large near-limsup prefix. -/
theorem limsup_164_of_near_tail (rho : ℕ → ℝ)
    (goodPrefix : ℕ → Prop)
    (hprefix : ∀ N : ℕ, ∃ n ≥ N,
      Filter.limsup rho Filter.atTop - 1 / 10^22 < rho n ∧ goodPrefix n)
    (htail : ∀ᶠ n in Filter.atTop,
      goodPrefix n → 1 - 164 / (1000000 : ℝ) - 1 / 10^22 < rho n →
        (1 - 187 / (250 : ℝ)) * rho n ≤ 3 * 283434636 / (1500 : ℝ)^3 + 1 / 10^6) :
    Filter.limsup rho Filter.atTop < 1 - 164 / (1000000 : ℝ) := by
  by_contra! hl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
  obtain ⟨n, hn, hnear, hgood⟩ := hprefix N
  have hlarge : 1 - 164 / (1000000 : ℝ) - 1 / 10^22 < rho n := by linarith
  have h := hN n hn hgood hlarge
  linarith only [h, hlarge]

#print axioms exact_positive_margin
#print axioms limsup_164_of_near_tail

end MathLab.Sidon.Strong
