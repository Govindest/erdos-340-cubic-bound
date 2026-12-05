module

public import Asymptotic

@[expose] public section

/-! Explicit error bounds for a large prefix near the upper limit. -/

namespace MathLab.Sidon
open Filter

theorem a_pos (r : ℕ) : 0 < a r := by
  have hg := g_strictMono.monotone (Nat.zero_le (r - 1))
  rw [g_zero] at hg
  exact hg

private lemma height_norm (n r : ℕ) (hn : 0 < n) :
    (a r : ℝ) / a n * rho n = 6 * (a r : ℝ) / (n : ℝ)^3 := by
  have hp : (0 : ℝ) < a n := by exact_mod_cast a_pos n
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rho
  field_simp

theorem tiny_rank_error {n : ℕ} (hn : 1000000000 ≤ n) :
    0 < (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 / 1000000000 := by
  have hr : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by linarith, one_div_le_one_div_of_le (by norm_num) hr⟩

theorem explicit_rank_bounds {n : ℕ} {L : ℝ}
    (hn : 1000000000 ≤ n)
    (hL : 1 - 1/200000 ≤ L)
    (hnear : L - 1/10000000000 < rho n)
    (hupper : ∀ r ≤ n, 6 * (a r : ℝ) ≤
      L * (r : ℝ)^3 + (n : ℝ)^3 / 10000000000) :
    ∀ r, 0 < r → r ≤ n →
      (a r : ℝ) / a n ≤ ((r : ℝ) / n)^3 + 1/100000000 ∧
      ((r : ℝ) / n)^3 / 2 - 1/200000 - 1/100000000 ≤ (a r : ℝ) / a n := by
  intro r hr hrn
  obtain ⟨hnR, hsmall⟩ := tiny_rank_error hn
  have hpow : 0 < (n : ℝ)^3 := by positivity
  have hrnR : (r : ℝ) ≤ n := by exact_mod_cast hrn
  let t : ℝ := ((r : ℝ) / n)^3
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    have h : (r : ℝ) / n ≤ 1 := (div_le_iff₀ hnR).mpr (by simpa)
    dsimp [t]
    simpa using (pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ) / n) h 3)
  have ht : t * (n : ℝ)^3 = (r : ℝ)^3 := by
    dsimp [t]
    rw [div_pow, div_mul_cancel₀ _ hpow.ne']
  have hy : (9999/10000 : ℝ) ≤ rho n := by linarith
  have hy0 : 0 < rho n := by linarith
  have hnorm := height_norm n r (by omega)
  have hrealUpper : 6 * (a r : ℝ) / (n : ℝ)^3 ≤ L * t + 1/10000000000 := by
    apply (div_le_iff₀ hpow).mpr
    have hh := hupper r hrn
    rw [← ht] at hh
    linarith
  have hnormUpper : (a r : ℝ) / a n * rho n ≤
      (t + 1/100000000) * rho n := by
    have hx := mul_le_mul_of_nonneg_right
      (show L ≤ rho n + 1/10000000000 by linarith) ht0
    rw [hnorm]
    linarith
  constructor
  · exact le_of_mul_le_mul_right hnormUpper hy0
  · have htail := suffix_real hr hrn
    have herr : (5*(n : ℝ)+r) / (n : ℝ)^3 ≤ 1/10000000000 := by
      have hnBig : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
      have hh : (1000000000 : ℝ) * n ≤ (n : ℝ)^2 := by nlinarith
      have hh' := mul_le_mul_of_nonneg_right hh hnR.le
      apply (div_le_iff₀ hpow).mpr
      have hAux : (1 : ℝ) ≤ n := by linarith
      have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
      nlinarith
    have hnormLower : rho n - 1 + t - (5*(n : ℝ)+r) / (n : ℝ)^3 ≤
        2 * ((a r : ℝ) / a n) * rho n := by
      rw [mul_assoc, hnorm]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hpow).2 ?_
      -- All five terms have the same positive denominator.
      rw [sub_mul, add_mul, sub_mul, ht, div_mul_cancel₀ _ hpow.ne',
        rho, div_mul_cancel₀ _ hpow.ne']
      linarith
    have hneg : -(1/200000 + 1/10000000000 : ℝ) ≤
        (rho n - 1) * (1 - t) := by
      have h1 := mul_le_mul_of_nonneg_right
        (show -(1/200000 + 1/10000000000 : ℝ) ≤ rho n - 1 by linarith)
        (show 0 ≤ 1-t by linarith)
      nlinarith
    apply le_of_mul_le_mul_right _ hy0
    nlinarith [mul_nonneg (show 0 ≤ rho n - 9999/10000 by linarith)
      (show 0 ≤ (1/200000 + 1/100000000 : ℝ) by norm_num)]

theorem normalized_bin_ends {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (rankBin n r : ℝ) / 300 ≤ (r : ℝ) / n ∧
    (r : ℝ) / n ≤ ((rankBin n r : ℝ) + 1) / 300 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := rankBin_bounds hn hr
  have hl' : (rankBin n r : ℝ) * n ≤ 300 * r := by exact_mod_cast hl.le
  have hu' : (300 : ℝ) * r ≤ ((rankBin n r : ℝ)+1) * n := by exact_mod_cast hu
  constructor
  · apply (div_le_div_iff₀ (by norm_num) hn').2
    linarith
  · apply (div_le_div_iff₀ hn' (by norm_num)).2
    linarith

end MathLab.Sidon
