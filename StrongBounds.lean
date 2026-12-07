module

public import Bounds

@[expose] public section

/-! Explicit, uniform errors for the 164 ppm rank bounds. -/

namespace MathLab.Sidon.Strong

noncomputable def delta : ℝ := 164/1000000
noncomputable def epsilon : ℝ := 1/10000000000000000000000

theorem m_pos {m : ℕ} (hm : 10000000000000000000000 ≤ m) : 0 < (m : ℝ) := by
  exact_mod_cast (show 0 < m by omega)

theorem inv_small {m : ℕ} (hm : 10000000000000000000000 ≤ m) :
    1 / (m : ℝ) ≤ epsilon := by
  exact one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hm : (10000000000000000000000 : ℝ) ≤ m)

theorem prefix_error {m : ℕ} (hm : 10000000000000000000000 ≤ m) :
    6 * (m : ℝ) ≤ epsilon * (m : ℝ)^3 := by
  have hmR : (10000000000000000000000 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : 6 * (10000000000000000000000 : ℝ) ≤ (m : ℝ)^2 := by
    nlinarith only [hmR,
      mul_nonneg (show 0 ≤ (m : ℝ)-10000000000000000000000 by linarith)
        (show 0 ≤ (m : ℝ)+10000000000000000000000 by positivity)]
  have h := mul_le_mul_of_nonneg_right hsq (m_pos hm).le
  unfold epsilon
  linarith

private theorem height_norm' {m : ℕ} (hm : 0 < (m : ℝ)) (r : ℕ) :
    (a r : ℝ) / a m * rho m = 6 * (a r : ℝ) / (m : ℝ)^3 := by
  have ha : 0 < (a m : ℝ) := by exact_mod_cast a_pos m
  unfold rho
  field_simp

theorem envelopes {m : ℕ} {L : ℝ}
    (hm : 10000000000000000000000 ≤ m)
    (hL : 1 - delta ≤ L) (hy : L - epsilon < rho m)
    (hupper : ∀ r ≤ m, 6 * (a r : ℝ) ≤
      L * (r : ℝ)^3 + epsilon * (m : ℝ)^3)
    {r : ℕ} (hr : 0 < r) (hrm : r ≤ m) :
    let t := ((r : ℝ)/m)^3
    (a r : ℝ)/a m ≤ t + 3*epsilon ∧
      (t-delta)/(2*(1-delta)) - 3*epsilon ≤ (a r : ℝ)/a m := by
  let t := ((r : ℝ)/m)^3
  change (a r : ℝ)/a m ≤ t + 3*epsilon ∧
      (t-delta)/(2*(1-delta)) - 3*epsilon ≤ (a r : ℝ)/a m
  have hmR := m_pos hm
  have hm3 : 0 < (m : ℝ)^3 := by positivity
  have hrmR : (r : ℝ) ≤ m := by exact_mod_cast hrm
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    have h : (r : ℝ)/m ≤ 1 := (div_le_iff₀ hmR).mpr (by simpa)
    dsimp [t]
    simpa using pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ)/m) h 3
  have ht : t * (m : ℝ)^3 = (r : ℝ)^3 := by
    dsimp [t]
    rw [div_pow, div_mul_cancel₀ _ hm3.ne']
  have hY : (99/100 : ℝ) ≤ rho m := by simp only [delta, epsilon] at hL hy; linarith
  have hY0 : 0 < rho m := by linarith
  have hn := height_norm' hmR r
  constructor
  · have h₁ : 6*(a r : ℝ)/(m : ℝ)^3 ≤ L*t+epsilon := by
      apply (div_le_iff₀ hm3).mpr
      have hh := hupper r hrm
      rw [← ht] at hh
      linarith
    apply le_of_mul_le_mul_right _ hY0
    rw [hn]
    have h₂ := mul_le_mul_of_nonneg_right (show L ≤ rho m + epsilon by linarith) ht0
    have h₃ := mul_le_mul_of_nonneg_left ht1 (show (0 : ℝ) ≤ epsilon by norm_num [epsilon])
    have h₄ := mul_le_mul_of_nonneg_left hY (show 0 ≤ 3 * epsilon by norm_num [epsilon])
    nlinarith only [h₁, h₂, h₃, h₄, show 0 ≤ epsilon by norm_num [epsilon]]
  · have hs := suffix_real hr hrm
    have herr : (5*(m : ℝ)+r)/(m : ℝ)^3 ≤ epsilon := by
      exact (div_le_iff₀ hm3).2 (by linarith [prefix_error hm])
    have hcut : rho m - 1 + t - (5*(m : ℝ)+r)/(m : ℝ)^3 ≤
        2*((a r : ℝ)/a m)*rho m := by
      rw [mul_assoc, hn, ← mul_div_assoc]
      apply (le_div_iff₀ hm3).2
      rw [sub_mul, add_mul, sub_mul, ht, div_mul_cancel₀ _ hm3.ne',
        rho, div_mul_cancel₀ _ hm3.ne']
      linarith
    let B := (t-delta)/(2*(1-delta))
    have hB : 2*(1-delta)*B = t-delta := by
      dsimp [B]
      field_simp [show (1-delta : ℝ) ≠ 0 by norm_num [delta]]
    have hB1 : 2*B ≤ 1 := by
      have hb := hB
      unfold delta at hb
      linarith only [hb, ht1]
    have hB0 : -(1/100 : ℝ) ≤ 2*B := by
      have hb := hB
      unfold delta at hb
      linarith only [hb, ht0]
    have h₁ := mul_le_mul_of_nonneg_right
      (show -epsilon ≤ rho m-(1-delta) by linarith)
      (show 0 ≤ 1-2*B by linarith)
    have h₂ := mul_le_mul_of_nonneg_left
      (show 1-2*B ≤ (2 : ℝ) by linarith) (show 0 ≤ epsilon by norm_num [epsilon])
    have h₃ := mul_le_mul_of_nonneg_left hY (show 0 ≤ 6*epsilon by norm_num [epsilon])
    change B-3*epsilon ≤ _
    apply le_of_mul_le_mul_right _ hY0
    nlinarith only [hcut, herr, h₁, h₂, h₃, hB, show 0 ≤ epsilon by norm_num [epsilon]]

#print axioms envelopes

end MathLab.Sidon.Strong
