module

public import StrongCertificate

@[expose] public section

/-! Rank-bin arithmetic for the 164 ppm cap. -/

namespace MathLab.Sidon.Strong

theorem cap_midpoint_cross : ∀ b : Fin 1499,
    2 * (100000 * 164 * M^2) <
      (2 * capNumerator b - 1) * (3 * 1000000 * (M-b-1)^2) := by
  decide +kernel

theorem cap_denominator_pos (b : Fin 1499) : 0 < M - b.1 - 1 := by
  have hb := b.isLt
  simp [M]
  omega

theorem cap_numerator_pos (b : ℕ) : 0 < capNumerator b := by
  simp [capNumerator]

theorem cap_midpoint (b : Fin 1499) :
    let R : ℝ := ((M - b.1 - 1 : ℕ) : ℝ)
    let q : ℝ := ((capNumerator b : ℝ) - 1/2) / 100000
    164/1000000 < 3 * q * (R / (M : ℝ))^2 ∧
      q < (capNumerator b : ℝ) / 100000 := by
  dsimp only
  have h := cap_midpoint_cross b
  have hp : 1 ≤ 2 * capNumerator b := by
    have := cap_numerator_pos b
    omega
  have hR : (0 : ℝ) < ((M-b.1-1 : ℕ) : ℝ) := by
    exact_mod_cast cap_denominator_pos b
  have hc := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast [Nat.cast_sub hp] at hc
  constructor
  · norm_num [M] at hc ⊢
    linarith only [hc]
  · linarith

/-- A strict top-tail witness maps to an admissible certificate triple. -/
theorem triple_mem_of_envelopes {i j k : ℕ} (hi : i < M) (hj : j < M) (hk : k < M)
    (hij : i ≤ j) (hik : i ≤ k)
    {lo x y e : ℝ} (he : 3*e ≤ 1 / (scale : ℝ))
    (hl : (lower i : ℝ) / scale - e ≤ lo)
    (hx : x ≤ (upper j : ℝ) / scale + e)
    (hy : y ≤ (upper k : ℝ) / scale + e)
    (hw : 187/250 < x + y - lo) :
    (j,k,i) ∈ feasibleBins := by
  rw [mem_feasibleBins]
  refine ⟨hj, hk, hi, hij, hik, ?_⟩
  have h : (threshold : ℝ) + lower i ≤ (upper j : ℝ) + upper k := by
    norm_num [scale, threshold, M] at hl hx hy he ⊢
    linarith only [hl, hx, hy, he, hw]
  exact_mod_cast h

def rankBin (m r : ℕ) : ℕ := (r * M - 1) / m

theorem rankBin_mono (m : ℕ) : Monotone (rankBin m) := by
  intro a b hab
  unfold rankBin
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hab) _)

theorem rankBin_lt {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m) :
    rankBin m r < M := by
  unfold rankBin
  rw [Nat.div_lt_iff_lt_mul hm]
  have h₁ := Nat.mul_le_mul_right M hrm
  have h₂ : 0 < r * M := Nat.mul_pos hr (by norm_num [M])
  rw [Nat.mul_comm M m]
  omega

theorem rankBin_spec {m r b : ℕ} (hm : 0 < m) (hr : 0 < r) :
    rankBin m r = b ↔ b*m < r*M ∧ r*M ≤ (b+1)*m := by
  have hR : 0 < r * M := Nat.mul_pos hr (by norm_num [M])
  unfold rankBin
  calc
    (r * M - 1) / m = b ↔
        b ≤ (r * M - 1) / m ∧ (r * M - 1) / m < b+1 := by omega
    _ ↔ _ := by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.le_div_iff_mul_le hm]
      omega

theorem rankBin_card (m b : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 m).filter (fun r => rankBin m r = b)).card ≤ m/M+1 := by
  have hp : 0 < M := by decide
  let lo := b*m/M
  let hi := (b+1)*m/M
  have hsub :
      (Finset.Icc 1 m).filter (fun r => rankBin m r = b) ⊆ Finset.Ioc lo hi := by
    intro r hr
    obtain ⟨hr, hbin⟩ := Finset.mem_filter.mp hr
    have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
    obtain ⟨hl, hu⟩ := (rankBin_spec hm hr0).mp hbin
    exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr hl,
      (Nat.le_div_iff_mul_le hp).mpr hu⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at h
  refine h.trans ?_
  dsimp [lo, hi]
  rw [Nat.add_mul, Nat.one_mul]
  norm_num [M]
  omega

#print axioms cap_midpoint
#print axioms triple_mem_of_envelopes
#print axioms rankBin_lt
#print axioms rankBin_spec
#print axioms rankBin_card

end MathLab.Sidon.Strong
