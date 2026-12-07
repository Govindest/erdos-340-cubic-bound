module

public import CapSlack
public import Finite
public import Asymptotic

@[expose] public section

namespace MathLab.Sidon.Strong

/-- The strict midpoint cross multiplication is integral, so all active
    bins have one explicit rational amount of slack. -/
theorem cap_midpoint_uniform_gap (b : Fin 1499) :
    let R : ℝ := ((M - b.1 - 1 : ℕ) : ℝ) / M
    let q : ℝ := ((capNumerator b : ℝ) - 1/2) / 100000
    164/1000000 + 1/10^18 ≤ 3 * q * R^2 := by
  dsimp only
  have h := cap_midpoint_cross b
  have hp : 1 ≤ 2 * capNumerator b := by
    have := cap_numerator_pos b
    omega
  have h' : 2 * (100000 * 164 * M^2) + 1 ≤
      (2 * capNumerator b - 1) * (3 * 1000000 * (M-b-1)^2) := by omega
  have hc := (Nat.cast_le (α := ℝ)).mpr h'
  push_cast [Nat.cast_sub hp] at hc
  norm_num [M] at hc ⊢
  linarith only [hc]

/-- Uniform arithmetic bottleneck for the cap argument. An initial
    block of l low indices and h high indices would overshoot the
    whole triple budget when their normalized sizes meet these bounds. -/
theorem excess_rank_mass
    (m l h R q : ℝ)
    (hm : 10^22 ≤ m) (hl : 0 ≤ l)
    (hR : 0 ≤ R ∧ R ≤ 1)
    (hprefix : q*m - 1 ≤ l) (htail : R*m ≤ h-1)
    (hgap : 164/1000000 + 1/10^18 ≤ 3*q*R^2) :
    (164/1000000 + 1/10^22)*m^3 + 6*m < 3*l*h*(h-1) := by
  have hm0 : 0 ≤ m := by linarith
  have hp : 0 ≤ R*m := mul_nonneg hR.1 hm0
  have ht' : R*m ≤ h := by linarith
  have hmul := mul_le_mul htail ht' hp (by linarith : 0 ≤ h - 1)
  have hcount := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 3*l by positivity)
  have hlift := mul_le_mul_of_nonneg_right hprefix (sq_nonneg (R*m))
  have hgap' := mul_le_mul_of_nonneg_right hgap (show 0 ≤ m^3 by positivity)
  have hsmall := mul_le_mul_of_nonneg_right hR.2 hR.1
  have hsmall' := mul_le_mul_of_nonneg_right
    (show R^2 ≤ 1 by nlinarith only [hsmall]) (sq_nonneg m)
  have hbig := mul_le_mul_of_nonneg_right hm (sq_nonneg m)
  have hlin : m ≤ m^2 := by
    have hmul' := mul_nonneg hm0 (show 0 ≤ m-1 by linarith)
    nlinarith only [hmul']
  have hpos : 0 < m^2 := by positivity
  nlinarith only [hcount, hlift, hgap', hsmall', hbig, hlin, hpos]

#print axioms cap_midpoint_uniform_gap
#print axioms excess_rank_mass

/-- Turn a genuine high rank and a certified initial low block into an
    overshoot contradiction. Heights use the unshifted greedy Sidon sequence. -/
theorem cap_from_low_block (n r l : ℕ) (τ R q : ℝ)
    (hr : r ≤ n) (hm : 10^22 ≤ (n : ℝ)+1)
    (hR : 0 ≤ R ∧ R ≤ 1) (hrem : R*((n : ℝ)+1) ≤ (n : ℝ)-r)
    (hprefix : q*((n : ℝ)+1)-1 ≤ (l : ℝ))
    (hgap : 164/1000000 + 1/10^18 ≤ 3*q*R^2)
    (hheight : (1-164/1000000-1/10^22)*((n : ℝ)+1)^3
      ≤ 6*(g n : ℝ))
    (hlow : ∀ i < l, (g i : ℝ)/(g n : ℝ) ≤ τ) :
    (g r : ℝ)/(g n : ℝ) ≤ (1+τ)/2 := by
  let H := Finset.Icc r n
  have hH : H ⊆ Finset.range (n+1) := by
    intro j hj
    have h := (Finset.mem_Icc.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have hcard : (H.card : ℝ) = (n : ℝ)+1-r := by
    dsimp [H]
    rw [Nat.card_Icc, Nat.cast_sub (by omega : r ≤ n+1), Nat.cast_add, Nat.cast_one]
  have hmass := excess_rank_mass ((n : ℝ)+1) l H.card R q hm
    (by positivity) hR hprefix (by linarith only [hrem, hcard]) hgap
  by_contra! tooHigh
  have hp : 0 < (g n : ℝ) := by
    have hpos := mul_pos
      (by norm_num : (0 : ℝ) < 1-164/1000000-1/10^22)
      (pow_pos (by linarith only [hm] : (0 : ℝ) < (n : ℝ)+1) 3)
    linarith only [hpos,hheight]
  have hslots := overshootPairs n l H hH (fun i hi j hj => by
    have h1 := (div_le_iff₀ hp).mp (hlow i hi)
    have h2 := (lt_div_iff₀ hp).mp tooHigh
    have h3 : (g r : ℝ) ≤ g j := by
      exact_mod_cast g_strictMono.monotone (Finset.mem_Icc.mp hj).1
    have h4 : (g j : ℝ) ≤ g n := by
      exact_mod_cast g_strictMono.monotone (Finset.mem_Icc.mp hj).2
    refine ⟨g_strictMono.lt_iff_lt.mp (by exact_mod_cast
      (show (g i : ℝ) < g j by nlinarith only [h1,h2,h3,h4])), ?_⟩
    exact_mod_cast (show (g n : ℝ)+g i < g j+g j by nlinarith only [h1,h2,h3]))
  have hreal : (g n : ℝ) + (l : ℝ) * (H.card.choose 2 : ℕ) ≤
      (↑(n+1) : ℝ) + ((n+2).choose 3 : ℕ) := by exact_mod_cast hslots
  have hc2 := congrArg (fun t : ℝ => 3*(l : ℝ)*t) (choose2_real H.card)
  have hc3 := choose3_real (n+1)
  push_cast at hreal hc3
  have hN : (n : ℝ)+1 ≥ 6 := by linarith only [hm]
  nlinarith only [hreal, hc2, hc3, hN, hheight, hmass]

#print axioms cap_from_low_block

theorem active_rank_cap (n r : ℕ)
    (hr : r ≤ n) (hm : 10^22 ≤ (n : ℝ)+1)
    (hheight : (1-164/1000000-1/10^22)*((n : ℝ)+1)^3
      ≤ 6*(g n : ℝ))
    (hbase : ∀ i ≤ n, (g i : ℝ)/(g n : ℝ) ≤
      (((i : ℝ)+1)/((n : ℝ)+1))^3 + 3/10^22)
    (hactive : rankBin (n+1) (r+1) < 1499)
    (hcap : capNumerator (rankBin (n+1) (r+1)) < 100000) :
    (g r : ℝ)/(g n : ℝ) ≤
      (1+((capNumerator (rankBin (n+1) (r+1)) : ℝ)/100000)^3)/2 + 3/10^22 := by
  let b := rankBin (n+1) (r+1)
  let f : Fin 1499 := ⟨b, hactive⟩
  let c := capNumerator b
  let R : ℝ := ((M-b-1 : ℕ) : ℝ)/M
  let q : ℝ := ((c : ℝ)-1/2)/100000
  let l : ℕ := (2*c-1)*(n+1)/200000
  have hcn := cap_numerator_pos b
  have hcR : (0 : ℝ) < c := by exact_mod_cast hcn
  have hca : (c : ℝ) < 100000 := by exact_mod_cast hcap
  have hq : 0 ≤ q := by
    have h : (1 : ℝ) ≤ c := by exact_mod_cast hcn
    dsimp [q]
    linarith
  have hq' : q < 1 := by dsimp [q]; linarith
  have hqcap : q ≤ (c : ℝ)/100000 := by dsimp [q]; linarith
  have hRcast : ((M-b-1 : ℕ) : ℝ) = (M : ℝ)-b-1 := by
    have ha : b+1 ≤ M := by dsimp [M] at *; change b < 1499 at hactive; omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hR : 0 ≤ R ∧ R ≤ 1 := by
    refine ⟨by dsimp [R]; positivity, ?_⟩
    dsimp [R]
    rw [hRcast]
    norm_num [M]
    linarith
  have hrank := (rankBin_spec (m := n+1) (r := r+1) (b := b)
    (by omega) (by omega)).mp rfl
  have hrem : R*((n : ℝ)+1) ≤ (n : ℝ)-r := by
    have hh : ((r+1 : ℕ) : ℝ)*M ≤ ((b+1 : ℕ) : ℝ)*(n+1 : ℕ) := by
      exact_mod_cast hrank.2
    push_cast at hh
    dsimp [R]
    rw [hRcast]
    norm_num [M] at hh ⊢
    linarith only [hh]
  have hc2 : 1 ≤ 2*c := by omega
  have hl₁ : (2*c-1)*(n+1) < 200000*(l+1) := by
    dsimp [l]
    omega
  have hl₂ : l*200000 ≤ (2*c-1)*(n+1) := Nat.div_mul_le_self _ _
  have hl₁R := (Nat.cast_lt (α := ℝ)).mpr hl₁
  have hl₂R := (Nat.cast_le (α := ℝ)).mpr hl₂
  push_cast [Nat.cast_sub hc2] at hl₁R hl₂R
  have hprefix : q*((n : ℝ)+1)-1 ≤ (l : ℝ) := by
    dsimp [q]
    linarith only [hl₁R]
  have hwhole : (l : ℝ) ≤ q*((n : ℝ)+1) := by
    dsimp [q]
    linarith only [hl₂R]
  have hm0 : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hqm : q*((n : ℝ)+1) ≤ (n : ℝ)+1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq'.le) hm0.le]
  have hln : l ≤ n+1 := by
    exact_mod_cast hwhole.trans hqm
  have hlow : ∀ i < l, (g i : ℝ)/(g n : ℝ) ≤
      ((c : ℝ)/100000)^3 + 3/10^22 := by
    intro i hi
    have hi' : (i : ℝ)+1 ≤ l := by exact_mod_cast (show i+1 ≤ l by omega)
    have hratio := (div_le_iff₀ hm0).mpr (hi'.trans hwhole)
    have hcub := pow_le_pow_left₀ (by positivity : 0 ≤ ((i : ℝ)+1)/((n : ℝ)+1))
      (hratio.trans hqcap) 3
    linarith only [hcub, hbase i (by omega)]
  have hgap := cap_midpoint_uniform_gap f
  change 164/1000000 + 1/10^18 ≤ 3*q*R^2 at hgap
  have h := cap_from_low_block n r l _ R q hr hm hR hrem hprefix hgap hheight hlow
  change (g r : ℝ)/(g n : ℝ) ≤ (1+((c : ℝ)/100000)^3)/2 + 3/10^22
  linarith only [h]

#print axioms active_rank_cap

end MathLab.Sidon.Strong
