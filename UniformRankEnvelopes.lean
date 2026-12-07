module

public import RankCapBudget
public import StrongBounds

@[expose] public section

namespace MathLab.Sidon.Strong

theorem ceilDiv_upper_envelope (a d : ℕ) (hd : 0 < d) :
    a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have hm := Nat.mod_lt (a+d-1) hd
  have hp := Nat.mod_add_div (a+d-1) d
  rw [Nat.mul_comm d] at hp
  omega

set_option maxHeartbeats 2000000 in
theorem uniform_rank_envelopes (n : ℕ) (L : ℝ)
    (hm : 10^22 ≤ n+1)
    (hL : 1 - delta ≤ L)
    (hy : L - epsilon < rho (n+1))
    (hupper : ∀ r ≤ n+1, 6 * (a r : ℝ) ≤ L*(r : ℝ)^3 + epsilon*((n : ℝ)+1)^3) :
    ∀ r ≤ n, let b := rankBin (n+1) (r+1)
      (lower b : ℝ)/scale - 3/10^22 ≤ (g r : ℝ)/(g n : ℝ) ∧
      (g r : ℝ)/(g n : ℝ) ≤ (upper b : ℝ)/scale + 3/10^22 := by
  have hmR : (10^22 : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hm
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hheight : (1-164/1000000-1/10^22)*((n : ℝ)+1)^3 ≤ 6*(g n : ℝ) := by
    have h : (1-164/1000000-1/10^22 : ℝ) ≤ rho (n+1) := by
      unfold delta at hL
      unfold epsilon at hy
      norm_num at hy ⊢
      linarith
    simp only [rho, a, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    exact (le_div_iff₀ (pow_pos hp 3)).mp h
  have base (r : ℕ) (hr : r ≤ n) :
      (g r : ℝ)/(g n : ℝ) ≤ (((r : ℝ)+1)/((n : ℝ)+1))^3 + 3/10^22 ∧
      ((((r : ℝ)+1)/((n : ℝ)+1))^3 - 164/1000000)/(2*(1-164/1000000)) - 3/10^22
        ≤ (g r : ℝ)/(g n : ℝ) := by
    have h := envelopes hm hL hy (by simpa using hupper)
      (show 0 < r+1 by omega) (show r+1 ≤ n+1 by omega)
    have heq : (10 : ℝ)^22 = 10000000000000000000000 := by norm_num
    simpa [a, delta, epsilon, div_eq_mul_inv, heq] using h
  intro r hr
  let b := rankBin (n+1) (r+1)
  change (lower b : ℝ)/scale - 3/10^22 ≤ (g r : ℝ)/(g n : ℝ) ∧
    (g r : ℝ)/(g n : ℝ) ≤ (upper b : ℝ)/scale + 3/10^22
  have spec := (rankBin_spec (m := n+1) (r := r+1) (b := b)
    (by omega) (by omega)).mp rfl
  have lb : (b : ℝ)/M ≤ ((r : ℝ)+1)/((n : ℝ)+1) := by
    have h : (b : ℝ)*(n+1 : ℕ) ≤ ((r+1 : ℕ) : ℝ)*M := by
      exact_mod_cast spec.1.le
    have hM : (0 : ℝ) < M := by norm_num [M]
    rw [div_le_div_iff₀ hM hp]
    simpa [mul_comm] using h
  have ub : ((r : ℝ)+1)/((n : ℝ)+1) ≤ ((b : ℝ)+1)/M := by
    have h : ((r+1 : ℕ) : ℝ)*M ≤ ((b+1 : ℕ) : ℝ)*(n+1 : ℕ) := by
      exact_mod_cast spec.2
    rw [div_le_div_iff₀ hp (by norm_num [M] : (0 : ℝ) < M)]
    simpa [mul_comm] using h
  have upperCube := pow_le_pow_left₀ (by positivity : 0 ≤ ((r : ℝ)+1)/((n : ℝ)+1)) ub 3
  have lowerCube := pow_le_pow_left₀ (by positivity : 0 ≤ (b : ℝ)/M) lb 3
  constructor
  · by_cases h : 1000000*b^3 ≤ 164*M^3
    · have h0 : 0 ≤ (g r : ℝ)/(g n : ℝ) := by positivity
      simp only [lower, Nat.sub_eq_zero_of_le h, Nat.zero_div, Nat.cast_zero, zero_div]
      linarith only [h0]
    · have hf : lower b * 999836 ≤ 1000000*b^3-164*M^3 :=
        Nat.div_mul_le_self _ _
      have hR := (Nat.cast_le (α := ℝ)).mpr hf
      push_cast [Nat.cast_sub (le_of_not_ge h)] at hR
      have hb := (base r hr).2
      norm_num [scale,M] at hR hb lowerCube ⊢
      linarith only [hR, hb, lowerCube]
  · unfold upper
    dsimp only
    have hpoly : (g r : ℝ)/(g n : ℝ) ≤
        (2*(↑(b+1) : ℝ)^3)/scale + 3/10^22 := by
      norm_num [M,scale] at upperCube ⊢
      push_cast at upperCube ⊢
      linarith only [upperCube, (base r hr).1]
    split
    · rename_i hactive
      rw [Nat.cast_min]
      rw [← min_div_div_right (by norm_num [scale,M]), ← min_add_add_right]
      apply le_min
      · push_cast
        simpa using hpoly
      · have hc := active_rank_cap n r hr hmR hheight (fun i hi => (base i hi).1)
          (by have hh := hactive.1; norm_num [M] at hh; omega) hactive.2
        change (g r : ℝ)/(g n : ℝ) ≤
          (1+((capNumerator b : ℝ)/100000)^3)/2 + 3/10^22 at hc
        have hd := ceilDiv_upper_envelope (M^3*capNumerator b^3) (100000^3) (by decide)
        have hD := (Nat.cast_le (α := ℝ)).mpr hd
        push_cast at hD ⊢
        norm_num [scale,M] at hD ⊢
        linarith only [hc,hD]
    · push_cast
      simpa using hpoly

#print axioms uniform_rank_envelopes

end MathLab.Sidon.Strong
