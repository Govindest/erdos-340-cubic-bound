module

public import Bounds
public import Finite

@[expose] public section

/-! Kernel-checked strict cubic coefficient bound for the positive Mian–Chowla sequence. -/

namespace MathLab.Sidon
open Filter

private theorem a_succ (r : ℕ) : a (r + 1) = g r := by
  change g (r + 1 - 1) = g r
  rw [Nat.add_sub_cancel]

private def highRanks (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun i => 5017 * g n < 10000 * g i)

private theorem highRanks_iff {n i : ℕ} :
    i ∈ highRanks n ↔ i ≤ n ∧ (5017 / 10000 : ℝ) < (g i : ℝ) / g n := by
  have hn : (0 : ℝ) < g n := by
    have h := a_pos (n+1)
    simpa only [a_succ] using (show (0 : ℝ) < a (n+1) by exact_mod_cast h)
  simp only [highRanks, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [lt_div_iff₀ hn]
  have hcast : (5017 * g n < 10000 * g i) ↔
      (5017 : ℝ) * g n < 10000 * (g i : ℝ) := by exact_mod_cast Iff.rfl
  rw [hcast]
  constructor <;> rintro ⟨hi,h⟩ <;> exact ⟨hi,by linarith⟩

private theorem predIndex_real {n : ℕ} (hn : 1000000000 ≤ n) :
    (5 : ℝ) * n ≤ (n : ℝ)^3 / 10000000000 := by
  have h : (1000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 ≤ (n : ℝ) := by positivity
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 1000000000 by linarith)
    (show 0 ≤ (n : ℝ)^2 + 1000000000*n by positivity)]

set_option maxRecDepth 3000 in
private theorem no_many_high (n : ℕ)
    (hn : 1000000000 ≤ n+1)
    (hheight : 1 - 1/200000 - 1/10000000000 ≤ rho (n+1))
    (hupper : ∀ r, 0 < r → r ≤ n+1 →
      (a r : ℝ) / a (n+1) ≤ ((r : ℝ) / (↑(n+1) : ℝ))^3 + 1/100000000) :
    ((highRanks n).card : ℝ) ≤ (↑(n+1) : ℝ) / 290 := by
  let m : ℕ := n + 1
  let l : ℕ := 3 * m / 20
  let H : Finset ℕ := highRanks n
  have hmR : (1000000000 : ℝ) ≤ m := by exact_mod_cast hn
  have hm : (0 : ℝ) < m := by linarith
  have hm3 : (0 : ℝ) < (m : ℝ)^3 := by positivity
  have hH : H ⊆ Finset.range (n+1) := Finset.filter_subset _ _
  have hN : (0 : ℝ) < g n := by
    have h : (0 : ℝ) < a (n+1) := by exact_mod_cast a_pos (n+1)
    simpa only [a_succ] using h
  have hlo : ∀ i < l, (g i : ℝ) / g n < 34 / 10000 := by
    intro i hi
    have hsmall : 20 * (i+1) ≤ 3*m := by dsimp [l] at hi; omega
    have hreal : 20 * (↑(i+1) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hsmall
    have hratio : (↑(i+1) : ℝ) / m ≤ 3 / 20 := (div_le_iff₀ hm).mpr (by linarith)
    have hcube : ((↑(i+1) : ℝ)/m)^3 ≤ (3/20 : ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) hratio 3
    have hu := hupper (i+1) (by omega) (show i+1 ≤ n+1 by dsimp [m] at hsmall; omega)
    simp only [a_succ] at hu
    change (g i : ℝ)/g n ≤ ((↑(i+1) : ℝ)/m)^3 + 1/100000000 at hu
    linarith
  have hslots := overshootPairs n l H hH (fun i hi j hj => by
    have hlow := hlo i hi
    have hhigh := (highRanks_iff.mp hj).2
    have hil := (div_lt_iff₀ hN).mp hlow
    have hjl := (lt_div_iff₀ hN).mp hhigh
    have hgi : (g i : ℝ) < g j := by linarith
    exact ⟨g_strictMono.lt_iff_lt.mp (by exact_mod_cast hgi), by
      have hh : (g n : ℝ) + g i < g j + g j := by linarith
      exact_mod_cast hh⟩)
  have hslotsR : (g n : ℝ) + (l : ℝ) * (H.card.choose 2 : ℕ) ≤
      (m : ℝ) + ((m+1).choose 3 : ℕ) := by
    exact_mod_cast hslots
  have hlimit := choose3_real m
  have hbudget : 6*(g n : ℝ) + 6*(l : ℝ)*(H.card.choose 2 : ℕ) ≤ (m : ℝ)^3+5*m := by
    linarith
  have hl : (149 / 1000 : ℝ) * m ≤ l := by
    have h : 3*m ≤ 20*l+19 := by dsimp [l]; omega
    have hr : 3*(m : ℝ) ≤ 20*(l : ℝ)+19 := by exact_mod_cast h
    linarith
  by_contra! hhigh
  change (m : ℝ)/290 < H.card at hhigh
  have hH1 : (m : ℝ)/291 ≤ (H.card : ℝ) - 1 := by linarith
  have hprod : ((149/1000 : ℝ)*m) * ((m : ℝ)/290) * ((m : ℝ)/291) ≤
      (l : ℝ) * H.card * ((H.card : ℝ)-1) := by
    gcongr
  have hpair := congrArg (fun x : ℝ => 3*(l : ℝ)*x) (choose2_real H.card)
  have hlow : (1-1/200000-1/10000000000 : ℝ) * (m : ℝ)^3 ≤ 6*(g n : ℝ) := by
    apply (le_div_iff₀ hm3).mp
    simpa only [rho, a_succ] using hheight
  have hsmall := predIndex_real hn
  have hpositive : 0 < (m : ℝ)^3 := hm3
  nlinarith only [hprod, hbudget, hpair, hlow, hsmall, hpositive]

set_option maxRecDepth 3000 in
private theorem certified_bin {n i j k : ℕ}
    (hi : i < j) (hj : j < k) (hk : k ≤ n)
    (hjH : j ∉ highRanks n) (hkH : k ∉ highRanks n)
    (hupper : ∀ r, 0 < r → r ≤ n+1 →
      (a r : ℝ) / a (n+1) ≤ ((r : ℝ) / (↑(n+1) : ℝ))^3 + 1/100000000)
    (hlower : ∀ r, 0 < r → r ≤ n+1 →
      ((r : ℝ) / (↑(n+1) : ℝ))^3 / 2 - 1/200000 - 1/100000000 ≤ (a r : ℝ) / a (n+1))
    (hslot : 19*g n/25 < slotValue (i,j,k)) :
    (rankBin (n+1) (j+1),rankBin (n+1) (k+1),rankBin (n+1) (i+1)) ∈ tunedFeasibleBins := by
  let m : ℕ := n+1
  have hn : (0 : ℝ) < g n := by
    have h : (0 : ℝ) < a (n+1) := by exact_mod_cast a_pos (n+1)
    simpa only [a_succ] using h
  have hlu : ∀ r ≤ n, r ∉ highRanks n →
      (g r : ℝ) / g n ≤ (tunedUpper (rankBin m (r+1)) : ℝ)/54000000 + 1/100000000 := by
    intro r hr hHr
    have hlow : (g r : ℝ) / g n ≤ 5017 / 10000 := by
      by_contra! h
      exact hHr (highRanks_iff.mpr ⟨hr,h⟩)
    have hu := hupper (r+1) (by omega) (by omega)
    simp only [a_succ] at hu
    have hbin := (normalized_bin_ends (n := m) (r := r+1) (by simp [m]) (by omega)).2
    have hpow := pow_le_pow_left₀
      (show 0 ≤ (↑(r+1) : ℝ) / m by positivity) hbin 3
    have hp : (g r : ℝ) / g n ≤
        (2*((rankBin m (r+1) : ℝ)+1)^3)/54000000 + 1/100000000 := by
      have heq : (((rankBin m (r+1) : ℝ)+1)/300)^3 =
          (2*((rankBin m (r+1) : ℝ)+1)^3)/54000000 := by ring
      rw [heq] at hpow
      linarith only [hu, hpow]
    unfold tunedUpper
    push_cast
    rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 54000000), ← min_add_add_right]
    exact le_min (by linarith) hp
  have hlj := hlu j (by omega) hjH
  have hlk := hlu k hk hkH
  have hlow := hlower (i+1) (by omega) (by omega)
  simp only [a_succ] at hlow
  have hbin := (normalized_bin_ends (n := m) (r := i+1) (by simp [m]) (by omega)).1
  have hpow := pow_le_pow_left₀
    (show 0 ≤ (rankBin m (i+1) : ℝ)/300 by positivity) hbin 3
  have hli : (rankBin m (i+1) : ℝ)^3/54000000 - 1/200000 - 1/100000000 ≤
      (g i : ℝ)/g n := by
    have hidentity : ((rankBin m (i+1) : ℝ)/300)^3/2 =
        (rankBin m (i+1) : ℝ)^3/54000000 := by ring
    rw [← hidentity]
    linarith
  have hslotN : 19*g n < 25*slotValue (i,j,k) := by
    have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 25)).mp hslot
    omega
  have hslotR : 19*(g n : ℝ) < 25*(slotValue (i,j,k) : ℝ) := by exact_mod_cast hslotN
  have hsub : g i ≤ g j + g k := by
    have := g_strictMono.monotone hi.le
    omega
  change 19 * (g n : ℝ) < 25 * (↑(g j + g k - g i) : ℝ) at hslotR
  push_cast [Nat.cast_sub hsub] at hslotR
  have hx : (19/25 : ℝ) < (g j : ℝ)/g n + (g k : ℝ)/g n - (g i : ℝ)/g n := by
    rw [← add_div, ← sub_div]
    apply (lt_div_iff₀ hn).mpr
    linarith
  have hbinCert : (41039676 : ℝ) + (rankBin m (i+1) : ℝ)^3 ≤
      (tunedUpper (rankBin m (j+1)) : ℝ) + tunedUpper (rankBin m (k+1)) := by
    linarith
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (rankBin_lt (by omega) (by omega)),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (rankBin_lt (by omega) (by omega)),
      Finset.mem_range.mpr (rankBin_lt (by omega) (by omega))⟩⟩, ?_⟩
  exact_mod_cast hbinCert


set_option maxRecDepth 3000 in
private theorem large_prefix_impossible (n : ℕ)
    (hn : 1000000000 ≤ n+1)
    (hheight : 1 - 1/200000 - 1/10000000000 ≤ rho (n+1))
    (hupper : ∀ r, 0 < r → r ≤ n+1 →
      (a r : ℝ) / a (n+1) ≤ ((r : ℝ) / (↑(n+1) : ℝ))^3 + 1/100000000)
    (hlower : ∀ r, 0 < r → r ≤ n+1 →
      ((r : ℝ) / (↑(n+1) : ℝ))^3 / 2 - 1/200000 - 1/100000000 ≤ (a r : ℝ) / a (n+1)) :
    False := by
  let m : ℕ := n+1
  let C : ℕ := 19*g n/25
  let H := highRanks n
  have hm : (1000000000 : ℝ) ≤ m := by exact_mod_cast hn
  have hm₀ : (0 : ℝ) < m := by linarith
  have hm₃ : (0 : ℝ) < (m : ℝ)^3 := by positivity
  have hc : 25*C ≤ 19*g n := by
    have := Nat.div_mul_le_self (19*g n) 25
    dsimp [C]
    omega
  have hcN : C ≤ g n := by omega
  have hcorrect : (25 : ℝ)*C ≤ 19*(g n : ℝ) := by exact_mod_cast hc
  have hH : (H.card : ℝ) ≤ (m : ℝ)/290 :=
    no_many_high n hn hheight hupper
  have htail := upperTailCoverage n C H (fun hi hj hk hjH hkH hv _ =>
    certified_bin hi hj hk hjH hkH hupper hlower hv)
  have htailR : 2*((g n : ℝ)-C) ≤
      2*(m : ℝ)+2*(m : ℝ)^2+(H.card : ℝ)*(m : ℝ)^2+
        2060104*(↑(m/300+1) : ℝ)^3 := by
    have h := (Nat.cast_le (α := ℝ)).mpr htail
    change (↑(2*(g n-C) : ℕ) : ℝ) ≤
      (↑(2*m + 2*m^2 + H.card*m^2 + 2060104*(m/300+1)^3 : ℕ) : ℝ) at h
    push_cast [Nat.cast_sub hcN] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hh : (99999/100000 : ℝ) * (m : ℝ)^3 ≤ 6*(g n : ℝ) := by
    apply (le_div_iff₀ hm₃).mp
    simp only [rho, a_succ] at hheight ⊢
    linarith
  have hH' : (H.card : ℝ)*(m : ℝ)^2 ≤ (m : ℝ)^3/290 := by
    have h := mul_le_mul_of_nonneg_right hH (sq_nonneg (m : ℝ))
    linarith
  have hbin : (↑(m/300+1) : ℝ) ≤ (m : ℝ)*(1/300+1/1000000000) := by
    have hi : 300*(m/300) ≤ m := by
      have := Nat.div_mul_le_self m 300
      omega
    have hr : 300*(↑(m/300) : ℝ) ≤ (m:ℝ) := by exact_mod_cast hi
    push_cast
    linarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ (↑(m/300+1) : ℝ) by positivity) hbin 3
  have ht : 2060104*(↑(m/300+1) : ℝ)^3 ≤
      (2060104*(1/300+1/1000000000)^3 : ℝ)*(m : ℝ)^3 := by
    have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2060104)
    linarith only [h, show (2060104 : ℝ)*((m:ℝ)*(1/300+1/1000000000))^3 =
      (2060104*(1/300+1/1000000000)^3 : ℝ)*(m:ℝ)^3 by ring]
  have herr : 2 * (m : ℝ) + 2 * (m : ℝ)^2 ≤ (m : ℝ)^3 / 10000000 := by
    have h1 := mul_nonneg (show 0 ≤ (m : ℝ) - 1000000000 by linarith only [hm])
      (sq_nonneg (m : ℝ))
    have h2 := mul_nonneg (show 0 ≤ (m : ℝ) - 1 by linarith only [hm]) hm₀.le
    nlinarith only [h1, h2]
  linarith only [htailR, hcorrect, hh, hH', ht, herr, hm₃]

/-- The exact statement of TUNED.md for the positive, one-based Mian–Chowla sequence. -/
theorem tunedCoefficient :
    Filter.limsup (fun n : ℕ => 6 * (Finset.greedySidon (n-1) : ℝ) / (n : ℝ)^3)
      Filter.atTop < 1 - (1 : ℝ)/200000 := by
  change limsup rho atTop < _
  by_contra! h
  obtain ⟨m, hm, hm0, hlo, _, hu⟩ :=
    near_limsup (e := (1 : ℝ)/10000000000) (by norm_num) 1000000000
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  have hb := explicit_rank_bounds hm h hlo (fun r hr => by
    have := hu r hr
    linarith)
  apply large_prefix_impossible n hm (by linarith)
    (fun r h1 h2 => (hb r h1 h2).1) (fun r h1 h2 => (hb r h1 h2).2)

#print axioms tunedCoefficient

end MathLab.Sidon
