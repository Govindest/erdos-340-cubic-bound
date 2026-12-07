module

public import Finite
public import CapSlack
public import FinishLimsup

@[expose] public section

namespace MathLab.Sidon.Strong

theorem tail_slots_from_envelopes (n : ℕ) (e : ℝ) (hn : 0 < (g n : ℝ))
    (he : 3*e ≤ 1 / (scale : ℝ))
    (henv : ∀ r ≤ n, let b := rankBin (n+1) (r+1)
      (lower b : ℝ) / scale - e ≤ (g r : ℝ)/(g n : ℝ) ∧
      (g r : ℝ)/(g n : ℝ) ≤ (upper b : ℝ) / scale + e) :
    2*(g n-187*g n/250) ≤
      2*(n+1)+2*(n+1)^2+feasibleBins.card*((n+1)/M+1)^3 := by
  have h := upperTailCoverageFor n (187*g n/250) ∅ (rankBin (n+1))
    feasibleBins ((n+1)/M+1) ?_ ?_ ?_
  · simpa using h
  · intro j k i hm
    rcases mem_feasibleBins.mp hm with ⟨hj,hk,hi,hij,hik,hval⟩
    exact mem_feasibleBins.mpr ⟨hk,hj,hi,hik,hij,by simpa [Nat.add_comm] using hval⟩
  · intro j k i _
    exact ⟨rankBin_card _ _ (by omega), rankBin_card _ _ (by omega),
      rankBin_card _ _ (by omega)⟩
  · intro i j k hij hjk hkn _ _ hv _
    have hR : 0 < (g n : ℝ) := hn
    have hvN : 187*g n < 250*slotValue (i,j,k) := by
      have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < 250)).mp hv
      omega
    have hvR : (187 : ℝ)*g n < 250*slotValue (i,j,k) := by exact_mod_cast hvN
    have hpos : g i ≤ g j + g k := by
      have hh : 0 < slotValue (i,j,k) := by omega
      unfold slotValue at hh
      dsimp at hh
      omega
    have hEq : (slotValue (i,j,k) : ℝ) = (g j : ℝ) + g k - g i := by
      unfold slotValue
      dsimp
      push_cast [Nat.cast_sub hpos]
      rfl
    have hstrict : (187/250 : ℝ) <
        (g j : ℝ)/(g n : ℝ) + (g k : ℝ)/(g n : ℝ) -
        (g i : ℝ)/(g n : ℝ) := by
      rw [← add_div, ← sub_div, lt_div_iff₀ hR]
      linarith
    exact triple_mem_of_envelopes
      (rankBin_lt (by omega) (by omega) (by omega))
      (rankBin_lt (by omega) (by omega) (by omega))
      (rankBin_lt (by omega) (by omega) (by omega))
      (rankBin_mono _ (by omega)) (rankBin_mono _ (by omega))
      he (henv i (by omega)).1 (henv j (by omega)).2 (henv k hkn).2 hstrict

#print axioms tail_slots_from_envelopes

theorem normalized_tail_from_envelopes (n : ℕ) (e : ℝ) (hgn : 0 < (g n : ℝ))
    (hn : 10^12 ≤ (n : ℝ)+1)
    (hcount : feasibleBins.card = 283434636)
    (he : 3*e ≤ 1 / (scale : ℝ))
    (henv : ∀ r ≤ n, let b := rankBin (n+1) (r+1)
      (lower b : ℝ) / scale - e ≤ (g r : ℝ)/(g n : ℝ) ∧
      (g r : ℝ)/(g n : ℝ) ≤ (upper b : ℝ) / scale + e) :
    (1 - 187 / 250) * (6*(g n : ℝ)/((n : ℝ)+1)^3) ≤
      3 * 283434636 / 1500^3 + 1/10^6 := by
  apply normalized_tail_of_coverage _ _ hn
  have h := tail_slots_from_envelopes n e hgn he henv
  rw [hcount] at h
  have hfloor : (↑(187*g n/250) : ℝ) ≤ 187*(g n : ℝ)/250 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 250)).mpr
    exact_mod_cast (Nat.div_mul_le_self (187*g n) 250)
  have hsub : 187*g n/250 ≤ g n := by omega
  have hcast : (2 : ℝ)*((g n : ℝ) - ↑(187*g n/250)) ≤
      2*((n : ℝ)+1) + 2*((n : ℝ)+1)^2 +
        283434636*((↑((n+1)/M) : ℝ)+1)^3 := by
    exact_mod_cast h
  have hdiv : (↑((n+1)/M) : ℝ) ≤ ((n : ℝ)+1)/1500 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1500)).mpr
    exact_mod_cast (Nat.div_mul_le_self (n+1) M)
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (↑((n+1)/M) : ℝ)+1)
    (show (↑((n+1)/M) : ℝ)+1 ≤ ((n : ℝ)+1)/1500+1 by linarith only [hdiv]) 3
  have hscaled := mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 283434636)
  linarith only [hfloor, hcast, hscaled]

#print axioms normalized_tail_from_envelopes

end MathLab.Sidon.Strong
