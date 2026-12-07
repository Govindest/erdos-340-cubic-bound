module

public import TailSlotAssembly
public import UniformRankEnvelopes

@[expose] public section

namespace MathLab.Sidon.Strong

theorem coefficient_164_of_count (hcount : feasibleBins.card = 283434636) :
    Filter.limsup (fun n : ℕ => 6 * (Finset.greedySidon (n-1) : ℝ) / (n : ℝ)^3)
      Filter.atTop < 1 - (164 : ℝ)/1000000 := by
  change Filter.limsup rho Filter.atTop < _
  by_contra! h
  obtain ⟨m, hm, hm0, hlo, _, hu⟩ :=
    near_limsup (e := epsilon) (by norm_num [epsilon]) (10^22)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  have hgn : (0 : ℝ) < g n := by
    exact_mod_cast (show 0 < a (n+1) from a_pos (n+1))
  have hm' : (10^22 : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hm
  have henv := uniform_rank_envelopes n _ hm (by simpa [delta] using h) hlo
    (by simpa using hu)
  have ht := normalized_tail_from_envelopes n (3/10^22) hgn
    (by linarith only [hm']) hcount (by norm_num [scale,M]) henv
  have ht' : (1-187/250) * rho (n+1) ≤ 3*283434636/1500^3+1/10^6 := by
    simpa [rho, a] using ht
  have hl : 1 - (164 : ℝ)/1000000 - 1/10^22 < rho (n+1) := by
    unfold epsilon at hlo
    norm_num at hlo ⊢
    linarith only [h,hlo]
  linarith only [ht',hl]

#print axioms coefficient_164_of_count

end MathLab.Sidon.Strong
