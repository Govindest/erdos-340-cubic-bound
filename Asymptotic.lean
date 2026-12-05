module

public import ForwardWitness
public import Certificate
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-! Private formalization of the one-based asymptotic statement in TUNED.md. -/

namespace MathLab.Sidon
open Filter
open scoped Topology

/-- One-based Mian–Chowla terms. The value at rank zero is irrelevant at infinity. -/
abbrev a (r : ℕ) : ℕ := g (r - 1)

noncomputable def rho (r : ℕ) : ℝ := 6 * (a r : ℝ) / (r : ℝ)^3

private lemma mono_a : Monotone a := fun _ _ h =>
  g_strictMono.monotone (Nat.sub_le_sub_right h 1)

theorem choose2_real (n : ℕ) :
    2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => norm_num
  | succ k =>
    have h := Nat.choose_succ_right_eq (k+1) 1
    norm_num [Nat.choose_one_right] at h
    have hr : ((↑((k+1).choose 2) : ℝ)) * 2 = ((↑(k+1) : ℝ)) * (k : ℝ) := by
      exact_mod_cast h
    push_cast at hr ⊢
    linarith

theorem choose3_real (n : ℕ) :
    6 * (((n+1).choose 3 : ℕ) : ℝ) = (n : ℝ)^3 - n := by
  cases n with
  | zero => norm_num [Nat.choose_eq_zero_of_lt]
  | succ k =>
    have h := Nat.choose_succ_right_eq (k+2) 2
    rw [Nat.add_sub_cancel] at h
    have h' : ((((k+2).choose 3) : ℕ) : ℝ) * 3 =
        ((((k+2).choose 2) : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast h
    have h₂ := choose2_real (k+2)
    push_cast at h₂ ⊢
    nlinarith [congrArg (fun x : ℝ => x * (k : ℝ)) h₂]

theorem prefix_real {n : ℕ} (hn : 0 < n) :
    6 * (a n : ℝ) ≤ (n : ℝ)^3 + 5 * n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : (g k : ℝ) ≤ (↑(k+1) : ℝ) + (((k+2).choose 3 : ℕ) : ℝ) := by
    exact_mod_cast prefixCoverage k
  have h₂ := choose3_real (k+1)
  change 6 * (g k : ℝ) ≤ ((↑(k+1) : ℝ))^3 + 5 * ↑(k+1)
  linarith

theorem suffix_real {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    12 * (a r : ℝ) ≥ 6 * (a n : ℝ) - (n : ℝ)^3 + (r : ℝ)^3 - 5*n - r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hr.trans_le hrn).ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hjk : j ≤ k := by omega
  have hchoose := Nat.choose_le_choose 3 (show j+2 ≤ k+2 by omega)
  have h : g k + (j+2).choose 3 ≤
      2 * g j + (k+1) + (k+2).choose 3 := by
    have := suffixCoverage k j hjk
    omega
  have hh : (g k : ℝ) + (((j+2).choose 3 : ℕ) : ℝ) ≤
      2 * (g j : ℝ) + (↑(k+1) : ℝ) + (((k+2).choose 3 : ℕ) : ℝ) := by
    exact_mod_cast h
  have hk := choose3_real (k+1)
  have hj := choose3_real (j+1)
  change 12 * (g j : ℝ) ≥ 6 * (g k : ℝ) -
    (↑(k+1) : ℝ)^3 + (↑(j+1) : ℝ)^3 - 5 * ↑(k+1) - ↑(j+1)
  linarith

private lemma rho_nonneg (n : ℕ) : 0 ≤ rho n := by unfold rho; positivity

private lemma rho_le_monic {n : ℕ} (hn : 0 < n) :
    rho n ≤ 1 + 5 / (n : ℝ)^2 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn3 : 0 < (n : ℝ)^3 := by positivity
  rw [rho, div_le_iff₀ hn3]
  have id : (1 + 5 / (n : ℝ)^2) * (n : ℝ)^3 = (n : ℝ)^3 + 5 * n := by
    field_simp
  rw [id]
  exact prefix_real hn

private lemma rho_bounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) rho := by
  refine ⟨6, ?_⟩
  change ∀ᶠ n in (atTop : Filter ℕ), rho n ≤ 6
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  exact (rho_le_monic (by omega)).trans (by
    have : 5 / (n : ℝ)^2 ≤ 5 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith)

private lemma rho_cobounded : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) rho :=
  isCoboundedUnder_le_of_le atTop rho_nonneg

theorem rho_limsup_le_one : limsup rho atTop ≤ 1 := by
  by_contra! h
  let d : ℝ := (limsup rho atTop - 1) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (5 / d + 1)
  have hlarge : ∀ᶠ n : ℕ in atTop, rho n ≤ 1 + d := by
    filter_upwards [eventually_ge_atTop (max K 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hd1 : 5 ≤ d * (n : ℝ) := by
      have hh : 5 / d ≤ n := by linarith
      linarith [(div_le_iff₀ hd).mp hh]
    have hd2 : d * (n : ℝ) ≤ d * (n : ℝ)^2 := by
      gcongr
      nlinarith
    apply (rho_le_monic (by omega)).trans
    have hh : 5 / (n : ℝ)^2 ≤ d := (div_le_iff₀ (by positivity)).mpr (hd1.trans hd2)
    linarith
  have := limsup_le_of_le rho_cobounded hlarge
  dsimp [d] at this
  linarith

/-- The limsup gives arbitrarily large prefixes with a uniform upper rank envelope.
    The exceptional initial ranks are absorbed in a single additive error. -/
theorem near_limsup {e : ℝ} (he : 0 < e) (K : ℕ) :
    ∃ n ≥ K, 0 < n ∧
      limsup rho atTop - e < rho n ∧ rho n < limsup rho atTop + e ∧
      ∀ r ≤ n, 6 * (a r : ℝ) ≤ limsup rho atTop * (r : ℝ)^3 + e * (n : ℝ)^3 := by
  let ell := limsup rho atTop
  have hell : 0 ≤ ell := le_limsup_of_le rho_bounded (fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact (rho_nonneg n).trans hn)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (eventually_lt_add_pos_of_limsup_le rho_bounded (le_refl ell) he)
  obtain ⟨L, hL⟩ := exists_nat_gt (6 * (a R : ℝ) / e)
  have hfreq := frequently_lt_of_lt_limsup rho_cobounded (show ell - e < ell by linarith)
  obtain ⟨n, hlo, hn⟩ := (hfreq.and_eventually (eventually_ge_atTop (max (max R L) (max K 1)))).exists
  have hn0 : 0 < n := by omega
  refine ⟨n, by omega, hn0, hlo, hR n (by omega), ?_⟩
  intro r hr
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  by_cases hbig : R ≤ r ∧ 0 < r
  · have hr0 : 0 < (r : ℝ) := by exact_mod_cast hbig.2
    have hr3 : 0 < (r : ℝ)^3 := by positivity
    have h := hR r hbig.1
    change rho r < ell + e at h
    have hh := (div_lt_iff₀ hr3).mp (show 6 * (a r : ℝ) / (r : ℝ)^3 < ell + e from h)
    have hle : e * (r : ℝ)^3 ≤ e * (n : ℝ)^3 := by gcongr
    nlinarith
  · have hsmall : r ≤ R := by omega
    have har : (a r : ℝ) ≤ a R := by exact_mod_cast mono_a hsmall
    have hnL : (L : ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hh : 6 * (a R : ℝ) ≤ e * (n : ℝ) := by
      have h := (div_lt_iff₀ he).mp (hL.trans_le hnL)
      linarith
    have hcube : (n : ℝ) ≤ (n : ℝ)^3 := by
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith)
        (show 0 ≤ (n : ℝ)^2 + n by positivity)]
    have := mul_le_mul_of_nonneg_left hcube he.le
    have : 0 ≤ ell * (r : ℝ)^3 := by positivity
    linarith

end MathLab.Sidon
