module

public import Erdos340Definitions

@[expose] public section

-- Prefix and insertion helpers were originally adapted from NoahPuckett-IO's Left to Solve PR #380.
-- The proofs here were reconstructed from the pinned Formal Conjectures definitions.
-- https://github.com/lefttosolve2/open-math-agents/pull/380
/-! Forward witnesses and interval counts for the greedy Sidon sequence. -/

namespace MathLab.Sidon

open Filter Asymptotics

abbrev A (k : ℕ) : Finset ℕ := (Finset.greedySidon.aux k).1.1

abbrev g (k : ℕ) : ℕ := Finset.greedySidon k

lemma A_sidon (k : ℕ) : IsSidon ((A k : Finset ℕ) : Set ℕ) := (Finset.greedySidon.aux k).1.2

lemma A_zero : A 0 = {1} := rfl

lemma g_zero : g 0 = 1 := rfl

lemma A_succ (k : ℕ) : A (k + 1) = A k ∪ {g (k + 1)} := rfl

lemma prefix_eq (k : ℕ) : A k = (Finset.range (k + 1)).image g := by
  induction k with
  | zero => simp [A_zero, g_zero]
  | succ k ih =>
    rw [A_succ, Finset.range_add_one, Finset.image_insert, ← ih]
    exact Finset.union_comm _ _

lemma g_mem (k : ℕ) : g k ∈ A k := by
  rw [prefix_eq]
  exact Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self k))

lemma one_mem (k : ℕ) : 1 ∈ A k := by
  rw [prefix_eq, ← g_zero]
  exact Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.succ_pos k))

lemma A_ne (k : ℕ) : (A k).Nonempty := ⟨g k, g_mem k⟩

lemma g_succ (k : ℕ) :
    g (k + 1) = (Finset.greedySidon.go (A k) (A_sidon k) ((A k).max' (A_ne k) + 1)).1 := by
  change (Finset.greedySidon.go (A k) (A_sidon k)
      (if h : (A k).Nonempty then (A k).max' h + 1 else g k)).1 = _
  exact congrArg (fun start => (Finset.greedySidon.go (A k) (A_sidon k) start).1)
    (dif_pos (A_ne k))

lemma g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := (Finset.greedySidon.go (A k) (A_sidon k) ((A k).max' (A_ne k) + 1)).2.1
  rw [← g_succ k] at h
  exact (Finset.le_max' _ _ (g_mem k)).trans_lt (Nat.lt_of_succ_le h)

lemma le_g (k : ℕ) : ∀ a ∈ A k, a ≤ g k := by
  rw [prefix_eq]
  intro a ha
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
  exact g_strictMono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

lemma max_eq (k : ℕ) : (A k).max' (A_ne k) = g k := by
  have hmax := Finset.max'_mem (A k) (A_ne k)
  exact (le_g k _ hmax).antisymm (Finset.le_max' _ _ (g_mem k))

lemma card_A (k : ℕ) : (A k).card = k + 1 := by
  rw [prefix_eq, Finset.card_image_of_injective _ g_strictMono.injective, Finset.card_range]

/-- Rejection of a number larger than every element yields an oriented additive collision. -/
lemma forwardCollision {B : Finset ℕ} (hB : IsSidon (B : Set ℕ)) {x : ℕ}
    (hbig : ∀ a ∈ B, a < x)
    (hns : ¬ IsSidon ((B ∪ {x} : Finset ℕ) : Set ℕ)) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a < b ∧ b ≤ c ∧ x + a = b + c := by
  suffices H : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, x + a = b + c by
    obtain ⟨a, ha, b, hb, c, hc, heq⟩ := H
    have hbx := hbig b hb
    have hcx := hbig c hc
    by_cases hbc : b ≤ c
    · exact ⟨a, ha, b, hb, c, hc, by omega, hbc, heq⟩
    · exact ⟨a, ha, c, hc, b, hb, by omega, by omega, by omega⟩
  by_contra! H
  let C := B ∪ ({x} : Finset ℕ)
  have classify : ∀ {a b : ℕ}, a ∈ C → b ∈ B → a ≤ b → a ∈ B := by
    intro a b ha hb hab
    obtain ha | ha := Finset.mem_union.mp ha
    · exact ha
    · have hax := Finset.mem_singleton.mp ha
      exact False.elim ((not_le.mpr (hbig b hb)) (hax ▸ hab))
  have noNewSum : ∀ {a b c : ℕ}, a ∈ C → b ∈ B → c ∈ B → a + x ≠ b + c := by
    intro a b c ha hb hc heq
    obtain ha | ha := Finset.mem_union.mp ha
    · exact H a ha b hb c hc (by simpa [Nat.add_comm] using heq)
    · have hax := Finset.mem_singleton.mp ha
      have hbx := hbig b hb
      have hcx := hbig c hc
      omega
  have sorted : ∀ {a b c d : ℕ}, a ∈ C → b ∈ C → c ∈ C → d ∈ C →
      a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d := by
    intro a b c d ha hb hc hd hab hcd heq
    obtain hb | hb := Finset.mem_union.mp hb
    · obtain hd | hd := Finset.mem_union.mp hd
      · obtain he | he := hB a (classify ha hb hab) c (classify hc hd hcd) b hb d hd heq
        · exact he
        · omega
      · have hdx := Finset.mem_singleton.mp hd
        exact False.elim (noNewSum hc (classify ha hb hab) hb (by omega))
    · obtain hd | hd := Finset.mem_union.mp hd
      · have hbx := Finset.mem_singleton.mp hb
        exact False.elim (noNewSum ha (classify hc hd hcd) hd (by omega))
      · have hbx := Finset.mem_singleton.mp hb
        have hdx := Finset.mem_singleton.mp hd
        omega
  apply hns
  intro a ha c hc b hb d hd heq
  rcases le_total a b with hab | hba
  · rcases le_total c d with hcd | hdc
    · exact Or.inl (sorted ha hb hc hd hab hcd heq)
    · exact Or.inr (sorted ha hb hd hc hab hdc (by omega))
  · rcases le_total c d with hcd | hdc
    · obtain ⟨hbc, had⟩ := sorted hb ha hc hd hba hcd (by omega)
      exact Or.inr ⟨had, hbc⟩
    · obtain ⟨hbd, hac⟩ := sorted hb ha hd hc hba hdc (by omega)
      exact Or.inl ⟨hac, hbd⟩

/-- Every skipped positive integer has an oriented witness among smaller sequence terms. -/
theorem forwardWitness (n x : ℕ) (hx : 1 ≤ x) (hn : x ≤ g n) (hskip : x ∉ A n) :
    ∃ i j k : ℕ, i < j ∧ j ≤ k ∧ k ≤ n ∧ g k < x ∧ x + g i = g j + g k := by
  induction n with
  | zero =>
    rw [g_zero] at hn
    have heq : x = 1 := by omega
    exact False.elim (hskip (heq ▸ one_mem 0))
  | succ n ih =>
    have hprev : x ∉ A n := fun h => hskip (by rw [A_succ]; exact Finset.mem_union_left _ h)
    by_cases hxn : x ≤ g n
    · obtain ⟨i, j, k, hij, hjk, hkn, hlt, heq⟩ := ih hxn hprev
      exact ⟨i, j, k, hij, hjk, by omega, hlt, heq⟩
    · have hnext : x < g (n + 1) := lt_of_le_of_ne hn
        (fun heq => hskip (heq ▸ g_mem (n + 1)))
      have hmin : (A n).max' (A_ne n) + 1 ≤ x := by rw [max_eq]; omega
      have hns : ¬ IsSidon ((A n ∪ {x} : Finset ℕ) : Set ℕ) := by
        intro hvalid
        have hbound : (Finset.greedySidon.go (A n) (A_sidon n)
            ((A n).max' (A_ne n) + 1)).1 ≤ x := by
          rw [Finset.greedySidon.go, dif_pos (A_ne n)]
          exact Nat.find_min' _ ⟨hmin, hprev, hvalid⟩
        rw [← g_succ n] at hbound
        exact (not_le.mpr hnext) hbound
      have hbig : ∀ a ∈ A n, a < x := fun a ha => lt_of_le_of_lt (le_g n a ha) (by omega)
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, heq⟩ := forwardCollision (A_sidon n) hbig hns
      have hclt := hbig c hc
      rw [prefix_eq] at ha hb hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨i, j, k, g_strictMono.lt_iff_lt.mp hab, g_strictMono.le_iff_le.mp hbc,
        Nat.le_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), hclt, heq⟩

#print axioms forwardWitness


/-- The admissible forward triples whose largest index is greater than r. -/
def suffixSlots (n r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ r < t.2.2)

lemma mem_suffixSlots {i j k n r : ℕ} :
    (i, j, k) ∈ suffixSlots n r ↔ i < j ∧ j ≤ k ∧ r < k ∧ k ≤ n := by
  simp only [suffixSlots, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma suffixSlots_card_le (n r : ℕ) (hr : r ≤ n) :
    (suffixSlots n r).card ≤ (n + 2).choose 3 - (r + 2).choose 3 := by
  let encode (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2 + 1}
  let target := (Finset.range (n + 2)).powersetCard 3 \ (Finset.range (r + 2)).powersetCard 3
  have hcard : target.card = (n + 2).choose 3 - (r + 2).choose 3 := by
    dsimp [target]
    rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono (Finset.range_mono (by omega))),
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_range, Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨i,j,k⟩ ht
    change (i,j,k) ∈ suffixSlots n r at ht
    obtain ⟨hij, hjk, hrk, hkn⟩ := mem_suffixSlots.mp ht
    change ({i, j, k+1} : Finset ℕ) ∈ target
    have hij' : i ≠ j := by omega
    have hik' : i ≠ k + 1 := by omega
    have hjk' : j ≠ k + 1 := by omega
    have hc : ({i,j,k+1} : Finset ℕ).card = 3 := by
      simp [Finset.card_insert_of_notMem, hij', hik', hjk']
    simp only [target, Finset.mem_sdiff, Finset.mem_powersetCard, hc, and_true]
    constructor
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
      omega
    · intro h
      have ht := Finset.mem_range.mp (h (by simp : k+1 ∈ ({i,j,k+1} : Finset ℕ)))
      omega
  · rintro ⟨i,j,k⟩ h₁ ⟨u,v,w⟩ h₂ he
    change (i,j,k) ∈ suffixSlots n r at h₁
    change (u,v,w) ∈ suffixSlots n r at h₂
    change ({i,j,k+1} : Finset ℕ) = {u,v,w+1} at he
    obtain ⟨hij, hjk, _, _⟩ := mem_suffixSlots.mp h₁
    obtain ⟨huv, hvw, _, _⟩ := mem_suffixSlots.mp h₂
    have hi : i ∈ ({u,v,w+1} : Finset ℕ) := he ▸ (by simp)
    have hu : u ∈ ({i,j,k+1} : Finset ℕ) := he.symm ▸ (by simp)
    have hk : k+1 ∈ ({u,v,w+1} : Finset ℕ) := he ▸ (by simp)
    have hw : w+1 ∈ ({i,j,k+1} : Finset ℕ) := he.symm ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hu hk hw
    have hmin : i = u := by omega
    have hmax : k = w := by omega
    have hj : j ∈ ({u,v,w+1} : Finset ℕ) := he ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    have hmid : j = v := by omega
    simp [hmin, hmid, hmax]

/-- Every skipped integer above twice the smaller prefix height uses a suffix slot. -/
theorem suffixCoverage (n r : ℕ) (hr : r ≤ n) :
    g n - 2 * g r ≤ n + 1 + ((n + 2).choose 3 - (r + 2).choose 3) := by
  let value (t : ℕ × ℕ × ℕ) := g t.2.1 + g t.2.2 - g t.1
  have hcover : Finset.Ioc (2 * g r) (g n) ⊆ A n ∪ (suffixSlots n r).image value := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hx
    by_cases hxA : x ∈ A n
    · exact Finset.mem_union_left _ hxA
    have hpos : 1 ≤ x := by omega
    obtain ⟨i,j,k,hij,hjk,hkn,_,he⟩ := forwardWitness n x hpos hu hxA
    have hkr : r < k := by
      by_contra! hc
      have hle₁ := g_strictMono.monotone (hjk.trans hc)
      have hle₂ := g_strictMono.monotone hc
      omega
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(i,j,k), mem_suffixSlots.mpr ⟨hij,hjk,hkr,hkn⟩, by
      dsimp [value]
      omega⟩
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ioc, card_A] at h
  exact h.trans (Nat.add_le_add_left (Finset.card_image_le.trans (suffixSlots_card_le n r hr)) _)

#print axioms suffixCoverage



def slotValue (t : ℕ × ℕ × ℕ) : ℕ := g t.2.1 + g t.2.2 - g t.1

/-- Every overshooting slot uses capacity that cannot cover the prefix. -/
theorem overshootCoverage (n : ℕ) :
    g n + ((suffixSlots n 0).filter (fun t => ¬ slotValue t ≤ g n)).card ≤
      n + 1 + (n + 2).choose 3 := by
  let inside := (suffixSlots n 0).filter (fun t => slotValue t ≤ g n)
  have hcover : Finset.Icc 1 (g n) ⊆ A n ∪ inside.image slotValue := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
    by_cases hxA : x ∈ A n
    · exact Finset.mem_union_left _ hxA
    obtain ⟨i,j,k,hij,hjk,hkn,_,he⟩ := forwardWitness n x hl hu hxA
    have heq : slotValue (i,j,k) = x := by unfold slotValue; dsimp; omega
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(i,j,k), Finset.mem_filter.mpr
      ⟨mem_suffixSlots.mpr ⟨hij,hjk,by omega,hkn⟩, heq ▸ hu⟩, heq⟩
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, card_A] at h
  have hcount := h.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hsplit := Finset.card_filter_add_card_filter_not (s := suffixSlots n 0)
    (fun t => slotValue t ≤ g n)
  have hslots := suffixSlots_card_le n 0 (Nat.zero_le n)
  simp at hslots
  change inside.card + _ = _ at hsplit
  omega

/-- The oriented triple count recovers Jia's cubic coefficient. -/
theorem prefixCoverage (n : ℕ) :
    g n ≤ n + 1 + (n + 2).choose 3 :=
  (Nat.le_add_right _ _).trans (overshootCoverage n)

#print axioms overshootCoverage
#print axioms prefixCoverage

end MathLab.Sidon
