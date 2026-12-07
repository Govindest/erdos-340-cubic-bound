module

public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace MathLab.Sidon

def upper (i : Nat) : Nat :=
  min (100 ^ 3) (2 * (i + 1) ^ 3)

def pairCount (j k : Nat) : Nat :=
  let total := upper j + upper k
  if 1598000 ≤ total then min 100 (Nat.nthRoot 3 (total - 1598000) + 1) else 0

theorem pairCount_correct (j k : Nat) :
    pairCount j k = ((Finset.range 100).filter
      (fun i => 1598000 + i ^ 3 ≤ upper j + upper k)).card := by
  unfold pairCount
  dsimp
  by_cases h : 1598000 ≤ upper j + upper k
  · rw [if_pos h]
    have H : ((Finset.range 100).filter (fun i => 1598000 + i ^ 3 ≤ upper j + upper k)) =
        Finset.range (min 100 (Nat.nthRoot 3 (upper j + upper k - 1598000) + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff,
        Nat.le_nthRoot_iff (by decide : 3 ≠ 0)]
      omega
    rw [H, Finset.card_range]
  · rw [if_neg h]
    have H : ((Finset.range 100).filter (fun i => 1598000 + i ^ 3 ≤ upper j + upper k)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      omega
    rw [H, Finset.card_empty]

def rowCount (j : Nat) : Nat :=
  (List.range 100).foldl (fun total k => total + pairCount j k) 0

def binCount : Nat :=
  (List.range 100).foldl (fun total j => total + rowCount j) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem binCount_eq : binCount = 65197 := by
  decide

#print axioms pairCount_correct
#print axioms binCount_eq


def tunedUpper (i : Nat) : Nat :=
  min 27091800 (2 * (i + 1) ^ 3)

/-- Bins below 191 cannot occur as positive ranks in feasible triples.
    Bins 238 through 299 have the same capped upper bound. -/
def tunedClasses : List (Nat × Nat) :=
  ((List.range' 191 47).map (fun b => (tunedUpper b, 1))) ++ [(27091800, 62)]

def tunedPairCount (u v : Nat) : Nat :=
  if 41039676 ≤ u + v then min 300 (Nat.nthRoot 3 (u + v - 41039676) + 1) else 0

theorem tunedPairCount_correct (u v : Nat) :
    tunedPairCount u v = ((Finset.range 300).filter
      (fun i => 41039676 + i ^ 3 ≤ u + v)).card := by
  unfold tunedPairCount
  by_cases h : 41039676 ≤ u + v
  · rw [if_pos h]
    have H : ((Finset.range 300).filter (fun i => 41039676 + i ^ 3 ≤ u + v)) =
        Finset.range (min 300 (Nat.nthRoot 3 (u + v - 41039676) + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff,
        Nat.le_nthRoot_iff (by decide : 3 ≠ 0)]
      omega
    rw [H, Finset.card_range]
  · rw [if_neg h]
    have H : ((Finset.range 300).filter (fun i => 41039676 + i ^ 3 ≤ u + v)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      omega
    rw [H, Finset.card_empty]


def sumBins (f : Nat → Nat) : Nat :=
  ((List.range 300).map (fun b => f (tunedUpper b))).sum

def weightedSum (f : Nat → Nat) : Nat :=
  (tunedClasses.map (fun c => c.2 * f c.1)).sum

def tunedBinCount : Nat :=
  weightedSum (fun u => weightedSum (tunedPairCount u))

private lemma tunedUpper_mono : Monotone tunedUpper := by
  intro a b hab
  unfold tunedUpper
  exact min_le_min_left _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 3))

private lemma tunedUpper_le (b : Nat) : tunedUpper b ≤ 27091800 := min_le_left _ _

private lemma high_tunedUpper {b : Nat} (hb : 238 ≤ b) : tunedUpper b = 27091800 :=
  le_antisymm (tunedUpper_le _) ((by decide : 27091800 ≤ tunedUpper 238).trans
    (tunedUpper_mono hb))

set_option maxHeartbeats 2000000 in
private lemma sumBins_eq_weighted (f : Nat → Nat) (hzero : ∀ u ≤ 13935742, f u = 0) :
    sumBins f = weightedSum f := by
  have split : List.range 300 =
      List.range' 0 191 ++ List.range' 191 47 ++ List.range' 238 62 := by
    rw [List.range'_append_1, List.range'_append_1, List.range_eq_range']
  have low : ((List.range' 0 191).map (fun b => f (tunedUpper b))).sum = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    rintro _ hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hb' : b ≤ 190 := by
      simp [List.mem_range'] at hb
      omega
    exact hzero _ ((tunedUpper_mono hb').trans (by decide))
  have high : (List.range' 238 62).map (fun b => f (tunedUpper b)) =
      List.replicate 62 (f 27091800) := by
    have h : ∀ b ∈ List.range' 238 62, f (tunedUpper b) = f 27091800 := by
      intro b hb
      simp [List.mem_range'] at hb
      rw [high_tunedUpper (by omega)]
    simpa using (List.map_eq_replicate_iff.mpr h)
  unfold sumBins weightedSum tunedClasses
  rw [split]
  simp only [List.map_append, List.sum_append_nat, low, high, List.map_map,
    Function.comp_def, List.sum_replicate_nat, List.map_singleton, List.sum_cons,
    List.sum_nil, Nat.one_mul, Nat.zero_add, Nat.add_zero]

private lemma tunedPairCount_zero {u v : Nat} (hu : u ≤ 13935742) (hv : v ≤ 27091800) :
    tunedPairCount u v = 0 := by
  unfold tunedPairCount
  exact if_neg (by omega)

private lemma tunedPairCount_comm (u v : Nat) : tunedPairCount u v = tunedPairCount v u := by
  simp [tunedPairCount, Nat.add_comm]

private lemma tunedClasses_le {c : Nat × Nat} (h : c ∈ tunedClasses) : c.1 ≤ 27091800 := by
  simp only [tunedClasses, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨b, _, rfl⟩ | rfl
  · exact tunedUpper_le _
  · exact le_rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem tunedBinCount_eq : tunedBinCount = 2060104 := by
  decide

/-- Count of all tuned feasible bin assignments, including both positive-rank orders. -/
theorem fullTunedBinCount_eq :
    sumBins (fun u => sumBins (fun v => ((Finset.range 300).filter
      (fun i => 41039676 + i ^ 3 ≤ u + v)).card)) = 2060104 := by
  simp_rw [← tunedPairCount_correct]
  have hz : ∀ u ≤ 13935742, sumBins (tunedPairCount u) = 0 := by
    intro u hu
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact tunedPairCount_zero hu (tunedUpper_le b)
  rw [sumBins_eq_weighted _ hz]
  have h : weightedSum (fun u => sumBins (tunedPairCount u)) = tunedBinCount := by
    unfold tunedBinCount weightedSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    change c.2 * sumBins (tunedPairCount c.1) = c.2 * weightedSum (tunedPairCount c.1)
    rw [sumBins_eq_weighted]
    intro v hv
    rw [tunedPairCount_comm]
    exact tunedPairCount_zero hv (tunedClasses_le hc)
  rw [h, tunedBinCount_eq]

#print axioms tunedPairCount_correct
#print axioms fullTunedBinCount_eq


open scoped BigOperators

def tunedFeasibleBins : Finset (Nat × Nat × Nat) :=
  (Finset.range 300 ×ˢ (Finset.range 300 ×ˢ Finset.range 300)).filter
    (fun t => 41039676 + t.2.2 ^ 3 ≤ tunedUpper t.1 + tunedUpper t.2.1)

theorem mem_tunedFeasibleBins {j k i : Nat} :
    (j,k,i) ∈ tunedFeasibleBins ↔ j < 300 ∧ k < 300 ∧ i < 300 ∧
      41039676 + i ^ 3 ≤ tunedUpper j + tunedUpper k := by
  simp [tunedFeasibleBins, and_assoc]

private theorem sumBins_eq_sum_range (f : Nat → Nat) :
    sumBins f = ∑ b ∈ Finset.range 300, f (tunedUpper b) := by
  unfold sumBins
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
/-- The finite certificate expressed as the cardinality of a product filter. -/
theorem tunedFeasibleBins_card : tunedFeasibleBins.card = 2060104 := by
  let pair (t : Nat × Nat × Nat) := (t.1, t.2.1)
  have hmaps : (tunedFeasibleBins : Set (Nat × Nat × Nat)).MapsTo pair
      ((Finset.range 300 ×ˢ Finset.range 300 : Finset (Nat × Nat)) : Set (Nat × Nat)) := by
    rintro ⟨j,k,i⟩ ht
    obtain ⟨hj,hk,_,_⟩ := mem_tunedFeasibleBins.mp ht
    simpa [pair] using And.intro hj hk
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  rw [← fullTunedBinCount_eq, sumBins_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sumBins_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  let embed : Nat ↪ Nat × Nat × Nat :=
    ⟨fun i => (j,k,i), fun _ _ h => congrArg (fun t : Nat × Nat × Nat => t.2.2) h⟩
  have hfiber : tunedFeasibleBins.filter (fun t => pair t = (j,k)) =
      ((Finset.range 300).filter (fun i => 41039676 + i ^ 3 ≤
        tunedUpper j + tunedUpper k)).map embed := by
    ext ⟨a,b,c⟩
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    simp only [Finset.mem_filter, mem_tunedFeasibleBins, pair, Prod.mk.injEq,
      Finset.mem_map, Finset.mem_range, embed]
    constructor
    · rintro ⟨⟨_,_,hc,hineq⟩,rfl,rfl⟩
      exact ⟨c, ⟨hc,hineq⟩, rfl⟩
    · rintro ⟨i, ⟨hi,hineq⟩, heq⟩
      change (j,k,i) = (a,b,c) at heq
      cases heq
      exact ⟨⟨hj',hk',hi,hineq⟩,rfl,rfl⟩
  rw [hfiber, Finset.card_map]

#print axioms tunedFeasibleBins_card


def feasibleRankTriples {α : Type*} [DecidableEq α] (s : Finset α) (bin : α → Nat) (bins : Finset (ℕ × ℕ × ℕ)) :
    Finset (α × α × α) :=
  (s ×ˢ (s ×ˢ s)).filter (fun t => (bin t.1, bin t.2.1, bin t.2.2) ∈ bins)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
/-- Each feasible bin assignment accounts for at most B cubed ordered rank triples. -/
theorem feasibleRankTriples_card_le {α : Type*} [DecidableEq α] (s : Finset α) (bin : α → Nat)
    (bins : Finset (ℕ × ℕ × ℕ)) (B : Nat)
    (hB : ∀ j k i, (j,k,i) ∈ bins →
      (s.filter (fun x => bin x = j)).card ≤ B ∧
      (s.filter (fun x => bin x = k)).card ≤ B ∧
      (s.filter (fun x => bin x = i)).card ≤ B) :
    (feasibleRankTriples s bin bins).card ≤ bins.card * B ^ 3 := by
  let labels (t : α × α × α) := (bin t.1, bin t.2.1, bin t.2.2)
  have hmaps : (feasibleRankTriples s bin bins : Set (α × α × α)).MapsTo labels bins :=
    fun _ h => (Finset.mem_filter.mp h).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _ ∈ bins, B ^ 3 := by
      apply Finset.sum_le_sum
      rintro ⟨j,k,i⟩ ht
      obtain ⟨hj,hk,hi⟩ := hB j k i ht
      have hfiber : (feasibleRankTriples s bin bins).filter (fun t => labels t = (j,k,i)) ⊆
          (s.filter (fun x => bin x = j)) ×ˢ
            ((s.filter (fun x => bin x = k)) ×ˢ (s.filter (fun x => bin x = i))) := by
        rintro ⟨a,b,c⟩ hc
        simp only [feasibleRankTriples, Finset.mem_filter, Finset.mem_product, labels,
          Prod.mk.injEq] at hc ⊢
        rcases hc with ⟨⟨⟨ha,hb,hc⟩,_⟩,ea,eb,ec⟩
        exact ⟨⟨ha,ea⟩,⟨hb,eb⟩,⟨hc,ec⟩⟩
      exact (Finset.card_le_card hfiber).trans (by
        simp only [Finset.card_product, pow_succ, pow_zero, one_mul, Nat.mul_assoc]
        exact Nat.mul_le_mul hj (Nat.mul_le_mul hk hi))
    _ = bins.card * B ^ 3 := by simp [Nat.mul_comm]

#print axioms feasibleRankTriples_card_le


/-- Swapping the two strictly ordered positive indices doubles their count. -/
theorem sortedRankTriples_card_le (s : Finset Nat) (bin : Nat → Nat)
    (bins : Finset (ℕ × ℕ × ℕ)) (B : Nat)
    (hsymm : ∀ j k i, (j,k,i) ∈ bins → (k,j,i) ∈ bins)
    (hB : ∀ j k i, (j,k,i) ∈ bins →
      (s.filter (fun x => bin x = j)).card ≤ B ∧
      (s.filter (fun x => bin x = k)).card ≤ B ∧
      (s.filter (fun x => bin x = i)).card ≤ B) :
    2 * ((feasibleRankTriples s bin bins).filter (fun t => t.1 < t.2.1)).card ≤
      bins.card * B ^ 3 := by
  let ordered := (feasibleRankTriples s bin bins).filter (fun t => t.1 < t.2.1)
  let swap : (Nat × Nat × Nat) ↪ (Nat × Nat × Nat) :=
    ⟨fun t => (t.2.1,t.1,t.2.2), fun a b h => by
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun t : Nat × Nat × Nat => t.2.1) h
      have h₃ := congrArg (fun t : Nat × Nat × Nat => t.2.2) h
      exact Prod.ext h₂ (Prod.ext h₁ h₃)⟩
  have hsub : ordered.map swap ⊆ feasibleRankTriples s bin bins := by
    intro t ht
    obtain ⟨⟨a,b,c⟩, habc, rfl⟩ := Finset.mem_map.mp ht
    have ht' : (a,b,c) ∈ feasibleRankTriples s bin bins := (Finset.mem_filter.mp habc).1
    simp only [feasibleRankTriples, Finset.mem_filter, Finset.mem_product, swap] at ht' ⊢
    obtain ⟨⟨ha,hb,hc⟩,hbin⟩ := ht'
    exact ⟨⟨hb,ha,hc⟩,hsymm _ _ _ hbin⟩
  have hdis : Disjoint ordered (ordered.map swap) := by
    rw [Finset.disjoint_left]
    intro _ ht hswap
    obtain ⟨⟨a,b,c⟩, hmem, rfl⟩ := Finset.mem_map.mp hswap
    have hab : a < b := (Finset.mem_filter.mp hmem).2
    have hba : b < a := (Finset.mem_filter.mp ht).2
    omega
  have h := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) hsub :
      ordered ∪ ordered.map swap ⊆ feasibleRankTriples s bin bins)
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map, ← two_mul] at h
  exact h.trans (feasibleRankTriples_card_le s bin bins B hB)

#print axioms sortedRankTriples_card_le


set_option maxRecDepth 4096 in
theorem tunedSortedRankTriples_card_le (s : Finset Nat) (bin : Nat → Nat)
    (B : Nat) (hB : ∀ i < 300, (s.filter (fun x => bin x = i)).card ≤ B) :
    2 * ((feasibleRankTriples s bin tunedFeasibleBins).filter (fun t => t.1 < t.2.1)).card ≤
      2060104 * B ^ 3 := by
  rw [← tunedFeasibleBins_card]
  apply sortedRankTriples_card_le s bin tunedFeasibleBins B
  · intro j k i ht
    rcases mem_tunedFeasibleBins.mp ht with ⟨hj,hk,hi,ht⟩
    exact mem_tunedFeasibleBins.mpr ⟨hk,hj,hi,by simpa [Nat.add_comm] using ht⟩
  · intro j k i ht
    rcases mem_tunedFeasibleBins.mp ht with ⟨hj,hk,hi,_⟩
    exact ⟨hB j hj,hB k hk,hB i hi⟩


/-- A rank at the right endpoint belongs to the bin on its left. -/
def rankBin (n r : Nat) : Nat := (300 * r - 1) / n

theorem rankBin_bounds {n r : Nat} (hn : 0 < n) (hr : 0 < r) :
    rankBin n r * n < 300 * r ∧ 300 * r ≤ (rankBin n r + 1) * n := by
  have hl : rankBin n r * n ≤ 300 * r - 1 :=
    (Nat.le_div_iff_mul_le hn).mp (le_rfl : rankBin n r ≤ (300 * r - 1) / n)
  have hu : 300 * r - 1 < (rankBin n r + 1) * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (rankBin n r))
  omega

theorem rankBin_lt {n r : Nat} (hr₁ : 0 < r) (hr₂ : r ≤ n) : rankBin n r < 300 := by
  have hn : 0 < n := hr₁.trans_le hr₂
  apply (Nat.div_lt_iff_lt_mul hn).mpr
  omega

theorem rankBin_fiber_bound (n b : Nat) :
    ((Finset.Icc 1 n).filter (fun r => rankBin n r = b)).card ≤ n / 300 + 1 := by
  have hsub : (Finset.Icc 1 n).filter (fun r => rankBin n r = b) ⊆
      Finset.Ioc (b * n / 300) ((b + 1) * n / 300) := by
    intro r hr
    obtain ⟨hr', hb⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr'
    obtain ⟨hl,hu⟩ := rankBin_bounds (by omega : 0 < n) (by omega : 0 < r)
    rw [hb] at hl hu
    apply Finset.mem_Ioc.mpr
    exact ⟨(Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega),
      (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Ioc, Nat.add_mul, Nat.one_mul]
  have := Nat.add_div_le_div_add_div_add_one (b * n) n 300
  omega

#print axioms rankBin_fiber_bound

end MathLab.Sidon
