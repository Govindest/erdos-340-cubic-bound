module

public import Mathlib

@[expose] public section

/-! Private 1500-bin certificate for the rank-dependent Sidon bound. -/
namespace MathLab.Sidon.Strong

def M : ℕ := 1500

def scale : ℕ := 2 * M^3

def threshold : ℕ := 187 * scale / 250 - 1

def lower (b : ℕ) : ℕ := (1000000*b^3 - 164*M^3)/999836

def ceilDiv (a d : ℕ) : ℕ := (a+d-1)/d

def capNumerator (b : ℕ) : ℕ :=
  ceilDiv (100000 * 164 * M^2) (3 * 1000000 * (M-b-1)^2) + 1

def upper (b : ℕ) : ℕ :=
  let p := capNumerator b
  if b+1 < M ∧ p < 100000 then
    min (2*(b+1)^3) (M^3 + ceilDiv (M^3*p^3) (100000^3))
  else 2*(b+1)^3

def feasibleBins : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range M)).filter
    (fun ⟨j,k,i⟩ => i ≤ j ∧ i ≤ k ∧ threshold + lower i ≤ upper j + upper k)

theorem mem_feasibleBins {j k i : ℕ} :
    (j,k,i) ∈ feasibleBins ↔ j < M ∧ k < M ∧ i < M ∧
      i ≤ j ∧ i ≤ k ∧ threshold + lower i ≤ upper j + upper k := by
  simp [feasibleBins, and_assoc]

attribute [irreducible] feasibleBins

def pairSpec (T : ℕ) (xs ys : List ℕ) : ℕ :=
  (xs.map (fun x => ys.countP (fun y => decide (T ≤ x+y)))).sum

private theorem countP_length {p : ℕ → Bool} {ys : List ℕ}
    (h : ∀ y ∈ ys, p y = true) : ys.countP p = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    have hs := ih (fun z hz => h z (by simp [hz]))
    simp [hy, hs]

private theorem pairSpec_drop {T y : ℕ} (xs ys : List ℕ)
    (h : ∀ x ∈ xs, x + y < T) :
    pairSpec T xs (y::ys) = pairSpec T xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun z hz => h z (by simp [hz]))
    simp [pairSpec, List.countP_cons, not_le.mpr hx] at hs ⊢
    exact hs

/-- Traverse the first row downwards and the threshold in the second row upwards. -/
def twoPointer (T : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _+1, [], _, _ => 0
  | _+1, _, [], _ => 0
  | fuel+1, x::xs, y::ys, ny =>
    if T ≤ x+y then ny + twoPointer T fuel xs (y::ys) ny
    else twoPointer T fuel (x::xs) ys (ny-1)

theorem twoPointer_correct (T fuel : ℕ) (xs ys : List ℕ)
    (hf : xs.length + ys.length ≤ fuel)
    (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    twoPointer T fuel xs ys ys.length = pairSpec T xs ys := by
  induction fuel generalizing xs ys with
  | zero =>
    have h : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    rfl
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases ys with
      | nil => simp [twoPointer, pairSpec]
      | cons y ys =>
        obtain ⟨hxs, hdx⟩ := List.pairwise_cons.mp hx
        obtain ⟨hys, hdy⟩ := List.pairwise_cons.mp hy
        simp only [twoPointer]
        split
        · rename_i h
          rw [ih xs (y::ys) (by simp only [List.length_cons] at hf ⊢; omega) hdx hy]
          have hyall : ∀ z ∈ y::ys, decide (T ≤ x+z) = true := by
            intro z hz
            simp only [List.mem_cons] at hz
            apply decide_eq_true
            rcases hz with rfl | hz
            · exact h
            · exact h.trans (Nat.add_le_add_left (hys z hz) x)
          change (y::ys).length + pairSpec T xs (y::ys) =
            (y::ys).countP (fun z => decide (T ≤ x+z)) + pairSpec T xs (y::ys)
          rw [countP_length hyall]
        · rename_i h
          simp only [List.length_cons, Nat.add_sub_cancel]
          rw [ih (x::xs) ys (by simp only [List.length_cons] at hf ⊢; omega) hx hdy]
          symm
          apply pairSpec_drop
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact Nat.lt_of_not_ge h
          · exact lt_of_le_of_lt (Nat.add_le_add_right (hxs z hz) _) (Nat.lt_of_not_ge h)

def row (i : ℕ) : List ℕ := (List.range' i (M-i)).map upper

def rowFast (i : ℕ) : ℕ :=
  let values := row i
  twoPointer (threshold + lower i) (2*M) values.reverse values (M-i)

def countFastChunk (start count : ℕ) : ℕ :=
  ((List.range' start count).map rowFast).sum

#print axioms twoPointer_correct


set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem upper_adjacent : ∀ b : Fin 1499, upper b ≤ upper (b.1+1) := by
  decide

theorem upper_order {j k : ℕ} (hjk : j ≤ k) (hk : k < M) : upper j ≤ upper k := by
  change k < 1500 at hk
  induction k generalizing j with
  | zero =>
    have hj : j = 0 := by omega
    simp [hj]
  | succ k ih =>
    by_cases h : j = k+1
    · subst j; rfl
    · exact (ih (by omega) (by omega)).trans
        (upper_adjacent ⟨k, by omega⟩)

private theorem row_sorted (i : ℕ) : (row i).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro j k hj hk hjk
  simp only [row, List.getElem_map, List.getElem_range', Nat.one_mul]
  apply upper_order (by omega)
  have h : k < M-i := by simpa [row] using hk
  omega

theorem rowFast_spec (i : ℕ) :
    rowFast i = pairSpec (threshold + lower i) (row i) (row i) := by
  have hlen : (row i).length = M-i := by simp [row]
  unfold rowFast
  rw [← hlen, twoPointer_correct]
  · simp [pairSpec]
  · simp only [List.length_reverse, hlen]
    omega
  · exact (row_sorted i).reverse
  · exact row_sorted i

private theorem countP_ico (T i u : ℕ) (hi : i ≤ M) :
    (row i).countP (fun v => decide (T ≤ u+v)) =
      ((Finset.Ico i M).filter (fun k => T ≤ u + upper k)).card := by
  rw [row, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_range' (s := i) (n := M-i) 1).filter _),
    List.toFinset_filter, List.toFinset_range'_1, Nat.add_sub_of_le hi]
  simp [Function.comp_def]

open scoped BigOperators

theorem rowFast_sum (i : ℕ) (hi : i ≤ M) :
    rowFast i = ∑ j ∈ Finset.Ico i M,
      ((Finset.Ico i M).filter (fun k => threshold + lower i ≤ upper j + upper k)).card := by
  rw [rowFast_spec, pairSpec]
  conv_lhs => rw [show row i = (List.range' i (M-i)).map upper from rfl]
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range', List.toFinset_range'_1,
    Nat.add_sub_of_le hi]
  apply Finset.sum_congr rfl
  intro j _
  exact countP_ico _ _ _ hi

private def fixedNegative (i : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico i M ×ˢ Finset.Ico i M).filter
    (fun t => threshold + lower i ≤ upper t.1 + upper t.2)

private theorem fixedNegative_card (i : ℕ) (hi : i ≤ M) :
    (fixedNegative i).card = rowFast i := by
  have hm : (fixedNegative i : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.Ico i M) := by
    intro x hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [Finset.card_eq_sum_card_fiberwise hm, rowFast_sum i hi]
  apply Finset.sum_congr rfl
  intro j hj
  let emb : ℕ ↪ ℕ × ℕ := ⟨(j, ·),fun _ _ h => congrArg Prod.snd h⟩
  have h : (fixedNegative i).filter (fun t => t.1 = j) =
      ((Finset.Ico i M).filter (fun k => threshold + lower i ≤ upper j + upper k)).map emb := by
    ext ⟨a,b⟩
    simp only [fixedNegative, Finset.mem_filter, Finset.mem_product, Finset.mem_map, emb,
      ]
    constructor
    · rintro ⟨⟨⟨_,hb⟩,hv⟩,rfl⟩
      exact ⟨b,⟨hb,hv⟩,rfl⟩
    · rintro ⟨b,⟨hb,hv⟩,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨⟨⟨hj,hb⟩,hv⟩,rfl⟩
  rw [h, Finset.card_map]

set_option maxRecDepth 10000 in
theorem feasibleBins_count :
    feasibleBins.card = countFastChunk 0 M := by
  let third (t : ℕ × ℕ × ℕ) := t.2.2
  have hm : (feasibleBins : Set (ℕ × ℕ × ℕ)).MapsTo third (Finset.range M) := by
    rintro ⟨j,k,i⟩ h
    change (j,k,i) ∈ feasibleBins at h
    exact Finset.mem_range.mpr ((@mem_feasibleBins j k i).mp h).2.2.1
  rw [Finset.card_eq_sum_card_fiberwise hm, countFastChunk, ← List.range_eq_range',
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let emb : (ℕ × ℕ) ↪ (ℕ × ℕ × ℕ) :=
    ⟨fun p => (p.1,p.2,i), fun a b h => Prod.ext (congrArg (fun t : ℕ × ℕ × ℕ => t.1) h)
      (congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h)⟩
  have h : feasibleBins.filter (fun t => third t = i) = (fixedNegative i).map emb := by
    ext ⟨a,b,c⟩
    simp only [Finset.mem_filter, mem_feasibleBins, third, fixedNegative, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_map, emb]
    constructor
    · rintro ⟨⟨ha,hb,_,hia,hib,ht⟩,rfl⟩
      exact ⟨(a,b),⟨⟨⟨hia,ha⟩,⟨hib,hb⟩⟩,ht⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨⟨⟨hia,ha⟩,⟨hib,hb⟩⟩,ht⟩,he⟩
      rcases Prod.mk.inj he with ⟨rfl,he'⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
      exact ⟨⟨ha,hb,hi',hia,hib,ht⟩,rfl⟩
  rw [h,Finset.card_map,fixedNegative_card i hi'.le]

#print axioms feasibleBins_count

end MathLab.Sidon.Strong
