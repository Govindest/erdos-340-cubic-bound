module

public import ForwardWitness
public import Certificate

@[expose] public section

/-! Finite counts for overshooting triples and triples covering the upper tail. -/

namespace MathLab.Sidon

/-- Each small index and unordered pair of high indices consumes one overshooting slot. -/
theorem overshootPairs (n l : ℕ) (H : Finset ℕ)
    (hH : H ⊆ Finset.range (n+1))
    (h : ∀ i < l, ∀ j ∈ H, i < j ∧ g n + g i < g j + g j) :
    g n + l * H.card.choose 2 ≤ n+1+(n+2).choose 3 := by
  let O := (suffixSlots n 0).filter (fun t => ¬ slotValue t ≤ g n)
  let encode (t : ℕ × ℕ × ℕ) : ℕ × Finset ℕ := (t.1, {t.2.1,t.2.2})
  have hcard : l * H.card.choose 2 ≤ O.card := by
    rw [← Finset.card_range l, ← Finset.card_powersetCard 2 H, ← Finset.card_product]
    apply Finset.card_le_card_of_surjOn encode
    rintro ⟨i,p⟩ hp
    obtain ⟨hi,hp⟩ := Finset.mem_product.mp hp
    obtain ⟨hsub,hpc⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hpc
    have ha : a ∈ H := hsub (by simp)
    have hb : b ∈ H := hsub (by simp)
    let j := min a b
    let k := max a b
    have hj : j ∈ H := by
      dsimp [j]
      rcases le_total a b with hab | hba
      · rwa [min_eq_left hab]
      · rwa [min_eq_right hba]
    have hk : k ∈ H := by
      dsimp [k]
      rcases le_total a b with hab | hba
      · rwa [max_eq_right hab]
      · rwa [max_eq_left hba]
    have hpair : ({j,k} : Finset ℕ) = {a,b} := by
      dsimp [j,k]
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right hab]
      · rw [min_eq_right hba, max_eq_left hba]
        ext x
        simp [or_comm]
    have hij := h i (Finset.mem_range.mp hi) j hj
    have hjk : j ≤ k := (min_le_left _ _).trans (le_max_left _ _)
    have hkn := Finset.mem_range.mp (hH hk)
    have hmon := g_strictMono.monotone hjk
    refine ⟨(i,j,k), Finset.mem_filter.mpr ⟨mem_suffixSlots.mpr
      ⟨hij.1,hjk,by omega,by omega⟩,?_⟩,?_⟩
    · change ¬ (g j + g k - g i ≤ g n)
      omega
    · exact Prod.ext rfl hpair
  exact (Nat.add_le_add_left hcard _).trans (overshootCoverage n)

/-- The strict triples containing a high positive index. -/
def highSlots (n : ℕ) (H : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (suffixSlots n 0).filter (fun t => t.2.1 < t.2.2 ∧ (t.2.1 ∈ H ∨ t.2.2 ∈ H))

private theorem highSlots_card (n : ℕ) (H : Finset ℕ) :
    (highSlots n H).card ≤ H.card * (n+1).choose 2 := by
  let encode (t : ℕ × ℕ × ℕ) : ℕ × Finset ℕ :=
    if t.2.1 ∈ H then (t.2.1, {t.1,t.2.2}) else (t.2.2, {t.1,t.2.1})
  let target := H ×ˢ (Finset.range (n+1)).powersetCard 2
  calc
    _ ≤ target.card := by
      apply Finset.card_le_card_of_injOn encode
      · rintro ⟨i,j,k⟩ ht
        obtain ⟨hslot,hjk,hhigh⟩ := Finset.mem_filter.mp ht
        obtain ⟨hij,_,_,hkn⟩ := mem_suffixSlots.mp hslot
        change encode (i,j,k) ∈ target
        by_cases hJ : j ∈ H
        · have hik : i ≠ k := by omega
          simp [encode,target,hJ,Finset.mem_powersetCard,Finset.insert_subset_iff,
            Finset.card_insert_of_notMem,hik,show i < n+1 by omega,show k < n+1 by omega]
        · have hK := hhigh.resolve_left hJ
          have hij' : i ≠ j := by omega
          simp [encode,target,hJ,hK,Finset.mem_powersetCard,Finset.insert_subset_iff,
            Finset.card_insert_of_notMem,hij',show i < n+1 by omega,show j < n+1 by omega]
      · rintro ⟨i,j,k⟩ ht ⟨a,b,c⟩ hu he
        obtain ⟨hst,hjk,_⟩ := Finset.mem_filter.mp ht
        obtain ⟨hsu,hbc,_⟩ := Finset.mem_filter.mp hu
        change j < k at hjk
        change b < c at hbc
        have hij := (mem_suffixSlots.mp hst).1
        have hab := (mem_suffixSlots.mp hsu).1
        have hall : ({i,j,k} : Finset ℕ) = {a,b,c} := by
          have recover (x y z : ℕ) :
              insert (encode (x,y,z)).1 (encode (x,y,z)).2 = ({x,y,z} : Finset ℕ) := by
            by_cases hy : y ∈ H
            · simp [encode,hy,Finset.insert_comm]
            · ext r
              simp [encode,hy,or_comm,or_left_comm]
          rw [← recover i j k, ← recover a b c, he]
        have hi : i ∈ ({a,b,c} : Finset ℕ) := hall ▸ (by simp)
        have ha : a ∈ ({i,j,k} : Finset ℕ) := hall.symm ▸ (by simp)
        have hk : k ∈ ({a,b,c} : Finset ℕ) := hall ▸ (by simp)
        have hc : c ∈ ({i,j,k} : Finset ℕ) := hall.symm ▸ (by simp)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi ha hk hc
        have hmin : i = a := by omega
        have hmax : k = c := by omega
        have hj : j ∈ ({a,b,c} : Finset ℕ) := hall ▸ (by simp)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        have hmid : j = b := by omega
        simp [hmin,hmid,hmax]
    _ = _ := by simp [target, Finset.card_powersetCard]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
/-- The tail covers decompose into prefix terms, diagonals, high-index slots, and certified slots. -/
theorem upperTailCoverageFor (n C : ℕ) (H : Finset ℕ) (bin : ℕ → ℕ)
    (bins : Finset (ℕ × ℕ × ℕ)) (B : ℕ)
    (hsymm : ∀ j k i, (j,k,i) ∈ bins → (k,j,i) ∈ bins)
    (hB : ∀ j k i, (j,k,i) ∈ bins →
      ((Finset.Icc 1 (n+1)).filter (fun r => bin r = j)).card ≤ B ∧
      ((Finset.Icc 1 (n+1)).filter (fun r => bin r = k)).card ≤ B ∧
      ((Finset.Icc 1 (n+1)).filter (fun r => bin r = i)).card ≤ B)
    (hcert : ∀ {i j k : ℕ}, i < j → j < k → k ≤ n → j ∉ H → k ∉ H →
      C < slotValue (i,j,k) → slotValue (i,j,k) ≤ g n →
      (bin (j+1), bin (k+1), bin (i+1)) ∈ bins) :
    2*(g n-C) ≤ 2*(n+1)+2*(n+1)^2+H.card*(n+1)^2+bins.card*B^3 := by
  let R := Finset.range (n+1)
  let diag := (R ×ˢ R).image (fun t : ℕ × ℕ => slotValue (t.1,t.2,t.2))
  let high := (highSlots n H).image slotValue
  let sorted := (feasibleRankTriples (Finset.Icc 1 (n+1)) bin bins).filter
    (fun t => t.1 < t.2.1)
  let good := sorted.image (fun t : ℕ × ℕ × ℕ => slotValue (t.2.2-1,t.1-1,t.2.1-1))
  have hcover : Finset.Ioc C (g n) ⊆ ((A n ∪ diag) ∪ high) ∪ good := by
    intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hx
    by_cases hxA : x ∈ A n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxA))
    obtain ⟨i,j,k,hij,hjk,hkn,_,he⟩ := forwardWitness n x (by omega) hu hxA
    have hxv : slotValue (i,j,k) = x := by change g j + g k - g i = x; omega
    rcases eq_or_lt_of_le hjk with rfl | hjk'
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,hxv⟩
    · by_cases ht : j ∈ H ∨ k ∈ H
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_filter.mpr
          ⟨mem_suffixSlots.mpr ⟨hij,hjk,by omega,hkn⟩,hjk',ht⟩,hxv⟩
      · push Not at ht
        have hc := hcert hij hjk' hkn ht.1 ht.2 (by omega) (by omega)
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(j+1,k+1,i+1), ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          have hi : i+1 ∈ Finset.Icc 1 (n+1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
          have hj : j+1 ∈ Finset.Icc 1 (n+1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
          have hk : k+1 ∈ Finset.Icc 1 (n+1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hj, Finset.mem_product.mpr ⟨hk, hi⟩⟩, hc⟩, Nat.succ_lt_succ hjk'⟩
        · simpa using hxv
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ioc] at hcard
  have hcard₂ := Finset.card_union_le (A n ∪ diag) high
  have hcard₃ := Finset.card_union_le (A n) diag
  rw [card_A] at hcard₃
  have hdiag : diag.card ≤ (n+1)^2 := by
    exact Finset.card_image_le.trans (by simp [R, pow_two])
  have hhigh : 2 * high.card ≤ H.card * (n+1)^2 := by
    have h₁ : high.card ≤ H.card * (n+1).choose 2 :=
      (Finset.card_image_le (f := slotValue)).trans (highSlots_card n H)
    have h₂ : 2 * (n+1).choose 2 ≤ (n+1)^2 := by
      rw [Nat.choose_two_right, Nat.mul_comm 2]
      exact (Nat.div_mul_le_self _ _).trans (by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (by omega))
    calc
      2 * high.card ≤ 2 * (H.card * (n+1).choose 2) := Nat.mul_le_mul_left _ h₁
      _ = H.card * (2 * (n+1).choose 2) := by ac_rfl
      _ ≤ H.card * (n+1)^2 := Nat.mul_le_mul_left _ h₂
  have hgood : 2 * good.card ≤ bins.card*B^3 :=
    (Nat.mul_le_mul_left 2 Finset.card_image_le).trans
      (sortedRankTriples_card_le _ _ _ _ hsymm hB)
  omega

set_option maxRecDepth 4096 in
theorem upperTailCoverage (n C : ℕ) (H : Finset ℕ)
    (hcert : ∀ {i j k : ℕ}, i < j → j < k → k ≤ n → j ∉ H → k ∉ H →
      C < slotValue (i,j,k) → slotValue (i,j,k) ≤ g n →
      (rankBin (n+1) (j+1), rankBin (n+1) (k+1), rankBin (n+1) (i+1)) ∈ tunedFeasibleBins) :
    2*(g n-C) ≤ 2*(n+1)+2*(n+1)^2+H.card*(n+1)^2+2060104*((n+1)/300+1)^3 := by
  rw [← tunedFeasibleBins_card]
  apply upperTailCoverageFor n C H (rankBin (n+1)) tunedFeasibleBins
  · intro j k i ht
    rcases mem_tunedFeasibleBins.mp ht with ⟨hj,hk,hi,ht⟩
    exact mem_tunedFeasibleBins.mpr ⟨hk,hj,hi,by simpa [Nat.add_comm] using ht⟩
  · intro j k i _
    exact ⟨rankBin_fiber_bound _ _,rankBin_fiber_bound _ _,rankBin_fiber_bound _ _⟩
  · exact @hcert

#print axioms overshootPairs
#print axioms upperTailCoverage

end MathLab.Sidon
