import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R1
import Mathlib

/-!
A row of length k can be attached to a Latin tableau with r shorter or equal
rows whenever 2r ≤ k. Each old row forbids at most one symbol in a given new
column and at most one column for a given new symbol. Hall's condition follows
from these two bounds. Repeatedly deleting such longest rows leaves a core
whose longest row has length less than twice the number of other rows.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R1_H1_R1

open OMA.S_opg_wide_partition_conjecture Finset

private def LatinRows (l : List ℕ) : Prop :=
  ∃ T : ℕ → ℕ → ℕ,
    (∀ i, (∀ j < l.getD i 0, T i j ∈ Icc 1 (l.getD i 0)) ∧
      Set.InjOn (T i) (Set.Iio (l.getD i 0))) ∧
    ∀ i i' j, i ≠ i' → j < l.getD i 0 → j < l.getD i' 0 → T i j ≠ T i' j

private lemma getDZeroOfGe (l : List ℕ) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getElem?_eq_none hi]

private lemma fillLongest {k : ℕ} {l : List ℕ} (hk : 2 * l.length ≤ k)
    (h : LatinRows l) : LatinRows (k :: l) := by
  classical
  obtain ⟨T, hrow, hcol⟩ := h
  let U := Icc 1 k
  let fails (i : Fin l.length) (j x : ℕ) := j < l.getD i.val 0 ∧ T i.val j = x
  let bad (j : Fin k) := U.filter fun x => ∃ i : Fin l.length, fails i j.val x
  let good (j : Fin k) := U \ bad j
  have hU : U.card = k := by simp [U, Nat.card_Icc]
  have hbad (j : Fin k) : (bad j).card ≤ l.length := by
    have hsub : bad j ⊆ univ.image (fun i : Fin l.length => T i.val j.val) := by
      intro x hx
      obtain ⟨i, _, hi⟩ := (mem_filter.mp hx).2
      exact mem_image.mpr ⟨i, mem_univ _, hi⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  have hrowBig (j : Fin k) : k - l.length ≤ (good j).card := by
    rw [card_sdiff_of_subset (filter_subset _ _), hU]
    exact Nat.sub_le_sub_left (hbad j) k
  have hcolBad (x : ℕ) : (univ.filter fun j : Fin k => ∃ i : Fin l.length, fails i j.val x).card ≤ l.length := by
    let B := univ.filter fun j : Fin k => ∃ i : Fin l.length, fails i j.val x
    have hex (j : B) : ∃ i : Fin l.length, fails i j.val.val x := (mem_filter.mp j.property).2
    choose f hf using hex
    rw [← Fintype.card_coe B, ← Fintype.card_fin l.length]
    apply Fintype.card_le_of_injective f
    intro a b hab
    have ha := hf a
    have hb := hf b
    rw [← hab] at hb
    exact Subtype.ext (Fin.ext ((hrow (f a).val).2 ha.1 hb.1 (ha.2.trans hb.2.symm)))
  have hall (J : Finset (Fin k)) : J.card ≤ (J.biUnion good).card := by
    by_cases hj : J.card ≤ k - l.length
    · rcases J.eq_empty_or_nonempty with rfl | hJ
      · simp
      · obtain ⟨j,hj'⟩ := hJ
        exact hj.trans ((hrowBig j).trans (card_le_card (subset_biUnion_of_mem good hj')))
    · have hlarge : l.length < J.card := by omega
      have heq : J.biUnion good = U := by
        apply subset_antisymm
        · intro x hx
          obtain ⟨j,_,hg⟩ := mem_biUnion.mp hx
          exact (mem_sdiff.mp hg).1
        · intro x hx
          by_contra hn
          have hsub : J ⊆ univ.filter fun j : Fin k => ∃ i : Fin l.length, fails i j.val x := by
            intro j hj'
            have hng : x ∉ good j := fun hg => hn (mem_biUnion.mpr ⟨j,hj',hg⟩)
            have hb : x ∈ bad j := by
              by_contra hn'
              exact hng (mem_sdiff.mpr ⟨hx,hn'⟩)
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
          exact (not_le_of_gt hlarge) ((card_le_card hsub).trans (hcolBad x))
      rw [heq,hU]
      simpa using card_le_card (subset_univ J)
  obtain ⟨f,hfinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' good).mp hall
  let A (j : ℕ) := if h : j < k then f ⟨j,h⟩ else 0
  let B : ℕ → ℕ → ℕ := fun i => Nat.casesOn i A T
  have ah (j : ℕ) (hj : j < k) : A j = f ⟨j,hj⟩ := dif_pos hj
  have nr (i j : ℕ) (hi : j < l.getD i 0) (hj : j < k) : A j ≠ T i j := by
    intro heq
    have hil : i < l.length := by
      by_contra! hni
      have h0 := getDZeroOfGe l i hni
      omega
    have hmem := mem_sdiff.mp (hf ⟨j,hj⟩)
    apply hmem.2
    refine mem_filter.mpr ⟨hmem.1, ⟨⟨i,hil⟩,hi,?_⟩⟩
    exact heq.symm.trans (ah j hj)
  refine ⟨B, ?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      change (∀ j < k, A j ∈ Icc 1 k) ∧ Set.InjOn A (Set.Iio k)
      exact ⟨fun j hj => ah j hj ▸ (mem_sdiff.mp (hf ⟨j,hj⟩)).1,
        fun j hj t ht hjt => congrArg Fin.val (hfinj ((ah j hj).symm.trans (hjt.trans (ah t ht))))⟩
    | succ i => exact hrow i
  · intro i i' j hne hi hi'
    cases i with
    | zero =>
      cases i' with
      | zero => exact (hne rfl).elim
      | succ i' => exact nr i' j hi' hi
    | succ i =>
      cases i' with
      | zero => exact (nr i j hi hi').symm
      | succ i' => exact hcol i i' j (fun h => hne (congrArg Nat.succ h)) hi hi'

private lemma distinctRows {l : List ℕ} (hl : l.Nodup) : LatinRows l := by
  refine ⟨fun i j => l.getD i 0 - j, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      change l.getD i 0 - j ∈ Icc 1 (l.getD i 0)
      exact mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
    · intro j hj k hk he
      change j < l.getD i 0 at hj
      change k < l.getD i 0 at hk
      change l.getD i 0 - j = l.getD i 0 - k at he
      omega
  · intro i i' j hne hi hi' he
    have hin (r : ℕ) (hr : j < l.getD r 0) : r < l.length := by
      by_contra! h
      have := getDZeroOfGe l r h
      omega
    have hil := hin i hi
    have hi'l := hin i' hi'
    change l.getD i 0 - j = l.getD i' 0 - j at he
    have hlen : l.getD i 0 = l.getD i' 0 := by omega
    rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hi'l] at hlen
    exact hne (hl.getElem_inj_iff.mp hlen)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db486cc7bfb3d50198222dee68ad410205cb51b2/reductions/opg-wide-partition-conjecture.R2.H1.R1.lean#L104 (via LTS Wiki)
private lemma uniformRows {k : ℕ} {l : List ℕ} (hk : 0 < k) (huni : ∀ a ∈ l, a = k)
    (hw : IsWide (↑(k :: l) : Multiset ℕ)) : LatinRows (k :: l) := by
  let m : Multiset ℕ := ↑(k :: l)
  have hall : ∀ a ∈ m, a = k := by
    intro a ha
    rcases List.mem_cons.mp (Multiset.mem_coe.mp ha) with rfl | ha
    · rfl
    · exact huni a ha
  have hsup : m.sup = k := by
    apply le_antisymm (Multiset.sup_le.mpr fun a ha => (hall a ha).le)
    exact Multiset.le_sup (a := k) (by simp [m])
  have hcard := OMA.R_opg_wide_partition_conjecture_R2_H1_R1.card_le_sup_of_isWide m
    (fun a ha => hall a ha ▸ hk) hw
  rw [hsup] at hcard
  have hpos : 1 ≤ m.card := by simp [m]
  have heq : k :: l = List.replicate m.card k := by
    exact List.eq_replicate_length.mpr (fun a ha => hall a (Multiset.mem_coe.mpr ha))
  have hlatin := OMA.R_opg_wide_partition_conjecture_R2_H1_R1.latin_of_rectangle k m.card hpos hcard
  have hsort := OMA.R_opg_wide_partition_conjecture_R2_H1_R1.sortedParts_coe_eq
    (l := List.replicate m.card k) (List.pairwise_replicate.mpr (Or.inr le_rfl))
  simp only [IsLatin, rowLen, hsort] at hlatin
  rw [heq]
  exact hlatin

private def TripleRepeat (l : List ℕ) : Prop :=
  ∃ a, 3 ≤ (↑l : Multiset ℕ).count a

/-- A nonuniform dense core containing a part that occurs at least three times. -/
def H1 : Prop :=
  ∀ (k : ℕ) (l : List ℕ), (k::l).Pairwise (· ≥ ·) → (∀ a ∈ k::l, 0 < a) →
    IsWide (↑(k::l) : Multiset ℕ) → (∃ a ∈ l, a ≠ k) → k < 2*l.length →
    TripleRepeat (k::l) → LatinRows (k::l)

/-- A nonuniform dense core with repetitions, all of multiplicity at most two. -/
def H2 : Prop :=
  ∀ (k : ℕ) (l : List ℕ), (k::l).Pairwise (· ≥ ·) → (∀ a ∈ k::l, 0 < a) →
    IsWide (↑(k::l) : Multiset ℕ) → (∃ a ∈ l, a ≠ k) → k < 2*l.length →
    ¬ (k::l).Nodup → ¬ TripleRepeat (k::l) → LatinRows (k::l)

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 n lam _ _ hw
  have reduceToDense (l : List ℕ) (hs : l.Pairwise (· ≥ ·)) (hp : ∀ a ∈ l, 0 < a)
      (hw : IsWide (↑l : Multiset ℕ)) : LatinRows l := by
    induction l with
    | nil => exact distinctRows List.nodup_nil
    | cons k l ih =>
      by_cases hk : 2*l.length ≤ k
      · have hle : (↑l : Multiset ℕ) ≤ (↑(k::l) : Multiset ℕ) := Multiset.le_cons_self _ _
        exact fillLongest hk (ih (List.pairwise_cons.mp hs).2 (fun a ha => hp a (List.mem_cons_of_mem _ ha))
          (fun m hm => hw m (hm.trans hle)))
      by_cases huniform : ∀ a ∈ l, a = k
      · exact uniformRows (hp k (by simp)) huniform hw
      push Not at huniform
      by_cases hd : (k::l).Nodup
      · exact distinctRows hd
      by_cases ht : TripleRepeat (k::l)
      · exact h1 k l hs hp hw huniform (Nat.lt_of_not_ge hk) ht
      · exact h2 k l hs hp hw huniform (Nat.lt_of_not_ge hk) hd ht
  let l := sortedParts lam.parts
  have hm : (↑l : Multiset ℕ) = lam.parts := Multiset.sort_eq _ _
  have hs : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hp : ∀ a ∈ l, 0 < a := fun a ha => lam.parts_pos (hm ▸ Multiset.mem_coe.mpr ha)
  exact reduceToDense l hs hp (hm.symm ▸ hw)

end OMA.R_opg_wide_partition_conjecture_R2_H1_R1_H1_R1
