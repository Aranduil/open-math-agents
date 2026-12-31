import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H2_R1

/-! Minimum covers of the half-minus-one columns by join irreducibles. -/
-- Credit: @kumagi

namespace OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1_H2_R2

open Finset

/-- Three generators cover the peaks, but no two do. -/
def H1 : Prop := ∀ (n : ℕ) (A : Finset (Finset (Fin n))),
    ∅ ∈ A → UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.Nonempty → 4 ≤ X.card) →
    let I := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
    let P := univ.filter fun i : Fin n => 2 * (A.filter fun X => i ∈ X).card + 1 = A.card
    (∀ T ⊆ I, T.card ≤ 2 → ∃ i ∈ P, ∀ X ∈ T, i ∉ X) →
    ∀ S ⊆ I, S.card = 3 → (∀ i ∈ P, ∃ X ∈ S, i ∈ X) →
    (∀ X ∈ S, ∃ i ∈ P, ∀ Y ∈ S, i ∈ Y ↔ Y = X) →
    (∀ T ⊆ S, T.sup id ∈ A) →
    Set.InjOn (fun T : Finset (Finset (Fin n)) => T.sup id) ↑S.powerset →
    2 ^ S.card + 3 ≤ A.card →
    ∃ i : Fin n, A.card ≤ 2 * (A.filter fun X => i ∈ X).card

/-- Every triple misses a peak. -/
def H2 : Prop := ∀ (n : ℕ) (A : Finset (Finset (Fin n))),
    ∅ ∈ A → UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.Nonempty → 4 ≤ X.card) →
    let I := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
    let P := univ.filter fun i : Fin n => 2 * (A.filter fun X => i ∈ X).card + 1 = A.card
    (∀ T ⊆ I, T.card ≤ 3 → ∃ i ∈ P, ∀ X ∈ T, i ∉ X) →
    ∀ S ⊆ I, 4 ≤ S.card → (∀ i ∈ P, ∃ X ∈ S, i ∈ X) →
    (∀ X ∈ S, ∃ i ∈ P, ∀ Y ∈ S, i ∈ Y ↔ Y = X) →
    (∀ T ⊆ S, T.sup id ∈ A) →
    Set.InjOn (fun T : Finset (Finset (Fin n)) => T.sup id) ↑S.powerset →
    2 ^ S.card + 3 ≤ A.card →
    ∃ i : Fin n, A.card ≤ 2 * (A.filter fun X => i ∈ X).card

variable {n : ℕ} {A : Finset (Finset (Fin n))}

theorem irreducible_below (i : Fin n) (hi : ∃ X ∈ A, i ∈ X) :
    ∃ X ∈ A, i ∈ X ∧ ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X := by
  obtain ⟨X,hX,hmin⟩ := exists_min_image (A.filter fun X => i ∈ X) card
    (by obtain ⟨Y,hY,hiY⟩ := hi; exact ⟨Y, mem_filter.mpr ⟨hY,hiY⟩⟩)
  obtain ⟨ha,hx⟩ := mem_filter.mp hX
  refine ⟨X,ha,hx,?_⟩
  rintro Y hY Z hZ rfl
  rcases mem_union.mp hx with hy|hz
  · exact Or.inl (eq_of_subset_of_card_le subset_union_left (hmin Y (mem_filter.mpr ⟨hY,hy⟩)))
  · exact Or.inr (eq_of_subset_of_card_le subset_union_right (hmin Z (mem_filter.mpr ⟨hZ,hz⟩)))

theorem five (hc : UnionClosed.IsUnionClosed A) (ha : 2 ≤ A.card)
    (hb : ∀ i : Fin n, 2 * (A.filter fun X => i ∈ X).card < A.card) : 5 ≤ A.card := by
  by_contra! hsmall
  obtain ⟨X,hX,hne⟩ := exists_mem_ne (show 1 < A.card by omega) ∅
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  have unique : ∀ Y ∈ A, Y.Nonempty → ∀ Z ∈ A, Y ⊆ Z → Y = Z := by
    intro Y hY hy Z hZ hs
    obtain ⟨j,hj⟩ := hy
    by_contra hn
    have h2 := one_lt_card.mpr
      (show ∃ U ∈ A.filter (fun X => j ∈ X), ∃ V ∈ A.filter (fun X => j ∈ X), U ≠ V from
        ⟨Y,mem_filter.mpr ⟨hY,hj⟩,Z,mem_filter.mpr ⟨hZ,hs hj⟩,hn⟩)
    specialize hb j
    omega
  have hh : A ⊆ {∅, X} := by
    intro Y hY
    by_cases hy : Y = ∅
    · simp [hy]
    have eq := (unique Y hY (nonempty_iff_ne_empty.mpr hy) (Y ∪ X)
      (hc Y hY X hX) subset_union_left).trans
      (unique X hX ⟨i,hi⟩ (Y ∪ X) (hc Y hY X hX) subset_union_right).symm
    simp [eq]
  have hu := card_le_card hh
  have h1 : 0 < (A.filter fun Z => i ∈ Z).card := card_pos.mpr ⟨X,mem_filter.mpr ⟨hX,hi⟩⟩
  specialize hb i
  have h2 := card_insert_le (∅ : Finset (Fin n)) {X}
  rw [card_singleton] at h2
  omega

theorem slack (hc : UnionClosed.IsUnionClosed A)
    (hb : ∀ i : Fin n, 2 * (A.filter fun X => i ∈ X).card < A.card)
    (ho : ∃ k, 2*k+1 = A.card) {S : Finset (Finset (Fin n))} (hs : 3 ≤ S.card)
    (hn : ∀ X ∈ S, X.Nonempty)
    (hm : ∀ T ⊆ S, T.sup id ∈ A)
    (hi : Set.InjOn (fun T : Finset (Finset (Fin n)) => T.sup id) ↑S.powerset) :
    2 ^ S.card + 3 ≤ A.card := by
  let C := S.powerset.image (fun T => T.sup id)
  have hC : C ⊆ A := image_subset_iff.mpr fun T ht => hm T (mem_powerset.mp ht)
  have hcard : C.card = 2^S.card := (card_image_of_injOn hi).trans (card_powerset _)
  have hp : 2^S.card = 2 * 2^(S.card-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ S.card by omega), pow_succ, mul_comm]
  obtain ⟨k,hk⟩ := ho
  by_contra! h
  have hdiff := card_sdiff_add_card_eq_card hC
  obtain ⟨W,hw⟩ := card_eq_one.mp (show (A \ C).card = 1 by omega)
  have outside : ∀ Z ∈ A, Z ∉ C → Z = W := by
    intro Z hz hzc
    exact mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hz,hzc⟩ : Z ∈ ({W} : Finset _))
  have hW : W ∈ A \ C := by rw [hw]; simp
  obtain ⟨hwa,hwc⟩ := mem_sdiff.mp hW
  have avoid : ∀ X ∈ S, ∀ i ∈ X, i ∉ W := by
    intro X hx i hiX hiW
    let F := A.filter fun Z => i ∈ Z
    have hs' : 2^(S.card-1) ≤ (F.erase W).card := by
      rw [← card_erase_of_mem hx, ← card_powerset]
      have sub : ∀ T ∈ (S.erase X).powerset, insert X T ⊆ S :=
        fun T ht => insert_subset hx (subset_trans (mem_powerset.mp ht) (erase_subset _ _))
      apply card_le_card_of_injOn (fun T => (insert X T).sup id)
      · intro T ht
        have ht' := sub T ht
        have hin : (insert X T).sup id ∈ C :=
          mem_image.mpr ⟨_, mem_powerset.mpr ht',rfl⟩
        refine mem_erase.mpr ⟨fun he => hwc (he ▸ hin), mem_filter.mpr ⟨hm _ ht',?_⟩⟩
        exact mem_sup.mpr ⟨X,mem_insert_self _ _, hiX⟩
      · intro T ht U hu he
        have heq := hi (mem_powerset.mpr (sub T ht)) (mem_powerset.mpr (sub U hu)) he
        have hnT : X ∉ T := fun h => notMem_erase _ _ (mem_powerset.mp ht h)
        have hnU : X ∉ U := fun h => notMem_erase _ _ (mem_powerset.mp hu h)
        change insert X T = insert X U at heq
        simpa [hnT, hnU] using congrArg (fun V => V.erase X) heq
    have hf : W ∈ F := mem_filter.mpr ⟨hwa,hiW⟩
    have hl : 2 * F.card < A.card := hb i
    have he := card_erase_add_one hf
    omega
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨i,hix⟩ := hn X hx
  have hxa : X ∈ A := by simpa using hm {X} (singleton_subset_iff.mpr hx)
  have hwne : W.Nonempty := nonempty_iff_ne_empty.mpr fun he =>
    hwc (mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _), by simp [he]⟩)
  obtain ⟨j,hj⟩ := hwne
  have hu : W ∪ X ∉ C := by
    intro hu
    obtain ⟨T,ht,het⟩ := mem_image.mp hu
    have hj' : j ∈ T.sup id := het.symm ▸ mem_union_left X hj
    obtain ⟨Y,hy,hjy⟩ := mem_sup.mp hj'
    exact avoid Y (mem_powerset.mp ht hy) j hjy hj
  have heu := outside _ (hc W hwa X hxa) hu
  exact avoid X hx i hix (heu ▸ mem_union_right W hix)

theorem cube (he : ∅ ∈ A) (hc : UnionClosed.IsUnionClosed A) {T : Finset (Finset (Fin n))}
    (ht : T ⊆ A) : T.sup id ∈ A := by
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert X T hx ih =>
    rw [sup_insert]
    exact hc X (ht (mem_insert_self _ _)) _ (ih (subset_trans (subset_insert _ _) ht))

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2 n B hn he ht hc hl _
  by_contra! hb
  classical
  let U := B.powerset.filter fun A => ∅ ∈ A ∧ UnionClosed.IsUnionClosed A ∧
    2 ≤ A.card ∧ ∀ i : Fin n, 2 * (A.filter fun X => i ∈ X).card < A.card
  have hbu : B ∈ U := by
    have hne : (∅ : Finset (Fin n)) ≠ univ := by
      intro h
      have hcard := congrArg card h
      simp at hcard
      omega
    exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), he,hc,
      one_lt_card.mpr ⟨_,he,_,ht,hne⟩, hb⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image U card ⟨_,hbu⟩
  obtain ⟨hab,he',hc',ha',hb'⟩ := mem_filter.mp ha
  have hsub := mem_powerset.mp hab
  have hsize := five hc' ha' hb'
  let I := A.filter fun X => X.Nonempty ∧
      ∀ Y ∈ A, ∀ Z ∈ A, Y ∪ Z = X → Y = X ∨ Z = X
  let P := univ.filter fun i : Fin n => 2 * (A.filter fun X => i ∈ X).card + 1 = A.card
  have sub : I ⊆ A := filter_subset _ _
  have cover : ∀ i : Fin n, (∃ X ∈ A, i ∈ X) → ∃ X ∈ I, i ∈ X := by
    intro i hi
    obtain ⟨X,hx,hix,hir⟩ := irreducible_below i hi
    exact ⟨_,mem_filter.mpr ⟨hx,⟨i,hix⟩,hir⟩,hix⟩
  have single : I.Nonempty := by
    obtain ⟨X,hx,hne⟩ := exists_mem_ne (show 1 < A.card by omega) ∅
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨Y,hy,_⟩ := cover i ⟨X,hx,hi⟩
    exact ⟨Y,hy⟩
  have drop : ∀ T ⊆ I, 0 < T.card → T.card ≤ 2 →
      ∃ i : Fin n, (A \ T).card ≤ 2 * ((A \ T).filter fun X => i ∈ X).card := by
    intro T hti hpos htwo
    have hta := subset_trans hti sub
    have cc := card_sdiff_add_card_eq_card hta
    have hkeep : ∅ ∈ A \ T := mem_sdiff.mpr ⟨he',fun h =>
      not_nonempty_empty (mem_filter.mp (hti h)).2.1⟩
    have hclosed : UnionClosed.IsUnionClosed (A \ T) := by
      intro X hx Y hy
      obtain ⟨hxa,hxt⟩ := mem_sdiff.mp hx
      obtain ⟨hya,hyt⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hc' X hxa Y hya,fun h => ?_⟩
      rcases (mem_filter.mp (hti h)).2.2 X hxa Y hya rfl with hX|hY
      · exact hxt (hX.symm ▸ h)
      · exact hyt (hY.symm ▸ h)
    by_contra! hh
    have hm := hmin (A \ T) (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_trans sdiff_subset hsub),hkeep,hclosed,by omega,hh⟩)
    omega
  obtain ⟨X,hx⟩ := single
  have hodd : ∃ k : ℕ, 2*k+1 = A.card := by
    obtain ⟨i,hi⟩ := drop {X} (singleton_subset_iff.mpr hx) (by simp) (by simp)
    have hle := card_le_card (filter_subset_filter (fun Z => i ∈ Z)
      (show A \ {X} ⊆ A from sdiff_subset))
    have cs := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (sub hx))
    rw [card_singleton] at cs
    have := hb' i
    exact ⟨(A.filter fun Z => i ∈ Z).card,by omega⟩
  have miss : ∀ T ⊆ I, T.card ≤ 2 → ∃ i ∈ P, ∀ Y ∈ T, i ∉ Y := by
    have aux : ∀ T ⊆ I, 0 < T.card → T.card ≤ 2 → ∃ i ∈ P, ∀ Y ∈ T, i ∉ Y := by
      intro T hti hpos htwo
      have hta := subset_trans hti sub
      have cc := card_sdiff_add_card_eq_card hta
      obtain ⟨i,hi⟩ := drop T hti hpos htwo
      have hle := card_le_card (filter_subset_filter (fun X => i ∈ X)
        (show A \ T ⊆ A from sdiff_subset))
      have hbi := hb' i
      have hi0 : ∀ X ∈ T, i ∉ X := by
        intro X hx hix
        have hlt := card_lt_card (show ((A \ T).filter fun X => i ∈ X) ⊂
            (A.filter fun X => i ∈ X) from
          ⟨filter_subset_filter _ sdiff_subset,fun hh =>
            (mem_sdiff.mp (mem_filter.mp (hh (mem_filter.mpr ⟨hta hx,hix⟩))).1).2 hx⟩)
        omega
      obtain ⟨k,hk⟩ := hodd
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,hi0⟩
    intro T ht hle
    by_cases hpos : 0 < T.card
    · exact aux T ht hpos hle
    obtain ⟨i,hi,_⟩ := aux {X} (singleton_subset_iff.mpr hx) (by simp) (by simp)
    exact ⟨i,hi,by simp [card_eq_zero.mp (by omega : T.card = 0)]⟩
  let V := I.powerset.filter fun T => ∀ i ∈ P, ∃ Y ∈ T, i ∈ Y
  have hvi : I ∈ V := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩
    intro i hi
    have hei := (mem_filter.mp hi).2
    obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < (A.filter fun Z => i ∈ Z).card by omega)
    exact cover i ⟨Y,mem_filter.mp hy⟩
  obtain ⟨S,hs,hsmall⟩ := exists_min_image V card ⟨I,hvi⟩
  obtain ⟨hs',hcov⟩ := mem_filter.mp hs
  have hsi := mem_powerset.mp hs'
  have hshort : ∀ T ⊆ I, T.card < S.card → ∃ i ∈ P, ∀ Y ∈ T, i ∉ Y := by
    intro T ht hlt
    by_contra! h
    exact hlt.not_ge (hsmall T (mem_filter.mpr ⟨mem_powerset.mpr ht,h⟩))
  have hthree : 3 ≤ S.card := by
    by_contra! h
    obtain ⟨i,hi,hno⟩ := miss S hsi (by omega)
    obtain ⟨Y,hy,hiy⟩ := hcov i hi
    exact hno Y hy hiy
  have priv : ∀ Y ∈ S, ∃ i ∈ P, ∀ Z ∈ S, i ∈ Z ↔ Z = Y := by
    intro Y hy
    obtain ⟨i,hi,hno⟩ := hshort (S.erase Y) (subset_trans (erase_subset _ _) hsi)
      (card_erase_lt_of_mem hy)
    obtain ⟨Z,hz,hiz⟩ := hcov i hi
    have force : ∀ W ∈ S, i ∈ W → W = Y := fun W hw hiw =>
      Classical.byContradiction fun h => hno W (mem_erase.mpr ⟨h,hw⟩) hiw
    have hiy : i ∈ Y := force Z hz hiz ▸ hiz
    exact ⟨i,hi,fun W hw => ⟨force W hw,fun he => he.symm ▸ hiy⟩⟩
  have hinj : Set.InjOn (fun T : Finset (Finset (Fin n)) => T.sup id) ↑S.powerset := by
    intro T ht U hu heq
    change T.sup id = U.sup id at heq
    have hts := mem_powerset.mp ht
    have hus := mem_powerset.mp hu
    ext Y
    by_cases hy : Y ∈ S
    · obtain ⟨i,_,hi⟩ := priv Y hy
      have test : ∀ W ⊆ S, Y ∈ W ↔ i ∈ W.sup id := by
        intro W hw
        constructor
        · exact fun h => mem_sup.mpr ⟨Y,h,(hi Y hy).mpr rfl⟩
        · intro h
          obtain ⟨Z,hz,hiz⟩ := mem_sup.mp h
          exact (hi Z (hw hz)).mp hiz ▸ hz
      rw [test T hts,test U hus,heq]
    · exact iff_of_false (fun h => hy (hts h)) (fun h => hy (hus h))
  have hm : ∀ T ⊆ S, T.sup id ∈ A :=
    fun T h => cube he' hc' (subset_trans h (subset_trans hsi sub))
  have hg := slack hc' hb' hodd hthree (fun Y hy => (mem_filter.mp (hsi hy)).2.1) hm hinj
  have hl' := fun Y (hy : Y ∈ A) => hl Y (hsub hy)
  have win : ∃ i : Fin n, A.card ≤ 2 * (A.filter fun Y => i ∈ Y).card := by
    by_cases eq : S.card = 3
    · exact h1 n A he' hc' hl' miss S hsi eq hcov priv hm hinj hg
    · exact h2 n A he' hc' hl' (fun T ht h => hshort T ht (by omega))
        S hsi (by omega) hcov priv hm hinj hg
  obtain ⟨i,hi⟩ := win
  exact (hb' i).not_ge hi

end OMA.R_UnionClosed_union_closed_R1_H3_R3_H2_R1_H2_R2
