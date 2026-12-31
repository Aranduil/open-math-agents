import OMAStatements.S_maximum_clique_disk_graphs_complexity
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- The minimum-radius pivot and the centre distance shortcut are motivated by
-- arXiv:2512.09899, Lemma 11. Here the objective charges lost central disks.

namespace OMA.R_maximum_clique_disk_graphs_complexity_R1
open OMA.S_maximum_clique_disk_graphs_complexity Finset
open scoped Classical

/-- Shrink the outside selection. Restoring any nonempty group of lost
central vertices must now cost strictly more outside vertices than it gains. -/
private lemma prune {n : ℕ} (A Y : Finset (Fin n)) (c : Fin n → ℚ × ℚ) (r : Fin n → ℚ) (k : ℕ) :
    let R (i j : Fin n) := Meets (c i) (r i) (c j) (r j)
    let K (U : Finset (Fin n)) := A.filter fun x => ∀ y ∈ U, R x y
    k ≤ Y.card + (K Y).card →
    ∃ T ⊆ Y, k ≤ T.card + (K T).card ∧
      (T.Nonempty → T.card + (K T).card = k) ∧
      ∀ X ⊆ A \ K T, X.Nonempty →
        X.card < (T.filter fun y => ∃ x ∈ X, ¬ R x y).card := by
  intro R K large
  let L := Y.powerset.filter fun U => k ≤ U.card + (K U).card
  have full : Y ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),large⟩
  obtain ⟨T,ht,best⟩ := exists_min_image L card ⟨Y,full⟩
  obtain ⟨sub,ok⟩ := mem_filter.mp ht
  have inc := mem_powerset.mp sub
  have smaller (U : Finset (Fin n)) (us : U ⊆ T) (lt : U.card < T.card) :
      U.card + (K U).card < k := by
    by_contra! h
    exact lt.not_ge (best U (mem_filter.mpr ⟨mem_powerset.mpr (us.trans inc),h⟩))
  have more (U : Finset (Fin n)) (us : U ⊆ T) : K T ⊆ K U := by
    intro x hx
    obtain ⟨ha,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,fun y hy => h y (us hy)⟩
  refine ⟨T,inc,ok,?_,?_⟩
  · rintro ⟨y,hy⟩
    have e := smaller (T.erase y) (erase_subset _ _) (card_erase_lt_of_mem hy)
    have c := card_le_card (more _ (erase_subset y T))
    rw [card_erase_of_mem hy] at e
    omega
  · intro X hX pos
    let B := T.filter fun y => ∃ x ∈ X, ¬ R x y
    have b : B.Nonempty := by
      obtain ⟨x,hx⟩ := pos
      obtain ⟨ha,hk⟩ := mem_sdiff.mp (hX hx)
      have ex : ¬ ∀ y ∈ T, R x y := fun h => hk (mem_filter.mpr ⟨ha,h⟩)
      push Not at ex
      obtain ⟨y,hy,bad⟩ := ex
      exact ⟨y,mem_filter.mpr ⟨hy,x,hx,bad⟩⟩
    have gain : X ∪ K T ⊆ K (T \ B) := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · refine mem_filter.mpr ⟨(mem_sdiff.mp (hX h)).1,?_⟩
        intro y hy
        obtain ⟨hty,out⟩ := mem_sdiff.mp hy
        exact Classical.byContradiction fun e => out (mem_filter.mpr ⟨hty,x,h,e⟩)
      · exact more _ sdiff_subset h
    have dis : Disjoint X (K T) :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hX hx)).2
    have c := card_le_card gain
    rw [card_union_of_disjoint dis] at c
    have e := card_sdiff_add_card_eq_card (show B ⊆ T from filter_subset _ _)
    have bp := card_pos.mpr b
    have z := smaller (T \ B) sdiff_subset (by omega)
    change X.card < B.card
    omega

/-- The strict expansion condition supplies ordinary matchings even after
the removal of any one outside vertex. -/
private lemma avoid {n : ℕ} (L T : Finset (Fin n)) (c : Fin n → ℚ × ℚ) (r : Fin n → ℚ) :
    let R (i j : Fin n) := Meets (c i) (r i) (c j) (r j)
    (∀ X ⊆ L, X.Nonempty →
      X.card < (T.filter fun y => ∃ x ∈ X, ¬ R x y).card) → ∀ v : Fin n,
    ∃ f : ↥L → Fin n, Function.Injective f ∧
      ∀ x, f x ∈ T ∧ f x ≠ v ∧ ¬ R x.val (f x) := by
  intro R expand v
  let choices (x : ↥L) := (T.erase v).filter fun y => ¬ R x.val y
  have hall (U : Finset ↥L) : U.card ≤ (U.biUnion choices).card := by
    by_cases zero : U = ∅
    · simp [zero]
    let X := U.image Subtype.val
    have sub : X ⊆ L := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    have e : X.card = U.card := card_image_of_injective _ Subtype.val_injective
    have pos : X.Nonempty := by rw [← card_pos,e]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
    have less := expand X sub pos
    have cover : (T.filter fun y => ∃ x ∈ X, ¬ R x y) ⊆ insert v (U.biUnion choices) := by
      intro y hy
      obtain ⟨ht,x,hx,bad⟩ := mem_filter.mp hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      by_cases eq : y = v
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
          ⟨i,hi,mem_filter.mpr ⟨mem_erase.mpr ⟨eq,ht⟩,bad⟩⟩))
    have h := (card_le_card cover).trans (card_insert_le _ _)
    omega
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨f,inj,fun x => ?_⟩
  obtain ⟨ht,bad⟩ := mem_filter.mp (hit x)
  exact ⟨(mem_erase.mp ht).2,(mem_erase.mp ht).1,bad⟩

/-- Within the pivot neighbourhood only pairs that are farther apart
than either centre is from the pivot need a test. Central disks always meet. -/
def H1 : Prop :=
  ∀ (o p q : ℚ × ℚ) (t r s : ℚ), 0 ≤ t → t ≤ r → t ≤ s →
    Meets o t p r → Meets o t q s →
    ((Meets o 0 p r ∧ Meets o 0 q s) ∨
      (p.1-q.1)^2 + (p.2-q.2)^2 ≤
        max ((o.1-p.1)^2 + (o.2-p.2)^2) ((o.1-q.1)^2 + (o.2-q.2)^2)) →
    Meets p r q s

/-- A single indexed pivot. Only disks outside its centre are selected.
The compatible central disks are included automatically. -/
def H2 : Prop :=
  ∃ B : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool B) ∧
    ∀ (n k : ℕ) (c : Fin n → ℚ × ℚ) (r : Fin n → ℚ), (∀ i, 0 ≤ r i) →
    ∀ a : Fin n,
      let R (i j : Fin n) := Meets (c i) (r i) (c j) (r j)
      let d (i j : Fin n) := ((c i).1-(c j).1)^2 + ((c i).2-(c j).2)^2
      let V := univ.filter fun i => r a ≤ r i ∧ R a i
      let A := V.filter fun i => Meets (c a) 0 (c i) (r i)
      let K (T : Finset (Fin n)) := A.filter fun x => ∀ y ∈ T, R x y
      B (code a.val ++ instCode c r k) = true ↔
        ∃ T ⊆ V \ A,
          k ≤ T.card + (K T).card ∧
          (T.Nonempty → T.card + (K T).card = k) ∧
          (∀ i ∈ T, ∀ j ∈ T, max (d a i) (d a j) < d i j → R i j) ∧
          ∀ v : Fin n, ∃ f : ↥(A \ K T) → Fin n, Function.Injective f ∧
            ∀ x, f x ∈ T ∧ f x ≠ v ∧ ¬ R x.val (f x)

/-- Machine-level closure under an indexed disjunction. This has no
geometric correctness condition on the subroutine. -/
def H3 : Prop :=
  ∀ B : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool B) →
    ∃ A : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool A) ∧
      ∀ (n k : ℕ) (c : Fin n → ℚ × ℚ) (r : Fin n → ℚ),
        A (instCode c r k) = true ↔
          k = 0 ∨ ∃ a : Fin n, B (code a.val ++ instCode c r k) = true

theorem main : H1 → H2 → H3 → type_of% @OMA.S_maximum_clique_disk_graphs_complexity.main := by
  rintro geo ⟨B,poly,test⟩ combine
  obtain ⟨answer,time,loop⟩ := combine B poly
  refine ⟨answer,time,?_⟩
  intro n k c r pos
  let R (i j : Fin n) := Meets (c i) (r i) (c j) (r j)
  let d (i j : Fin n) := ((c i).1-(c j).1)^2 + ((c i).2-(c j).2)^2
  have swap (i j) (h : R i j) : R j i := by
    unfold R Meets at h ⊢
    linarith only [h]
  have self (i) : R i i := by
    unfold R Meets
    simp only [sub_self]
    nlinarith [sq_nonneg (r i + r i)]
  rw [loop n k c r]
  constructor
  · rintro (rfl|⟨a,yes⟩)
    · exact ⟨∅,Nat.zero_le _,by simp⟩
    let V := univ.filter fun i => r a ≤ r i ∧ R a i
    let A := V.filter fun i => Meets (c a) 0 (c i) (r i)
    obtain ⟨T,ts,large,_,far,_⟩ := (test n k c r pos a).mp yes
    let K := A.filter fun x => ∀ y ∈ T, R x y
    have tv : T ⊆ V \ A := ts
    have dis : Disjoint T K := disjoint_left.mpr fun _ ht hk =>
      (mem_sdiff.mp (tv ht)).2 (mem_filter.mp hk).1
    have check (i) (hi : i ∈ V) (j) (hj : j ∈ V) :
        ((Meets (c a) 0 (c i) (r i) ∧ Meets (c a) 0 (c j) (r j)) ∨
          d i j ≤ max (d a i) (d a j)) → R i j := by
      obtain ⟨ri,ai⟩ := (mem_filter.mp hi).2
      obtain ⟨rj,aj⟩ := (mem_filter.mp hj).2
      exact geo _ _ _ _ _ _ (pos a) ri rj ai aj
    refine ⟨T ∪ K,by rw [card_union_of_disjoint dis]; exact large,?_⟩
    intro i hi j hj _
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with g|g
    · rcases le_or_gt (d i j) (max (d a i) (d a j)) with e|e
      · exact check i (mem_sdiff.mp (tv h)).1 j (mem_sdiff.mp (tv g)).1 (Or.inr e)
      · exact far i h j g e
    · exact swap _ _ ((mem_filter.mp g).2 i h)
    · exact (mem_filter.mp h).2 j g
    · obtain ⟨iv,ia⟩ := mem_filter.mp (mem_filter.mp h).1
      obtain ⟨jv,ja⟩ := mem_filter.mp (mem_filter.mp g).1
      exact check i iv j jv (Or.inl ⟨ia,ja⟩)
  · rintro ⟨S,hs,cl⟩
    by_cases zero : k = 0
    · exact Or.inl zero
    have pair (i) (hi : i ∈ S) (j) (hj : j ∈ S) : R i j := by
      by_cases eq : i = j
      · subst j; exact self _
      · exact cl i hi j hj eq
    obtain ⟨a,ha,small⟩ := exists_min_image S r (card_pos.mp (by omega))
    refine Or.inr ⟨a,(test n k c r pos a).mpr ?_⟩
    let V := univ.filter fun i => r a ≤ r i ∧ R a i
    let A := V.filter fun i => Meets (c a) 0 (c i) (r i)
    let Y := S \ A
    let K (U : Finset (Fin n)) := A.filter fun x => ∀ y ∈ U, R x y
    have sub : S ⊆ V := fun i hi => mem_filter.mpr
      ⟨mem_univ _,small i hi,pair a ha i hi⟩
    have sy : S ⊆ Y ∪ K Y := by
      intro i hi
      by_cases h : i ∈ A
      · exact mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨h,fun j hj => pair i hi j (mem_sdiff.mp hj).1⟩))
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hi,h⟩))
    have big := hs.trans ((card_le_card sy).trans (card_union_le _ _))
    obtain ⟨T,ty,large,eq,expand⟩ := prune A Y c r k big
    have tv : T ⊆ V \ A := by
      intro i hi
      obtain ⟨h,g⟩ := mem_sdiff.mp (ty hi)
      exact mem_sdiff.mpr ⟨sub h,g⟩
    exact ⟨T,tv,large,eq,fun i hi j hj _ =>
      pair i (mem_sdiff.mp (ty hi)).1 j (mem_sdiff.mp (ty hj)).1,avoid _ _ c r expand⟩


end OMA.R_maximum_clique_disk_graphs_complexity_R1
