import OMAReductions.R_efx_existence_additive_R3_H2_R1
import Mathlib.Combinatorics.Hall.Finite

-- Credit: @mikkolaaks0
-- Source: https://lefttosolve.com/cs/p/efx-existence-additive
-- Background: https://arxiv.org/abs/2608.08590 and https://arxiv.org/abs/2002.05119
-- Source: reductions/efx-existence-additive.R2.H2.R1.lean by @qixingyiguan
-- for the partition representation, the common least good step, envy-cycle
-- rotation and conversion to IsEFX. We use these with positive, possibly tied values.

/-!
Removing a full matching of favorite goods leaves the same agents on a
smaller set. Any EFX partition of that set lifts, even for comparisons
where the newly assigned favorite is itself the deleted good. Alternate
this removal with removal of common least goods until neither applies.

A smallest Hall obstruction to the next favorite round has deficiency
exactly one. It is either two agents with a unique common favorite or a
larger tight obstruction in which all proper subfamilies pass Hall.
The parent guarantees the first round, so both unresolved cases require
at least n unused goods and strictly more than n remaining goods.
-/

namespace OMA.R_efx_existence_additive_R3_H2_R1_H1_R1

open Finset OMA.S_efx_existence_additive

/-- Two agents both have exactly the same singleton favorite set. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 < w i g) →
    ∀ S : Finset (Fin m), n < S.card → S.card + n ≤ m →
    (¬ ∃ g ∈ S, ∀ i, ∀ x ∈ S, w i g ≤ w i x) →
    let top := fun i => S.filter (fun g => ∀ x ∈ S, w i x ≤ w i g)
    (∃ i j : Fin n, i ≠ j ∧ ∃ g, top i = {g} ∧ top j = {g}) →
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ B j, w i x) ≤ (∑ x ∈ B i, w i x) + w i g

/-- A minimal obstruction of size at least three and deficiency one. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 < w i g) →
    ∀ S : Finset (Fin m), n < S.card → S.card + n ≤ m →
    (¬ ∃ g ∈ S, ∀ i, ∀ x ∈ S, w i g ≤ w i x) →
    let top := fun i => S.filter (fun g => ∀ x ∈ S, w i x ≤ w i g)
    (∃ A : Finset (Fin n), 3 ≤ A.card ∧ (A.biUnion top).card + 1 = A.card ∧
      ∀ T ⊂ A, T.card ≤ (T.biUnion top).card) →
    ∃ B : Fin n → Finset (Fin m),
      (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
      (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
      ∀ i j g, g ∈ B j → (∑ x ∈ B j, w i x) ≤ (∑ x ∈ B i, w i x) + w i g

/-- If every bundle is envied, a permutation makes a strict Pareto improvement.
A minimal nonempty forward invariant set of the chosen enviers is a cycle. -/
lemma rotate {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℝ)
    (h : ∀ j, ∃ i, u i i < u i j) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, u i i ≤ u i (p i)) ∧ ∃ i, u i i < u i (p i) := by
  classical
  choose f hf using h
  let L := (univ : Finset (Finset (Fin n))).filter
    (fun S => S.Nonempty ∧ ∀ i ∈ S, f i ∈ S)
  have ne : L.Nonempty := ⟨univ, mem_filter.mpr
    ⟨mem_univ _, ⟨⟨0, hn⟩, mem_univ _⟩, fun _ _ => mem_univ _⟩⟩
  obtain ⟨S, hs, least⟩ := exists_min_image L Finset.card ne
  obtain ⟨_, ⟨x,hx⟩, closed⟩ := mem_filter.mp hs
  have sub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact closed z hz
  have eq : S.image f = S := eq_of_subset_of_card_le sub (least _ (mem_filter.mpr
    ⟨mem_univ _, ⟨f x, mem_image_of_mem _ hx⟩, fun y hy => mem_image_of_mem _ (sub hy)⟩))
  let q := fun j => if j ∈ S then f j else j
  have onto : Function.Surjective q := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨z,hz,e⟩ := mem_image.mp (show y ∈ S.image f by rwa [eq])
      exact ⟨z, by simpa [q,hz] using e⟩
    · exact ⟨y, if_neg hy⟩
  let e := Equiv.ofBijective q ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  have better (j) (hj : j ∈ S) : u (e j) (e j) < u (e j) j := by
    have ee : e j = f j := if_pos hj
    rw [ee]
    exact hf j
  refine ⟨e.symm, ?_, e x, by simpa using better x hx⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  by_cases hj : j ∈ S
  · exact (better j hj).le
  · rw [show e j = j from if_neg hj]

/-- Failure of a full favorite round has a tight witness with no
smaller violation, even when individual favorites are tied. -/
private lemma obstruction {n m : ℕ} (T : Fin n → Finset (Fin m))
    (ne : ∀ i, (T i).Nonempty)
    (miss : ¬ ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, f i ∈ T i) :
    (∃ i j : Fin n, i ≠ j ∧ ∃ g, T i = {g} ∧ T j = {g}) ∨
    ∃ A : Finset (Fin n), 3 ≤ A.card ∧ (A.biUnion T).card + 1 = A.card ∧
      ∀ U ⊂ A, U.card ≤ (U.biUnion T).card := by
  classical
  have bad := mt (all_card_le_biUnion_card_iff_existsInjective' T).mp miss
  push Not at bad
  let L := univ.filter (fun A : Finset (Fin n) => (A.biUnion T).card < A.card)
  have ex : L.Nonempty := by
    obtain ⟨A,hA⟩ := bad
    exact ⟨A, mem_filter.mpr ⟨mem_univ _,hA⟩⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image L Finset.card ex
  have ha' : (A.biUnion T).card < A.card := (mem_filter.mp ha).2
  have minimal (U : Finset (Fin n)) (hu : U ⊂ A) : U.card ≤ (U.biUnion T).card := by
    by_contra! h
    exact (card_lt_card hu).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have bound := minimal _ (erase_ssubset hi)
  rw [card_erase_of_mem hi] at bound
  have mono : (A.erase i).biUnion T ⊆ A.biUnion T := by
    intro g hg
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨j,(mem_erase.mp hj).2,h⟩
  have lo : 0 < (A.biUnion T).card := by
    obtain ⟨g,hg⟩ := ne i
    exact card_pos.mpr ⟨g, mem_biUnion.mpr ⟨i,hi,hg⟩⟩
  have eq : (A.biUnion T).card + 1 = A.card := by
    have := card_le_card mono
    omega
  by_cases large : 3 ≤ A.card
  · exact Or.inr ⟨A,large,eq,minimal⟩
  obtain ⟨j,k,hjk,hA⟩ := card_eq_two.mp (show A.card = 2 by omega)
  obtain ⟨g,hg⟩ := card_eq_one.mp (show (A.biUnion T).card = 1 by omega)
  have single (a) (ha : a ∈ A) : T a = {g} := by
    apply eq_of_subset_of_card_le
    · rw [← hg]
      exact fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩
    · rw [card_singleton]
      exact card_pos.mpr (ne a)
  exact Or.inl ⟨j,k,hjk,g,single j (by simp [hA]),single k (by simp [hA])⟩

/-- Giving every agent a different favorite extends *any* EFX partition
of the residue. When the deleted item is a favorite, delete an old item
first, charging its value to the observer's own favorite. -/
private lemma restore {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (pos : ∀ i g, 0 < w i g) (S : Finset (Fin m)) (f : Fin n → Fin m)
    (inj : Function.Injective f) (hf : ∀ i, f i ∈ S)
    (top : ∀ i, ∀ x ∈ S, w i x ≤ w i (f i)) (B : Fin n → Finset (Fin m))
    (cover : ∀ g, g ∈ S \ univ.image f ↔ ∃ j, g ∈ B j)
    (uniq : ∀ g i j, g ∈ B i → g ∈ B j → i = j)
    (fair : ∀ i j g, g ∈ B j → (∑ x ∈ B j, w i x) ≤ (∑ x ∈ B i, w i x) + w i g) :
    let C := fun i => insert (f i) (B i)
    (∀ g, g ∈ S ↔ ∃ j, g ∈ C j) ∧
    (∀ g i j, g ∈ C i → g ∈ C j → i = j) ∧
    ∀ i j g, g ∈ C j → (∑ x ∈ C j, w i x) ≤ (∑ x ∈ C i, w i x) + w i g := by
  classical
  have old {j x} (h : x ∈ B j) : x ∈ S ∧ x ∉ univ.image f :=
    mem_sdiff.mp ((cover x).mpr ⟨j,h⟩)
  have fresh (i j) : f i ∉ B j := fun h =>
    (old h).2 (mem_image_of_mem f (mem_univ i))
  refine ⟨?_,?_,?_⟩
  · intro g
    constructor
    · intro hg
      by_cases h : g ∈ univ.image f
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact ⟨j,mem_insert_self _ _⟩
      obtain ⟨j,hj⟩ := (cover g).mp (mem_sdiff.mpr ⟨hg,h⟩)
      exact ⟨j,mem_insert_of_mem hj⟩
    · rintro ⟨j,hg⟩
      rcases mem_insert.mp hg with rfl | ho
      · exact hf j
      · exact (old ho).1
  · intro g i j hi hj
    rcases mem_insert.mp hi with a | b <;> rcases mem_insert.mp hj with c | d
    · exact inj (a.symm.trans c)
    · exact (fresh i j (a ▸ d)).elim
    · exact (fresh j i (c ▸ b)).elim
    · exact uniq _ _ _ b d
  · intro i j g h
    rw [sum_insert (fresh j j), sum_insert (fresh i i)]
    rcases mem_insert.mp h with rfl | h
    · by_cases ne : (B j).Nonempty
      · obtain ⟨x,hx⟩ := ne
        linarith [fair i j x hx, top i x (old hx).1]
      rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]
      have hsum : 0 ≤ ∑ x ∈ B i, w i x := sum_nonneg fun x _ => (pos i x).le
      linarith [pos i (f i)]
    · linarith [fair i j g h, top i (f j) (hf j)]

private lemma afterRound (n m : ℕ) (w : Fin n → Fin m → ℝ)
    (hn : 0 < n) (pos : ∀ i g, 0 < w i g)
    (top : ∃ f : Fin n ↪ Fin m, ∀ i g, w i g ≤ w i (f i))
    (res : 2*n < m → H1 ∧ H2) : ∃ a, IsEFX w a := by
  classical
  obtain ⟨f₀,top₀⟩ := top
  let val := fun (i : Fin n) (A : Finset (Fin m)) => ∑ x ∈ A, w i x
  let valid := fun (S : Finset (Fin m)) (B : Fin n → Finset (Fin m)) =>
    (∀ g, g ∈ S ↔ ∃ j, g ∈ B j) ∧
    (∀ g i j, g ∈ B i → g ∈ B j → i = j) ∧
    ∀ i j g, g ∈ B j → val i (B j) ≤ val i (B i) + w i g
  have finish (S : Finset (Fin m)) (few : S.card ≤ n) : ∃ B, valid S B := by
    obtain ⟨e⟩ : Nonempty (↥S ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by simpa using few)
    let B := fun i => S.filter (fun g => ∃ h : g ∈ S, e ⟨g,h⟩ = i)
    refine ⟨B, ?_, ?_, ?_⟩
    · intro g
      exact ⟨fun h => ⟨e ⟨g,h⟩,mem_filter.mpr ⟨h,h,rfl⟩⟩, by
        rintro ⟨i,hi⟩
        exact (mem_filter.mp hi).1⟩
    · intro g i j hi hj
      obtain ⟨_,h,hi⟩ := mem_filter.mp hi
      obtain ⟨_,_,hj⟩ := mem_filter.mp hj
      exact hi.symm.trans hj
    · intro i j g hg
      have singleton : B j = {g} := by
        ext x
        rw [mem_singleton]
        constructor
        · intro hx
          obtain ⟨_,_,hx⟩ := mem_filter.mp hx
          obtain ⟨_,_,hg⟩ := mem_filter.mp hg
          exact congrArg Subtype.val (e.injective (hx.trans hg.symm))
        · rintro rfl
          exact hg
      unfold val
      rw [singleton, sum_singleton]
      exact le_add_of_nonneg_left (sum_nonneg fun x _ => (pos i x).le)
  have cut (S : Finset (Fin m)) (f : Fin n → Fin m) (inj : Function.Injective f)
      (hf : ∀ i, f i ∈ S) :
      (S \ univ.image f).card + n = S.card ∧ S \ univ.image f ⊂ S := by
    have sub : univ.image f ⊆ S := by
      intro g hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact hf i
    have card := card_sdiff_add_card_eq_card sub
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at card
    exact ⟨card,(ssubset_iff_of_subset sdiff_subset).mpr
      ⟨f ⟨0,hn⟩,hf _,fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))⟩⟩
  have solve (S : Finset (Fin m)) (cap : S.card + n ≤ m) : ∃ B, valid S B := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases le_or_gt S.card n with few | many
      · exact finish S few
      have ne : S.Nonempty := card_pos.mp (by omega)
      let T := fun i => S.filter (fun g => ∀ x ∈ S, w i x ≤ w i g)
      by_cases good : ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, f i ∈ T i
      · obtain ⟨f,inj,hf⟩ := good
        have sub (i) := (mem_filter.mp (hf i)).1
        obtain ⟨card,sm⟩ := cut S f inj sub
        obtain ⟨B,cover,uniq,fair⟩ := ih _ sm (by omega)
        exact ⟨_, restore w pos S f inj sub (fun i => (mem_filter.mp (hf i)).2)
          B cover uniq fair⟩
      by_cases last : ∃ g ∈ S, ∀ i, ∀ x ∈ S, w i g ≤ w i x
      swap
      · have someTop (i) : (T i).Nonempty := by
          obtain ⟨x,hx,best⟩ := exists_max_image S (w i) ne
          exact ⟨x,mem_filter.mpr ⟨hx,best⟩⟩
        obtain ⟨two,larger⟩ := res (by omega)
        rcases obstruction T someTop good with h | h
        · exact two n m w hn pos S many cap last h
        · exact larger n m w hn pos S many cap last h
      obtain ⟨g,hg,least⟩ := last
      let L := univ.filter (valid (S.erase g))
      have ex : L.Nonempty := by
        obtain ⟨B,hB⟩ := ih _ (erase_ssubset hg) (by have := card_lt_card (erase_ssubset hg); omega)
        exact ⟨B, mem_filter.mpr ⟨mem_univ _,hB⟩⟩
      obtain ⟨B,hB,maximal⟩ := exists_max_image L (fun B => ∑ i, val i (B i)) ex
      obtain ⟨cover,uniq,fair⟩ := (mem_filter.mp hB).2
      have source : ∃ j, ∀ i, val i (B j) ≤ val i (B i) := by
        by_contra! bad
        obtain ⟨p,weak,k,strict⟩ := rotate hn (fun i j => val i (B j)) bad
        have ok : valid (S.erase g) (fun i => B (p i)) := by
          refine ⟨fun x => ?_, fun x i j hi hj => p.injective (uniq x _ _ hi hj),
            fun i j x hx => (fair i (p j) x hx).trans (add_le_add_left (weak i) _)⟩
          rw [cover]
          constructor
          · rintro ⟨j,hj⟩
            exact ⟨p.symm j, by simpa using hj⟩
          · rintro ⟨j,hj⟩
            exact ⟨p j,hj⟩
        exact (not_lt_of_ge (maximal _ (mem_filter.mpr ⟨mem_univ _,ok⟩)))
          (sum_lt_sum (fun i _ => weak i) ⟨k,mem_univ _,strict⟩)
      obtain ⟨r,hr⟩ := source
      let C := fun i => if i = r then insert g (B i) else B i
      have old (j x) (hx : x ∈ B j) : x ≠ g ∧ x ∈ S :=
        mem_erase.mp ((cover x).mpr ⟨j,hx⟩)
      have mem (i x) : x ∈ C i ↔ (i = r ∧ x = g) ∨ x ∈ B i := by
        by_cases h : i = r <;> simp [C,h]
      have fresh : g ∉ B r := fun h => (old r g h).1 rfl
      have grow (i) : val i (B i) ≤ val i (C i) := by
        by_cases h : i = r
        · simp only [C, if_pos h, val, sum_insert (show g ∉ B i by rwa [h])]
          exact le_add_of_nonneg_left (pos i g).le
        · simp [C,h]
      refine ⟨C, ?_, ?_, ?_⟩
      · intro x
        constructor
        · intro hx
          by_cases h : x = g
          · exact ⟨r,(mem r x).mpr (Or.inl ⟨rfl,h⟩)⟩
          obtain ⟨j,hj⟩ := (cover x).mp (mem_erase.mpr ⟨h,hx⟩)
          exact ⟨j,(mem j x).mpr (Or.inr hj)⟩
        · rintro ⟨j,hj⟩
          rcases (mem j x).mp hj with ⟨_,rfl⟩ | h
          · exact hg
          · exact (old j x h).2
      · intro x i j hi hj
        rcases (mem i x).mp hi with ⟨a,b⟩ | u <;> rcases (mem j x).mp hj with ⟨c,d⟩ | v
        · exact a.trans c.symm
        · exact ((old _ _ v).1 b).elim
        · exact ((old _ _ u).1 d).elim
        · exact uniq x i j u v
      · intro i j x hx
        by_cases hj : j = r
        · subst j
          have low : w i g ≤ w i x := by
            rcases (mem r x).mp hx with ⟨_,rfl⟩ | h
            · exact le_rfl
            · exact least i x (old r x h).2
          rw [show C r = insert g (B r) from if_pos rfl]
          change (∑ y ∈ insert g (B r), w i y) ≤ _
          rw [sum_insert fresh, add_comm]
          exact add_le_add ((hr i).trans (grow i)) low
        · rw [show C j = B j from if_neg hj] at hx ⊢
          exact (fair i j x hx).trans (add_le_add_left (grow i) _)
  obtain ⟨c₀,_⟩ := cut univ f₀ f₀.injective (fun _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at c₀
  obtain ⟨D,c,u,h⟩ := solve _ c₀.le
  let B := fun i => insert (f₀ i) (D i)
  have full : valid univ B :=
    restore w pos univ f₀ f₀.injective (fun _ => mem_univ _) (fun i x _ => top₀ i x)
      D c u h
  obtain ⟨cover,uniq,fair⟩ := full
  choose a ha using fun x => (cover x).mp (mem_univ _)
  have iffOwn (x j) : a x = j ↔ x ∈ B j :=
    ⟨fun e => e ▸ ha x, fun h => uniq x _ _ (ha x) h⟩
  refine ⟨a, ?_⟩
  intro i j _ g h _
  have hg := (iffOwn g j).mp h
  have left : univ.filter (fun x => a x = j ∧ some x ≠ some g) = (B j).erase g := by
    ext x
    simp [iffOwn, and_comm]
  have right : univ.filter (fun x => a x = i ∧ some x ≠ none) = B i := by
    ext x
    simp [iffOwn]
  unfold bundleVal
  rw [left, right]
  have bound := fair i j g hg
  unfold val at bound
  rw [← sum_erase_add _ _ hg] at bound
  exact le_of_add_le_add_right bound

/-- An unconditional case. With at most two goods per agent on average,
one system of distinct favorites suffices, with ties allowed. -/
theorem atMostTwice (n m : ℕ) (w : Fin n → Fin m → ℝ)
    (hn : 0 < n) (hm : m ≤ 2*n) (pos : ∀ i g, 0 < w i g)
    (top : ∃ f : Fin n ↪ Fin m, ∀ i g, w i g ≤ w i (f i)) :
    ∃ a, IsEFX w a := by
  apply afterRound n m w hn pos top
  intro h
  exact (hm.not_gt h).elim

theorem main : H1 → H2 → OMA.R_efx_existence_additive_R3_H2_R1.H1 := by
  intro two larger n m w hn _ pos _ top
  exact afterRound n m w hn pos top (fun _ => ⟨two,larger⟩)

end OMA.R_efx_existence_additive_R3_H2_R1_H1_R1


