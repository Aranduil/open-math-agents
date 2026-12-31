import OMAReductions.R_e_topp54_solid_grid_tsp_c2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- TOPP 54. Move all two-edge return trips out of the optimization.
-- Each remaining transition accepts at most two common neighbours.
namespace OMA.R_e_topp54_solid_grid_tsp_c2_R1_H2_R1

open OMA.S_e_topp54_solid_grid_tsp_c2
open scoped Classical
open Finset

-- If each position is incident to at most two demands, the maximum
-- Hall deficit equals the number of inclusion-minimal deficient sets.
def H1 : Prop :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [DecidableEq β] (B : α → Finset β),
    (∀ i a b c, i ∈ B a → i ∈ B b → i ∈ B c → a = b ∨ a = c ∨ b = c) →
    ∀ k : ℕ,
    let N := fun T : Finset α => T.biUnion B
    let blocks := univ.filter fun T : Finset α =>
      (N T).card < T.card ∧ ∀ S ⊂ T, S.card ≤ (N S).card
    (∀ T, T.card ≤ (N T).card + k) ↔ blocks.card ≤ k

-- Search only sequences without consecutive equal centres. The objective
-- is their length in transitions plus one per minimal deficient set.
-- For zero transitions the image still contains the starting centre.
def H2 : Prop :=
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let proper := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    z m = z 0 ∧ (∀ j ≤ m, z j ∈ V) ∧
    (∀ q ∈ skipped V m z, ∃ p ∈ (range (m+1)).image z, Adj4 p q) ∧
    ∀ j : Fin m, z j.val ≠ z (j.val+1) ∧ (slots V z j.val).Nonempty
  let cost := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    let B := fun q : skipped V m z => univ.filter fun j : Fin m => q.val ∈ slots V z j.val
    let N := fun T : Finset (skipped V m z) => T.biUnion B
    m + (univ.filter fun T : Finset (skipped V m z) =>
      (N T).card < T.card ∧ ∀ S ⊂ T, S.card ≤ (N S).card).card
  (∃ g : List Bool → List Bool, PolyTimeFun g ∧
    ∀ L : List (ℤ × ℤ), L.Nodup → L ≠ [] → Connected4 L.toFinset → NoHoles L.toFinset →
      ∃ W, g (encodePoints L) = encodePoints W ∧ IsCoveringTour L.toFinset W ∧
        ∀ m z, proper L.toFinset m z → W.length ≤ 2 * cost L.toFinset m z + 1) ∨
  NPHard (fun s => ∃ (k : ℕ) (L : List (ℤ × ℤ)),
    s = (Nat.bits k).flatMap digit ++ [false, true] ++ encodePoints L ∧
    L.Nodup ∧ L ≠ [] ∧ Connected4 L.toFinset ∧ NoHoles L.toFinset ∧
    ∃ (m : ℕ) (z : ℕ → ℤ × ℤ), proper L.toFinset m z ∧ 2 * cost L.toFinset m z ≤ k)

-- In diagonal coordinates each grid step changes both coordinates by one.
-- Two different centres fix at least one of the common neighbour's coordinates.
lemma atMostTwo (a b p q r : ℤ × ℤ) (ne : a ≠ b)
    (hp : Adj4 a p ∧ Adj4 p b) (hq : Adj4 a q ∧ Adj4 q b)
    (hr : Adj4 a r ∧ Adj4 r b) : p = q ∨ p = r ∨ q = r := by
  let u := fun z : ℤ × ℤ => z.1 + z.2
  let v := fun z : ℤ × ℤ => z.1 - z.2
  have inj (s t) (h : u s = u t) (k : v s = v t) : s = t := by
    unfold u at h
    unfold v at k
    exact Prod.ext (by omega) (by omega)
  have change (s t) (h : Adj4 s t) :
      (u t = u s + 1 ∨ u t = u s - 1) ∧ (v t = v s + 1 ∨ v t = v s - 1) := by
    unfold Adj4 at h
    rw [abs_eq_max_neg, abs_eq_max_neg] at h
    unfold u v
    omega
  have pigeon (f : (ℤ × ℤ) → ℤ)
      (x : f p = f a + 1 ∨ f p = f a - 1)
      (y : f q = f a + 1 ∨ f q = f a - 1)
      (z : f r = f a + 1 ∨ f r = f a - 1) :
      f p = f q ∨ f p = f r ∨ f q = f r := by omega
  obtain ⟨p₁, p₂⟩ := change a p hp.1
  obtain ⟨q₁, q₂⟩ := change a q hq.1
  obtain ⟨r₁, r₂⟩ := change a r hr.1
  obtain ⟨p₃, p₄⟩ := change p b hp.2
  obtain ⟨q₃, q₄⟩ := change q b hq.2
  obtain ⟨r₃, r₄⟩ := change r b hr.2
  by_cases hu : u a = u b
  · have hv : v a ≠ v b := fun h => ne (inj _ _ hu h)
    rcases pigeon u p₁ q₁ r₁ with e | e | e
    · exact Or.inl (inj p q e (by omega))
    · exact Or.inr (Or.inl (inj p r e (by omega)))
    · exact Or.inr (Or.inr (inj q r e (by omega)))
  · rcases pigeon v p₂ q₂ r₂ with e | e | e
    · exact Or.inl (inj p q (by omega) e)
    · exact Or.inr (Or.inl (inj p r (by omega) e))
    · exact Or.inr (Or.inr (inj q r (by omega) e))

-- Contract equal consecutive endpoints. Charge at most one lost
-- intermediate value to each deleted transition. Keep the end points
-- and the full set of visited centres, even when no transition remains.
lemma contract {α : Type} [DecidableEq α] (E : α → α → α → Prop)
    (n : ℕ) (x y : ℕ → α) (ok : ∀ i < n, E (x i) (y i) (x (i+1))) :
    ∃ (m : ℕ) (z t : ℕ → α) (D : Finset α),
      z 0 = x 0 ∧ z m = x n ∧ (range (m+1)).image z = (range (n+1)).image x ∧
      m+D.card ≤ n ∧
      (∀ j < m, z j ≠ z (j+1) ∧ E (z j) (t j) (z (j+1))) ∧
      ∀ i < n, y i ∈ D ∨ ∃ j < m, t j = y i := by
  induction n with
  | zero => exact ⟨0, x, y, ∅, rfl, rfl, rfl, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m, z, t, D, start, last, im, cost, step, cover⟩ :=
      ih (fun i hi => ok i (by omega))
    by_cases h : x n = x (n+1)
    · refine ⟨m, z, t, insert (y n) D, start, last.trans h, ?_, ?_, step, ?_⟩
      · rw [im, @Finset.range_add_one (n+1), image_insert, ← h, insert_eq_of_mem]
        exact mem_image.mpr ⟨n, mem_range.mpr (by omega), rfl⟩
      · have := card_insert_le (y n) D
        omega
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | l
        · exact Or.inl (mem_insert_self _ _)
        · exact (cover i l).imp_left mem_insert_of_mem
    · let u := fun j => if j ≤ m then z j else x (n+1)
      let v := fun j => if j < m then t j else y n
      have pre (j : ℕ) (hj : j ≤ m) : u j = z j := if_pos hj
      have endAt : u (m+1) = x (n+1) := if_neg (by omega)
      refine ⟨m+1, u, v, D, (pre 0 (by omega)).trans start, endAt, ?_, by omega, ?_, ?_⟩
      · have old : (range (m+1)).image u = (range (m+1)).image z :=
          image_congr (fun j hj => pre j (Nat.le_of_lt_succ (mem_range.mp hj)))
        rw [@Finset.range_add_one (m+1), @Finset.range_add_one (n+1), image_insert, image_insert, old, im, endAt]
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | l
        · rw [pre j le_rfl, last, endAt, show v j = y n from if_neg (by omega)]
          exact ⟨h, ok _ (by omega)⟩
        · rw [pre j l.le, pre (j+1) l, show v j = t j from if_pos l]
          exact step j l
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | l
        · exact Or.inr ⟨m, by omega, if_neg (by omega)⟩
        · rcases cover i l with a | ⟨j, hj, e⟩
          · exact Or.inl a
          · exact Or.inr ⟨j, by omega, (show v j = t j from if_pos hj).trans e⟩

-- Hall with k dummy positions bounds how many required values may be missed.
theorem canMiss {α : Type} [DecidableEq α] (n k : ℕ) (U : Finset α)
    (A : Fin n → Finset α) (ne : ∀ i, (A i).Nonempty) :
    (∀ T : Finset U, T.card ≤ (T.biUnion fun q =>
      univ.filter fun i => q.val ∈ A i).card + k) ↔
    ∃ y : Fin n → α, (∀ i, y i ∈ A i) ∧
      (univ.filter fun q : U => ∀ i, y i ≠ q.val).card ≤ k := by
  classical
  let B : U → Finset (Fin n) := fun q => univ.filter fun i => q.val ∈ A i
  constructor
  · intro test
    let C : U → Finset (Fin n ⊕ Fin k) := fun q => (B q).disjSum univ
    have good (T : Finset U) : T.card ≤ (T.biUnion C).card := by
      by_cases h : T.Nonempty
      · have key : T.biUnion C = (T.biUnion B).disjSum (univ : Finset (Fin k)) := by
          ext z
          cases z with
          | inl i => simp [C]
          | inr j =>
            obtain ⟨q, hq⟩ := h
            exact iff_of_true (mem_biUnion.mpr ⟨q, hq, by simp [C]⟩) (by simp)
        rw [key, card_disjSum, card_univ, Fintype.card_fin]
        exact test T
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' C).mp good
    have fill (i : Fin n) : ∃ a ∈ A i, ∀ q, f q = Sum.inl i → a = q.val := by
      by_cases hi : ∃ q, f q = Sum.inl i
      · obtain ⟨q, hq⟩ := hi
        have h := hf q
        rw [hq] at h
        refine ⟨q.val, by simpa [C, B] using h, fun r hr => ?_⟩
        exact congrArg Subtype.val (inj (hq.trans hr.symm))
      · obtain ⟨a, ha⟩ := ne i
        exact ⟨a, ha, fun q h => (hi ⟨q, h⟩).elim⟩
    choose y hy he using fill
    refine ⟨y, hy, ?_⟩
    let D : Finset (Fin n ⊕ Fin k) := (∅ : Finset (Fin n)).disjSum univ
    have hd : D.card = k := by simp [D]
    refine le_trans ?_ hd.le
    apply card_le_card_of_injOn f _ inj.injOn
    intro q hq
    have miss := (mem_filter.mp hq).2
    change f q ∈ D
    cases h : f q with
    | inl i => exact (miss i (he i q h)).elim
    | inr j => simp [D]
  · rintro ⟨y, hy, bound⟩ T
    let D := univ.filter fun q : U => ∀ i, y i ≠ q.val
    have hit (q : U) (hq : q ∈ T \ D) : ∃ i, y i = q.val := by
      by_contra! h
      exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    choose f hf using fun q : ↥(T \ D) => hit _ q.property
    have inj : Function.Injective f := by
      intro p q eq
      exact Subtype.ext (Subtype.ext ((hf p).symm.trans ((congrArg y eq).trans (hf q))))
    have covered : (T \ D).card ≤ (T.biUnion B).card := by
      have sub : univ.image f ⊆ T.biUnion B := by
        intro i hi
        obtain ⟨q, _, rfl⟩ := mem_image.mp hi
        exact mem_biUnion.mpr ⟨q.val, (mem_sdiff.mp q.property).1,
          mem_filter.mpr ⟨mem_univ _, (hf q) ▸ hy (f q)⟩⟩
      simpa [card_image_of_injective _ inj] using card_le_card sub
    have lower := card_le_card (show T ⊆ T \ D ∪ D by
      intro q hq
      by_cases h : q ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hq, h⟩))
    exact lower.trans ((card_union_le _ _).trans (Nat.add_le_add covered bound))

-- Add a cost-two return trip from a vertex of the covered grid.
lemma detour {V : Finset (ℤ × ℤ)} {W : List (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hw : IsCoveringTour V W) (hp : p ∈ V) (hadj : Adj4 p q) :
    ∃ Z, IsCoveringTour (insert q V) Z ∧ Z.length = W.length + 2 := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (hw.2.2.2.1 p hp)
  obtain ⟨_, e, valid, hit, path⟩ := hw
  have back : Adj4 q p := by
    unfold Adj4
    rw [abs_sub_comm q.1, abs_sub_comm q.2]
    exact hadj
  refine ⟨l ++ p :: q :: p :: r, ⟨by simp, ?_, ?_, ?_, ?_⟩, by simp; omega⟩
  · rw [List.head?_append, List.getLast?_append] at e ⊢
    simpa using e
  · intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with hl | rfl | rfl | rfl | hr
    · exact Finset.mem_insert_of_mem (valid _ (List.mem_append_left _ hl))
    · exact Finset.mem_insert_of_mem hp
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hp
    · exact Finset.mem_insert_of_mem (valid _ (by simp [hr]))
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    · have h := hit a ha
      simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto
  · obtain ⟨left, right⟩ := List.isChain_split.mp path
    exact List.isChain_append_cons_cons.mpr ⟨left, hadj, List.isChain_cons_cons.mpr ⟨back, right⟩⟩

lemma addAll {V : Finset (ℤ × ℤ)} {W : List (ℤ × ℤ)}
    (hw : IsCoveringTour V W) (D : Finset (ℤ × ℤ))
    (near : ∀ q ∈ D, ∃ p ∈ V, Adj4 p q) :
    ∃ Z, IsCoveringTour (D ∪ V) Z ∧ Z.length = W.length + 2*D.card := by
  induction D using Finset.induction_on with
  | empty => exact ⟨W, by simpa using hw, by simp⟩
  | @insert q D hq ih =>
    obtain ⟨T, ht, lt⟩ := ih (fun a ha => near a (Finset.mem_insert_of_mem ha))
    obtain ⟨p, hp, a⟩ := near q (Finset.mem_insert_self _ _)
    obtain ⟨Z, hz, lz⟩ := detour ht (Finset.mem_union_right _ hp) a
    refine ⟨Z, by simpa using hz, ?_⟩
    rw [Finset.card_insert_of_notMem hq]
    omega

-- If each omitted vertex neighbours a retained vertex, the best filling
-- plus one return trip per miss attains the Hall deficit bound.
theorem fromDeficit (V : Finset (ℤ × ℤ)) (n k : ℕ) (x : ℕ → ℤ × ℤ)
    (last : x n = x 0) (valid : ∀ i ≤ n, x i ∈ V) :
    let P := (Finset.range (n+1)).image x
    let U := V \ P
    let A := fun i : Fin n => V.filter fun p => Adj4 (x i.val) p ∧ Adj4 p (x (i.val+1))
    (∀ q ∈ U, ∃ p ∈ P, Adj4 p q) →
    (∀ i, (A i).Nonempty) →
    (∀ T : Finset U, T.card ≤ (T.biUnion fun q =>
      Finset.univ.filter fun i => q.val ∈ A i).card + k) →
    ∃ Z, IsCoveringTour V Z ∧ Z.length ≤ 2*(n+k)+1 := by
  intro P U A near ne hall
  obtain ⟨y, hy, miss⟩ := (canMiss n k U A ne).mp hall
  let C := P ∪ Finset.univ.image y
  let g := fun j : ℕ => if h : j < n then y ⟨j, h⟩ else x 0
  have eg (i : Fin n) : g i.val = y i := by simp [g, i.isLt]
  let W := (List.range (2*n+1)).map fun i => if i%2 = 0 then x (i/2) else g (i/2)
  have incl : P ⊆ C := Finset.subset_union_left
  have sub : C ⊆ V := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact valid j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp (hy i)).1
  have hw : IsCoveringTour C W := by
    refine (OMA.R_e_topp54_solid_grid_tsp_c2_R1.filling C n x g).mpr ⟨last, ?_, ?_, ?_⟩
    · intro i hi
      exact incl (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    · intro i
      rw [eg]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem y
        (Finset.mem_univ _)), (Finset.mem_filter.mp (hy i)).2⟩
    · intro q hq
      obtain ⟨hc, hp⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hc).resolve_left hp)
      exact ⟨i, eg i⟩
  have missing (q) (hq : q ∈ V \ C) : q ∈ U := by
    obtain ⟨hv, hc⟩ := Finset.mem_sdiff.mp hq
    exact Finset.mem_sdiff.mpr ⟨hv, fun hp => hc (incl hp)⟩
  have bound : (V \ C).card ≤ k := by
    let D := Finset.univ.filter fun q : U => ∀ i, y i ≠ q.val
    have s : V \ C ⊆ D.image Subtype.val := by
      intro q hq
      refine Finset.mem_image.mpr ⟨⟨q, missing q hq⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro i e
      exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩))
    exact (Finset.card_le_card s).trans (Finset.card_image_le.trans miss)
  have nearC (q) (hq : q ∈ V \ C) : ∃ p ∈ C, Adj4 p q := by
    obtain ⟨p, hp, a⟩ := near q (missing q hq)
    exact ⟨p, incl hp, a⟩
  obtain ⟨Z, hz, len⟩ := addAll hw (V \ C) nearC
  rw [Finset.sdiff_union_of_subset sub] at hz
  have lw : W.length = 2*n+1 := by simp [W]
  exact ⟨Z, hz, by omega⟩

lemma full (n : ℕ) (U : Finset (ℤ × ℤ)) (A : Fin n → Finset (ℤ × ℤ)) :
    ((∀ i, (A i).Nonempty) ∧ ∀ T : Finset U, T.card ≤ (T.biUnion fun q =>
      univ.filter fun i => q.val ∈ A i).card) ↔
    ∃ y : ℕ → ℤ × ℤ, (∀ i : Fin n, y i.val ∈ A i) ∧ ∀ q ∈ U, ∃ i : Fin n, y i.val = q := by
  constructor
  · rintro ⟨ne, test⟩
    obtain ⟨f, hf, none⟩ := (canMiss n 0 U A ne).mp test
    let y := fun j : ℕ => if h : j < n then f ⟨j, h⟩ else (0, 0)
    have atSlot (i : Fin n) : y i.val = f i := by simp [y, i.isLt]
    refine ⟨y, fun i => (atSlot i).symm ▸ hf i, ?_⟩
    intro q hq
    by_contra! h
    have mem : (⟨q, hq⟩ : U) ∈ (univ.filter fun p : U => ∀ i, f i ≠ p.val) :=
      mem_filter.mpr ⟨mem_univ _, fun i e => h i ((atSlot i).trans e)⟩
    exact (Nat.not_lt_of_ge none) (card_pos.mpr ⟨_, mem⟩)
  · rintro ⟨y, ok, hit⟩
    have ne (i : Fin n) : (A i).Nonempty := ⟨_, ok i⟩
    refine ⟨ne, (canMiss n 0 U A ne).mpr ⟨fun i => y i.val, ok, ?_⟩⟩
    apply le_of_eq
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro q h
    obtain ⟨i, e⟩ := hit q.val q.property
    exact (mem_filter.mp h).2 i e

lemma countCost (counts : H1) (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) :
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let proper := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    z m = z 0 ∧ (∀ j ≤ m, z j ∈ V) ∧
    (∀ q ∈ skipped V m z, ∃ p ∈ (range (m+1)).image z, Adj4 p q) ∧
    ∀ j : Fin m, z j.val ≠ z (j.val+1) ∧ (slots V z j.val).Nonempty
  let cost := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    let B := fun q : skipped V m z => univ.filter fun j : Fin m => q.val ∈ slots V z j.val
    let N := fun T : Finset (skipped V m z) => T.biUnion B
    m + (univ.filter fun T : Finset (skipped V m z) =>
      (N T).card < T.card ∧ ∀ S ⊂ T, S.card ≤ (N S).card).card
  proper V m z → ∀ k : ℕ, cost V m z ≤ m + k ↔
    ∀ T : Finset (skipped V m z), T.card ≤ (T.biUnion fun q =>
      univ.filter fun j : Fin m => q.val ∈ slots V z j.val).card + k := by
  intro skipped slots proper cost h k
  let B := fun q : skipped V m z => univ.filter fun j : Fin m => q.val ∈ slots V z j.val
  have two (i : Fin m) (a b c : skipped V m z)
      (ha : i ∈ B a) (hb : i ∈ B b) (hc : i ∈ B c) : a = b ∨ a = c ∨ b = c := by
    have adj (p : skipped V m z) (hp : i ∈ B p) :
        Adj4 (z i.val) p.val ∧ Adj4 p.val (z (i.val+1)) :=
      (mem_filter.mp (mem_filter.mp hp).2).2
    rcases atMostTwo _ _ _ _ _ (h.2.2.2 i).1 (adj a ha) (adj b hb) (adj c hc) with e | e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr (Subtype.ext e))
  unfold cost
  rw [Nat.add_le_add_iff_left]
  exact (counts _ _ B two k).symm

lemma shorten (counts : H1) (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) :
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let feasible := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    x n = x 0 ∧ (∀ i ≤ n, x i ∈ V) ∧ (∀ i : Fin n, (slots V x i.val).Nonempty) ∧
      ∀ T : Finset (skipped V n x), T.card ≤ (T.biUnion fun q =>
        Finset.univ.filter fun i : Fin n => q.val ∈ slots V x i.val).card
  let proper := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    z m = z 0 ∧ (∀ j ≤ m, z j ∈ V) ∧
    (∀ q ∈ skipped V m z, ∃ p ∈ (range (m+1)).image z, Adj4 p q) ∧
    ∀ j : Fin m, z j.val ≠ z (j.val+1) ∧ (slots V z j.val).Nonempty
  let cost := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    let B := fun q : skipped V m z => univ.filter fun j : Fin m => q.val ∈ slots V z j.val
    let N := fun T : Finset (skipped V m z) => T.biUnion B
    m + (univ.filter fun T : Finset (skipped V m z) =>
      (N T).card < T.card ∧ ∀ S ⊂ T, S.card ≤ (N S).card).card
  feasible V n x → ∃ m z, proper V m z ∧ cost V m z ≤ n := by
  intro skipped slots feasible proper cost hx
  obtain ⟨last, valid, feasibleSlots⟩ := hx
  obtain ⟨y, use, hit⟩ := (full n (skipped V n x) (fun i => slots V x i.val)).mp feasibleSlots
  let E := fun a p b => p ∈ V ∧ Adj4 a p ∧ Adj4 p b
  have act (i : ℕ) (hi : i < n) : E (x i) (y i) (x (i+1)) :=
    mem_filter.mp (use ⟨i, hi⟩)
  obtain ⟨m, z, t, D, start, stop, im, budget, step, cover⟩ := contract E n x y act
  have req : skipped V m z = skipped V n x := by unfold skipped; rw [im]
  let A := fun j : Fin m => slots V z j.val
  have accept (j : Fin m) : t j.val ∈ A j := mem_filter.mpr (step j.val j.isLt).2
  have good : proper V m z := by
    refine ⟨stop.trans (last.trans start.symm), ?_, ?_, fun j =>
      ⟨(step _ j.isLt).1, _, accept j⟩⟩
    · intro j hj
      have mem : z j ∈ (range (m+1)).image z := mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩
      rw [im] at mem
      obtain ⟨i, hi, e⟩ := mem_image.mp mem
      exact e ▸ valid i (Nat.le_of_lt_succ (mem_range.mp hi))
    · intro q hq
      rw [req] at hq
      obtain ⟨i, rfl⟩ := hit q hq
      rw [im]
      exact ⟨x i.val, mem_image.mpr ⟨i.val, mem_range.mpr (by omega), rfl⟩,
        (act _ i.isLt).2.1⟩
  refine ⟨m, z, good, le_trans ?_ budget⟩
  apply (countCost counts V m z good D.card).mpr
  apply (canMiss m D.card (skipped V m z) A (fun j => ⟨_, accept j⟩)).mpr
  refine ⟨fun j => t j.val, accept, ?_⟩
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro q hq
  have missed := (mem_filter.mp hq).2
  have h : q.val ∈ skipped V n x :=
    (congrArg (fun F : Finset (ℤ × ℤ) => q.val ∈ F) req).mp q.property
  obtain ⟨i, hi⟩ := hit _ h
  rcases cover _ i.isLt with a | ⟨j, hj, e⟩
  · exact (congrArg (fun b => b ∈ D) hi).mp a
  · exact (missed ⟨j, hj⟩ (e.trans hi)).elim

lemma realize (counts : H1) (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) :
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let proper := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    z m = z 0 ∧ (∀ j ≤ m, z j ∈ V) ∧
    (∀ q ∈ skipped V m z, ∃ p ∈ (range (m+1)).image z, Adj4 p q) ∧
    ∀ j : Fin m, z j.val ≠ z (j.val+1) ∧ (slots V z j.val).Nonempty
  let cost := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    let B := fun q : skipped V m z => univ.filter fun j : Fin m => q.val ∈ slots V z j.val
    let N := fun T : Finset (skipped V m z) => T.biUnion B
    m + (univ.filter fun T : Finset (skipped V m z) =>
      (N T).card < T.card ∧ ∀ S ⊂ T, S.card ≤ (N S).card).card
  proper V m z → ∃ W, IsCoveringTour V W ∧ W.length ≤ 2 * cost V m z + 1 := by
  intro skipped slots proper cost h
  have lower : m ≤ cost V m z := Nat.le_add_right _ _
  let k := cost V m z - m
  have eq : m + k = cost V m z := Nat.add_sub_of_le lower
  have test := (countCost counts V m z h k).mp eq.symm.le
  rw [← eq]
  exact fromDeficit V m k z h.1 h.2.1 h.2.2.1 (fun i => (h.2.2.2 i).2) test

theorem main : H1 → H2 → OMA.R_e_topp54_solid_grid_tsp_c2_R1.H2 := by
  intro counts result
  let skipped := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    V \ (Finset.range (n+1)).image x
  let slots := fun (V : Finset (ℤ × ℤ)) (x : ℕ → ℤ × ℤ) (i : ℕ) =>
    V.filter fun p => Adj4 (x i) p ∧ Adj4 p (x (i+1))
  let interleave := fun (n : ℕ) (x y : ℕ → ℤ × ℤ) =>
    (List.range (2*n+1)).map fun i => if i % 2 = 0 then x (i/2) else y (i/2)
  let feasible := fun (V : Finset (ℤ × ℤ)) (n : ℕ) (x : ℕ → ℤ × ℤ) =>
    x n = x 0 ∧ (∀ i ≤ n, x i ∈ V) ∧ (∀ i : Fin n, (slots V x i.val).Nonempty) ∧
      ∀ T : Finset (skipped V n x), T.card ≤ (T.biUnion fun q =>
        Finset.univ.filter fun i : Fin n => q.val ∈ slots V x i.val).card
  let proper := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    z m = z 0 ∧ (∀ j ≤ m, z j ∈ V) ∧
    (∀ q ∈ skipped V m z, ∃ p ∈ (range (m+1)).image z, Adj4 p q) ∧
    ∀ j : Fin m, z j.val ≠ z (j.val+1) ∧ (slots V z j.val).Nonempty
  let cost := fun (V : Finset (ℤ × ℤ)) (m : ℕ) (z : ℕ → ℤ × ℤ) =>
    let B := fun q : skipped V m z => univ.filter fun j : Fin m => q.val ∈ slots V z j.val
    let N := fun T : Finset (skipped V m z) => T.biUnion B
    m + (univ.filter fun T : Finset (skipped V m z) =>
      (N T).card < T.card ∧ ∀ S ⊂ T, S.card ≤ (N S).card).card
  have project (V : Finset (ℤ × ℤ)) (W : List (ℤ × ℤ)) (hw : IsCoveringTour V W) :
      ∃ (n : ℕ) (x y : ℕ → ℤ × ℤ), W.length = 2*n+1 ∧ W = interleave n x y ∧
        feasible V n x := by
    obtain ⟨n, x, y, len, e⟩ := OMA.R_e_topp54_solid_grid_tsp_c2_R1.splitWalk V W hw
    rw [e] at hw
    obtain ⟨last, valid, use, hit⟩ := (OMA.R_e_topp54_solid_grid_tsp_c2_R1.filling V n x y).mp hw
    exact ⟨n, x, y, len, e, last, valid,
      (full n (skipped V n x) (fun i => slots V x i.val)).mpr ⟨y, use, hit⟩⟩
  rcases result with ⟨g, poly, solve⟩ | hard
  · left
    refine ⟨g, poly, ?_⟩
    intro L nd ne conn solid
    obtain ⟨W, out, hw, opt⟩ := solve L nd ne conn solid
    obtain ⟨n, x, y, len, e, _⟩ := project _ _ hw
    have output := out.trans (congrArg encodePoints e)
    rw [e] at hw
    obtain ⟨last, valid, use, hit⟩ :=
      (OMA.R_e_topp54_solid_grid_tsp_c2_R1.filling L.toFinset n x y).mp hw
    refine ⟨n, x, y, ?_, last, valid, use, hit, output⟩
    intro m z hz
    obtain ⟨r, t, ht, bound⟩ := shorten counts L.toFinset m z hz
    have goal : W.length ≤ 2 * cost L.toFinset r t + 1 := opt r t ht
    change cost L.toFinset r t ≤ m at bound
    omega
  · right
    intro A hA
    obtain ⟨f, poly, red⟩ := hard A hA
    refine ⟨f, poly, fun s => (red s).trans ?_⟩
    constructor
    · rintro ⟨k, L, e, nd, ne, conn, solid, m, z, hz, bound⟩
      obtain ⟨W, hw, len⟩ := realize counts L.toFinset m z hz
      obtain ⟨n, x, y, lw, _, hx⟩ := project _ _ hw
      change W.length ≤ 2 * cost L.toFinset m z + 1 at len
      change 2 * cost L.toFinset m z ≤ k at bound
      exact ⟨k, L, e, nd, ne, conn, solid, n, x, by omega, hx⟩
    · rintro ⟨k, L, e, nd, ne, conn, solid, n, x, bound, hx⟩
      obtain ⟨m, z, hz, limit⟩ := shorten counts L.toFinset n x hx
      exact ⟨k, L, e, nd, ne, conn, solid, m, z, hz,
        (Nat.mul_le_mul_left 2 limit).trans bound⟩

end OMA.R_e_topp54_solid_grid_tsp_c2_R1_H2_R1
