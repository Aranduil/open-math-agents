import OMAStatements.S_shuffle_square_two_cuts
import Mathlib
-- Credit: @Qwert-ly
-- Source: Grytczuk, Pawlik and Ruciński, §6.3, https://arxiv.org/abs/2503.22043
-- Ordered run pairs were used in the fourteen-run work of @PythonProgrammer77.
-- The use of Hall is informed by @djinyus. The position convention is that of @nlhoahiep.

/-!
# Two cuts via bounded subset sums and ordered pairs of run slots

Use one vertex per maximal run and pad an odd run count with one site of
weight zero. A pair of slots is allowed only when its
ends have the same letter. The slots can repeat a vertex at a cut. Their
order in the two traces must be nondecreasing in both coordinates.

The geometric input compresses strict subset-sum comparisons separately
for each letter. Two paths with loops at cyclically adjacent sites give
an explicit family of certificates. For the remaining profiles the finite
input asks for a chain of pairs satisfying weighted Hall and independence
over the field of two elements. The parity rows include one row for each
letter in addition to the ordinary incidence rows.

Weighted Hall lifts to a permutation of individual occurrences. Its edge
multiplicities have twice the required degrees. The two extra rows vanish
because both letter counts are even, so independence forces every edge
multiplicity to be even. Halving and merging the two ordered projections
then determines the actual cuts, including the offsets inside split runs.
-/

namespace OMA.R_shuffle_square_two_cuts_R3

open OMA.S_shuffle_square_two_cuts
open Finset


section Profiles

variable {n : ℕ}

/-- Appending a single binary digit preserves every strict comparison.
Equal sums after the update also agree on membership of the chosen site. -/
lemma append_digit (y : Fin n → ℕ) (a : Fin n) (S : Finset (Fin n)) :
    (∑ i ∈ S, (2 * y i + if i = a then 1 else 0)) =
      2 * (∑ i ∈ S, y i) + if a ∈ S then 1 else 0 := by
  rw [sum_add_distrib, ← mul_sum]
  simp

lemma distinguish_sites (x : Fin n → ℕ) (U : Finset (Fin n)) :
    ∃ y : Fin n → ℕ,
      (∀ S T : Finset (Fin n), (∑ i ∈ S, x i) < ∑ i ∈ T, x i →
        (∑ i ∈ S, y i) < ∑ i ∈ T, y i) ∧
      (∀ S T : Finset (Fin n), (∑ i ∈ S, y i) = ∑ i ∈ T, y i →
        ∀ a ∈ U, (a ∈ S ↔ a ∈ T)) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨x, fun _ _ h => h, by simp⟩
  | @insert a U _ ih =>
    obtain ⟨y, ho, he⟩ := ih
    refine ⟨fun i => 2 * y i + if i = a then 1 else 0, ?_, ?_⟩
    · intro S T h
      rw [append_digit, append_digit]
      have := ho S T h
      split_ifs <;> omega
    · intro S T h b hb
      rw [append_digit, append_digit] at h
      rcases mem_insert.mp hb with rfl | hu
      · split_ifs at h <;> first | omega | tauto
      · refine he S T ?_ b hu
        split_ifs at h <;> omega

/-- An equality in the original profile never has to survive. The
direction of every strict inequality does. -/
lemma separate_profile (x : Fin n → ℕ) :
    ∃ y : Fin n → ℕ,
      (∀ S T : Finset (Fin n), (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T) ∧
      (∀ S T : Finset (Fin n), (∑ i ∈ S, x i) < ∑ i ∈ T, x i →
        (∑ i ∈ S, y i) < ∑ i ∈ T, y i) := by
  obtain ⟨y, ho, he⟩ := distinguish_sites x univ
  exact ⟨y, fun S T h => Finset.ext fun i => he S T h i (mem_univ i), ho⟩

/-- Transfer a weak neighborhood inequality back through any strict refinement. -/
lemma transfer_hall (x y : Fin n → ℕ)
    (ho : ∀ S T : Finset (Fin n), (∑ i ∈ S, x i) < ∑ i ∈ T, x i →
        (∑ i ∈ S, y i) < ∑ i ∈ T, y i)
    (S T : Finset (Fin n)) (h : (∑ i ∈ S, y i) ≤ ∑ i ∈ T, y i) :
    (∑ i ∈ S, x i) ≤ ∑ i ∈ T, x i :=
  le_of_not_gt fun e => (not_lt_of_ge h) (ho T S e)

end Profiles

section Degree

variable {n : ℕ} {I : Type} [Fintype I]

/-- Lift the Hall inequalities on run indices to the individual occurrences.
The same underlying edge can be traversed in either direction. -/
lemma lift_hall (g : I → Fin n) (u v : Fin n → Fin n)
    (h : ∀ S : Finset (Fin n),
      (∑ i ∈ S, (univ.filter fun k => g k = i).card) ≤
      ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)),
        (univ.filter fun k => g k = i).card) :
    ∃ (p : Equiv.Perm I) (e : I → Fin n), ∀ k,
      (u (e k) = g k ∧ v (e k) = g (p k)) ∨ (v (e k) = g k ∧ u (e k) = g (p k)) := by
  classical
  let N := fun k => univ.filter fun l => ∃ j,
    (u j = g k ∧ v j = g l) ∨ (v j = g k ∧ u j = g l)
  have hall (T : Finset I) : T.card ≤ (T.biUnion N).card := by
    have ht := h (T.image g)
    rw [sum_card_fiberwise_eq_card_filter, sum_card_fiberwise_eq_card_filter] at ht
    refine (card_le_card ?_).trans (ht.trans (card_le_card ?_))
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _, mem_image_of_mem g hk⟩
    · intro l hl
      obtain ⟨j, hj⟩ := (mem_filter.mp (mem_filter.mp hl).2).2
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨k, hk, he⟩ := mem_image.mp ha
        exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ _, j, Or.inl ⟨he.symm, hb⟩⟩⟩
      · obtain ⟨k, hk, he⟩ := mem_image.mp ha
        exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ _, j, Or.inr ⟨he.symm, hb⟩⟩⟩
  obtain ⟨p, hp, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  choose e he using fun k => (mem_filter.mp (hm k)).2
  exact ⟨Equiv.ofBijective p ⟨hp, Finite.surjective_of_injective hp⟩, e, he⟩

/-- Count a composite map by the sizes of its fibers. -/
lemma fiber_sum {D : Type} [DecidableEq D] (e : I → Fin n) (a : Fin n → D) (i : D) :
    (∑ j, if a j = i then (univ.filter fun k => e k = j).card else 0) =
      (univ.filter fun k => a (e k) = i).card := by
  rw [← sum_filter, sum_card_fiberwise_eq_card_filter]
  simp only [mem_filter, mem_univ, true_and]

/-- Count the two ends of each edge, including two contributions for a loop. -/
lemma double_degrees (g : I → Fin n) (u v : Fin n → Fin n)
    (p : Equiv.Perm I) (e : I → Fin n)
    (he : ∀ k, (u (e k) = g k ∧ v (e k) = g (p k)) ∨
      (v (e k) = g k ∧ u (e k) = g (p k))) (i : Fin n) :
    (∑ j, if u j = i then (univ.filter fun k => e k = j).card else 0) +
    (∑ j, if v j = i then (univ.filter fun k => e k = j).card else 0) =
      2 * (univ.filter fun k => g k = i).card := by
  rw [fiber_sum e u, fiber_sum e v]
  have hr : (∑ k, if g (p k) = i then 1 else 0 : ℕ) =
      (∑ k, if g k = i then 1 else 0 : ℕ) :=
    Equiv.sum_comp p (fun k => if g k = i then (1 : ℕ) else 0)
  have hh : (∑ k, if u (e k) = i then 1 else 0 : ℕ) +
      (∑ k, if v (e k) = i then 1 else 0 : ℕ) =
      (∑ k, if g k = i then 1 else 0 : ℕ) +
      (∑ k, if g (p k) = i then 1 else 0 : ℕ) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases he k with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h', add_comm]
  rw [hr] at hh
  simpa only [sum_boole, Nat.cast_id, two_mul] using hh

/-- The parity constraints are exactly the rows of the augmented
incidence matrix reduced modulo two. -/
lemma even_edges (c : Fin n → Fin 2) (u v : Fin n → Fin n)
    (hind : ∀ b : Fin n → ZMod 2,
      (∀ i, (∑ j, if u j = i then b j else 0) + (∑ j, if v j = i then b j else 0) = 0) →
      (∀ d, (∑ j, if c (u j) = d then b j else 0) = 0) → ∀ j, b j = 0)
    (m : Fin n → ℕ)
    (hd : ∀ i, Even ((∑ j, if u j = i then m j else 0) +
                     (∑ j, if v j = i then m j else 0)))
    (hc : ∀ d, Even (∑ j, if c (u j) = d then m j else 0)) :
    ∀ j, Even (m j) := by
  have h := hind (fun j => (m j : ZMod 2))
  have ha (i : Fin n) := (hd i).natCast_zmod_two
  have hb (d : Fin 2) := (hc d).natCast_zmod_two
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at ha hb
  exact fun j => ZMod.natCast_eq_zero_iff_even.mp (h ha hb j)

/-- Weighted Hall, together with the binary independence test, solves
the integer degree equations. No upper bound on the true weights occurs. -/
lemma integer_degrees (g : I → Fin n) (c : Fin n → Fin 2) (u v : Fin n → Fin n)
    (hc : ∀ d, Even (univ.filter fun k => c (g k) = d).card)
    (heq : ∀ j, c (u j) = c (v j))
    (hall : ∀ S : Finset (Fin n),
      (∑ i ∈ S, (univ.filter fun k => g k = i).card) ≤
      ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)),
        (univ.filter fun k => g k = i).card)
    (hind : ∀ b : Fin n → ZMod 2,
      (∀ i, (∑ j, if u j = i then b j else 0) + (∑ j, if v j = i then b j else 0) = 0) →
      (∀ d, (∑ j, if c (u j) = d then b j else 0) = 0) → ∀ j, b j = 0) :
    ∃ w : Fin n → ℕ, ∀ i, (∑ j, if u j = i then w j else 0) +
      (∑ j, if v j = i then w j else 0) = (univ.filter fun k => g k = i).card := by
  obtain ⟨p, e, h⟩ := lift_hall g u v hall
  let m := fun j => (univ.filter fun k => e k = j).card
  have hd (i : Fin n) : (∑ j, if u j = i then m j else 0) +
      (∑ j, if v j = i then m j else 0) = 2 * (univ.filter fun k => g k = i).card :=
    double_degrees g u v p e h i
  have hc' (d : Fin 2) : Even (∑ j, if c (u j) = d then m j else 0) := by
    have he (k : I) : c (u (e k)) = c (g k) := by
      rcases h k with ⟨ha, _⟩ | ⟨hb, _⟩
      · rw [ha]
      · rw [heq, hb]
    unfold m
    rw [fiber_sum e (fun j => c (u j))]
    simpa only [he] using hc d
  have hm := even_edges c u v hind m (by
    intro i
    rw [hd, two_mul]
    exact ⟨_, rfl⟩) hc'
  choose w hw using hm
  refine ⟨w, fun i => ?_⟩
  have halve (a : Fin n → Fin n) :
      (∑ j, if a j = i then m j else 0) = 2 * (∑ j, if a j = i then w j else 0) := by
    rw [two_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split
    · exact hw j
    · simp
  have hs := hd i
  rw [halve u, halve v] at hs
  omega

end Degree

section Runs

/-- Read the word as a sorted list of run indices. A new index is
introduced exactly at a change of letter. All indices are occupied. -/
lemma index_runs (a : Fin 2) (w : List (Fin 2)) :
    ∃ (n : ℕ) (c : Fin (n+1) → Fin 2) (s : List (Fin (n+1))),
      (∀ i j : Fin (n+1), i.val + 1 = j.val → c i ≠ c j) ∧
      (0 :: s).Pairwise (· ≤ ·) ∧ (0 :: s).map c = a :: w ∧
      ∀ i, i ∈ (0 :: s) := by
  induction w generalizing a with
  | nil =>
    refine ⟨0, fun _ => a, [], ?_, by simp, rfl, ?_⟩
    · intro i j hij
      omega
    · intro i
      fin_cases i
      simp
  | cons b w ih =>
    obtain ⟨n, c, s, halt, hs, hw, hmem⟩ := ih b
    have hc : c 0 = b := (List.cons.inj hw).1
    by_cases e : a = b
    · subst a
      refine ⟨n, c, 0 :: s, halt, ?_, ?_, fun i => List.mem_cons_of_mem _ (hmem i)⟩
      · exact List.pairwise_cons.mpr ⟨fun i _ => Fin.zero_le i, hs⟩
      · rw [List.map_cons, hc, hw]
    · let d : Fin (n+1+1) → Fin 2 := Fin.cases a c
      have d0 : d 0 = a := rfl
      have ds (i) : d (Fin.succ i) = c i := rfl
      refine ⟨n+1, d, (0 :: s).map Fin.succ, ?_, ?_, ?_, ?_⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · intro h
          omega
        · rename_i j
          intro h
          have hj : j = 0 := Fin.ext (Nat.succ.inj h.symm)
          rw [hj, d0, ds, hc]
          exact e
        · intro h
          exact ((Nat.succ_ne_zero _) h).elim
        · rename_i i j
          intro h
          rw [ds, ds]
          exact halt i j (Nat.succ.inj h)
      · apply List.pairwise_cons.mpr
        refine ⟨fun i _ => Fin.zero_le i, List.pairwise_map.mpr ?_⟩
        exact hs.imp (fun h => Fin.succ_le_succ_iff.mpr h)
      · rw [List.map_cons, d0, List.map_map]
        exact congrArg (List.cons a) hw
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ j => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hmem j))

lemma count_positions {α β : Type} [DecidableEq β] (s : List α) (c : α → β) (d : β) :
    (univ.filter fun k => c (s.get k) = d).card = (s.map c).count d := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.count_cons]
    refine (Fin.card_filter_univ_succ' (n := s.length)
      (fun k => c ((a :: s).get k) = d)).trans ?_
    change (if c a = d then 1 else 0) + (univ.filter fun k => c (s.get k) = d).card = _
    rw [ih, add_comm]
    simp only [beq_iff_eq]

end Runs

section Reading

-- The index shift is the elementary head calculation also used in R1.
lemma read_cons (x : Fin 2) (w : List (Fin 2)) (S T : Finset ℕ)
    (h : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T) :
    pick (x :: w) S = if 0 ∈ S then x :: pick w T else pick w T := by
  have hf : ((List.range w.length).map Nat.succ).filter (· ∈ S) =
      ((List.range w.length).filter (· ∈ T)).map Nat.succ := by
    rw [List.filter_map]
    simp only [Function.comp_def, h]
  unfold pick
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, hf]
  by_cases h0 : 0 ∈ S <;> simp [h0, List.filterMap_map]

lemma read_all (w : List (Fin 2)) : pick w (Finset.range w.length) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [read_cons a w _ (Finset.range w.length) (by intro i; simp)]
    simp [ih]

lemma read_neither (w : List (Fin 2)) : pick w ∅ = [] := by
  simp [pick]

lemma prepend_trace {w l r : List (Fin 2)}
    (h : ∃ T, pick w T = l ∧ pick w (Finset.range w.length \ T) = r)
    (a : Fin 2) (b : Bool) :
    ∃ S, pick (a :: w) S = (if b then a :: l else l) ∧
      pick (a :: w) (Finset.range (a :: w).length \ S) = (if b then r else a :: r) := by
  obtain ⟨T, ht, hu⟩ := h
  let S := if b then insert 0 (T.image Nat.succ) else T.image Nat.succ
  have hs : ∀ i : ℕ, i.succ ∈ S ↔ i ∈ T := by
    intro i
    cases b <;> simp [S]
  have hw : ∀ i : ℕ, i.succ ∈ (Finset.range (a :: w).length \ S) ↔
      i ∈ (Finset.range w.length \ T) := by
    intro i
    simp only [mem_sdiff, mem_range, List.length_cons, Nat.succ_lt_succ_iff, hs]
  refine ⟨S, ?_, ?_⟩
  · rw [read_cons a w S T hs, ht]
    cases b <;> simp [S]
  · rw [read_cons a w _ _ hw, hu]
    cases b <;> simp [S]

/-- A merge, with any comparison, is witnessed by actual complementary indices. -/
lemma read_merge {α : Type} (f : α → Fin 2) (cmp : α → α → Bool) (l r : List α) :
    let w := (l.merge r cmp).map f
    ∃ S, pick w S = l.map f ∧ pick w (Finset.range w.length \ S) = r.map f := by
  dsimp only
  induction l generalizing r with
  | nil =>
    refine ⟨∅, ?_, ?_⟩
    · exact read_neither _
    · simp only [List.nil_merge, sdiff_empty, read_all]
  | cons a l ih =>
    induction r with
    | nil =>
      rw [List.merge_right]
      refine ⟨Finset.range ((a :: l).map f).length, read_all _, ?_⟩
      rw [sdiff_self]
      exact read_neither _
    | cons b r jh =>
      rw [List.merge]
      split
      · exact prepend_trace (ih (b :: r)) (f a) true
      · exact prepend_trace jh (f b) false

lemma square_merge {α : Type} (f : α → Fin 2) (cmp : α → α → Bool) (l r : List α)
    (h : l.map f = r.map f) : IsShuffleSquare ((l.merge r cmp).map f) := by
  obtain ⟨S, hl, hr⟩ := read_merge f cmp l r
  exact ⟨S, hl.trans (h.trans hr.symm)⟩

end Reading

section Pairs

variable {n : ℕ}

/-- One monotone projection of the chain, repeated by its integer weights. -/
lemma repeat_sorted {α : Type} [LinearOrder α] (a : Fin n → α) (w : Fin n → ℕ)
    (ha : Monotone a) :
    ((List.finRange n).flatMap fun j => List.replicate (w j) (a j)).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  apply (List.pairwise_le_finRange n).imp
  intro i j hij x hx y hy
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact ha hij

lemma repeat_count {α : Type} [DecidableEq α] (a : Fin n → α) (w : Fin n → ℕ) (i : α) :
    ((List.finRange n).flatMap fun j => List.replicate (w j) (a j)).count i =
      ∑ j, if a j = i then w j else 0 := by
  rw [List.count_flatMap, ← Fin.sum_univ_def]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq]

/-- A chain of pairs with given degrees expands to a sorted reading of
slots. On forgetting the slots, it consumes exactly the original runs. -/
lemma expand_pairs (s t : List (Fin n)) (c : Fin n → Fin 2)
    (l r : Fin n → Fin t.length) (hl : Monotone l) (hr : Monotone r)
    (hc : ∀ j, c (t.get (l j)) = c (t.get (r j))) (w : Fin n → ℕ)
    (hd : ∀ i, (∑ j, if t.get (l j) = i then w j else 0) +
      (∑ j, if t.get (r j) = i then w j else 0) = (univ.filter fun k => s.get k = i).card) :
    ∃ p : List (Fin t.length), p.Pairwise (· ≤ ·) ∧
      (p.map t.get).Perm s ∧ IsShuffleSquare ((p.map t.get).map c) := by
  let L := (List.finRange n).flatMap fun j => List.replicate (w j) (l j)
  let R := (List.finRange n).flatMap fun j => List.replicate (w j) (r j)
  let cmp := fun x y : Fin t.length => decide (x ≤ y)
  have hL : L.Pairwise (· ≤ ·) := repeat_sorted l w hl
  have hR : R.Pairwise (· ≤ ·) := repeat_sorted r w hr
  refine ⟨L.merge R cmp, hL.merge hR, ?_, ?_⟩
  · refine ((List.merge_perm_append (xs := L) (ys := R) cmp).map t.get).trans ?_
    apply List.perm_iff_count.mpr
    intro i
    rw [List.map_append, List.count_append]
    have he : (univ.filter fun k => s.get k = i).card = s.count i := by
      simpa using count_positions s id i
    simp only [L, R, List.map_flatMap, List.map_replicate, repeat_count]
    exact (hd i).trans he
  · rw [List.map_map]
    apply square_merge
    simp only [L, R, List.map_flatMap, List.map_replicate, Function.comp_apply, hc]

/-- Replace every slot of the template by a (possibly empty) list of
copies of its run index. A pair of cuts in the template can then be
pulled back to the actual input, even when a run was split. -/
lemma group_slots (t : List (Fin n)) (p : List (Fin t.length))
    (hp : p.Pairwise (· ≤ ·)) :
    ∃ blocks : List (List (Fin n)),
      List.Forall₂ (fun b i => ∀ x ∈ b, x = i) blocks t ∧
      blocks.flatten = p.map t.get := by
  let k := fun i => p.count i
  let q := (List.finRange t.length).flatMap fun i => List.replicate (k i) i
  have hq : q.Pairwise (· ≤ ·) := repeat_sorted id k monotone_id
  have he : q = p := by
    refine List.Perm.eq_of_pairwise' hq hp (List.perm_iff_count.mpr ?_)
    intro i
    change ((List.finRange t.length).flatMap fun j =>
      List.replicate (k j) (id j)).count i = p.count i
    rw [repeat_count id k]
    simp [k]
  let B := fun i => List.replicate (k i) (t.get i)
  have hb (z : List (Fin t.length)) :
      List.Forall₂ (fun b i => ∀ x ∈ b, x = i) (z.map B) (z.map t.get) := by
    induction z with
    | nil => exact .nil
    | cons i z ih =>
      exact .cons (fun _ hx => List.eq_of_mem_replicate hx) ih
  have hs := hb (List.finRange t.length)
  rw [← List.ofFn_eq_map (f := t.get), List.ofFn_get] at hs
  refine ⟨_, hs, ?_⟩
  calc
    _ = q.map t.get := by
      unfold q
      rw [List.map_flatMap]
      simp only [List.map_replicate, List.flatMap_def, B]
    _ = p.map t.get := congrArg (List.map t.get) he

end Pairs

section Cuts

variable {n : ℕ}

/-- Splitting the template after a slot splits the sequence of whole blocks. -/
lemma split_blocks {a b : List (Fin n)} {z : List (List (Fin n))}
    (h : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) z (a ++ b)) :
    ∃ A B, z = A ++ B ∧ List.Forall₂ (fun u i => ∀ x ∈ u, x = i) A a ∧
      List.Forall₂ (fun u i => ∀ x ∈ u, x = i) B b :=
  ⟨_, _, (List.take_append_drop a.length z).symm,
    List.forall₂_take_append z a b h, List.forall₂_drop_append z a b h⟩

lemma concat_blocks {a b : List (Fin n)} {A B : List (List (Fin n))}
    (ha : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) A a)
    (hb : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) B b) :
    List.Forall₂ (fun u i => ∀ x ∈ u, x = i) (A ++ B) (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

lemma member_block {a : List (Fin n)} {A : List (List (Fin n))}
    (ha : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) A a) :
    ∀ x ∈ A.flatten, x ∈ a := by
  induction ha with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rw [List.flatten_cons, List.mem_append] at hx
    exact List.mem_cons.mpr (hx.imp (h x) (ih x))

lemma ordered_blocks {a : List (Fin n)} {A : List (List (Fin n))}
    (ha : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) A a)
    (ho : a.Pairwise (· ≤ ·)) : A.flatten.Pairwise (· ≤ ·) := by
  induction ha with
  | nil => simp
  | cons h hs ih =>
    obtain ⟨hle, ho'⟩ := List.pairwise_cons.mp ho
    rw [List.flatten_cons, List.pairwise_append]
    refine ⟨List.pairwise_of_forall_mem_list ?_, ih ho', ?_⟩
    · intro x hx y hy
      rw [h x hx, h y hy]
    · intro x hx y hy
      rw [h x hx]
      exact hle y (member_block hs y hy)

/-- The original reading is forced by multiplicities and monotonicity. -/
lemma recover_word (s : List (Fin n)) (f : Fin n → Fin 2)
    {a b c : List (Fin n)} {A B C : List (List (Fin n))}
    (ha : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) A a)
    (hb : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) B b)
    (hc : List.Forall₂ (fun u i => ∀ x ∈ u, x = i) C c)
    (hs : s.Pairwise (· ≤ ·)) (ho : (a ++ b ++ c).Pairwise (· ≤ ·))
    (hp : (A.flatten ++ B.flatten ++ C.flatten).Perm s) :
    s.map f = A.flatten.map f ++ B.flatten.map f ++ C.flatten.map f := by
  have h := ordered_blocks (concat_blocks (concat_blocks ha hb) hc) ho
  simp only [List.flatten_append] at h
  rw [hp.symm.eq_of_pairwise' hs h, List.map_append, List.map_append]

/-- The slots a,b,c are in output order. The disjunction specifies their
input order. An empty piece is allowed, in particular for rotations. -/
lemma pull_back_cuts (s : List (Fin n)) (f : Fin n → Fin 2)
    (a b c : List (Fin n)) (hs : s.Pairwise (· ≤ ·))
    (ho : (b ++ a ++ c).Pairwise (· ≤ ·) ∨ (a ++ c ++ b).Pairwise (· ≤ ·) ∨
      (c ++ b ++ a).Pairwise (· ≤ ·))
    (p : List (Fin (a ++ b ++ c).length)) (hp : p.Pairwise (· ≤ ·))
    (hm : (p.map (a ++ b ++ c).get).Perm s)
    (hq : IsShuffleSquare ((p.map (a ++ b ++ c).get).map f)) :
    ∃ x y z : List (Fin 2), s.map f = x ++ y ++ z ∧ ∃ σ : Equiv.Perm (Fin 3),
      IsShuffleSquare (List.ofFn fun i => ![x,y,z] (σ i)).flatten := by
  obtain ⟨blocks, hblocks, he⟩ := group_slots (a ++ b ++ c) p hp
  obtain ⟨AB, C, rfl, hAB, hC⟩ := split_blocks hblocks
  obtain ⟨A, B, rfl, hA, hB⟩ := split_blocks hAB
  simp only [List.flatten_append] at he
  rw [← he] at hm hq
  simp only [List.map_append] at hq
  rcases ho with h | h | h
  · refine ⟨B.flatten.map f, A.flatten.map f, C.flatten.map f,
      recover_word s f hB hA hC hs h ?_, Equiv.swap 0 1, ?_⟩
    · exact (List.perm_append_comm.append_right _).trans hm
    · simp only [List.ofFn_succ, List.ofFn_zero]
      change IsShuffleSquare [A.flatten.map f, B.flatten.map f, C.flatten.map f].flatten
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hq
  · refine ⟨A.flatten.map f, C.flatten.map f, B.flatten.map f,
      recover_word s f hA hC hB hs h ?_, Equiv.swap 1 2, ?_⟩
    · refine List.Perm.trans ?_ hm
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left _
    · simp only [List.ofFn_succ, List.ofFn_zero]
      change IsShuffleSquare [A.flatten.map f, B.flatten.map f, C.flatten.map f].flatten
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hq
  · refine ⟨C.flatten.map f, B.flatten.map f, A.flatten.map f,
      recover_word s f hC hB hA hs h ?_, Equiv.swap 0 2, ?_⟩
    · refine List.Perm.trans ?_ hm
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.count_append]
      omega
    · simp only [List.ofFn_succ, List.ofFn_zero]
      change IsShuffleSquare [A.flatten.map f, B.flatten.map f, C.flatten.map f].flatten
      simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hq

end Cuts

section Normalization

/-- On a binary alphabet the first letter fixes every other letter of an
alternating sequence. The permutation lets us start the template at zero. -/
lemma alternate_colors {k : ℕ} (c : Fin (k+1) → Fin 2)
    (h : ∀ i j : Fin (k+1), i.val + 1 = j.val → c i ≠ c j) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ i, σ ⟨i.val % 2, by omega⟩ = c i := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 (c 0)
  refine ⟨σ, ?_⟩
  intro i
  induction i using Fin.induction with
  | zero => exact Equiv.swap_apply_left 0 (c 0)
  | succ i ih =>
    have hn := h i.castSucc i.succ rfl
    have hd : σ ⟨i.castSucc.val % 2, by omega⟩ ≠ σ ⟨i.succ.val % 2, by omega⟩ := by
      apply σ.injective.ne
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    rw [ih] at hd
    have unique (a b d : Fin 2) (hb : a ≠ b) (hd : a ≠ d) : b = d := by omega
    exact unique _ _ _ hd hn

/-- A final site of weight zero is harmless. Thus even and odd run
counts can share the same template with equally many sites of each color. -/
lemma pad_runs (a : Fin 2) (w : List (Fin 2)) :
    ∃ (m : ℕ) (s : List (Fin (2*m))) (σ : Equiv.Perm (Fin 2)),
      0 < m ∧ s.Pairwise (· ≤ ·) ∧
      s.map (fun i => σ ⟨i.val % 2, by omega⟩) = a :: w := by
  obtain ⟨k, c, r, halt, hs, hw, _⟩ := index_runs a w
  obtain ⟨σ, hσ⟩ := alternate_colors c halt
  let m := (k+2)/2
  have hk : k+1 ≤ 2*m := by unfold m; omega
  refine ⟨m, (0 :: r).map (Fin.castLE hk), σ, by omega, ?_, ?_⟩
  · exact List.pairwise_map.mpr (hs.imp fun h => h)
  · rw [List.map_map, ← hw]
    apply List.map_congr_left
    exact fun i _ => hσ i

lemma color_size {m : ℕ} (e : Fin 2) :
    (univ.filter fun i : Fin (2*m) => (⟨i.val % 2, by omega⟩ : Fin 2) = e).card ≤ m := by
  let V := univ.filter fun i : Fin (2*m) => (⟨i.val % 2, by omega⟩ : Fin 2) = e
  suffices V.card ≤ (Finset.range m).card by simpa only [card_range] using this
  apply card_le_card_of_injOn (fun i => i.val / 2)
  · intro i _
    apply mem_range.mpr
    change i.val / 2 < m
    omega
  · intro i hi j hj h
    have a := congrArg Fin.val (mem_filter.mp hi).2
    have b := congrArg Fin.val (mem_filter.mp hj).2
    apply Fin.ext
    dsimp only at a b h
    omega

end Normalization

/-- Compress a strict order of subset sums. There are no words or pairings
here. A candidate proof takes a vertex of the inequalities with every strict
gap replaced by a gap of at least one, then clears its common denominator.
The determinant bound is the factorial of the number of coordinates. -/
def H1 : Prop :=
  ∀ (α : Type) (V : Finset α) (x : α → ℕ),
    (∀ S T : Finset α, S ⊆ V → T ⊆ V → (∑ i ∈ S, x i) = ∑ i ∈ T, x i → S = T) →
    ∃ y : α → ℕ, (∀ i ∈ V, 1 ≤ y i ∧ y i ≤ V.card.factorial) ∧
      ∀ S T : Finset α, S ⊆ V → T ⊆ V → (∑ i ∈ S, x i) < ∑ i ∈ T, x i →
        (∑ i ∈ S, y i) < ∑ i ∈ T, y i

section Compression

variable {n : ℕ}

/-- Compression is needed only within each color class. The original
multiplicities x may have ties or zeros. -/
lemma compress_colors (h : H1) (x : Fin n → ℕ) (c : Fin n → Fin 2)
    (m : ℕ) (hs : ∀ e, (univ.filter fun i => c i = e).card ≤ m) :
    ∃ y : Fin n → ℕ, (∀ i, 1 ≤ y i ∧ y i ≤ m.factorial) ∧
      (∀ e, let V := univ.filter fun i => c i = e
            ∀ S T : Finset (Fin n), S ⊆ V → T ⊆ V → (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T) ∧
      (∀ e, let V := univ.filter fun i => c i = e
            ∀ S T : Finset (Fin n), S ⊆ V → T ⊆ V → (∑ i ∈ S, y i) ≤ ∑ i ∈ T, y i →
              (∑ i ∈ S, x i) ≤ ∑ i ∈ T, x i) := by
  obtain ⟨z, hz, hx⟩ := separate_profile x
  let V := fun e => univ.filter fun i => c i = e
  choose Y hb ho using fun e => h (Fin n) (V e) z (fun S T _ _ => hz S T)
  let y := fun i => Y (c i) i
  have hy (e : Fin 2) (S : Finset (Fin n)) (hS : S ⊆ V e) :
      (∑ i ∈ S, y i) = ∑ i ∈ S, Y e i := by
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun d => Y d i) (mem_filter.mp (hS hi)).2
  have back (e : Fin 2) (S T : Finset (Fin n)) (hS : S ⊆ V e) (hT : T ⊆ V e)
      (hle : (∑ i ∈ S, y i) ≤ ∑ i ∈ T, y i) : (∑ i ∈ S, z i) ≤ ∑ i ∈ T, z i := by
    rw [hy e S hS, hy e T hT] at hle
    exact le_of_not_gt fun hlt => (not_lt_of_ge hle) (ho e T S hT hS hlt)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨lo, hi⟩ := hb (c i) i (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    exact ⟨lo, hi.trans (Nat.factorial_le (hs _))⟩
  · intro e
    dsimp only
    intro S T hS hT he
    exact hz S T (le_antisymm (back e S T hS hT he.le) (back e T S hT hS he.ge))
  · intro e
    dsimp only
    intro S T hS hT hle
    exact transfer_hall x z hx S T (back e S T hS hT hle)

/-- Neighborhoods respect the colors. This lets us transfer weighted Hall
without ordering any subset sums across different colors. -/
lemma transfer_colors (x y : Fin n → ℕ) (c : Fin n → Fin 2)
    (back : ∀ e, let V := univ.filter fun i => c i = e
                 ∀ S T : Finset (Fin n), S ⊆ V → T ⊆ V → (∑ i ∈ S, y i) ≤ ∑ i ∈ T, y i →
                  (∑ i ∈ S, x i) ≤ ∑ i ∈ T, x i)
    (u v : Fin n → Fin n) (hc : ∀ j, c (u j) = c (v j))
    (hall : ∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
      ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i)
    (S : Finset (Fin n)) : (∑ i ∈ S, x i) ≤
      ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), x i := by
  let N := fun A : Finset (Fin n) =>
    univ.filter fun i => ∃ j, (u j ∈ A ∧ v j = i) ∨ (v j ∈ A ∧ u j = i)
  change (∑ i ∈ S, x i) ≤ ∑ i ∈ N S, x i
  rw [← Finset.sum_fiberwise S c x, ← Finset.sum_fiberwise (N S) c x]
  apply sum_le_sum
  intro e _
  apply back e
  · exact filter_subset_filter _ (subset_univ _)
  · exact filter_subset_filter _ (subset_univ _)
  apply (hall _).trans
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨j, h⟩ := (mem_filter.mp hi).2
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨ha, he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, j, Or.inl ⟨ha, rfl⟩⟩, (hc j).symm.trans he⟩
  · obtain ⟨ha, he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, j, Or.inr ⟨ha, rfl⟩⟩, (hc j).trans he⟩

end Compression

section Paths

variable {n : ℕ}

/-- Make two extra slots for adjacent vertices. In input order these
are the end of one run and the start of the next. Swapping the first
two pieces puts both extra slots at the front. -/
lemma expose_inner (k : ℕ) (hk : k+1 < n) :
    ∃ a b d : List (Fin n), (b ++ a ++ d).Pairwise (· ≤ ·) ∧
      a ++ b ++ d = [⟨k, by omega⟩, ⟨k+1, hk⟩] ++ List.finRange n := by
  let b := (List.finRange n).take (k+1)
  let d := (List.finRange n).drop (k+1)
  let a : List (Fin n) := [⟨k, by omega⟩, ⟨k+1, hk⟩]
  have hbd : b ++ d = List.finRange n := List.take_append_drop _ _
  have h : (b ++ d).Pairwise (· ≤ ·) := hbd.symm ▸ List.pairwise_le_finRange n
  obtain ⟨hb, hd, hle⟩ := List.pairwise_append.mp h
  have hleft (i : Fin n) (hi : i ∈ b) : i.val ≤ k := by
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hi
    rw [List.getElem_finRange]
    change j ≤ k
    omega
  have hright (i : Fin n) (hi : i ∈ d) : k+1 ≤ i.val := by
    obtain ⟨j, _, rfl⟩ := List.mem_drop_iff_getElem.mp hi
    rw [List.getElem_finRange]
    exact Nat.le_add_right _ _
  have ha (i : Fin n) (hi : i ∈ a) : i.val = k ∨ i.val = k+1 := by
    simp only [a, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp
  refine ⟨a, b, d, ?_, by rw [List.append_assoc, hbd]⟩
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hb, ?_, ?_⟩, hd, ?_⟩
  · apply List.pairwise_pair.mpr
    exact Nat.le_succ k
  · intro i hi j hj
    have := hleft i hi
    have := ha j hj
    omega
  · intro i hi j hj
    rcases List.mem_append.mp hi with h | h
    · exact hle i h j hj
    · have := ha i h
      have := hright j hj
      omega

/-- The two endpoints can also supply the extra slots. Swap the last
two pieces when the loops are at opposite ends of the linear word. -/
lemma expose_pair (p q : Fin n) (hpq : p.val+1 = q.val ∨ (p.val = 0 ∧ q.val+1 = n)) :
    ∃ a b d : List (Fin n),
      ((b ++ a ++ d).Pairwise (· ≤ ·) ∨ (a ++ d ++ b).Pairwise (· ≤ ·) ∨
        (d ++ b ++ a).Pairwise (· ≤ ·)) ∧
      a ++ b ++ d = [p, q] ++ List.finRange n := by
  rcases hpq with h | ⟨hp, hq⟩
  · obtain ⟨a, b, d, hs, ht⟩ := expose_inner (n := n) p.val (by omega)
    refine ⟨a, b, d, Or.inl hs, ?_⟩
    have he : (⟨p.val+1, by omega⟩ : Fin n) = q := Fin.ext h
    rw [ht, he]
  · refine ⟨[p], [q], List.finRange n, Or.inr (Or.inl ?_), rfl⟩
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · exact List.pairwise_cons.mpr ⟨fun i _ => by omega, List.pairwise_le_finRange n⟩
    · intro i _ j hj
      rw [List.mem_singleton] at hj
      omega

/-- The first two pairs are loops. Subsequent pairs join consecutive
vertices of one color, so the two projections are monotone. -/
lemma path_slots (p q : Fin n) (t : List (Fin n))
    (ht : t = [p, q] ++ List.finRange n) :
    ∃ l r : Fin n → Fin t.length, Monotone l ∧ Monotone r ∧
      (∀ j, j.val < 2 → t.get (l j) = (if j.val = 0 then p else q) ∧ t.get (r j) = t.get (l j)) ∧
      (∀ j, 2 ≤ j.val → (t.get (l j)).val + 2 = j.val ∧ t.get (r j) = j) := by
  have len : t.length = 2+n := by
    rw [ht, List.length_append, List.length_finRange]
    rfl
  let l := fun j : Fin n => (⟨j.val, by omega⟩ : Fin t.length)
  let r := fun j : Fin n => (⟨if j.val < 2 then j.val else j.val + 2, by split <;> omega⟩ : Fin t.length)
  have getSmall (i : Fin t.length) (hi : i.val < 2) : t.get i = (if i.val = 0 then p else q) := by
    subst t
    rw [List.get_eq_getElem, List.getElem_append_left hi]
    rcases i with ⟨i, hi'⟩
    change i < 2 at hi
    interval_cases i <;> simp
  have getBig (i : Fin t.length) (hi : 2 ≤ i.val) : (t.get i).val = i.val - 2 := by
    subst t
    rw [List.get_eq_getElem, List.getElem_append_right hi, List.getElem_finRange]
    rfl
  refine ⟨l, r, fun _ _ h => h, ?_, ?_, ?_⟩
  · intro i j h
    simp only [r, Fin.mk_le_mk]
    split_ifs <;> omega
  · intro j hj
    exact ⟨getSmall (l j) hj, congrArg t.get (Fin.ext (if_pos hj))⟩
  · intro j hj
    have hl : (t.get (l j)).val = j.val - 2 := getBig _ hj
    have hr : (r j).val = j.val + 2 := if_neg (by omega)
    refine ⟨by omega, Fin.ext ?_⟩
    rw [getBig _ (by omega), hr, Nat.add_sub_cancel]

variable (p q : Fin n) (u v : Fin n → Fin n)
    (loops : ∀ j, j.val < 2 → u j = (if j.val = 0 then p else q) ∧ v j = u j)
    (edges : ∀ j, 2 ≤ j.val → (u j).val + 2 = j.val ∧ v j = j)

include loops edges

/-- Read the ordinary path edges in increasing order. A zero incidence
sum forces the first edge to vanish, and inductively every later edge.
One loop remains for each color, settled by the two color equations. -/
lemma path_independent (c : Fin n → Fin 2) (hc : c p ≠ c q)
    (z : Fin n → ZMod 2)
    (hd : ∀ i, (∑ j, if u j = i then z j else 0) + (∑ j, if v j = i then z j else 0) = 0)
    (he : ∀ e, (∑ j, if c (u j) = e then z j else 0) = 0) :
    ∀ j, z j = 0 := by
  have dropLoops (i : Fin n) :
      (∑ j, if 2 ≤ j.val ∧ u j = i then z j else 0) +
      (∑ j, if 2 ≤ j.val ∧ v j = i then z j else 0) = 0 := by
    refine Eq.trans ?_ (hd i)
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : 2 ≤ j.val
    · simp only [h, true_and]
    · have two : ∀ b : ZMod 2, b+b = 0 := by decide
      rw [(loops j (by omega)).2]
      simp only [h, false_and, if_false, two]
  have step (j : Fin n) : 2 ≤ j.val → z j = 0 := by
    induction j using Fin.strong_induction_on with
    | h j ih =>
      intro hj
      have uj := (edges j hj).1
      have hz : (∑ q, if 2 ≤ q.val ∧ v q = u j then z q else 0) = 0 := by
        refine sum_eq_zero (fun q _ => ?_)
        split
        · rename_i h
          have : q = u j := (edges q h.1).2.symm.trans h.2
          exact ih q (by omega) h.1
        · rfl
      have h := dropLoops (u j)
      rw [hz, add_zero, sum_eq_single_of_mem j (mem_univ j)] at h
      · simpa [hj] using h
      · intro q _ hq
        apply if_neg
        rintro ⟨h, e⟩
        have := (edges q h).1
        rw [e] at this
        omega
  intro j
  by_cases hj : 2 ≤ j.val
  · exact step j hj
  have h := he (c (u j))
  rw [sum_eq_single_of_mem j (mem_univ j)] at h
  · simpa using h
  · intro i _ hi
    split
    · rename_i eq
      by_cases hi' : 2 ≤ i.val
      · exact step i hi'
      · rw [(loops i (by omega)).1, (loops j (by omega)).1] at eq
        split_ifs at eq <;> omega
    · rfl

/-- All neighbors in the path test occur in the displayed chain.
The two loops can be at any pair of adjacent sites. -/
lemma path_neighbors (hn : 2 ≤ n) (S : Finset (Fin n)) :
    (univ.filter (fun i : Fin n => ∃ j ∈ S, i.val+2 = j.val ∨ j.val+2 = i.val ∨
      (i = j ∧ (i = p ∨ i = q)))) ⊆
    univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)) := by
  intro i hi
  obtain ⟨j, hj, h⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases h with h | h | ⟨rfl, h⟩
  · obtain ⟨hu, hv⟩ := edges j (by omega)
    exact ⟨j, Or.inr ⟨hv.symm ▸ hj, Fin.ext (by omega)⟩⟩
  · obtain ⟨hu, hv⟩ := edges i (by omega)
    have e : u i = j := Fin.ext (by omega)
    exact ⟨i, Or.inl ⟨e.symm ▸ hj, hv⟩⟩
  · have aux (a : Fin n) (ha : a.val < 2) (e : (if a.val = 0 then p else q) = i) :
        (u a ∈ S ∧ v a = i) ∨ (v a ∈ S ∧ u a = i) := by
      obtain ⟨hu, hv⟩ := loops a ha
      rw [hv, hu, e]
      exact Or.inl ⟨hj, rfl⟩
    rcases h with h | h
    · exact ⟨⟨0, by omega⟩, aux _ (by simp) h.symm⟩
    · exact ⟨⟨1, by omega⟩, aux _ (by simp) h.symm⟩

end Paths

/-- Unconditional path certificate at arbitrary multiplicities. The edges
join successive sites of each color. A single loop for each color can be
placed at any two cyclically adjacent sites. -/
lemma chain_of_paths {n : ℕ} (hn : 2 ≤ n) (c : Fin n → Fin 2)
    (hc : ∀ i, (c i).val = i.val % 2) (y : Fin n → ℕ) (p q : Fin n)
    (hpq : p.val+1 = q.val ∨ (p.val = 0 ∧ q.val+1 = n)) (hdiff : c p ≠ c q)
    (hall : ∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
      ∑ i ∈ univ.filter (fun i : Fin n => ∃ j ∈ S, i.val+2 = j.val ∨ j.val+2 = i.val ∨
        (i = j ∧ (i = p ∨ i = q))), y i) :
    ∃ a b d : List (Fin n),
      let t := a ++ b ++ d
      t.length ≤ n+2 ∧
      ((b ++ a ++ d).Pairwise (· ≤ ·) ∨ (a ++ d ++ b).Pairwise (· ≤ ·) ∨
        (d ++ b ++ a).Pairwise (· ≤ ·)) ∧
      ∃ l r : Fin n → Fin t.length, Monotone l ∧ Monotone r ∧
        let u := fun j => t.get (l j)
        let v := fun j => t.get (r j)
        (∀ j, c (u j) = c (v j)) ∧
        (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
          ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i) ∧
        (∀ z : Fin n → ZMod 2,
          (∀ i, (∑ j, if u j = i then z j else 0) +
            (∑ j, if v j = i then z j else 0) = 0) →
          (∀ e, (∑ j, if c (u j) = e then z j else 0) = 0) → ∀ j, z j = 0) := by
  obtain ⟨a, b, d, hsort, ht⟩ := expose_pair p q hpq
  obtain ⟨l, r, hl, hr, loops, edges⟩ := path_slots p q (a ++ b ++ d) ht
  let t := a ++ b ++ d
  let u := fun j => t.get (l j)
  let v := fun j => t.get (r j)
  refine ⟨a, b, d, ?_, hsort, l, r, hl, hr, ?_, ?_, ?_⟩
  · rw [ht, List.length_append, List.length_finRange]
    simp only [List.length_cons, List.length_nil]
    omega
  · intro j
    dsimp only
    by_cases hj : j.val < 2
    · rw [(loops j hj).2]
    · obtain ⟨hu, hv⟩ := edges j (by omega)
      rw [hv]
      apply Fin.ext
      rw [hc, hc]
      omega
  · intro S
    exact (hall S).trans (sum_le_sum_of_subset (path_neighbors p q u v loops edges hn S))
  · exact path_independent p q u v loops edges c hdiff

/-- Finite at each m. Sites of the two colors alternate. Each color has
its own order of subset sums, with no comparison required between colors.
The last premise gives a Hall obstruction on each pair of paths
with loops at cyclically adjacent sites. These cases need a different chain.
The reading t has at most 2m+2 slots. Two monotone projections index the
ends of 2m candidate pairs. The tests are weighted Hall and independence
of the incidence columns with two additional color rows over the binary
field. Neither cut offsets nor pair multiplicities have to be supplied. -/
def H2 : Prop :=
  ∀ (m : ℕ) (y : Fin (2*m) → ℕ),
    let n := 2*m
    let c := fun i : Fin n => (⟨i.val % 2, by omega⟩ : Fin 2)
    0 < m →
    (∀ i, 1 ≤ y i ∧ y i ≤ m.factorial) →
    (∀ e, let V := univ.filter fun i => c i = e
          ∀ S T : Finset (Fin n), S ⊆ V → T ⊆ V → (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T) →
    (∀ p q : Fin n, (p.val+1 = q.val ∨ (p.val = 0 ∧ q.val+1 = n)) →
      ∃ S : Finset (Fin n),
      (∑ i ∈ univ.filter (fun i : Fin n => ∃ j ∈ S, i.val+2 = j.val ∨ j.val+2 = i.val ∨
        (i = j ∧ (i = p ∨ i = q))), y i) < ∑ i ∈ S, y i) →
    ∃ a b d : List (Fin n),
      let t := a ++ b ++ d
      t.length ≤ n+2 ∧
      ((b ++ a ++ d).Pairwise (· ≤ ·) ∨ (a ++ d ++ b).Pairwise (· ≤ ·) ∨
        (d ++ b ++ a).Pairwise (· ≤ ·)) ∧
      ∃ l r : Fin n → Fin t.length, Monotone l ∧ Monotone r ∧
        let u := fun j => t.get (l j)
        let v := fun j => t.get (r j)
        (∀ j, c (u j) = c (v j)) ∧
        (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
          ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i) ∧
        (∀ z : Fin n → ZMod 2,
          (∀ i, (∑ j, if u j = i then z j else 0) +
            (∑ j, if v j = i then z j else 0) = 0) →
          (∀ e, (∑ j, if c (u j) = e then z j else 0) = 0) → ∀ j, z j = 0)

/-- Supply the path certificate internally whenever it works, and use H2
only for a simultaneous obstruction at all adjacent pairs. -/
lemma find_chain (h : H2) (m : ℕ) (y : Fin (2*m) → ℕ) :
    let n := 2*m
    let c := fun i : Fin n => (⟨i.val % 2, by omega⟩ : Fin 2)
    0 < m →
    (∀ i, 1 ≤ y i ∧ y i ≤ m.factorial) →
    (∀ e, let V := univ.filter fun i => c i = e
          ∀ S T : Finset (Fin n), S ⊆ V → T ⊆ V → (∑ i ∈ S, y i) = ∑ i ∈ T, y i → S = T) →
    ∃ a b d : List (Fin n),
      let t := a ++ b ++ d
      t.length ≤ n+2 ∧
      ((b ++ a ++ d).Pairwise (· ≤ ·) ∨ (a ++ d ++ b).Pairwise (· ≤ ·) ∨
        (d ++ b ++ a).Pairwise (· ≤ ·)) ∧
      ∃ l r : Fin n → Fin t.length, Monotone l ∧ Monotone r ∧
        let u := fun j => t.get (l j)
        let v := fun j => t.get (r j)
        (∀ j, c (u j) = c (v j)) ∧
        (∀ S : Finset (Fin n), (∑ i ∈ S, y i) ≤
          ∑ i ∈ univ.filter (fun i => ∃ j, (u j ∈ S ∧ v j = i) ∨ (v j ∈ S ∧ u j = i)), y i) ∧
        (∀ z : Fin n → ZMod 2,
          (∀ i, (∑ j, if u j = i then z j else 0) +
            (∑ j, if v j = i then z j else 0) = 0) →
          (∀ e, (∑ j, if c (u j) = e then z j else 0) = 0) → ∀ j, z j = 0) := by
  intro n c hm hy hsep
  by_cases fail : ∀ p q : Fin n, (p.val+1 = q.val ∨ (p.val = 0 ∧ q.val+1 = n)) →
      ∃ S : Finset (Fin n),
      (∑ i ∈ univ.filter (fun i : Fin n => ∃ j ∈ S, i.val+2 = j.val ∨ j.val+2 = i.val ∨
        (i = j ∧ (i = p ∨ i = q))), y i) < ∑ i ∈ S, y i
  · exact h m y hm hy hsep fail
  push Not at fail
  obtain ⟨p, q, hpq, hall⟩ := fail
  have hdiff : c p ≠ c q := by
    intro e
    have hval := congrArg Fin.val e
    dsimp only [c] at hval
    omega
  exact chain_of_paths (by omega) c (fun _ => rfl) y p q hpq hdiff hall

theorem main : H1 → H2 → type_of% @OMA.S_shuffle_square_two_cuts.main := by
  intro h₁ h₂ word heven
  cases word with
  | nil =>
    refine ⟨[], [], [], rfl, Equiv.refl _, ?_⟩
    simp only [List.ofFn_succ, List.ofFn_zero]
    change IsShuffleSquare ([] : List (Fin 2))
    exact ⟨∅, rfl⟩
  | cons head tail =>
    obtain ⟨m, s, σ, hm, hs, hw⟩ := pad_runs head tail
    let c := fun i : Fin (2*m) => (⟨i.val % 2, by omega⟩ : Fin 2)
    let f := fun i => σ (c i)
    have hword : s.map f = head :: tail := hw
    let x := fun i => (univ.filter fun j => s.get j = i).card
    obtain ⟨y, hy, hsep, back⟩ := compress_colors h₁ x c m color_size
    obtain ⟨a, b, d, _, horder, l, r, hl, hr, hc, hall, hind⟩ :=
      find_chain h₂ m y hm hy hsep
    let t := a ++ b ++ d
    let u := fun j => t.get (l j)
    let v := fun j => t.get (r j)
    have hcounts (e : Fin 2) : Even (univ.filter fun j => c (s.get j) = e).card := by
      have h := heven (σ e)
      rw [← hword, ← count_positions s f] at h
      simpa only [f, Equiv.apply_eq_iff_eq] using h
    obtain ⟨w, hd⟩ := integer_degrees s.get c u v hcounts hc
      (transfer_colors x y c back u v hc hall) hind
    have hcf (j) : f (u j) = f (v j) := congrArg σ (hc j)
    obtain ⟨p, hp, hperm, hsq⟩ := expand_pairs s t f l r hl hr hcf w hd
    rw [← hword]
    exact pull_back_cuts s f a b d hs horder p hp hperm hsq

end OMA.R_shuffle_square_two_cuts_R3
