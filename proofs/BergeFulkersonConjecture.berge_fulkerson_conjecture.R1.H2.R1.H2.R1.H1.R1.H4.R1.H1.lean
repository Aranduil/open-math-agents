import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Small orders |V| <= 8 for connected triangle-free cubic graphs:
1. Any triangle-free cubic graph without a 3-edge-coloring has |V| >= 6 and |V| even.
2. For |V| = 6, the neighborhood of any vertex is an independent set of size 3, forcing K_{3,3},
   which is explicitly 3-edge-colored.
3. For |V| = 8, normalizing an edge (0,1) and its 4 distinct other neighbors {2,3,4,5} leaves
   13 optional edges among {2..7}; kernel verification over all 8192 bitmasks verifies that
   every cubic triangle-free graph on 8 vertices admits a proper 3-edge-coloring.
-/

namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

open SimpleGraph BergeFulkersonConjecture Finset

private lemma card_ge_six {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (hnoc : ¬ G.lineGraph.Colorable 3)
    (htri : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) :
    6 ≤ Fintype.card V := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    apply hnoc
    refine ⟨⟨fun _ => 0, ?_⟩⟩
    rintro ⟨e, _⟩ _ _
    induction e using Sym2.ind with
    | _ a _ => exact isEmptyElim a
  obtain ⟨v⟩ := hne
  have hdeg_v : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hcub v]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp ha
  have hdisj : Disjoint (insert v (G.neighborFinset v)) ((G.neighborFinset a).erase v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwa : G.Adj a w := (G.mem_neighborFinset a w).mp (Finset.mem_of_mem_erase hw2)
    have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw2).1
    rcases Finset.mem_insert.mp hw1 with rfl | hwv
    · exact hw_ne_v rfl
    · have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwv
      exact htri ⟨v, a, w, hva, hwa, hvw.symm⟩
  have hv_not_mem : v ∉ G.neighborFinset v := by simp
  have hv_in_a : v ∈ G.neighborFinset a := (G.mem_neighborFinset a v).mpr hva.symm
  have hc1 : (insert v (G.neighborFinset v)).card = 4 := by
    rw [Finset.card_insert_of_notMem hv_not_mem, hdeg_v]
  have hc2 : ((G.neighborFinset a).erase v).card = 2 := by
    have hdeg_a : (G.neighborFinset a).card = 3 := by
      rw [G.card_neighborFinset_eq_degree, hcub a]
    have := Finset.card_erase_add_one hv_in_a
    omega
  have hle : (insert v (G.neighborFinset v) ∪ (G.neighborFinset a).erase v).card ≤ Fintype.card V := by
    simpa using Finset.card_le_univ (insert v (G.neighborFinset v) ∪ (G.neighborFinset a).erase v)
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
  exact hle

private lemma colorable_of_card_six {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 6) (hcub : IsCubic G)
    (htri : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) :
    G.lineGraph.Colorable 3 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  let A : Finset V := G.neighborFinset v
  let B : Finset V := Finset.univ \ A
  have hAcard : A.card = 3 := by rw [G.card_neighborFinset_eq_degree, hcub v]
  have hBcard : B.card = 3 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simp [Finset.card_univ, hcard, hAcard] at h1
    exact h1
  have hAindep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact htri ⟨v, x, y, (G.mem_neighborFinset v x).mp hx, hxy, ((G.mem_neighborFinset v y).mp hy).symm⟩
  have hAnb : ∀ x ∈ A, G.neighborFinset x = B := by
    intro x hx
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ y, fun hyA => hAindep x hx y hyA ((G.mem_neighborFinset x y).mp hy)⟩
    · rw [hBcard, G.card_neighborFinset_eq_degree, hcub x]
  have hBnb : ∀ y ∈ B, G.neighborFinset y = A := by
    intro y hy
    have hsub : A ⊆ G.neighborFinset y := by
      intro a ha
      rw [G.mem_neighborFinset]
      have : y ∈ G.neighborFinset a := by rw [hAnb a ha]; exact hy
      exact ((G.mem_neighborFinset a y).mp this).symm
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [hAcard, G.card_neighborFinset_eq_degree, hcub y])).symm
  have hbip : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by
    intro x y hxy
    by_cases hx : x ∈ A
    · left
      refine ⟨hx, ?_⟩
      rw [← hAnb x hx, G.mem_neighborFinset]
      exact hxy
    · right
      have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      refine ⟨hxB, ?_⟩
      rw [← hBnb x hxB, G.mem_neighborFinset]
      exact hxy
  have eA : {x // x ∈ A} ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hAcard])
  have eB : {y // y ∈ B} ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [hBcard])
  let fpair : V → V → Fin 3 := fun x y =>
    if hx : x ∈ A then
      if hy : y ∈ B then eA ⟨x, hx⟩ + eB ⟨y, hy⟩ else 0
    else if hy : y ∈ A then
      if hx' : x ∈ B then eA ⟨y, hy⟩ + eB ⟨x, hx'⟩ else 0
    else 0
  have hsym : ∀ x y, fpair x y = fpair y x := by
    intro x y
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · have hxB : x ∉ B := by simp [B, hxA]
      have hyB : y ∉ B := by simp [B, hyA]
      simp [fpair, hxA, hyA, hxB, hyB]
    · have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyA⟩
      simp [fpair, hxA, hyA, hyB]
    · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
      simp [fpair, hxA, hyA, hxB]
    · simp [fpair, hxA, hyA]
  let f : Sym2 V → Fin 3 := Sym2.lift ⟨fpair, hsym⟩
  refine ⟨⟨fun e => f e.1, ?_⟩⟩
  rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hadj
  obtain ⟨hne, hshared⟩ := hadj
  have hne' : e1 ≠ e2 := fun h => hne (Subtype.ext h)
  obtain ⟨x, hx1, hx2⟩ := hshared
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx2
  have hyz : y ≠ z := fun h => hne' (by rw [h])
  have hxy : G.Adj x y := G.mem_edgeSet.mp he1
  have hxz : G.Adj x z := G.mem_edgeSet.mp he2
  change fpair x y ≠ fpair x z
  rcases hbip x y hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · have hzB : z ∈ B := by rw [← hAnb x hxA, G.mem_neighborFinset]; exact hxz
    simp only [fpair, hxA, hyB, hzB, dite_true]
    intro heq
    have hbe := add_left_cancel heq
    exact hyz (congrArg Subtype.val (eB.injective hbe))
  · have hxA : x ∉ A := (Finset.mem_sdiff.mp hxB).2
    have hzA : z ∈ A := by rw [← hBnb x hxB, G.mem_neighborFinset]; exact hxz
    simp only [fpair, hxA, hxB, hyA, hzA, dite_false, dite_true]
    intro heq
    have hae := add_right_cancel heq
    exact hyz (congrArg Subtype.val (eA.injective hae))

private def adjMask (m : Fin 8192) (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  if a == 0 then b == 1 || b == 2 || b == 3
  else if a == 1 then b == 4 || b == 5
  else if a == 2 && b == 4 then (m.val / 1) % 2 == 1
  else if a == 2 && b == 5 then (m.val / 2) % 2 == 1
  else if a == 2 && b == 6 then (m.val / 4) % 2 == 1
  else if a == 2 && b == 7 then (m.val / 8) % 2 == 1
  else if a == 3 && b == 4 then (m.val / 16) % 2 == 1
  else if a == 3 && b == 5 then (m.val / 32) % 2 == 1
  else if a == 3 && b == 6 then (m.val / 64) % 2 == 1
  else if a == 3 && b == 7 then (m.val / 128) % 2 == 1
  else if a == 4 && b == 6 then (m.val / 256) % 2 == 1
  else if a == 4 && b == 7 then (m.val / 512) % 2 == 1
  else if a == 5 && b == 6 then (m.val / 1024) % 2 == 1
  else if a == 5 && b == 7 then (m.val / 2048) % 2 == 1
  else if a == 6 && b == 7 then (m.val / 4096) % 2 == 1
  else false

private def isCubicMask (m : Fin 8192) : Bool :=
  (List.finRange 8).all fun u =>
    ((List.finRange 8).filter fun v => adjMask m u v).length == 3

private def isTriFreeMask (m : Fin 8192) : Bool :=
  (List.finRange 8).all fun x =>
    (List.finRange 8).all fun y =>
      (List.finRange 8).all fun z =>
        !(adjMask m x y && adjMask m y z && adjMask m z x)

private def colTable (m : ℕ) : List (ℕ × ℕ × Fin 3) :=
  match m with
  | 1964 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 6, 0), (2, 7, 2), (3, 5, 0), (3, 7, 1), (4, 6, 2), (4, 7, 0), (5, 6, 1)]
  | 1994 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 5, 0), (2, 7, 2), (3, 6, 0), (3, 7, 1), (4, 6, 2), (4, 7, 0), (5, 6, 1)]
  | 2924 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 6, 0), (2, 7, 2), (3, 5, 0), (3, 6, 1), (4, 6, 2), (4, 7, 0), (5, 7, 1)]
  | 3014 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 5, 0), (2, 6, 2), (3, 6, 1), (3, 7, 0), (4, 6, 0), (4, 7, 2), (5, 7, 1)]
  | 3484 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 6, 0), (2, 7, 2), (3, 4, 0), (3, 7, 1), (4, 6, 2), (5, 6, 1), (5, 7, 0)]
  | 3529 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 4, 0), (2, 7, 2), (3, 6, 0), (3, 7, 1), (4, 6, 2), (5, 6, 1), (5, 7, 0)]
  | 3676 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 6, 2), (2, 7, 0), (3, 4, 0), (3, 6, 1), (4, 7, 2), (5, 6, 0), (5, 7, 1)]
  | 3781 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 4, 0), (2, 6, 2), (3, 6, 0), (3, 7, 1), (4, 7, 2), (5, 6, 1), (5, 7, 0)]
  | 5530 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 5, 0), (2, 7, 2), (3, 4, 0), (3, 7, 1), (4, 6, 2), (5, 6, 1), (6, 7, 0)]
  | 5545 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 4, 0), (2, 7, 2), (3, 5, 0), (3, 7, 1), (4, 6, 2), (5, 6, 1), (6, 7, 0)]
  | 5722 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 2), (1, 5, 1), (2, 5, 0), (2, 7, 2), (3, 4, 0), (3, 6, 1), (4, 7, 1), (5, 6, 2), (6, 7, 0)]
  | 5797 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 4, 0), (2, 6, 2), (3, 5, 0), (3, 7, 1), (4, 7, 2), (5, 6, 1), (6, 7, 0)]
  | 6505 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 4, 0), (2, 7, 2), (3, 5, 0), (3, 6, 1), (4, 6, 2), (5, 7, 1), (6, 7, 0)]
  | 6550 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 2), (1, 5, 1), (2, 5, 0), (2, 6, 2), (3, 4, 0), (3, 7, 1), (4, 6, 1), (5, 7, 2), (6, 7, 0)]
  | 6742 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 5, 0), (2, 6, 2), (3, 4, 0), (3, 6, 1), (4, 7, 2), (5, 7, 1), (6, 7, 0)]
  | 6757 => [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 4, 1), (1, 5, 2), (2, 4, 0), (2, 6, 2), (3, 5, 0), (3, 6, 1), (4, 7, 2), (5, 7, 1), (6, 7, 0)]
  | _ => []

private def lookupCol (m : ℕ) (u v : Fin 8) : Fin 3 :=
  let a := min u.val v.val
  let b := max u.val v.val
  match (colTable m).find? (fun t => t.1 == a && t.2.1 == b) with
  | some t => t.2.2
  | none => 0

private def validColMask (m : Fin 8192) : Bool :=
  (List.finRange 8).all fun x =>
    (List.finRange 8).all fun y =>
      (List.finRange 8).all fun z =>
        if adjMask m x y && adjMask m x z && y != z then
          lookupCol m.val x y != lookupCol m.val x z
        else true

private def isCubic13 (m : Fin 8192) : Bool :=
  let v := m.val
  let b0 := v % 2; let v := v / 2
  let b1 := v % 2; let v := v / 2
  let b2 := v % 2; let v := v / 2
  let b3 := v % 2; let v := v / 2
  if b0 + b1 + b2 + b3 != 2 then false else
  let b4 := v % 2; let v := v / 2
  let b5 := v % 2; let v := v / 2
  let b6 := v % 2; let v := v / 2
  let b7 := v % 2; let v := v / 2
  if b4 + b5 + b6 + b7 != 2 then false else
  let b8 := v % 2; let v := v / 2
  let b9 := v % 2; let v := v / 2
  if b0 + b4 + b8 + b9 != 2 then false else
  let b10 := v % 2; let v := v / 2
  let b11 := v % 2; let v := v / 2
  if b1 + b5 + b10 + b11 != 2 then false else
  let b12 := v % 2
  b2 + b6 + b8 + b10 + b12 == 3 && b3 + b7 + b9 + b11 + b12 == 3

private theorem all_masks_chunk0 :
    ∀ (a : Fin 32) (b : Fin 64),
      let m : Fin 8192 := ⟨a.val * 64 + b.val, by omega⟩
      isCubic13 m = true → isTriFreeMask m = true → validColMask m = true := by
  decide +kernel

private theorem all_masks_chunk1 :
    ∀ (a : Fin 32) (b : Fin 64),
      let m : Fin 8192 := ⟨(a.val + 32) * 64 + b.val, by omega⟩
      isCubic13 m = true → isTriFreeMask m = true → validColMask m = true := by
  decide +kernel

private theorem all_masks_chunk2 :
    ∀ (a : Fin 32) (b : Fin 64),
      let m : Fin 8192 := ⟨(a.val + 64) * 64 + b.val, by omega⟩
      isCubic13 m = true → isTriFreeMask m = true → validColMask m = true := by
  decide +kernel

private theorem all_masks_chunk3 :
    ∀ (a : Fin 32) (b : Fin 64),
      let m : Fin 8192 := ⟨(a.val + 96) * 64 + b.val, by omega⟩
      isCubic13 m = true → isTriFreeMask m = true → validColMask m = true := by
  decide +kernel

private theorem all_masks_colorable :
    ∀ m : Fin 8192, isCubic13 m = true → isTriFreeMask m = true → validColMask m = true := by
  intro m hcub htri
  have hq : m.val / 64 < 128 := by omega
  by_cases h1 : m.val / 64 < 32
  · have h := all_masks_chunk0 ⟨m.val / 64, h1⟩ ⟨m.val % 64, by omega⟩
    have heq : (⟨(m.val / 64) * 64 + m.val % 64, by omega⟩ : Fin 8192) = m := Fin.ext (by dsimp; omega)
    rw [heq] at h; exact h hcub htri
  · by_cases h2 : m.val / 64 < 64
    · have h := all_masks_chunk1 ⟨m.val / 64 - 32, by omega⟩ ⟨m.val % 64, by omega⟩
      have heq : (⟨((m.val / 64 - 32) + 32) * 64 + m.val % 64, by omega⟩ : Fin 8192) = m :=
        Fin.ext (by dsimp; omega)
      rw [heq] at h; exact h hcub htri
    · by_cases h3 : m.val / 64 < 96
      · have h := all_masks_chunk2 ⟨m.val / 64 - 64, by omega⟩ ⟨m.val % 64, by omega⟩
        have heq : (⟨((m.val / 64 - 64) + 64) * 64 + m.val % 64, by omega⟩ : Fin 8192) = m :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h; exact h hcub htri
      · have h := all_masks_chunk3 ⟨m.val / 64 - 96, by omega⟩ ⟨m.val % 64, by omega⟩
        have heq : (⟨((m.val / 64 - 96) + 96) * 64 + m.val % 64, by omega⟩ : Fin 8192) = m :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h; exact h hcub htri

private lemma adjMask_symm (m : Fin 8192) (u v : Fin 8) : adjMask m u v = adjMask m v u := by
  simp only [adjMask, min_comm, max_comm]

private def pack13 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) : Fin 8192 :=
  ⟨b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat + 2 * (b4.toNat +
    2 * (b5.toNat + 2 * (b6.toNat + 2 * (b7.toNat + 2 * (b8.toNat +
    2 * (b9.toNat + 2 * (b10.toNat + 2 * (b11.toNat + 2 * b12.toNat))))))))))), by
    have := b0.toNat_le; have := b1.toNat_le; have := b2.toNat_le; have := b3.toNat_le
    have := b4.toNat_le; have := b5.toNat_le; have := b6.toNat_le; have := b7.toNat_le
    have := b8.toNat_le; have := b9.toNat_le; have := b10.toNat_le; have := b11.toNat_le
    have := b12.toNat_le
    omega⟩

private lemma bool_div_eq (b : Bool) (n d : ℕ) (h : n / d % 2 = b.toNat) :
    ((n / d % 2 == 1) : Bool) = b := by
  cases b <;> simp at h ⊢ <;> omega

private lemma adjMask_zero (m : Fin 8192) (v : Fin 8) :
    adjMask m 0 v = (v == 1 || v == 2 || v == 3) := by
  fin_cases v <;> rfl

private lemma adjMask_one (m : Fin 8192) (v : Fin 8) (hv : 1 < v.val) :
    adjMask m 1 v = (v == 4 || v == 5) := by
  rcases v with ⟨v, hv'⟩
  dsimp only at hv
  interval_cases v <;> first | omega | rfl

private lemma adjMask_23 (m : Fin 8192) : adjMask m 2 3 = false := rfl
private lemma adjMask_45 (m : Fin 8192) : adjMask m 4 5 = false := rfl
private lemma adjMask_diag (m : Fin 8192) (u : Fin 8) : adjMask m u u = false := by
  fin_cases u <;> rfl

private lemma pack13_adj (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) :
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 2 4 = b0 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 2 5 = b1 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 2 6 = b2 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 2 7 = b3 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 3 4 = b4 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 3 5 = b5 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 3 6 = b6 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 3 7 = b7 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 4 6 = b8 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 4 7 = b9 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 5 6 = b10 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 5 7 = b11 ∧
    adjMask (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) 6 7 = b12 := by
  have h0 := b0.toNat_le; have h1 := b1.toNat_le; have h2 := b2.toNat_le
  have h3 := b3.toNat_le; have h4 := b4.toNat_le; have h5 := b5.toNat_le
  have h6 := b6.toNat_le; have h7 := b7.toNat_le; have h8 := b8.toNat_le
  have h9 := b9.toNat_le; have h10 := b10.toNat_le; have h11 := b11.toNat_le
  have h12 := b12.toNat_le
  refine ⟨bool_div_eq _ _ 1 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 2 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 4 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 8 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 16 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 32 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 64 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 128 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 256 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 512 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 1024 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 2048 (by dsimp [pack13]; omega),
    bool_div_eq _ _ 4096 (by dsimp [pack13]; omega)⟩

private lemma isCubic13_of_deg (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool)
    (hd2 : b0.toNat + b1.toNat + b2.toNat + b3.toNat = 2)
    (hd3 : b4.toNat + b5.toNat + b6.toNat + b7.toNat = 2)
    (hd4 : b0.toNat + b4.toNat + b8.toNat + b9.toNat = 2)
    (hd5 : b1.toNat + b5.toNat + b10.toNat + b11.toNat = 2)
    (hd6 : b2.toNat + b6.toNat + b8.toNat + b10.toNat + b12.toNat = 3)
    (hd7 : b3.toNat + b7.toNat + b9.toNat + b11.toNat + b12.toNat = 3) :
    isCubic13 (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) = true := by
  have h0 := b0.toNat_le; have h1 := b1.toNat_le; have h2 := b2.toNat_le
  have h3 := b3.toNat_le; have h4 := b4.toNat_le; have h5 := b5.toNat_le
  have h6 := b6.toNat_le; have h7 := b7.toNat_le; have h8 := b8.toNat_le
  have h9 := b9.toNat_le; have h10 := b10.toNat_le; have h11 := b11.toNat_le
  have h12 := b12.toNat_le
  dsimp only [isCubic13, pack13]
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : b0.toNat < 2),
    Nat.div_eq_of_lt (by omega : b1.toNat < 2), Nat.div_eq_of_lt (by omega : b2.toNat < 2),
    Nat.div_eq_of_lt (by omega : b3.toNat < 2), Nat.div_eq_of_lt (by omega : b4.toNat < 2),
    Nat.div_eq_of_lt (by omega : b5.toNat < 2), Nat.div_eq_of_lt (by omega : b6.toNat < 2),
    Nat.div_eq_of_lt (by omega : b7.toNat < 2), Nat.div_eq_of_lt (by omega : b8.toNat < 2),
    Nat.div_eq_of_lt (by omega : b9.toNat < 2), Nat.div_eq_of_lt (by omega : b10.toNat < 2),
    Nat.div_eq_of_lt (by omega : b11.toNat < 2), Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2), Nat.mod_eq_of_lt (by omega : b1.toNat < 2),
    Nat.mod_eq_of_lt (by omega : b2.toNat < 2), Nat.mod_eq_of_lt (by omega : b3.toNat < 2),
    Nat.mod_eq_of_lt (by omega : b4.toNat < 2), Nat.mod_eq_of_lt (by omega : b5.toNat < 2),
    Nat.mod_eq_of_lt (by omega : b6.toNat < 2), Nat.mod_eq_of_lt (by omega : b7.toNat < 2),
    Nat.mod_eq_of_lt (by omega : b8.toNat < 2), Nat.mod_eq_of_lt (by omega : b9.toNat < 2),
    Nat.mod_eq_of_lt (by omega : b10.toNat < 2), Nat.mod_eq_of_lt (by omega : b11.toNat < 2),
    Nat.mod_eq_of_lt (by omega : b12.toNat < 2), hd2, hd3, hd4, hd5, hd6, hd7]
  decide

private lemma fin8_colorable_of_adj (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (htri : ¬ ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x)
    (m : Fin 8192)
    (hcub_m : isCubic13 m = true)
    (hadj_eq : ∀ u v : Fin 8, H.Adj u v ↔ adjMask m u v = true) :
    H.lineGraph.Colorable 3 := by
  have htri_m : isTriFreeMask m = true := by
    rw [isTriFreeMask, List.all_eq_true]
    intro x _
    rw [List.all_eq_true]
    intro y _
    rw [List.all_eq_true]
    intro z _
    rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    by_contra h
    push Not at h
    exact htri ⟨x, y, z, (hadj_eq x y).mpr (by simpa using h.1.1),
      (hadj_eq y z).mpr (by simpa using h.1.2), (hadj_eq z x).mpr (by simpa using h.2)⟩
  have hval := all_masks_colorable m hcub_m htri_m
  let f : Sym2 (Fin 8) → Fin 3 := Sym2.lift ⟨lookupCol m.val, fun x y => by
    simp [lookupCol, min_comm, max_comm]⟩
  refine ⟨⟨fun e => f e.1, ?_⟩⟩
  rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hadj
  obtain ⟨hne, x, hx1, hx2⟩ := hadj
  have hne' : e1 ≠ e2 := fun h => hne (Subtype.ext h)
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx2
  have hyz : y ≠ z := fun h => hne' (by rw [h])
  have hxy : adjMask m x y = true := (hadj_eq x y).mp (H.mem_edgeSet.mp he1)
  have hxz : adjMask m x z = true := (hadj_eq x z).mp (H.mem_edgeSet.mp he2)
  rw [validColMask, List.all_eq_true] at hval
  have h1 := hval x (List.mem_finRange x)
  rw [List.all_eq_true] at h1
  have h2 := h1 y (List.mem_finRange y)
  rw [List.all_eq_true] at h2
  have h3 := h2 z (List.mem_finRange z)
  have hcond : (adjMask m x y && adjMask m x z && (y != z)) = true := by
    simp [hxy, hxz, hyz]
  rw [if_pos hcond] at h3
  exact bne_iff_ne.mp h3

private lemma fin8_colorable (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (hcub : IsCubic H)
    (htri : ¬ ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x)
    (h01 : H.Adj 0 1) (h02 : H.Adj 0 2) (h03 : H.Adj 0 3)
    (h14 : H.Adj 1 4) (h15 : H.Adj 1 5) :
    H.lineGraph.Colorable 3 := by
  let b (u v : Fin 8) : Bool := decide (H.Adj u v)
  have hnb0 : H.neighborFinset 0 = {1, 2, 3} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx
      rw [H.mem_neighborFinset]
      fin_cases x <;> simp at hx ⊢ <;> assumption
    · rw [H.card_neighborFinset_eq_degree, hcub 0]
      decide
  have hnb1 : H.neighborFinset 1 = {0, 4, 5} := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx
      rw [H.mem_neighborFinset]
      fin_cases x <;> simp at hx ⊢
      · exact h01.symm
      · exact h14
      · exact h15
    · rw [H.card_neighborFinset_eq_degree, hcub 1]
      decide
  have h23 : ¬ H.Adj 2 3 := fun h => htri ⟨0, 2, 3, h02, h, h03.symm⟩
  have h45 : ¬ H.Adj 4 5 := fun h => htri ⟨1, 4, 5, h14, h, h15.symm⟩
  have h0_iff : ∀ v : Fin 8, H.Adj 0 v ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v
    rw [← H.mem_neighborFinset, hnb0]
    simp
  have h1_iff : ∀ v : Fin 8, H.Adj 1 v ↔ v = 0 ∨ v = 4 ∨ v = 5 := by
    intro v
    rw [← H.mem_neighborFinset, hnb1]
    simp
  have hdeg_sum : ∀ u : Fin 8, (∑ v : Fin 8, (b u v).toNat) = 3 := by
    intro u
    have hc : (H.neighborFinset u).card = 3 := by rw [H.card_neighborFinset_eq_degree, hcub u]
    have h1 : (H.neighborFinset u).card = ∑ v : Fin 8, if H.Adj u v then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1; ext v; simp [H.mem_neighborFinset]
    rw [← hc, h1]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [b]
    by_cases h : H.Adj u v <;> simp [h]
  have hb_symm : ∀ u v : Fin 8, b u v = b v u := by
    intro u v; dsimp only [b]; simp [SimpleGraph.adj_comm]
  have hb_irrefl : ∀ u : Fin 8, b u u = false := by
    intro u; dsimp only [b]; exact decide_eq_false (H.loopless.irrefl u)
  have hb0 : ∀ v : Fin 8, b 0 v = (v == 1 || v == 2 || v == 3) := by
    intro v; dsimp only [b]; by_cases h : H.Adj 0 v
    · simp only [h, decide_true]; rcases (h0_iff v).mp h with rfl | rfl | rfl <;> rfl
    · simp only [h, decide_false]; fin_cases v <;> try rfl
      all_goals exact False.elim (h ((h0_iff _).mpr (by decide)))
  have hb1 : ∀ v : Fin 8, b 1 v = (v == 0 || v == 4 || v == 5) := by
    intro v; dsimp only [b]; by_cases h : H.Adj 1 v
    · simp only [h, decide_true]; rcases (h1_iff v).mp h with rfl | rfl | rfl <;> rfl
    · simp only [h, decide_false]; fin_cases v <;> try rfl
      all_goals exact False.elim (h ((h1_iff _).mpr (by decide)))
  have hb23 : b 2 3 = false := decide_eq_false h23
  have hb45 : b 4 5 = false := decide_eq_false h45
  have hd2 : (b 2 4).toNat + (b 2 5).toNat + (b 2 6).toNat + (b 2 7).toNat = 2 := by
    have h := hdeg_sum 2
    rw [Fin.sum_univ_eight] at h
    rw [hb_symm 2 0, hb_symm 2 1, hb_irrefl 2, hb0 2, hb1 2, hb23] at h
    simp at h; omega
  have hd3 : (b 3 4).toNat + (b 3 5).toNat + (b 3 6).toNat + (b 3 7).toNat = 2 := by
    have h := hdeg_sum 3
    rw [Fin.sum_univ_eight] at h
    rw [hb_symm 3 0, hb_symm 3 1, hb_symm 3 2, hb_irrefl 3, hb0 3, hb1 3, hb23] at h
    simp at h; omega
  have hd4 : (b 2 4).toNat + (b 3 4).toNat + (b 4 6).toNat + (b 4 7).toNat = 2 := by
    have h := hdeg_sum 4
    rw [Fin.sum_univ_eight] at h
    rw [hb_symm 4 0, hb_symm 4 1, hb_symm 4 2, hb_symm 4 3, hb_irrefl 4, hb0 4, hb1 4, hb45] at h
    simp at h; omega
  have hd5 : (b 2 5).toNat + (b 3 5).toNat + (b 5 6).toNat + (b 5 7).toNat = 2 := by
    have h := hdeg_sum 5
    rw [Fin.sum_univ_eight] at h
    rw [hb_symm 5 0, hb_symm 5 1, hb_symm 5 2, hb_symm 5 3, hb_symm 5 4, hb_irrefl 5, hb0 5, hb1 5, hb45] at h
    simp at h; omega
  have hd6 : (b 2 6).toNat + (b 3 6).toNat + (b 4 6).toNat + (b 5 6).toNat + (b 6 7).toNat = 3 := by
    have h := hdeg_sum 6
    rw [Fin.sum_univ_eight] at h
    rw [hb_symm 6 0, hb_symm 6 1, hb_symm 6 2, hb_symm 6 3, hb_symm 6 4, hb_symm 6 5, hb_irrefl 6, hb0 6, hb1 6] at h
    simp at h; omega
  have hd7 : (b 2 7).toNat + (b 3 7).toNat + (b 4 7).toNat + (b 5 7).toNat + (b 6 7).toNat = 3 := by
    have h := hdeg_sum 7
    rw [Fin.sum_univ_eight] at h
    rw [hb_symm 7 0, hb_symm 7 1, hb_symm 7 2, hb_symm 7 3, hb_symm 7 4, hb_symm 7 5, hb_symm 7 6, hb_irrefl 7, hb0 7, hb1 7] at h
    simp at h; omega
  have hcub13 : isCubic13 (pack13 (b 2 4) (b 2 5) (b 2 6) (b 2 7) (b 3 4) (b 3 5) (b 3 6) (b 3 7)
      (b 4 6) (b 4 7) (b 5 6) (b 5 7) (b 6 7)) = true :=
    isCubic13_of_deg _ _ _ _ _ _ _ _ _ _ _ _ _ hd2 hd3 hd4 hd5 hd6 hd7
  have hm_bits := pack13_adj (b 2 4) (b 2 5) (b 2 6) (b 2 7) (b 3 4) (b 3 5) (b 3 6) (b 3 7)
    (b 4 6) (b 4 7) (b 5 6) (b 5 7) (b 6 7)
  generalize hm : pack13 (b 2 4) (b 2 5) (b 2 6) (b 2 7) (b 3 4) (b 3 5) (b 3 6) (b 3 7)
    (b 4 6) (b 4 7) (b 5 6) (b 5 7) (b 6 7) = m at hm_bits hcub13
  obtain ⟨h24, h25, h26, h27, h34, h35, h36, h37, h46, h47, h56, h57, h67⟩ := hm_bits
  have hadj_lt : ∀ u v : Fin 8, u.val < v.val → (H.Adj u v ↔ adjMask m u v = true) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    dsimp only at huv
    interval_cases u <;> interval_cases v
    · change H.Adj 0 1 ↔ adjMask m 0 1 = true; rw [h0_iff, adjMask_zero]; decide
    · change H.Adj 0 2 ↔ adjMask m 0 2 = true; rw [h0_iff, adjMask_zero]; decide
    · change H.Adj 0 3 ↔ adjMask m 0 3 = true; rw [h0_iff, adjMask_zero]; decide
    · change H.Adj 0 4 ↔ adjMask m 0 4 = true; rw [h0_iff, adjMask_zero]; decide
    · change H.Adj 0 5 ↔ adjMask m 0 5 = true; rw [h0_iff, adjMask_zero]; decide
    · change H.Adj 0 6 ↔ adjMask m 0 6 = true; rw [h0_iff, adjMask_zero]; decide
    · change H.Adj 0 7 ↔ adjMask m 0 7 = true; rw [h0_iff, adjMask_zero]; decide
    · change H.Adj 1 2 ↔ adjMask m 1 2 = true; rw [h1_iff, adjMask_one m 2 (by decide)]; decide
    · change H.Adj 1 3 ↔ adjMask m 1 3 = true; rw [h1_iff, adjMask_one m 3 (by decide)]; decide
    · change H.Adj 1 4 ↔ adjMask m 1 4 = true; rw [h1_iff, adjMask_one m 4 (by decide)]; decide
    · change H.Adj 1 5 ↔ adjMask m 1 5 = true; rw [h1_iff, adjMask_one m 5 (by decide)]; decide
    · change H.Adj 1 6 ↔ adjMask m 1 6 = true; rw [h1_iff, adjMask_one m 6 (by decide)]; decide
    · change H.Adj 1 7 ↔ adjMask m 1 7 = true; rw [h1_iff, adjMask_one m 7 (by decide)]; decide
    · change H.Adj 2 3 ↔ adjMask m 2 3 = true; rw [adjMask_23]; exact ⟨fun h => False.elim (h23 h), fun h => Bool.noConfusion h⟩
    · change H.Adj 2 4 ↔ adjMask m 2 4 = true; rw [h24]; exact decide_eq_true_iff.symm
    · change H.Adj 2 5 ↔ adjMask m 2 5 = true; rw [h25]; exact decide_eq_true_iff.symm
    · change H.Adj 2 6 ↔ adjMask m 2 6 = true; rw [h26]; exact decide_eq_true_iff.symm
    · change H.Adj 2 7 ↔ adjMask m 2 7 = true; rw [h27]; exact decide_eq_true_iff.symm
    · change H.Adj 3 4 ↔ adjMask m 3 4 = true; rw [h34]; exact decide_eq_true_iff.symm
    · change H.Adj 3 5 ↔ adjMask m 3 5 = true; rw [h35]; exact decide_eq_true_iff.symm
    · change H.Adj 3 6 ↔ adjMask m 3 6 = true; rw [h36]; exact decide_eq_true_iff.symm
    · change H.Adj 3 7 ↔ adjMask m 3 7 = true; rw [h37]; exact decide_eq_true_iff.symm
    · change H.Adj 4 5 ↔ adjMask m 4 5 = true; rw [adjMask_45]; exact ⟨fun h => False.elim (h45 h), fun h => Bool.noConfusion h⟩
    · change H.Adj 4 6 ↔ adjMask m 4 6 = true; rw [h46]; exact decide_eq_true_iff.symm
    · change H.Adj 4 7 ↔ adjMask m 4 7 = true; rw [h47]; exact decide_eq_true_iff.symm
    · change H.Adj 5 6 ↔ adjMask m 5 6 = true; rw [h56]; exact decide_eq_true_iff.symm
    · change H.Adj 5 7 ↔ adjMask m 5 7 = true; rw [h57]; exact decide_eq_true_iff.symm
    · change H.Adj 6 7 ↔ adjMask m 6 7 = true; rw [h67]; exact decide_eq_true_iff.symm
  have hadj_eq : ∀ u v : Fin 8, H.Adj u v ↔ adjMask m u v = true := by
    intro u v
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact hadj_lt u v hlt
    · have huv : u = v := Fin.ext heq
      subst huv
      rw [adjMask_diag]
      exact ⟨fun h => False.elim (H.loopless.irrefl u h), fun h => Bool.noConfusion h⟩
    · rw [SimpleGraph.adj_comm, adjMask_symm]
      exact hadj_lt v u hgt
  exact fin8_colorable_of_adj H htri m hcub13 hadj_eq

private lemma colorable_of_card_eight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8) (hcub : IsCubic G)
    (htri : ¬ ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) :
    G.lineGraph.Colorable 3 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hne
  have hdeg0 : (G.neighborFinset v0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hcub v0]
  obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v0).card)
  have h01 : G.Adj v0 v1 := (G.mem_neighborFinset v0 v1).mp hv1
  have hdeg1 : (G.neighborFinset v1).card = 3 := by rw [G.card_neighborFinset_eq_degree, hcub v1]
  let S1 := (G.neighborFinset v0).erase v1
  let S2 := (G.neighborFinset v1).erase v0
  have hS1c : S1.card = 2 := by
    have h := Finset.card_erase_add_one hv1
    change S1.card + 1 = (G.neighborFinset v0).card at h
    omega
  have hv0_in : v0 ∈ G.neighborFinset v1 := (G.mem_neighborFinset v1 v0).mpr h01.symm
  have hS2c : S2.card = 2 := by
    have h := Finset.card_erase_add_one hv0_in
    change S2.card + 1 = (G.neighborFinset v1).card at h
    omega
  have hdisj12 : Disjoint (insert v0 (G.neighborFinset v0)) S2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwa : G.Adj v1 w := (G.mem_neighborFinset v1 w).mp (Finset.mem_of_mem_erase hw2)
    have hw_ne : w ≠ v0 := (Finset.mem_erase.mp hw2).1
    rcases Finset.mem_insert.mp hw1 with rfl | hwv
    · exact hw_ne rfl
    · exact htri ⟨v0, v1, w, h01, hwa, ((G.mem_neighborFinset v0 w).mp hwv).symm⟩
  let S6 := insert v0 (G.neighborFinset v0) ∪ S2
  have hS6c : S6.card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj12,
      Finset.card_insert_of_notMem (by simp), hdeg0, hS2c]
  let S3 := Finset.univ \ S6
  have hS3c : S3.card = 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S6)
    simp [Finset.card_univ, hcard, hS6c] at h1
    exact h1
  obtain ⟨v2, v3, _, hS1eq⟩ := Finset.card_eq_two.mp hS1c
  obtain ⟨v4, v5, _, hS2eq⟩ := Finset.card_eq_two.mp hS2c
  obtain ⟨v6, v7, _, hS3eq⟩ := Finset.card_eq_two.mp hS3c
  let g : Fin 8 → V
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
    | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7
  have hv2S1 : v2 ∈ S1 := by rw [hS1eq]; simp
  have hv3S1 : v3 ∈ S1 := by rw [hS1eq]; simp
  have hv4S2 : v4 ∈ S2 := by rw [hS2eq]; simp
  have hv5S2 : v5 ∈ S2 := by rw [hS2eq]; simp
  have hg_surj : Function.Surjective g := by
    intro w
    by_cases hw6 : w ∈ S6
    · rcases Finset.mem_union.mp hw6 with hw0 | hw2
      · rcases Finset.mem_insert.mp hw0 with rfl | hwn
        · exact ⟨0, rfl⟩
        · by_cases hw1 : w = v1
          · exact ⟨1, hw1.symm⟩
          · have hwS1 : w ∈ S1 := Finset.mem_erase.mpr ⟨hw1, hwn⟩
            rw [hS1eq] at hwS1
            rcases Finset.mem_insert.mp hwS1 with rfl | hw3
            · exact ⟨2, rfl⟩
            · exact ⟨3, (Finset.mem_singleton.mp hw3).symm⟩
      · rw [hS2eq] at hw2
        rcases Finset.mem_insert.mp hw2 with rfl | hw5
        · exact ⟨4, rfl⟩
        · exact ⟨5, (Finset.mem_singleton.mp hw5).symm⟩
    · have hwS3 : w ∈ S3 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw6⟩
      rw [hS3eq] at hwS3
      rcases Finset.mem_insert.mp hwS3 with rfl | hw7
      · exact ⟨6, rfl⟩
      · exact ⟨7, (Finset.mem_singleton.mp hw7).symm⟩
  let e : Fin 8 ≃ V :=
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, by simp [hcard]⟩)
  let H : SimpleGraph (Fin 8) := G.comap e
  have hHcub : IsCubic H := by
    intro i
    have hnb : (H.neighborFinset i).map e.toEmbedding = G.neighborFinset (e i) := by
      ext w
      simp [H, SimpleGraph.mem_neighborFinset]
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_map e.toEmbedding, hnb,
      G.card_neighborFinset_eq_degree, hcub (e i)]
  have hHtri : ¬ ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x := by
    rintro ⟨x, y, z, h1, h2, h3⟩
    exact htri ⟨e x, e y, e z, h1, h2, h3⟩
  have hHcol : H.lineGraph.Colorable 3 :=
    fin8_colorable H hHcub hHtri h01
      ((G.mem_neighborFinset v0 v2).mp (Finset.mem_of_mem_erase hv2S1))
      ((G.mem_neighborFinset v0 v3).mp (Finset.mem_of_mem_erase hv3S1))
      ((G.mem_neighborFinset v1 v4).mp (Finset.mem_of_mem_erase hv4S2))
      ((G.mem_neighborFinset v1 v5).mp (Finset.mem_of_mem_erase hv5S2))
  obtain ⟨c⟩ := hHcol
  refine ⟨⟨fun ed => c ⟨Sym2.map e.symm ed.1, ?_⟩, ?_⟩⟩
  · rcases ed with ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ x y =>
      simpa [H, SimpleGraph.mem_edgeSet] using hed
  · rintro ⟨e1, he1⟩ ⟨e2, he2⟩ hadj
    apply c.valid
    obtain ⟨hne, v, hv1, hv2⟩ := hadj
    refine ⟨?_, e.symm v, ?_, ?_⟩
    · intro heq
      apply hne
      apply Subtype.ext
      have h1 : Sym2.map e.symm e1 = Sym2.map e.symm e2 := congrArg Subtype.val heq
      have h2 := congrArg (Sym2.map e) h1
      simpa [Sym2.map_map] using h2
    · exact Sym2.mem_map.mpr ⟨v, hv1, rfl⟩
    · exact Sym2.mem_map.mpr ⟨v, hv2, rfl⟩

theorem proof :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro V _ _ G _ hle8 _ hcub _ hnoc htri
  have hge6 : 6 ≤ Fintype.card V := card_ge_six G hcub hnoc htri
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hcub v), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  have h68 : Fintype.card V = 6 ∨ Fintype.card V = 8 := by omega
  rcases h68 with h6 | h8
  · exact False.elim (hnoc (colorable_of_card_six G h6 hcub htri))
  · exact False.elim (hnoc (colorable_of_card_eight G h8 hcub htri))

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1.proof
