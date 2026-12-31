import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction 1 of `neural-code-max-closed-dimension-grows.R1.H1.R1.H2.R1.H2`

For `n = 5` and a missing singleton `{i} ∉ C` whose maximal extensions `F₀ = {M.erase i | Maximal (· ∈ C) M, i ∈ M}`
form an antichain of sets of size `2` or `3` with empty intersection, there are exactly **11**
`S₄`-orbits of `F₀`:
1.  `[{0,1}, {2,3}]` (disconnected, `χ = 2`) — eliminated here by `isPreconnected_closed_iff`.
2.  `[{0,1}, {0,2}, {1,2}]` (3-cycle, `χ = 0`) — eliminated here by `uncovered`.
3.  `[{0,1}, {0,2}, {1,3}]` (path `2-0-1-3`, `χ = 1`) — isolated as `H2`.
4.  `[{0,1}, {0,2}, {1,2,3}]` (`χ = 0`) — in `H1`.
5.  `[{0,1}, {0,2,3}, {1,2,3}]` (`χ = 0`) — in `H1`.
6.  `[{0,1}, {0,2}, {0,3}, {1,2}]` (`χ = 0`) — in `H1`.
7.  `[{0,1}, {0,2}, {1,3}, {2,3}]` (4-cycle, `χ = 0`) — eliminated here by Hahn–Banach + connectedness.
8.  `[{0,1}, {0,2}, {0,3}, {1,2,3}]` (`χ = -1`) — in `H1`.
9.  `[{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}]` (boundary of 3-simplex, `χ = 2`) — eliminated here by `uncovered`.
10. `[{0,1}, {0,2}, {0,3}, {1,2}, {1,3}]` (`χ = -1`) — in `H1`.
11. `[{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]` (`K₄`, `χ = -2`) — in `H1`.

This unconditionally reduces `R1.H1.R1.H2.R1.H2` to:
- `H1`: ruling out the 6 remaining non-contractible nerve orbits (`#4, #5, #6, #8, #10, #11`).
- `H2`: realizing `C` in dimension `< 6` for the single contractible path orbit (`#3`).
-/

namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1

open OMA.S_neural_code_max_closed_dimension_grows
open OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1
open Set

/-- `H1`: None of the 6 remaining non-contractible nerve orbits (`#4, #5, #6, #8, #10, #11`)
can occur as `F₀ = {M.erase i | Maximal (· ∈ C) M, i ∈ M}` for a closed-convex code on `Fin 5`
with `∅ ∈ C`, `univ ∉ C`, and `{i} ∉ C`. -/
def H1 : Prop :=
  open Classical in
  ∀ (n : ℕ), n = 5 → ∀ (C : Set (Finset (Fin n))), ∅ ∈ C →
    max n ((n - 1).choose ((n - 1) / 2)) < Nat.card C → Finset.univ ∉ C →
    ∀ (i : Fin n) (e : Fin 4 ≃ ↥(Finset.univ.erase i)),
      {i} ∉ C →
      (∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
        (∀ j, IsClosed (U j) ∧ Convex ℝ (U j)) →
        let F₀ : Finset (Finset (Fin 4)) :=
          Finset.univ.filter fun t => Maximal (· ∈ C) (insert i (t.image fun a => (e a).val))
        F₀ ∉ ({({{0, 1}, {0, 2}, {1, 2, 3}} : Finset (Finset (Fin 4))),
               {{0, 1}, {0, 2, 3}, {1, 2, 3}},
               {{0, 1}, {0, 2}, {0, 3}, {1, 2}},
               {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}},
               {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}},
               {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}} : Finset (Finset (Finset (Fin 4)))))

/-- `H2`: When `F₀` is the unique contractible path orbit `[{0, 1}, {0, 2}, {1, 3}]` (`χ = 1`),
the code admits a closed-convex realization in dimension `< 6`. -/
def H2 : Prop :=
  open Classical in
  ∀ (n : ℕ), n = 5 → ∀ (C : Set (Finset (Fin n))) (hc : ∅ ∈ C),
    max n ((n - 1).choose ((n - 1) / 2)) < Nat.card C → Finset.univ ∉ C →
    ∀ (i : Fin n) (e : Fin 4 ≃ ↥(Finset.univ.erase i)),
      {i} ∉ C →
      (Finset.univ.filter fun t : Finset (Fin 4) =>
        Maximal (· ∈ C) (insert i (t.image fun a => (e a).val))) =
        ({{0, 1}, {0, 2}, {1, 3}} : Finset (Finset (Fin 4))) →
      ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))), Codes C U →
      (∀ j, IsClosed (U j) ∧ Convex ℝ (U j)) →
      (∀ p : C → EuclideanSpace ℝ (Fin d), (∀ a : C, ∀ j, p a ∈ U j ↔ j ∈ a.val) →
        Submodule.span ℝ (Set.range (fun a : C => p a - p ⟨∅, hc⟩)) = ⊤) →
      ∃ k < max n ((n - 1).choose ((n - 1) / 2)), RealizableIn C k

section Classification

/-- Apply a permutation `σ : Equiv.Perm (Fin 4)` to a family of subsets of `Fin 4`. -/
private def mapFam (σ : Equiv.Perm (Fin 4)) (F : Finset (Finset (Fin 4))) :
    Finset (Finset (Fin 4)) :=
  F.image (fun t => t.image σ)

/-- Pull back a family of maximal codewords containing `i` to `Finset (Finset (Fin 4))`. -/
private noncomputable def pullMax {n : ℕ} (C : Set (Finset (Fin n))) (i : Fin n)
    (e : Fin 4 ≃ ↥(Finset.univ.erase i)) : Finset (Finset (Fin 4)) :=
  open Classical in
  Finset.univ.filter fun t => Maximal (· ∈ C) (insert i (t.image fun a => (e a).val))

private lemma pullMax_eq_mapFam {n : ℕ} (C : Set (Finset (Fin n))) (i : Fin n)
    (e : Fin 4 ≃ ↥(Finset.univ.erase i)) (σ : Equiv.Perm (Fin 4)) :
    pullMax C i (σ.symm.trans e) = mapFam σ (pullMax C i e) := by
  classical
  ext t
  simp only [pullMax, mapFam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    refine ⟨t.image σ.symm, ?_, ?_⟩
    · convert h using 2
      ext x
      simp only [Finset.mem_image, Equiv.trans_apply]
      constructor
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨c, hc, by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨σ.symm c, ⟨c, hc, rfl⟩, by simp⟩
    · ext a
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
        simpa using hc
      · intro ha
        exact ⟨σ.symm a, ⟨a, ha, rfl⟩, by simp⟩
  · rintro ⟨s, hs, rfl⟩
    convert hs using 2
    ext x
    simp only [Finset.mem_image, Equiv.trans_apply]
    constructor
    · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by simp⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨σ a, ⟨a, ha, rfl⟩, by simp⟩

/-- The finite classification of valid antichains on `Fin 4` (verified by kernel decision). -/
private def validFam (F : Finset (Finset (Fin 4))) : Prop :=
  (∀ t ∈ F, 2 ≤ t.card ∧ t.card ≤ 3) ∧
  (∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b) ∧
  (∀ j : Fin 4, ∃ t ∈ F, j ∉ t)

private def isOrbit (F : Finset (Finset (Fin 4))) (G : Finset (Finset (Fin 4))) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), mapFam σ F = G

private def orbitList : List (Finset (Finset (Fin 4))) :=
  [ {{0, 1}, {2, 3}},
    {{0, 1}, {0, 2}, {1, 2}},
    {{0, 1}, {0, 2}, {1, 3}},
    {{0, 1}, {0, 2}, {1, 2, 3}},
    {{0, 1}, {0, 2, 3}, {1, 2, 3}},
    {{0, 1}, {0, 2}, {0, 3}, {1, 2}},
    {{0, 1}, {0, 2}, {1, 3}, {2, 3}},
    {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}},
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}},
    {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}},
    {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} ]

/-- Every valid antichain on `Fin 4` of size-2 and size-3 sets with empty intersection lies in
one of the 11 explicit `S₄`-orbits. -/
private lemma classify_four_orbits (F : Finset (Finset (Fin 4))) (hF : validFam F) :
    ∃ G ∈ orbitList, ∃ σ : Equiv.Perm (Fin 4), mapFam σ F = G := by
  have hmem_map (σ : Equiv.Perm (Fin 4)) (t : Finset (Fin 4)) :
      t ∈ mapFam σ F ↔ t.image σ.symm ∈ F := by
    simp only [mapFam, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      convert hs using 1
      ext a; simp only [Finset.mem_image]; constructor
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩; simpa using hc
      · intro ha; exact ⟨σ a, ⟨a, ha, rfl⟩, by simp⟩
    · intro h
      refine ⟨t.image σ.symm, h, ?_⟩
      ext a; simp only [Finset.mem_image]; constructor
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩; simpa using hc
      · intro ha; exact ⟨σ.symm a, ⟨a, ha, rfl⟩, by simp⟩
  have hsz_t (σ : Equiv.Perm (Fin 4)) (t : Finset (Fin 4)) :
      (t.image σ).card = t.card := Finset.card_image_of_injective _ σ.injective
  have hvalid_map (σ : Equiv.Perm (Fin 4)) : validFam (mapFam σ F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [hmem_map] at ht
      simpa [hsz_t] using hF.1 _ ht
    · intro a ha b hb hab
      rw [hmem_map] at ha hb
      have heq := hF.2.1 _ ha _ hb (Finset.image_subset_image hab)
      have := congrArg (fun s => s.image σ) heq
      ext x
      have hx : σ.symm x ∈ a.image σ.symm ↔ σ.symm x ∈ b.image σ.symm := by rw [heq]
      simpa using hx
    · intro j
      obtain ⟨t, ht, hjt⟩ := hF.2.2 (σ.symm j)
      refine ⟨t.image σ, Finset.mem_image_of_mem _ ht, ?_⟩
      simp only [Finset.mem_image]; rintro ⟨a, ha, rfl⟩
      exact hjt (by simpa using ha)
  have htrans (G : Finset (Finset (Fin 4))) (hG : G ∈ orbitList)
      (σ : Equiv.Perm (Fin 4)) (heq : mapFam σ F = G) :
      ∃ G' ∈ orbitList, ∃ τ : Equiv.Perm (Fin 4), mapFam τ F = G' := ⟨G, hG, σ, heq⟩
  -- Helper: any subset of `Fin 4` of size 3 is `univ.erase x`.
  have htriple_eq (t : Finset (Fin 4)) (ht : t.card = 3) :
      ∃ x : Fin 4, t = Finset.univ.erase x := by
    have hc : tᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, ht]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    refine ⟨x, ?_⟩
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have : a ∈ tᶜ ↔ a = x := by rw [hx, Finset.mem_singleton]
    rw [Finset.mem_compl] at this
    tauto
  -- Helper: every `t ∈ F` is either a pair or a triple.
  let T := F.filter (fun t => t.card = 3)
  let P := F.filter (fun t => t.card = 2)
  have hTP : ∀ t, t ∈ F ↔ t ∈ T ∨ t ∈ P := by
    intro t
    simp only [T, P, Finset.mem_filter]
    constructor
    · intro ht
      have ⟨h2, h3⟩ := hF.1 t ht
      rcases (show t.card = 2 ∨ t.card = 3 by omega) with h | h
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl ⟨ht, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hno_sub (p : Finset (Fin 4)) (hp : p ∈ P) (t : Finset (Fin 4)) (ht : t ∈ T) :
      ¬ p ⊆ t := by
    intro hsub
    have heq := hF.2.1 p (Finset.mem_filter.mp hp).1 t (Finset.mem_filter.mp ht).1 hsub
    have h2 := (Finset.mem_filter.mp hp).2
    have h3 := (Finset.mem_filter.mp ht).2
    rw [heq] at h2; omega
  have hT_le : T.card ≤ 4 := by
    have hsub : T ⊆ Finset.univ.filter (fun t : Finset (Fin 4) => t.card = 3) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  have hP_le : P.card ≤ 6 := by
    have hsub : P ⊆ Finset.univ.filter (fun t : Finset (Fin 4) => t.card = 2) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    exact (Finset.card_le_card hsub).trans (by decide)
  -- Express missing elements of triples in `T`.
  let M : Finset (Fin 4) := Finset.univ.filter fun x => Finset.univ.erase x ∈ T
  have hM_card : M.card = T.card := by
    apply Finset.card_bij (fun x _ => Finset.univ.erase x)
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      by_contra hne
      have : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← hxy] at this; exact Finset.notMem_erase x _ this
    · intro t ht
      obtain ⟨x, rfl⟩ := htriple_eq t (Finset.mem_filter.mp ht).2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
  -- Split by `T.card ∈ {0, 1, 2, 3, 4}`.
  have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
  rcases hcases with hT0 | hT1 | hT2 | hT3 | hT4
  · -- T = ∅: pure graph classification of `P` on `Fin 4` (2 ≤ |P| ≤ 6, no universal vertex).
    have hT_empty : T = ∅ := Finset.card_eq_zero.mp hT0
    have hFP : F = P := by ext t; rw [hTP, hT_empty]; simp
    have hP_valid : (∀ t ∈ P, t.card = 2) ∧ (∀ j : Fin 4, ∃ t ∈ P, j ∉ t) :=
      ⟨fun t ht => (Finset.mem_filter.mp ht).2, fun j => by rw [← hFP]; exact hF.2.2 j⟩
    -- Map `P` into the finite set of valid 6-bit edge sets (only 64 total, instant `decide`).
    let edges : Finset (Finset (Fin 4)) := Finset.univ.filter fun t => t.card = 2
    have hPe : P ⊆ edges := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    have hP_graph : ∀ A ∈ edges.powerset,
        (∀ j : Fin 4, ∃ t ∈ A, j ∉ t) →
        (∃ a ∈ A, ∃ b ∈ A, a ≠ b) ∨ True →
        A.card = 0 ∨ A.card = 1 ∨
        ∃ G ∈ orbitList, ∃ σ : Equiv.Perm (Fin 4), mapFam σ A = G := by
      decide +kernel
    have hP_ge2 : 2 ≤ P.card := by
      by_contra! hsmall
      have h01 : P.card = 0 ∨ P.card = 1 := by omega
      rcases h01 with h0 | h1
      · obtain ⟨t, ht, _⟩ := hP_valid.2 0
        have : P.Nonempty := ⟨t, ht⟩
        exact (Finset.card_pos.mpr this).ne' h0
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
        have hpos : 0 < t.card := by rw [hP_valid.1 t (by simp [ht])]; decide
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        obtain ⟨s, hs, hjs⟩ := hP_valid.2 j
        rw [ht, Finset.mem_singleton] at hs
        exact hjs (hs ▸ hj)
    rcases hP_graph P (Finset.mem_powerset.mpr hPe) hP_valid.2 (Or.inr trivial) with h0 | h1 | ⟨G, hG, σ, hσ⟩
    · omega
    · omega
    · exact ⟨G, hG, σ, by rw [hFP, hσ]⟩
  · -- T.card = 1: send the unique missing element `x` to `0`.
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hM_card.trans hT1)
    let σ : Equiv.Perm (Fin 4) := Equiv.swap x 0
    have hT' : (mapFam σ F).filter (fun t => t.card = 3) = {{1, 2, 3}} := by
      ext t
      simp only [Finset.mem_filter, hmem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨htF, ht3⟩
        obtain ⟨y, hy⟩ := htriple_eq (t.image σ.symm) (by simpa [hsz_t] using ht3)
        have hyM : y ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hy ▸ htF, by rw [← hy, hsz_t]; exact ht3⟩⟩
        rw [hx, Finset.mem_singleton] at hyM
        subst hyM
        ext a
        have : σ.symm a ∈ t.image σ.symm ↔ σ.symm a ∈ Finset.univ.erase y := by rw [hy]
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at this
        have hswap : σ.symm a = y ↔ a = 0 := by
          fin_cases y <;> fin_cases a <;> decide
        have hl : (∃ b ∈ t, σ.symm b = σ.symm a) ↔ a ∈ t := by
          constructor
          · rintro ⟨b, hb, hbe⟩; exact (σ.symm.injective hbe) ▸ hb
          · intro ha; exact ⟨a, ha, rfl⟩
        have hmem_iff : a ∈ t ↔ a ≠ 0 := by
          rw [← hl, this, not_iff_not, hswap]
        rw [hmem_iff]
        fin_cases a <;> decide
      · rintro rfl
        have hmem : Finset.univ.erase x ∈ T := by
          have : x ∈ M := by rw [hx]; simp
          exact (Finset.mem_filter.mp this).2
        refine ⟨?_, by decide⟩
        convert (Finset.mem_filter.mp hmem).1 using 1
        ext a; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨b, hb, rfl⟩
          have hb0 : b ≠ 0 := by fin_cases b <;> simp_all
          intro h
          have := congrArg σ h
          simp [σ] at this
          exact hb0 this
        · intro ha
          refine ⟨σ a, ?_, by simp⟩
          have : σ a ≠ 0 := fun h => ha (σ.injective (by simpa [σ] using h))
          have hmem3 : ∀ z : Fin 4, z ≠ 0 → z ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
          exact hmem3 (σ a) this
    let F' := mapFam σ F
    have hF'v : validFam F' := hvalid_map σ
    have hT'mem : ({1, 2, 3} : Finset (Fin 4)) ∈ F' :=
      (Finset.mem_filter.mp (show ({1, 2, 3} : Finset (Fin 4)) ∈ F'.filter (·.card = 3) by rw [hT']; simp)).1
    let P' := F'.filter (fun t => t.card = 2)
    have hP'_sub : P' ⊆ ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))) := by
      intro p hp
      have hpF := (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hnot : ¬ p ⊆ {1, 2, 3} := fun hsub => by
        have := hF'v.2.1 p hpF {1, 2, 3} hT'mem hsub
        have h3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
        rw [this, h3] at hp2; omega
      have h0p : (0 : Fin 4) ∈ p := by
        by_contra h0
        apply hnot; intro a ha; fin_cases a <;> simp_all
      have : (p.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0p, hp2]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp this
      have hpeq : p = {0, y} := by
        ext a; by_cases ha : a = 0
        · simp [ha, h0p]
        · simp only [Finset.mem_insert, ha, false_or, Finset.mem_singleton]
          have : a ∈ p.erase 0 ↔ a = y := by rw [hy, Finset.mem_singleton]
          simpa [ha] using this
      have hy0 : y ≠ 0 := fun e => Finset.notMem_erase 0 p (by rw [hy, e]; simp)
      rw [hpeq]; fin_cases y <;> simp_all
    have hP'_ge2 : 2 ≤ P'.card := by
      by_contra! hsmall
      rcases (show P'.card = 0 ∨ P'.card = 1 by omega) with h0 | h1
      · obtain ⟨t, ht, h1t⟩ := hF'v.2.2 1
        have := hF'v.1 t ht
        rcases (show t.card = 2 ∨ t.card = 3 by omega) with h2 | h3
        · have : t ∈ P' := Finset.mem_filter.mpr ⟨ht, h2⟩
          rw [Finset.card_eq_zero.mp h0] at this; exact absurd this (Finset.notMem_empty _)
        · have : t ∈ F'.filter (·.card = 3) := Finset.mem_filter.mpr ⟨ht, h3⟩
          rw [hT', Finset.mem_singleton] at this; subst this; exact h1t (by simp)
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        have hp' : p ∈ ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))) :=
          hP'_sub (by rw [hp]; simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
        -- The element of `{1,2,3}` in `p` is in ALL elements of `F'`.
        have hbad (y : Fin 4) (hy : y ∈ p) (hy' : y ∈ ({1, 2, 3} : Finset (Fin 4))) : False := by
          obtain ⟨t, ht, hyt⟩ := hF'v.2.2 y
          have := hF'v.1 t ht
          rcases (show t.card = 2 ∨ t.card = 3 by omega) with h2 | h3
          · have : t ∈ P' := Finset.mem_filter.mpr ⟨ht, h2⟩
            rw [hp, Finset.mem_singleton] at this; subst this; exact hyt hy
          · have : t ∈ F'.filter (·.card = 3) := Finset.mem_filter.mpr ⟨ht, h3⟩
            rw [hT', Finset.mem_singleton] at this; subst this; exact hyt hy'
        rcases hp' with rfl | rfl | rfl
        · exact hbad 1 (by simp) (by simp)
        · exact hbad 2 (by simp) (by simp)
        · exact hbad 3 (by simp) (by simp)
    have hP'_all : ∀ A ∈ ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 4))).powerset,
        2 ≤ A.card →
        ∃ G ∈ orbitList, ∃ τ : Equiv.Perm (Fin 4), mapFam τ (insert {1, 2, 3} A) = G := by
      intro A hA hAc
      have hAsub : A ⊆ {{0, 1}, {0, 2}, {0, 3}} := Finset.mem_powerset.mp hA
      have h3le : A.card ≤ 3 := (Finset.card_le_card hAsub).trans (by decide)
      rcases (show A.card = 2 ∨ A.card = 3 by omega) with h2 | h3
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        have hu : u = {0, 1} ∨ u = {0, 2} ∨ u = {0, 3} := by simpa using hAsub (by simp)
        have hv : v = {0, 1} ∨ v = {0, 2} ∨ v = {0, 3} := by simpa using hAsub (by simp)
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact ⟨{{0, 1}, {0, 2}, {1, 2, 3}}, by simp [orbitList], 1, by decide⟩
        · exact ⟨{{0, 1}, {0, 2}, {1, 2, 3}}, by simp [orbitList], Equiv.swap 2 3, by decide⟩
        · exact ⟨{{0, 1}, {0, 2}, {1, 2, 3}}, by simp [orbitList], 1, by decide⟩
        · exact (huv rfl).elim
        · exact ⟨{{0, 1}, {0, 2}, {1, 2, 3}}, by simp [orbitList], Equiv.swap 1 3, by decide⟩
        · exact ⟨{{0, 1}, {0, 2}, {1, 2, 3}}, by simp [orbitList], Equiv.swap 2 3, by decide⟩
        · exact ⟨{{0, 1}, {0, 2}, {1, 2, 3}}, by simp [orbitList], Equiv.swap 1 3, by decide⟩
        · exact (huv rfl).elim
      · have hAeq : A = {{0, 1}, {0, 2}, {0, 3}} :=
          Finset.eq_of_subset_of_card_le hAsub (by rw [h3]; decide)
        rw [hAeq]
        exact ⟨{{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}}, by simp [orbitList], 1, by decide⟩
    obtain ⟨G, hG, τ, hτ⟩ := hP'_all P' (Finset.mem_powerset.mpr hP'_sub) hP'_ge2
    have hF'_eq : F' = insert {1, 2, 3} P' := by
      ext t; simp only [Finset.mem_insert, P', Finset.mem_filter]
      constructor
      · intro ht; have := hF'v.1 t ht
        rcases (show t.card = 2 ∨ t.card = 3 by omega) with h2 | h3
        · exact Or.inr ⟨ht, h2⟩
        · have : t ∈ F'.filter (·.card = 3) := Finset.mem_filter.mpr ⟨ht, h3⟩
          rw [hT', Finset.mem_singleton] at this; exact Or.inl this
      · rintro (rfl | ⟨ht, _⟩) <;> assumption
    refine ⟨G, hG, σ.trans τ, ?_⟩
    have hcomp : mapFam (σ.trans τ) F = mapFam τ (mapFam σ F) := by
      ext t; simp only [mapFam, Finset.mem_image]; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s.image σ, ⟨s, hs, rfl⟩, by ext a; simp⟩
      · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by ext a; simp⟩
    rw [hcomp, show mapFam σ F = F' from rfl, hF'_eq, hτ]
  · -- T.card = 2: send the two missing elements to `0` and `1` => orbit `#5`.
    have hM2 : M.card = 2 := hM_card.trans hT2
    obtain ⟨x, y, hxy, hMeq⟩ := Finset.card_eq_two.mp hM2
    have hT_eq : T = {Finset.univ.erase x, Finset.univ.erase y} := by
      ext t; constructor
      · intro ht
        obtain ⟨z, rfl⟩ := htriple_eq t (Finset.mem_filter.mp ht).2
        have : z ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        rw [hMeq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · intro ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (Finset.mem_filter.mp (show x ∈ M by rw [hMeq]; simp)).2
        · exact (Finset.mem_filter.mp (show y ∈ M by rw [hMeq]; simp)).2
    have hP_eq : P = {{x, y}} := by
      have hsub : P ⊆ {{x, y}} := by
        intro p hp
        have hp2 := (Finset.mem_filter.mp hp).2
        have h1 : ¬ p ⊆ Finset.univ.erase x := fun hs => hno_sub p hp _ (by rw [hT_eq]; simp) hs
        have h2' : ¬ p ⊆ Finset.univ.erase y := fun hs => hno_sub p hp _ (by rw [hT_eq]; simp) hs
        have hxp : x ∈ p := by
          by_contra h; exact h1 fun a ha => Finset.mem_erase.mpr ⟨fun e => h (e ▸ ha), Finset.mem_univ _⟩
        have hyp : y ∈ p := by
          by_contra h; exact h2' fun a ha => Finset.mem_erase.mpr ⟨fun e => h (e ▸ ha), Finset.mem_univ _⟩
        have hpair : ({x, y} : Finset (Fin 4)) ⊆ p := Finset.insert_subset hxp (Finset.singleton_subset_iff.mpr hyp)
        have heq := Finset.eq_of_subset_of_card_le hpair (by rw [hp2, Finset.card_pair hxy])
        simp [heq.symm]
      have hne : P.Nonempty := by
        have hMc : Mᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hM2]
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < Mᶜ.card)
        have hzM : z ∉ M := Finset.mem_compl.mp hz
        obtain ⟨t, ht, hzt⟩ := hF.2.2 z
        have := hF.1 t ht
        rcases (show t.card = 2 ∨ t.card = 3 by omega) with h2 | h3
        · exact ⟨t, Finset.mem_filter.mpr ⟨ht, h2⟩⟩
        · obtain ⟨w, rfl⟩ := htriple_eq t h3
          have hwM : w ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, h3⟩⟩
          exact (hzt (Finset.mem_erase.mpr ⟨fun e => hzM (e ▸ hwM), Finset.mem_univ _⟩)).elim
      obtain ⟨p, hp⟩ := hne
      have hp' := hsub hp
      simp only [Finset.mem_singleton] at hp'
      subst hp'
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp)
    have hF_eq : F = {{x, y}, Finset.univ.erase x, Finset.univ.erase y} := by
      ext t; rw [hTP, hT_eq, hP_eq]; simp [or_comm]
    -- Send `x ↦ 0`, `y ↦ 1`.
    let σ1 : Equiv.Perm (Fin 4) := Equiv.swap x 0
    let σ2 : Equiv.Perm (Fin 4) := Equiv.swap (σ1 y) 1
    let σ : Equiv.Perm (Fin 4) := σ1.trans σ2
    have hσx : σ x = 0 := by
      have hne : σ1 y ≠ 0 := by
        intro e
        exact hxy.symm (σ1.injective (by simpa [σ1] using e))
      change Equiv.swap (σ1 y) 1 (σ1 x) = 0
      have hx0 : σ1 x = 0 := by simp [σ1]
      rw [hx0, Equiv.swap_apply_of_ne_of_ne hne.symm (by decide)]
    have hσy : σ y = 1 := by simp [σ, σ2]
    refine ⟨{{0, 1}, {0, 2, 3}, {1, 2, 3}}, by simp [orbitList], σ, ?_⟩
    rw [hF_eq]
    have hmap_pair : ({x, y} : Finset (Fin 4)).image σ = {0, 1} := by
      ext a; simp [hσx, hσy]
    have hmap_ex : (Finset.univ.erase x).image σ = {1, 2, 3} := by
      ext a; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hne0 : σ b ≠ 0 := by rw [← hσx]; exact fun e => hb (σ.injective e)
        have hmem3 : ∀ z : Fin 4, z ≠ 0 → z ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
        exact hmem3 (σ b) hne0
      · intro ha
        refine ⟨σ.symm a, fun e => ?_, by simp⟩
        have := congrArg σ e; rw [hσx, Equiv.apply_symm_apply] at this
        rw [this] at ha; simp at ha
    have hmap_ey : (Finset.univ.erase y).image σ = {0, 2, 3} := by
      ext a; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hne1 : σ b ≠ 1 := by rw [← hσy]; exact fun e => hb (σ.injective e)
        have hmem3 : ∀ z : Fin 4, z ≠ 1 → z ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
        exact hmem3 (σ b) hne1
      · intro ha
        refine ⟨σ.symm a, fun e => ?_, by simp⟩
        have := congrArg σ e; rw [hσy, Equiv.apply_symm_apply] at this
        rw [this] at ha; simp at ha
    simp only [mapFam, Finset.image_insert, Finset.image_singleton, hmap_pair, hmap_ex, hmap_ey]
    ext t; simp [or_comm]
  · -- T.card = 3: the unique element `w ∉ M` lies in ALL elements of `F`!
    have hMc : Mᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hM_card, hT3]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hMc
    obtain ⟨t, ht, hwt⟩ := hF.2.2 w
    have := hF.1 t ht
    rcases (show t.card = 2 ∨ t.card = 3 by omega) with h2 | h3
    · have : ∀ x ∈ M, ¬ t ⊆ Finset.univ.erase x := fun x hx hs =>
        hno_sub t (Finset.mem_filter.mpr ⟨ht, h2⟩) _ (Finset.mem_filter.mp hx).2 hs
      have hMsub : M ⊆ t := fun x hx => by
        by_contra hxt; exact this x hx fun a ha => Finset.mem_erase.mpr ⟨fun e => hxt (e ▸ ha), Finset.mem_univ _⟩
      have := Finset.card_le_card hMsub; rw [hM_card, hT3, h2] at this; omega
    · obtain ⟨x, rfl⟩ := htriple_eq t h3
      have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, h3⟩⟩
      have hxw : x ≠ w := fun e => by
        have : w ∈ Mᶜ := by rw [hw]; simp
        exact (Finset.mem_compl.mp this) (e ▸ hxM)
      exact (hwt (Finset.mem_erase.mpr ⟨hxw.symm, Finset.mem_univ _⟩)).elim
  · -- T.card = 4: `F` is orbit `#9`.
    have hM_univ : M = Finset.univ := Finset.eq_univ_of_card M (by rw [hM_card, hT4, Fintype.card_fin])
    have hF_eq : F = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
      ext t
      constructor
      · intro ht
        have := hF.1 t ht
        rcases (show t.card = 2 ∨ t.card = 3 by omega) with h2 | h3
        · obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ t := by
            by_contra! hall; have := Finset.eq_univ_of_forall hall; rw [this] at h2; norm_num at h2
          have hmemT : Finset.univ.erase x ∈ T :=
            (Finset.mem_filter.mp (show x ∈ M by rw [hM_univ]; simp)).2
          exact (hno_sub t (Finset.mem_filter.mpr ⟨ht, h2⟩) _ hmemT
            (fun a ha => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ ha), Finset.mem_univ _⟩)).elim
        · obtain ⟨x, rfl⟩ := htriple_eq t h3
          fin_cases x <;> decide
      · intro ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        have hm (x : Fin 4) : Finset.univ.erase x ∈ F :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (show x ∈ M by rw [hM_univ]; simp)).2).1
        rcases ht with rfl | rfl | rfl | rfl
        · convert hm 3 using 1; decide
        · convert hm 2 using 1; decide
        · convert hm 1 using 1; decide
        · convert hm 0 using 1; decide
    exact ⟨{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}, by simp [orbitList], 1, by
      rw [hF_eq]; decide⟩

end Classification

section Eliminations

private lemma lift_mem {n d : ℕ} {C : Set (Finset (Fin n))} {i : Fin n}
    {e : Fin 4 ≃ ↥(Finset.univ.erase i)} {x : EuclideanSpace ℝ (Fin d)}
    {U : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hU : Codes C U)
    (hxi : x ∈ U i) :
    ∃ t ∈ pullMax C i e, ∀ a : Fin 4, x ∈ U (e a).val → a ∈ t := by
  classical
  obtain ⟨s, hs⟩ := pattern U x
  have hsC : s ∈ C := (hU s).mpr ⟨x, hs⟩
  obtain ⟨M, hsm, hM⟩ := (Set.toFinite C).exists_le_maximal hsC
  have hiM : i ∈ M := hsm ((hs i).mp hxi)
  let t : Finset (Fin 4) := Finset.univ.filter fun a => (e a).val ∈ M
  have hMeq : insert i (t.image fun a => (e a).val) = M := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_image, t, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact hiM
      · exact ha
    · intro hj
      by_cases hji : j = i
      · exact Or.inl hji
      · refine Or.inr ⟨e.symm ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩, ?_, ?_⟩
        · simpa using hj
        · simp
  refine ⟨t, ?_, fun a ha => ?_⟩
  · simp only [pullMax, Finset.mem_filter, Finset.mem_univ, true_and, hMeq]
    exact hM
  · simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsm ((hs (e a).val).mp ha)

private lemma mem_code_of_pull {n : ℕ} {C : Set (Finset (Fin n))} {i : Fin n}
    {e : Fin 4 ≃ ↥(Finset.univ.erase i)} {t : Finset (Fin 4)}
    (ht : t ∈ pullMax C i e) :
    insert i (t.image fun a => (e a).val) ∈ C := by
  classical
  exact ((Finset.mem_filter.mp ht).2).1

/-- Orbit `#1`: `[{0, 1}, {2, 3}]` contradicts connectedness of `U i`. -/
private lemma elim_orbit1 {n d : ℕ} {C : Set (Finset (Fin n))} {i : Fin n} (hmiss : {i} ∉ C)
    {e : Fin 4 ≃ ↥(Finset.univ.erase i)} {U : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hU : Codes C U) (hg : ∀ j, IsClosed (U j) ∧ Convex ℝ (U j))
    (hF : pullMax C i e = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4)))) : False := by
  have h1 : ({0, 1} : Finset (Fin 4)) ∈ pullMax C i e := by rw [hF]; simp
  have h2 : ({2, 3} : Finset (Fin 4)) ∈ pullMax C i e := by rw [hF]; simp
  obtain ⟨p1, hp1⟩ := (hU _).mp (mem_code_of_pull h1)
  obtain ⟨p2, hp2⟩ := (hU _).mp (mem_code_of_pull h2)
  let A : Set (EuclideanSpace ℝ (Fin d)) := U (e 0).val ∪ U (e 1).val
  let B : Set (EuclideanSpace ℝ (Fin d)) := U (e 2).val ∪ U (e 3).val
  have hcov : U i ⊆ A ∪ B := by
    intro x hxi
    obtain ⟨t, ht, hsub⟩ := lift_mem (e := e) hU hxi
    rw [hF] at ht
    have : t = {0, 1} ∨ t = {2, 3} := by simpa using ht
    rcases this with rfl | rfl
    · by_contra bad
      have hbad : x ∉ U (e 0).val ∧ x ∉ U (e 1).val := by
        constructor <;> intro hh <;> exact bad (by simp [A, B, hh])
      have hne : ∀ j, x ∈ U j ↔ j ∈ ({i} : Finset (Fin n)) := fun j => by
        constructor
        · intro hxj
          by_cases hji : j = i
          · simp [hji]
          · let a := e.symm ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
            have hxj' : x ∈ U (e a).val := by simpa [a] using hxj
            have ha := hsub a hxj'
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ha0 | ha1
            · rw [ha0] at hxj'; exact (hbad.1 hxj').elim
            · rw [ha1] at hxj'; exact (hbad.2 hxj').elim
        · intro hj; simp only [Finset.mem_singleton] at hj; rwa [hj]
      exact hmiss ((hU _).mpr ⟨x, hne⟩)
    · by_contra bad
      have hbad : x ∉ U (e 2).val ∧ x ∉ U (e 3).val := by
        constructor <;> intro hh <;> exact bad (by simp [A, B, hh])
      have hne : ∀ j, x ∈ U j ↔ j ∈ ({i} : Finset (Fin n)) := fun j => by
        constructor
        · intro hxj
          by_cases hji : j = i
          · simp [hji]
          · let a := e.symm ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
            have hxj' : x ∈ U (e a).val := by simpa [a] using hxj
            have ha := hsub a hxj'
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with ha2 | ha3
            · rw [ha2] at hxj'; exact (hbad.1 hxj').elim
            · rw [ha3] at hxj'; exact (hbad.2 hxj').elim
        · intro hj; simp only [Finset.mem_singleton] at hj; rwa [hj]
      exact hmiss ((hU _).mpr ⟨x, hne⟩)
  have hp1_mem : p1 ∈ U i ∩ A := ⟨(hp1 i).mpr (by simp), Or.inl ((hp1 (e 0).val).mpr (by simp))⟩
  have hp2_mem : p2 ∈ U i ∩ B := ⟨(hp2 i).mpr (by simp), Or.inl ((hp2 (e 2).val).mpr (by simp))⟩
  obtain ⟨z, hzi, hzA, hzB⟩ := isPreconnected_closed_iff.mp (hg i).2.isPreconnected A B
    ((hg (e 0).val).1.union (hg (e 1).val).1) ((hg (e 2).val).1.union (hg (e 3).val).1)
    hcov ⟨p1, hp1_mem⟩ ⟨p2, hp2_mem⟩
  obtain ⟨t, ht, hsub⟩ := lift_mem (e := e) hU hzi
  rw [hF] at ht
  have : t = {0, 1} ∨ t = {2, 3} := by simpa using ht
  rcases this with rfl | rfl
  · rcases hzB with h2' | h3'
    · have := hsub 2 h2'; simp at this
    · have := hsub 3 h3'; simp at this
  · rcases hzA with h0' | h1'
    · have := hsub 0 h0'; simp at this
    · have := hsub 1 h1'; simp at this

/-- Orbit `#2`: `[{0, 1}, {0, 2}, {1, 2}]` contradicts `uncovered` on `S = {0, 1, 2}`. -/
private lemma elim_orbit2 {n d : ℕ} {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    {i : Fin n} (hmiss : {i} ∉ C)
    {e : Fin 4 ≃ ↥(Finset.univ.erase i)} (h : RealizableIn C d)
    (hF : pullMax C i e = ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4)))) : False := by
  obtain ⟨U, hU, hg⟩ := compactModel he h
  let S : Finset (Fin n) := {(e 0).val, (e 1).val, (e 2).val}
  have hmem (t : Finset (Fin 4)) (ht : t ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4)))) :
      insert i (t.image fun a => (e a).val) ∈ C :=
    mem_code_of_pull (by rwa [hF])
  have hit : ∀ j ∈ S, ∃ x ∈ U i, ∀ l ∈ S, l ≠ j → x ∈ U l := by
    intro j hj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · obtain ⟨x, hx⟩ := (hU _).mp (hmem {1, 2} (by simp))
      exact ⟨x, (hx i).mpr (by simp), fun l hl hne => (hx l).mpr (by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> simp_all)⟩
    · obtain ⟨x, hx⟩ := (hU _).mp (hmem {0, 2} (by simp))
      exact ⟨x, (hx i).mpr (by simp), fun l hl hne => (hx l).mpr (by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> simp_all)⟩
    · obtain ⟨x, hx⟩ := (hU _).mp (hmem {0, 1} (by simp))
      exact ⟨x, (hx i).mpr (by simp), fun l hl hne => (hx l).mpr (by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> simp_all)⟩
  have bad : ∀ x ∈ U i, (∀ j ∈ S, x ∈ U j) → False := by
    intro x hxi hall
    obtain ⟨t, ht, hsub⟩ := lift_mem (e := e) hU hxi
    rw [hF] at ht
    have h0 := hsub 0 (hall (e 0).val (by simp [S]))
    have h1 := hsub 1 (hall (e 1).val (by simp [S]))
    have h2 := hsub 2 (hall (e 2).val (by simp [S]))
    have : t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2} := by simpa using ht
    rcases this with rfl | rfl | rfl <;> simp_all
  obtain ⟨x, hxi, hout⟩ := uncovered U (fun j => ⟨(hg j).1.isClosed, (hg j).2⟩) S
    ⟨(e 0).val, by simp [S]⟩ (U i) (hg i).1 (hg i).2 hit bad
  apply hmiss
  refine (hU _).mpr ⟨x, fun j => ?_⟩
  constructor
  · intro hxj
    by_cases hji : j = i
    · simp [hji]
    · obtain ⟨t, ht, hsub⟩ := lift_mem hU hxi
      rw [hF] at ht
      let a := e.symm ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
      have ha : a ∈ t := hsub a (by simpa [a] using hxj)
      have hts : t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2} := by simpa using ht
      have hjs : j ∈ S := by
        have heq : (e a).val = j := by simp [a]
        rw [← heq]
        rcases hts with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at ha <;>
          rcases ha with ha | ha <;> rw [ha] <;> simp [S]
      exact (hout j hjs hxj).elim
  · intro hj; simp only [Finset.mem_singleton] at hj; rwa [hj]

/-- Orbit `#9`: `[{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]` contradicts `uncovered` on
`S = univ.erase i`. -/
private lemma elim_orbit9 {n d : ℕ} {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    (nf : Finset.univ ∉ C) {i : Fin n} (hmiss : {i} ∉ C)
    {e : Fin 4 ≃ ↥(Finset.univ.erase i)} (h : RealizableIn C d)
    (hF : pullMax C i e = ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4)))) :
    False := by
  obtain ⟨U, hU, hg⟩ := compactModel he h
  let S : Finset (Fin n) := Finset.univ.erase i
  have hmem (t : Finset (Fin 4))
      (ht : t ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4)))) :
      insert i (t.image fun a => (e a).val) ∈ C :=
    mem_code_of_pull (by rwa [hF])
  have hit : ∀ j ∈ S, ∃ x ∈ U i, ∀ l ∈ S, l ≠ j → x ∈ U l := by
    intro j hj
    let a := e.symm ⟨j, hj⟩
    let t : Finset (Fin 4) := Finset.univ.erase a
    have ht : t ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
      have : ∀ x : Fin 4, Finset.univ.erase x ∈
          ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by decide
      exact this a
    obtain ⟨x, hx⟩ := (hU _).mp (hmem t ht)
    refine ⟨x, (hx i).mpr (by simp), fun l hl hne => (hx l).mpr ?_⟩
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e.symm ⟨l, hl⟩, ?_, by simp⟩)
    refine Finset.mem_erase.mpr ⟨fun eq => hne ?_, Finset.mem_univ _⟩
    have := congrArg (fun z => (e z).val) eq
    simpa [a] using this
  have bad : ∀ x ∈ U i, (∀ j ∈ S, x ∈ U j) → False := by
    intro x hxi hall
    apply nf
    refine (hU _).mpr ⟨x, fun j => iff_of_true ?_ (Finset.mem_univ j)⟩
    by_cases hji : j = i
    · rwa [hji]
    · exact hall j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  obtain ⟨x, hxi, hout⟩ := uncovered U (fun j => ⟨(hg j).1.isClosed, (hg j).2⟩) S
    ⟨(e 0).val, (e 0).property⟩ (U i) (hg i).1 (hg i).2 hit bad
  apply hmiss
  refine (hU _).mpr ⟨x, fun j => ?_⟩
  constructor
  · intro hxj
    by_cases hji : j = i
    · simp [hji]
    · exact (hout j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hxj).elim
  · intro hj; simp only [Finset.mem_singleton] at hj; rwa [hj]

/-- Orbit `#7`: 4-cycle `[{0, 1}, {0, 2}, {1, 3}, {2, 3}]` contradicts Hahn–Banach separation
of `U i ∩ U (e 0)` and `U i ∩ U (e 3)` plus connectedness of the separating slice. -/
private lemma elim_orbit7 {n d : ℕ} {C : Set (Finset (Fin n))} (he : ∅ ∈ C)
    {i : Fin n} (hmiss : {i} ∉ C)
    {e : Fin 4 ≃ ↥(Finset.univ.erase i)} (h : RealizableIn C d)
    (hF : pullMax C i e = ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4)))) :
    False := by
  obtain ⟨U, hU, hg⟩ := compactModel he h
  have hmem (t : Finset (Fin 4))
      (ht : t ∈ ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4)))) :
      insert i (t.image fun a => (e a).val) ∈ C :=
    mem_code_of_pull (by rwa [hF])
  have hdisj : Disjoint (U i ∩ U (e 0).val) (U i ∩ U (e 3).val) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨hxi, hx0⟩ ⟨_, hx3⟩
    obtain ⟨t, ht, hsub⟩ := lift_mem (e := e) hU hxi
    rw [hF] at ht
    have h0 := hsub 0 hx0
    have h3 := hsub 3 hx3
    have hts : t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 3} ∨ t = {2, 3} := by simpa using ht
    rcases hts with rfl | rfl | rfl | rfl <;> simp_all
  obtain ⟨f, u, v, hlo, huv, hhi⟩ := geometric_hahn_banach_compact_closed
    ((hg i).2.inter (hg (e 0).val).2) ((hg i).1.inter_right (hg (e 0).val).1.isClosed)
    ((hg i).2.inter (hg (e 3).val).2) ((hg i).1.isClosed.inter (hg (e 3).val).1.isClosed) hdisj
  let Q : Set (EuclideanSpace ℝ (Fin d)) := U i ∩ {x | f x = u}
  have hQv : Convex ℝ Q := (hg i).2.inter (convex_hyperplane f.toLinearMap.isLinear _)
  obtain ⟨p01, hp01⟩ := (hU _).mp (hmem {0, 1} (by simp))
  obtain ⟨p02, hp02⟩ := (hU _).mp (hmem {0, 2} (by simp))
  obtain ⟨p13, hp13⟩ := (hU _).mp (hmem {1, 3} (by simp))
  obtain ⟨p23, hp23⟩ := (hU _).mp (hmem {2, 3} (by simp))
  have cross : ∀ a b, a ∈ U i → b ∈ U i → f a < u → u < f b →
      ∀ j, a ∈ U j → b ∈ U j → ∃ q ∈ Q, q ∈ U j := by
    intro a b ha hb hfa hfb j haj hbj
    obtain ⟨q, hqseg, hfq⟩ := (convex_segment a b).isPreconnected.intermediate_value
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      f.continuous.continuousOn (show u ∈ Icc (f a) (f b) from ⟨hfa.le, hfb.le⟩)
    exact ⟨q, ⟨(hg i).2.segment_subset ha hb hqseg, hfq⟩,
      (hg j).2.segment_subset haj hbj hqseg⟩
  obtain ⟨q1, hq1Q, hq1⟩ := cross p01 p13
    ((hp01 i).mpr (by simp)) ((hp13 i).mpr (by simp))
    (hlo p01 ⟨(hp01 i).mpr (by simp), (hp01 (e 0).val).mpr (by simp)⟩)
    (huv.trans (hhi p13 ⟨(hp13 i).mpr (by simp), (hp13 (e 3).val).mpr (by simp)⟩))
    (e 1).val ((hp01 (e 1).val).mpr (by simp)) ((hp13 (e 1).val).mpr (by simp))
  obtain ⟨q2, hq2Q, hq2⟩ := cross p02 p23
    ((hp02 i).mpr (by simp)) ((hp23 i).mpr (by simp))
    (hlo p02 ⟨(hp02 i).mpr (by simp), (hp02 (e 0).val).mpr (by simp)⟩)
    (huv.trans (hhi p23 ⟨(hp23 i).mpr (by simp), (hp23 (e 3).val).mpr (by simp)⟩))
    (e 2).val ((hp02 (e 2).val).mpr (by simp)) ((hp23 (e 2).val).mpr (by simp))
  have hcov : Q ⊆ U (e 1).val ∪ U (e 2).val := by
    intro x ⟨hxi, hfx⟩
    have hx0 : x ∉ U (e 0).val := fun h0 => (hlo x ⟨hxi, h0⟩).ne hfx
    have hx3 : x ∉ U (e 3).val := fun h3 => (huv.trans (hhi x ⟨hxi, h3⟩)).ne hfx.symm
    by_contra bad
    have hbad : x ∉ U (e 1).val ∧ x ∉ U (e 2).val := by
      constructor <;> intro hh <;> exact bad (by simp [hh])
    apply hmiss
    refine (hU _).mpr ⟨x, fun j => ?_⟩
    constructor
    · intro hxj
      by_cases hji : j = i
      · simp [hji]
      · have hxj' : x ∈ U (e (e.symm ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩)).val := by
          simpa using hxj
        generalize e.symm ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩ = a at hxj'
        fin_cases a
        · exact (hx0 hxj').elim
        · exact (hbad.1 hxj').elim
        · exact (hbad.2 hxj').elim
        · exact (hx3 hxj').elim
    · intro hj; simp only [Finset.mem_singleton] at hj; rwa [hj]
  obtain ⟨z, ⟨hzi, _⟩, hz1, hz2⟩ := isPreconnected_closed_iff.mp hQv.isPreconnected
    (U (e 1).val) (U (e 2).val) (hg (e 1).val).1.isClosed (hg (e 2).val).1.isClosed hcov
    ⟨q1, hq1Q, hq1⟩ ⟨q2, hq2Q, hq2⟩
  obtain ⟨t, ht, hsub⟩ := lift_mem (e := e) hU hzi
  rw [hF] at ht
  have h1' := hsub 1 hz1
  have h2' := hsub 2 hz2
  have hts : t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 3} ∨ t = {2, 3} := by simpa using ht
  rcases hts with rfl | rfl | rfl | rfl <;> simp_all

end Eliminations

theorem main : H1 → H2 → OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn C he hdense nf ⟨i, hmiss, hexts, hbig⟩ d U hU hg hspan
  have hreal : RealizableIn C d := ⟨U, hU, hg⟩
  have hcard : Fintype.card ↥(Finset.univ.erase i) = 4 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, hn]
  let e : Fin 4 ≃ ↥(Finset.univ.erase i) := (Fintype.equivFinOfCardEq hcard).symm
  have hvalid : validFam (pullMax C i e) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hM : Maximal (· ∈ C) (insert i (t.image fun a => (e a).val)) :=
        (Finset.mem_filter.mp ht).2
      have hnoti : i ∉ t.image fun a => (e a).val := by
        simp only [Finset.mem_image]
        rintro ⟨a, _, heq⟩
        exact (Finset.mem_erase.mp (e a).property).1 heq
      have hinj : Function.Injective (fun a : Fin 4 => (e a).val) :=
        fun a b hab => e.injective (Subtype.ext hab)
      have hcardM : (insert i (t.image fun a => (e a).val)).card = t.card + 1 := by
        rw [Finset.card_insert_of_notMem hnoti, Finset.card_image_of_injective _ hinj]
      have hge3 : 3 ≤ (insert i (t.image fun a => (e a).val)).card := hbig _ hM (by simp)
      have hlt5 : (insert i (t.image fun a => (e a).val)).card < n := by
        have hss : insert i (t.image fun a => (e a).val) ⊂ Finset.univ :=
          ⟨Finset.subset_univ _, fun hsub =>
            nf ((Finset.Subset.antisymm (Finset.subset_univ _) hsub) ▸ hM.1)⟩
        simpa using Finset.card_lt_card hss
      omega
    · intro a ha b hb hab
      have hMa := (Finset.mem_filter.mp ha).2
      have hMb := (Finset.mem_filter.mp hb).2
      have hsub : insert i (a.image fun x => (e x).val) ⊆
          insert i (b.image fun x => (e x).val) :=
        Finset.insert_subset_insert i (Finset.image_subset_image hab)
      have heq := Finset.Subset.antisymm hsub (hMa.2 hMb.1 hsub)
      ext x
      have hx : (e x).val ∈ insert i (a.image fun y => (e y).val) ↔
          (e x).val ∈ insert i (b.image fun y => (e y).val) := by rw [heq]
      have hne : (e x).val ≠ i := (Finset.mem_erase.mp (e x).property).1
      simp only [Finset.mem_insert, hne, false_or, Finset.mem_image] at hx
      constructor
      · intro hxa
        obtain ⟨y, hyb, hyeq⟩ := hx.mp ⟨x, hxa, rfl⟩
        exact (e.injective (Subtype.ext hyeq)) ▸ hyb
      · intro hxb
        obtain ⟨y, hya, hyeq⟩ := hx.mpr ⟨x, hxb, rfl⟩
        exact (e.injective (Subtype.ext hyeq)) ▸ hya
    · intro j
      have hne : (e j).val ≠ i := (Finset.mem_erase.mp (e j).property).1
      obtain ⟨M, hM, hiM, hjM⟩ := hexts (e j).val hne
      let t : Finset (Fin 4) := Finset.univ.filter fun a => (e a).val ∈ M
      have hMeq : insert i (t.image fun a => (e a).val) = M := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, t, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact hiM
          · exact ha
        · intro hx
          by_cases hxi : x = i
          · exact Or.inl hxi
          · refine Or.inr ⟨e.symm ⟨x, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩, ?_, ?_⟩
            · simpa using hx
            · simp
      refine ⟨t, ?_, ?_⟩
      · simp only [pullMax, Finset.mem_filter, Finset.mem_univ, true_and, hMeq]; exact hM
      · simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]; exact hjM
  obtain ⟨G, hG, σ, hσ⟩ := classify_four_orbits (pullMax C i e) hvalid
  let e' : Fin 4 ≃ ↥(Finset.univ.erase i) := σ.symm.trans e
  have hpull : pullMax C i e' = G := by rw [pullMax_eq_mapFam, hσ]
  simp only [orbitList, List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (elim_orbit1 hmiss hU hg hpull).elim
  · exact (elim_orbit2 he hmiss hreal hpull).elim
  · exact h2 n hn C he hdense nf i e' hmiss hpull d U hU hg hspan
  · exact (h1 n hn C he hdense nf i e' hmiss d U hU hg (by rw [show (Finset.univ.filter fun t : Finset (Fin 4) => Maximal (· ∈ C) (insert i (t.image fun a => (e' a).val))) = pullMax C i e' from rfl, hpull]; simp)).elim
  · exact (h1 n hn C he hdense nf i e' hmiss d U hU hg (by rw [show (Finset.univ.filter fun t : Finset (Fin 4) => Maximal (· ∈ C) (insert i (t.image fun a => (e' a).val))) = pullMax C i e' from rfl, hpull]; simp)).elim
  · exact (h1 n hn C he hdense nf i e' hmiss d U hU hg (by rw [show (Finset.univ.filter fun t : Finset (Fin 4) => Maximal (· ∈ C) (insert i (t.image fun a => (e' a).val))) = pullMax C i e' from rfl, hpull]; simp)).elim
  · exact (elim_orbit7 he hmiss hreal hpull).elim
  · exact (h1 n hn C he hdense nf i e' hmiss d U hU hg (by rw [show (Finset.univ.filter fun t : Finset (Fin 4) => Maximal (· ∈ C) (insert i (t.image fun a => (e' a).val))) = pullMax C i e' from rfl, hpull]; simp)).elim
  · exact (elim_orbit9 he nf hmiss hreal hpull).elim
  · exact (h1 n hn C he hdense nf i e' hmiss d U hU hg (by rw [show (Finset.univ.filter fun t : Finset (Fin 4) => Maximal (· ∈ C) (insert i (t.image fun a => (e' a).val))) = pullMax C i e' from rfl, hpull]; simp)).elim
  · exact (h1 n hn C he hdense nf i e' hmiss d U hU hg (by rw [show (Finset.univ.filter fun t : Finset (Fin 4) => Maximal (· ∈ C) (insert i (t.image fun a => (e' a).val))) = pullMax C i e' from rfl, hpull]; simp)).elim

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H2_R1
