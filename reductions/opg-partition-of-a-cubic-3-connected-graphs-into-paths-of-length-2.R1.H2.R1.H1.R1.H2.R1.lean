import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1
import Mathlib
open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2 SimpleGraph Finset

-- Credit: @iKzN with OpenAI Codex
-- Source: https://arxiv.org/abs/0910.2766 (Kelmans)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404348
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/248313
-- Credit: @para1lel for the two residual exclusions in the graph problem.

/-
Two third-sized sets replace the sum over three-colourings.
Give every column a slot for each incident selected row and three more
slots if the column is selected. Their total is exactly the number of
rows. Matching them into the rows therefore gives the required residues.
For the cut test it suffices to look at sets where deleting one element
strictly decreases the deficit and adding one cannot increase it.
-/

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1_H2_R1

/-- Exact orthogonality identity for arbitrary finite incidence systems. -/
def H1 : Prop :=
  ∀ (V A : Type) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (N : V → Finset A) (B : Finset V) (s : ℕ)
    (χ : AddChar (ZMod 3) ℂ), Function.Injective χ →
    (∑ c : A → ZMod 3, (∏ i, ∑ j ∈ N i, χ (c j)) *
      ∑ T ∈ B.powersetCard s, ∏ i ∈ T, ∏ j ∈ N i, χ (-c j)) =
      (3 : ℂ) ^ Fintype.card A *
        (((Fintype.piFinset N ×ˢ B.powersetCard s).filter fun z =>
          ∀ j, (univ.filter fun i => z.1 i = j).card % 3 =
            (z.2.filter fun i => j ∈ N i).card % 3).card : ℂ)

/-- Restricted cut test. There are no colourings, characters, or markings here. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    (¬ ∃ c : Fin k ↪ V,
      (∀ i j, ¬ G.Adj (c i) (c j)) ∧
      (∀ i, ∃ x, G.Adj (c i) x ∧ ∀ j, j ≠ i → ¬ G.Adj (c j) x) ∧
      ∀ x, (univ.filter fun i => G.Adj (c i) x).card ≤ 2) →
    ∀ B : Finset V, (∀ i j, G.Adj i j → (i ∈ B ↔ j ∉ B)) →
    let A := {i : V // i ∉ B}
    let N := fun i => univ.filter fun j : A =>
      if i ∈ B then G.Adj i j.val else j.val = i
    let s := 2*k - B.card
    ∃ (T : Finset V) (U : Finset A), T ⊆ B ∧ T.card = s ∧ U.card = s ∧
      let q := fun a => (T.filter fun i => a ∈ N i).card + if a ∈ U then 3 else 0
      let h := fun X : Finset A => (X.biUnion fun a => univ.filter fun i => a ∈ N i).card
      ∀ X : Finset A, (∀ a ∈ X, h X < h (X.erase a) + q a) →
        (∀ a ∉ X, h X + q a ≤ h (insert a X)) → ∑ a ∈ X, q a ≤ h X

/-- At a smallest maximizer of the deficit, deletions strictly decrease it
and additions cannot increase it. -/
lemma localCuts {A : Type} [Fintype A] [DecidableEq A] (q : A → ℕ)
    (h : Finset A → ℕ)
    (test : ∀ X : Finset A, (∀ a ∈ X, h X < h (X.erase a) + q a) →
      (∀ a ∉ X, h X + q a ≤ h (insert a X)) → ∑ a ∈ X, q a ≤ h X)
    (Y : Finset A) : ∑ a ∈ Y, q a ≤ h Y := by
  let f (X : Finset A) : ℤ := (↑(∑ a ∈ X, q a) : ℤ) - h X
  obtain ⟨Z, _, top⟩ := exists_max_image univ f univ_nonempty
  have ne : (univ.filter fun X => f X = f Z).Nonempty :=
    ⟨Z, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  obtain ⟨X, hx, small⟩ := exists_min_image _ card ne
  have eq := (mem_filter.mp hx).2
  have best (W) : f W ≤ f X := (top W (mem_univ _)).trans_eq eq.symm
  have inner (a) (ha : a ∈ X) : h X < h (X.erase a) + q a := by
    have lt : f (X.erase a) < f X := by
      refine lt_of_le_of_ne (best _) fun e => ?_
      exact (card_erase_lt_of_mem ha).not_ge (small _ (mem_filter.mpr ⟨mem_univ _, e.trans eq⟩))
    have sum := sum_erase_add X q ha
    unfold f at lt
    omega
  have outer (a) (ha : a ∉ X) : h X + q a ≤ h (insert a X) := by
    have b := best (insert a X)
    unfold f at b
    rw [sum_insert ha] at b
    omega
  have b := best Y
  have ok := test X inner outer
  unfold f at b
  omega

/-- Replace each column by as many slots as it demands. A matching of
the slots to distinct rows is onto by conservation of the total. -/
lemma allocate {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (N : V → Finset A) (q : A → ℕ)
    (total : ∑ a, q a = Fintype.card V)
    (hall : ∀ X : Finset A, ∑ a ∈ X, q a ≤
      (X.biUnion fun a => univ.filter fun i => a ∈ N i).card) :
    ∃ d : V → A, (∀ i, d i ∈ N i) ∧ ∀ a, (univ.filter fun i => d i = a).card = q a := by
  let D := Σ a : A, Fin (q a)
  let L : D → Finset V := fun x => univ.filter fun i => x.1 ∈ N i
  have hs (s : Finset D) : s.card ≤ (s.biUnion L).card := by
    let X := s.image Sigma.fst
    have sub : s ⊆ X.sigma (fun a => (univ : Finset (Fin (q a)))) := by
      intro x hx
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
    have le := card_le_card sub
    rw [card_sigma] at le
    simp only [card_univ, Fintype.card_fin] at le
    refine le.trans ((hall X).trans (card_le_card ?_))
    intro i hi
    obtain ⟨a, ha, hit⟩ := mem_biUnion.mp hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨x, hx, hit⟩
  obtain ⟨f, inj, inc⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hs
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩
    simpa [D, Fintype.card_sigma] using total
  let e : D ≃ V := Equiv.ofBijective f bij
  refine ⟨fun i => (e.symm i).1, ?_, ?_⟩
  · intro i
    have h : (e.symm i).1 ∈ N (e (e.symm i)) := (mem_filter.mp (inc (e.symm i))).2
    rwa [e.apply_symm_apply] at h
  · intro a
    symm
    rw [← card_fin (q a)]
    apply card_bij (fun j _ => e ⟨a, j⟩)
    · intro j _
      simp
    · intro j _ k _ h
      exact eq_of_heq (Sigma.mk.inj (e.injective h)).2
    · intro i hi
      have h := (mem_filter.mp hi).2
      obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective i
      simp only [e.symm_apply_apply] at h
      subst b
      exact ⟨j, mem_univ _, rfl⟩

theorem main : H1 → H2 → OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1.H2 := by
  intro count cuts V _ _ G _ k size cubic conn nontrace privateNeg B side
  let A := {i : V // i ∉ B}
  let N := fun i => univ.filter fun j : A =>
    if i ∈ B then G.Adj i j.val else j.val = i
  let s := 2*k - B.card
  obtain ⟨T, U, sub, ht, hu, test⟩ :=
    cuts V G k size cubic conn nontrace privateNeg B side
  let q := fun a : A => (T.filter fun i => a ∈ N i).card + if a ∈ U then 3 else 0
  let h := fun X : Finset A => (X.biUnion fun a => univ.filter fun i => a ∈ N i).card
  have bal := OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1.balancedSides G B side cubic
  have rows (i) (hi : i ∈ T) : (N i).card = 3 := by
    have eq : (N i).image Subtype.val = G.neighborFinset i := by
      ext j
      rw [mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa [N, sub hi] using ha
      · intro adj
        refine ⟨⟨j, (side i j adj).mp (sub hi)⟩, ?_, rfl⟩
        simp [N, sub hi, adj]
    rw [← card_image_of_injective _ Subtype.val_injective, eq,
      G.card_neighborFinset_eq_degree, cubic i]
  have total : ∑ a, q a = Fintype.card V := by
    have edge : (∑ a : A, (T.filter fun i => a ∈ N i).card) = T.card * 3 := by
      simp_rw [card_filter]
      rw [sum_comm]
      have r (i) (hi : i ∈ T) : (∑ a : A, if a ∈ N i then 1 else 0 : ℕ) = 3 := by
        rw [← card_filter, filter_mem_eq_inter, univ_inter, rows i hi]
      rw [sum_congr rfl r, sum_const, smul_eq_mul]
    unfold q
    rw [sum_add_distrib, edge, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, smul_eq_mul, ht, hu]
    omega
  obtain ⟨d, hd, loads⟩ := allocate N q total (localCuts q h test)
  refine ⟨ZMod.stdAddChar, ZMod.injective_stdAddChar, ?_⟩
  change (∑ c : A → ZMod 3, (∏ i, ∑ j ∈ N i, ZMod.stdAddChar (c j)) *
    ∑ W ∈ B.powersetCard s, ∏ i ∈ W, ∏ j ∈ N i, ZMod.stdAddChar (-c j)) ≠ 0
  rw [count V A N B s ZMod.stdAddChar ZMod.injective_stdAddChar]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num : (3 : ℂ) ≠ 0))
  apply Nat.cast_ne_zero.mpr
  apply card_ne_zero.mpr
  refine ⟨(d, T), mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr hd,
    mem_powersetCard.mpr ⟨sub, ht⟩⟩, ?_⟩⟩
  intro a
  change (univ.filter fun i => d i = a).card % 3 = (T.filter fun i => a ∈ N i).card % 3
  rw [loads]
  unfold q
  split <;> omega

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R1_H1_R1_H2_R1
