import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Jaeger Petersen-coloring pullback: every cubic graph whose vertex stars map bijectively onto
vertex stars of the Petersen graph inherits a five-perfect-matching cover from five of the six
perfect matchings of the Petersen graph.
-/

namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

open SimpleGraph BergeFulkersonConjecture Finset

private def pMask (v : PetersenVertex) : ℕ :=
  v.val.sum fun i => 2 ^ i.val

private def pEdges : Fin 5 → List (ℕ × ℕ)
  | 0 => [(3, 12), (5, 18), (9, 20), (10, 17), (6, 24)]
  | 1 => [(3, 12), (5, 24), (9, 18), (6, 17), (10, 20)]
  | 2 => [(3, 20), (5, 10), (9, 18), (12, 17), (6, 24)]
  | 3 => [(3, 20), (5, 24), (6, 9), (10, 17), (12, 18)]
  | _ => [(3, 24), (5, 10), (9, 20), (6, 17), (12, 18)]

private def pInTable (i : Fin 5) (v w : PetersenVertex) : Bool :=
  (pEdges i).contains (min (pMask v) (pMask w), max (pMask v) (pMask w))

private def pMatching (i : Fin 5) : petersenGraph.Subgraph where
  verts := Set.univ
  Adj v w := pInTable i v w = true
  adj_sub := by
    have h : ∀ j v w, pInTable j v w = true → petersenGraph.Adj v w := by decide +kernel
    intro v w
    exact h i v w
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by simpa only [pInTable, min_comm, max_comm] using h⟩

private lemma petersen_five_cover :
    (∀ i : Fin 5, (pMatching i).IsPerfectMatching) ∧
    ∀ e ∈ petersenGraph.edgeSet, ∃ i : Fin 5, e ∈ (pMatching i).edgeSet := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    have h : ∀ j v, ∃ w, pInTable j v w = true ∧
        ∀ u, pInTable j v u = true → u = w := by decide +kernel
    exact h i
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      have h : ∀ a b, petersenGraph.Adj a b → ∃ i : Fin 5, pInTable i a b = true := by
        decide +kernel
      intro hvw
      obtain ⟨i, hi⟩ := h v w hvw
      exact ⟨i, Subgraph.mem_edgeSet.2 hi⟩

theorem proof :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  classical
  intro V _ _ G _ _ hpet
  obtain ⟨φ, stars⟩ := hpet
  obtain ⟨hpm, hcov⟩ := petersen_five_cover
  let pull (i : Fin 5) : G.Subgraph :=
    { verts := Set.univ
      Adj v w := G.Adj v w ∧ φ s(v, w) ∈ (pMatching i).edgeSet
      adj_sub h := h.1
      edge_vert _ := Set.mem_univ _
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩ }
  refine ⟨pull, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨a, hstar, hinj⟩ := stars v
    obtain ⟨b, hab, unique⟩ := Subgraph.isPerfectMatching_iff.mp (hpm i) a
    have hab_star : s(a, b) ∈ petersenGraph.incidenceFinset a :=
      (petersenGraph.mem_incidenceFinset _ _).2
        (petersenGraph.mk'_mem_incidenceSet_left_iff.2 ((pMatching i).adj_sub hab))
    rw [← hstar] at hab_star
    obtain ⟨e, he, himage⟩ := Finset.mem_image.mp hab_star
    have he_inc := (G.mem_incidenceFinset _ _).1 he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he_inc.2
    have hw : (pull i).Adj v w :=
      ⟨G.mk'_mem_incidenceSet_left_iff.1 he_inc, himage ▸ Subgraph.mem_edgeSet.2 hab⟩
    refine ⟨w, hw, ?_⟩
    intro u hu
    change G.Adj v u ∧ φ s(v, u) ∈ (pMatching i).edgeSet at hu
    have hu_star : s(v, u) ∈ G.incidenceFinset v :=
      (G.mem_incidenceFinset _ _).2 (G.mk'_mem_incidenceSet_left_iff.2 hu.1)
    have hu_image : φ s(v, u) ∈ petersenGraph.incidenceFinset a := by
      rw [← hstar]
      exact Finset.mem_image_of_mem φ hu_star
    have hu_inc := (petersenGraph.mem_incidenceFinset _ _).1 hu_image
    obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp hu_inc.2
    have hac : (pMatching i).Adj a c := Subgraph.mem_edgeSet.1 (hc ▸ hu.2)
    have hcb : c = b := unique c hac
    subst c
    exact Sym2.congr_right.1 (hinj hu_star he (hc.trans himage.symm))
  · intro e he
    have himage : φ e ∈ petersenGraph.edgeSet := by
      induction e using Sym2.inductionOn with
      | _ v w =>
        obtain ⟨a, hstar, _⟩ := stars v
        have hv : s(v, w) ∈ G.incidenceFinset v :=
          (G.mem_incidenceFinset _ _).2 (G.mk'_mem_incidenceSet_left_iff.2 he)
        have hmem : φ s(v, w) ∈ petersenGraph.incidenceFinset a := by
          rw [← hstar]
          exact Finset.mem_image_of_mem φ hv
        exact petersenGraph.incidenceSet_subset a ((petersenGraph.mem_incidenceFinset _ _).1 hmem)
    obtain ⟨i, hi⟩ := hcov (φ e) himage
    refine ⟨i, ?_⟩
    induction e using Sym2.inductionOn with
    | _ v w => exact ⟨he, hi⟩

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2.proof
