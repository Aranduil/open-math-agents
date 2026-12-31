import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Jaeger Petersen-coloring pullback: every cubic graph whose vertex stars map bijectively onto
vertex stars of the Petersen graph inherits a six-matching Fulkerson double cover from the
six-matching double cover of the Petersen graph.
-/

namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H2

open SimpleGraph BergeFulkersonConjecture Finset

private def pMask (v : PetersenVertex) : ℕ :=
  v.val.sum fun i => 2 ^ i.val

private def pEdges : Fin 6 → List (ℕ × ℕ)
  | 0 => [(3, 12), (5, 18), (9, 20), (10, 17), (6, 24)]
  | 1 => [(3, 12), (5, 24), (9, 18), (6, 17), (10, 20)]
  | 2 => [(3, 20), (5, 10), (9, 18), (12, 17), (6, 24)]
  | 3 => [(3, 20), (5, 24), (6, 9), (10, 17), (12, 18)]
  | 4 => [(3, 24), (5, 10), (9, 20), (6, 17), (12, 18)]
  | _ => [(3, 24), (5, 18), (6, 9), (12, 17), (10, 20)]

private def pInTable (i : Fin 6) (v w : PetersenVertex) : Bool :=
  (pEdges i).contains (min (pMask v) (pMask w), max (pMask v) (pMask w))

private def pMatching (i : Fin 6) : petersenGraph.Subgraph where
  verts := Set.univ
  Adj v w := pInTable i v w = true
  adj_sub := by
    have h : ∀ j v w, pInTable j v w = true → petersenGraph.Adj v w := by decide +kernel
    intro v w
    exact h i v w
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by simpa only [pInTable, min_comm, max_comm] using h⟩

private lemma petersen_six_cover :
    ∃ M : Fin 6 → petersenGraph.Subgraph, IsPerfectMatchingCover petersenGraph 6 2 M := by
  refine ⟨pMatching, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    have h : ∀ j v, ∃ w, pInTable j v w = true ∧
        ∀ u, pInTable j v u = true → u = w := by decide +kernel
    exact h i
  · intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      have h : ∀ a b, petersenGraph.Adj a b →
          (Finset.univ.filter (fun i => pInTable i a b = true)).card = 2 := by decide +kernel
      intro hvw
      convert h v w hvw using 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subgraph.mem_edgeSet

private lemma lift_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : Sym2 V → Sym2 PetersenVertex)
    (stars : ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V)))
    {k m : ℕ} {M : Fin k → petersenGraph.Subgraph}
    (cover : IsPerfectMatchingCover petersenGraph k m M) :
    ∃ N : Fin k → G.Subgraph, IsPerfectMatchingCover G k m N := by
  classical
  let pull (i : Fin k) : G.Subgraph :=
    { verts := Set.univ
      Adj v w := G.Adj v w ∧ φ s(v, w) ∈ (M i).edgeSet
      adj_sub h := h.1
      edge_vert _ := Set.mem_univ _
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩ }
  have edge_iff (i : Fin k) (e : Sym2 V) :
      e ∈ (pull i).edgeSet ↔ e ∈ G.edgeSet ∧ φ e ∈ (M i).edgeSet := by
    induction e using Sym2.inductionOn with
    | _ v w => rfl
  refine ⟨pull, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨a, hstar, hinj⟩ := stars v
    obtain ⟨b, hab, unique⟩ := Subgraph.isPerfectMatching_iff.mp (cover.1 i) a
    have hab_star : s(a, b) ∈ petersenGraph.incidenceFinset a :=
      (petersenGraph.mem_incidenceFinset _ _).2
        (petersenGraph.mk'_mem_incidenceSet_left_iff.2 ((M i).adj_sub hab))
    rw [← hstar] at hab_star
    obtain ⟨e, he, himage⟩ := Finset.mem_image.mp hab_star
    have he_inc := (G.mem_incidenceFinset _ _).1 he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he_inc.2
    have hw : (pull i).Adj v w :=
      ⟨G.mk'_mem_incidenceSet_left_iff.1 he_inc, himage ▸ Subgraph.mem_edgeSet.2 hab⟩
    refine ⟨w, hw, ?_⟩
    intro u hu
    change G.Adj v u ∧ φ s(v, u) ∈ (M i).edgeSet at hu
    have hu_star : s(v, u) ∈ G.incidenceFinset v :=
      (G.mem_incidenceFinset _ _).2 (G.mk'_mem_incidenceSet_left_iff.2 hu.1)
    have hu_image : φ s(v, u) ∈ petersenGraph.incidenceFinset a := by
      rw [← hstar]
      exact Finset.mem_image_of_mem φ hu_star
    have hu_inc := (petersenGraph.mem_incidenceFinset _ _).1 hu_image
    obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp hu_inc.2
    have hac : (M i).Adj a c := Subgraph.mem_edgeSet.1 (hc ▸ hu.2)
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
    convert cover.2 (φ e) himage using 1
    congr 1
    ext i
    simp [edge_iff, he]

end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ G _ _ ⟨φ, stars⟩
  obtain ⟨M, cover⟩ :=
    OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H2.petersen_six_cover
  exact OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1_H2.lift_cover
    G φ stars cover
