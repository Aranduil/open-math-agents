import OMAReductions.R_hypergraph_dualization_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon

/-!
Proof of `OMA.R_hypergraph_dualization_R1.H1`: minimal transversals of the reduced hypergraph
`B = (H.filter (fun e => Disjoint e (T.erase v))).map (·.erase v)` are exactly the
inclusion-minimal differences `U \ T` of global minimal transversals `U` of `H` avoiding `v`.
-/

namespace OMA.P_hypergraph_dualization_R1_H1

open OMA.S_hypergraph_dualization Finset
open scoped Classical

private def reduced {n : ℕ} (H : List (Finset (Fin n))) (T : Finset (Fin n)) (v : Fin n) :
    List (Finset (Fin n)) :=
  (H.filter fun e => decide (Disjoint e (T.erase v))).map fun e => e.erase v

private lemma exists_minimal_transversal_subset {n : ℕ} (H : List (Finset (Fin n)))
    {S : Finset (Fin n)} (hS : IsTransversal H S) :
    ∃ U ⊆ S, IsMinimalTransversal H U := by
  let A := S.powerset.filter (fun U => IsTransversal H U)
  have hSA : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hS⟩
  obtain ⟨U, hUA, hmin⟩ := exists_min_image A Finset.card ⟨S, hSA⟩
  obtain ⟨hUS, hUt⟩ := mem_filter.mp hUA
  refine ⟨U, mem_powerset.mp hUS, hUt, ?_⟩
  intro W hWU hWt
  have hWA : W ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (hWU.subset.trans (mem_powerset.mp hUS)), hWt⟩
  exact not_lt_of_ge (hmin W hWA) (card_lt_card hWU)

private lemma transversal_reduced_of_sdiff {n : ℕ} {H : List (Finset (Fin n))}
    {T U : Finset (Fin n)} {v : Fin n} (hU : IsTransversal H U) (hv : v ∉ U) :
    IsTransversal (reduced H T v) (U \ T) := by
  intro e' he'
  simp only [reduced, List.mem_map, List.mem_filter, decide_eq_true_eq] at he'
  obtain ⟨e, ⟨heH, hdisj⟩, rfl⟩ := he'
  obtain ⟨x, hx⟩ := hU e heH
  obtain ⟨hxe, hxU⟩ := mem_inter.mp hx
  have hxv : x ≠ v := fun h => hv (h ▸ hxU)
  have hxnotT : x ∉ T := by
    intro hxT
    exact (Finset.disjoint_left.mp hdisj hxe) (mem_erase.mpr ⟨hxv, hxT⟩)
  exact ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxe⟩, mem_sdiff.mpr ⟨hxU, hxnotT⟩⟩⟩

private lemma transversal_union_erase_of_reduced {n : ℕ} {H : List (Finset (Fin n))}
    {T Y : Finset (Fin n)} {v : Fin n} (hY : IsTransversal (reduced H T v) Y) :
    IsTransversal H (Y ∪ T.erase v) := by
  intro e heH
  by_cases hdisj : Disjoint e (T.erase v)
  · have he' : e.erase v ∈ reduced H T v := by
      simp only [reduced, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨e, ⟨heH, hdisj⟩, rfl⟩
    obtain ⟨x, hx⟩ := hY (e.erase v) he'
    obtain ⟨hxe, hxY⟩ := mem_inter.mp hx
    exact ⟨x, mem_inter.mpr ⟨(mem_erase.mp hxe).2, mem_union_left _ hxY⟩⟩
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨x, hxe, hxT⟩ := hdisj
    exact ⟨x, mem_inter.mpr ⟨hxe, mem_union_right _ hxT⟩⟩

private lemma notMem_of_minimal_reduced {n : ℕ} {H : List (Finset (Fin n))}
    {T X : Finset (Fin n)} {v : Fin n} (hX : IsMinimalTransversal (reduced H T v) X) :
    v ∉ X := by
  intro hvX
  have hsub : X.erase v ⊂ X := erase_ssubset hvX
  refine hX.2 (X.erase v) hsub ?_
  intro e' he'
  simp only [reduced, List.mem_map, List.mem_filter, decide_eq_true_eq] at he'
  obtain ⟨e, ⟨heH, hdisj⟩, rfl⟩ := he'
  have he'' : e.erase v ∈ reduced H T v := by
    simp only [reduced, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨e, ⟨heH, hdisj⟩, rfl⟩
  obtain ⟨x, hx⟩ := hX.1 (e.erase v) he''
  obtain ⟨hxe, hxX⟩ := mem_inter.mp hx
  exact ⟨x, mem_inter.mpr ⟨hxe, mem_erase.mpr ⟨(mem_erase.mp hxe).1, hxX⟩⟩⟩

private lemma union_erase_sdiff_subset {n : ℕ} (Y T : Finset (Fin n)) (v : Fin n) :
    (Y ∪ T.erase v) \ T ⊆ Y := by
  intro x hx
  obtain ⟨hxU, hxnotT⟩ := mem_sdiff.mp hx
  rcases mem_union.mp hxU with hxY | hxTe
  · exact hxY
  · exact absurd (mem_erase.mp hxTe).2 hxnotT

theorem h1_proof : OMA.R_hypergraph_dualization_R1.H1 := by
  intro n H T v B X
  change IsMinimalTransversal (reduced H T v) X ↔
    (∃ U, IsMinimalTransversal H U ∧ v ∉ U ∧ U \ T = X) ∧
      ∀ U, IsMinimalTransversal H U → v ∉ U → ¬ (U \ T ⊂ X)
  constructor
  · intro hX
    have hvX : v ∉ X := notMem_of_minimal_reduced hX
    have hS : IsTransversal H (X ∪ T.erase v) := transversal_union_erase_of_reduced hX.1
    obtain ⟨U, hUS, hUmin⟩ := exists_minimal_transversal_subset H hS
    have hvU : v ∉ U := by
      intro hv
      rcases mem_union.mp (hUS hv) with h | h
      · exact hvX h
      · exact (mem_erase.mp h).1 rfl
    have hUT_sub : U \ T ⊆ X :=
      (sdiff_subset_sdiff hUS Subset.rfl).trans (union_erase_sdiff_subset X T v)
    have hUT_trans : IsTransversal (reduced H T v) (U \ T) :=
      transversal_reduced_of_sdiff hUmin.1 hvU
    have hUT_eq : U \ T = X := by
      by_contra hne
      exact hX.2 (U \ T) (Finset.ssubset_iff_subset_ne.mpr ⟨hUT_sub, hne⟩) hUT_trans
    refine ⟨⟨U, hUmin, hvU, hUT_eq⟩, ?_⟩
    intro W hWmin hvW hWlt
    exact hX.2 (W \ T) hWlt (transversal_reduced_of_sdiff hWmin.1 hvW)
  · rintro ⟨⟨U₀, hU₀min, hvU₀, rfl⟩, hleast⟩
    refine ⟨transversal_reduced_of_sdiff hU₀min.1 hvU₀, ?_⟩
    intro Y hYlt hYtrans
    have hvY : v ∉ Y := fun hv => hvU₀ (mem_sdiff.mp (hYlt.subset hv)).1
    have hS : IsTransversal H (Y ∪ T.erase v) := transversal_union_erase_of_reduced hYtrans
    obtain ⟨U, hUS, hUmin⟩ := exists_minimal_transversal_subset H hS
    have hvU : v ∉ U := by
      intro hv
      rcases mem_union.mp (hUS hv) with h | h
      · exact hvY h
      · exact (mem_erase.mp h).1 rfl
    have hUT_sub : U \ T ⊆ Y :=
      (sdiff_subset_sdiff hUS Subset.rfl).trans (union_erase_sdiff_subset Y T v)
    exact hleast U hUmin hvU (lt_of_le_of_lt hUT_sub hYlt)

end OMA.P_hypergraph_dualization_R1_H1

theorem OMA.solution : OMA.R_hypergraph_dualization_R1.H1 :=
  OMA.P_hypergraph_dualization_R1_H1.h1_proof
