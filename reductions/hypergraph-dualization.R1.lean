import OMAStatements.S_hypergraph_dualization
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- The private-edge exchange is related to the supergraph method in section 4 of
-- Generating Maximal Independent Sets for Hypergraphs with Bounded Edge-Intersections.
-- Sweep a fixed seed once, pruning by containment outside the remaining pivots.

namespace OMA.R_hypergraph_dualization_R1

open OMA.S_hypergraph_dualization Finset
open scoped Classical

/-- Minimal repairs after deleting a pivot are exactly the inclusion-minimal
differences from global minimal answers avoiding that pivot. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : List (Finset (Fin n))) (T : Finset (Fin n)) (v : Fin n),
    let B := (H.filter fun e => decide (Disjoint e (T.erase v))).map fun e => e.erase v
    ∀ X, IsMinimalTransversal B X ↔
      (∃ U, IsMinimalTransversal H U ∧ v ∉ U ∧ U \ T = X) ∧
        ∀ U, IsMinimalTransversal H U → v ∉ U → ¬ (U \ T ⊂ X)

/-- Construct a sound output with local coverage certificates in one pass
over the seed. Each stage can discard dominated states before branching.
Intermediate states need not be minimal or even transversals. -/
def H2 : Prop :=
  ∃ g : List Bool → List Bool, OutputPolyTime g ∧
    ∀ (n : ℕ) (H : List (Finset (Fin n))), ∃ L : List (Finset (Fin n)),
      g (encodeHypergraph n H) = encodeSets L ∧ L.Nodup ∧
      (∀ U ∈ L, IsMinimalTransversal H U) ∧
      (∅ ∈ H ∨ ∃ p : List (Fin n), p.Nodup ∧
        let finish := fun F : Finset (Finset (Fin n)) => ∀ T ∈ F, ∃ U ∈ L, U ⊆ T
        let step := fun (v : Fin n) (r : List (Fin n))
            (next : Finset (Finset (Fin n)) → Prop) (F : Finset (Finset (Fin n))) =>
          ∃ K G : Finset (Finset (Fin n)), K ⊆ F ∧
            (∀ T ∈ F, ∃ J ∈ K, J \ (v :: r).toFinset ⊆ T \ (v :: r).toFinset) ∧
            K ⊆ G ∧ next G ∧
            ∀ T ∈ K, v ∈ T →
              let B := (H.filter fun e => decide (Disjoint e (T.erase v))).map fun e => e.erase v
              ∀ X, IsMinimalTransversal B X → ∃ U ∈ G, v ∉ U ∧ U \ T ⊆ X
        List.rec (motive := fun _ => Finset (Finset (Fin n)) → Prop)
          finish step p {p.toFinset})

theorem main : H1 → H2 → type_of% @OMA.S_hypergraph_dualization.main := by
  rintro h1 ⟨g, hg, run⟩
  refine ⟨g, hg, ?_⟩
  intro n H
  obtain ⟨L, he, hn, sound, cert⟩ := run n H
  refine ⟨L, he, hn, fun S => ⟨sound S, ?_⟩⟩
  intro hs
  rcases cert with hempty | ⟨p, hnd, hp⟩
  · obtain ⟨a, ha⟩ := hs.1 ∅ hempty
    exact absurd (mem_inter.mp ha).1 (notMem_empty a)
  have start : ∃ T ∈ ({p.toFinset} : Finset (Finset (Fin n))), T \ p.toFinset ⊆ S :=
    ⟨p.toFinset, by simp, by simp⟩
  generalize ({p.toFinset} : Finset (Finset (Fin n))) = A at start hp
  induction p generalizing A with
  | nil =>
    obtain ⟨T, ht, hsub⟩ := start
    obtain ⟨U, hu, hut⟩ := hp T ht
    have huS : U ⊆ S := hut.trans (by simpa using hsub)
    have hEq : U = S := by
      by_contra hne
      exact hs.2 U (Finset.ssubset_iff_subset_ne.mpr ⟨huS, hne⟩) (sound U hu).1
    exact hEq ▸ hu
  | cons v r ih =>
    obtain ⟨K, G, _, prune, keep, tail, add⟩ := hp
    obtain ⟨T, ht, hTS⟩ := start
    obtain ⟨J, hj, hjt⟩ := prune T ht
    have outside : J \ (v :: r).toFinset ⊆ S := hjt.trans hTS
    refine ih (List.nodup_cons.mp hnd).2 G ?_ tail
    have retain (h : v ∈ J → v ∈ S) : J \ r.toFinset ⊆ S := by
      intro x hx
      obtain ⟨hxj, hxr⟩ := mem_sdiff.mp hx
      by_cases heq : x = v
      · subst x
        exact h hxj
      · exact outside (mem_sdiff.mpr ⟨hxj, by simp [heq, hxr]⟩)
    by_cases hjv : v ∈ J
    · by_cases hsv : v ∈ S
      · exact ⟨J, keep hj, retain (fun _ => hsv)⟩
      -- Choose a minimal difference compatible with S. Only the local repair
      -- matters, so the representative selected by the sweep may be different.
      let A := univ.filter fun U => IsMinimalTransversal H U ∧ v ∉ U ∧ U \ J ⊆ S \ J
      have ha : S ∈ A := mem_filter.mpr ⟨mem_univ _, hs, hsv, Subset.rfl⟩
      obtain ⟨W, hw, hmin⟩ := exists_min_image A (fun U => (U \ J).card) ⟨S, ha⟩
      obtain ⟨hW, hvW, hsub⟩ := (mem_filter.mp hw).2
      have least : ∀ U, IsMinimalTransversal H U → v ∉ U → ¬ (U \ J ⊂ W \ J) := by
        intro U hu hv hlt
        have hU : U ∈ A := mem_filter.mpr
          ⟨mem_univ _, hu, hv, (Finset.ssubset_def.mp hlt).1.trans hsub⟩
        exact (not_lt_of_ge (hmin U hU)) (card_lt_card hlt)
      obtain ⟨U, hu, hv, hx⟩ := add J hj hjv (W \ J)
        ((h1 n H J v (W \ J)).mpr ⟨⟨W, hW, hvW, rfl⟩, least⟩)
      refine ⟨U, hu, ?_⟩
      intro x h
      obtain ⟨hxu, hxr⟩ := mem_sdiff.mp h
      by_cases hJ : x ∈ J
      · have hne : x ≠ v := fun eq => hv (eq ▸ hxu)
        exact outside (mem_sdiff.mpr ⟨hJ, by simp [hne, hxr]⟩)
      · exact (mem_sdiff.mp (hsub (hx (mem_sdiff.mpr ⟨hxu, hJ⟩)))).1
    · exact ⟨J, keep hj, retain (fun h => (hjv h).elim)⟩

end OMA.R_hypergraph_dualization_R1
