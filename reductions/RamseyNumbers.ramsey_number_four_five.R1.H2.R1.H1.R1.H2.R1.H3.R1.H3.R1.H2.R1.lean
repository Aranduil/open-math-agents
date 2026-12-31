import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2

/-!
# Sparse minimum-degree-two regime (`s ∈ {26, 28}`): split `s = 26` vs `s = 28`
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-- `s = 26` (24 `L`-graphs, 75 orbits). -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 26 →
    False

/-- `s = 28` (60 `L`-graphs, 147 orbits). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 28 →
    False

theorem main : H1 → H2 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 G _ hK4 hI5 L M7 R noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL
    hM7 hdegR hcrossR hEdge hex_x hI4cov hcases
  rcases hcases with h26 | h28
  · exact @h1 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcrossR
      hEdge hex_x hI4cov h26
  · exact @h2 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcrossR
      hEdge hex_x hI4cov h28

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
