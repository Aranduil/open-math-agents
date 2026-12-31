import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1

/-!
# `s = 20` (`C_5 + C_5` unique `L`-graph): split by `|N_R(0)| ∈ {5, 6, 7, 8}`
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-- `s = 20` with `|N_R(0)| = 5`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, (L.filter (G.Adj v)).card = 2) →
    (R.filter (G.Adj 0)).card = 5 →
    (∀ v ∈ L, 5 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 20 →
    False

/-- `s = 20` with `|N_R(0)| = 6`. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, (L.filter (G.Adj v)).card = 2) →
    (R.filter (G.Adj 0)).card = 6 →
    (∀ v ∈ L, 5 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 20 →
    False

/-- `s = 20` with `|N_R(0)| = 7`. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, (L.filter (G.Adj v)).card = 2) →
    (R.filter (G.Adj 0)).card = 7 →
    (∀ v ∈ L, 5 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 20 →
    False

/-- `s = 20` with `|N_R(0)| = 8`. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, (L.filter (G.Adj v)).card = 2) →
    (R.filter (G.Adj 0)).card = 8 →
    (∀ v ∈ L, 5 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      8 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∀ x ∈ L, ∀ y ∈ L, G.Adj x y → (R.filter (fun u => G.Adj x u ∧ G.Adj y u)).card ≤ 3) →
    (∃ x ∈ M7, 8 ≤ (R.filter (fun u => G.Adj 0 u ∨ G.Adj x u)).card) →
    (∀ v1 ∈ L, ∀ v2 ∈ L, v1 ≠ v2 → (∃ S ⊆ L, v1 ∈ S ∧ v2 ∈ S ∧ Gᶜ.IsNClique 4 S) →
      8 ≤ (R.filter (fun u => G.Adj v1 u ∨ G.Adj v2 u)).card) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 20 →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 G _ hK4 hI5 L M7 R noTri outR h01 h02 h12 h0M hL2 hR0 hR5
    hM7 hdegR hcrossR hEdge hex_x hI4cov h20
  have ha : (R.filter (G.Adj 0)).card = 5 ∨ (R.filter (G.Adj 0)).card = 6 ∨
      (R.filter (G.Adj 0)).card = 7 ∨ (R.filter (G.Adj 0)).card = 8 := by omega
  rcases ha with ha5 | ha6 | ha7 | ha8
  · exact @h1 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hL2 ha5 hR5 hM7 hdegR hcrossR
      hEdge hex_x hI4cov h20
  · exact @h2 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hL2 ha6 hR5 hM7 hdegR hcrossR
      hEdge hex_x hI4cov h20
  · exact @h3 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hL2 ha7 hR5 hM7 hdegR hcrossR
      hEdge hex_x hI4cov h20
  · exact @h4 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hL2 ha8 hR5 hM7 hdegR hcrossR
      hEdge hex_x hI4cov h20

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
