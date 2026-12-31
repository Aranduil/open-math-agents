import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1

/-!
# Sparse minimum-degree-two regime (`s ∈ {20, 22, 24}`): split `s = 20`, `s = 22`, `s = 24`

On `s = 20` (`C_5 + C_5` unique up to isomorphism), attaches:
- `∀ v ∈ L, (L.filter (G.Adj v)).card = 2` (2-regularity in `L`), and
- `∀ v ∈ L, 5 ≤ (R.filter (G.Adj v)).card`.
-/

open SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-- `s = 20` (`C_5 + C_5` unique `L`-graph, 1 orbit) with 2-regularity on `L` and `5 ≤ deg_R(v)`. -/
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
    (5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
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

/-- `s = 22` (1 unique `L`-graph, 2 orbits). -/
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
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 22 →
    False

/-- `s = 24` (7 `L`-graphs, 19 orbits). -/
def H3 : Prop :=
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
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 24 →
    False

theorem main : H1 → H2 → H3 →
    OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 G _ hK4 hI5 L M7 R noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL
    hM7 hdegR hcrossR hEdge hex_x hI4cov hcases
  rcases hcases with h20 | h22 | h24
  · have hLc : L.card = 10 := by decide
    have hdis : Disjoint L R := by
      refine Finset.disjoint_left.mpr fun v hvL hvR => ?_
      have h1' := (Finset.mem_filter.mp hvL).2
      have h2' := (Finset.mem_filter.mp hvR).2
      omega
    have hcov : L ∪ R = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, L, R, Finset.mem_filter, true_and]
      omega
    have hL2 : ∀ v ∈ L, (L.filter (G.Adj v)).card = 2 := by
      intro v hv
      by_contra hne
      have hge3 : 3 ≤ (L.filter (G.Adj v)).card := by have := (hdegL v hv).1; omega
      have hrest : 18 ≤ ∑ w ∈ L.erase v, (L.filter (G.Adj w)).card := by
        calc 18 = ∑ _w ∈ L.erase v, 2 := by rw [Finset.sum_const, Finset.card_erase_of_mem hv, hLc]; rfl
          _ ≤ _ := Finset.sum_le_sum fun w hw => (hdegL w (Finset.mem_of_mem_erase hw)).1
      rw [← Finset.add_sum_erase _ _ hv] at h20
      omega
    have hR5 : ∀ v ∈ L, 5 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v := by
      intro v hv
      have hdv : G.degree v = (L.filter (G.Adj v)).card + (R.filter (G.Adj v)).card := by
        rw [← G.card_neighborFinset_eq_degree]
        have hm : G.neighborFinset v = L.filter (G.Adj v) ∪ R.filter (G.Adj v) := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
          have hx : x ∈ L ∪ R := hcov ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hx with hx | hx <;> tauto
        rw [hm, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis)]
      have h2 := hL2 v hv
      have hcr := hcrossL v hv
      exact ⟨by omega, hcr.2.1, hcr.2.2⟩
    exact @h1 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hL2 hR0 hR5 hM7 hdegR hcrossR
      hEdge hex_x hI4cov h20
  · exact @h2 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcrossR
      hEdge hex_x hI4cov h22
  · exact @h3 G _ hK4 hI5 noTri outR h01 h02 h12 h0M hdegL hR0 hcrossL hM7 hdegR hcrossR
      hEdge hex_x hI4cov h24

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
