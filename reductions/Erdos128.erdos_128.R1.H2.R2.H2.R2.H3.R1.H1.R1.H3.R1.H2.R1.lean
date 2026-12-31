import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H3.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧
      (∀ x' y', G.Adj x' y' → d x' + d y' ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧
      (∀ a ∈ N x, d a ≤ d y) ∧ (∀ b ∈ N y, d b ≤ d x) ∧
      ¬ (G.induce (N x ∪ N y)ᶜ).Colorable 3 ∧
      11 ≤ (N x ∪ N y)ᶜ.ncard ∧
      23 * (d x + d y) < 14 * n ∧
      n ^ 2 < 50 * eW (N x ∪ N y) ∧ 225 * eW (N x ∪ N y) < 7 * n ^ 2 ∧
      4 * n ^ 2 < 575 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 3 ∧
      11 ≤ (N u ∪ N w)ᶜ.ncard ∧
      23 * (N u ∪ N w).ncard < 14 * n ∧
      1000 * (N u ∩ N w).ncard < 175 * n ∧
      n ^ 2 < 50 * eW ((N u \ N w) ∪ (N w \ N u)) ∧
      225 * eW ((N u \ N w) ∪ (N w \ N u)) < 7 * n ^ 2 ∧
      n ^ 2 < 250 * eW (N u ∪ N w)ᶜ) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∃ x y, G.Adj x y ∧ n < 2 * (d x + d y) ∧
      (∀ x' y', G.Adj x' y' → d x' + d y' ≤ d x + d y) ∧
      (∑ v, d v ^ 2) ≤ (d x + d y) * e ∧
      (∀ a ∈ N x, d a ≤ d y) ∧ (∀ b ∈ N y, d b ≤ d x) ∧
      ¬ (G.induce (N x ∪ N y)ᶜ).Colorable 3 ∧
      11 ≤ (N x ∪ N y)ᶜ.ncard ∧
      23 * (d x + d y) < 14 * n ∧
      n ^ 2 < 50 * eW (N x ∪ N y) ∧ 225 * eW (N x ∪ N y) < 7 * n ^ 2 ∧
      4 * n ^ 2 < 575 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      ¬ (G.induce (N u ∪ N w)ᶜ).Colorable 3 ∧
      11 ≤ (N u ∪ N w)ᶜ.ncard ∧
      23 * (N u ∪ N w).ncard < 14 * n ∧
      1000 * (N u ∩ N w).ncard < 175 * n ∧
      n ^ 2 < 50 * eW ((N u \ N w) ∪ (N w \ N u)) ∧
      225 * eW ((N u \ N w) ∪ (N w \ N u)) < 7 * n ^ 2 ∧
      n ^ 2 < 250 * eW (N u ∪ N w)ᶜ) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1
