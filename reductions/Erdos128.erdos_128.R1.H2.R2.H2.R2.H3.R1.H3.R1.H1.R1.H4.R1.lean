import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H1.R1.H4.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H3.R1.H1.R1.H4
-- Credit: @adavidzh

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ v, 25 * d v < 8 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      25 * (N u ∪ N w).ncard < 16 * n ∧ 50 * C.ncard < 7 * n ∧
      9 * n < 50 * A.ncard ∧ 9 * n < 50 * B.ncard ∧
      2 * n ^ 2 < 25 * (n - (N u ∪ N w).ncard - C.ncard) ^ 2 ∧
      ¬ (G.induce R).Colorable 3 ∧ 11 ≤ R.ncard ∧ 5 ≤ eW R ∧
      11 * n ^ 2 < 1800 * eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ Nonempty V → let n := Fintype.card V
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let eW : Set V → ℕ := fun W => (G.induce W).edgeSet.ncard
    G.CliqueFree 3 → 22 ≤ n → n ^ 2 < 9 * e → 8 * e ≤ n ^ 2 →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * (n - I.ncard) ^ 2 < 25 * eW Iᶜ ∧ 2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (∀ v, 25 * d v < 8 * n) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧ 2 * (n - d x - d y) ^ 2 < 25 * eW (N x ∪ N y)ᶜ) →
    (∃ u w, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard) →
    (∀ u w, u ≠ w → ¬ G.Adj u w → n ≤ 2 * (N u ∪ N w).ncard →
      let A := N u \ N w; let B := N w \ N u; let C := N u ∩ N w; let R := (N u ∪ N w)ᶜ
      25 * (N u ∪ N w).ncard < 16 * n ∧ 50 * C.ncard < 7 * n ∧
      9 * n < 50 * A.ncard ∧ 9 * n < 50 * B.ncard ∧
      2 * n ^ 2 < 25 * (n - (N u ∪ N w).ncard - C.ncard) ^ 2 ∧
      ¬ (G.induce R).Colorable 3 ∧ 11 ≤ R.ncard ∧ 5 ≤ eW R ∧
      11 * n ^ 2 < 1800 * eW R ∧ n ^ 2 < 50 * eW (A ∪ B)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * eW V' ≤ n ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G hc
  · exact @h2 V _inst1 G hc

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1
