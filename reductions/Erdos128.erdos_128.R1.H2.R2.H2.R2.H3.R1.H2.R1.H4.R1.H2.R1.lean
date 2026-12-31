import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H4.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3), Nonempty V → let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {x | c x = i}
    let p := fun i => (P i).ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let e := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ n ≤ 2 * (N x ∪ N y).ncard
    G.CliqueFree 3 → (∀ x y, G.Adj x y → c x ≠ c y) →
    (∀ x y, c x ≠ c y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    12 ≤ n → 3 * n ^ 2 < 25 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ x, c x = 2 → (∃ y, c y = 0 ∧ G.Adj y x) ∧ (∃ y, c y = 1 ∧ G.Adj y x)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * e (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * G.edgeSet.ncard →
    (∃ w : Fin 6 → V, (∀ i, (c (w i)).val = i.val % 3) ∧
      (∀ i, G.Adj (w i) (w (i+1))) ∧
      (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) ∧
      (∀ x, {i : Fin 6 | G.Adj x (w i)}.ncard ≤ 2) ∧ ∑ i, d (w i) ≤ 2 * n) →
    (∀ x y, A x y →
      500 * (N x ∩ N y).ncard < 109 * n ∧
      (N y \ N x).ncard * n ^ 2 < 25 * (n - 2 * d x) * e (N x ∪ N y)) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * e S) →
    (∃ x y, A x y ∧ c x = c y) → (∃ x z, A x z ∧ c x ≠ c z) →
    (∃ x y z, A x y ∧ A x z ∧ c x = c y ∧ c x ≠ c z ∧ ¬ G.Adj y z) →
    (∀ x y z, A x y → A x z → c x = c y → c x ≠ c z → ¬ G.Adj y z) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * e S ≤ n ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3), ¬ Nonempty V → let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {x | c x = i}
    let p := fun i => (P i).ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let e := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ n ≤ 2 * (N x ∪ N y).ncard
    G.CliqueFree 3 → (∀ x y, G.Adj x y → c x ≠ c y) →
    (∀ x y, c x ≠ c y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    12 ≤ n → 3 * n ^ 2 < 25 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ x, c x = 2 → (∃ y, c y = 0 ∧ G.Adj y x) ∧ (∃ y, c y = 1 ∧ G.Adj y x)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * e (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * G.edgeSet.ncard →
    (∃ w : Fin 6 → V, (∀ i, (c (w i)).val = i.val % 3) ∧
      (∀ i, G.Adj (w i) (w (i+1))) ∧
      (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) ∧
      (∀ x, {i : Fin 6 | G.Adj x (w i)}.ncard ≤ 2) ∧ ∑ i, d (w i) ≤ 2 * n) →
    (∀ x y, A x y →
      500 * (N x ∩ N y).ncard < 109 * n ∧
      (N y \ N x).ncard * n ^ 2 < 25 * (n - 2 * d x) * e (N x ∪ N y)) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * e S) →
    (∃ x y, A x y ∧ c x = c y) → (∃ x z, A x z ∧ c x ≠ c z) →
    (∃ x y z, A x y ∧ A x z ∧ c x = c y ∧ c x ≠ c z ∧ ¬ G.Adj y z) →
    (∀ x y z, A x y → A x z → c x = c y → c x ≠ c z → ¬ G.Adj y z) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * e S ≤ n ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G c
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G c hc
  · exact @h2 V _inst1 G c hc

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1_H2_R1
