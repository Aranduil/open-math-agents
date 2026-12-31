import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (w : Fin 6 → V), Nonempty V → let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | c v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let E : Set V → ℕ := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → (∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ u v, c u ≠ c v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z) →
    12 ≤ n → 3*n^2 < 25*e → 5*e < n^2 →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ S, (G.induce S).Colorable 2 → 5*S.ncard < 4*n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5*p 2 →
    (∀ v, c v = 2 → (∃ u, c u = 0 ∧ G.Adj u v) ∧ (∃ u, c u = 1 ∧ G.Adj u v)) →
    (∀ i j, i ≠ j → p j*n^2 < 25*(n-2*p i)*E (P i ∪ P j)) →
    n*p 2 < 5*(n-2*p 0)*(n-2*p 1) →
    n^3*(n-p 0) < 50*p 0*(n-2*p 0)*e →
    (∀ i, (c (w i)).val = i.val % 3) →
    (∀ i, G.Adj (w i) (w (i+1))) →
    (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) →
    (∀ u, {i | G.Adj u (w i)}.ncard ≤ 2) →
    (∀ u v, c u = c v → 2*(N u ∪ N v).ncard < n) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → n ≤ 2*(N u ∪ N v).ncard →
      50*(N u ∩ N v).ncard < 11*n) →
    5*(∑ i, d (w i)) < 9*n →
    (∃ i, 10*d (w i) < 3*n) →
    (∀ i, 2*(N (w i) ∪ N (w (i+2))).ncard < n) →
    (∃ u v, c u ≠ c v ∧ ¬ G.Adj u v ∧ n ≤ 2*(N u ∪ N v).ncard ∧
      0 < (N u ∩ N v).ncard ∧
      let A := N u \ N v
      let B := N v \ N u
      B.ncard*n^2 < 25*(n-2*d u)*E (A ∪ B) ∧
      A.ncard*n^2 < 25*(n-2*d v)*E (A ∪ B)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (w : Fin 6 → V), ¬ Nonempty V → let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {v | c v = i}
    let p : Fin 3 → ℕ := fun i => (P i).ncard
    let N := G.neighborSet
    let d : V → ℕ := fun v => (N v).ncard
    let E : Set V → ℕ := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    G.CliqueFree 3 → (∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ u v, c u ≠ c v → ¬ G.Adj u v → ∃ z, G.Adj u z ∧ G.Adj v z) →
    12 ≤ n → 3*n^2 < 25*e → 5*e < n^2 →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ S, (G.induce S).Colorable 2 → 5*S.ncard < 4*n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5*p 2 →
    (∀ v, c v = 2 → (∃ u, c u = 0 ∧ G.Adj u v) ∧ (∃ u, c u = 1 ∧ G.Adj u v)) →
    (∀ i j, i ≠ j → p j*n^2 < 25*(n-2*p i)*E (P i ∪ P j)) →
    n*p 2 < 5*(n-2*p 0)*(n-2*p 1) →
    n^3*(n-p 0) < 50*p 0*(n-2*p 0)*e →
    (∀ i, (c (w i)).val = i.val % 3) →
    (∀ i, G.Adj (w i) (w (i+1))) →
    (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) →
    (∀ u, {i | G.Adj u (w i)}.ncard ≤ 2) →
    (∀ u v, c u = c v → 2*(N u ∪ N v).ncard < n) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → n ≤ 2*(N u ∪ N v).ncard →
      50*(N u ∩ N v).ncard < 11*n) →
    5*(∑ i, d (w i)) < 9*n →
    (∃ i, 10*d (w i) < 3*n) →
    (∀ i, 2*(N (w i) ∪ N (w (i+2))).ncard < n) →
    (∃ u v, c u ≠ c v ∧ ¬ G.Adj u v ∧ n ≤ 2*(N u ∪ N v).ncard ∧
      0 < (N u ∩ N v).ncard ∧
      let A := N u \ N v
      let B := N v \ N u
      B.ncard*n^2 < 25*(n-2*d u)*E (A ∪ B) ∧
      A.ncard*n^2 < 25*(n-2*d v)*E (A ∪ B)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 G c w
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 G c w hc
  · exact @h2 V _inst1 G c w hc

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
