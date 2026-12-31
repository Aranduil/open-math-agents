import OMAReductions.R_arxiv_2610_22875_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_arxiv_2610_22875_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_arxiv_2610_22875

def H1 : Prop :=
  ∀ m n : ℕ, 600 < m → m ≤ 1200 → 4 ≤ n → n ≤ m → 10 ≤ m+n → ∀ G : Configuration m n, Admissible G →
    G.single.card < zarankiewicz m n →
    (∀ a b : Fin n, a ≠ b →
      (G.double.filter fun e => (e.1.1, Equiv.swap a b e.1.2) ∈ G.single ∧
        (e.2.1, Equiv.swap a b e.2.2) ∈ G.single).card +
        2 * (univ.filter fun i => (i,a) ∈ G.single ∧ (i,b) ∈ G.single).card ≤ 2) →
    (∀ a b : Fin m, a ≠ b →
      (G.double.filter fun e => (Equiv.swap a b e.1.1, e.1.2) ∈ G.single ∧
        (Equiv.swap a b e.2.1, e.2.2) ∈ G.single).card +
        2 * (univ.filter fun j => (a,j) ∈ G.single ∧ (b,j) ∈ G.single).card ≤ 2) →
    ∀ r : ℕ, r = (zarankiewicz m n - G.single.card) + (m*n - (occupied G).card) →
      2 ≤ r → zarankiewicz m n + 3*r + 4 ≤ m*n →
      (∀ K : Configuration m n, K.single.card = zarankiewicz m n → NoFourCycle K.single →
      (occupied K).card = K.single.card + 2*K.double.card →
      (∀ e ∈ K.double, (e.1.1,e.2.2) ∈ K.single ∧ (e.2.1,e.1.2) ∉ occupied K ∧
        (∀ s, (e.1.1,s) ∈ occupied K → s ≠ e.1.2 → (e.1.1,s) ∈ K.single) ∧
        (∀ i, (i,e.2.2) ∈ occupied K → i ≠ e.2.1 → (i,e.2.2) ∈ K.single)) →
        (occupied K).card + 3*r + 2 ≤ m*n) →
      ∃ L : Configuration m n, Admissible L ∧ L.single.card = zarankiewicz m n ∧
        m*n ≤ (occupied L).card + 3*r

def H2 : Prop :=
  ∀ m n : ℕ, 1200 < m → 4 ≤ n → n ≤ m → 10 ≤ m+n → ∀ G : Configuration m n, Admissible G →
    G.single.card < zarankiewicz m n →
    (∀ a b : Fin n, a ≠ b →
      (G.double.filter fun e => (e.1.1, Equiv.swap a b e.1.2) ∈ G.single ∧
        (e.2.1, Equiv.swap a b e.2.2) ∈ G.single).card +
        2 * (univ.filter fun i => (i,a) ∈ G.single ∧ (i,b) ∈ G.single).card ≤ 2) →
    (∀ a b : Fin m, a ≠ b →
      (G.double.filter fun e => (Equiv.swap a b e.1.1, e.1.2) ∈ G.single ∧
        (Equiv.swap a b e.2.1, e.2.2) ∈ G.single).card +
        2 * (univ.filter fun j => (a,j) ∈ G.single ∧ (b,j) ∈ G.single).card ≤ 2) →
    ∀ r : ℕ, r = (zarankiewicz m n - G.single.card) + (m*n - (occupied G).card) →
      2 ≤ r → zarankiewicz m n + 3*r + 4 ≤ m*n →
      (∀ K : Configuration m n, K.single.card = zarankiewicz m n → NoFourCycle K.single →
      (occupied K).card = K.single.card + 2*K.double.card →
      (∀ e ∈ K.double, (e.1.1,e.2.2) ∈ K.single ∧ (e.2.1,e.1.2) ∉ occupied K ∧
        (∀ s, (e.1.1,s) ∈ occupied K → s ≠ e.1.2 → (e.1.1,s) ∈ K.single) ∧
        (∀ i, (i,e.2.2) ∈ occupied K → i ≠ e.2.1 → (i,e.2.2) ∈ K.single)) →
        (occupied K).card + 3*r + 2 ≤ m*n) →
      ∃ L : Configuration m n, Admissible L ∧ L.single.card = zarankiewicz m n ∧
        m*n ≤ (occupied L).card + 3*r

theorem main : H1 → H2 → OMA.R_arxiv_2610_22875_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 1200
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2610_22875_R1_H2_R1_H2_R1_H2_R1_H2_R1
