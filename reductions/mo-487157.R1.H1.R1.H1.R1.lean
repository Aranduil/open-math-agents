import OMAReductions.R_mo_487157_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_mo_487157_R1_H1_R1_H1_R1

open OMA.S_mo_487157

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → ∀ (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    ∀ i, Straight (t i)

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → ∀ (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    ∀ i, Straight (t i)

theorem main : H1 → H2 → OMA.R_mo_487157_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_487157_R1_H1_R1_H1_R1
