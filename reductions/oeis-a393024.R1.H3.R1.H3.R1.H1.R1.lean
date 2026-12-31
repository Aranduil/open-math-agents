import OMAReductions.R_oeis_a393024_R1_H3_R1_H3_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_oeis_a393024_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 150 → 9882673 < q → r ≤ 2 * q →
    ∃ h : ℕ, h ≤ 32 ∧ (∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = r + h * (2 * q - h))

def H2 : Prop :=
  ∀ q r : ℕ, 150 < q → q ≤ 300 → 9882673 < q → r ≤ 2 * q →
    ∃ h : ℕ, h ≤ 32 ∧ (∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = r + h * (2 * q - h))

theorem main : H1 → H2 → OMA.R_oeis_a393024_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 q r hhi
  by_cases h : q ≤ 150
  · exact h1 q r h
  · exact h2 q r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a393024_R1_H3_R1_H3_R1_H1_R1
