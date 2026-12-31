import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at q = 1200.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1_H4_R1_H2_R1_H2_R1

open OMA.R_Erdos1160_erdos_1160_R1

def H1 : Prop :=
  ∀ q m : ℕ, 600 < q → q ≤ 1200 → Odd q → 9 ≤ q → ¬q.Prime → 5 ≤ m →
    2 ^ (m - 1) < 2 * q → 2 * q < 2 ^ m →
    (¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ q = p ^ 2) →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 3 ≤ p ∧ p < r ∧ q = p * r) →
    (¬ ∃ ps : List ℕ, 3 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) ∧
      (∀ i : Fin ps.length, (ps.take i.1).prod < ps[i]) ∧ q = ps.prod) →
    Erdos1160.g (2 * q) ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ q m : ℕ, 1200 < q → Odd q → 9 ≤ q → ¬q.Prime → 5 ≤ m →
    2 ^ (m - 1) < 2 * q → 2 * q < 2 ^ m →
    (¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ q = p ^ 2) →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 3 ≤ p ∧ p < r ∧ q = p * r) →
    (¬ ∃ ps : List ℕ, 3 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) ∧
      (∀ i : Fin ps.length, (ps.take i.1).prod < ps[i]) ∧ q = ps.prod) →
    Erdos1160.g (2 * q) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 q m hlo
  by_cases h : q ≤ 1200
  · exact h1 q m hlo h
  · exact h2 q m (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1_H4_R1_H2_R1_H2_R1
