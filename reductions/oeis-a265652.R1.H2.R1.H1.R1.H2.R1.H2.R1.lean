import OMAReductions.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 20984.
-/

namespace OMA.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 10492 < m → m ≤ 20984 → m % 2 = 1 →
    (¬ ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = m + 1) →
    (¬ ∃ d t n k : ℕ, 1 < d ∧ 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      d.Coprime n ∧ d.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = t + 1 ∧
      (∑ a ∈ d.divisors, a) * t = m) →
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 1 < n.gcd k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) =
        m + ∑ a ∈ (n.gcd k).divisors, a

def H2 : Prop :=
  ∀ m : ℕ, 20984 < m → m % 2 = 1 →
    (¬ ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = m + 1) →
    (¬ ∃ d t n k : ℕ, 1 < d ∧ 1 ≤ k ∧ k ≤ n ∧ n.Coprime k ∧
      d.Coprime n ∧ d.Coprime k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) = t + 1 ∧
      (∑ a ∈ d.divisors, a) * t = m) →
    ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ 1 < n.gcd k ∧
      (∑ a ∈ n.divisors, a) + (∑ a ∈ k.divisors, a) =
        m + ∑ a ∈ (n.gcd k).divisors, a

theorem main : H1 → H2 → OMA.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 20984
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1_H2_R1
