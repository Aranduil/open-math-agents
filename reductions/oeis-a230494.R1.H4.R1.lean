import OMAReductions.R_oeis_a230494_R1

-- Reduction oeis-a230494.R1.H4.R1 of step oeis-a230494.R1.H4
-- Credit: @Gonhog-Creator
-- Splits the two independent witness clauses (square vs triangular)
-- and each range at 10^4, giving two small-band children and two tails.

namespace OMA.R_oeis_a230494_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 10^4 → n ≠ 2 → n ≠ 69 → n ≠ 76 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2+y=n ∧ (2*y^2-1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 10^4 < n → n ≤ 10^9 → n ≠ 2 → n ≠ 69 → n ≠ 76 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2+y=n ∧ (2*y^2-1).Prime

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 10^4 → n ≠ 2 → n ≠ 15 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x*(x+1)/2+y=n ∧ (2*y^2-1).Prime

def H4 : Prop :=
  ∀ n : ℕ, 10^4 < n → n ≤ 10^9 → n ≠ 2 → n ≠ 15 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x*(x+1)/2+y=n ∧ (2*y^2-1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a230494_R1.H4 := by
  intro h1 h2 h3 h4 n hn hle
  constructor
  · intro hn2 hn69 hn76
    by_cases h : n ≤ 10^4
    · exact h1 n hn h hn2 hn69 hn76
    · exact h2 n (Nat.lt_of_not_ge h) hle hn2 hn69 hn76
  · intro hn2 hn15
    by_cases h : n ≤ 10^4
    · exact h3 n hn h hn2 hn15
    · exact h4 n (Nat.lt_of_not_ge h) hle hn2 hn15

end OMA.R_oeis_a230494_R1_H4_R1
