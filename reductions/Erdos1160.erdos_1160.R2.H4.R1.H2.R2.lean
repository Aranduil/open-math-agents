import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1

-- Reduction Erdos1160.erdos_1160.R2.H4.R1.H2.R2 of step Erdos1160.erdos_1160.R2.H4.R1.H2
-- Credit: @wojcik-kacper

/-!
# Reduction Erdos1160.erdos_1160.R2.H4.R1.H2.R2 of Erdos1160.erdos_1160.R2.H4.R1.H2

Splits `Erdos1160.erdos_1160.R2.H4.R1.H2` (`g (2 ^ a * p) ≤ g (2 ^ m)` for `2 ≤ a`,
odd prime `p ≤ 2 ^ a`, `3 ≤ m`, `2 ^ (m - 1) < 2 ^ a * p < 2 ^ m`) into four disjoint
regimes tailored to the elementary `O_2(G)` extension bound combined with the fixed-rank
`2`-group upper bound and Higman's lower bound:

1. `H1`: large-exponent regime `896 ≤ a` with `2 ^ a ≤ p ^ 5` (`5 * m ≥ 6 * a + 1`),
2. `H2`: intermediate-exponent regime `140 ≤ a < 896` with `2 ^ a ≤ p ^ 4` (`4 * m ≥ 5 * a + 1`),
3. `H3`: moderate-exponent regimes `57 ≤ a < 140` with `2 ^ a ≤ p ^ 3`, and `25 ≤ a < 57`
   with `2 ^ a ≤ p ^ 2`,
4. `H4`: remaining small-exponent or very-small-prime cases (`a < 25`, or `p` below the
   corresponding root threshold of `2 ^ a`).
-/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R2

def H1 : Prop :=
  ∀ a p m : ℕ, 896 ≤ a → p.Prime → Odd p → 2 ^ a ≤ p ^ 5 → p ≤ 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ a p m : ℕ, 140 ≤ a → a < 896 → p.Prime → Odd p → 2 ^ a ≤ p ^ 4 → p ≤ 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

def H3 : Prop :=
  ∀ a p m : ℕ,
    ((57 ≤ a ∧ a < 140 ∧ 2 ^ a ≤ p ^ 3) ∨ (25 ≤ a ∧ a < 57 ∧ 2 ^ a ≤ p ^ 2)) →
    p.Prime → Odd p → p ≤ 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

def H4 : Prop :=
  ∀ a p m : ℕ, 2 ≤ a → p.Prime → Odd p → p ≤ 2 ^ a →
    (a < 25 ∨ (a < 57 ∧ p ^ 2 < 2 ^ a) ∨ (a < 140 ∧ p ^ 3 < 2 ^ a) ∨
      (a < 896 ∧ p ^ 4 < 2 ^ a) ∨ p ^ 5 < 2 ^ a) →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4 a p m ha hp hodd hle hm hlo hhi
  by_cases ha896 : 896 ≤ a
  · by_cases hp5 : 2 ^ a ≤ p ^ 5
    · exact h1 a p m ha896 hp hodd hp5 hle hm hlo hhi
    · exact h4 a p m ha hp hodd hle (Or.inr (Or.inr (Or.inr (Or.inr (Nat.lt_of_not_ge hp5))))) hm hlo hhi
  by_cases ha140 : 140 ≤ a
  · by_cases hp4 : 2 ^ a ≤ p ^ 4
    · exact h2 a p m ha140 (Nat.lt_of_not_ge ha896) hp hodd hp4 hle hm hlo hhi
    · exact h4 a p m ha hp hodd hle (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.lt_of_not_ge ha896, Nat.lt_of_not_ge hp4⟩)))) hm hlo hhi
  by_cases ha57 : 57 ≤ a
  · by_cases hp3 : 2 ^ a ≤ p ^ 3
    · exact h3 a p m (Or.inl ⟨ha57, Nat.lt_of_not_ge ha140, hp3⟩) hp hodd hle hm hlo hhi
    · exact h4 a p m ha hp hodd hle (Or.inr (Or.inr (Or.inl ⟨Nat.lt_of_not_ge ha140, Nat.lt_of_not_ge hp3⟩))) hm hlo hhi
  by_cases ha25 : 25 ≤ a
  · by_cases hp2 : 2 ^ a ≤ p ^ 2
    · exact h3 a p m (Or.inr ⟨ha25, Nat.lt_of_not_ge ha57, hp2⟩) hp hodd hle hm hlo hhi
    · exact h4 a p m ha hp hodd hle (Or.inr (Or.inl ⟨Nat.lt_of_not_ge ha57, Nat.lt_of_not_ge hp2⟩)) hm hlo hhi
  exact h4 a p m ha hp hodd hle (Or.inl (Nat.lt_of_not_ge ha25)) hm hlo hhi

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R2
