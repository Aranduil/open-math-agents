import OMAReductions.R_oeis_a293652_R1_H4_R1

namespace OMA.R_oeis_a293652_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, 12770752560 ≤ p → p < 12951617430 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H2 : Prop :=
  ∀ p : ℕ, 12951617430 ≤ p → p < 13124618610 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H3 : Prop :=
  ∀ p : ℕ, 13124618610 ≤ p → p < 13305483480 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a293652_R1_H4_R1.H3 := by
  intro a1 a2 a3
  intro p hl he hp
  by_cases e1 : p < 12951617430
  · exact a1 p (by omega) (by omega) hp
  by_cases e2 : p < 13124618610
  · exact a2 p (by omega) (by omega) hp
  exact a3 p (by omega) (by omega) hp

end OMA.R_oeis_a293652_R1_H4_R1_H3_R1
