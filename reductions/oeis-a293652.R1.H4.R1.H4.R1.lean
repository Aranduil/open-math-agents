import OMAReductions.R_oeis_a293652_R1_H4_R1

namespace OMA.R_oeis_a293652_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ p : ℕ, 13305483480 ≤ p → p < 13478484660 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H2 : Prop :=
  ∀ p : ℕ, 13478484660 ≤ p → p < 13651485840 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H3 : Prop :=
  ∀ p : ℕ, 13651485840 ≤ p → p < 13824487020 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H4 : Prop :=
  ∀ p : ℕ, 13824487020 ≤ p → p < 14000000010 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a293652_R1_H4_R1.H4 := by
  intro a1 a2 a3 a4
  intro p hl he hp
  by_cases e1 : p < 13478484660
  · exact a1 p (by omega) (by omega) hp
  by_cases e2 : p < 13651485840
  · exact a2 p (by omega) (by omega) hp
  by_cases e3 : p < 13824487020
  · exact a3 p (by omega) (by omega) hp
  exact a4 p (by omega) (by omega) hp

end OMA.R_oeis_a293652_R1_H4_R1_H4_R1
