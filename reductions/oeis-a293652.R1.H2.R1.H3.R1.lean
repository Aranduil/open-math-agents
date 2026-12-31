import OMAReductions.R_oeis_a293652_R1_H2_R1

namespace OMA.R_oeis_a293652_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, 6825802920 ≤ p → p < 7053849930 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H2 : Prop :=
  ∀ p : ℕ, 7053849930 ≤ p → p < 7274033250 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H3 : Prop :=
  ∀ p : ℕ, 7274033250 ≤ p → p < 7494216570 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a293652_R1_H2_R1.H3 := by
  intro a1 a2 a3
  intro p hl he hp
  by_cases e1 : p < 7053849930
  · exact a1 p (by omega) (by omega) hp
  by_cases e2 : p < 7274033250
  · exact a2 p (by omega) (by omega) hp
  exact a3 p (by omega) (by omega) hp

end OMA.R_oeis_a293652_R1_H2_R1_H3_R1
