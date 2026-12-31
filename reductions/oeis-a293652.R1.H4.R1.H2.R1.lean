import OMAReductions.R_oeis_a293652_R1_H4_R1

namespace OMA.R_oeis_a293652_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 12047293080 ≤ p → p < 12236021640 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H2 : Prop :=
  ∀ p : ℕ, 12236021640 ≤ p → p < 12416886510 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H3 : Prop :=
  ∀ p : ℕ, 12416886510 ≤ p → p < 12597751380 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H4 : Prop :=
  ∀ p : ℕ, 12597751380 ≤ p → p < 12770752560 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a293652_R1_H4_R1.H2 := by
  intro a1 a2 a3 a4
  intro p hl he hp
  by_cases e1 : p < 12236021640
  · exact a1 p (by omega) (by omega) hp
  by_cases e2 : p < 12416886510
  · exact a2 p (by omega) (by omega) hp
  by_cases e3 : p < 12597751380
  · exact a3 p (by omega) (by omega) hp
  exact a4 p (by omega) (by omega) hp

end OMA.R_oeis_a293652_R1_H4_R1_H2_R1
