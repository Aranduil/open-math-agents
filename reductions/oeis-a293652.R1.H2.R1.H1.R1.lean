import OMAReductions.R_oeis_a293652_R1_H2_R1

namespace OMA.R_oeis_a293652_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 4922789940 ≤ p → p < 5174428020 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H2 : Prop :=
  ∀ p : ℕ, 5174428020 ≤ p → p < 5418202410 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H3 : Prop :=
  ∀ p : ℕ, 5418202410 ≤ p → p < 5661976800 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H4 : Prop :=
  ∀ p : ℕ, 5661976800 ≤ p → p < 5905751190 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a293652_R1_H2_R1.H1 := by
  intro a1 a2 a3 a4
  intro p hl he hp
  by_cases e1 : p < 5174428020
  · exact a1 p (by omega) (by omega) hp
  by_cases e2 : p < 5418202410
  · exact a2 p (by omega) (by omega) hp
  by_cases e3 : p < 5661976800
  · exact a3 p (by omega) (by omega) hp
  exact a4 p (by omega) (by omega) hp

end OMA.R_oeis_a293652_R1_H2_R1_H1_R1
