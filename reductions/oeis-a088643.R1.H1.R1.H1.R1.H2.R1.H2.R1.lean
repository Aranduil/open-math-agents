import OMAReductions.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1208.
-/

namespace OMA.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a088643 (next build row)

def H1 : Prop :=
  ∀ m : ℕ, 604 < m → m ≤ 1208 → Even m → ¬ (2 * m - 1).Prime →
    ¬ (Nat.findGreatest Nat.Prime (2 * m - 1) - 2).Prime →
    (∀ c : ℕ, 2 ≤ c → c < m → Even c → ¬ (2 * c - 1).Prime →
      (row c).toFinset = Finset.Icc 1 c) →
    (row m).toFinset = Finset.Icc 1 m

def H2 : Prop :=
  ∀ m : ℕ, 1208 < m → Even m → ¬ (2 * m - 1).Prime →
    ¬ (Nat.findGreatest Nat.Prime (2 * m - 1) - 2).Prime →
    (∀ c : ℕ, 2 ≤ c → c < m → Even c → ¬ (2 * c - 1).Prime →
      (row c).toFinset = Finset.Icc 1 c) →
    (row m).toFinset = Finset.Icc 1 m

theorem main : H1 → H2 → OMA.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1208
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a088643_R1_H1_R1_H1_R1_H2_R1_H2_R1
