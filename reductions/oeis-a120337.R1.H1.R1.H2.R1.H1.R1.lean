import OMAReductions.R_oeis_a120337_R1_H1_R1_H2_R1

/-!
Bisect H1 band (301, 602] at r = 451.
-/

namespace OMA.R_oeis_a120337_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a120337

def H1 : Prop :=
  ∀ r : ℕ, 301 < r → r ≤ 451 → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        Nat.choose
          (((Finset.range p).filter (fun k => 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k)).card)
          r : ℕ) : ℝ) / (Nat.primeCounting x : ℝ) ≤
      (1 / 2 : ℝ) ^ r / (r.factorial : ℝ) + ε

def H2 : Prop :=
  ∀ r : ℕ, 451 < r → r ≤ 602 → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        Nat.choose
          (((Finset.range p).filter (fun k => 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k)).card)
          r : ℕ) : ℝ) / (Nat.primeCounting x : ℝ) ≤
      (1 / 2 : ℝ) ^ r / (r.factorial : ℝ) + ε

theorem main : H1 → H2 → OMA.R_oeis_a120337_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 451
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a120337_R1_H1_R1_H2_R1_H1_R1
