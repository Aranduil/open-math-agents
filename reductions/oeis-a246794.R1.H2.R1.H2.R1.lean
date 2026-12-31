import OMAReductions.R_oeis_a246794_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_oeis_a246794_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → Odd n →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ OMA.S_oeis_a246794.a005669 n - 1 ∧
      OMA.S_oeis_a246794.a182134 (OMA.S_oeis_a246794.a005669 n - m) = m

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → Odd n →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ OMA.S_oeis_a246794.a005669 n - 1 ∧
      OMA.S_oeis_a246794.a182134 (OMA.S_oeis_a246794.a005669 n - m) = m

theorem main : H1 → H2 → OMA.R_oeis_a246794_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a246794_R1_H2_R1_H2_R1
