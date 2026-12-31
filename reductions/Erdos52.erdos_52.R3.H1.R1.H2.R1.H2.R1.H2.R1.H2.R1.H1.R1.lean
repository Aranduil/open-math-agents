import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at m = 454.
-/

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ m : ℕ, 303 < m → m ≤ 454 → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ 2 < 8 * ((A ×ˢ A).filter (fun p =>
      A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
    (A + A).card < (A * A).card →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

def H2 : Prop :=
  ∀ m : ℕ, 454 < m → m ≤ 606 → ∃ D : ℕ, 1 ≤ D ∧ ∀ A : Finset ℕ,
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A + A).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤ addEnergy A A ^ 2 →
    A.card ^ 2 < 8 * ((A ×ˢ A).filter (fun p =>
      A.card < ((A ×ˢ A).filter (fun q => q.1 * q.2 = p.1 * p.2)).card ^ m)).card →
    (A + A).card < (A * A).card →
    A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 454
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
