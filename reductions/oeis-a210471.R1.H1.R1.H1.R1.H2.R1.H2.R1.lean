import OMAReductions.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 2200.
-/

namespace OMA.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1100 < m → m ≤ 2200 → m % 2 = 0 → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 → (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B

def H2 : Prop :=
  ∀ m : ℕ, 2200 < m → m % 2 = 0 → (∀ a : ℕ, 3 ≤ a → 4 * m + 4 ≠ 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) % 2 = 1 → (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 1))^[k] (m + 1) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 2200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a210471_R1_H1_R1_H1_R1_H2_R1_H2_R1
