import OMAReductions.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k x : ℕ, 600 < k → k ≤ 1200 → 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

def H2 : Prop :=
  ∀ k x : ℕ, 1200 < k → 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k x hlo
  by_cases h : k ≤ 1200
  · exact h1 k x hlo h
  · exact h2 k x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1_H2_R1
