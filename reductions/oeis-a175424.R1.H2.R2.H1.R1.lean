import OMAReductions.R_oeis_a175424_R1_H2_R2

/-!
Split H1 at e = 300.
-/

namespace OMA.R_oeis_a175424_R1_H2_R2_H1_R1

open OMA.S_oeis_a175424

def H1 : Prop :=
  ∀ e : ℕ, e ≤ 300 → (∃ i j k l : ℕ, e = 2^i * 3^j * 5^k * 7^l) →
    100000000 < e → ¬ 2500 ∣ e → (∀ i < 160, 2^e / 10^i % 10 ≠ 0) →
    (∃ t : ℕ, step^[t] (2^e) < 10) → ∃ t ≤ 3, step^[t] (2^e) < 10

def H2 : Prop :=
  ∀ e : ℕ, 300 < e → (∃ i j k l : ℕ, e = 2^i * 3^j * 5^k * 7^l) →
    100000000 < e → ¬ 2500 ∣ e → (∀ i < 160, 2^e / 10^i % 10 ≠ 0) →
    (∃ t : ℕ, step^[t] (2^e) < 10) → ∃ t ≤ 3, step^[t] (2^e) < 10

theorem main : H1 → H2 → OMA.R_oeis_a175424_R1_H2_R2.H1 := by
  intro h1 h2 e
  by_cases h : e ≤ 300
  · exact h1 e h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a175424_R1_H2_R2_H1_R1
