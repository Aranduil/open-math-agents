import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at base = 1200.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ base exponent scale numer denom core : ℕ, 600 < base → base ≤ 1200 → 1 < base → 1 < exponent → ¬ 2 ∣ exponent →
    Odd base → (base + exponent) % 4 = 0 → ¬ IsSquare base → base % 4 = 3 →
    ((base + exponent) % 3 = 0 ∨ (base + exponent) % 3 = 1) →
    ((base + exponent) % 5 = 0 ∨ (base + exponent) % 5 = 1 ∨ (base + exponent) % 5 = 4) →
    1 < scale → 0 < core → scale ^ 2 * core = exponent → scale * denom = base ^ (exponent / 2) →
    numer.Coprime denom → base.Coprime core → (∀ prime : ℕ, prime.Prime → prime ∣ base → prime ∣ denom) →
    (¬ IsSquare exponent ∨ ¬ IsPrimePow base) → IsSquare (base : ZMod core) →
    IsSquare (core : ZMod base) → numer ^ 2 ≠ base * denom ^ 2 + core

def H2 : Prop :=
  ∀ base exponent scale numer denom core : ℕ, 1200 < base → 1 < base → 1 < exponent → ¬ 2 ∣ exponent →
    Odd base → (base + exponent) % 4 = 0 → ¬ IsSquare base → base % 4 = 3 →
    ((base + exponent) % 3 = 0 ∨ (base + exponent) % 3 = 1) →
    ((base + exponent) % 5 = 0 ∨ (base + exponent) % 5 = 1 ∨ (base + exponent) % 5 = 4) →
    1 < scale → 0 < core → scale ^ 2 * core = exponent → scale * denom = base ^ (exponent / 2) →
    numer.Coprime denom → base.Coprime core → (∀ prime : ℕ, prime.Prime → prime ∣ base → prime ∣ denom) →
    (¬ IsSquare exponent ∨ ¬ IsPrimePow base) → IsSquare (base : ZMod core) →
    IsSquare (core : ZMod base) → numer ^ 2 ≠ base * denom ^ 2 + core

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 base exponent scale numer denom core hlo
  by_cases h : base ≤ 1200
  · exact h1 base exponent scale numer denom core hlo h
  · exact h2 base exponent scale numer denom core (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
