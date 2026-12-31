import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2 hiding H1 H2 main
open OMA.S_wp_erdos_mollin_walsh_conjecture

def H1 : Prop :=
  ∀ d : ℕ, 600 < d → d ≤ 1200 → d.Prime → d%8=7 → d ≠ 39028039587479 →
    (∃ u v : ℕ, 0<v ∧ u^2=2+d*v^2) →
    (∀ u v : ℕ, u^2=2+d*v^2 → d ∣ v) →
    ∃ u z p : ℕ, 0<z ∧ u^2=2+d^3*z^2 ∧ p.Prime ∧ Odd p ∧
      (p:ℤ) ∣ (u:ℤ)^2-1 ∧ ¬(p:ℤ)^2 ∣ (u:ℤ)^2-1 ∧
      ∀ q : ℕ, q.Prime → Odd q → q ∣ (p+1)/4 →
        ∀ c : Pell.Solution₁ (d:ℤ), 0<c.x → 0<c.y →
          c.y < (u:ℤ)*(d*z) → (c^q).x ≠ (u:ℤ)^2-1

def H2 : Prop :=
  ∀ d : ℕ, 1200 < d → d.Prime → d%8=7 → d ≠ 39028039587479 →
    (∃ u v : ℕ, 0<v ∧ u^2=2+d*v^2) →
    (∀ u v : ℕ, u^2=2+d*v^2 → d ∣ v) →
    ∃ u z p : ℕ, 0<z ∧ u^2=2+d^3*z^2 ∧ p.Prime ∧ Odd p ∧
      (p:ℤ) ∣ (u:ℤ)^2-1 ∧ ¬(p:ℤ)^2 ∣ (u:ℤ)^2-1 ∧
      ∀ q : ℕ, q.Prime → Odd q → q ∣ (p+1)/4 →
        ∀ c : Pell.Solution₁ (d:ℤ), 0<c.x → 0<c.y →
          c.y < (u:ℤ)*(d*z) → (c^q).x ≠ (u:ℤ)^2-1

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1200
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
