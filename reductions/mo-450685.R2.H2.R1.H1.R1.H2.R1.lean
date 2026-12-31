import OMAReductions.R_mo_450685_R2_H2_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_mo_450685_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a c u : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 0 < a → a < c → a*c = u^2 →
    ∀ b : Fin 3 → ℕ, Function.Injective b →
    (∀ i j, i ≠ j → ¬ IsSquare (b i*b j)) →
    (∀ j, 0 < b j ∧ a*(b j+1) < c ∧
      ∃ h : ℕ, 2 ≤ h ∧ 2*u*h < a+c ∧
        b j*(a+c-2*u*h) = h^2-1 ∧ IsSquare (a*b j+1) ∧ IsSquare (c*b j+1)) →
    ∀ e : ℕ, 0 < e → (∀ j, IsSquare (e*b j+1)) → e = a ∨ e = c

def H2 : Prop :=
  ∀ a c u : ℕ, 300 < a → a ≤ 300 → 0 < a → a < c → a*c = u^2 →
    ∀ b : Fin 3 → ℕ, Function.Injective b →
    (∀ i j, i ≠ j → ¬ IsSquare (b i*b j)) →
    (∀ j, 0 < b j ∧ a*(b j+1) < c ∧
      ∃ h : ℕ, 2 ≤ h ∧ 2*u*h < a+c ∧
        b j*(a+c-2*u*h) = h^2-1 ∧ IsSquare (a*b j+1) ∧ IsSquare (c*b j+1)) →
    ∀ e : ℕ, 0 < e → (∀ j, IsSquare (e*b j+1)) → e = a ∨ e = c

theorem main : H1 → H2 → OMA.R_mo_450685_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 a c u hlo
  by_cases h : a ≤ 300
  · exact h1 a c u hlo h
  · exact h2 a c u (Nat.lt_of_not_ge h)

end OMA.R_mo_450685_R2_H2_R1_H1_R1_H2_R1
