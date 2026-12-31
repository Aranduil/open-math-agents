import OMAReductions.R_mo_450685_R2_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_mo_450685_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a c u : ℕ, a ≤ 75 → 0 < a → a < c → a*c = u^2 →
    ∀ b : Fin 3 → ℕ, Function.Injective b →
    (∀ i j, i ≠ j → ¬ IsSquare (b i*b j)) →
    (∀ j, 0 < b j ∧ a*(b j+1) < c ∧
      ∃ h : ℕ, 2 ≤ h ∧ 2*u*h < a+c ∧
        b j*(a+c-2*u*h) = h^2-1 ∧ IsSquare (a*b j+1) ∧ IsSquare (c*b j+1)) →
    ∀ e : ℕ, 0 < e → (∀ j, IsSquare (e*b j+1)) → e = a ∨ e = c

def H2 : Prop :=
  ∀ a c u : ℕ, 75 < a → a ≤ 150 → 0 < a → a < c → a*c = u^2 →
    ∀ b : Fin 3 → ℕ, Function.Injective b →
    (∀ i j, i ≠ j → ¬ IsSquare (b i*b j)) →
    (∀ j, 0 < b j ∧ a*(b j+1) < c ∧
      ∃ h : ℕ, 2 ≤ h ∧ 2*u*h < a+c ∧
        b j*(a+c-2*u*h) = h^2-1 ∧ IsSquare (a*b j+1) ∧ IsSquare (c*b j+1)) →
    ∀ e : ℕ, 0 < e → (∀ j, IsSquare (e*b j+1)) → e = a ∨ e = c

theorem main : H1 → H2 → OMA.R_mo_450685_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 a c u hhi
  by_cases h : a ≤ 75
  · exact h1 a c u h
  · exact h2 a c u (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_450685_R2_H2_R1_H1_R1_H1_R1
