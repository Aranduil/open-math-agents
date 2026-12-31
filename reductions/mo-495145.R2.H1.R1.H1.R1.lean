import OMAReductions.R_mo_495145_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_495145_R2_H1_R1_H1_R1

open OMA.S_mo_495145

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (p : MvPolynomial (Fin n ⊕ Fin n) ℤ),
    ∃ A a : ℕ, ∀ H : ℕ, A ≤ H → ∀ u v : Fin n → ℝ,
      (∀ i, |u i| ≤ (2 : ℝ) ^ H) → (∀ i, |v i| ≤ (2 : ℝ) ^ H) →
      |p.eval₂ (Int.castRingHom ℝ) (Sum.elim u v)| ≤ 1 / (3 : ℝ) ^ (H ^ a) →
      ∃ s t : Fin n → ℝ, p.eval₂ (Int.castRingHom ℝ) (Sum.elim s t) = 0 ∧
        (∀ i, |s i - u i| ≤ 1 / (3 : ℝ) ^ H) ∧ (∀ i, |t i - v i| ≤ 1 / (3 : ℝ) ^ H)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (p : MvPolynomial (Fin n ⊕ Fin n) ℤ),
    ∃ A a : ℕ, ∀ H : ℕ, A ≤ H → ∀ u v : Fin n → ℝ,
      (∀ i, |u i| ≤ (2 : ℝ) ^ H) → (∀ i, |v i| ≤ (2 : ℝ) ^ H) →
      |p.eval₂ (Int.castRingHom ℝ) (Sum.elim u v)| ≤ 1 / (3 : ℝ) ^ (H ^ a) →
      ∃ s t : Fin n → ℝ, p.eval₂ (Int.castRingHom ℝ) (Sum.elim s t) = 0 ∧
        (∀ i, |s i - u i| ≤ 1 / (3 : ℝ) ^ H) ∧ (∀ i, |t i - v i| ≤ 1 / (3 : ℝ) ^ H)

theorem main : H1 → H2 → OMA.R_mo_495145_R2_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_495145_R2_H1_R1_H1_R1
