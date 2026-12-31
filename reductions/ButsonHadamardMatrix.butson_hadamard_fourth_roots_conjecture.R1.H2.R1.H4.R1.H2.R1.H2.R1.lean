import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1_H2_R1

/-!
Refine H2 at m = 442.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1

open ButsonHadamardMatrix

def H1 : Prop :=
  ∀ m : ℕ, 221 < m → m ≤ 442 → Odd m → (¬ ∃ q : ℕ, 2 * m = q * q + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = p ^ k + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = 5 * (p ^ k + 1)) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 4 * m = 5 * (p ^ k + 1)) →
    (¬ ∃ n : ℕ, m = 5 * n ∧ ∃ T : Fin n → Fin n → Fin 4 → ℤ,
      (∀ i j a, T i j a = 1 ∨ T i j a = -1) ∧
      (∀ i k, let d (a b : Fin 4) := ∑ j, T i j a * T k j b
        d 0 1 - d 1 0 + d 2 3 - d 3 2 = 0 ∧
        d 0 2 - d 2 0 - d 1 3 + d 3 1 = 0 ∧
        d 0 3 - d 3 0 + d 1 2 - d 2 1 = 0) ∧
      ∀ i k, (∑ a, ∑ j, T i j a * T k j a) = if i = k then 4*(n:ℤ) else 0) →
    let phase (k : ZMod 4) : ℂ := ![1, Complex.I, -1, -Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M

def H2 : Prop :=
  ∀ m : ℕ, 442 < m → Odd m → (¬ ∃ q : ℕ, 2 * m = q * q + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = p ^ k + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = 5 * (p ^ k + 1)) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 4 * m = 5 * (p ^ k + 1)) →
    (¬ ∃ n : ℕ, m = 5 * n ∧ ∃ T : Fin n → Fin n → Fin 4 → ℤ,
      (∀ i j a, T i j a = 1 ∨ T i j a = -1) ∧
      (∀ i k, let d (a b : Fin 4) := ∑ j, T i j a * T k j b
        d 0 1 - d 1 0 + d 2 3 - d 3 2 = 0 ∧
        d 0 2 - d 2 0 - d 1 3 + d 3 1 = 0 ∧
        d 0 3 - d 3 0 + d 1 2 - d 2 1 = 0) ∧
      ∀ i k, (∑ a, ∑ j, T i j a * T k j a) = if i = k then 4*(n:ℤ) else 0) →
    let phase (k : ZMod 4) : ℂ := ![1, Complex.I, -1, -Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 442
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1
