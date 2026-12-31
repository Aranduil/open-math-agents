import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2_H2_R1

/-!
Refine H2 at m = 442.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2_H2_R1_H2_R1

open ButsonHadamardMatrix

def H1 : Prop :=
  ∀ m : ℕ, 221 < m → m ≤ 442 → Odd m → (¬ ∃ a b : ℕ, a^2 + b^2 = 2*m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2*m = p^k+1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) →
    (¬ ∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j*W b k j) = ∑ j, W b i j*W a k j) ∧
      ∀ i k, (∑ j, ((W 0 i j*W 0 k j + W 1 i j*W 1 k j) +
        (W 2 i j*W 2 k j + W 3 i j*W 3 k j))) =
          if i = k then 4*(m:ℤ) else 0) →
    (¬ ∃ C : Matrix (Fin (2*m)) (Fin (2*m)) ℤ,
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      (C.transpose = C ∨ C.transpose = -C) ∧
      C*C.transpose = (2*(m:ℤ) - 1) • 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k % 4 = 1 ∧ 2*m = 9*(p^k + 1)) →
    (¬ (∃ s n : ℕ, 1 < s ∧ 1 < n ∧ m = s*n ∧
      (∃ T : Fin n → Fin n → Fin 3 → ℤ,
        (∀ i j, ∃ a, (T i j a = 1 ∨ T i j a = -1) ∧ ∀ b, b ≠ a → T i j b = 0) ∧
        (∀ i k a b, (∑ j, T i j a*T k j b) = ∑ j, T i j b*T k j a) ∧
        ∀ i k, let d (a b : Fin 3) := ∑ j, T i j a*T k j b
               d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2 = if i=k then (n:ℤ) else 0) ∧
      ∃ R S : Fin (2*s) → Fin (2*s) → Fin 3 → Bool,
        let c (x : Bool):ℤ := if x then -1 else 1
        let form (p : Fin 3 → Fin 3 → ℤ) (z:ℤ) :=
          (∀ a, p a a = z) ∧ p 0 1 + p 1 0 = 0 ∧ p 0 2 + p 2 0 = z ∧ p 1 2 + p 2 1 = -z
        ∀ i k,
          let P (a b : Fin 3) := ∑ j, (c (R i j a)*c (R k j b) + c (S i j a)*c (S k j b))
          let Q (a b : Fin 3) := ∑ j, (c (S i j a)*c (R k j b) - c (R i j a)*c (S k j b))
          form P (if i = k then 2*((2*s:ℕ):ℤ) else 0) ∧ form Q 0)) →
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i))*star (phase (u (j+k))) +
        phase (v (j+i))*star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

def H2 : Prop :=
  ∀ m : ℕ, 442 < m → Odd m → (¬ ∃ a b : ℕ, a^2 + b^2 = 2*m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2*m = p^k+1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) →
    (¬ ∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j*W b k j) = ∑ j, W b i j*W a k j) ∧
      ∀ i k, (∑ j, ((W 0 i j*W 0 k j + W 1 i j*W 1 k j) +
        (W 2 i j*W 2 k j + W 3 i j*W 3 k j))) =
          if i = k then 4*(m:ℤ) else 0) →
    (¬ ∃ C : Matrix (Fin (2*m)) (Fin (2*m)) ℤ,
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      (C.transpose = C ∨ C.transpose = -C) ∧
      C*C.transpose = (2*(m:ℤ) - 1) • 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k % 4 = 1 ∧ 2*m = 9*(p^k + 1)) →
    (¬ (∃ s n : ℕ, 1 < s ∧ 1 < n ∧ m = s*n ∧
      (∃ T : Fin n → Fin n → Fin 3 → ℤ,
        (∀ i j, ∃ a, (T i j a = 1 ∨ T i j a = -1) ∧ ∀ b, b ≠ a → T i j b = 0) ∧
        (∀ i k a b, (∑ j, T i j a*T k j b) = ∑ j, T i j b*T k j a) ∧
        ∀ i k, let d (a b : Fin 3) := ∑ j, T i j a*T k j b
               d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2 = if i=k then (n:ℤ) else 0) ∧
      ∃ R S : Fin (2*s) → Fin (2*s) → Fin 3 → Bool,
        let c (x : Bool):ℤ := if x then -1 else 1
        let form (p : Fin 3 → Fin 3 → ℤ) (z:ℤ) :=
          (∀ a, p a a = z) ∧ p 0 1 + p 1 0 = 0 ∧ p 0 2 + p 2 0 = z ∧ p 1 2 + p 2 1 = -z
        ∀ i k,
          let P (a b : Fin 3) := ∑ j, (c (R i j a)*c (R k j b) + c (S i j a)*c (S k j b))
          let Q (a b : Fin 3) := ∑ j, (c (S i j a)*c (R k j b) - c (R i j a)*c (S k j b))
          form P (if i = k then 2*((2*s:ℕ):ℤ) else 0) ∧ form Q 0)) →
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i))*star (phase (u (j+k))) +
        phase (v (j+i))*star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 442
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2_H2_R1_H2_R1
