import OMAStatements.S_mo_201554_c2
import Mathlib
namespace OMA.P_mo_201554_c2
open Polynomial Finset
open scoped Nat
variable {R : Type*} [CommRing R]

/-- the transform `f ↦ ∑ k, (n)_k f (n - k)` -/
noncomputable def T (f : ℕ → R) (n : ℕ) : R := ∑ k ∈ range (n + 1), (n.descFactorial k : R) * f (n - k)

lemma T_succ (f : ℕ → R) (n : ℕ) : T f (n + 1) = (n + 1) * T f n + f (n + 1) := by
  simp [T, sum_range_succ' _ (n + 1), mul_sum, mul_assoc, Nat.succ_descFactorial_succ, -Nat.descFactorial_succ]

/-- `Z_n` at `x` -/
noncomputable def z (x : R) : ℕ → R := T (x ^ ·)

lemma z_succ (x : R) (m : ℕ) : z x (m + 1) = (m + 1) * z x m + x ^ (m + 1) := T_succ _ _

/-- the functional `s^a ↦ a!` -/
noncomputable def l : R[X] →ₗ[R] R := lsum fun n => (n ! : R) • LinearMap.id

lemma l_X (n : ℕ) : l (X ^ n : R[X]) = n ! := by
  simp [l, X_pow_eq_monomial, sum_monomial_index]

lemma l_pow (x : R) (n : ℕ) : l ((X + C x) ^ n) = z x n := by
  rw [add_pow, map_sum, z, T]
  refine sum_congr rfl fun k _ => ?_
  rw [show X ^ k * C x ^ (n - k) * (n.choose k : R[X]) = C (x ^ (n - k) * n.choose k) * X ^ k by
    simp; ring, ← smul_eq_C_mul, map_smul, l_X, Nat.descFactorial_eq_factorial_mul_choose]
  simp; ring

/-- the functional `s^a t^b ↦ a! b!` -/
noncomputable def L : R[X][X] →ₗ[R] R := l ∘ₗ l.restrictScalars R

lemma L_mul (f g : R[X]) : L (f.map C * C g) = l f * l g := by
  have h : l (f.map C) = C (l f) := by
    induction f using Polynomial.induction_on' <;> simp [*, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, l_X]
  show l (l _) = _
  rw [mul_comm, ← smul_eq_C_mul, map_smul, h, smul_eq_mul, mul_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma L_C (x : R) (p : R[X][X]) : L (C (C x) * p) = x * L p := by
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]; rfl

lemma L_p (a b c : ℕ) : L ((X + C X) ^ a * (X ^ b * C X ^ c) : R[X][X])
    = (b ! * c ! * (a + b + c + 1).descFactorial a : ℕ) := by
  induction a generalizing b c with
  | zero => simpa [l_X] using L_mul (X ^ b : R[X]) (X ^ c)
  | succ a ih =>
    rw [show (X + C X : R[X][X]) ^ (a + 1) * (X ^ b * C X ^ c) = (X + C X) ^ a * (X ^ (b + 1) * C X ^ c)
        + (X + C X) ^ a * (X ^ b * C X ^ (c + 1)) by ring, map_add, ih, ih, Nat.descFactorial_succ,
      show a + 1 + b + c + 1 - a = b + c + 2 by omega, show a + (b + 1) + c + 1 = a + 1 + b + c + 1 by ring,
      show a + b + (c + 1) + 1 = a + 1 + b + c + 1 by ring]
    simp [Nat.factorial_succ]; ring

/-- `E[(x^2 + x (s + t))^j (s t)^(n - j)]` -/
noncomputable def P (x : R) (n j : ℕ) : R := L ((C (C x) * (C (C x) + (X + C X))) ^ j * (X * C X) ^ (n - j))

lemma P_eq (x : R) (n j : ℕ) (hj : j ≤ n) : P x n j = ((n - j)! : R) ^ 2 *
    ∑ i ∈ range (j + 1), (j.choose i * (j - i)! * (2 * n + 1 - i - j).choose (j - i) : R) * x ^ (i + j) := by
  rw [P, mul_pow, add_pow, mul_sum, sum_mul, map_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ j := mem_range_succ_iff.1 hi
  rw [show (C (C x)) ^ j * ((C (C x)) ^ i * (X + C X) ^ (j - i) * (j.choose i : R[X][X])) * (X * C X) ^ (n - j)
      = C (C (x ^ (i + j) * j.choose i)) * ((X + C X) ^ (j - i) * (X ^ (n - j) * C X ^ (n - j))) by
        simp; ring, L_C, L_p, Nat.descFactorial_eq_factorial_mul_choose,
    show j - i + (n - j) + (n - j) + 1 = 2 * n + 1 - i - j by omega]
  push_cast; ring

lemma P_top (x : R) (n : ℕ) : P x (n + 1) (n + 1) = x ^ (n + 1) * ((n + 2) * z x (n + 1) - (n + 1) * x * z x n) := by
  have h : ∀ m, P x m m = x ^ m * T (z x) m := by
    intro m
    rw [P, Nat.sub_self, pow_zero, mul_one, mul_pow, ← C_pow, ← C_pow, L_C,
      show (C (C x) + (X + C X) : R[X][X]) = X + C (X + C x) by rw [map_add]; ring]
    show _ * l (l _) = _
    rw [l_pow]; simp [l_pow, z, T, ← nsmul_eq_mul]
  rw [h]
  congr 1
  induction n with
  | zero => simp [T, z, sum_range_succ]; ring
  | succ n ih =>
    rw [T_succ, ih, z_succ x (n + 1), z_succ x n]
    push_cast; ring

lemma sq1 (x : R) (n : ℕ) : z x n ^ 2 = ∑ j ∈ range (n + 1), (n.choose j : R) * P x n j := by
  rw [← l_pow, sq, ← L_mul]
  trans L ((C (C x) * (C (C x) + (X + C X)) + X * C X) ^ n)
  · congr 1; simp [← mul_pow]; congr 1; ring
  rw [add_pow, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [P, ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul]

lemma sq2 (x : R) (n : ℕ) : (z x (n + 1) - x * z x n) ^ 2 =
    ∑ j ∈ range (n + 1), (n.choose j : R) * P x (n + 1) j := by
  have h : l (X * (X + C x) ^ n) = z x (n + 1) - x * z x n := by
    rw [← l_pow, ← l_pow, ← smul_eq_mul x, ← map_smul, ← map_sub, smul_eq_C_mul]; congr 1; ring
  rw [← h, sq, ← L_mul]
  trans L (X * C X * (C (C x) * (C (C x) + (X + C X)) + X * C X) ^ n)
  · rw [show (C (C x) * (C (C x) + (X + C X)) + X * C X : R[X][X]) = (X + C (C x)) * (C X + C (C x)) by ring]
    congr 1; simp [mul_pow]; ring
  rw [add_pow, mul_sum, map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [P, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, Nat.succ_sub (mem_range_succ_iff.1 hj), pow_succ]
  ring_nf

end OMA.P_mo_201554_c2

open OMA.P_mo_201554_c2 OMA.S_mo_201554_c2 Polynomial Finset Nat in
theorem OMA.solution : type_of% @OMA.S_mo_201554_c2.main := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hZ : Z = z (X : ℤ[X]) := rfl
  have h1 := sq1 (X : ℤ[X]) (n + 2)
  have h2 := sq2 (X : ℤ[X]) (n + 1)
  rw [sum_range_succ, sum_range_succ, choose_succ_self_right, choose_self, P_top] at h1
  rw [sum_range_succ, choose_self] at h2
  simp only [D, hZ, show n + 2 - 1 = n + 1 from rfl, Nat.add_sub_cancel]
  apply mul_left_cancel₀ (show ((n : ℤ[X]) + 2) * (n + 1) ≠ 0 by norm_cast)
  symm
  rw [mul_sum]
  trans ∑ j ∈ range (n + 1), ((n + 2) * (n + 1).choose j - (n + 2).choose j : ℤ[X]) * P X (n + 2) j
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hj)
    have a := congr_arg (Nat.cast : ℕ → ℤ[X]) (Nat.choose_mul_succ_eq (j + m) j)
    have b := congr_arg (Nat.cast : ℕ → ℤ[X]) (Nat.choose_mul_succ_eq (j + m + 1) j)
    rw [show j + m + 1 - j = m + 1 by omega] at a
    rw [show j + m + 1 + 1 - j = m + 2 by omega] at b
    push_cast at a b
    rw [P_eq _ _ _ (by omega), show j + m + 2 - j = m + 2 by omega, ← mul_assoc, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show m + 2 - 1 = m + 1 from rfl, Nat.factorial_succ (m + 1)]
    push_cast
    linear_combination ((m + 1)! ^ 2 * (m + 2) * (j - i)! * j.choose i *
      (2 * (j + m + 2) + 1 - i - j).choose (j - i) : ℤ[X]) * X ^ (i + j) * ((j + m + 2) * a - b)
  · simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [z_succ X (n + 1), z_succ X n] at h1 h2 ⊢
    push_cast at *
    linear_combination h1 - (n + 2 : ℤ[X]) * h2
