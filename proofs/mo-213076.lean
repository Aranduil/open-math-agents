import OMAStatements.S_mo_213076
import Mathlib

/-!
# MathOverflow 213076: the closed form of the generating function

The double sum factors as a product of a sum over `i` and a sum over `r`. The sum over `r` is the binomial
expansion of `(1 + X) ^ (n - k)`. For the sum over `i`: in `(1 + w) ^ k + (1 - w) ^ k` the odd powers of `w`
cancel and the even ones double, and with `w = I X` one has `w ^ (2 i) = (-1) ^ i X ^ (2 i)`.

Credit: @minilozio
-/

open Polynomial

/-- A sum over the even indices below `2 N` is a sum over the halves. -/
lemma M213076_even_sum {R : Type*} [AddCommMonoid R] (g : ℕ → R) :
    ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N), (if Even j then g j else 0)
      = ∑ i ∈ Finset.range N, g (2 * i) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have h : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : Even (2 * N) := even_two_mul N
    have h2 : ¬ Even (2 * N + 1) := by
      rw [Nat.not_even_iff_odd]
      exact odd_two_mul_add_one N
    rw [if_pos h1, if_neg h2, add_zero]

/-- The even part of the binomial expansion. -/
lemma M213076_even_part {R : Type*} [CommRing R] (w : R) (k : ℕ) :
    (1 + w) ^ k + (1 - w) ^ k
      = ∑ i ∈ Finset.range (k + 1), 2 * (w ^ (2 * i) * (k.choose (2 * i) : R)) := by
  have h1 : (1 + w) ^ k = ∑ j ∈ Finset.range (k + 1), w ^ j * (k.choose j : R) := by
    rw [add_comm, add_pow]
    simp
  have h2 : (1 - w) ^ k = ∑ j ∈ Finset.range (k + 1), (-w) ^ j * (k.choose j : R) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp
  have h3 : (1 + w) ^ k + (1 - w) ^ k
      = ∑ j ∈ Finset.range (k + 1), (if Even j then 2 * (w ^ j * (k.choose j : R)) else 0) := by
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Even j
    · rw [if_pos hj, hj.neg_pow]
      ring
    · rw [if_neg hj, (Nat.not_even_iff_odd.mp hj).neg_pow]
      ring
  have h4 : ∑ j ∈ Finset.range (k + 1), (if Even j then 2 * (w ^ j * (k.choose j : R)) else 0)
      = ∑ j ∈ Finset.range (2 * (k + 1)),
          (if Even j then 2 * (w ^ j * (k.choose j : R)) else 0) := by
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    · intro j hj1 hj2
      rw [Finset.mem_range] at hj1 hj2
      have h5 : k.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h5]
  rw [h3, h4, M213076_even_sum (fun j => 2 * (w ^ j * (k.choose j : R))) (k + 1)]

theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n hkn
  have hB : ((1 : ℂ[X]) + X) ^ (n - k)
      = ∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℕ) : ℂ) * X ^ r := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro r _
    simp [mul_comm]
  have hA : C (1 / 2 : ℂ) * ((1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k)
      = ∑ i ∈ Finset.range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i) := by
    rw [M213076_even_part, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hI : Complex.I ^ (2 * i) = (-1 : ℂ) ^ i := by
      rw [pow_mul, Complex.I_sq]
    have hw2 : (C Complex.I * X : ℂ[X]) ^ (2 * i) = C ((-1 : ℂ) ^ i) * X ^ (2 * i) := by
      rw [mul_pow, ← C_pow, hI]
    have h12 : C (1 / 2 : ℂ) * 2 = (1 : ℂ[X]) := by
      have h2' : (2 : ℂ[X]) = C (2 : ℂ) := (map_ofNat C 2).symm
      rw [h2', ← C_mul]
      norm_num
    rw [hw2, C_mul]
    have hc : C ((k.choose (2 * i) : ℕ) : ℂ) = ((k.choose (2 * i) : ℕ) : ℂ[X]) := by simp
    rw [hc]
    calc C (1 / 2 : ℂ) * (2 * (C ((-1 : ℂ) ^ i) * X ^ (2 * i) * ((k.choose (2 * i) : ℕ) : ℂ[X])))
        = (C (1 / 2 : ℂ) * 2) * (C ((-1 : ℂ) ^ i) * X ^ (2 * i) * ((k.choose (2 * i) : ℕ) : ℂ[X])) := by
          ring
      _ = C ((-1 : ℂ) ^ i) * ((k.choose (2 * i) : ℕ) : ℂ[X]) * X ^ (2 * i) := by
          rw [h12]
          ring
  rw [hA, hB, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  rw [C_mul]
  ring
