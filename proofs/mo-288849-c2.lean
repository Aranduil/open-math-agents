import OMAStatements.S_mo_288849_c2
import Mathlib

/-! Proof of mo-288849-c2. In `ℤ`, `m * m = m + 2 * h` for some `h` (one of `m`, `m - 1` is even),
so `(-1) ^ (m * m) = (-1) ^ m`. The model: `N = TrivSqZeroExt ℕ ℕ` (pairs `(a, b)` with
`(a, b) (c, d) = (a c, a d + b c)`), `R = ℤ × ℤ`, and `E (u, v) (a, b) = (u ^ a * v ^ b, v ^ a)`.
The six laws are coordinatewise power laws; at `t = (0, 1)`, `t * t = 0` and the first
coordinates of `E (-1, -1) (t * t)` and `E (-1, -1) t` are `1` and `-1`. -/
-- Credit: @pankajarm
-- Source: https://mathoverflow.net/questions/288849
namespace OMA.P_mo_288849_c2
open OMA.S_mo_288849_c2

abbrev D := TrivSqZeroExt ℕ ℕ

/-- The exponentiation of the model. -/
def ex (x : ℤ × ℤ) (m : D) : ℤ × ℤ := (x.1 ^ m.fst * x.2 ^ m.snd, x.2 ^ m.fst)

lemma fst_mul' (m n : D) : (m * n).fst = m.fst * n.fst := TrivSqZeroExt.fst_mul m n

lemma snd_mul' (m n : D) : (m * n).snd = m.fst * n.snd + m.snd * n.fst := by
  rw [TrivSqZeroExt.snd_mul]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  try ring

lemma laws : Laws D (ℤ × ℤ) ex := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [ex]
  · intro x; simp [ex]
  · intro m; simp [ex]
  · intro x m n
    simp only [ex, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Prod.mk_mul_mk, pow_add]
    ext <;> simp only
    ring
  · intro x m n
    simp only [ex, fst_mul', snd_mul', mul_pow, ← pow_mul, pow_add]
    ext <;> simp only
    ring
  · intro x y m
    simp only [ex, Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk, mul_pow]
    ext <;> simp only
    ring

lemma standard : Identity ℕ ℤ (fun x m => x ^ m) := by
  intro m
  show ((0 : ℤ) - 1) ^ (m * m) = ((0 : ℤ) - 1) ^ m
  rw [zero_sub]
  exact neg_one_pow_congr (by simp [Nat.even_mul])

lemma failure : ¬ Identity D (ℤ × ℤ) ex := by
  intro hI
  have h := congrArg Prod.fst (hI (TrivSqZeroExt.inr 1))
  have h0 : (TrivSqZeroExt.inr 1 : D) * TrivSqZeroExt.inr 1 = 0 := TrivSqZeroExt.inr_mul_inr ℕ 1 1
  rw [h0] at h
  simp [ex] at h

end OMA.P_mo_288849_c2

open OMA.P_mo_288849_c2

theorem OMA.solution : type_of% @OMA.S_mo_288849_c2.main :=
  ⟨standard, D, ℤ × ℤ, inferInstance, inferInstance, ex, laws, failure⟩
