import OMAStatements.S_oeis_a110668_c2
import Mathlib

/-!
Proof for the corrected edition of A110668.

Row m of the array is row 0 divided by (1-x)^m, so the condition a(n,n) = n says that the
coefficient of x^n of r/(1-x)^n is n. Let F be x(1-2x)/(1-t)^2 with t = x(1-x). Expanding
F = x(1-2x) + 2tF - t^2 F and dividing by (1-x)^(n+2), the diagonal h(n) of F satisfies
h(n+2) = 2h(n+1) - h(n), since two equal binomial coefficients cancel. Hence h(n) = n. A series
whose diagonal vanishes is zero, so F is the only first row. The g.f. of row 3 follows.
-/

namespace OMA.P_oeis_a110668_c2
open OMA.S_oeis_a110668_c2
open PowerSeries

/-- The series of all ones. -/
noncomputable def I : ℤ⟦X⟧ := mk 1

theorem hI : I * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ

/-- Row m of the array is row 0 divided by (1-x)^m. -/
theorem R_eq (r : ℕ → ℤ) (h : r 0 = 0) : ∀ m, mk (arr r m) = mk r * I ^ m
  | 0 => by ext; simp [arr]
  | m + 1 => by
    have e : mk (arr r (m + 1)) * (1 - X) = mk (arr r m) := by
      ext (_ | n)
      · cases m <;> simp [arr, h]
      · simp [arr, mul_sub, coeff_succ_mul_X]
    rw [pow_succ]
    linear_combination I * (e + R_eq r h m) - mk (arr r (m + 1)) * hI

/-- The series x(1-2x)/(1-x+x^2)^2 of the first row. -/
noncomputable def F : ℤ⟦X⟧ := X * (1 - 2 * X) * invOfUnit ((1 - X * (1 - X)) ^ 2) 1

theorem hF : F * (1 - X * (1 - X)) ^ 2 = X * (1 - 2 * X) := by
  rw [F, mul_assoc, invOfUnit_mul _ 1 (by simp), mul_one]

theorem diag : ∀ n, coeff n (F * I ^ n) = n
  | 0 => by simp [F]
  | 1 => by simp [F, I, mul_assoc]
  | n + 2 => by
    have e : F * I ^ (n + 2) = X * (I ^ (n + 1) + F * I ^ (n + 1) + F * I ^ (n + 1)
        - X * (I ^ (n + 2) + F * I ^ n)) := by
      simp only [pow_succ]
      linear_combination I ^ n * (I ^ 2 * hF + (X * I + 2 * X * F * I
        - X ^ 2 * F * (I * (1 - X) + 1)) * hI)
    rw [e]
    simp only [coeff_succ_X_mul, map_sub, map_add, diag n, diag (n + 1)]
    simp only [I, mk_one_pow_eq_mk_choose_add, coeff_mk]
    rw [add_comm n, Nat.choose_symm_add]
    push_cast
    ring

/-- A series whose diagonal vanishes is zero. -/
theorem zero_of (E : ℤ⟦X⟧) (h : ∀ n, coeff n (E * I ^ n) = 0) : E = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨G, rfl⟩ := X_pow_dvd_iff.2 ih
    simpa [I, mul_assoc, coeff_X_pow_mul'] using h n

theorem main' : type_of% @OMA.S_oeis_a110668_c2.main := by
  have key : ∀ r : ℕ → ℤ, r 0 = 0 → ∀ n, arr r n n = coeff n (mk r * I ^ n) :=
    fun r h n => by rw [← R_eq r h, coeff_mk]
  refine ⟨⟨(coeff · F), fun n => by
    rw [key _ (by simp [F]), show mk (coeff · F) = F by ext; simp, diag]⟩, fun r hr => ?_⟩
  have h : r 0 = 0 := by simpa [arr] using hr 0
  have e : mk r = F := sub_eq_zero.1 <| zero_of _ fun n => by
    rw [sub_mul, map_sub, ← key r h, hr, diag, sub_self]
  rw [show G r = map (Int.castRingHom ℚ) (mk (arr r 3)) by ext; simp [G], R_eq r h, e]
  have hz : F * I ^ 3 * ((X ^ 2 - X + 1) ^ 2 * (X - 1) ^ 3) = X * (2 * X - 1) := by
    linear_combination -(I * (1 - X)) ^ 3 * hF - X * (1 - 2 * X) * congrArg (· ^ 3) hI
  simpa [map_ofNat] using congrArg (map (Int.castRingHom ℚ)) hz

end OMA.P_oeis_a110668_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a110668_c2.main := OMA.P_oeis_a110668_c2.main'
