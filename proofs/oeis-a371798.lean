import OMAStatements.S_oeis_a371798
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Central

/-!
# Spezia's generating function for OEIS A371798

We start with Seiichi Manyama's finite alternating binomial sum. The identity
(2 − 2y + y²) = (1 + t²)(1 + (1−t)²), with y = t(1−t), turns a
linear combination of three successive sums into two ordinary binomial coefficients.
-/

namespace A371798
open PowerSeries
open scoped PowerSeries

/-- The original sequence, with a(0) = 1. -/
abbrev a := OMA.S_oeis_a371798.a

noncomputable section

private def L : ℚ⟦X⟧ := mk 1
private def J : ℚ⟦X⟧ := (1+X^2)⁻¹

private theorem L_mul : (1-X)*L = 1 := by
  rw [mul_comm]
  exact mk_one_mul_one_sub_eq_one ℚ

private theorem J_mul : (1+X^2)*J = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private theorem L_coeff (d n : ℕ) : coeff n (L^(d+1)) = ((d+n).choose n : ℚ) := by
  rw [L, mk_one_pow_eq_mk_choose_add, coeff_mk, Nat.choose_symm_add]

private theorem J_coeff (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (J*f) = ∑ k ∈ Finset.range (n/2+1), (-1:ℚ)^k * coeff (n-2*k) f := by
  have h : J*f + X^2*(J*f) = f := by
    calc
      _ = ((1 + X^2)*J)*f := by ring
      _ = f := by rw [J_mul, one_mul]
  induction n using Nat.twoStepInduction with
  | zero =>
    have h₀ := congrArg (coeff 0) h
    simpa [coeff_X_pow_mul'] using h₀
  | one =>
    have h₁ := congrArg (coeff 1) h
    simpa [coeff_X_pow_mul'] using h₁
  | more n ih _ =>
    have hs := congrArg (coeff (n+2)) h
    rw [map_add, coeff_X_pow_mul, ih] at hs
    rw [show (n+2)/2 = n/2+1 by omega, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero]
    have shift (k : ℕ) : n+2-2*(k+1) = n-2*k := by omega
    simp only [shift, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
    linarith

private theorem diagonal (n : ℕ) : (a n : ℚ) = coeff n (J*L^n) := by
  cases n with
  | zero => simp [a, OMA.S_oeis_a371798.a, J, coeff_one]
  | succ n =>
    simp only [a, OMA.S_oeis_a371798.a, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, J_coeff, L_coeff]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show 2*(n+1)-2*k-1 = n+(n+1-2*k) by omega]

private theorem shift_identity (k : ℕ) :
    C 2 * (J*L^(k+2)) - C 2 * (X*(J*L^(k+1))) + X^2*(J*L^k) =
    L^(k+2) + L^k := by
  have step (m : ℕ) : (1-X)*L^(m+1) = L^m := by
    rw [pow_succ, mul_left_comm, L_mul, mul_one]
  have twice : (1-X)^2*L^(k+2) = L^k := by
    rw [pow_two, mul_assoc, step, step]
  simp only [map_ofNat]
  calc
    _ = (J*(1+X^2))*L^(k+2)*(1+(1-X)^2) := by
      rw [← twice, ← step (k+1)]
      ring
    _ = L^(k+2) + L^k := by
      rw [mul_comm J, J_mul, one_mul, mul_add, mul_one, mul_comm _ ((1-X)^2), twice]

private theorem adjacent (k : ℕ) :
    2*(a (k+3) : ℚ) - 2*(a (k+2) : ℚ) + (a (k+1) : ℚ) =
    ((2*k+5).choose (k+3) : ℚ) + ((2*k+3).choose (k+3) : ℚ) := by
  have h := congrArg (coeff (k+3)) (shift_identity (k+1))
  have shift (f : ℚ⟦X⟧) : coeff (k+3) (X^2*f) = coeff (k+1) f :=
    coeff_X_pow_mul f 2 (k+1)
  simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, shift,
    ← diagonal, L_coeff] at h
  simpa only [show k+1+1+(k+3)=2*k+5 by omega, show k+(k+3)=2*k+3 by omega] using h

private theorem pascal (k : ℕ) :
    2*((2*k+5).choose (k+3) + (2*k+3).choose (k+3)) + 3*(k+2).centralBinom =
    2*(k+3).centralBinom := by
  unfold Nat.centralBinom
  rw [show 2*(k+3)=2*k+6 by omega, show 2*(k+2)=2*k+4 by omega]
  have s₁ : (2*k+5).choose (k+2) = (2*k+5).choose (k+3) :=
    Nat.choose_symm_of_eq_add (by omega)
  have s₂ : (2*k+3).choose (k+1) = (2*k+3).choose (k+2) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h₁ := Nat.choose_succ_succ (2*k+5) (k+2)
  have h₂ := Nat.choose_succ_succ (2*k+4) (k+2)
  have h₃ := Nat.choose_succ_succ (2*k+3) (k+2)
  have h₄ := Nat.choose_succ_succ (2*k+3) (k+1)
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃ h₄
  omega

/-- Ordinary generating function of the finite sum in the OEIS definition. -/
def A : ℚ⟦X⟧ := mk fun n => (a n : ℚ)

private theorem rationalized (B : ℚ⟦X⟧) (B_coeff : ∀ n, coeff n B = (n.centralBinom : ℚ)) :
    (4-4*X+2*X^2)*A = 2-X+(2-3*X)*B := by
  have eq' :
      C 4*A-C 4*(X*A)+C 2*(X^2*A) =
      C 2-X+(C 2*B-C 3*(X*B)) := by
    ext n
    rcases n with _ | _ | _ | k
    · norm_num [A, a, OMA.S_oeis_a371798.a, B_coeff, coeff_zero_eq_constantCoeff_apply,
        show constantCoeff B = 1 by simpa using B_coeff 0]
    all_goals try solve | norm_num [coeff_succ_X_mul, coeff_X_pow_mul', A, a, OMA.S_oeis_a371798.a, B_coeff, Nat.centralBinom, coeff_C, coeff_X, Finset.sum_range_succ, Nat.choose]
    · have shift (f : ℚ⟦X⟧) : coeff (k+3) (X^2*f) = coeff (k+1) f :=
        coeff_X_pow_mul f 2 (k+1)
      have h : 2*(((2*k+5).choose (k+3):ℚ) + ((2*k+3).choose (k+3):ℚ)) +
          3*((k+2).centralBinom:ℚ) = 2*((k+3).centralBinom:ℚ) := by exact_mod_cast pascal k
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, shift, A, coeff_mk,
        coeff_C, coeff_X, B_coeff]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ.injEq, zero_sub, neg_zero, zero_add]
      linear_combination 2 * adjacent k + h
  simp only [map_ofNat] at eq'
  linear_combination eq'

/-- Spezia's generating function, with the denominator cleared, for every normalized square root. -/
theorem generating_function (S : ℚ⟦X⟧) (hs : S^2=1-4*X) (hc : constantCoeff S = 1) :
    A*(2-11*X+14*X^2-8*X^3+(2-3*X)*S) =
    (2-11*X+14*X^2-8*X^3+(2-3*X)*S)+X*(4-10*X+8*X^2) := by
  let B := S⁻¹
  have bs : B*S = 1 := PowerSeries.inv_mul_cancel _ (by simp [hc])
  have ode : (1-4*X)*derivative ℚ B = 2*B := by
    have d := congrArg (derivative ℚ) hs
    have e := congrArg (derivative ℚ) bs
    simp only [pow_two, map_sub, ← map_ofNat C, Derivation.leibniz, smul_eq_mul,
      derivative_X, derivative_C, Derivation.map_one_eq_zero] at d e
    simp only [map_ofNat] at d
    apply mul_left_cancel₀ (a := (2 : ℚ⟦X⟧)) (by
      intro he
      have h := congrArg constantCoeff he
      rw [map_ofNat,map_zero] at h
      norm_num at h)
    linear_combination 2*S*e - B*d - 2*derivative ℚ B*hs
  have hb (n : ℕ) : coeff n B = (n.centralBinom : ℚ) := by
    induction n with
    | zero => simp [B,hc,Nat.centralBinom]
    | succ n ih =>
      have e := congrArg (coeff n) ode
      simp only [sub_mul, one_mul, mul_assoc, map_sub, ←map_ofNat C, coeff_C_mul] at e
      have f : ((n:ℚ)+1) * ((n+1).centralBinom : ℚ) =
          2*(2*(n:ℚ)+1)*(n.centralBinom : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      apply mul_left_cancel₀ (a := (n:ℚ)+1) (by positivity)
      have v : coeff n (X * derivative ℚ B) = (n : ℚ)*coeff n B := by
        cases n <;> simp [coeff_derivative] <;> ring
      rw [v,coeff_derivative,ih] at e
      push_cast at e
      linear_combination e - f
  have h := rationalized B hb
  have hA : ((4-4*X+2*X^2)*S)*A = (2-X)*S+(2-3*X) := by
    linear_combination S*h + (2-3*X)*bs
  have hp : (4-4*X+2*X^2)*S ≠ 0 := by
    intro hz
    have h := congrArg (constantCoeff) hz
    norm_num [hc, map_ofNat] at h
  apply mul_left_cancel₀ hp
  linear_combination (2-11*X+14*X^2-8*X^3+(2-3*X)*S)*hA +
    (6*X^3-13*X^2+12*X-4)*hs


end
end A371798

theorem OMA.solution : type_of% @OMA.S_oeis_a371798.main := A371798.generating_function
