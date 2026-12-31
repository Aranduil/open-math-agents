-- Adapted from constantterm/gln (Apache 2.0, PCurvature.ReductionToIrreducible.Main & PCurvature.AbelianIntegrals.Main).
-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Module

noncomputable section

namespace OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1

-- === PCurvature.Statement.Curvature ===
section

namespace PCurvatureTheory
open Polynomial
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private def higher (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X]
  | 0 => 1
  | n + 1 => q • (higher q A n).map derivative - ((n : R[X]) * derivative q) • higher q A n + higher q A n * A

private def ZeroCurvature (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (higher q A p i j).coeff k

end PCurvatureTheory
end

-- === PCurvature.Defs ===
section

namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries

private structure Sys (R ι : Type*) [CommRing R] where
  q : R[X]
  A : Matrix ι ι R[X]
  unit : IsUnit (q.coeff 0)

private def SmallDenominators {R : Type*} [CommRing R] (y : R⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ k < n, IsIntegral ℤ (D * PowerSeries.coeff k y)

namespace Sys
variable {R R' ι : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] (S : Sys R ι)

private def map (f : R →+* R') : Sys R' ι :=
  ⟨S.q.map f, S.A.map (Polynomial.map f), by simpa using S.unit.map f⟩

private def Solves {κ : Type*} (Y : Matrix ι κ R⟦X⟧) : Prop :=
  (S.q : R⟦X⟧) • Y.map (PowerSeries.derivative (R := R)) = S.A.map (fun a : R[X] => (a : R⟦X⟧)) * Y

private def fund [Algebra ℚ R] : Matrix ι ι R⟦X⟧ :=
  .of fun i j => .mk fun n => (n.factorial : ℚ)⁻¹ • (Ring.inverse (S.q.coeff 0) ^ n * (higher S.q S.A n i j).coeff 0)

private def Arithmetic : Prop := ∀ k, IsAlgebraic ℤ (S.q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((S.A i j).coeff k)

private def Flat : Prop := S.Arithmetic ∧
  ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ i j k, ∃ c : R, IsIntegral ℤ c ∧ M ^ p * (higher S.q S.A p i j).coeff k = p * c

private def IsG [Algebra ℚ R] : Prop := S.Arithmetic ∧ ∀ i j, SmallDenominators (S.fund i j)

private def Irred [Algebra ℚ R] : Prop := ∀ h : Matrix ι ι R[X], ∑ i, ∑ j, (h i j : R⟦X⟧) * S.fund i j = 0 → h = 0

private def _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.Puiseux [Algebra ℚ R] (u : R[X]) (B : Matrix ι ι R[X]) : Prop :=
  ∃ (H : Matrix ι ι R⟦X⟧) (e : ι → ℚ), H.det ≠ 0 ∧
    (u : R⟦X⟧) • ((PowerSeries.X : R⟦X⟧) • H.map (PowerSeries.derivative (R := R)) + H * diagonal fun i => algebraMap ℚ R⟦X⟧ (e i)) =
      B.map (fun a : R[X] => (a : R⟦X⟧)) * H

private def deg : ℕ := 1 + max S.q.natDegree (Finset.univ.sup fun ij : ι × ι => (S.A ij.1 ij.2).natDegree)

private def Tame [Algebra ℚ R] : Prop :=
  S.q.Splits ∧ (∀ s, Puiseux (taylor s S.q) (S.A.map fun a => X * taylor s a)) ∧
    Puiseux (reflect S.deg S.q) (S.A.map fun a => -reflect S.deg (X * a))

private def IsBetti (S : Sys ℂ ι) (E : Subfield ℂ) (B : ℂ → Matrix ι ι ℂ) : Prop :=
  (∀ z, IsUnit (B z)) ∧ ∀ (U : Set ℂ) (y : ℂ → ι → ℂ), IsOpen U → Convex ℝ U →
    (∀ z ∈ U, S.q.eval z ≠ 0 ∧ HasDerivAt y ((S.q.eval z)⁻¹ • S.A.map (eval z) *ᵥ y z) z) →
    ∀ a ∈ U, ∀ b ∈ U, (∀ i, ((B a)⁻¹ *ᵥ y a) i ∈ E) → ∀ i, ((B b)⁻¹ *ᵥ y b) i ∈ E

private def AlgebraicMonodromy (S : Sys ℂ ι) : Prop := ∃ (E : Subfield ℂ) (B : _), FiniteDimensional ℚ E ∧ S.IsBetti E B

private def Algebraic [Algebra ℚ R] : Prop := ∀ i j, IsAlgebraic R[X] (S.fund i j)

end Sys
end PCurvatureTheory
end

-- === PCurvature.Basic.FundamentalMatrix ===
section

namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries
variable {R R' ι κ : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]

namespace Fund
variable {α β γ : Type*}

private theorem leibniz_pow (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (a : R) (n : ℕ) : a * D (a ^ n) = n * a ^ n * D a := by
  induction n with
  | zero => simp [show D 1 = 0 by simpa using hD 1 1]
  | succ n ih => rw [pow_succ, hD]; push_cast; linear_combination a * ih

private theorem leibniz_mul [Fintype β] (D : R →+ R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp [mul_apply, hD, Finset.sum_add_distrib, add_comm, mul_comm]

private theorem leibniz_smul (D : R → R) (hD : ∀ a b, D (a * b) = a * D b + b * D a) (c : R) (M : Matrix α β R) :
    (c • M).map D = c • M.map D + D c • M := by
  ext i j
  simp [hD, mul_comm]

private theorem deriv_mul [Fintype β] (M : Matrix α β R⟦X⟧) (N : Matrix β γ R⟦X⟧) :
    (M * N).map (PowerSeries.derivative (R := R)) = M.map (PowerSeries.derivative (R := R)) * N + M * N.map (PowerSeries.derivative (R := R)) :=
  leibniz_mul (PowerSeries.derivative (R := R)).toLinearMap.toAddMonoidHom (fun a b => by simp) M N

private theorem deriv_smul (c : R⟦X⟧) (M : Matrix α β R⟦X⟧) :
    (c • M).map (PowerSeries.derivative (R := R)) = c • M.map (PowerSeries.derivative (R := R)) + PowerSeries.derivative (R := _) c • M :=
  leibniz_smul _ (fun a b => by simp) c M

private theorem deriv_const (c : Matrix α β R) : (c.map (PowerSeries.C (R := R))).map (PowerSeries.derivative (R := R)) = 0 :=
  Matrix.ext fun i j => by simp

private theorem poly_smul (p : R[X]) (y : R⟦X⟧) : p • y = (p : R⟦X⟧) * y := by
  simp [Algebra.smul_def, PowerSeries.algebraMap_apply']

private theorem higher_succ_apply (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) (i j : ι) : higher q A (n + 1) i j =
    q * derivative (higher q A n i j) - n * derivative q * higher q A n i j + ∑ k, higher q A n i k * A k j := rfl

private def sol [Algebra ℚ R] (B : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => (n + 1 : ℚ)⁻¹ • ∑ k ∈ Finset.range (n + 1), B k * sol B (n - k)

private theorem exists_solution [Algebra ℚ R] (B : Matrix ι ι R⟦X⟧) :
    ∃ Y : Matrix ι ι R⟦X⟧, Y.map (PowerSeries.derivative (R := R)) = B * Y ∧ Y.map (PowerSeries.constantCoeff (R := R)) = 1 := by
  refine ⟨.of fun i j => .mk fun n => sol (fun k => B.map (PowerSeries.coeff k)) n i j, ?_, by ext; simp [sol]⟩
  ext i j n
  have h (a : R) : (n + 1 : ℚ)⁻¹ • a * (n + 1) = a := by
    rw [mul_comm, show (n + 1 : R) = algebraMap ℚ R (n + 1) by simp, ← Algebra.smul_def, smul_inv_smul₀ (by positivity)]
  rw [map_apply, PowerSeries.coeff_derivative, of_apply, PowerSeries.coeff_mk, sol, Matrix.smul_apply, h]
  simp only [Matrix.sum_apply, mul_apply, map_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]
  simp

end Fund
open Fund

private theorem higher_map (f : R →+* R') (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    higher (q.map f) (A.map (Polynomial.map f)) n = (higher q A n).map (Polynomial.map f) := by
  induction n with
  | zero => simp [higher]
  | succ n ih => exact Matrix.ext fun i j => by simp [higher_succ_apply, ih, Polynomial.map_sum]

private theorem higher_mul (c q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) : higher (c * q) (c • A) n = c ^ n • higher q A n := by
  have hD (a b : R[X]) : derivative (a * b) = a * derivative b + b * derivative a := by rw [derivative_mul]; ring
  induction n with
  | zero => simp [higher]
  | succ n ih =>
    simp only [higher, ih, leibniz_smul _ hD, hD, Matrix.smul_mul, Matrix.mul_smul]
    linear_combination (norm := module) leibniz_pow _ hD c n • q • higher q A n

private theorem higher_taylor (a : R) (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    higher (taylor a q) (A.map (taylor a)) n = (higher q A n).map (taylor a) := by
  have h (p : R[X]) : derivative (taylor a p) = taylor a (derivative p) := by simp [taylor_apply, derivative_comp]
  have h' (n : ℕ) : taylor a (n : R[X]) = n := by simp [taylor_apply]
  induction n with
  | zero => simp [higher]
  | succ n ih => exact Matrix.ext fun i j => by simp [higher_succ_apply, ih, h, h']

private theorem natDegree_higher_le {q : R[X]} {A : Matrix ι ι R[X]} {d : ℕ} (hq : q.natDegree ≤ d) (hA : ∀ i j, (A i j).natDegree ≤ d)
    (n : ℕ) (i j : ι) : (higher q A n i j).natDegree ≤ n * d := by
  have h (p : R[X]) : (derivative p).natDegree ≤ p.natDegree := (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  induction n generalizing j with
  | zero => by_cases h : i = j <;> simp [higher, one_apply, h]
  | succ n ih =>
    rw [higher_succ_apply]
    refine natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
    · exact (natDegree_mul_le_of_le hq ((h _).trans (ih j))).trans_eq (by ring)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast n).le ((h _).trans hq)) (ih j)).trans_eq (by ring)
    · exact (natDegree_mul_le_of_le (ih k) (hA k j)).trans_eq (by ring)

private theorem higher_solves {B : Type*} [CommRing B] (f : R[X] →+* B) (D : B →+ B) (hD : ∀ a b, D (a * b) = a * D b + b * D a)
    (hf : ∀ a, D (f a) = f (derivative a)) {q : R[X]} {A : Matrix ι ι R[X]} {Y : Matrix ι κ B} (h : f q • Y.map D = A.map f * Y) (n : ℕ) :
    f q ^ n • Y.map D^[n] = (higher q A n).map f * Y := by
  induction n with
  | zero => simp [higher]
  | succ n ih =>
    have h1 := congrArg (·.map D) ih
    have h2 := congrArg ((higher q A n).map f * ·) h
    have h3 : (higher q A (n + 1)).map f = f q • ((higher q A n).map f).map D - (n * D (f q)) • (higher q A n).map f +
        (higher q A n).map f * A.map f := by ext; simp [higher_succ_apply, hf, mul_apply]
    simp only [leibniz_smul _ hD, leibniz_mul _ hD, Matrix.mul_smul] at h1 h2
    rw [Function.iterate_succ', ← Matrix.map_map, h3]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
    linear_combination (norm := module) f q • h1 + h2 - (n * D (f q)) • ih - leibniz_pow _ hD (f q) n • Y.map D^[n]

namespace Sys
variable (S : Sys R ι)

omit [DecidableEq ι] in private theorem solves_iff {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} :
    S.Solves Y ↔ ∀ i j, (S.q : R⟦X⟧) * PowerSeries.derivative (R := _) (Y i j) = ∑ k, (S.A i k : R⟦X⟧) * Y k j := Matrix.ext_iff.symm

private theorem Solves.higher {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) (n : ℕ) :
    (S.q : R⟦X⟧) ^ n • Y.map (PowerSeries.derivative (R := R))^[n] = (PCurvatureTheory.higher S.q S.A n).map (fun a : R[X] => (a : R⟦X⟧)) * Y :=
  higher_solves (q := S.q) (A := S.A) (Y := Y) (coeToPowerSeries.ringHom (R := R)) (PowerSeries.derivative (R := R)).toLinearMap.toAddMonoidHom (fun a b => by simp)
    PowerSeries.derivative_coe h n

omit [DecidableEq ι] in private theorem Solves.mul_const {S : Sys R ι} [Fintype κ] {μ : Type*} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) (c : Matrix κ μ R) :
    S.Solves (Y * c.map (PowerSeries.C (R := R))) := by
  rw [Solves, Fund.deriv_mul, Fund.deriv_const, Matrix.mul_zero, add_zero, ← Matrix.smul_mul, h, Matrix.mul_assoc]

private theorem _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.Fund.derivative_map (f : R →+* R') (y : R⟦X⟧) :
    PowerSeries.derivative (R := _) (PowerSeries.map f y) = PowerSeries.map f (PowerSeries.derivative (R := _) y) := by
  ext; simp [PowerSeries.coeff_derivative]

omit [DecidableEq ι] in private theorem Solves.map {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) (f : R →+* R') : (S.map f).Solves (Y.map (PowerSeries.map f)) :=
  solves_iff.2 fun i j => by
    simpa [Sys.map, Fund.derivative_map, polynomial_map_coe] using congrArg (PowerSeries.map f) (solves_iff.1 h i j)

omit [Fintype ι] [DecidableEq ι] in private theorem q_ne_zero [Nontrivial R] : S.q ≠ 0 := fun h => by simpa [h] using S.unit

omit [DecidableEq ι] in private theorem natDegree_q_lt : S.q.natDegree < S.deg := by unfold deg; omega

omit [DecidableEq ι] in private theorem natDegree_A_lt (i j : ι) : (S.A i j).natDegree < S.deg := by
  have := Finset.le_sup (f := fun ij : ι × ι => (S.A ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  simp only [deg] at this ⊢
  omega

omit [Fintype ι] [DecidableEq ι] in private theorem isUnit_coe_q : IsUnit (S.q : R⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using S.unit)

variable [Algebra ℚ R] [Algebra ℚ R']

private theorem Solves.eq_fund_mul {S : Sys R ι} {Y : Matrix ι κ R⟦X⟧} (h : S.Solves Y) :
    Y = S.fund * (Y.map (PowerSeries.constantCoeff (R := R))).map (PowerSeries.C (R := R)) := by
  ext i j n
  have h1 : S.q.coeff 0 ^ n * ((n.factorial : ℚ) • PowerSeries.coeff n (Y i j)) =
      ∑ k, (PCurvatureTheory.higher S.q S.A n i k).coeff 0 * PowerSeries.constantCoeff (Y k j) := by
    rw [Nat.cast_smul_eq_nsmul]
    simpa [mul_apply, PowerSeries.constantCoeff_iterate_derivative] using congrArg (fun M => PowerSeries.constantCoeff (M i j)) (h.higher n)
  simp only [mul_apply, map_sum, map_apply, PowerSeries.coeff_mul_C, fund, of_apply, PowerSeries.coeff_mk, smul_mul_assoc, mul_assoc]
  rw [← Finset.smul_sum, ← Finset.mul_sum, ← h1, ← mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ S.unit, one_pow, one_mul,
    inv_smul_smul₀ (by positivity)]

private theorem Solves.eq_fund {S : Sys R ι} {Y : Matrix ι ι R⟦X⟧} (h : S.Solves Y) (h0 : Y.map (PowerSeries.constantCoeff (R := R)) = 1) :
    Y = S.fund := h.eq_fund_mul.trans (by rw [h0]; simp)

private theorem solves_fund : S.Solves S.fund := by
  obtain ⟨u, hu⟩ := S.isUnit_coe_q.exists_right_inv
  obtain ⟨Y, hY, h0⟩ := exists_solution (u • S.A.map fun a : R[X] => (a : R⟦X⟧))
  have h : S.Solves Y := by rw [Solves, hY, Matrix.smul_mul, smul_smul, hu, one_smul]
  exact h.eq_fund h0 ▸ h

private theorem constantCoeff_fund_apply (i j : ι) : PowerSeries.constantCoeff (S.fund i j) = (1 : Matrix ι ι R) i j := by
  by_cases h : i = j <;> simp [fund, PCurvatureTheory.higher, one_apply, h]

private theorem constantCoeff_fund : S.fund.map (PowerSeries.constantCoeff (R := R)) = 1 := Matrix.ext S.constantCoeff_fund_apply

private theorem isUnit_fund : IsUnit S.fund := by
  rw [isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, constantCoeff_fund]
  simp

private theorem fund_map (f : R →+* R') : (S.map f).fund = S.fund.map (PowerSeries.map f) := by
  refine ((S.solves_fund.map f).eq_fund (Matrix.ext fun i j => ?_)).symm
  change f (PowerSeries.constantCoeff (S.fund i j)) = _
  by_cases h : i = j <;> simp [constantCoeff_fund_apply, one_apply, h]

private def span : Submodule R[X] R⟦X⟧ := .span R[X] (Set.range fun ij : ι × ι => S.fund ij.1 ij.2)

private def Within [Fintype κ] [DecidableEq κ] (T : Sys R κ) (S : Sys R ι) : Prop := ∃ d : R[X], d ≠ 0 ∧ ∀ i j, d • T.fund i j ∈ S.span

private theorem mem_span {y : R⟦X⟧} : y ∈ S.span ↔ ∃ h : Matrix ι ι R[X], ∑ i, ∑ j, (h i j : R⟦X⟧) * S.fund i j = y := by
  simp only [span, Submodule.mem_span_range_iff_exists_fun, poly_smul, Fintype.sum_prod_type]
  exact ⟨fun ⟨c, h⟩ => ⟨.of fun i j => c (i, j), h⟩, fun ⟨c, h⟩ => ⟨fun ij => c ij.1 ij.2, h⟩⟩

private theorem fund_mem_span (i j : ι) : S.fund i j ∈ S.span := Submodule.subset_span ⟨(i, j), rfl⟩

private theorem coe_mul_mem_span (p : R[X]) {y : R⟦X⟧} (h : y ∈ S.span) : (p : R⟦X⟧) * y ∈ S.span := poly_smul p y ▸ S.span.smul_mem p h

private theorem derivative_mem_span {y : R⟦X⟧} (h : y ∈ S.span) : (S.q : R⟦X⟧) * PowerSeries.derivative (R := _) y ∈ S.span := by
  obtain ⟨c, rfl⟩ := S.mem_span.1 h
  simp only [map_sum, Finset.mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, solves_iff.1 S.solves_fund, PowerSeries.derivative_coe,
    mul_comm (S.fund i j)]
  exact add_mem (S.coe_mul_mem_span _ (sum_mem fun k _ => S.coe_mul_mem_span _ (S.fund_mem_span _ _)))
    (S.coe_mul_mem_span _ (S.coe_mul_mem_span _ (S.fund_mem_span _ _)))

private theorem irred_iff : S.Irred ↔ LinearIndependent R[X] fun ij : ι × ι => S.fund ij.1 ij.2 := by
  simp only [Fintype.linearIndependent_iff, poly_smul, Fintype.sum_prod_type]
  exact ⟨fun h c hc ij => congrFun₂ (h (.of fun i j => c (i, j)) hc) ij.1 ij.2,
    fun h c hc => Matrix.ext fun i j => h (fun ij => c ij.1 ij.2) hc (i, j)⟩

end Sys
end PCurvatureTheory
end

-- === PCurvature.ReductionToIrreducible.Burnside ===
section


namespace PCurvatureTheory.Reduce
open Polynomial Matrix
open scoped PowerSeries

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem algebraMap_eq (f : K[X]) : algebraMap K[X] K⟦X⟧ f = f := by
  simp [PowerSeries.algebraMap_apply']

private theorem smul_eq (f : K[X]) (y : K⟦X⟧) : f • y = f * y := by rw [Algebra.smul_def, algebraMap_eq]

private def fibre : (ι → K[X]) →ₗ[K] ι → K := (lcoeff K 0).compLeft ι

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem fibre_apply (h : ι → K[X]) (i : ι) : fibre h i = (h i).coeff 0 := rfl

private def step (S : Sys K ι) : (ι → K[X]) →ₗ[K] ι → K[X] :=
  S.q • derivative.compLeft ι + S.A.vecMulLinear.restrictScalars K

variable [CharZero K] (S : Sys K ι)

private def sol (c : ι → K) : ι → K⟦X⟧ := S.fund *ᵥ fun j => PowerSeries.C (c j)

private theorem derivative_sol (c : ι → K) (i : ι) :
    (S.q : K⟦X⟧) * PowerSeries.derivative (R := _) (sol S c i) = ∑ j, (S.A i j : K⟦X⟧) * sol S c j :=
  congrFun₂ (S.solves_fund.mul_const (Matrix.of fun j (_ : Unit) => c j)) i ()

private def pair (c : ι → K) : (ι → K[X]) →ₗ[K[X]] K⟦X⟧ := Fintype.linearCombination K[X] (sol S c)

private theorem pair_apply (c : ι → K) (h : ι → K[X]) : pair S c h = ∑ i, (h i : K⟦X⟧) * sol S c i := by
  simp only [pair, Fintype.linearCombination_apply, smul_eq]

private theorem constantCoeff_sol (c : ι → K) (i : ι) : PowerSeries.constantCoeff (sol S c i) = c i := by
  have (j : ι) : PowerSeries.constantCoeff (S.fund i j) = (1 : Matrix ι ι K) i j := congrFun₂ S.constantCoeff_fund i j
  simp [sol, mulVec, dotProduct, this, one_apply]

private theorem derivative_pair (c : ι → K) (h : ι → K[X]) :
    (S.q : K⟦X⟧) * PowerSeries.derivative (R := _) (pair S c h) = pair S c (step S h) := by
  have : step S h = S.q • (fun i => derivative (h i)) + ∑ i, h i • S.A i := by
    rw [← vecMul_eq_sum]; rfl
  rw [this, map_add, map_smul, map_sum, pair_apply, pair_apply, map_sum, smul_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, pair_apply, ← derivative_sol, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq, smul_eq_mul, smul_eq_mul]
  ring

private theorem pair_eq_zero (c : ι → K) (W : Set (ι → K[X])) (hW : ∀ h ∈ W, step S h ∈ W ∧ fibre h ⬝ᵥ c = 0) :
    ∀ h ∈ W, pair S c h = 0 := by
  have hq : IsUnit (S.q : K⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using S.unit)
  have (n : ℕ) : ∀ h ∈ W, PowerSeries.X ^ n ∣ pair S c h := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h hh
      have := ih _ (hW h hh).1
      rw [← derivative_pair, hq.dvd_mul_left] at this
      rw [PowerSeries.X_pow_dvd_iff] at this ⊢
      rintro (_ | m) hm
      · simpa [pair_apply, constantCoeff_sol, dotProduct] using (hW h hh).2
      · simpa [PowerSeries.coeff_derivative, Nat.cast_add_one_ne_zero] using this m (by omega)
  exact fun h hh => PowerSeries.ext fun n => PowerSeries.X_pow_dvd_iff.1 (this (n + 1) h hh) n n.lt_succ_self

private theorem map_fibre (hS : ∀ c ≠ 0, ∀ h, pair S c h = 0 → h = 0) (W : Submodule K (ι → K[X])) (hW : ∀ h ∈ W, step S h ∈ W)
    {h : ι → K[X]} (hh : h ∈ W) (h0 : h ≠ 0) : W.map fibre = ⊤ := by
  by_contra ht
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ht)
  obtain ⟨c, hc⟩ : ∃ c, ∀ v, f v = v ⬝ᵥ c := ⟨fun i => f fun j => if i = j then 1 else 0, f.pi_apply_eq_sum_univ⟩
  exact h0 (hS c (fun h => hf (LinearMap.ext fun v => by simp [hc, h])) h
    (pair_eq_zero S c W (fun g hg => ⟨hW g hg, (hc _).symm.trans (hk ⟨g, hg, rfl⟩)⟩) h hh))

private theorem schur [IsAlgClosed K] (hS : ∀ c ≠ 0, ∀ h, pair S c h = 0 → h = 0) (N : Submodule K[X] (ι → ι → K[X]))
    (hN : ∀ G ∈ N, (fun j => step S (G j)) ∈ N) {a b : ι} (hab : ∀ G ∈ N, G a = 0 → G b = 0) {H : ι → ι → K[X]} (hH : H ∈ N)
    (ha : H a ≠ 0) : ∃ t : K, H b = t • H a := by
  have : Nonempty ι := ⟨a⟩
  have top := map_fibre S hS ((N.map (LinearMap.proj a)).restrictScalars K) (by rintro _ ⟨G, hG, rfl⟩; exact ⟨_, hN G hG, rfl⟩) (h := H a) ⟨H, hH, rfl⟩ ha
  have (i : ι) : ∃ G ∈ N, fibre (G a) = (1 : Matrix ι ι K) i := by
    obtain ⟨_, ⟨G, hG, rfl⟩, h⟩ := top.ge (Submodule.mem_top (x := (1 : Matrix ι ι K) i))
    exact ⟨G, hG, h⟩
  choose w hw hw0 using this
  let W : Matrix ι ι K[X] := .of fun i => w i a
  let B : Matrix ι ι K := .of fun i => fibre (w i b)
  have hW : (constantCoeff (R := K)).mapMatrix W = 1 := Matrix.ext fun i j => by simpa [W] using congrFun (hw0 i) j
  have hd : W.det.coeff 0 = 1 := by rw [← constantCoeff_apply, RingHom.map_det, hW, det_one]
  have hA (i j : ι) : (W.adjugate i j).coeff 0 = (1 : Matrix ι ι K) i j := by
    rw [← adjugate_one, ← hW, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, map_apply, constantCoeff_apply]
  have graph (G) (hG : G ∈ N) : fibre (G b) = fibre (G a) ᵥ* B := by
    have := hab (W.det • G - ∑ i, (G a ᵥ* W.adjugate) i • w i) (sub_mem (N.smul_mem _ hG) (sum_mem fun i _ => N.smul_mem _ (hw i))) (by
      have := vecMul_eq_sum (G a ᵥ* W.adjugate) W
      rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one] at this
      rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero, Pi.smul_apply, this]
      exact Finset.sum_congr rfl fun i _ => (Pi.smul_apply _ (w i) a).symm)
    ext j
    simpa [sub_eq_zero, hd, hA, vecMul, dotProduct, one_apply, B] using congrArg (fun h => (h j).coeff 0) this
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue B.mulVecLin
  obtain ⟨c, hc⟩ := ht.exists_hasEigenvector
  have hB : B *ᵥ c = t • c := hc.apply_eq_smul
  refine ⟨t, sub_eq_zero.1 (hS c hc.2 (H b - t • H a) ?_)⟩
  refine pair_eq_zero S c {h | ∃ G ∈ N, G b - t • G a = h} ?_ _ ⟨H, hH, rfl⟩
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨⟨_, hN G hG, by simp⟩, by simp [graph G hG, ← dotProduct_mulVec, hB]⟩

private theorem irred_of_pair [IsAlgClosed K] (hS : ∀ c ≠ 0, ∀ h, pair S c h = 0 → h = 0) : S.Irred := by
  have col (j : ι) (h : ι → K[X]) : pair S (Pi.single j 1) h = ∑ i, (h i : K⟦X⟧) * S.fund i j := by
    simp [pair_apply, sol, mulVec, dotProduct, Pi.single_apply]
  have (s : Finset ι) : ∀ H : ι → ι → K[X], ∑ j ∈ s, pair S (Pi.single j 1) (H j) = 0 → ∀ j ∈ s, H j = 0 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      let N : Submodule K[X] (ι → ι → K[X]) := LinearMap.ker (∑ j ∈ insert a s, pair S (Pi.single j 1) ∘ₗ LinearMap.proj j)
      have mem (G) : G ∈ N ↔ ∑ j ∈ insert a s, pair S (Pi.single j 1) (G j) = 0 := by simp [N]
      have hab (b) (hb : b ∈ insert a s) (G) (hG : G ∈ N) (h0 : G a = 0) : G b = 0 :=
        (Finset.mem_insert.1 hb).elim (· ▸ h0) (ih G (by simpa [mem, has, h0] using hG) b)
      refine fun H hH b hb => hab b hb H ((mem H).2 hH) (by_contra fun ha => ?_)
      have (b) (hb : b ∈ insert a s) := schur S hS N (fun G hG => by
        simp only [mem, ← derivative_pair, ← Finset.mul_sum, ← map_sum, (mem G).1 hG, map_zero, mul_zero]) (hab b hb) ((mem H).2 hH) ha
      choose! t ht using this
      refine ha (hS (fun j => if j ∈ insert a s then t j else 0) (fun h => ha ?_) _ (Eq.trans ?_ hH))
      · rw [ht a (by simp), show t a = 0 by simpa using congrFun h a, zero_smul]
      · simp only [col]
        rw [pair_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sol, mulVec, dotProduct, apply_ite PowerSeries.C, map_zero, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ht j hj, Pi.smul_apply, smul_eq_C_mul, Polynomial.coe_mul, coe_C]
        ring
  intro h hh
  exact Matrix.ext fun i j => congrFun (this .univ (fun j i => h i j) (by simp only [col]; rwa [Finset.sum_comm]) j (by simp)) i

end PCurvatureTheory.Reduce
end

-- === PCurvature.Basic.Denominators.DividedDerivatives ===
section

namespace PCurvatureTheory.Den
open PowerSeries Finset
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private def hasse (m : ℕ) (y : R⟦X⟧) : R⟦X⟧ := .mk fun k => (k + m).choose m * coeff (k + m) y

private theorem iterate_eq_hasse (m : ℕ) (y : R⟦X⟧) : (derivative (R := R))^[m] y = m.factorial • hasse m y := by
  ext k
  rw [coeff_iterate_derivative, map_nsmul, Nat.ascFactorial_eq_factorial_mul_choose]
  simp [hasse, mul_assoc]

private theorem leibniz {B : Type*} [Ring B] (D : B → B) (N : B →+ B) (h : ∀ a b, N (a * b) = a * N b + D a * b) (a b : B) (n : ℕ) :
    N^[n] (a * b) = ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose i.1 • (D^[i.1] a * N^[i.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * N^[j] b), Function.iterate_succ_apply', ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [map_nsmul, h, smul_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.1 hi).symm]

private theorem pow_dvd_higher (S : Sys R ι) {p : ℕ} (hp : p.Prime) (h : ZeroCurvature S.q S.A p) (n : ℕ) (i j : ι) (k : ℕ) :
    (p : R) ^ (n / p) ∣ (higher S.q S.A n i j).coeff k := by
  obtain ⟨u, hu⟩ := (isUnit_iff_constantCoeff (φ := (S.q : R⟦X⟧)).2 (by simpa using S.unit)).exists_left_inv
  let D (H : Matrix ι ι R⟦X⟧) := H.map (derivative (R := R))
  let N : Matrix ι ι R⟦X⟧ →+ Matrix ι ι R⟦X⟧ := (derivative (R := R)).toAddMonoidHom.mapMatrix +
    .mulRight (u • S.A.map fun a : Polynomial R => (a : R⟦X⟧))
  have hN (H) : N H = D H + H * u • S.A.map fun a : Polynomial R => (a : R⟦X⟧) := rfl
  have eq (n i j) : (higher S.q S.A n i j : R⟦X⟧) = (S.q : R⟦X⟧) ^ n * N^[n] 1 i j := by
    induction n generalizing j with
    | zero => by_cases e : i = j <;> simp [higher, Matrix.one_apply, e]
    | succ n ih =>
      have e1 : (((higher S.q S.A n * S.A) i j : Polynomial R) : R⟦X⟧) =
          (S.q : R⟦X⟧) ^ n * (N^[n] 1 * S.A.map fun a : Polynomial R => (a : R⟦X⟧)) i j := by
        rw [Matrix.mul_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        simp [ih, Matrix.mul_apply, mul_sum, mul_assoc]
      have e2 : (S.q : R⟦X⟧) * derivative (R := R) ((S.q : R⟦X⟧) ^ n) = n * derivative (R := R) (S.q : R⟦X⟧) * (S.q : R⟦X⟧) ^ n := by
        cases n
        · simp
        · simp; ring
      have e3 : ((n : Polynomial R) : R⟦X⟧) = n := map_natCast Polynomial.coeToPowerSeries.ringHom n
      simp only [higher, Function.iterate_succ_apply', hN, D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, ← derivative_coe, ih, e1, e3, Matrix.mul_smul, Derivation.leibniz]
      linear_combination N^[n] 1 i j * e2 - (S.q : R⟦X⟧) ^ n * (N^[n] 1 * S.A.map fun a : Polynomial R => (a : R⟦X⟧)) i j * hu
  have entries (H : Matrix ι ι R⟦X⟧) (h : ∀ i j, (p : R⟦X⟧) ∣ H i j) : (p : Matrix ι ι R⟦X⟧) ∣ H := by
    choose c hc using h
    exact ⟨.of c, by rw [← nsmul_eq_mul]; exact Matrix.ext fun i j => by rw [hc, Matrix.smul_apply]; simp⟩
  obtain ⟨G, hG⟩ := entries (N^[p] 1) fun i j => by
    choose c hc using h i j
    have : (higher S.q S.A p i j : R⟦X⟧) = p • PowerSeries.mk c := by ext k; rw [map_nsmul]; simp [hc]
    rw [eq, nsmul_eq_mul] at this
    exact ⟨u ^ p * .mk c, by rw [mul_left_comm, ← this, ← mul_assoc, ← mul_pow, hu]; simp⟩
  have step (H) : (p : Matrix ι ι R⟦X⟧) ∣ N^[p] H := by
    rw [← mul_one H, leibniz D N]
    · refine dvd_sum fun ⟨a, b⟩ hab => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases ha : a = 0
      · exact ⟨H * G, by simp [ha, show b = p by omega, hG, ← mul_assoc, Nat.cast_comm p H]⟩
      by_cases hb : b = 0
      · suffices (p : Matrix ι ι R⟦X⟧) ∣ D^[p] H by simpa [hb, show a = p by omega]
        have (m : ℕ) (i j : ι) : D^[m] H i j = (derivative (R := R))^[m] (H i j) := by
          induction m with
          | zero => rfl
          | succ m ih => simp only [Function.iterate_succ_apply', ← ih]; rfl
        refine entries _ fun i j => ?_
        rw [this, iterate_eq_hasse, nsmul_eq_mul]
        exact (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos le_rfl)).mul_right _
      rw [nsmul_eq_mul]
      exact (Nat.cast_dvd_cast (hp.dvd_choose_self ha (by omega))).mul_right _
    · intro a b
      have : D (a * b) = a * D b + D a * b := Matrix.ext fun i j => by simp [D, Matrix.mul_apply, sum_add_distrib, mul_comm]
      rw [hN, hN, this, mul_add, mul_assoc]; abel
  have (m : ℕ) (H : Matrix ι ι R⟦X⟧) : ∃ G, N^[p * m] H = p ^ m • G := by
    induction m generalizing H with
    | zero => exact ⟨H, by simp⟩
    | succ m ih =>
      obtain ⟨G, hG⟩ := step H
      obtain ⟨G', hG'⟩ := ih G
      exact ⟨G', by rw [Nat.mul_succ, Function.iterate_add_apply, hG, ← nsmul_eq_mul, iterate_map_nsmul, hG', pow_succ', mul_smul]⟩
  obtain ⟨G, hG⟩ := this (n / p) (N^[n % p] 1)
  rw [← Function.iterate_add_apply, Nat.div_add_mod] at hG
  rw [← Polynomial.coeff_coe, eq, hG, Matrix.smul_apply, mul_smul_comm, map_nsmul]
  simp

variable {K : Type*} [Field K] [CharZero K]

private def divided (S : Sys K ι) (m : ℕ) : Matrix ι ι K⟦X⟧ := .of fun i j => .mk fun k => (higher S.q S.A m i j).coeff k / m.factorial

private theorem divided_mul (S : Sys K ι) (m : ℕ) : divided S m * S.fund = (S.q : K⟦X⟧) ^ m • S.fund.map (hasse m) := by
  have e : divided S m = (m.factorial : K)⁻¹ • (higher S.q S.A m).map fun a : Polynomial K => (a : K⟦X⟧) := by
    ext; simp [divided, div_eq_inv_mul]
  rw [e, Matrix.smul_mul, ← S.solves_fund.higher]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, iterate_eq_hasse, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul, mul_smul_comm]
  exact inv_smul_smul₀ (by simp [Nat.factorial_ne_zero]) _

end PCurvatureTheory.Den
end

-- === PCurvature.Basic.LinearDescent ===
section

namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries
variable {K L ι μ : Type*} [Field K] [Field L]

namespace Fund
section
variable [Algebra K L]

private def down (φ : L →ₗ[K] K) : L⟦X⟧ →+ K⟦X⟧ := .mk' (fun y => .mk fun n => φ (PowerSeries.coeff n y)) fun y z => by ext; simp

variable (φ : L →ₗ[K] K)

@[simp] theorem coeff_down (y : L⟦X⟧) (n : ℕ) : PowerSeries.coeff n (down φ y) = φ (PowerSeries.coeff n y) := by simp [down]

private theorem down_mul (a : K⟦X⟧) (y : L⟦X⟧) : down φ (PowerSeries.map (algebraMap K L) a * y) = a * down φ y := by
  ext n
  simp [PowerSeries.coeff_mul, ← Algebra.smul_def]

private theorem down_derivative (y : L⟦X⟧) : down φ (PowerSeries.derivative (R := _) y) = PowerSeries.derivative (R := _) (down φ y) := by
  ext n
  simpa [PowerSeries.coeff_derivative, mul_comm] using map_nsmul φ (n + 1) (PowerSeries.coeff (n + 1) y)

private theorem exists_down_coe (p : L[X]) : ∃ g : K[X], down φ p = g := by
  refine ⟨PowerSeries.trunc (p.natDegree + 1) (down φ p), PowerSeries.ext fun n => ?_⟩
  rw [coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · simp [coeff_eq_zero_of_natDegree_lt (not_lt.1 h)]

private theorem exists_forms [Fintype ι] (s : Finset μ) (c : μ → K) (v : μ → ι → L) (h : ∑ t ∈ s, c t • ∏ j, v t j ≠ 0) :
    ∃ φ : ι → L →ₗ[K] K, ∑ t ∈ s, c t * ∏ j, φ j (v t j) ≠ 0 := by
  classical
  contrapose! h
  let b := Module.Basis.ofVectorSpace K L
  let B := (s ×ˢ Finset.univ).biUnion fun t => (b.repr (v t.1 t.2)).support
  have hv (t) (ht : t ∈ s) (j) : v t j = ∑ β ∈ B, b.coord β (v t j) • b β :=
    (b.linearCombination_repr _).symm.trans <| Finsupp.linearCombination_apply_of_mem_supported K fun β hβ =>
      Finset.mem_biUnion.2 ⟨(t, j), by simpa using ht, hβ⟩
  calc _ = ∑ t ∈ s, ∑ p ∈ Fintype.piFinset fun _ => B, (c t * ∏ j, b.coord (p j) (v t j)) • ∏ j, b (p j) :=
        Finset.sum_congr rfl fun t ht => by
          rw [Finset.prod_congr rfl fun j _ => hv t ht j, Finset.prod_univ_sum]
          simp only [Finset.smul_sum, Finset.prod_smul, smul_smul]
    _ = 0 := Finset.sum_comm.trans <| Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_smul, h fun j => b.coord (p j), zero_smul]

private theorem exists_down_det [Fintype ι] [DecidableEq ι] {H : Matrix ι ι L⟦X⟧} (h : H.det ≠ 0) :
    ∃ φ : ι → L →ₗ[K] K, (Matrix.of fun i j => down (φ j) (H i j)).det ≠ 0 := by
  obtain ⟨n, hn⟩ := not_forall.1 (mt (PowerSeries.forall_coeff_eq_zero _).1 h)
  simp only [det_apply, Units.smul_def, map_sum, map_zsmul, PowerSeries.coeff_prod, Finset.smul_sum] at hn
  obtain ⟨φ, hφ⟩ := exists_forms (Finset.univ ×ˢ Finset.univ.finsuppAntidiag n) (fun t : Equiv.Perm ι × _ => ((t.1.sign : ℤ) : K))
    (fun t j => PowerSeries.coeff (t.2 j) (H (t.1 j) j)) (by simpa only [Finset.sum_product, Int.cast_smul_eq_zsmul] using hn)
  refine ⟨φ, fun h => hφ ?_⟩
  have := congrArg (PowerSeries.coeff n) h
  simp only [det_apply, Units.smul_def, map_sum, map_zsmul, PowerSeries.coeff_prod, Finset.smul_sum] at this
  simpa [Finset.sum_product] using this

end

private theorem transcendental_iff_powers {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : A} :
    Transcendental R x ↔ LinearIndependent R fun n : ℕ => x ^ n := by
  have : (fun n : ℕ => x ^ n) = (aeval (R := R) x).toLinearMap ∘ basisMonomials R := by ext; simp
  rw [transcendental_iff_injective, this]
  exact ⟨fun h => (basisMonomials R).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h),
    LinearMap.injective_of_linearIndependent (basisMonomials R).span_eq⟩

end Fund
open Fund

private theorem linearIndependent_series_map (f : K →+* L) {y : μ → K⟦X⟧} :
    LinearIndependent L[X] (fun i => PowerSeries.map f (y i)) ↔ LinearIndependent K[X] y := by
  simp only [linearIndependent_iff', poly_smul]
  refine ⟨fun h s g hg i hi => (Polynomial.map_eq_zero f).1 (h s (fun i => (g i).map f) ?_ i hi), fun h s g hg i hi => ?_⟩
  · simpa [polynomial_map_coe] using congrArg (PowerSeries.map f) hg
  let := f.toAlgebra
  refine Polynomial.ext fun n => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  choose p hp using fun i => exists_down_coe φ (g i)
  have : p i = 0 := h s p (by
    rw [← map_zero (down φ), ← hg, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, ← hp, ← down_mul, mul_comm]; rfl) i hi
  simpa [this] using congrArg (PowerSeries.coeff n) (hp i)

private theorem isAlgebraic_series_map (f : K →+* L) {y : K⟦X⟧} : IsAlgebraic L[X] (PowerSeries.map f y) ↔ IsAlgebraic K[X] y := by
  rw [← not_iff_not, ← Transcendental, ← Transcendental, transcendental_iff_powers, transcendental_iff_powers]
  simpa using linearIndependent_series_map f (y := fun n : ℕ => y ^ n)

variable [CharZero K] [CharZero L] [Fintype ι] [DecidableEq ι]

private theorem puiseux_iff {u : K[X]} {B : Matrix ι ι K[X]} : Puiseux u B ↔ ∃ (H : Matrix ι ι K⟦X⟧) (e : ι → ℚ), H.det ≠ 0 ∧ ∀ i j,
    (u : K⟦X⟧) * (PowerSeries.X * PowerSeries.derivative (R := _) (H i j) + PowerSeries.C (e j : K) * H i j) = ∑ k, (B i k : K⟦X⟧) * H k j := by
  refine exists₂_congr fun H e => and_congr_right fun _ => Matrix.ext_iff.symm.trans (forall₂_congr fun i j => ?_)
  rw [Matrix.smul_apply, Matrix.add_apply, mul_diagonal, mul_comm (H i j), PowerSeries.algebraMap_apply, eq_ratCast]
  rfl

private theorem puiseux_ordinary {u : K[X]} (hu : u.coeff 0 ≠ 0) (B : Matrix ι ι K[X]) : Puiseux u (B.map (X * ·)) := by
  let S : Sys K ι := ⟨u, B, hu.isUnit⟩
  refine puiseux_iff.2 ⟨S.fund, 0, ((isUnit_iff_isUnit_det _).1 S.isUnit_fund).ne_zero, fun i j => ?_⟩
  have : (u : K⟦X⟧) * _ = ∑ k, (B i k : K⟦X⟧) * S.fund k j := Sys.solves_iff.1 S.solves_fund i j
  simp [mul_left_comm (u : K⟦X⟧), this, Finset.mul_sum, mul_assoc]

private theorem Sys.puiseux_of_ordinary (S : Sys K ι) {s : K} (h : S.q.eval s ≠ 0) : Puiseux (taylor s S.q) (S.A.map fun a => X * taylor s a) :=
  puiseux_ordinary (by simpa using h) (S.A.map (taylor s))

private theorem puiseux_map (f : K →+* L) {u : K[X]} {B : Matrix ι ι K[X]} : Puiseux (u.map f) (B.map (Polynomial.map f)) ↔ Puiseux u B := by
  simp only [puiseux_iff]
  refine ⟨fun ⟨H, e, h0, h⟩ => ?_, fun ⟨H, e, h0, h⟩ => ⟨(PowerSeries.map f).mapMatrix H, e, ?_, fun i j => ?_⟩⟩
  · let := f.toAlgebra
    obtain ⟨φ, hφ⟩ := exists_down_det (K := K) h0
    refine ⟨_, e, hφ, fun i j => ?_⟩
    have h := congrArg (down (φ j)) (h i j)
    have hm (a y) : down (φ j) (PowerSeries.map f a * y) = a * down (φ j) y := down_mul _ a y
    rw [← PowerSeries.map_X f, ← map_ratCast f, ← PowerSeries.map_C] at h
    simpa only [map_apply, of_apply, polynomial_map_coe, hm, map_add, map_sum, down_derivative] using h
  · rwa [← RingHom.map_det, map_ne_zero_iff _ (PowerSeries.map_injective f f.injective)]
  · simpa [polynomial_map_coe, Fund.derivative_map] using congrArg (PowerSeries.map f) (h i j)

end PCurvatureTheory
end

-- === PCurvature.Basic.BaseChange ===
section

namespace PCurvatureTheory.Sys
open Polynomial Matrix
open scoped PowerSeries
variable {K L ι : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] {S : Sys K ι} (f : K →+* L)

omit [CharZero K] [CharZero L] in private theorem _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.Fund.isIntegral_map {x : K} : IsIntegral ℤ (f x) ↔ IsIntegral ℤ x := isIntegral_algHom_iff f.toIntAlgHom f.injective

omit [CharZero K] [CharZero L] in private theorem _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.smallDenominators_map {y : K⟦X⟧} : SmallDenominators (PowerSeries.map f y) ↔ SmallDenominators y := by
  simp only [SmallDenominators, ← Fund.isIntegral_map f, map_mul, map_natCast, PowerSeries.coeff_map]

omit [CharZero K] [CharZero L] [Fintype ι] [DecidableEq ι] in private theorem arithmetic_map : (S.map f).Arithmetic ↔ S.Arithmetic := by
  have (x : K) : IsAlgebraic ℤ (f x) ↔ IsAlgebraic ℤ x := isAlgebraic_algHom_iff f.toIntAlgHom f.injective
  simp [Arithmetic, Sys.map, this]

private theorem flat_map : (S.map f).Flat ↔ S.Flat := by
  refine and_congr (arithmetic_map f) (exists_congr fun M => and_congr_right fun _ => forall₅_congr fun p hp i j k => ?_)
  have h1 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h2 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  simp only [← inv_mul_eq_iff_eq_mul₀ h1, ← inv_mul_eq_iff_eq_mul₀ h2, exists_eq_right']
  simp [Sys.map, higher_map, ← Fund.isIntegral_map f]

private theorem isG_map : (S.map f).IsG ↔ S.IsG := by simp [IsG, arithmetic_map, fund_map, smallDenominators_map]

private theorem irred_map : (S.map f).Irred ↔ S.Irred := by simp only [irred_iff, fund_map, map_apply, linearIndependent_series_map]

private theorem algebraic_map : (S.map f).Algebraic ↔ S.Algebraic := by simp only [Algebraic, fund_map, map_apply, isAlgebraic_series_map]

omit [CharZero K] [CharZero L] [DecidableEq ι] in private theorem deg_map : (S.map f).deg = S.deg := by simp [deg, Sys.map]

private theorem tame_map (h : S.q.Splits) : (S.map f).Tame ↔ S.Tame := by
  have key (s : K) : Puiseux (taylor (f s) (S.map f).q) ((S.map f).A.map fun a => X * taylor (f s) a) ↔
      Puiseux (taylor s S.q) (S.A.map fun a => X * taylor s a) := by
    rw [← puiseux_map f]
    simp [Sys.map, Function.comp_def]
  refine and_congr (iff_of_true (h.map f) h) (and_congr ⟨fun H s => (key s).1 (H _), fun H s => ?_⟩ ?_)
  · by_cases hs : (S.map f).q.eval s = 0
    · obtain ⟨s, rfl⟩ := h.mem_range_of_isRoot S.q_ne_zero (i := f) hs
      exact (key s).2 (H s)
    · exact puiseux_of_ordinary _ hs
  · rw [← puiseux_map f, deg_map]
    simp [Sys.map, Function.comp_def, ← reflect_map]

omit [Fintype ι] [DecidableEq ι] in private theorem arithmetic [NumberField K] (S : Sys K ι) : S.Arithmetic := by
  have (x : K) : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)
  simp [Arithmetic, this]

omit [CharZero K] [DecidableEq ι] in private theorem Arithmetic.exists_finset (h : S.Arithmetic) :
    ∃ t : Finset K, (∀ z ∈ t, IsAlgebraic ℤ z) ∧ ∀ k, S.q.coeff k ∈ t ∧ ∀ i j, (S.A i j).coeff k ∈ t := by
  refine ⟨(S.q.finite_range_coeff.union (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (S.A i j).finite_range_coeff)).toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion]
  refine ⟨?_, fun k => ⟨.inl ⟨k, rfl⟩, fun i j => .inr ⟨i, j, k, rfl⟩⟩⟩
  rintro _ (⟨k, rfl⟩ | ⟨i, j, k, rfl⟩)
  exacts [(h k).1, (h k).2 i j]

omit [CharZero K] [CharZero L] [Fintype ι] [DecidableEq ι] in private theorem exists_eq_map (S : Sys L ι) (h : ∀ k, S.q.coeff k ∈ Set.range f ∧ ∀ i j, (S.A i j).coeff k ∈ Set.range f) :
    ∃ T : Sys K ι, T.map f = S := by
  have lift (p : L[X]) (hp : ∀ k, p.coeff k ∈ Set.range f) : ∃ g : K[X], g.map f = p := (mem_lifts p).1 ((lifts_iff_coeff_lifts p).2 hp)
  obtain ⟨q, hq⟩ := lift S.q fun k => (h k).1
  choose A hA using fun i j => lift (S.A i j) fun k => (h k).2 i j
  refine ⟨⟨q, .of A, by simpa [← hq] using S.unit⟩, ?_⟩
  cases S
  simp only [Sys.map, Sys.mk.injEq]
  exact ⟨hq, Matrix.ext hA⟩

private theorem _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.Fund.exists_galois (s : Finset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ IsGalois ℚ F ∧ ∀ z ∈ s, z ∈ F := by
  let P := ∏ z ∈ s, minpoly ℚ z
  let F := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have : P.IsSplittingField ℚ F := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have := IsSplittingField.finiteDimensional F P
  have := Normal.of_isSplittingField (E := F) P
  refine ⟨F, {}, {}, fun z hz => IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨?_, ?_⟩)⟩
  · exact Finset.prod_ne_zero_iff.2 fun z hz => minpoly.ne_zero (hs z hz).isIntegral
  · exact (map_prod _ _ _).trans (Finset.prod_eq_zero hz (minpoly.aeval ℚ z))

omit [DecidableEq ι] in private theorem Arithmetic.exists_field {S : Sys ℂ ι} (h : S.Arithmetic) (s : Finset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ IsGalois ℚ F ∧ (∀ z ∈ s, z ∈ F) ∧ ∃ T : Sys F ι, T.map (algebraMap F ℂ) = S ∧ T.q.Splits := by
  obtain ⟨t, ht, hS⟩ := h.exists_finset
  simp only [IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ] at ht
  have lift (F : IntermediateField ℚ ℂ) (hF : ∀ z ∈ t, z ∈ F) : ∃ T : Sys F ι, T.map (algebraMap F ℂ) = S :=
    S.exists_eq_map _ fun k => ⟨⟨⟨_, hF _ (hS k).1⟩, rfl⟩, fun i j => ⟨⟨_, hF _ ((hS k).2 i j)⟩, rfl⟩⟩
  have hr (z) (hz : z ∈ S.q.roots.toFinset) : IsAlgebraic ℚ z := by
    obtain ⟨F, _, -, hF⟩ := Fund.exists_galois t ht
    obtain ⟨T, rfl⟩ := lift F hF
    exact IsAlgebraic.restrictScalars ℚ (S := F) ⟨T.q, mem_aroots.1 (Multiset.mem_toFinset.1 hz)⟩
  obtain ⟨F, h1, h2, hF⟩ := Fund.exists_galois (s ∪ (t ∪ S.q.roots.toFinset)) (by simp only [Finset.forall_mem_union]; exact ⟨hs, ht, hr⟩)
  simp only [Finset.forall_mem_union] at hF
  obtain ⟨T, rfl⟩ := lift F hF.2.1
  exact ⟨F, h1, h2, hF.1, T, rfl, .of_splits_map (algebraMap F ℂ) (IsAlgClosed.splits _) fun z hz => ⟨⟨z, hF.2.2 z (Multiset.mem_toFinset.2 hz)⟩, rfl⟩⟩

omit [CharZero K] in private theorem _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.Fund.exists_denominator (t : Finset K) (ht : ∀ z ∈ t, IsAlgebraic ℤ z) : ∃ M : ℕ, 0 < M ∧ ∀ z ∈ t, IsIntegral ℤ (M * z) := by
  choose! m h0 hm using fun z hz => (ht z hz).exists_integral_multiple
  refine ⟨(∏ z ∈ t, m z).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 h0), fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem m hz)
  rw [← Int.cast_natCast, hc, ← zsmul_eq_mul, mul_comm, mul_smul]
  exact (hm z hz).zsmul c

omit [CharZero K] in private theorem Arithmetic.exists_denominator (h : S.Arithmetic) : ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ (M * (S.q.coeff 0)⁻¹) ∧
    ∀ k, IsIntegral ℤ (M * S.q.coeff k) ∧ (∀ i j, IsIntegral ℤ (M * (S.A i j).coeff k)) ∧ ∀ n i j, IsIntegral ℤ (M ^ n * (higher S.q S.A n i j).coeff k) := by
  classical
  obtain ⟨t, ht, hS⟩ := h.exists_finset
  obtain ⟨M, h0, hM⟩ := Fund.exists_denominator (insert (S.q.coeff 0)⁻¹ t) ((Finset.forall_mem_insert _ _ _).2 ⟨(h 0).1.inv, ht⟩)
  rw [Finset.forall_mem_insert] at hM
  refine ⟨M, h0, hM.1, fun k => ⟨hM.2 _ (hS k).1, fun i j => hM.2 _ ((hS k).2 i j), fun n i j => ?_⟩⟩
  let g := algebraMap (integralClosure ℤ K) K
  have lift (p : K[X]) (hp : ∀ k, p.coeff k ∈ t) : ∃ r, Polynomial.map g r = M * p :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, hM.2 _ (hp k)⟩, by simp [g]⟩)
  obtain ⟨q, hq⟩ := lift S.q fun k => (hS k).1
  choose A hA using fun i j => lift (S.A i j) fun k => (hS k).2 i j
  have e := higher_map g q (.of A) n
  rw [hq, show (Matrix.of A).map (Polynomial.map g) = (M : K[X]) • S.A from Matrix.ext hA, higher_mul, ← Nat.cast_pow] at e
  have e := congrArg (fun H => (H i j).coeff k) e
  simp only [Matrix.smul_apply, smul_eq_mul, coeff_natCast_mul, map_apply, coeff_map] at e
  rw [← Nat.cast_pow, e]
  exact ((higher q (.of A) n i j).coeff k).2

end PCurvatureTheory.Sys
end

-- === PCurvature.Basic.Operations ===
section

namespace PCurvatureTheory.Sys
open Polynomial Matrix
open scoped PowerSeries Kronecker
variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (S : Sys R ι) (T : Sys R κ)

private def reindex (e : κ ≃ ι) : Sys R κ := ⟨S.q, S.A.submatrix e e, S.unit⟩

private def scale (c : R[X]) (h : IsUnit (c.coeff 0)) : Sys R ι := ⟨c * S.q, c • S.A, by simpa using h.mul S.unit⟩

private def sum : Sys R (ι ⊕ κ) := ⟨S.q * T.q, fromBlocks (T.q • S.A) 0 0 (S.q • T.A), by simpa using S.unit.mul T.unit⟩

private def dual : Sys R ι := ⟨S.q, -S.Aᵀ, S.unit⟩

private def tensor : Sys R (ι × κ) := ⟨S.q * T.q, (T.q • S.A) ⊗ₖ 1 + 1 ⊗ₖ (S.q • T.A), by simpa using S.unit.mul T.unit⟩

private def shift (a : R) (h : IsUnit (S.q.eval a)) : Sys R ι := ⟨taylor a S.q, S.A.map (taylor a), by simpa using h⟩

private def expand (n : ℕ) (h : n ≠ 0) : Sys R ι :=
  ⟨Polynomial.expand R n S.q, ((n : R[X]) * X ^ (n - 1)) • S.A.map (Polynomial.expand R n), by
    simpa [coeff_expand (Nat.pos_of_ne_zero h)] using S.unit⟩

private theorem _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.Fund.coe_expand (n : ℕ) (h : n ≠ 0) (p : R[X]) : (Polynomial.expand R n p : R⟦X⟧) = PowerSeries.expand n h (p : R⟦X⟧) := by
  ext k
  simp [coeff_expand (Nat.pos_of_ne_zero h), PowerSeries.coeff_expand]

private theorem _root_.OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1.PCurvatureTheory.Fund.derivative_expand (n : ℕ) (h : n ≠ 0) (y : R⟦X⟧) :
    PowerSeries.derivative (R := _) (PowerSeries.expand n h y) = (n : R⟦X⟧) * PowerSeries.X ^ (n - 1) * PowerSeries.expand n h (PowerSeries.derivative (R := _) y) := by
  simp only [PowerSeries.expand_apply, PowerSeries.derivative_subst (PowerSeries.HasSubst.X_pow h), PowerSeries.derivative_pow,
    PowerSeries.derivative_X]
  ring

variable [Algebra ℚ R]

private theorem fund_reindex (e : κ ≃ ι) : (S.reindex e).fund = S.fund.submatrix e e := by
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) (by rw [← submatrix_map, constantCoeff_fund, submatrix_one_equiv])).symm
  exact (solves_iff.1 S.solves_fund (e i) (e j)).trans (e.sum_comp _).symm

private theorem fund_scale (c : R[X]) (h) : (S.scale c h).fund = S.fund := by
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) S.constantCoeff_fund).symm
  simp [scale, mul_assoc, solves_iff.1 S.solves_fund, Finset.mul_sum]

private theorem fund_sum : (S.sum T).fund = fromBlocks S.fund 0 0 T.fund := by
  refine (Solves.eq_fund (solves_iff.2 ?_) (by simp [fromBlocks_map, constantCoeff_fund, Matrix.map_zero _ (map_zero (PowerSeries.constantCoeff (R := R)))])).symm
  rintro (i | i) (j | j)
  · simp [sum, mul_comm S.q, mul_assoc, solves_iff.1 S.solves_fund, Finset.mul_sum]
  · simp [sum]
  · simp [sum]
  · simp [sum, mul_assoc, solves_iff.1 T.solves_fund, Finset.mul_sum]

private theorem fund_dual : S.dual.fund = S.fund⁻¹ᵀ := by
  have hu := (isUnit_iff_isUnit_det _).1 S.isUnit_fund
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) ?_).symm
  · have h := congrArg (fun M => ((S.q : R⟦X⟧) • M.map (PowerSeries.derivative (R := R))) * S.fund⁻¹) (nonsing_inv_mul _ hu)
    have h1 : (1 : Matrix ι ι R⟦X⟧).map (PowerSeries.derivative (R := R)) = 0 := by simpa using Fund.deriv_const (1 : Matrix ι ι R)
    simp only [Fund.deriv_mul, smul_add, h1, smul_zero, zero_mul] at h
    rw [← Matrix.mul_smul S.fund⁻¹, S.solves_fund] at h
    simp only [add_mul, Matrix.smul_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_eq_zero_iff_eq_neg] at h
    simpa [dual, mul_apply, mul_comm] using congrFun₂ h j i
  · have h := congrArg (·.map (PowerSeries.constantCoeff (R := R))) (nonsing_inv_mul _ hu)
    simpa [Matrix.map_mul, constantCoeff_fund, transpose_map, Matrix.map_one _ (map_zero (PowerSeries.constantCoeff (R := R))) (map_one _)] using h

private theorem fund_tensor : (S.tensor T).fund = S.fund ⊗ₖ T.fund := by
  refine (Solves.eq_fund ?_ ?_).symm
  · have h : (S.tensor T).A.map (fun a : R[X] => (a : R⟦X⟧)) = (T.q : R⟦X⟧) • (S.A.map fun a : R[X] => (a : R⟦X⟧)) ⊗ₖ 1 +
        (S.q : R⟦X⟧) • (1 : Matrix ι ι R⟦X⟧) ⊗ₖ T.A.map fun a : R[X] => (a : R⟦X⟧) :=
      Matrix.ext fun i j => by simp [tensor, one_apply, apply_ite fun a : R[X] => (a : R⟦X⟧)]
    rw [Solves, h, add_mul, Matrix.smul_mul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← S.solves_fund, ← T.solves_fund]
    exact Matrix.ext fun i j => by simp [tensor]; ring
  · rw [← one_kronecker_one]
    exact Matrix.ext fun i j => by simp only [map_apply, kroneckerMap_apply, map_mul, constantCoeff_fund_apply]

private theorem fund_expand (n : ℕ) (h : n ≠ 0) : (S.expand n h).fund = S.fund.map (PowerSeries.expand n h) := by
  refine (Solves.eq_fund (solves_iff.2 fun i j => ?_) (by ext; simp [constantCoeff_fund_apply])).symm
  have := congrArg ((n : R⟦X⟧) * PowerSeries.X ^ (n - 1) * PowerSeries.expand n h ·) (solves_iff.1 S.solves_fund i j)
  have hn : ((n : R[X]) : R⟦X⟧) = n := map_natCast coeToPowerSeries.ringHom n
  simp only [map_mul, map_sum, Finset.mul_sum, mul_assoc] at this
  simp only [expand, map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_pow, coe_X, hn, Fund.coe_expand n h,
    Fund.derivative_expand, mul_assoc, ← this]
  ring

end PCurvatureTheory.Sys
end

-- === PCurvature.Basic.Denominators.IntegralityByValuations ===
section

namespace PCurvatureTheory.Den
open Polynomial Matrix
open scoped PowerSeries
variable {K ι κ : Type*} [Field K]

private theorem int_nat (n : ℕ) : IsIntegral ℤ (n : K) := natCast_mem (integralClosure ℤ K) n

private theorem int_dvd {a b : ℕ} {x : K} (h : IsIntegral ℤ (a * x)) (hd : a ∣ b) : IsIntegral ℤ (b * x) := by
  obtain ⟨c, rfl⟩ := hd
  have heq : (c : K) * ((a : K) * x) = ((a * c : ℕ) : K) * x := by push_cast; ring
  rw [← heq]; exact (int_nat c).mul h

private theorem int_mul {a b c : ℕ} {x y : K} (hx : IsIntegral ℤ (a * x)) (hy : IsIntegral ℤ (b * y)) (hd : a * b ∣ c) :
    IsIntegral ℤ (c * (x * y)) := by
  refine int_dvd ?_ hd
  have heq : ((a : K) * x) * ((b : K) * y) = ((a * b : ℕ) : K) * (x * y) := by push_cast; ring
  rw [← heq]; exact hx.mul hy

private theorem int_sum {μ : Type*} {s : Finset μ} {c : K} {f : μ → K} (h : ∀ i ∈ s, IsIntegral ℤ (c * f i)) :
    IsIntegral ℤ (c * ∑ i ∈ s, f i) := by
  rw [Finset.mul_sum]; exact .sum _ h

private theorem exists_int {x : K} (h : IsAlgebraic ℤ x) : ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ (M * x) := by
  obtain ⟨a, ha, h⟩ := h.exists_integral_multiple
  obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
  · exact ⟨n, by omega, by simpa using h⟩
  · exact ⟨n, by omega, by simpa using h.neg⟩

private theorem int_iff {x : K} : IsIntegral ℤ x ↔ ∀ V : ValuationSubring K, x ∈ V := by
  constructor
  · intro h V
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := V))
    exact y.2
  · intro h
    by_contra hx
    have : IsIntegrallyClosedIn (integralClosure ℤ K).toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ K) K)
    obtain ⟨V, -, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ K).toSubring) hx
    exact hV (h V)

private theorem exists_prime (V : ValuationSubring K) : ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ¬ p ∣ n → ∀ x : K, n * x ∈ V → x ∈ V := by
  suffices ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ¬ p ∣ n → (n : IsLocalRing.ResidueField V) ≠ 0 by
    obtain ⟨p, hp, h⟩ := this
    refine ⟨p, hp, fun n hn x hx => ?_⟩
    obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit (n : V)).1 (by simpa using h n hn)).exists_left_inv
    have : (u : K) * n = 1 := by simpa using congrArg V.subtype hu
    simpa [← mul_assoc, this] using mul_mem u.2 hx
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField V) (ringChar (IsLocalRing.ResidueField V)) with h | h
  · exact ⟨_, h, fun n hn => by rwa [Ne, ringChar.spec]⟩
  · exact ⟨2, Nat.prime_two, fun n hn => by rw [Ne, ringChar.spec, h]; omega⟩

private theorem int_taylor {P : K[X]} {n N : ℕ} {a c : K} (hP : P.natDegree ≤ n) (ha : IsIntegral ℤ (N * a))
    (h : ∀ k, IsIntegral ℤ (c * P.coeff k)) (k : ℕ) : IsIntegral ℤ (N ^ n * c * (taylor a P).coeff k) := by
  rw [taylor_coeff, eval_eq_sum_range' (n := n + 1) (by have := natDegree_hasseDeriv_le P k; omega)]
  refine int_sum fun i hi => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  have heq : (((i + k).choose k : ℕ) : K) * (c * P.coeff (i + k)) * ((N : K) * a) ^ i * (N : K) ^ e =
      (N : K) ^ (i + e) * c * ((hasseDeriv k P).coeff i * a ^ i) := by
    rw [hasseDeriv_coeff]; ring
  rw [← heq]
  exact (((int_nat ((i + k).choose k)).mul (h (i + k))).mul (ha.pow i)).mul ((int_nat N).pow e)

variable (K) in
private def alg : Subring K[X] where
  carrier := {f | ∀ k, f.coeff k ∈ Subalgebra.algebraicClosure ℤ K}
  zero_mem' k := by simp
  one_mem' k := by rw [coeff_one]; split_ifs <;> simp
  add_mem' hf hg k := by rw [coeff_add]; exact add_mem (hf k) (hg k)
  neg_mem' hf k := by rw [coeff_neg]; exact neg_mem (hf k)
  mul_mem' hf hg k := by rw [coeff_mul]; exact sum_mem fun i _ => mul_mem (hf _) (hg _)

private theorem exists_int_poly {f : K[X]} (h : f ∈ alg K) : ∃ M : ℕ, 0 < M ∧ ∀ k, IsIntegral ℤ (M * f.coeff k) := by
  choose M h0 hM using fun k => exists_int (h k)
  refine ⟨∏ k ∈ f.support, M k, Finset.prod_pos fun k _ => h0 k, fun k => ?_⟩
  by_cases hk : f.coeff k = 0
  · simpa [hk] using isIntegral_zero
  · exact int_dvd (hM k) (Finset.dvd_prod_of_mem _ (mem_support_iff.2 hk))

private theorem X_mem : X ∈ alg K := fun k => by rw [coeff_X]; split_ifs <;> simp

private theorem comp_mem {f g : K[X]} (hf : f ∈ alg K) (hg : g ∈ alg K) : f.comp g ∈ alg K := by
  rw [comp_eq_sum_left]
  refine sum_mem fun n _ => mul_mem (fun k => ?_) (pow_mem hg _)
  rw [coeff_C]; split_ifs
  exacts [hf n, zero_mem _]

variable {S : Sys K ι} {T : Sys K κ}

private theorem arith_iff : S.Arithmetic ↔ S.q ∈ alg K ∧ ∀ i j, S.A i j ∈ alg K :=
  ⟨fun h => ⟨fun k => (h k).1, fun i j k => (h k).2 i j⟩, fun h k => ⟨h.1 k, fun i j => h.2 i j k⟩⟩

private theorem arith_sum (h : S.Arithmetic) (hT : T.Arithmetic) : (S.sum T).Arithmetic := by
  rw [arith_iff] at *
  refine ⟨mul_mem h.1 hT.1, ?_⟩
  rintro (i | i) (j | j)
  exacts [mul_mem hT.1 (h.2 i j), zero_mem (alg K), zero_mem (alg K), mul_mem h.1 (hT.2 i j)]

private theorem arith_dual (h : S.Arithmetic) : S.dual.Arithmetic := by
  rw [arith_iff] at *
  exact ⟨h.1, fun i j => neg_mem (h.2 j i)⟩

private theorem arith_shift (h : S.Arithmetic) {a : K} (ha : IsAlgebraic ℤ a) (hq) : (S.shift a hq).Arithmetic := by
  rw [arith_iff] at *
  have : X + C a ∈ alg K := add_mem X_mem fun k => by rw [coeff_C]; split_ifs; exacts [ha, zero_mem _]
  exact ⟨comp_mem h.1 this, fun i j => comp_mem (h.2 i j) this⟩

private theorem arith_expand (h : S.Arithmetic) (n hn) : (S.expand n hn).Arithmetic := by
  rw [arith_iff] at *
  have := pow_mem (X_mem (K := K))
  exact ⟨comp_mem h.1 (this n), fun i j => mul_mem (mul_mem (natCast_mem _ n) (this _)) (comp_mem (h.2 i j) (this n))⟩

variable [DecidableEq ι] [DecidableEq κ]

private theorem arith_tensor (h : S.Arithmetic) (hT : T.Arithmetic) : (S.tensor T).Arithmetic := by
  rw [arith_iff] at *
  refine ⟨mul_mem h.1 hT.1, fun i j => add_mem (mul_mem (mul_mem hT.1 (h.2 _ _)) ?_) (mul_mem ?_ (mul_mem h.1 (hT.2 _ _)))⟩ <;>
    rw [Matrix.one_apply] <;> split_ifs <;> simp

variable [Fintype ι] [Fintype κ]

private theorem det_adjugate_mem {R : Type*} [CommRing R] {B : Subring R} {Y : Matrix ι ι R} (h : ∀ i j, Y i j ∈ B) :
    Y.det ∈ B ∧ ∀ i j, Y.adjugate i j ∈ B := by
  obtain ⟨Z, rfl⟩ : ∃ Z : Matrix ι ι B, B.subtype.mapMatrix Z = Y := ⟨.of fun i j => ⟨_, h i j⟩, rfl⟩
  rw [← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨Z.det.2, fun i j => (Z.adjugate i j).2⟩

private theorem natDegree_le (S : Sys K ι) (n : ℕ) (i j : ι) : (higher S.q S.A n i j).natDegree ≤ n * S.deg :=
  natDegree_higher_le S.natDegree_q_lt.le (fun i j => (S.natDegree_A_lt i j).le) n i j

variable [CharZero K]

private theorem int_inv {t : ℕ → ℕ} (h0 : t 0 ≠ 0) (ht : ∀ m n, t m * t n ∣ t (m + n)) {y : K⟦X⟧}
    (hy : ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n + 1) * t n : ℕ) : K) * PowerSeries.coeff n y)) :
    ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n + 1) * t n : ℕ) : K) * PowerSeries.coeff n y⁻¹) := by
  obtain ⟨M, hM, hy⟩ := hy
  have : IsAlgebraic ℤ (PowerSeries.coeff 0 y) :=
    .of_mul (mem_nonZeroDivisors_of_ne_zero (by simp [hM.ne', h0])) (int_nat _).isAlgebraic (hy 0).isAlgebraic
  obtain ⟨N, hN, hc⟩ := exists_int this.inv
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
  refine ⟨N * M ^ 2, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih =>
  rw [PowerSeries.coeff_inv]
  split_ifs
  · exact int_dvd hc ⟨M ^ 2 * (N * M ^ 2) ^ n * t n, by ring⟩
  rw [Finset.mul_sum]
  refine int_sum fun ⟨a, b⟩ h => ?_
  obtain rfl : a + b = n := by simpa using h
  split_ifs with hb
  · refine int_mul (a := N) (by simpa using hc.neg) (int_mul (hy a) (ih b hb) dvd_rfl) ?_
    obtain ⟨c, hc⟩ := ht a b
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := a) (by simp at hb; omega)
    exact ⟨c * N ^ a * M ^ a, by rw [hc]; ring⟩
  · simpa using isIntegral_zero

private theorem coeff_fund (S : Sys K ι) (n : ℕ) (i j : ι) :
    PowerSeries.coeff n (S.fund i j) = (S.q.coeff 0)⁻¹ ^ n * (higher S.q S.A n i j).coeff 0 / n.factorial := by
  simp [Sys.fund, Algebra.smul_def, div_eq_inv_mul]

private theorem within (hS : S.Arithmetic) (hT : T.Arithmetic) (hw : T.Within S) (B : Subring K⟦X⟧)
    (hB : ∀ f ∈ alg K, (f : K⟦X⟧) ∈ B) (hY : ∀ i j, S.fund i j ∈ B) :
    ∃ d ∈ alg K, d ≠ 0 ∧ ∀ i j, (d : K⟦X⟧) * T.fund i j ∈ B := by
  obtain ⟨d, hd, hw⟩ := hw
  let F := algebraicClosure ℚ K
  have hF {x : K} : x ∈ F ↔ IsAlgebraic ℤ x := mem_algebraicClosure_iff.trans (IsFractionRing.isAlgebraic_iff ℤ ℚ K).symm
  have mem {M n : ℕ} {x : K} (hM : 0 < M) (h : IsIntegral ℤ (M ^ n * x)) : x ∈ F := by
    simpa [hM.ne'] using div_mem (hF.2 h.isAlgebraic) (pow_mem (natCast_mem F M) n)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F (leadingCoeff_ne_zero.2 hd)
  have (f : K[X]) : ∃ g : K[X], ∀ k, g.coeff k = l (f.coeff k) := by
    refine ⟨∑ k ∈ f.support, monomial k (l (f.coeff k) : K), fun k => ?_⟩
    simp +contextual [coeff_monomial]
  choose L hL using this
  have alg (f) : L f ∈ alg K := fun k => by rw [hL]; exact hF.1 (l _).2
  have key (f : K[X]) {y : K⟦X⟧} (hy : ∀ k, PowerSeries.coeff k y ∈ F) (k) :
      PowerSeries.coeff k ((L f : K⟦X⟧) * y) = l (PowerSeries.coeff k ((f : K⟦X⟧) * y)) := by
    simp only [PowerSeries.coeff_mul, coeff_coe, hL, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, mul_comm (f.coeff _)]
    have := LinearMap.map_smul l (⟨_, hy a.2⟩ : F) (f.coeff a.1)
    exact (congrArg Subtype.val this).symm
  refine ⟨L d, alg d, fun h => hl (by simpa [h] using (hL d d.natDegree).symm), fun i j => ?_⟩
  obtain ⟨h, e⟩ := S.mem_span.1 (hw i j)
  obtain ⟨M, hM, -, h1⟩ := hS.exists_denominator
  obtain ⟨N, hN, -, h2⟩ := hT.exists_denominator
  have h1 (i j k) : PowerSeries.coeff k (S.fund i j) ∈ F := by
    rw [coeff_fund]
    exact div_mem (mul_mem (pow_mem (inv_mem (hF.2 (hS 0).1)) _) (mem hM ((h1 0).2.2 _ _ _))) (natCast_mem _ _)
  have h2 (k) : PowerSeries.coeff k (T.fund i j) ∈ F := by
    rw [coeff_fund]
    exact div_mem (mul_mem (pow_mem (inv_mem (hF.2 (hT 0).1)) _) (mem hN ((h2 0).2.2 _ _ _))) (natCast_mem _ _)
  have : (L d : K⟦X⟧) * T.fund i j = ∑ a, ∑ b, (L (h a b) : K⟦X⟧) * S.fund a b := by
    ext k
    have : (d : K⟦X⟧) * T.fund i j = d • T.fund i j := by simp [Algebra.smul_def, PowerSeries.algebraMap_apply']
    rw [key _ h2, this, ← e]
    simp only [map_sum, key _ (h1 _ _), IntermediateField.coe_sum]
  rw [this]
  exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (hB _ (alg _)) (hY a b)

end PCurvatureTheory.Den
end

-- === PCurvature.Basic.ZeroCurvature ===
section

namespace PCurvatureTheory
open Polynomial Matrix Den
open scoped PowerSeries
variable {K ι κ : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def thin (n : ℕ) : ℕ := ∏ p ∈ Finset.range (n + 1) with p.Prime, p ^ (n / (p * (p - 1)))

private theorem thin_pos (n : ℕ) : 0 < thin n := Finset.prod_pos fun _ h => pow_pos (Finset.mem_filter.1 h).2.pos _

private theorem factorization_thin {p : ℕ} (hp : p.Prime) (n : ℕ) : (thin n).factorization p = n / (p * (p - 1)) := by
  rw [thin, Nat.factorization_prod_apply fun _ h => pow_ne_zero _ (Finset.mem_filter.1 h).2.ne_zero, Finset.sum_eq_single p]
  · simp [hp]
  · intro q hq h
    simp [(Finset.mem_filter.1 hq).2, h]
  · intro h
    have : n < p := by simpa [hp] using h
    rw [Nat.div_eq_of_lt (this.trans_le (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)))]
    simp

private theorem thin_mul_dvd (m n : ℕ) : thin m * thin n ∣ thin (m + n) := by
  refine (Nat.factorization_prime_le_iff_dvd (mul_pos (thin_pos m) (thin_pos n)).ne' (thin_pos _).ne').1 fun p hp => ?_
  simp only [Nat.factorization_mul (thin_pos m).ne' (thin_pos n).ne', Finsupp.add_apply, factorization_thin hp]
  exact Nat.div_add_div_le_add_div

private theorem thin_dvd_thin {m n : ℕ} (h : m ≤ n) : thin m ∣ thin n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (dvd_mul_right _ _).trans (thin_mul_dvd m k)

private theorem exists_thin_le : ∃ C : ℕ, ∀ n, thin n ≤ C ^ n := by
  let f (p : ℕ) : ℝ := 4 * (p : ℝ) ^ (1 / 2 - 2 : ℝ)
  have hf : Summable f := (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  obtain ⟨C, hC⟩ := exists_nat_ge (Real.exp (∑' p, f p))
  refine ⟨C, fun n => ?_⟩
  suffices (thin n : ℝ) ≤ Real.exp (∑' p, f p) ^ n by exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_nonneg _) hC n)
  grw [← hf.sum_le_tsum {p ∈ Finset.range (n + 1) | p.Prime} fun _ _ => by positivity]
  rw [Real.exp_sum, ← Finset.prod_pow, thin, Nat.cast_prod]
  gcongr with p hp
  have hp := (Finset.mem_filter.1 hp).2
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (p / 2 : ℝ) ≤ (p - 1 : ℕ) := by rw [Nat.cast_pred hp.pos]; linarith
  rw [← Real.exp_nat_mul, Nat.cast_pow, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  calc _ ≤ (n / (p * (p / 2)) : ℝ) * (p ^ (1 / 2 : ℝ) / (1 / 2)) := by
        gcongr
        · grw [Nat.cast_div_le, Nat.cast_mul, ← h1]
        · exact Real.log_le_rpow_div (by positivity) (by norm_num)
    _ = _ := by simp only [f, Real.rpow_sub (show (0 : ℝ) < p by positivity), Real.rpow_two]; ring

private theorem Den.factorization_factorial_le {p : ℕ} (hp : p.Prime) (n : ℕ) : n.factorial.factorization p ≤ (thin n).factorization p + n / p := by
  have := Fact.mk hp
  rw [factorization_thin hp, Nat.factorization_def _ hp, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul,
    ← Nat.factorization_def _ hp, ← Nat.div_div_eq_div_mul]
  exact Nat.add_le_add_right (Nat.factorization_factorial_le_div_pred hp _) _

private def AlmostIntegral (y : K⟦X⟧) : Prop := ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ (((M ^ (n + 1) * thin n : ℕ) : K) * PowerSeries.coeff n y)

namespace AlmostIntegral
variable {y z : K⟦X⟧}

omit [CharZero K] in private theorem add (hy : AlmostIntegral y) (hz : AlmostIntegral z) : AlmostIntegral (y + z) := by
  obtain ⟨M, hM, hy⟩ := hy
  obtain ⟨N, hN, hz⟩ := hz
  refine ⟨M * N, by positivity, fun n => ?_⟩
  rw [map_add, mul_add]
  exact (int_dvd (hy n) ⟨N ^ (n + 1), by ring⟩).add (int_dvd (hz n) ⟨M ^ (n + 1), by ring⟩)

omit [CharZero K] in private theorem neg (hy : AlmostIntegral y) : AlmostIntegral (-y) := by
  obtain ⟨M, hM, hy⟩ := hy
  exact ⟨M, hM, fun n => by simpa using (hy n).neg⟩

omit [CharZero K] in private theorem mul (hy : AlmostIntegral y) (hz : AlmostIntegral z) : AlmostIntegral (y * z) := by
  obtain ⟨M, hM, hy⟩ := hy
  obtain ⟨N, hN, hz⟩ := hz
  refine ⟨M * N, by positivity, fun n => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine int_sum fun ⟨a, b⟩ h => int_mul (hy a) (hz b) ?_
  obtain rfl : a + b = n := by simpa using h
  obtain ⟨c, hc⟩ := thin_mul_dvd a b
  exact ⟨c * M ^ b * N ^ a, by rw [hc]; ring⟩

omit [CharZero K] in private theorem coe {f : K[X]} (h : ∀ k, IsAlgebraic ℤ (f.coeff k)) : AlmostIntegral (f : K⟦X⟧) := by
  obtain ⟨M, hM, h⟩ := exists_int_poly (f := f) h
  exact ⟨M, hM, fun n => by rw [coeff_coe]; exact int_dvd (h n) ⟨M ^ n * thin n, by ring⟩⟩

private theorem inv (hy : AlmostIntegral y) : AlmostIntegral y⁻¹ := int_inv (thin_pos 0).ne' thin_mul_dvd hy

omit [CharZero K] in private theorem smallDenominators (hy : AlmostIntegral y) : SmallDenominators y := by
  obtain ⟨M, hM, hy⟩ := hy
  obtain ⟨C, hC⟩ := exists_thin_le
  exact ⟨M * C, fun n => ⟨M ^ n * thin n, mul_pos (pow_pos hM n) (thin_pos n), by grw [hC, mul_pow],
    fun k hk => int_dvd (hy k) (mul_dvd_mul (pow_dvd_pow _ hk) (thin_dvd_thin hk.le))⟩⟩

variable (K) in
private def subring : Subring K⟦X⟧ where
  carrier := {y | AlmostIntegral y}
  zero_mem' := by simpa using coe (zero_mem (alg K))
  one_mem' := by simpa using coe (one_mem (alg K))
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul

end AlmostIntegral

namespace Sys
variable {S : Sys K ι} {T : Sys K κ}

private theorem Flat.exists_higher (h : S.Flat) : ∃ M : ℕ, 0 < M ∧
    ∀ n i j k, IsIntegral ℤ (((M ^ n * thin n : ℕ) : K) * (higher S.q S.A n i j).coeff k / n.factorial) := by
  obtain ⟨M, hM, h0, h1⟩ := h.1.exists_denominator
  obtain ⟨N, hN, h2⟩ := h.2
  refine ⟨M * N * M, by positivity, fun n i j k => int_iff.2 fun V => ?_⟩
  obtain ⟨p, hp, hV⟩ := exists_prime V
  suffices ∃ b : ℕ, ordProj[p] n.factorial ∣ b ∧ ∃ c ∈ V, (((M * N * M) ^ n * thin n : ℕ) : K) * (higher S.q S.A n i j).coeff k = b * c by
    obtain ⟨_, ⟨b, rfl⟩, c, hc, e⟩ := this
    refine hV _ (Nat.not_dvd_ordCompl hp n.factorial_ne_zero) _ ?_
    convert mul_mem (natCast_mem V b) hc using 1
    have := congrArg (Nat.cast (R := K)) (Nat.ordProj_mul_ordCompl_eq_self n.factorial p)
    rw [e, ← mul_div_assoc, div_eq_iff (by simp [Nat.factorial_ne_zero]), ← this]
    simp only [Nat.cast_mul]; ring
  by_cases bad : p ∣ M * N
  · refine ⟨(M * N) ^ n * thin n, .mul_right (pow_dvd_pow_of_dvd_of_le bad ?_) _, _, int_iff.1 ((h1 k).2.2 n i j) V, by push_cast; ring⟩
    exact (Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self _ _)
  have mem {x : K} (h : IsIntegral ℤ (M * x)) : x ∈ V := hV M (fun h => bad (h.mul_right _)) x (int_iff.1 h V)
  have lift (f : K[X]) (h : ∀ k, IsIntegral ℤ (M * f.coeff k)) : ∃ g : V[X], g.map V.subtype = f :=
    (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, mem (h k)⟩, rfl⟩)
  obtain ⟨q, hq⟩ := lift S.q fun k => (h1 k).1
  choose A hA using fun i j => lift (S.A i j) fun k => (h1 k).2.1 i j
  have e (n i j k) : (higher S.q S.A n i j).coeff k = (higher q (.of A) n i j).coeff k := by
    rw [← hq, ← show (Matrix.of A).map (Polynomial.map V.subtype) = S.A from Matrix.ext hA, higher_map]; simp
  have u : IsUnit (q.coeff 0) := .of_mul_eq_one ⟨_, mem h0⟩ <| Subtype.ext <| by
    have : (q.coeff 0 : K) = S.q.coeff 0 := by simp [← hq]
    simp [this, S.unit.ne_zero]
  obtain ⟨c, hc⟩ := pow_dvd_higher ⟨q, .of A, u⟩ hp (fun i j k => by
    obtain ⟨c, hc, h⟩ := h2 p hp i j k
    have : (N : K) ^ p ≠ 0 := by simp [hN.ne']
    refine ⟨⟨c / N ^ p, hV (N ^ p) (fun h => bad ((hp.dvd_of_dvd_pow h).mul_left _)) _ ?_⟩, Subtype.ext ?_⟩
    · simpa [mul_div_cancel₀ _ this] using int_iff.1 hc V
    · simp [← e, ← mul_div_assoc, ← h, this]) n i j k
  refine ⟨(M * N * M) ^ n * (thin n * p ^ (n / p)), .mul_left ?_ _, c, c.2, by rw [e, hc]; push_cast; ring⟩
  refine (pow_dvd_pow p (factorization_factorial_le hp n)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul_right (Nat.ordProj_dvd _ _) _

private theorem Flat.exists_fund (h : S.Flat) : ∃ M : ℕ, 0 < M ∧
    ∀ n i j, IsIntegral ℤ (((M ^ n * thin n : ℕ) : K) * PowerSeries.coeff n (S.fund i j)) := by
  obtain ⟨M, hM, h0, -⟩ := h.1.exists_denominator
  obtain ⟨N, hN, h⟩ := h.exists_higher
  refine ⟨M * N, by positivity, fun n i j => ?_⟩
  have heq : ((M : K) * (S.q.coeff 0)⁻¹) ^ n * (((N ^ n * thin n : ℕ) : K) * (higher S.q S.A n i j).coeff 0 / (n.factorial : K)) =
      (((M * N) ^ n * thin n : ℕ) : K) * PowerSeries.coeff n (S.fund i j) := by
    rw [Den.coeff_fund]; push_cast; ring
  rw [← heq]
  exact (h0.pow n).mul (h n i j 0)

private theorem flat_of_X_pow_mul (hS : S.Arithmetic) (e : ℕ) (h : ∀ i j, AlmostIntegral (PowerSeries.X ^ e * S.fund i j)) : S.Flat := by
  obtain ⟨M, hM, -, h1⟩ := hS.exists_denominator
  choose N hN h2 using fun a : ι × ι => h a.1 a.2
  obtain ⟨B, hB, dM, dN, dF⟩ : ∃ B, 0 < B ∧ M ∣ B ∧ (∀ a, N a ∣ B) ∧ (S.deg + e + 2).factorial ∣ B :=
    ⟨M * (∏ a, N a) * (S.deg + e + 2).factorial, by have := Finset.prod_pos (s := .univ) fun a _ => hN a; positivity,
      (dvd_mul_right _ _).mul_right _, fun a => ((Finset.dvd_prod_of_mem N (Finset.mem_univ a)).mul_left _).mul_right _, dvd_mul_left _ _⟩
  refine ⟨hS, B * M, by positivity, fun p hp i j k => ?_⟩
  have p0 : (p : K) ≠ 0 := by simp [hp.ne_zero]
  by_cases bad : p ∣ B
  · obtain ⟨c, hc⟩ := bad.pow hp.ne_zero
    exact ⟨_, (int_nat c).mul ((h1 k).2.2 p i j), by rw [← Nat.cast_pow, mul_pow, hc]; push_cast; ring⟩
  refine ⟨B ^ p * (M ^ p * ((higher S.q S.A p i j).coeff k / p)), ((int_nat B).pow p).mul (int_iff.2 fun V => ?_),
    by push_cast; field_simp; ring⟩
  obtain ⟨l, hl, hV⟩ := exists_prime V
  by_cases hlp : ¬ l ∣ p
  · exact hV p hlp _ (by rw [mul_left_comm, mul_div_cancel₀ _ p0]; exact int_iff.1 ((h1 k).2.2 p i j) V)
  obtain rfl := ((Nat.prime_dvd_prime_iff_eq hl hp).1 (not_not.1 hlp)).symm
  refine mul_mem (pow_mem (natCast_mem V M) p) ?_
  have big : S.deg + e + 2 < p := not_le.1 fun h => bad ((Nat.dvd_factorial hp.pos h).trans dF)
  have hY (i j n) (hn : n ≤ p * S.deg + p) : PowerSeries.coeff n (S.fund i j) ∈ V := by
    have := int_iff.1 (h2 (i, j) (n + e)) V
    rw [PowerSeries.coeff_X_pow_mul] at this
    refine hV _ (hp.not_dvd_mul (fun h => bad ((hp.dvd_of_dvd_pow h).trans (dN _))) fun h => ?_) _ this
    have := hp.factorization_pos_of_dvd (thin_pos _).ne' h
    rw [factorization_thin hp, Nat.div_pos_iff] at this
    nlinarith [this.2, Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt big), Nat.le_mul_of_pos_left e hp.pos]
  have hq (m n) : PowerSeries.coeff n ((S.q : K⟦X⟧) ^ m) ∈ V := by
    induction m generalizing n with
    | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
    | succ m ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      exact sum_mem fun a _ => mul_mem (ih _) (hV M (fun h => bad (h.trans dM)) _ (by simpa using int_iff.1 (h1 a.2).1 V))
  let H : Matrix ι ι K⟦X⟧ := (p - 1).factorial • divided S p
  have hH (j k) : (higher S.q S.A p i j).coeff k / p = PowerSeries.coeff k (H i j) := by
    have : ((p - 1).factorial : K) ≠ 0 := by simp [Nat.factorial_ne_zero]
    simp only [H, Matrix.smul_apply, map_nsmul]
    simp [divided, ← Nat.mul_factorial_pred hp.ne_zero]; field_simp
  by_cases! hk : p * S.deg < k
  · simp [coeff_eq_zero_of_natDegree_lt ((Den.natDegree_le S p i j).trans_lt hk)]
  rw [hH]
  induction k using Nat.strong_induction_on generalizing j with | _ k ih =>
  have : H = (p - 1).factorial • (S.q : K⟦X⟧) ^ p • S.fund.map (hasse p) - H * (S.fund - 1) := by
    rw [← divided_mul, mul_sub, mul_one, Matrix.smul_mul, sub_sub_cancel]
  rw [this]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, map_sub, map_nsmul, smul_eq_mul, map_sum, PowerSeries.coeff_mul]
  refine sub_mem (nsmul_mem (sum_mem fun a ha => mul_mem (hq _ _) ?_) _) (sum_mem fun m _ => sum_mem fun a ha => ?_) <;>
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
  · simpa [hasse] using mul_mem (natCast_mem V ((a.2 + p).choose p)) (hY i j (a.2 + p) (by omega))
  by_cases h0 : a.2 = 0
  · have := congrFun₂ S.constantCoeff_fund m j
    rw [Matrix.map_apply] at this
    simp [h0, this, Matrix.one_apply, apply_ite PowerSeries.constantCoeff]
  refine mul_mem (ih _ (by omega) m (by omega)) (sub_mem (hY _ _ _ (by omega)) ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp [h0]

private theorem flat_iff : S.Flat ↔ S.Arithmetic ∧ ∀ i j, AlmostIntegral (S.fund i j) := by
  refine ⟨fun h => ⟨h.1, fun i j => ?_⟩, fun h => flat_of_X_pow_mul h.1 0 (by simpa using h.2)⟩
  obtain ⟨M, hM, h⟩ := h.exists_fund
  exact ⟨M, hM, fun n => int_dvd (h n i j) ⟨M, by ring⟩⟩

private theorem Flat.isG (h : S.Flat) : S.IsG := ⟨h.1, fun i j => ((flat_iff.1 h).2 i j).smallDenominators⟩

private theorem Flat.within (h : S.Flat) (hT : T.Arithmetic) (hw : T.Within S) : T.Flat := by
  obtain ⟨d, ha, hd, h⟩ := Den.within h.1 hT hw (AlmostIntegral.subring K) (fun _ => AlmostIntegral.coe) (flat_iff.1 h).2
  obtain ⟨f, e, hf⟩ := d.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd 0
  generalize d.rootMultiplicity 0 = m at e
  simp only [map_zero, sub_zero, X_dvd_iff] at e hf
  subst e
  refine flat_of_X_pow_mul hT m fun i j => ?_
  convert (AlmostIntegral.coe (f := f) fun k => coeff_X_pow_mul f m k ▸ ha (k + m)).inv.mul (h i j) using 1
  have := PowerSeries.inv_mul_cancel (f : K⟦X⟧) (by simpa using hf)
  push_cast
  linear_combination -PowerSeries.X ^ m * T.fund i j * this

private theorem Flat.sum (h : S.Flat) (hT : T.Flat) : (S.sum T).Flat := by
  rw [flat_iff] at *
  refine ⟨arith_sum h.1 hT.1, ?_⟩
  rw [fund_sum]
  rintro (i | i) (j | j)
  exacts [h.2 i j, zero_mem (AlmostIntegral.subring K), zero_mem (AlmostIntegral.subring K), hT.2 i j]

private theorem Flat.dual (h : S.Flat) : S.dual.Flat := by
  rw [flat_iff] at *
  refine ⟨arith_dual h.1, fun i j => ?_⟩
  obtain ⟨hd, ha⟩ := det_adjugate_mem (B := AlmostIntegral.subring K) h.2
  have u := (isUnit_iff_isUnit_det _).1 S.isUnit_fund
  rw [fund_dual, Matrix.inv_def, (PowerSeries.eq_inv_iff_mul_eq_one (u.map _).ne_zero).2 (Ring.inverse_mul_cancel _ u)]
  exact (AlmostIntegral.inv hd).mul (ha j i)

private theorem Flat.tensor (h : S.Flat) (hT : T.Flat) : (S.tensor T).Flat := by
  rw [flat_iff] at *
  exact ⟨arith_tensor h.1 hT.1, fun i j => by rw [fund_tensor]; exact (h.2 _ _).mul (hT.2 _ _)⟩

private theorem Flat.shift (h : S.Flat) {a : K} (ha : IsAlgebraic ℤ a) (hq) : (S.shift a hq).Flat := by
  obtain ⟨N, hN, hi⟩ := exists_int ha
  obtain ⟨hS, M, hM, h⟩ := h
  refine ⟨arith_shift hS ha hq, N ^ S.deg * M, by positivity, fun p hp i j k => ?_⟩
  have p0 : (p : K) ≠ 0 := by simp [hp.ne_zero]
  refine ⟨_, int_taylor (c := (M : K) ^ p / p) (Den.natDegree_le S p i j) hi (fun k => ?_) k, ?_⟩
  · obtain ⟨c, hc, e⟩ := h p hp i j k
    rwa [div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ p0]
  · simp only [Sys.shift, higher_taylor, Matrix.map_apply]
    push_cast; field_simp; ring

private theorem Flat.expand (h : S.Flat) (n hn) : (S.expand n hn).Flat := by
  rw [flat_iff] at *
  refine ⟨arith_expand h.1 n hn, fun i j => ?_⟩
  obtain ⟨M, hM, h⟩ := h.2 i j
  refine ⟨M, hM, fun k => ?_⟩
  rw [fund_expand, Matrix.map_apply, PowerSeries.coeff_expand]
  have := Nat.div_le_self k n
  split_ifs
  · exact int_dvd (h _) (mul_dvd_mul (pow_dvd_pow _ (by omega)) (thin_dvd_thin this))
  · simpa using isIntegral_zero

end Sys
end PCurvatureTheory
end

-- === PCurvature.AbelianIntegrals.PolydiscNormBounds ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal Finset
variable {K σ ι : Type} [Field K] [NumberField K]

private def NormLe (r : ℝ≥0) (f : MvPowerSeries σ K) (B : ℝ) : Prop :=
  ∀ s : Finset (σ →₀ ℕ), ∑ α ∈ s, house (coeff α f) * (r : ℝ) ^ α.degree ≤ B

namespace NormLe
variable {r : ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ}

private theorem term_nonneg (r : ℝ≥0) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : 0 ≤ house (coeff α f) * (r : ℝ) ^ α.degree :=
  mul_nonneg (house_nonneg _) (by positivity)

private theorem nonneg (h : NormLe r f B) : 0 ≤ B := by simpa using h ∅

private theorem mono (h : NormLe r f A) (hB : A ≤ B) : NormLe r f B := fun s => (h s).trans hB

private theorem term_le (h : NormLe r f B) (α : σ →₀ ℕ) : house (coeff α f) * (r : ℝ) ^ α.degree ≤ B := by simpa using h {α}

private theorem house_le (h : NormLe r f B) (hr : 0 < r) (α : σ →₀ ℕ) : house (coeff α f) ≤ B * (r : ℝ)⁻¹ ^ α.degree := by
  rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
  exact h.term_le α

private theorem monomial (β : σ →₀ ℕ) (c : K) : NormLe r (monomial β c) (house c * (r : ℝ) ^ β.degree) := fun s => by
  classical
  refine (sum_le_sum_of_subset_of_nonneg (subset_insert β s) fun _ _ _ => term_nonneg ..).trans ?_
  rw [sum_eq_single_of_mem β (mem_insert_self ..) fun α _ h => by simp [coeff_monomial_ne h, house], coeff_monomial_same]

private theorem const (c : K) : NormLe r (C c : MvPowerSeries σ K) (house c) := by simpa using NormLe.monomial (r := r) (0 : σ →₀ ℕ) c

private theorem one : NormLe r (1 : MvPowerSeries σ K) 1 := by simpa [house] using const (r := r) (σ := σ) (1 : K)

private theorem add (hf : NormLe r f A) (hg : NormLe r g B) : NormLe r (f + g) (A + B) := fun s => by
  refine le_trans ?_ (add_le_add (hf s) (hg s))
  simp only [← sum_add_distrib, ← add_mul, map_add]
  gcongr
  exact house_add_le ..

private theorem mul (hf : NormLe r f A) (hg : NormLe r g B) : NormLe r (f * g) (A * B) := fun s => by
  classical
  let t := s.biUnion fun α => Finset.HasAntidiagonal.antidiagonal α
  refine le_trans ?_ (mul_le_mul (hf (t.image Prod.fst)) (hg (t.image Prod.snd)) (sum_nonneg fun _ _ => term_nonneg ..) hf.nonneg)
  rw [sum_mul_sum, ← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => mul_nonneg (term_nonneg ..) (term_nonneg ..))
  rw [sum_biUnion fun α _ β _ h => disjoint_left.2 fun p h1 h2 => h ((Finset.HasAntidiagonal.mem_antidiagonal.1 h1).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.1 h2))]
  refine sum_le_sum fun α _ => ?_
  grw [coeff_mul, house_sum_le_sum_house, sum_mul]
  refine sum_le_sum fun p hp => ?_
  grw [house_mul_le, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add]
  exact le_of_eq (by ring)

private theorem smul (hf : NormLe r f B) {c : K} (hc : house c ≤ A) : NormLe r (c • f) (A * B) := by
  rw [smul_eq_C_mul]
  exact ((const c).mono hc).mul hf

private theorem pow (hf : NormLe r f B) : ∀ n : ℕ, NormLe r (f ^ n) (B ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

private theorem sum {f : ι → MvPowerSeries σ K} (h : ∀ i, NormLe r (f i) B) (s : Finset ι) : NormLe r (∑ i ∈ s, f i) (#s * B) := by
  induction s using Finset.cons_induction with
  | empty => simp [NormLe, house]
  | cons i s hi ih => simpa [add_mul, add_comm] using (h i).add ih

private theorem prod {f : ι → MvPowerSeries σ K} (h : ∀ i, NormLe r (f i) B) (s : Finset ι) : NormLe r (∏ i ∈ s, f i) (B ^ #s) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons i s hi ih => simpa [pow_succ'] using (h i).mul ih

end NormLe
end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.ConvergentConjugates ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal
variable {K σ : Type} [Field K] [NumberField K]

private theorem summable_iff_normLe {r : ℝ≥0} {f : MvPowerSeries σ K} :
    (Summable fun α => house (coeff α f) * (r : ℝ) ^ α.degree) ↔ ∃ B, NormLe r f B :=
  ⟨fun h => ⟨_, fun s => h.sum_le_tsum s fun _ _ => NormLe.term_nonneg ..⟩, fun ⟨_, h⟩ => summable_of_sum_le (NormLe.term_nonneg r f) h⟩

private def conv (r : ℝ≥0) : Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | Summable fun α => house (coeff α f) * (r : ℝ) ^ α.degree}
  mul_mem' := by
    simp only [summable_iff_normLe]
    exact fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.mul hg⟩
  add_mem' := by
    simp only [summable_iff_normLe]
    exact fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.add hg⟩
  algebraMap_mem' c := summable_iff_normLe.2 ⟨_, .const c⟩

private def mero (r : ℝ≥0) : Subalgebra K (MvPowerSeries σ K) where
  carrier := {f | ∃ d ∈ conv (K := K) (σ := σ) r, d ≠ 0 ∧ d * f ∈ conv r}
  mul_mem' := by
    rintro f g ⟨d, hd, d0, hf⟩ ⟨e, he, e0, hg⟩
    exact ⟨d * e, mul_mem hd he, mul_ne_zero d0 e0, by rw [mul_mul_mul_comm]; exact mul_mem hf hg⟩
  add_mem' := by
    rintro f g ⟨d, hd, d0, hf⟩ ⟨e, he, e0, hg⟩
    exact ⟨d * e, mul_mem hd he, mul_ne_zero d0 e0, by convert add_mem (mul_mem he hf) (mul_mem hd hg) using 1; ring⟩
  algebraMap_mem' c := ⟨1, one_mem _, one_ne_zero, by simp⟩

variable {r : ℝ≥0} {f d : MvPowerSeries σ K}

private theorem mem_conv_iff_normLe : f ∈ conv r ↔ ∃ B, NormLe r f B := summable_iff_normLe

private theorem conv_le_mero : conv (K := K) (σ := σ) r ≤ mero r := fun f h => ⟨1, one_mem _, one_ne_zero, by rwa [one_mul]⟩

private theorem conv_anti {s : ℝ≥0} (h : s ≤ r) : conv (K := K) (σ := σ) r ≤ conv s := fun f hf =>
  Summable.of_nonneg_of_le (NormLe.term_nonneg s f) (fun α => mul_le_mul_of_nonneg_left (by gcongr) (house_nonneg _)) hf

private theorem X_mem_conv (i : σ) : X i ∈ conv (K := K) r := mem_conv_iff_normLe.2 ⟨_, .monomial _ 1⟩

private theorem mem_mero_of_mul (hd : d ∈ mero r) (h0 : d ≠ 0) (h : d * f ∈ mero r) : f ∈ mero r := by
  obtain ⟨a, ha, a0, hd⟩ := hd
  obtain ⟨b, hb, b0, h⟩ := h
  exact ⟨b * (a * d), mul_mem hb hd, mul_ne_zero b0 (mul_ne_zero a0 h0), by convert mul_mem ha h using 1; ring⟩

private theorem exists_house_le (h : f ∈ conv r) : ∃ C, ∀ α, house (coeff α f) * (r : ℝ) ^ α.degree ≤ C :=
  (mem_conv_iff_normLe.1 h).imp fun _ h => h.term_le

open Finset in
private theorem sum_half_pow_degree_le [Fintype σ] (s : Finset (σ →₀ ℕ)) : ∑ α ∈ s, (1 / 2 : ℝ) ^ α.degree ≤ 2 ^ Fintype.card σ := by
  classical
  calc _ = ∑ α ∈ s.image (⇑), ∏ i, (1 / 2 : ℝ) ^ α i := by
        rw [sum_image fun _ _ _ _ h => DFunLike.coe_injective h]
        simp only [prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ∑ α ∈ Fintype.piFinset fun _ : σ => range (s.sup (·.degree) + 1), ∏ i, (1 / 2 : ℝ) ^ α i :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun α h => Fintype.mem_piFinset.2 fun i =>
        mem_range_succ_iff.2 ((Finsupp.le_degree i α).trans (le_sup h))) (by intros; positivity)
    _ ≤ _ := by grw [← prod_univ_sum _ fun _ n => (1 / 2 : ℝ) ^ n, prod_const, sum_geometric_two_le, card_univ]

private theorem exists_mem_conv [Finite σ] {C : ℝ} (h : ∀ α, house (coeff α f) ≤ C ^ (α.degree + 1)) : ∃ r > 0, f ∈ conv r := by
  have := Fintype.ofFinite σ
  have hC : 0 ≤ C := by simpa using (house_nonneg _).trans (h 0)
  obtain ⟨r, hr, h2⟩ := exists_pos_mul_lt one_half_pos C
  lift r to ℝ≥0 using hr.le
  refine ⟨r, hr, mem_conv_iff_normLe.2 ⟨C * 2 ^ Fintype.card σ, fun s => ?_⟩⟩
  grw [← sum_half_pow_degree_le s, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  grw [h, ← h2]
  exact le_of_eq (by ring)

private theorem exists_inv_mem_conv [Fintype σ] : ∃ r > 0, (1 - ∑ i, X i : MvPowerSeries σ K)⁻¹ ∈ conv r := by
  classical
  have e := MvPowerSeries.mul_inv_cancel (1 - ∑ i, X i : MvPowerSeries σ K) (by simp)
  generalize (1 - ∑ i, X i : MvPowerSeries σ K)⁻¹ = f at e ⊢
  rw [sub_mul, one_mul, sub_eq_iff_eq_add, Finset.sum_mul] at e
  suffices ∀ n (α : σ →₀ ℕ), α.degree < n → house (coeff α f) ≤ (1 + Fintype.card σ : ℝ) ^ n from
    exists_mem_conv fun α => this _ α (lt_add_one _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro α hα
    rw [e, map_add, map_sum, pow_succ', add_mul, one_mul, ← nsmul_eq_mul]
    grw [house_add_le, house_sum_le_sum_house]
    refine add_le_add (le_trans ?_ (one_le_pow₀ (by simp))) (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
    · rw [coeff_one]; split_ifs <;> simp [house]
    rw [X, coeff_monomial_mul, one_mul]
    split_ifs with h
    · obtain ⟨β, rfl⟩ := exists_add_of_le h
      exact ih _ (by simp at hα ⊢; omega)
    · rw [house, map_zero, norm_zero]; positivity

private theorem exists_common_den {ι : Type} [Fintype ι] {v : ι → MvPowerSeries σ K} (h : ∀ i, v i ∈ mero r) :
    ∃ d ∈ conv r, d ≠ 0 ∧ ∀ i, d * v i ∈ conv r := by
  classical
  choose d hd h0 h using h
  refine ⟨∏ i, d i, prod_mem fun i _ => hd i, Finset.prod_ne_zero_iff.2 fun i _ => h0 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact mul_mem (prod_mem fun i _ => hd i) (h i)

end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.LowestTerms ===
section

namespace PCurvatureTheory.Abel.Lowest
open MvPowerSeries Finset
variable {K σ : Type} [Field K] {f g : MvPowerSeries σ K} {α β : σ →₀ ℕ}

section
variable {o : MonomialOrder σ}

private def From (o : MonomialOrder σ) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : Prop := ∀ β, coeff β f ≠ 0 → o.toSyn α ≤ o.toSyn β

private theorem exists_from (o : MonomialOrder σ) (h : f ≠ 0) : ∃ α, coeff α f ≠ 0 ∧ From o f α := by
  obtain ⟨α, h⟩ := exists_minimalFor_of_wellFoundedLT (fun α => coeff α f ≠ 0) o.toSyn ((ne_zero_iff_exists_coeff_ne_zero f).1 h)
  exact ⟨α, h.1, fun β hβ => (le_total _ _).elim id (h.2 hβ)⟩

private theorem From.mul (hf : From o f α) (hg : From o g β) : From o (f * g) (α + β) := fun γ h => by
  classical
  rw [coeff_mul] at h
  obtain ⟨p, hp, h⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add, map_add]
  exact add_le_add (hf _ (left_ne_zero_of_mul h)) (hg _ (right_ne_zero_of_mul h))

private theorem From.coeff_mul (hf : From o f α) (hg : From o g β) : coeff (α + β) (f * g) = coeff α f * coeff β g := by
  classical
  rw [MvPowerSeries.coeff_mul, sum_eq_single_of_mem (α, β) (by simp)]
  intro p hp hne
  contrapose! hne
  have := (add_eq_add_iff_eq_and_eq (hf _ (left_ne_zero_of_mul hne)) (hg _ (right_ne_zero_of_mul hne))).1
    (by rw [← map_add, ← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp])
  exact Prod.ext (o.toSyn.injective this.1.symm) (o.toSyn.injective this.2.symm)

end

private theorem exists_coeff_pow_mul [Finite σ] (hf : f ≠ 0) : ∃ γ, coeff γ f ≠ 0 ∧ ∀ (g : MvPowerSeries σ K) β, coeff β g ≠ 0 →
    ∃ α : σ →₀ ℕ, α.degree ≤ β.degree ∧ coeff α g ≠ 0 ∧ ∀ k : ℕ, coeff (k • γ + α) (f ^ k * g) = coeff γ f ^ k * coeff α g := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT σ
  obtain ⟨γ, h0, hγ⟩ := exists_from .degLex hf
  refine ⟨γ, h0, fun g β hβ => ?_⟩
  obtain ⟨α, h1, hα⟩ := exists_from (f := g) .degLex (by rintro rfl; simp at hβ)
  refine ⟨α, Finsupp.DegLex.monotone_degree (hα β hβ), h1, fun k => And.right (a := From .degLex (f ^ k * g) (k • γ + α)) ?_⟩
  induction k with
  | zero => simpa using hα
  | succ k ih =>
    simp only [succ_nsmul', pow_succ', add_assoc, mul_assoc]
    exact ⟨hγ.mul ih.1, by rw [hγ.coeff_mul ih.1, ih.2]⟩

private def Near (c : K) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : Prop :=
  ∀ β : σ →₀ ℕ, β.degree ≤ α.degree → coeff β f = coeff β (monomial α (c ^ α.degree))

variable {c : K}

private theorem Near.one : Near c (1 : MvPowerSeries σ K) 0 := fun β _ => by simp

private theorem Near.mul (hf : Near c f α) (hg : Near c g β) : Near c (f * g) (α + β) := fun γ h => by
  classical
  rw [map_add, pow_add, ← monomial_mul_monomial, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add, map_add] at h
  by_cases h1 : p.1.degree < α.degree
  · rw [hf _ h1.le, coeff_monomial_ne (ne_of_apply_ne _ h1.ne), zero_mul, zero_mul]
  by_cases h2 : p.2.degree < β.degree
  · rw [hg _ h2.le, coeff_monomial_ne (ne_of_apply_ne _ h2.ne), mul_zero, mul_zero]
  rw [hf _ (by omega), hg _ (by omega)]

private theorem Near.pow (hf : Near c f α) : ∀ n : ℕ, Near c (f ^ n) (n • α)
  | 0 => by simpa using Near.one
  | n + 1 => by simpa only [pow_succ, succ_nsmul] using (hf.pow n).mul hf

variable [Finite σ] {μ : σ → MvPowerSeries σ K} (hμ : ∀ i, 2 ≤ (μ i - c • X i).order)
include hμ

private theorem hasSubst : HasSubst μ := hasSubst_of_constantCoeff_zero fun i => by
  simpa using coeff_of_lt_order (d := 0) (lt_of_lt_of_le (by simp) (hμ i))

private theorem coeff_subst_of_le (h : α.degree ≤ f.order) : coeff α (subst μ f) = c ^ α.degree * coeff α f := by
  have h1 (i) : Near c (μ i) (.single i 1) := fun β hβ => by
    rw [Finsupp.degree_single] at hβ ⊢
    have := coeff_of_lt_order (d := β) (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hβ) (hμ i))
    rw [map_sub, sub_eq_zero] at this
    rw [this, X, ← map_smul, smul_eq_mul, mul_one, pow_one]
  have h2 (β : σ →₀ ℕ) : Near c (β.prod fun i n => μ i ^ n) β := by
    induction β using Finsupp.induction_linear with
    | zero => simpa using Near.one
    | add a b ha hb => rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add])]; exact ha.mul hb
    | single i n => simpa using (h1 i).pow n
  rw [coeff_subst (hasSubst hμ), finsum_eq_single _ α, h2 α α le_rfl, coeff_monomial_same, smul_eq_mul, mul_comm]
  intro β hβ
  by_cases h0 : coeff β f = 0
  · rw [h0, zero_smul]
  rw [h2 β α (by exact_mod_cast h.trans (order_le h0)), coeff_monomial_ne hβ.symm, smul_zero]

end PCurvatureTheory.Abel.Lowest
end

-- === PCurvature.AbelianIntegrals.AuxiliaryFunction ===
section

namespace PCurvatureTheory.Abel.Auxiliary
open MvPowerSeries NumberField NNReal
open Fintype (card)
variable {K σ ι : Type} [Field K] [Fintype ι] {r : ℝ≥0} {v : ι → MvPowerSeries σ K} {N : ℕ} {D : ℕ → ℕ}

open scoped Classical in
private def aux (v : ι → MvPowerSeries σ K) (ξ : (ι → Fin N) → K) : MvPowerSeries σ K := ∑ e, ξ e • ∏ i, v i ^ (e i : ℕ)

private theorem aux_ne_zero (h : AlgebraicIndependent K v) {ξ : (ι → Fin N) → K} (h0 : ξ ≠ 0) : aux v ξ ≠ 0 := fun e => by
  classical
  have := ((MvPolynomial.basisMonomials ι K).linearIndependent.map_injOn (MvPolynomial.aeval v).toLinearMap (Function.Injective.injOn h)).comp
    (fun e : ι → Fin N => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) ((Equiv.injective _).comp Fin.val_injective.comp_left)
  exact h0 (funext (Fintype.linearIndependent_iff.1 this ξ (by simpa [aux, MvPolynomial.aeval_monomial] using e)))

private def Den (D : ℕ → ℕ) (f : MvPowerSeries σ K) : Prop := ∀ α, IsIntegral ℤ (D α.degree * coeff α f)

private theorem den_monomial (β : σ →₀ ℕ) : Den D (monomial β (1 : K)) := fun α => by
  classical
  rw [coeff_monomial]
  split_ifs
  exacts [(isIntegral_natCast _).mul isIntegral_one, (isIntegral_natCast _).mul isIntegral_zero]

private theorem den_prod (hmul : ∀ m n, D m * D n ∣ D (m + n)) (h : ∀ i, Den D (v i)) (e : ι → ℕ) : Den D (∏ i, v i ^ e i) := by
  classical
  let S : Submonoid (MvPowerSeries σ K) := ⟨⟨{f | Den D f}, fun {f g} hf hg α => by
    rw [coeff_mul, Finset.mul_sum]
    refine .sum _ fun p hp => ?_
    obtain ⟨k, hk⟩ := hmul p.1.degree p.2.degree
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add, hk]
    convert ((hf p.1).mul (hg p.2)).mul (isIntegral_natCast k) using 1
    push_cast; ring⟩, den_monomial 0⟩
  exact S.prod_mem fun i _ => S.pow_mem (h i) _

private theorem den_aux (h : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i)) {ξ : (ι → Fin N) → K} (hξ : ∀ e, IsIntegral ℤ (ξ e)) : Den D (aux v ξ) := fun α => by
  simp only [aux, map_sum, Finset.mul_sum, coeff_smul, mul_left_comm _ (ξ _)]
  exact .sum _ fun e _ => (hξ e).mul (h _ α)

private theorem card_le (N n : ℕ) : (N : ℝ) ^ n ≤ (2 ^ n) ^ N := by
  rw [pow_right_comm]; gcongr; exact_mod_cast N.lt_two_pow_self.le

variable [NumberField K]

variable (K) in
private theorem siegel : ∃ c : ℝ, 1 ≤ c ∧ ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] (a : α → β → K) (A : ℝ), 2 * card α ≤ card β → 1 ≤ A →
    (∀ k l, IsIntegral ℤ (a k l)) → (∀ k l, house (a k l) ≤ A) →
    ∃ ξ : β → K, ξ ≠ 0 ∧ (∀ l, IsIntegral ℤ (ξ l)) ∧ (∀ l, house (ξ l) ≤ c * card β * A) ∧ ∀ k, ∑ l, a k l * ξ l = 0 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Nonempty α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), a ≠ 0 → card α < card β →
      (∀ k l, house (a k l : K) ≤ A) → ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
        ∀ l, house (ξ l).1 ≤ c * (c * card β * A) ^ ((card α : ℝ) / (card β - card α)) :=
    ⟨_, fun α β _ _ _ a A ha h hA => house.exists_ne_zero_int_vec_house_le K a ha Fintype.card_pos h rfl hA rfl⟩
  obtain ⟨b, b1, hb⟩ := exists_ge_ge 1 |c|
  refine ⟨b * b, by bound, fun α β _ _ _ a A h A1 hi hA => ?_⟩
  have p0 : 0 < card α := Fintype.card_pos
  have q1 : (1 : ℝ) ≤ card β := by norm_cast; omega
  have h1 : 1 ≤ b * card β * A := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b1 q1) A1
  rw [show b * b * card β * A = b * (b * card β * A) by ring]
  obtain rfl | ha := eq_or_ne a 0
  · have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
    exact ⟨1, one_ne_zero, fun _ => isIntegral_one, fun _ => by simpa [house] using one_le_mul_of_one_le_of_one_le b1 h1, by simp⟩
  obtain ⟨ξ, h0, e, hξ⟩ := hc α β (fun k l => ⟨a k l, hi k l⟩) A (fun e => ha (funext₂ fun k l => congr(($e k l).1))) (by omega) hA
  refine ⟨fun l => ξ l, by simpa [funext_iff] using h0, fun l => (ξ l).2, fun l => (hξ l).trans ((le_abs_self _).trans ?_), fun k => ?_⟩
  · have : (2 : ℝ) * card α ≤ card β := by exact_mod_cast h
    have : (0 : ℝ) < card β - card α := by linarith
    grw [abs_mul, Real.abs_rpow_le_abs_rpow, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (zero_le_one.trans A1), hb, hb]
    gcongr b * ?_
    exact Real.rpow_le_self_of_one_le h1 ((div_le_one this).2 (by linarith))
  · have := congr(algebraMap (𝓞 K) K ($e k))
    simp only [Matrix.mulVec, dotProduct, map_sum] at this
    exact this

private theorem exists_normLe_prod {d : MvPowerSeries σ K} (hd : d ∈ conv r) (h : ∀ i, d * v i ∈ conv r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N (e : ι → Fin N), NormLe r (d ^ (N * card ι) * ∏ i, v i ^ (e i : ℕ)) (B ^ N) := by
  have ev {f : MvPowerSeries σ K} (hf : f ∈ conv r) : ∀ᶠ B in .atTop, NormLe r f B :=
    Filter.eventually_atTop.2 ((mem_conv_iff_normLe.1 hf).imp fun _ h _ => h.mono)
  obtain ⟨B, B1, hd, h⟩ := ((Filter.eventually_ge_atTop 1).and ((ev hd).and (Filter.eventually_all.2 fun i => ev (h i)))).exists
  refine ⟨B ^ card ι, one_le_pow₀ B1, fun N e => ?_⟩
  have key (i : ι) : NormLe r (d ^ N * v i ^ (e i : ℕ)) (B ^ N) := by
    simpa only [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (e i).2.le] using (hd.pow (N - e i)).mul ((h i).pow (e i))
  simpa [Finset.prod_mul_distrib, pow_mul, pow_right_comm B N] using NormLe.prod key .univ

variable [Fintype σ]

private theorem exists_aux (hr : 0 < r) (hc : ∀ i, v i ∈ conv r) {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n) (hv : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N W, 0 < W → N ≤ W → 2 * W ^ card σ ≤ N ^ card ι →
      ∃ ξ : (ι → Fin N) → K, ξ ≠ 0 ∧ (∀ e, IsIntegral ℤ (ξ e)) ∧ (∀ e, house (ξ e) ≤ A ^ W) ∧ W ≤ (aux v ξ).order := by
  classical
  obtain ⟨c, c1, hs⟩ := siegel K
  obtain ⟨B, B1, hB⟩ := exists_normLe_prod (v := v) (one_mem (conv r)) (by simpa)
  obtain ⟨R, R1, hR⟩ := exists_ge_ge 1 (C * (r : ℝ)⁻¹)
  simp only [one_pow, one_mul] at hB
  have one {a b : ℝ} : 1 ≤ a → 1 ≤ b → 1 ≤ a * b := one_le_mul_of_one_le_of_one_le
  have h2 : (1 : ℝ) ≤ 2 ^ card ι := one_le_pow₀ one_le_two
  refine ⟨c * 2 ^ card ι * (B * R), one (one c1 h2) (one B1 R1), fun N W W0 hN hW => ?_⟩
  let E := {α : σ →₀ ℕ // α.degree < W}
  have inj : Function.Injective fun (α : E) i => (⟨α.1 i, (Finsupp.le_degree ..).trans_lt α.2⟩ : Fin W) :=
    fun α β e => Subtype.ext (Finsupp.ext fun i => congr(($e i).1))
  have := Fintype.ofInjective _ inj
  have : Nonempty E := ⟨0, W0⟩
  obtain ⟨ξ, h0, hi, hξ, e⟩ := hs E (ι → Fin N) (fun α e => D α.1.degree * coeff α.1 (∏ i, v i ^ (e i : ℕ))) ((B * R) ^ W)
    (by grw [Fintype.card_le_of_injective _ inj]; simpa) (one_le_pow₀ (one B1 R1)) (fun α e => hv _ _) fun ⟨α, hα⟩ e => by
      calc _ ≤ B ^ N * (C * (r : ℝ)⁻¹) ^ α.degree := by
            grw [house_nat_mul, (hB N e).house_le hr, (hD _).2]; exact le_of_eq (by push_cast; ring)
        _ ≤ _ := by grw [hR, mul_pow]; gcongr
  refine ⟨ξ, h0, hi, fun e => (hξ e).trans ?_, nat_le_order fun α hα => ?_⟩
  · grw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_le, mul_pow (c * _), mul_pow c]
    gcongr
    exact le_self_pow₀ c1 W0.ne'
  · simpa [aux, mul_assoc, ← Finset.mul_sum, (hD _).1.ne', mul_comm (ξ _)] using e ⟨α, hα⟩

private theorem exists_upper (hr : 0 < r) {c : K} (c0 : c ≠ 0) {μ : σ → MvPowerSeries σ K} (hμ : ∀ i, 2 ≤ (μ i - c • X i).order)
    (h : ∀ i, subst μ (v i) ∈ mero r) : ∃ E : ℝ, 0 ≤ E ∧ ∀ N (ξ : (ι → Fin N) → K) (H : ℝ), 0 ≤ H → (∀ e, house (ξ e) ≤ H) → aux v ξ ≠ 0 →
      ∃ α, coeff α (aux v ξ) ≠ 0 ∧ house (c ^ α.degree * coeff α (aux v ξ)) ≤ E ^ N * H * (r : ℝ)⁻¹ ^ α.degree := by
  classical
  obtain ⟨d, hd, d0, h⟩ := exists_common_den h
  obtain ⟨B, B1, hB⟩ := exists_normLe_prod hd h
  obtain ⟨γ, γ0, hγ⟩ := Lowest.exists_coeff_pow_mul d0
  have := house_nonneg (coeff γ d)⁻¹
  refine ⟨(house (coeff γ d)⁻¹ * (r : ℝ)⁻¹ ^ γ.degree) ^ card ι * 2 ^ card ι * B, by positivity, fun N ξ H H0 hξ h0 => ?_⟩
  obtain ⟨β, β0, hβ⟩ := exists_coeff_ne_zero_and_order (ne_zero_iff_order_finite.1 h0)
  obtain ⟨α, hα, α0, e⟩ := hγ (subst μ (aux v ξ)) β (by simp [Lowest.coeff_subst_of_le hμ hβ.le, c0, β0])
  rw [Lowest.coeff_subst_of_le hμ (hβ ▸ Nat.cast_le.2 hα)] at α0 e
  refine ⟨α, right_ne_zero_of_mul α0, ?_⟩
  have hn : NormLe r (d ^ (N * card ι) * subst μ (aux v ξ)) (N ^ card ι * (H * B ^ N)) := by
    have := NormLe.sum (fun e => (hB N e).smul (hξ e)) .univ
    simp only [← substAlgHom_apply (Lowest.hasSubst hμ), aux, map_sum, map_smul, map_prod, map_pow] at this ⊢
    simpa [Finset.mul_sum] using this
  rw [← inv_mul_cancel_left₀ (pow_ne_zero (N * card ι) γ0) (c ^ _ * _), ← e, ← inv_pow]
  grw [house_mul_le, house_pow_le, hn.house_le hr, card_le, map_add, map_nsmul, smul_eq_mul]
  · exact le_of_eq (by ring)
  · exact house_nonneg _

private theorem not_algebraicIndependent (hι : card ι = card σ + 1) (hr : 0 < r) (hc : ∀ i, v i ∈ conv r) {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n)
    (hv : ∀ e : ι → ℕ, Den D (∏ i, v i ^ e i))
    (h : ∀ m : ℕ, 0 < m → ∃ μ : σ → MvPowerSeries σ K, (∀ i, 2 ≤ (μ i + m • X i).order) ∧ ∀ i, subst μ (v i) ∈ mero r) :
    ¬AlgebraicIndependent K v := fun ind => by
  obtain ⟨A, A1, hA⟩ := exists_aux hr hc hD hv
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (C * A * (r : ℝ)⁻¹))
  have m0 : 0 < m := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hm)
  obtain ⟨μ, hμ, h⟩ := h m m0
  obtain ⟨E, E0, hE⟩ := exists_upper hr (c := -(m : K)) (by simp [m0.ne']) (by simpa only [neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul]) h
  obtain ⟨t, t2, ht⟩ := ((Filter.eventually_ge_atTop 2).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (E ^ 2))).exists
  obtain ⟨ξ, h0, hi, hξ, hW⟩ := hA (2 * t ^ card σ) (t * t ^ card σ) (by positivity) (by gcongr) (by
    rw [hι, ← pow_succ', mul_pow, pow_right_comm]; gcongr; exact le_self_pow₀ one_le_two (by simp))
  obtain ⟨α, α0, hα⟩ := hE _ ξ _ (by positivity) hξ (aux_ne_zero ind h0)
  replace hW : t * t ^ card σ ≤ α.degree := Nat.cast_le.1 (hW.trans (order_le α0))
  have low := one_le_house_of_isIntegral (den_aux hv hi α) (by simp [(hD _).1.ne', α0])
  generalize α.degree = w, coeff α (aux v ξ) = x at *
  have e : house ((-m) ^ w * x) = m ^ w * house x := by
    rw [← Nat.cast_pow, ← house_nat_mul, neg_pow]
    obtain e | e := neg_one_pow_eq_or K w <;> simp [e, house]
  refine (pow_lt_pow_left₀ ht (by positivity) (n := t ^ card σ) (by positivity)).not_ge
    (le_of_mul_le_mul_right (a := (m : ℝ) ^ w) ?_ (by positivity))
  rw [← pow_mul, ← pow_mul]
  calc _ ≤ 2 ^ w * m ^ w * house (D w * x) := by grw [← low, mul_one, pow_le_pow_right₀ one_le_two hW]
    _ = 2 ^ w * D w * house ((-m) ^ w * x) := by rw [e, house_nat_mul]; ring
    _ ≤ _ := by grw [hα, (hD w).2, pow_le_pow_right₀ A1 hW, ← hm]; exact le_of_eq (by push_cast; ring)

end PCurvatureTheory.Abel.Auxiliary
end

-- === PCurvature.AbelianIntegrals.CoefficientSeries ===
section

namespace PCurvatureTheory.Abel.Slice
open MvPowerSeries Finset
variable {K σ : Type} [Field K] {i : σ} {γ : σ →₀ ℕ} {f : MvPowerSeries σ K}

private def slice (i : σ) (γ : σ →₀ ℕ) : MvPowerSeries σ K →+ PowerSeries K :=
  .mk' (fun f => .mk fun n => coeff (γ + .single i n) f) fun f g => by ext; simp

@[simp] theorem coeff_slice (n : ℕ) : (slice i γ f).coeff n = coeff (γ + .single i n) f := by simp [slice]

private theorem slice_mul (hγ : γ i = 0) (h : ∀ α, coeff α f ≠ 0 → α.erase i ≤ γ → γ ≤ α.erase i) (g : MvPowerSeries σ K) :
    slice i γ (f * g) = slice i γ f * slice i 0 g := by
  classical
  ext n
  rw [coeff_slice, coeff_mul, PowerSeries.coeff_mul]
  refine (sum_of_injOn (fun p : ℕ × ℕ => (γ + .single i p.1, .single i p.2)) (fun p _ q _ e => ?_) (fun p hp => ?_)
    (fun p hp hn => ?_) (by simp)).symm
  · simpa [(Finsupp.single_injective i).eq_iff, Prod.ext_iff] using e
  · simp [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, add_assoc]
  contrapose! hn
  have e (j) : p.1 j + p.2 j = γ j + if i = j then n else 0 := by
    simpa [Finsupp.single_apply] using congr($(Finset.HasAntidiagonal.mem_antidiagonal.1 hp) j)
  have := h _ (left_ne_zero_of_mul hn)
  simp only [Finsupp.le_def, Finsupp.erase_apply] at this
  replace := this fun j => by have := e j; grind
  refine ⟨(p.1 i, p.2 i), by simpa [hγ] using e i, ?_⟩
  ext j <;> have := this j <;> have := e j <;> simp only [Finsupp.add_apply, Finsupp.single_apply] <;> grind

private theorem slice_pow (f : MvPowerSeries σ K) : ∀ n : ℕ, slice i 0 (f ^ n) = slice i 0 f ^ n
  | 0 => by classical ext; simp [coeff_one]
  | n + 1 => by rw [pow_succ, slice_mul rfl (by simp), slice_pow f n, pow_succ]

private theorem exists_polynomial (i : σ) (γ : σ →₀ ℕ) (p : MvPolynomial σ K) : ∃ q : Polynomial K, q = slice i γ (p : MvPowerSeries σ K) := by
  refine ⟨PowerSeries.trunc (p.degreeOf i + 1) (slice i γ (p : MvPowerSeries σ K)), PowerSeries.ext fun n => ?_⟩
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left_iff, eq_comm, not_imp_comm, coeff_slice]
  intro h
  have := MvPolynomial.monomial_le_degreeOf i (f := p) (MvPolynomial.mem_support_iff.2 h)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

end PCurvatureTheory.Abel.Slice
end

-- === PCurvature.AbelianIntegrals.ChudnovskyCriterion ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal
variable {K σ : Type} [Field K] [NumberField K] [Fintype σ] {U : MvPowerSeries σ K}

private theorem isAlgebraic_of_expanding [Nonempty σ] {r : ℝ≥0} (hr : 0 < r) (hc : U ∈ conv r) {D : ℕ → ℕ} {C : ℕ} (hD : ∀ n, 0 < D n ∧ D n ≤ C ^ n)
    (hmul : ∀ m n, D m * D n ∣ D (m + n)) (hU : ∀ α, IsIntegral ℤ (D α.degree * coeff α U))
    (h : ∀ m : ℕ, 0 < m → ∃ μ : σ → MvPowerSeries σ K, (∀ i, 2 ≤ (μ i + m • X i).order) ∧ (∀ i, μ i ∈ mero r) ∧ subst μ U ∈ mero r) :
    IsAlgebraic (MvPolynomial σ K) U := by
  by_contra ht
  refine Auxiliary.not_algebraicIndependent (v := fun i : Option σ => i.elim U X) Fintype.card_option hr (Option.rec hc X_mem_conv) hD
    (Auxiliary.den_prod hmul (Option.rec hU fun _ => Auxiliary.den_monomial _)) (fun m hm => ?_) ?_
  · obtain ⟨μ, h1, h2, h3⟩ := h m hm
    have := Lowest.hasSubst (μ := μ) (c := -(m : K)) (by simpa only [neg_smul, sub_neg_eq_add, Nat.cast_smul_eq_nsmul])
    exact ⟨μ, h1, Option.rec h3 fun i => by simpa [subst_X this] using h2 i⟩
  have : (MvPolynomial.aeval (R := K) fun i : Option σ => i.elim U X).toRingHom =
      ((Polynomial.aeval (R := MvPolynomial σ K) U).toRingHom.comp (MvPolynomial.optionEquivLeft K σ).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (Option.rec ?_ fun i => ?_) <;> simp [algebraMap_apply', MvPowerSeries.algebraMap_apply]
  change Function.Injective (MvPolynomial.aeval (R := K) fun i : Option σ => i.elim U X).toRingHom
  rw [this]
  exact (transcendental_iff_injective.1 ht).comp (MvPolynomial.optionEquivLeft K σ).injective

omit [NumberField K] in private theorem isAlgebraic_axis (h : IsAlgebraic (MvPolynomial σ K) U) (i : σ) :
    IsAlgebraic (Polynomial K) (PowerSeries.mk fun n => coeff (Finsupp.single i n) U) := by
  obtain ⟨P, P0, hP⟩ := h
  obtain ⟨⟨k, α⟩, h0, hα⟩ := exists_minimalFor_of_wellFoundedLT (fun p : ℕ × (σ →₀ ℕ) => coeff p.2 (P.coeff p.1 : MvPowerSeries σ K) ≠ 0)
    (·.2.erase i) (let ⟨α, h⟩ := MvPolynomial.ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 P0); ⟨(_, α), h⟩)
  choose q hq using fun k => Slice.exists_polynomial i (α.erase i) (P.coeff k)
  refine ⟨∑ k ∈ P.support, .monomial k (q k), fun e => h0 ?_, ?_⟩
  · have : P.coeff k ≠ 0 := fun e => by simp [e] at h0
    have : q k = 0 := by simpa [Polynomial.coeff_monomial, this] using congr(($e).coeff k)
    simpa [this, Finsupp.erase_add_single] using congrArg (PowerSeries.coeff (α i)) (hq k).symm
  · rw [show (PowerSeries.mk fun n => coeff (Finsupp.single i n) U) = Slice.slice i 0 U by ext; simp,
      ← (Slice.slice i (α.erase i)).map_zero, ← hP, Polynomial.aeval_def U, Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [algebraMap_apply', Algebra.algebraMap_self, map_id, RingHom.id_apply,
      Slice.slice_mul (γ := α.erase i) (f := (P.coeff k : MvPowerSeries σ K)) (by simp) fun β h => hα (j := (k, β)) h, Slice.slice_pow]
    simp [PowerSeries.algebraMap_apply', hq]

end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.Logarithm ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries
variable {σ L K : Type} [Field L] [CharZero L] [Field K] [CharZero K] {f g l l' : MvPowerSeries σ L}

private def Exp (l : MvPowerSeries σ L) : MvPowerSeries σ L := (PowerSeries.exp L).subst l

private def Log (f : MvPowerSeries σ L) : MvPowerSeries σ L := (PowerSeries.log L).subst (f - 1)

omit [CharZero L] in private theorem hasSubst_sub_one (h : constantCoeff f = 1) : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [h])

omit [CharZero L] in private theorem subst_one (h : PowerSeries.HasSubst l) : (1 : PowerSeries L).subst l = 1 := by
  rw [← PowerSeries.coe_substAlgHom h, map_one]

private theorem constantCoeff_Exp (h : constantCoeff l = 0) : constantCoeff (Exp l) = 1 := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  have hsub := PowerSeries.constantCoeff_subst_eq_zero h (PowerSeries.exp L - 1) (by simp [PowerSeries.constantCoeff_exp])
  rw [PowerSeries.subst_sub hs, subst_one hs, map_sub, map_one, sub_eq_zero] at hsub
  exact hsub

private theorem constantCoeff_Log (h : constantCoeff f = 1) : constantCoeff (Log f) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp [h]) _ PowerSeries.constantCoeff_log

private theorem deriv_log_mul_self :
    (1 + PowerSeries.X : PowerSeries L) * PowerSeries.derivative (R := L) (PowerSeries.log L) = 1 := by
  ext n
  rw [PowerSeries.deriv_log, add_mul, one_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ, map_mul, map_neg, map_one]
    simp

private theorem subst_exp_log_aux : (PowerSeries.exp L).subst (PowerSeries.log L) = 1 + PowerSeries.X := by
  have hhs : PowerSeries.HasSubst (PowerSeries.log L) := PowerSeries.HasSubst.log
  set u : PowerSeries L := (PowerSeries.exp L).subst (PowerSeries.log L)
  have hu0 : PowerSeries.constantCoeff u = 1 := by
    have hsub := PowerSeries.constantCoeff_subst_eq_zero (a := PowerSeries.log L)
      (by simpa [PowerSeries.constantCoeff_eq] using PowerSeries.constantCoeff_log (A := L))
      (PowerSeries.exp L - 1) (by simp [PowerSeries.constantCoeff_exp])
    rw [← PowerSeries.coe_substAlgHom hhs, map_sub, map_one, PowerSeries.coe_substAlgHom hhs,
      map_sub, map_one, sub_eq_zero] at hsub
    simpa [PowerSeries.constantCoeff_eq] using hsub
  have hdu : (1 + PowerSeries.X) * PowerSeries.derivative (R := L) u = u := by
    have hch := PowerSeries.derivative_subst (f := PowerSeries.exp L) hhs
    rw [PowerSeries.derivative_exp] at hch
    calc (1 + PowerSeries.X) * PowerSeries.derivative (R := L) u
        = (1 + PowerSeries.X) * (PowerSeries.derivative (R := L) (PowerSeries.log L) * u) := by
            rw [hch]; ring
      _ = ((1 + PowerSeries.X) * PowerSeries.derivative (R := L) (PowerSeries.log L)) * u := by ring
      _ = u := by rw [deriv_log_mul_self, one_mul]
  have hstep (n : ℕ) : ((n + 1 : ℕ) : L) * PowerSeries.coeff (n + 1) u =
      ((1 : L) - (n : L)) * PowerSeries.coeff n u := by
    have hn := congrArg (PowerSeries.coeff n) hdu
    rw [add_mul, one_mul, map_add] at hn
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative, Nat.cast_zero,
        zero_add, Nat.cast_one, mul_one, sub_zero, one_mul] at hn ⊢
      exact hn
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hn
      push_cast at hn ⊢
      linear_combination hn
  ext n
  match n with
  | 0 => simp [hu0]
  | 1 =>
    have h0 := hstep 0
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, sub_zero] at h0
    simpa [PowerSeries.coeff_X, hu0] using h0
  | n + 2 =>
    have hzero : ∀ k, PowerSeries.coeff (k + 2) u = 0 := by
      intro k
      induction k with
      | zero =>
        have h1 := hstep 1
        simp only [Nat.cast_one, sub_self, zero_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
      | succ k ih =>
        have hk := hstep (k + 2)
        rw [ih, mul_zero] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    simp [hzero n, PowerSeries.coeff_X]

private theorem subst_log_exp_sub_one_aux :
    (PowerSeries.log L).subst (PowerSeries.exp L - 1) = PowerSeries.X := by
  have hhs : PowerSeries.HasSubst (PowerSeries.exp L - 1 : PowerSeries L) := PowerSeries.HasSubst.exp_sub_one
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [PowerSeries.derivative_subst hhs, map_sub, PowerSeries.derivative_exp,
      PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_X]
    have h1 := congrArg (PowerSeries.subst (PowerSeries.exp L - 1)) (deriv_log_mul_self (L := L))
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_add hhs, ← PowerSeries.coe_substAlgHom hhs,
      map_one, PowerSeries.coe_substAlgHom hhs, PowerSeries.subst_X hhs, add_sub_cancel, mul_comm] at h1
    exact h1
  · rw [PowerSeries.constantCoeff_X]
    have h0 := PowerSeries.constantCoeff_subst_eq_zero (a := PowerSeries.exp L - 1)
      (by simpa [PowerSeries.constantCoeff_eq] using (by simp [PowerSeries.constantCoeff_exp] :
        PowerSeries.constantCoeff (PowerSeries.exp L - 1) = 0))
      (PowerSeries.log L) PowerSeries.constantCoeff_log
    simpa [PowerSeries.constantCoeff_eq] using h0

private theorem Exp_Log (h : constantCoeff f = 1) : Exp (Log f) = f := by
  have hs := hasSubst_sub_one h
  rw [Exp, Log, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hs, subst_exp_log_aux, PowerSeries.subst_add hs,
    subst_one hs, PowerSeries.subst_X hs]
  ring

private theorem Log_Exp (h : constantCoeff l = 0) : Log (Exp l) = l := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  rw [Log, Exp, ← subst_one hs, ← PowerSeries.subst_sub hs, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hs,
    subst_log_exp_sub_one_aux, PowerSeries.subst_X hs]

omit [CharZero L] in private theorem pderiv_subst (h : constantCoeff l = 0) (i : σ) (p : PowerSeries L) :
    pderiv (R := L) i (p.subst l) = (PowerSeries.derivative (R := L) p).subst l * pderiv (R := L) i l := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  have key (n : ℕ) : ∀ p : PowerSeries L, l ^ n ∣ pderiv (R := L) i (p.subst l) - (PowerSeries.derivative (R := L) p).subst l * pderiv (R := L) i l := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro p
      obtain ⟨q, c, rfl⟩ : ∃ q c, p = PowerSeries.X * q + PowerSeries.C c := ⟨_, _, p.eq_X_mul_shift_add_const⟩
      obtain ⟨z, hz⟩ := ih q
      refine ⟨z, ?_⟩
      simp only [map_add, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, mul_one, add_zero,
        PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_X hs, PowerSeries.subst_C, pderiv_C]
      linear_combination l * hz
  rw [← sub_eq_zero]
  ext α
  obtain ⟨z, hz⟩ := key (α.degree + 1) p
  rw [hz]
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ (le_self_add.trans le_order_mul))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) (le_order_pow_of_constantCoeff_eq_zero _ h)

private theorem mul_pderiv_Log (h : constantCoeff f = 1) (i : σ) : f * pderiv (R := L) i (Log f) = pderiv (R := L) i f := by
  have := pderiv_subst (constantCoeff_Log h) i (PowerSeries.exp L)
  rwa [PowerSeries.derivative_exp, ← Exp, Exp_Log h, eq_comm] at this

private theorem ne_zero_of_one (h : constantCoeff f = 1) : f ≠ 0 := by rintro rfl; simp at h

private theorem Log_mul (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) : Log (f * g) = Log f + Log g := by
  have h : constantCoeff (f * g) = 1 := by simp [hf, hg]
  refine pderiv.ext (fun i => mul_left_cancel₀ (ne_zero_of_one h) ?_) (by simp [constantCoeff_Log, hf, hg])
  rw [mul_pderiv_Log h, Derivation.leibniz, map_add, ← mul_pderiv_Log hf, ← mul_pderiv_Log hg]
  simp only [smul_eq_mul]; ring

private theorem Log_one : Log (1 : MvPowerSeries σ L) = 0 := by simpa using Log_mul (σ := σ) (L := L) (f := 1) (g := 1) (by simp) (by simp)

private theorem Log_pow (hf : constantCoeff f = 1) (n : ℕ) : Log (f ^ n) = n • Log f := by
  induction n with
  | zero => simp [Log_one]
  | succ n ih => rw [pow_succ, Log_mul (by simp [hf]) hf, ih, succ_nsmul]

private theorem Exp_add (h : constantCoeff l = 0) (h' : constantCoeff l' = 0) : Exp (l + l') = Exp l * Exp l' := by
  rw [← Exp_Log (f := Exp l * Exp l') (by simp [constantCoeff_Exp, h, h']), Log_mul (constantCoeff_Exp h) (constantCoeff_Exp h'), Log_Exp h, Log_Exp h']

private theorem Exp_mul_Exp_neg (h : constantCoeff l = 0) : Exp l * Exp (-l) = 1 := by
  rw [← Exp_add h (by simp [h]), add_neg_cancel, ← Log_one, Exp_Log (by simp)]

private theorem map_Log (φ : L →+* K) (h : constantCoeff f = 1) : map φ (Log f) = Log (map φ f) := by
  simp [Log, PowerSeries.map_subst (hasSubst_sub_one h)]

private theorem subst_Log {μ : σ → MvPowerSeries σ L} (hμ : HasSubst μ) (h : constantCoeff f = 1) : subst μ (Log f) = Log (subst μ f) := by
  rw [Log, Log, PowerSeries.subst_def, subst_comp_subst_apply (hasSubst_sub_one h).const hμ, ← coe_substAlgHom hμ, map_sub, map_one]
  rfl

omit [CharZero L] [CharZero K] in private theorem subst_vanish (φ : L →+ K) (h : constantCoeff l = 0) (p : PowerSeries L) (h0 : PowerSeries.coeff 0 p = 0)
    (hp : ∀ d > 0, ∃ q : ℚ, PowerSeries.coeff d p = q) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α (l ^ d)) = 0) : φ (coeff α (p.subst l)) = 0 := by
  rw [PowerSeries.coeff_subst (.of_constantCoeff_zero h)]
  refine finsum_induction (φ · = 0) (by simp) (by simp +contextual) fun d => ?_
  obtain rfl | hd := d.eq_zero_or_pos
  · rw [h0]; simp
  obtain ⟨q, hq⟩ := hp d hd
  rw [hq, map_ratCast_smul φ L K, hl d hd, smul_zero]

omit [CharZero K] in private theorem Log_vanish (φ : L →+ K) (h : constantCoeff f = 1) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α ((f - 1) ^ d)) = 0) : φ (coeff α (Log f)) = 0 :=
  subst_vanish φ (by simp [h]) _ (by simp) (fun d hd => ⟨(-1) ^ (d + 1) / d, by simp [hd.ne']⟩) α hl

omit [CharZero K] in private theorem Exp_vanish (φ : L →+ K) (h : constantCoeff l = 0) (α : σ →₀ ℕ) (hl : ∀ d > 0, φ (coeff α (l ^ d)) = 0) : φ (coeff α (Exp l - 1)) = 0 := by
  have hs : PowerSeries.HasSubst l := .of_constantCoeff_zero h
  rw [Exp, ← subst_one hs, ← PowerSeries.subst_sub hs]
  exact subst_vanish φ h _ (by simp) (fun d hd => ⟨1 / d.factorial, by simp [hd.ne']⟩) α hl

end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.LaurentCoefficients ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries Set
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] {f g : MvPowerSeries σ K⸨X⸩} {s t u : Set ℤ}

private instance instCharZeroLaurentSeries [CharZero K] : CharZero K⸨X⸩ := (HahnSeries.C (Γ := ℤ) (R := K)).charZero_iff HahnSeries.C_injective |>.1 ‹_›

private def up : MvPowerSeries σ K →+* MvPowerSeries σ K⸨X⸩ := map HahnSeries.C

private def co (k : ℤ) : MvPowerSeries σ K⸨X⸩ →+ MvPowerSeries σ K where
  toFun f α := (coeff α f).coeff k
  map_zero' := rfl
  map_add' _ _ := rfl

private def xp (j : ℤ) : MvPowerSeries σ K⸨X⸩ := C (HahnSeries.single j 1)

private theorem coeff_co (k α) : coeff α (co k f) = (coeff α f).coeff k := rfl

private theorem constantCoeff_co (k) : constantCoeff (co k f) = (constantCoeff f).coeff k := rfl

private theorem coeff_up (r : MvPowerSeries σ K) (α) : coeff α (up r) = HahnSeries.single 0 (coeff α r) := rfl

private theorem constantCoeff_up (r : MvPowerSeries σ K) : constantCoeff (up r) = HahnSeries.single 0 (constantCoeff r) := rfl

private theorem co_ext (h : ∀ k, co k f = co k g) : f = g := by
  ext α k
  rw [← coeff_co, h, coeff_co]

private theorem co_up_mul (k) (r : MvPowerSeries σ K) : co k (up r * f) = r * co k f := by
  classical
  ext α
  simp [coeff_co, coeff_mul, coeff_up]

private theorem co_C (k) (h : K⸨X⸩) : co (σ := σ) k (C h) = C (h.coeff k) := by
  classical
  ext α
  simp only [coeff_co, coeff_C]; split_ifs <;> simp

private theorem coeff_xPow (k j) : co (σ := σ) (K := K) k (xp j) = if k = j then 1 else 0 := by
  rw [xp, co_C, HahnSeries.coeff_single]; split_ifs <;> simp

private theorem co_one (k) : co (σ := σ) (K := K) k 1 = if k = 0 then 1 else 0 := by simpa [xp] using coeff_xPow (σ := σ) (K := K) k 0

private def Supp (s : Set ℤ) (f : MvPowerSeries σ K⸨X⸩) : Prop := ∀ k ∉ s, co k f = 0

private theorem Supp.mono (h : Supp s f) (hs : ∀ k ∈ s, k ∈ t := by grind) : Supp t f := fun k hk => h k (mt (hs k) hk)

private theorem Supp.add (hf : Supp s f) (hg : Supp s g) : Supp s (f + g) := fun k hk => by simp [hf k hk, hg k hk]

private theorem Supp.neg (hf : Supp s f) : Supp s (-f) := fun k hk => by simp [hf k hk]

private theorem Supp.sub (hf : Supp s f) (hg : Supp s g) : Supp s (f - g) := fun k hk => by simp [hf k hk, hg k hk]

private theorem supp_one (h : 0 ∈ s := by grind) : Supp s (1 : MvPowerSeries σ K⸨X⸩) := fun k hk => by rw [co_one, if_neg]; rintro rfl; exact hk h

private theorem supp_sum {ι} [Fintype ι] (c : ι → MvPowerSeries σ K) {b : ι → K⸨X⸩} (h : ∀ j, ∀ k ∉ s, (b j).coeff k = 0) :
    Supp s (∑ j, up (c j) * C (b j)) := fun k hk => by simp [co_up_mul, co_C, h _ k hk]

private theorem supp_C (h : K⸨X⸩) : Supp (σ := σ) (Ici h.order) (C h) := fun k hk => by
  simp [co_C, HahnSeries.coeff_eq_zero_of_lt_order (show k < h.order by simpa using hk)]

private theorem Supp.mul (hf : Supp s f) (hg : Supp t g) (h : ∀ a ∈ s, ∀ b ∈ t, a + b ∈ u := by grind) : Supp u (f * g) := fun k hk => by
  classical
  ext α
  rw [coeff_co, coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_contra h0
  obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset h0
  refine hk (h a (by_contra fun n => ha ?_) b (by_contra fun n => hb ?_))
  · rw [← coeff_co, hf a n, map_zero]
  · rw [← coeff_co, hg b n, map_zero]

private theorem Supp.pow (hf : Supp s f) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) {d : ℕ} (hd : 0 < d) : Supp s (f ^ d) := by
  induction d, hd using Nat.le_induction with
  | base => simpa
  | succ d _ ih => rw [pow_succ]; exact ih.mul hf h

private theorem exists_part (n : ℤ) (f : MvPowerSeries σ K⸨X⸩) : ∃ g, ∀ k, co k g = if n ≤ k then co k f else 0 := by
  refine ⟨fun α => HahnSeries.ofSuppBddBelow (fun k => if n ≤ k then (coeff α f).coeff k else 0) ⟨n, fun k hk => ?_⟩, fun k => ?_⟩
  · by_contra h; exact hk (if_neg h)
  · ext α; rw [apply_ite (coeff α)]; rfl

private def ev : (MvPowerSeries σ K)[X] →+* MvPowerSeries σ K⸨X⸩ := Polynomial.eval₂RingHom up (xp (-1))

private theorem ev_monomial (n : ℕ) (r : MvPowerSeries σ K) : ev (Polynomial.monomial n r) = up r * xp (-n) := by
  simp [ev, xp, ← map_pow]

private theorem co_ev (P : (MvPowerSeries σ K)[X]) (k : ℤ) : co k (ev P) = if k ≤ 0 then P.coeff k.natAbs else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]; split_ifs <;> simp
  | monomial n r => rw [ev_monomial, co_up_mul, coeff_xPow, Polynomial.coeff_monomial]; split_ifs <;> first | omega | simp

private theorem ev_injective : Function.Injective (ev (σ := σ) (K := K)) := fun P Q h => Polynomial.ext fun n => by
  simpa [co_ev] using congrArg (co (-n)) h

private theorem supp_ev {P : (MvPowerSeries σ K)[X]} {n : ℕ} (h : P.natDegree ≤ n) : Supp (Icc (-n : ℤ) 0) (ev P) := fun k hk => by
  rw [co_ev]
  split_ifs
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by grind)
  · rfl

private theorem Supp.exists_ev {n : ℤ} (h : Supp (Ici n) f) (h' : Supp (Iic 0) f) : ∃ P, ev P = f := by
  refine ⟨∑ i ∈ Finset.range (n.natAbs + 1), Polynomial.monomial i (co (-i) f), co_ext fun k => ?_⟩
  rw [co_ev]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs
  · congr 2; omega
  · exact (h k (by grind)).symm
  · exact (h' k (by grind)).symm

variable [CharZero K]

private theorem Supp.log (hf : Supp s (f - 1)) (h1 : constantCoeff f = 1) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by grind) : Supp s (Log f) := fun k hk =>
  MvPowerSeries.ext fun α => Log_vanish (HahnSeries.coeff.addMonoidHom k) h1 α fun _ hd => congrArg (coeff α) (hf.pow h hd k hk)

private theorem Supp.exp (hf : Supp s f) (h0 : constantCoeff f = 0) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by grind) : Supp s (Exp f - 1) := fun k hk =>
  MvPowerSeries.ext fun α => Exp_vanish (HahnSeries.coeff.addMonoidHom k) h0 α fun _ hd => congrArg (coeff α) (hf.pow h hd k hk)

private theorem Supp.of_mul (hf : Supp (Iic 0) f) (h1 : constantCoeff f = 1) (h : Supp (Iic 0) (f * g)) : Supp (Iic 0) g := by
  have e := Exp_mul_Exp_neg (constantCoeff_Log h1)
  rw [Exp_Log h1] at e
  have := (((hf.sub supp_one).log h1).neg.exp (by simp [constantCoeff_Log h1])).add supp_one
  convert (this.mul h : Supp (Iic 0) _) using 1
  linear_combination -g * e

private theorem Supp.exists_factor {n : ℕ} (h : Supp (Ici (-n : ℤ)) f) (h1 : constantCoeff f = 1) :
    ∃ g w, f = g * w ∧ constantCoeff g = 1 ∧ constantCoeff w = 1 ∧ Supp (Ico (-n : ℤ) 0) (g - 1) ∧ Supp (Ici 0) w := by
  obtain ⟨l, hl⟩ := exists_part 0 (Log f)
  have f0 := constantCoeff_Log h1
  have l0 : constantCoeff l = 0 := by
    ext k; rw [← constantCoeff_co, hl]; split_ifs <;> simp [constantCoeff_co, f0]
  have m0 : constantCoeff (Log f - l) = 0 := by simp [f0, l0]
  have sl : Supp (Ici 0) l := fun k hk => by rw [hl, if_neg (by grind)]
  have sm : Supp (Iio 0) (Log f - l) := fun k hk => by rw [map_sub, hl, if_pos (by grind), sub_self]
  refine ⟨Exp (Log f - l), Exp l, by rw [← Exp_add m0 l0, sub_add_cancel, Exp_Log h1], constantCoeff_Exp m0, constantCoeff_Exp l0, fun k hk => ?_,
    by simpa using (sl.exp l0).add supp_one⟩
  by_cases h0 : k < 0
  · have e : Supp (Ici 0) (Exp (-l)) := by simpa using (sl.neg.exp (by simp [l0])).add supp_one
    rw [sub_eq_add_neg (Log f), Exp_add f0 (by simp [l0]), Exp_Log h1]
    exact (h.mul e : Supp (Ici (-n : ℤ)) _).sub supp_one k (by grind)
  · exact (sm.exp m0) k h0

end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.CoordinateRing.PolarPartsSimultaneousApproximation ===
section

namespace PCurvatureTheory.Abel.Ring
open scoped LaurentSeries PowerSeries Polynomial
open HahnSeries

variable {K : Type} [Field K] {f g : K⸨X⸩}

private theorem coeff_mul_eq_zero {n : ℤ} (h : ∀ i j, i + j = n → f.coeff i = 0 ∨ g.coeff j = 0) : (f * g).coeff n = 0 := by
  by_contra hn
  obtain ⟨i, hi, j, hj, e⟩ := support_mul_subset (x := f) (y := g) hn
  exact (h i j e).elim hi hj

variable (K) in
private def pol : Subring K⸨X⸩ where
  carrier := {f | ∀ n, 0 < n → f.coeff n = 0}
  mul_mem' hf hg n hn := coeff_mul_eq_zero fun i j e => Or.imp (hf i) (hg j) (by omega)
  one_mem' n hn := by simp [hn.ne']
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  neg_mem' hf n hn := by simp [hf n hn]

variable (K) in
private def reg : Subring K⸨X⸩ where
  carrier := {f | ∀ n, n < 0 → f.coeff n = 0}
  mul_mem' hf hg n hn := coeff_mul_eq_zero fun i j e => Or.imp (hf i) (hg j) (by omega)
  one_mem' n hn := by simp [hn.ne]
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  zero_mem' _ _ := rfl
  neg_mem' hf n hn := by simp [hf n hn]

variable (K) in
private def rat : Subfield K⸨X⸩ := Subfield.closure (pol K)

private theorem mem_rat (h : f ∈ pol K) : f ∈ rat K := Subfield.subset_closure h

private theorem single_mem_pol {n : ℤ} (h : n ≤ 0) (c : K) : single n c ∈ pol K := fun _ _ => coeff_single_of_ne (by omega)

private theorem X_mem_rat : single 1 1 ∈ rat K := by
  simpa using inv_mem (mem_rat (single_mem_pol (n := -1) (by simp) (1 : K)))

private theorem coe_mem_reg (w : K⟦X⟧) : (w : K⸨X⸩) ∈ reg K := fun n hn => by simp [PowerSeries.coeff_coe, hn]

private theorem mem_reg : f ∈ reg K ↔ 0 ≤ f.order := by
  refine ⟨fun h => not_lt.1 fun hn => ?_, fun h n hn => coeff_eq_zero_of_lt_order (hn.trans_le h)⟩
  simp [coeff_order_eq_zero.1 (h _ hn)] at hn

private theorem mul_notMem_reg (hf : f ∈ pol K) (h0 : f ≠ 0) (hg : g ∉ reg K) : f * g ∉ reg K := by
  have : ¬ 0 < f.order := fun h => h0 (coeff_order_eq_zero.1 (hf _ h))
  rw [mem_reg, order_mul h0 fun h : g = 0 => hg (h ▸ zero_mem _)]
  rw [mem_reg] at hg
  omega

private theorem exists_den {s : Set (rat K)} (hs : s.Finite) : ∃ D ∈ pol K, D ≠ 0 ∧ ∀ r ∈ s, D * r ∈ pol K := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | @insert r s _ _ ih =>
    obtain ⟨D, hD, h0, h⟩ := ih
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 r.2
    rw [Subring.closure_eq] at hy hz
    by_cases z0 : z = 0
    · exact ⟨D, hD, h0, Set.forall_mem_insert.2 ⟨by simp [← e, z0], h⟩⟩
    refine ⟨z * D, mul_mem hz hD, mul_ne_zero z0 h0, Set.forall_mem_insert.2 ⟨?_, fun r hr => ?_⟩⟩
    · convert mul_mem hD hy using 1
      rw [← e]; field_simp
    · rw [mul_assoc]; exact mul_mem hz (h r hr)

private theorem isAlgebraic_rat {w : K⟦X⟧} (h : IsAlgebraic K[X] w) : IsAlgebraic (rat K) (w : K⸨X⸩) := by
  have e (p : K[X]) : algebraMap K[X] K⟦X⟧ p = p := by simp [PowerSeries.algebraMap_apply']
  have hp (p : K[X]) : (ofPowerSeries ℤ K).comp (algebraMap K[X] K⟦X⟧) p ∈ rat K := by
    induction p using Polynomial.induction_on with
    | C c => simpa [e] using mem_rat (single_mem_pol le_rfl c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h (by simpa [e] using X_mem_rat)
  refine h.ringHom_of_comp_eq (RingHom.codRestrict _ (rat K) hp) (ofPowerSeries ℤ K) (fun p q h => ?_) rfl
  simpa [e] using ofPowerSeries_injective (congrArg Subtype.val h)

private theorem exists_approx {ι : Type} [Finite ι] (b : ι → K⸨X⸩) {s : Set K⸨X⸩} (hs : s.Finite) :
    ∃ q ∉ reg K, ∀ i, ∃ p ∈ pol K, ∀ c ∈ s, (p - q * b i) * c ∈ reg K := by
  obtain ⟨N, hN⟩ := (hs.image fun c => -c.order).bddAbove
  obtain ⟨t, a, ha, n, hn, h0⟩ := not_linearIndependent_iff.1 <| Module.Finite.not_linearIndependent_of_infinite (R := K)
    fun (n : ℕ) (z : ι × Finset.Icc 0 N) => (b z.1).coeff (z.2 - Int.negSucc n)
  set q : K⸨X⸩ := ∑ n ∈ t, single (Int.negSucc n) (a n)
  refine ⟨q, fun h => h0 ?_, fun i => ⟨truncLT 0 (q * b i), fun n hn => by simp [hn.not_gt], fun c hc n hn => ?_⟩⟩
  · simpa [q, coeff_single, hn] using h _ (Int.negSucc_lt_zero n)
  refine coeff_mul_eq_zero fun j l e => or_iff_not_imp_right.2 fun hl => ?_
  have := order_le_of_coeff_ne_zero hl
  have : -c.order ≤ N := hN ⟨c, hc, rfl⟩
  by_cases hj : j < 0
  · simp [hj]
  suffices (q * b i).coeff j = 0 by simpa [hj]
  simpa [q, Finset.sum_mul, coeff_single_mul] using congrFun ha (i, ⟨j, Finset.mem_Icc.2 (by omega)⟩)

private def laurentAdjoin (w : K⟦X⟧) : Subring K⸨X⸩ where
  carrier := {f | ∃ n : ℤ, ∃ y ∈ Algebra.adjoin K {PowerSeries.X, w}, f = single n 1 * (y : K⸨X⸩)}
  mul_mem' := by
    rintro _ _ ⟨m, y, hy, rfl⟩ ⟨n, z, hz, rfl⟩
    exact ⟨m + n, y * z, mul_mem hy hz, by rw [mul_mul_mul_comm]; simp⟩
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, y, hy, rfl⟩ ⟨n, z, hz, rfl⟩
    have hX : PowerSeries.X ∈ Algebra.adjoin K {PowerSeries.X, w} := Algebra.subset_adjoin (by simp)
    refine ⟨min m n, _, add_mem (mul_mem (pow_mem hX (m - min m n).toNat) hy) (mul_mem (pow_mem hX (n - min m n).toNat) hz), ?_⟩
    simp [mul_add, ← mul_assoc]
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  neg_mem' := by
    rintro _ ⟨m, y, hy, rfl⟩
    exact ⟨m, -y, neg_mem hy, by simp⟩

private theorem single_mem_laurent (w : K⟦X⟧) (n : ℤ) (c : K) : single n c ∈ laurentAdjoin w := ⟨n, _, Subalgebra.algebraMap_mem _ c, by simp⟩

private theorem self_mem_laurent (w : K⟦X⟧) : (w : K⸨X⸩) ∈ laurentAdjoin w := ⟨0, w, Algebra.subset_adjoin (by simp), by simp⟩

private theorem mem_laurent_of_mem (w : K⟦X⟧) (h : f ∈ pol K) : f ∈ laurentAdjoin w := by
  convert sum_mem fun n (_ : n ∈ Finset.Icc f.order 0) => single_mem_laurent w n (f.coeff n)
  ext n
  rw [coeff_sum, Finset.sum_eq_single n (fun m _ hm => coeff_single_of_ne hm.symm), coeff_single_same]
  rw [coeff_single_same, Finset.mem_Icc, not_and_or, not_le, not_le]
  exact fun hn => hn.elim coeff_eq_zero_of_lt_order (h n)

end PCurvatureTheory.Abel.Ring
end

-- === PCurvature.AbelianIntegrals.CoordinateRing.PisotElements ===
section

namespace PCurvatureTheory.Abel.Ring
open scoped LaurentSeries PowerSeries Polynomial IntermediateField
open HahnSeries Module

section
variable {k L F ι : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F] [FiniteDimensional k L] [Algebra.IsSeparable k L]
  [Fintype ι] [DecidableEq ι] (b : Basis ι k L) (σ : L →ₐ[k] F)

private theorem sum_trace_smul (h : L) : ∑ i, Algebra.trace k L (h * b i) • b.traceDual i = h := by
  simpa using b.traceDual.sum_repr h

private theorem sum_mul_traceDual : ∑ i, b i * b.traceDual i = 1 := by
  have e (z : L) (i : ι) : b.repr z i = Algebra.trace k L (z * b.traceDual i) := by
    simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply] using b.traceDual.traceDual_repr_apply z i
  refine b.traceDual.ext_elem fun j => ?_
  simp only [Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  rw [one_mul, Algebra.trace_eq_matrix_trace b (b j), mul_comm, Finset.mul_sum, map_sum]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, e, mul_assoc]

private def rest : L →ₗ[k] F := Algebra.linearMap k F ∘ₗ Algebra.trace k L - σ.toLinearMap

omit [FiniteDimensional k L] [Algebra.IsSeparable k L] in
private theorem rest_apply (h : L) : rest σ h = algebraMap k F (Algebra.trace k L h) - σ h := rfl

private theorem sum_rest_mul (h : L) : ∑ i, rest σ (h * b i) * σ (b.traceDual i) = 0 := by
  have h1 := congrArg σ (sum_trace_smul b h)
  have h2 := congrArg σ (sum_mul_traceDual b)
  simp only [map_sum, map_mul, map_one, Algebra.smul_def, σ.commutes] at h1 h2
  simp [rest_apply, sub_mul, h1, mul_assoc, ← Finset.mul_sum, h2]

private theorem map_mul_eq_sum {M : Type} [AddCommGroup M] [Module k M] (φ : L →ₗ[k] M) (h g : L) :
    φ (h * g) = ∑ i, Algebra.trace k L (h * b i) • φ (b.traceDual i * g) := by
  conv_lhs => rw [← sum_trace_smul b h]
  simp [Finset.sum_mul]

private theorem rest_mul (h g : L) : rest σ (h * g) = ∑ i, rest σ (h * b i) * rest σ (b.traceDual i * g) := by
  have := congrArg (σ h * ·) (sum_rest_mul b.traceDual σ g)
  simp only [Basis.traceDual_traceDual, mul_zero, Finset.mul_sum] at this
  rw [map_mul_eq_sum b, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rest_apply σ (h * b i), Algebra.smul_def, mul_comm g, map_mul σ]
  ring

end

variable {K : Type} [Field K]

section
variable {L ι : Type} [Field L] [Algebra (rat K) L] (σ : L →ₐ[rat K] K⸨X⸩)

private def Good (h : L) : Prop := (Algebra.trace (rat K) L h : K⸨X⸩) ∈ pol K ∧ rest σ h ∈ reg K

private theorem Good.res {h : L} (h1 : Good σ h) (h2 : Good σ ((⟨_, X_mem_rat⟩ : rat K) ^ 2 • h)) : (σ h).coeff (-1) = 0 := by
  have e := h1.2 (-1) (by simp)
  rw [rest_apply, coeff_sub, sub_eq_zero] at e
  refine e.symm.trans ?_
  have := h2.1 1 one_pos
  rw [map_smul, smul_eq_mul, Subfield.coe_mul] at this
  simpa [coeff_single_mul, Subfield.algebraMap_ofSubfield] using this

variable [FiniteDimensional (rat K) L] [Algebra.IsSeparable (rat K) L] [Fintype ι] [DecidableEq ι] (b : Basis ι (rat K) L)

private theorem good_mul {h g : L} (hh : ∀ i, Good σ (h * b i)) (hg : ∀ i, Good σ (b.traceDual i * g)) : Good σ (h * g) := by
  rw [Good, rest_mul b, map_mul_eq_sum b, AddSubmonoidClass.coe_finsetSum]
  exact ⟨sum_mem fun i _ => mul_mem (hh i).1 (hg i).1, sum_mem fun i _ => mul_mem (hh i).2 (hg i).2⟩

private theorem exists_good {S : Set L} (hS : S.Finite) {G : Subring K⸨X⸩} (hG : pol K ≤ G) (hb : ∀ i, σ (b i) ∈ G) :
    ∃ f, σ f ∈ G ∧ σ f ∉ reg K ∧ ∀ s ∈ S, Good σ (s * f) := by
  obtain ⟨D, hD, D0, hDS⟩ := exists_den (hS.image2 (fun s i => Algebra.trace (rat K) L (s * b i)) Set.finite_univ)
  obtain ⟨q, hq, h⟩ := exists_approx (fun i => σ (b.traceDual i))
    ((Set.finite_range fun i => σ (b i)).union (hS.image2 (fun s i => D * rest σ (s * b i)) Set.finite_univ))
  choose p hp h using h
  obtain ⟨f, hf⟩ : ∃ f, ∀ φ : L →ₗ[rat K] K⸨X⸩, ∀ s, φ (s * f) = ∑ i, D * p i * φ (s * b i) := by
    refine ⟨∑ i, (⟨D * p i, mem_rat (mul_mem hD (hp i))⟩ : rat K) • b i, fun φ s => ?_⟩
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    rfl
  have e : σ f = ∑ i, D * p i * σ (b i) := by simpa using hf σ.toLinearMap 1
  refine ⟨f, e ▸ sum_mem fun i _ => mul_mem (hG (mul_mem hD (hp i))) (hb i), ?_, fun s hs => ⟨?_, ?_⟩⟩
  · simp only [e, mul_assoc, ← Finset.mul_sum]
    refine mul_notMem_reg hD D0 fun h1 => hq ?_
    have h2 := congrArg σ (sum_mul_traceDual b)
    simp only [map_sum, map_mul, map_one, mul_comm (σ (b _))] at h2
    simpa [sub_mul, mul_assoc, ← Finset.mul_sum, h2] using sub_mem h1 (sum_mem fun i (_ : i ∈ Finset.univ) => h i _ (.inl ⟨i, rfl⟩))
  · convert sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (hp i) (hDS _ ⟨s, hs, i, trivial, rfl⟩) using 1
    exact (hf (Algebra.linearMap _ _ ∘ₗ Algebra.trace (rat K) L) s).trans
      (Finset.sum_congr rfl fun i _ => by rw [mul_comm D, mul_assoc]; rfl)
  · convert sum_mem fun i (_ : i ∈ Finset.univ) => h i _ (.inr ⟨s, hs, i, trivial, rfl⟩) using 1
    rw [hf, ← sub_eq_zero, ← mul_zero (D * q), ← sum_rest_mul b σ s, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem exists_res (w : L) (hw : σ w ∈ reg K) {G : Subring K⸨X⸩} (hG : pol K ≤ G) (hb : ∀ i, σ (b i) ∈ G) :
    ∃ f ∈ G, f ∉ reg K ∧ ∀ m n : ℕ, (f ^ m * (single 1 1 * f) ^ n * σ w).coeff (-1) = 0 := by
  set x : rat K := ⟨_, X_mem_rat⟩
  let S : Set L := {1, w, x ^ 2 • w} ∪ (Set.range b ∪ Set.range b.traceDual)
  have hS : S.Finite := Set.toFinite _
  obtain ⟨f, hf, h0, h⟩ := exists_good σ b ((hS.image2 (· * ·) hS).union (hS.image2 (fun a c => x • (a * c)) hS)) hG hb
  refine ⟨σ f, hf, h0, fun m n => ?_⟩
  let M : Submonoid L :=
    { carrier := {u | u = 1 ∨ ∀ a ∈ S, ∀ c ∈ S, Good σ (a * u * c)}
      one_mem' := .inl rfl
      mul_mem' := by
        rintro u v (rfl | hu) hv
        · rwa [one_mul]
        obtain rfl | hv := hv
        · rw [mul_one]; exact .inr hu
        refine .inr fun a ha c hc => ?_
        rw [← mul_assoc, mul_assoc]
        exact good_mul σ b (fun i => hu a ha _ (by simp [S])) fun i => mul_assoc _ v c ▸ hv _ (by simp [S]) c hc }
  have h1 : f ∈ M := .inr fun a ha c hc => mul_right_comm a c f ▸ h _ (.inl ⟨a, ha, c, hc, rfl⟩)
  have h2 : x • f ∈ M := .inr fun a ha c hc => by simpa [mul_right_comm a c f] using h _ (.inr ⟨a, ha, c, hc, rfl⟩)
  have key : ∀ u ∈ M, (σ (u * w)).coeff (-1) = 0 := by
    rintro u (rfl | hu)
    · simpa using hw (-1) (by simp)
    have hu := hu 1 (by simp [S])
    rw [one_mul] at hu
    exact Good.res σ (hu w (by simp [S])) (mul_smul_comm (x ^ 2) u w ▸ hu _ (by simp [S]))
  have := key _ (mul_mem (pow_mem h1 m) (pow_mem h2 n))
  rwa [map_mul, map_mul, map_pow, map_pow, map_smul] at this

end

private theorem exists_pisot [CharZero K] {w : K⟦X⟧} (h : IsAlgebraic K[X] w) :
    ∃ f ∈ laurentAdjoin w, f ∉ reg K ∧ ∀ m n : ℕ, (f ^ m * (single 1 1 * f) ^ n * (w : K⸨X⸩)).coeff (-1) = 0 := by
  have hw := (isAlgebraic_rat h).isIntegral
  have : CharZero K⸨X⸩ := (RingHom.charZero_iff (C : K →+* K⸨X⸩).injective).1 ‹_›
  have := IntermediateField.adjoin.finiteDimensional hw
  refine exists_res (rat K)⟮(w : K⸨X⸩)⟯.val (IntermediateField.adjoin.powerBasis hw).basis
    (IntermediateField.AdjoinSimple.gen _ _) (coe_mem_reg w) (fun _ => mem_laurent_of_mem w) fun i => ?_
  rw [PowerBasis.basis_eq_pow, map_pow]
  exact pow_mem (self_mem_laurent w) _

end PCurvatureTheory.Abel.Ring
end

-- === PCurvature.AbelianIntegrals.CoordinateRing ===
section

namespace PCurvatureTheory.Abel
open scoped LaurentSeries PowerSeries Polynomial
open HahnSeries
variable {K : Type} [Field K] [CharZero K]

private structure IsCurve (w : K⟦X⟧) (O : Subring K⸨X⸩) : Prop where
  const (c : K) : single 0 c ∈ O
  order_le : ∀ f ∈ O, f.order ≤ 0
  gaps : ∃ g : ℕ, ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n
  frac : ∃ f ∈ O, f ≠ 0 ∧ single 1 1 * f ∈ O
  res : ∀ f ∈ O, (f * (w : K⸨X⸩)).coeff (-1) = 0
  finite : ∃ η : K⟦X⟧, IsAlgebraic K[X] η ∧ ∀ f ∈ O, ∃ n : ℤ, ∃ y ∈ Algebra.adjoin K {PowerSeries.X, η}, f = single n 1 * (y : K⸨X⸩)

private theorem exists_isCurve {w : K⟦X⟧} (h : IsAlgebraic K[X] w) : ∃ O, IsCurve w O := by
  wlog w0 : (w : K⸨X⸩) ≠ 0 generalizing w
  · obtain ⟨O, hO⟩ := this isAlgebraic_one (by simp)
    exact ⟨O, hO.const, hO.order_le, hO.gaps, hO.frac, by simp [not_not.1 w0], hO.finite⟩
  obtain ⟨f, hf, hpole, hres⟩ := Ring.exists_pisot h
  have f0 : f ≠ 0 := fun h => hpole (h ▸ zero_mem _)
  let Λ : AddSubgroup K⸨X⸩ :=
    { carrier := {g : K⸨X⸩ | ∀ m n : ℕ, (f ^ m * ((single 1 1 : K⸨X⸩) * f) ^ n * g).coeff (-1) = (0 : K)}
      zero_mem' := by simp
      add_mem' := fun ha hb m n => by simp [mul_add, ha m n, hb m n]
      neg_mem' := fun ha m n => by simp [ha m n] }
  let O : Subring K⸨X⸩ := Ring.laurentAdjoin w ⊓
    { carrier := {u | ∀ g ∈ Λ, u * g ∈ Λ}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb g hg => by simpa [add_mul] using add_mem (ha g hg) (hb g hg)
      mul_mem' := fun ha hb g hg => by simpa [mul_assoc] using ha _ (hb g hg)
      neg_mem' := fun ha g hg => by simpa using ha g hg }
  have h1 : f ∈ O := ⟨hf, fun g hg m n => by rw [← hg (m + 1) n]; congr 1; ring⟩
  have h2 : single 1 1 * f ∈ O :=
    ⟨(Ring.laurentAdjoin w).mul_mem (Ring.single_mem_laurent w 1 1) hf, fun g hg m n => by rw [← hg m (n + 1)]; congr 1; ring⟩
  have res : ∀ u ∈ O, (u * (w : K⸨X⸩)).coeff (-1) = 0 := fun u hu => by simpa using hu.2 _ hres 0 0
  obtain ⟨a, ha⟩ := Int.eq_negSucc_of_lt_zero (not_le.1 (mt Ring.mem_reg.2 hpole))
  have gaps (n : ℕ) (hn : a * a < n) : ∃ u ∈ O, u.order = -n := by
    obtain ⟨i, j, rfl⟩ : ∃ i j, n = i * (a + 1) + j * a := by
      obtain rfl | a0 := a.eq_zero_or_pos
      · exact ⟨n, 0, by simp⟩
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt n a0).le.trans ((Nat.le_div_iff_mul_le a0).2 hn.le))
      exact ⟨n % a, j, by have := Nat.div_add_mod n a; rw [hj] at this; linarith⟩
    have x0 : (single 1 1 : K⸨X⸩) ≠ 0 := by simp
    refine ⟨_, mul_mem (pow_mem h1 i) (pow_mem h2 j), ?_⟩
    rw [order_mul (pow_ne_zero _ f0) (pow_ne_zero _ (mul_ne_zero x0 f0)), order_pow, order_pow, order_mul x0 f0,
      order_single one_ne_zero, ha, Int.negSucc_eq]
    push_cast [nsmul_eq_mul]
    ring
  refine ⟨O, fun c => ⟨Ring.single_mem_laurent w 0 c, fun g hg m n => ?_⟩, fun u hu => not_lt.1 fun hpos => ?_, ⟨_, gaps⟩,
    ⟨f, h1, f0, h2⟩, res, w, h, fun u hu => hu.1⟩
  · rw [mul_left_comm, coeff_single_zero_mul, hg, mul_zero]
  have u0 : u ^ (a * a) ≠ 0 := pow_ne_zero _ fun h => by simp [h] at hpos
  have hle : (a * a : ℕ) ≤ (u ^ (a * a) * (w : K⸨X⸩)).order := by
    have := Ring.mem_reg.1 (Ring.coe_mem_reg w)
    rw [order_mul u0 w0, order_pow, nsmul_eq_mul]
    nlinarith
  obtain ⟨v, hv, e⟩ := gaps ((u ^ (a * a) * (w : K⸨X⸩)).order + 1).toNat (by omega)
  have v0 : v ≠ 0 := fun h => by rw [h, order_zero] at e; omega
  have : (v * (u ^ (a * a) * (w : K⸨X⸩))).order = -1 := by rw [order_mul v0 (mul_ne_zero u0 w0)]; omega
  refine mul_ne_zero v0 (mul_ne_zero u0 w0) (coeff_order_eq_zero.1 ?_)
  rw [this, ← mul_assoc]
  exact res _ (mul_mem hv (pow_mem hu _))

end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.PolynomialNorm ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries Set Module
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] [CharZero K] {w : PowerSeries K} {O : Subring K⸨X⸩} (hO : IsCurve w O) {M : Subalgebra K (MvPowerSeries σ K)}

private def Comb (M : Subalgebra K (MvPowerSeries σ K)) (V : Set K⸨X⸩) (f : MvPowerSeries σ K⸨X⸩) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → M) (b : ι → K⸨X⸩), (∀ j, b j ∈ V) ∧ f = ∑ j, up (c j).1 * C (b j)

omit [CharZero K] in private theorem Comb.mul_C {V V' : Set K⸨X⸩} {f} (h : Comb M V f) {a : K⸨X⸩} (ha : ∀ v ∈ V, v * a ∈ V') : Comb M V' (f * C a) := by
  obtain ⟨ι, _, c, b, hb, rfl⟩ := h
  exact ⟨ι, ‹_›, c, (b · * a), fun j => ha _ (hb j), by simp [Finset.sum_mul, mul_assoc]⟩

omit [CharZero K] in private theorem up_C_mul_C (a : K) (b : K⸨X⸩) : up (C a : MvPowerSeries σ K) * C b = C (a • b) := by
  rw [up, map_C, ← map_mul, HahnSeries.C_mul_eq_smul]

omit [CharZero K] in private theorem exists_relation {ι : Type} [Fintype ι] (V : Submodule K K⸨X⸩) [FiniteDimensional K V] {v : ι → MvPowerSeries σ K⸨X⸩}
    (hv : ∀ i, Comb M V (v i)) (h : finrank K V < Fintype.card ι) : ∃ c : ι → M, c ≠ 0 ∧ ∑ i, up (c i).1 * v i = 0 := by
  let e := finBasis K V
  let T : (Fin (finrank K V) → M) →+ MvPowerSeries σ K⸨X⸩ :=
    .mk' (fun r => ∑ j, up (r j).1 * C (e j).1) (by simp [add_mul, Finset.sum_add_distrib])
  have hT (c : M) (r) : T (c • r) = up c.1 * T r := by simp [T, Finset.mul_sum, mul_assoc]
  have this (i : ι) : ∃ r, T r = v i := by
    obtain ⟨κ, _, c, b, hb, eq⟩ := hv i
    refine ⟨∑ j, c j • fun k => algebraMap K M (e.repr ⟨b j, hb j⟩ k), ?_⟩
    rw [eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    congr 1
    have := congrArg (fun v : V => (C v.1 : MvPowerSeries σ K⸨X⸩)) (e.sum_repr ⟨b j, hb j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, ← up_C_mul_C] at this
    exact this
  choose r hr using this
  obtain ⟨c, hc, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := M) (v := r)).1 fun li => h.not_ge (by simpa using li.fintype_card_le_finrank)
  exact ⟨c, fun h => hi (congrFun h i), by simpa only [map_sum, hT, hr, map_zero] using congrArg T hc⟩

private def IsCurve.poles (n : ℕ) : Submodule K K⸨X⸩ where
  carrier := {f | f ∈ O ∧ ∀ k ≤ -(n : ℤ), f.coeff k = 0}
  add_mem' a b := ⟨add_mem a.1 b.1, fun k hk => by simp [a.2 k hk, b.2 k hk]⟩
  zero_mem' := by simp
  smul_mem' c f h := ⟨by simpa [HahnSeries.single_zero_mul_eq_smul] using mul_mem (hO.const c) h.1, fun k hk => by simp [h.2 k hk]⟩

namespace IsCurve

omit [CharZero K] in private theorem mem_poles {n : ℕ} {f} (h : f ∈ O) (ho : -(n : ℤ) < f.order) : f ∈ hO.poles n :=
  ⟨h, fun _ hk => HahnSeries.coeff_eq_zero_of_lt_order (hk.trans_lt ho)⟩

omit [CharZero K] in private theorem poles_zero : hO.poles 0 = ⊥ := eq_bot_iff.2 fun f h => by simpa using h.2 _ (hO.order_le f h.1)

omit [CharZero K] in private theorem poles_succ (n : ℕ) : ∃ h, hO.poles (n + 1) ≤ hO.poles n ⊔ K ∙ h := by
  have key {f} (h : f ∈ hO.poles (n + 1)) (h0 : f.coeff (-n) = 0) : f ∈ hO.poles n :=
    ⟨h.1, fun k hk => hk.eq_or_lt.elim (· ▸ h0) fun _ => h.2 k (by omega)⟩
  by_cases! H : ∃ h ∈ hO.poles (n + 1), h.coeff (-n) ≠ 0
  · obtain ⟨h, hh, h0⟩ := H
    refine ⟨h, fun f hf => ?_⟩
    rw [← sub_add_cancel f ((f.coeff (-n) / h.coeff (-n)) • h)]
    exact Submodule.add_mem_sup (key (sub_mem hf (Submodule.smul_mem _ _ hh)) (by simp [h0])) (Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
  · exact ⟨0, fun f hf => Submodule.mem_sup_left (key hf (H f hf))⟩

private instance (n : ℕ) : FiniteDimensional K (hO.poles n) := by
  induction n with
  | zero => rw [hO.poles_zero]; infer_instance
  | succ n ih => obtain ⟨h, hh⟩ := hO.poles_succ n; exact Submodule.finiteDimensional_of_le hh

omit [CharZero K] in private theorem finrank_poles (N n : ℕ) : finrank K (hO.poles (N + n)) ≤ finrank K (hO.poles N) + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h, hh⟩ := hO.poles_succ (N + n)
    have : finrank K (K ∙ h) ≤ 1 := by simpa using finrank_span_le_card (R := K) {h}
    exact (Submodule.finrank_mono hh).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by omega))

private theorem exists_multiple {n : ℕ} {F} (hF : Comb M (hO.poles (n + 1)) F) (h0 : F ≠ 0) :
    ∃ (Q : (MvPowerSeries σ K)[X]) (H : _) (L : ℤ), Q ≠ 0 ∧ Q.natDegree ≤ n ∧ (∀ k, Q.coeff k ∈ M) ∧ Supp (Ici L) H ∧ ev Q = F * H := by
  obtain ⟨f, hf, f0, hx⟩ := hO.frac
  set a := (HahnSeries.single 1 1 * f) ^ n with ha
  have a0 : a ≠ 0 := by simp [a, f0]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, -(N : ℤ) < a.order := ⟨a.order.natAbs + 1, by omega⟩
  let e := finBasis K (hO.poles N)
  obtain ⟨c, c0, hc⟩ := exists_relation (M := M) (hO.poles (N + n))
    (v := Sum.elim (fun i : Fin (n + 1) => xp (-(i : ℕ)) * C a) fun j => F * C (e j).1) (by
      rintro (i | j)
      · refine ⟨Unit, inferInstance, 1, fun _ => HahnSeries.single (-(i : ℕ) : ℤ) 1 * a, fun _ => hO.mem_poles ?_ ?_, by simp [xp]⟩
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le i.is_le
          convert mul_mem (pow_mem hf i) (pow_mem hx j) using 1
          generalize (i : ℕ) = i at hj
          rw [ha, hj, pow_add, ← mul_assoc, mul_pow _ f i, ← mul_assoc]
          simp
        · rw [HahnSeries.order_mul (by simp) a0, HahnSeries.order_single one_ne_zero]; omega
      · refine hF.mul_C fun v hv => ⟨mul_mem hv.1 (e j).2.1, fun k hk => by_contra fun h => ?_⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := HahnSeries.support_mul_subset h
        have := mt (hv.2 x) hx
        have := mt ((e j).2.2 y) hy
        grind) (by have := hO.finrank_poles N n; simp; omega)
  let Q := ∑ i : Fin (n + 1), Polynomial.monomial i (c (.inl i)).1
  let H := ∑ j, up (c (.inr j)).1 * C (e j).1
  have eq : ev Q * C a + F * H = 0 := by
    simp only [← hc, Fintype.sum_sum_type, Q, H, map_sum, ev_monomial, Finset.sum_mul, Finset.mul_sum, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm F]
  have sH : Supp (Ici (-N : ℤ)) H := supp_sum _ fun j k hk => (e j).2.2 k (by grind)
  refine ⟨Q, -H * C a⁻¹, -N + a⁻¹.order, fun q0 => c0 (funext ?_), ?_, fun k => ?_, sH.neg.mul (supp_C _), ?_⟩
  · rintro (i | j)
    · simpa [Q, Polynomial.coeff_monomial, Fin.val_inj] using congrArg (·.coeff i) q0
    · have H0 : H = 0 := by simpa [q0, h0] using eq
      ext α
      refine Fintype.linearIndependent_iff.1 e.linearIndependent (fun j => coeff α (c (.inr j)).1) (Subtype.ext ?_) j
      simpa [H, coeff_up, HahnSeries.single_zero_mul_eq_smul] using congrArg (coeff α) H0
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans i.is_le
  · simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    exact sum_mem fun i _ => by split_ifs <;> simp
  · have : (C a : MvPowerSeries σ K⸨X⸩) * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ a0, map_one]
    linear_combination C a⁻¹ * eq - ev Q * this

private theorem coeff_mem (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) {P : (MvPowerSeries σ K)[X]} {v}
    (hF : Comb M (hO.poles (P.natDegree + 1)) (ev P * v)) (h0 : v ≠ 0) (hv : Supp (Ici 0) v) (h1 : constantCoeff (ev P) = 1) (hP : P.coeff 0 = 1) (k) :
    P.coeff k ∈ M := by
  obtain ⟨Q, H, L, q0, hd, hQ, sH, eq⟩ := hO.exists_multiple hF (mul_ne_zero (ne_zero_of_one h1) h0)
  rw [mul_assoc] at eq
  obtain ⟨D, hD⟩ := (hv.mul sH : Supp (Ici L) _).exists_ev (Supp.of_mul (supp_ev le_rfl).mono h1 (eq ▸ (supp_ev hd).mono))
  obtain rfl : Q = P * D := ev_injective (by rw [eq, map_mul, hD])
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul q0) (right_ne_zero_of_mul q0)] at hd
  obtain ⟨d, rfl⟩ := Polynomial.natDegree_eq_zero.1 (show D.natDegree = 0 by omega)
  exact hM d (by simpa [hP] using hQ 0) (by rintro rfl; simp at q0) _ (by simpa only [Polynomial.coeff_mul_C, mul_comm d] using hQ k)

end IsCurve
end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.DivisorMultiplication ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries Set Matrix
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] [CharZero K] {w : PowerSeries K} {O : Subring K⸨X⸩} {M : Subalgebra K (MvPowerSeries σ K)} {g : ℕ}
  {μ : Fin g → MvPowerSeries σ K} {f f' : MvPowerSeries σ K⸨X⸩}

private def pol (μ : Fin g → MvPowerSeries σ K) : (MvPowerSeries σ K)[X] := 1 - ∑ i : Fin g, Polynomial.monomial (i + 1) (μ i)

omit [CharZero K] in private theorem coeff_pol_zero : (pol μ).coeff 0 = 1 := by simp [pol, Polynomial.coeff_monomial]

omit [CharZero K] in private theorem coeff_pol_succ (i : Fin g) : (pol μ).coeff (i + 1) = -μ i := by simp [pol, Polynomial.coeff_monomial, Polynomial.coeff_one, Fin.val_inj]

omit [CharZero K] in private theorem natDegree_pol_le : (pol μ).natDegree ≤ g :=
  (Polynomial.natDegree_sub_le _ _).trans <| max_le (by simp) <|
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans i.2

omit [CharZero K] in private theorem natDegree_pol (h : ∀ i, μ i ≠ 0) : (pol μ).natDegree = g := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero natDegree_pol_le ?_
  obtain _ | g := g
  · simp [coeff_pol_zero]
  · exact (coeff_pol_succ (Fin.last g)).trans_ne (neg_ne_zero.2 (h _))

omit [CharZero K] in private theorem pol_ne_zero : pol μ ≠ 0 := fun h => by simpa [h] using coeff_pol_zero (μ := μ)

omit [CharZero K] in private theorem ev_pol : ev (pol μ) = 1 - ∑ i : Fin g, up (μ i) * xp (-(i + 1 : ℕ)) := by simp only [pol, map_sub, map_one, map_sum, ev_monomial]

omit [CharZero K] in private theorem co_ev_pol (i : Fin g) : co (-(i + 1 : ℕ)) (ev (pol μ)) = -μ i := by
  rw [co_ev, if_pos (by omega), Int.natAbs_neg, Int.natAbs_natCast, coeff_pol_succ]

omit [CharZero K] in private theorem constantCoeff_ev_pol (h : ∀ i, constantCoeff (μ i) = 0) : constantCoeff (ev (pol μ)) = 1 := by simp [ev_pol, constantCoeff_up, h]

omit [CharZero K] in private theorem Supp.exists_pol (h : Supp (Ico (-g : ℤ) 0) (f - 1)) (h1 : constantCoeff f = 1) :
    ∃ μ : Fin g → _, (∀ i, constantCoeff (μ i) = 0) ∧ ev (pol μ) = f := by
  refine ⟨fun i => -co (-(i + 1 : ℕ)) f, fun i => ?_, co_ext fun k => ?_⟩
  · rw [map_neg, constantCoeff_co, h1, HahnSeries.coeff_one, if_neg (by omega), neg_zero]
  by_cases hk : k ∈ Ico (-g : ℤ) 0
  · obtain ⟨i, rfl⟩ : ∃ i : Fin g, k = -(i + 1 : ℕ) := ⟨⟨k.natAbs - 1, by grind⟩, by grind⟩
    rw [co_ev_pol, neg_neg]
  · rw [sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h k hk)), co_one, co_ev]
    split_ifs with _ h0
    · simp [h0, coeff_pol_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (natDegree_pol_le.trans_lt (by grind))
    · omega
    · rfl

private theorem coeff_single_mul (hf : constantCoeff f = 1) (hf' : constantCoeff f' = 1) (i : σ) :
    coeff (.single i 1) (f * f') = coeff (.single i 1) f + coeff (.single i 1) f' := by
  have (f : MvPowerSeries σ K⸨X⸩) : coeff (.single i 1) f = constantCoeff (pderiv (R := K⸨X⸩) i f) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
  simp [this, hf, hf', add_comm]

private theorem coeff_single_pow (hf : constantCoeff f = 1) (i : σ) (m : ℕ) : coeff (.single i 1) (f ^ m) = m • coeff (.single i 1) f := by
  classical
  induction m with
  | zero => simp [coeff_one]
  | succ m ih => rw [pow_succ, coeff_single_mul (by simp [hf]) hf, ih, succ_nsmul]

omit [CharZero K] in private theorem exists_solve (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) {N : ℕ} (A : Matrix (Fin N) (Fin N) M) (b : Fin N → M)
    (h : (A.map (constantCoeff ·.1)).det ≠ 0) : ∃ c, A *ᵥ c = b := by
  have h0 : constantCoeff A.det.1 ≠ 0 := (RingHom.map_det (constantCoeff.comp M.val.toRingHom) A).trans_ne h
  have e := MvPowerSeries.mul_inv_cancel _ h0
  have : IsUnit A.det := .of_mul_eq_one ⟨A.det.1⁻¹, hM _ A.det.2 (left_ne_zero_of_mul_eq_one e) _ (e ▸ one_mem M)⟩ (Subtype.ext e)
  exact mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 this) b

private theorem IsCurve.exists_function (hO : IsCurve w O) (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M) (hg : ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n)
    {N : ℕ} (hf : Supp (Icc (-N : ℤ) 0) f) (h1 : constantCoeff f = 1) (e : f * f' = 1) (hc : ∀ h ∈ O, ∀ k, co k (C h * f') ∈ M)
    (hd : ∀ i, ∀ k < (-g : ℤ), (coeff (.single i 1) f).coeff k = 0) :
    ∃ G, Supp (Ici (-g : ℤ)) G ∧ constantCoeff G = 1 ∧ Comb M (hO.poles (N + g + 1)) (f * G) ∧ ∀ i, coeff (.single i 1) (f * G) = 0 := by
  classical
  choose h hh ho using fun j : Fin N => hg (g + 1 + j) (by omega)
  have h1' : constantCoeff f' = 1 := by simpa [h1] using congrArg constantCoeff e
  let A₀ : Matrix (Fin N) (Fin N) K := .of fun k j => (h j).coeff (-(g + 1 + k : ℕ))
  have det : A₀.det ≠ 0 := by
    rw [det_of_isUpperTriangular (M := A₀) fun k j (hj : j < k) => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    have : h j ≠ 0 := fun h0 => by have := ho j; simp only [h0, HahnSeries.order_zero] at this; omega
    simpa only [A₀, of_apply, ← ho, ne_eq, HahnSeries.coeff_order_eq_zero]
  obtain ⟨c, eq⟩ := exists_solve hM (.of fun k j => ⟨_, hc _ (hh j) (-(g + 1 + k : ℕ))⟩) (fun k => -⟨_, hc 1 (one_mem O) (-(g + 1 + k : ℕ))⟩) (by
    convert det; ext k j; simp [constantCoeff_co, h1', A₀])
  set H := ∑ j, up (c j).1 * C (h j) with hH
  have zero (α) (hα : ∀ k : Fin N, (coeff α H).coeff (-(g + 1 + k : ℕ)) = 0) : coeff α H = 0 := by
    have := congrFun (eq_zero_of_mulVec_eq_zero det (v := fun j => coeff α (c j).1) (funext fun k => by
      rw [Pi.zero_apply, ← hα k, ← coeff_co]; simp [H, A₀, mulVec, dotProduct, co_up_mul, co_C, mul_comm (coeff α _)]))
    simp_all only [Pi.zero_apply, map_sum, coeff_mul_C, coeff_up, map_zero, zero_mul, Finset.sum_const_zero]
  have low (j) (k : ℤ) (hk : k < -N - g) : (h j).coeff k = 0 := HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; omega)
  have mid (k : Fin N) : co (-(g + 1 + k : ℕ)) ((1 + H) * f') = 0 := by
    have := congrArg M.val (congrFun eq k)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_neg, of_apply, Subalgebra.val_apply, map_one, mul_comm _ (c _).1] at this
    simp only [H, add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, co_up_mul, this, add_neg_cancel]
  have fG : f * ((1 + H) * f') = 1 + H := by linear_combination (1 + H) * e
  have H0 : constantCoeff H = 0 := zero 0 fun k => by
    have := congrArg constantCoeff (mid k)
    rwa [constantCoeff_co, map_mul, h1', mul_one, map_add, map_one, HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega), zero_add] at this
  generalize (1 + H) * f' = G at mid fG
  have G1 : constantCoeff G = 1 := by simpa [h1, H0] using congrArg constantCoeff fG
  refine ⟨G, ?_, G1, ?_, fun i => ?_⟩
  · obtain ⟨G', hG⟩ := exists_part (-g) G
    have s1 : Supp (Ici (-g : ℤ)) G' := fun k hk => by rw [hG, if_neg (by grind)]
    have s2 : Supp (Iio (-N - g : ℤ)) (G - G') := fun k hk => by
      rw [map_sub, hG]
      split_ifs
      · exact sub_self _
      · obtain ⟨j, rfl⟩ : ∃ j : Fin N, k = -(g + 1 + j : ℕ) := ⟨⟨k.natAbs - 1 - g, by grind⟩, by grind⟩
        rw [mid, sub_self]
    have s3 : Supp (Ici (-N - g : ℤ)) (f * (G - G')) := by
      rw [mul_sub, fG]; exact (Supp.add supp_one (supp_sum _ fun j k hk => low j k (by grind))).sub (hf.mul s1)
    have s4 : Supp (Iio (-N - g : ℤ)) (f * (G - G')) := hf.mul s2
    have : f * (G - G') = 0 := co_ext fun k => if hk : k < -N - g then s3 k (by grind) else s4 k hk
    rwa [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (ne_zero_of_one h1))]
  · refine ⟨Option (Fin N), inferInstance, (·.elim 1 c), (·.elim 1 h), ?_, by simp [fG, H]⟩
    rintro (_ | j)
    · exact hO.mem_poles (one_mem O) (by simp only [Option.elim_none, HahnSeries.order_one]; omega)
    · exact ⟨hh j, fun k hk => low j k (by omega)⟩
  · have : coeff (.single i 1) (f * G) = coeff (.single i 1) H := by simp [fG, coeff_one]
    refine this.trans (zero _ fun k => ?_)
    rw [← this, coeff_single_mul h1 G1, HahnSeries.coeff_add, hd i _ (by omega), ← coeff_co, mid, map_zero, add_zero]

private def integral (w : PowerSeries K) (f : MvPowerSeries σ K⸨X⸩) : MvPowerSeries σ K := -co (-1) (C (w : K⸨X⸩) * Log f)

private theorem IsCurve.integral_eq_zero (hO : IsCurve w O) {n} (h : Comb M (hO.poles n) f) (h1 : constantCoeff f = 1) : integral w f = 0 := by
  obtain ⟨f', rfl⟩ : ∃ f', MvPowerSeries.map O.subtype f' = f := by
    refine ⟨fun α => ⟨coeff α f, ?_⟩, rfl⟩
    obtain ⟨ι, _, c, b, hb, rfl⟩ := h
    simp only [map_sum, coeff_mul_C, coeff_up]
    exact sum_mem fun j _ => mul_mem (hO.const _) (hb j).1
  refine neg_eq_zero.2 (MvPowerSeries.ext fun α => ?_)
  rw [coeff_co, coeff_C_mul, mul_comm]
  refine Log_vanish ((HahnSeries.coeff.addMonoidHom (-1)).comp (.mulRight (w : K⸨X⸩))) h1 α fun d _ => hO.res _ ?_
  rw [← map_one (MvPowerSeries.map O.subtype), ← map_sub, ← map_pow, coeff_map]
  exact Subtype.prop _

omit [CharZero K] in private theorem coeff_mem_of_mul {P Q : (MvPowerSeries σ K)[X]} (h0 : P.coeff 0 = 1) (hP : ∀ k, P.coeff k ∈ M) (h : ∀ k, (Q * P).coeff k ∈ M) (k) :
    Q.coeff k ∈ M := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  have := h k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * P.coeff j), Finset.sum_range_succ, Nat.sub_self, h0,
    mul_one] at this
  exact (add_mem_cancel_left (sum_mem fun i hi => mul_mem (ih i (by simpa using hi)) (hP _))).1 this

private theorem IsCurve.exists_expanding (hO : IsCurve w O) {M : Subalgebra K (MvPowerSeries (Fin g) K)} (hM : ∀ d ∈ M, d ≠ 0 → ∀ f, d * f ∈ M → f ∈ M)
    (hX : ∀ i, X i ∈ M) (hg : ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n) {m : ℕ} (hm : 0 < m) {f' : MvPowerSeries (Fin g) K⸨X⸩}
    (e : ev (pol X) ^ m * f' = 1) (hc : ∀ h ∈ O, ∀ k, co k (C h * f') ∈ M) :
    ∃ μ : Fin g → MvPowerSeries (Fin g) K, (∀ j, constantCoeff (μ j) = 0) ∧ (∀ i j, coeff (.single i 1) (μ j + m • X j) = 0) ∧ (∀ j, μ j ∈ M) ∧
      integral w (ev (pol μ)) = -(m • integral w (ev (pol X))) := by
  have f1 : constantCoeff (ev (pol (X : Fin g → MvPowerSeries (Fin g) K))) = 1 := constantCoeff_ev_pol (by simp)
  have fm : constantCoeff (ev (pol (X : Fin g → MvPowerSeries (Fin g) K)) ^ m) = 1 := by simp [f1]
  obtain ⟨G, sG, G1, hF, d1⟩ := hO.exists_function hM hg (N := m * g) (by rw [← map_pow]; exact supp_ev (Polynomial.natDegree_pow_le_of_le m natDegree_pol_le))
    fm e hc fun i k hk => by simp [-nsmul_eq_mul, coeff_single_pow f1, ← coeff_co, supp_ev (n := g) (natDegree_pol_le (μ := (X : Fin g → MvPowerSeries (Fin g) K))) k (by grind)]
  obtain ⟨E, v, rfl, E1, v1, sE, sv⟩ := sG.exists_factor G1
  obtain ⟨μ, μ0, rfl⟩ := sE.exists_pol E1
  have first (i j) : coeff (.single i 1) (μ j + m • X j) = 0 := by
    have := congrArg (·.coeff (-(j + 1 : ℕ))) (d1 i)
    simp only [coeff_single_mul fm G1, coeff_single_mul E1 v1, coeff_single_pow f1, HahnSeries.coeff_add, HahnSeries.coeff_smul, ← coeff_co, co_ev_pol,
      sv (-(j + 1 : ℕ)) (by grind), map_neg, map_zero, HahnSeries.coeff_zero] at this
    rw [map_add, map_nsmul]
    linear_combination -this
  refine ⟨μ, μ0, first, fun j => ?_, ?_⟩
  · have deg : (pol (X : Fin g → MvPowerSeries (Fin g) K) ^ m * pol μ).natDegree = m * g + g := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ pol_ne_zero) pol_ne_zero, Polynomial.natDegree_pow,
        natDegree_pol fun i h => by simpa using congrArg (coeff (.single i 1)) h,
        natDegree_pol fun i h => by have := first i i; rw [h, zero_add, map_nsmul] at this; simp [hm.ne'] at this]
    have mem := hO.coeff_mem hM (P := pol X ^ m * pol μ) (v := v) (by rwa [deg, map_mul, map_pow, mul_assoc]) (ne_zero_of_one v1) sv (by simp [f1, E1])
      (by simp only [← Polynomial.constantCoeff_apply, map_mul, map_pow]; simp [coeff_pol_zero])
    have hP (k) : (pol X).coeff k ∈ M := by
      simp only [pol, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact sub_mem (by split_ifs <;> simp) (sum_mem fun i _ => by split_ifs <;> simp [hX])
    have key (m : ℕ) : (∀ k, (pol X ^ m * pol μ).coeff k ∈ M) → ∀ k, (pol μ).coeff k ∈ M := by
      induction m with
      | zero => simp
      | succ m ih => exact fun h => ih (coeff_mem_of_mul coeff_pol_zero hP (by rwa [mul_right_comm, ← pow_succ]))
    simpa [coeff_pol_succ] using key m mem (j + 1)
  · have := hO.integral_eq_zero hF (by rw [map_mul, fm, G1, mul_one])
    have sw : Supp (σ := Fin g) (Ici 0) (C (w : K⸨X⸩)) := fun k hk => by rw [co_C, PowerSeries.coeff_coe, if_pos (by grind), map_zero]
    have z := (sw.mul ((sv.sub supp_one).log v1) : Supp (Ici 0) _) (-1) (by simp)
    simp only [integral, Log_mul fm G1, Log_mul E1 v1, Log_pow f1, mul_add, mul_smul_comm, map_add, map_nsmul, z] at this ⊢
    linear_combination this

end PCurvatureTheory.Abel
end

-- === PCurvature.AbelianIntegrals.GeneralDivisorWeights ===
section

namespace PCurvatureTheory.Abel
open MvPowerSeries
open scoped LaurentSeries
variable {K : Type} [Field K] [CharZero K] {g : ℕ}

private def wt (α : Fin g →₀ ℕ) : ℕ := ∑ i, α i * (i + 1)

private theorem wt_le (α : Fin g →₀ ℕ) : wt α ≤ g * α.degree := by
  rw [Finsupp.degree_eq_sum, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ i.2

private theorem wt_single (i : Fin g) (n : ℕ) : wt (.single i n) = n * (i + 1) := by simp [wt, Finsupp.single_apply]

private def tw : MvPowerSeries (Fin g) K →+* MvPowerSeries (Fin g) K⸨X⸩ := (rescale fun i : Fin g => HahnSeries.single (-(i + 1 : ℕ) : ℤ) 1).comp up

omit [CharZero K] in private theorem coeff_tw (b : MvPowerSeries (Fin g) K) (α) : coeff α (tw b) = HahnSeries.single (-wt α : ℤ) (coeff α b) := by
  have (s : Finset (Fin g)) : ∏ i ∈ s, HahnSeries.single (-(i + 1 : ℕ) : ℤ) (1 : K) ^ α i = HahnSeries.single (-(∑ i ∈ s, α i * (i + 1) : ℕ) : ℤ) 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => rw [Finset.prod_cons, ih, Finset.sum_cons, HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]; congr 2; push_cast; ring
  rw [tw, RingHom.comp_apply, coeff_rescale, Finsupp.prod_pow, this, coeff_up, HahnSeries.single_mul_single, add_zero, one_mul, wt]

omit [CharZero K] in private theorem coeff_co_tw (h : K⸨X⸩) (b : MvPowerSeries (Fin g) K) (k α) : coeff α (co k (C h * tw b)) = h.coeff (k + wt α) * coeff α b := by
  rw [coeff_co, coeff_C_mul, coeff_tw, HahnSeries.coeff_mul_single, sub_neg_eq_add]

omit [CharZero K] in private theorem ev_pol_X : ev (pol X) = tw (1 - ∑ i, X i : MvPowerSeries (Fin g) K) := by
  rw [ev_pol, map_sub, map_one, map_sum]
  congr 2 with i α : 2
  rw [coeff_tw, xp, coeff_mul_C, coeff_up, coeff_X]
  split_ifs with h <;> simp [h, wt_single]

section
variable {μ : Fin g → MvPowerSeries (Fin g) K} (h : ∀ j, constantCoeff (μ j) = 0)
include h

omit [CharZero K] in private theorem hasSubst_up : HasSubst fun j => up (μ j) := hasSubst_of_constantCoeff_zero (by simp [constantCoeff_up, h])

omit [CharZero K] in private theorem subst_co (k) (f : MvPowerSeries (Fin g) K⸨X⸩) : subst μ (co k f) = co k (subst (fun j => up (μ j)) f) := by
  ext e
  rw [coeff_co, coeff_subst (hasSubst_of_constantCoeff_zero h), coeff_subst (hasSubst_up h)]
  refine Eq.trans (finsum_congr fun d => ?_) (map_finsum (HahnSeries.coeff.addMonoidHom k) (coeff_subst_finite (hasSubst_up h) f e)).symm
  simp only [← map_pow, ← map_finsuppProd, coeff_up, smul_eq_mul, HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_mul_single_zero, coeff_co]

omit [CharZero K] in private theorem subst_ev_pol : subst (fun j => up (μ j)) (ev (pol (X : Fin g → MvPowerSeries (Fin g) K))) = ev (pol μ) := by
  have h2 := hasSubst_up h
  rw [ev_pol, ev_pol, ← coe_substAlgHom h2, map_sub, map_one, map_sum]
  simp only [map_mul, coe_substAlgHom, xp, subst_C, show ∀ i, up (X i : MvPowerSeries (Fin g) K) = X i from map_X _, subst_X h2]

private theorem subst_integral (w : PowerSeries K) :
    subst μ (integral w (ev (pol (X : Fin g → MvPowerSeries (Fin g) K)))) = integral w (ev (pol μ)) := by
  have h2 := hasSubst_up h
  rw [integral, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h), map_neg, coe_substAlgHom, subst_co h, subst_mul h2, subst_C,
    subst_Log h2 (constantCoeff_ev_pol (by simp)), integral, subst_ev_pol h]

end

variable (K g) in
private def geom : MvPowerSeries (Fin g) K := (1 - ∑ i, X i)⁻¹

private theorem mul_geom : (1 - ∑ i, X i) * geom K g = 1 := MvPowerSeries.mul_inv_cancel _ (by simp)

variable (K g) in
private def newton : MvPowerSeries (Fin g) K := ∑ i : Fin g, (i + 1 : ℕ) • (X i * geom K g)

omit [CharZero K] in private theorem coeff_X_mul (i : Fin g) (f : MvPowerSeries (Fin g) K) (α) : coeff α (X i * f) = if α i = 0 then 0 else coeff (α - .single i 1) f := by
  simp [X_def, coeff_monomial_mul, Nat.one_le_iff_ne_zero]

private theorem coeff_integral (u : PowerSeries K) (α : Fin g →₀ ℕ) :
    coeff α (integral (PowerSeries.derivative (R := _) u) (ev (pol X))) = PowerSeries.coeff (wt α) u * coeff α (newton K g) := by
  have f1 : constantCoeff (1 - ∑ i, X i : MvPowerSeries (Fin g) K) = 1 := by simp
  have hl : Log (tw (1 - ∑ i, X i : MvPowerSeries (Fin g) K)) = tw (Log (1 - ∑ i, X i)) := by
    simp only [tw, RingHom.comp_apply, rescale_eq_subst]
    rw [← subst_Log (.smul_X _) (by rw [constantCoeff_up, f1]; rfl), up, map_Log _ f1]
  have hd (i : Fin g) : geom K g = -pderiv (R := K) i (Log (1 - ∑ i, X i)) := mul_left_cancel₀ (ne_zero_of_one f1) <| by
    rw [mul_geom, mul_neg, mul_pderiv_Log f1]; simp [pderiv_X]
  rw [integral, ev_pol_X, hl, map_neg, coeff_co_tw]
  generalize Log (1 - ∑ i, X i : MvPowerSeries (Fin g) K) = l at hd
  have euler (i) : coeff α (X i * geom K g) = -(α i * coeff α l) := by
    rw [coeff_X_mul]
    split_ifs with h
    · simp [h]
    · rw [hd i, map_neg, coeff_pderiv, tsub_add_cancel_of_le (by simpa [Nat.one_le_iff_ne_zero])]
      simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h), mul_comm]
  have : coeff α (newton K g) = -(wt α * coeff α l) := by
    simp only [newton, map_sum, map_nsmul, euler, wt, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul]; push_cast; ring
  rw [this]
  obtain _ | n := wt α
  · simp [PowerSeries.coeff_coe]
  · rw [show (-1 + (n + 1 : ℕ) : ℤ) = n by omega, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]; push_cast; ring

private theorem isIntegral_newton (α) : IsIntegral ℤ (coeff α (newton K g)) := by
  obtain ⟨b, hb⟩ := (isUnit_iff_constantCoeff.2 (by simp) : IsUnit (1 - ∑ i, X i : MvPowerSeries (Fin g) ℤ)).exists_left_inv
  have h : geom K g = map (algebraMap ℤ K) b :=
    (MvPowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (by simpa using congrArg (map (algebraMap ℤ K)) hb)
  have : newton K g = map (algebraMap ℤ K) (∑ i : Fin g, (i + 1 : ℕ) • (X i * b)) := by simp [newton, h]
  rw [this, coeff_map]
  exact isIntegral_algebraMap

private theorem coeff_newton_single (n : ℕ) : coeff (.single 0 n) (newton K (g + 1)) = if n = 0 then 0 else 1 := by
  have step (n : ℕ) : coeff (.single 0 n) (geom K (g + 1)) = 1 := by
    induction n with
    | zero => simp [geom]
    | succ n ih =>
      have := congrArg (coeff (.single 0 (n + 1))) (mul_geom (K := K) (g := g + 1))
      rw [sub_mul, Finset.sum_mul] at this
      simpa [coeff_X_mul, Fin.sum_univ_succ, coeff_one, ih, sub_eq_zero] using this
  simp only [newton, map_sum, map_nsmul, coeff_X_mul, Fin.sum_univ_succ, map_add, ← Finsupp.single_tsub, step]
  simp

end PCurvatureTheory.Abel
end

-- === PCurvature.EquivalentForms.Eisenstein ===
section

namespace PCurvatureTheory
open NumberField Finset
open scoped PowerSeries Polynomial

open Polynomial in
private theorem exists_simple_root {R B : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing B] [Algebra R B]
    (hi : Function.Injective (algebraMap R B)) {y : B} (h : IsAlgebraic R y) : ∃ P : R[X], aeval y P = 0 ∧ aeval y P.derivative ≠ 0 := by
  obtain ⟨P, h0, hP⟩ := h
  induction P using (degree_lt_wf (R := R)).induction with | _ P ih
  by_cases h : aeval y P.derivative = 0
  · refine ih _ (degree_derivative_lt h0) (fun e => h0 ?_) h
    rw [eq_C_of_derivative_eq_zero e] at hP ⊢
    simpa [map_eq_zero_iff _ hi] using hP
  · exact ⟨P, hP, h⟩

open PowerSeries
variable {K : Type*} [Field K] [NumberField K] {y : K⟦X⟧}

private theorem Eisenstein.exists_tail (h : IsAlgebraic K[X] y) : ∃ w : K⟦X⟧, y ∈ Algebra.adjoin K {X, w} ∧ ∃ g ∈ Algebra.adjoin K {X, w}, w = X * g := by
  have ha (f : K[X]) : algebraMap K[X] K⟦X⟧ f = f := by simp [algebraMap_apply']
  have cut {n : ℕ} {f : K[X]} (h : X ^ n ∣ (f : K⟦X⟧)) : ∃ g : K[X], (f : K⟦X⟧) = X ^ n * (g : K⟦X⟧) := by
    obtain ⟨g, rfl⟩ : Polynomial.X ^ n ∣ f := by simpa [X_pow_dvd_iff, Polynomial.X_pow_dvd_iff] using h
    exact ⟨g, by simp⟩
  obtain ⟨P, h0, h1⟩ := exists_simple_root (fun f g => by simp [ha]) h
  obtain ⟨e, c, U, hc, hU⟩ : ∃ (e : ℕ) (c : K) (U : K⟦X⟧), c ≠ 0 ∧ P.derivative.aeval y = X ^ e * (X * U + C c) :=
    ⟨_, _, _, constantCoeff_divXPowOrder_eq_zero_iff.not.2 h1, X_pow_order_mul_divXPowOrder.symm.trans (congrArg _ (eq_X_mul_shift_add_const _))⟩
  obtain ⟨z, t, rfl⟩ : ∃ (z : K⟦X⟧) (t : K[X]), y = X ^ (e + 2) * z + (t : K⟦X⟧) := ⟨_, _, eq_X_pow_mul_shift_add_trunc _ y⟩
  let B := Algebra.adjoin K {X, X * z}
  have hX : X ∈ B := Algebra.subset_adjoin (by simp)
  have hw : X * z ∈ B := Algebra.subset_adjoin (by simp)
  have hf (f : K[X]) : (f : K⟦X⟧) ∈ B := by
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (B.algebraMap_mem _) (pow_mem hX _)
  have hz : X ^ (e + 2) * z ∈ B := by rw [pow_succ, mul_assoc]; exact mul_mem (pow_mem hX _) hw
  have taylor (Q : K[X][X]) : ∃ k ∈ B, Q.aeval (X ^ (e + 2) * z + (t : K⟦X⟧)) =
      ((Q.eval t : K[X]) : K⟦X⟧) + ((Q.derivative.eval t : K[X]) : K⟦X⟧) * (X ^ (e + 2) * z) + k * (X ^ (e + 2) * z) ^ 2 := by
    obtain ⟨k, hk⟩ := (Q.map Polynomial.C).exists_mul_sq_add_linear_part_eq_eval_add (.C t) .X
    refine ⟨k.aeval (X ^ (e + 2) * z), ?_, ?_⟩
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun i _ => mul_mem (ha _ ▸ hf _) (pow_mem hz _)
    · simp only [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hk
      have := congr(Polynomial.aeval (X ^ (e + 2) * z) $hk).trans (Polynomial.aeval_comp _)
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ha] at this
      rw [add_comm, ← this]
      ring
  obtain ⟨k, hk, e0⟩ := taylor P
  obtain ⟨l, -, e1⟩ := taylor P.derivative
  obtain ⟨v, hv⟩ := @cut (e + 1) (P.derivative.eval t - .C c * .X ^ e)
    ⟨U - ((P.derivative.derivative.eval t : K[X]) : K⟦X⟧) * X * z - l * X ^ (e + 3) * z ^ 2, by push_cast; linear_combination hU - e1⟩
  push_cast at hv
  obtain ⟨p, hp⟩ := @cut (2 * e + 2) (P.eval t)
    ⟨-(C c + X * (v : K⟦X⟧)) * z - k * (X * z) ^ 2, by linear_combination h0 - e0 - X ^ (e + 2) * z * hv⟩
  refine ⟨X * z, add_mem hz (hf t), z, ?_, rfl⟩
  have : c • z = -((p : K⟦X⟧) + (v : K⟦X⟧) * (X * z) + k * (X * z) ^ 2) := by
    rw [smul_eq_C_mul]
    exact X_pow_mul_cancel (k := 2 * e + 2) (by linear_combination h0 - e0 - X ^ (e + 2) * z * hv - hp)
  have : c • z ∈ B := this ▸ neg_mem (add_mem (add_mem (hf p) (mul_mem (hf v) hw)) (mul_mem hk (pow_mem hw 2)))
  simpa [hc] using B.smul_mem this c⁻¹

private theorem eisenstein (h : IsAlgebraic K[X] y) : ∃ M : ℕ, 0 < M ∧ ∀ n, IsIntegral ℤ ((M : K) ^ (n + 1) * PowerSeries.coeff n y) := by
  obtain ⟨w, hy, g, hg, e⟩ := Eisenstein.exists_tail h
  have nat (n : ℕ) : IsIntegral ℤ (n : K) := natCast_mem (integralClosure ℤ K) n
  have key {f} (hf : f ∈ Algebra.adjoin K {X, w}) : ∃ D : ℕ, 0 < D ∧ ∀ M n : ℕ,
      (∀ k ≤ n, IsIntegral ℤ ((M : K) ^ k * coeff k w)) → IsIntegral ℤ (D * (M : K) ^ n * coeff n f) := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      refine ⟨1, one_pos, fun M n h => ?_⟩
      obtain rfl | rfl := hf
      · by_cases h : n = 1 <;> simp [coeff_X, h, nat, isIntegral_zero]
      · simpa using h n le_rfl
    | algebraMap c =>
      obtain ⟨D, hD, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ c)).exists_integral_multiple
      refine ⟨D.natAbs, by simpa, fun M n _ => ?_⟩
      obtain ⟨D, rfl | rfl⟩ := D.eq_nat_or_neg <;> cases n <;> first | simpa using h | simp [isIntegral_zero]
    | add f g _ _ hf hg =>
      obtain ⟨⟨D, hD, hf⟩, E, hE, hg⟩ := hf, hg
      refine ⟨D * E, by positivity, fun M n h => ?_⟩
      have heq : (E : K) * ((D : K) * (M : K) ^ n * coeff n f) + (D : K) * ((E : K) * (M : K) ^ n * coeff n g) =
          ((D * E : ℕ) : K) * (M : K) ^ n * coeff n (f + g) := by
        simp only [map_add, Nat.cast_mul]; ring
      rw [← heq]
      exact ((nat E).mul (hf M n h)).add ((nat D).mul (hg M n h))
    | mul f g _ _ hf hg =>
      obtain ⟨⟨D, hD, hf⟩, E, hE, hg⟩ := hf, hg
      refine ⟨D * E, by positivity, fun M n h => ?_⟩
      rw [coeff_mul, mul_sum]
      refine .sum _ fun i hi => ?_
      obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
      have heq : ((D : K) * (M : K) ^ i.1 * coeff i.1 f) * ((E : K) * (M : K) ^ i.2 * coeff i.2 g) =
          ((D * E : ℕ) : K) * (M : K) ^ (i.1 + i.2) * (coeff i.1 f * coeff i.2 g) := by
        push_cast; ring
      rw [← heq]
      exact (hf M i.1 fun k hk => h k (by omega)).mul (hg M i.2 fun k hk => h k (by omega))
  obtain ⟨⟨D, hD, hg⟩, E, hE, hy⟩ := key hg, key hy
  have hw (n : ℕ) : IsIntegral ℤ (((D * E : ℕ) : K) ^ n * coeff n w) := by
    induction n using Nat.case_strong_induction_on with
    | hz => simp [e, isIntegral_zero]
    | hi n ih =>
      have heq : (E : K) * ((D : K) * ((D * E : ℕ) : K) ^ n * coeff n g) =
          ((D * E : ℕ) : K) ^ (n + 1) * coeff (n + 1) w := by
        rw [e, coeff_succ_X_mul]; push_cast; ring
      rw [← heq]
      exact (nat E).mul (hg _ n ih)
  refine ⟨D * E, by positivity, fun n => ?_⟩
  have heq : (D : K) * ((E : K) * ((D * E : ℕ) : K) ^ n * coeff n y) =
      ((D * E : ℕ) : K) ^ (n + 1) * coeff n y := by
    push_cast; ring
  rw [← heq]
  exact (nat D).mul (hy _ n fun k _ => hw k)

private theorem eisenstein_house (h : IsAlgebraic K[X] y) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, house (PowerSeries.coeff n y) ≤ C ^ (n + 1) := by
  obtain ⟨w, hy, g, hg, e⟩ := Eisenstein.exists_tail h
  let N (r : NNReal) (n : ℕ) (f : K⟦X⟧) : NNReal := ∑ k ∈ range n, ‖canonicalEmbedding K (coeff k f)‖₊ * r ^ k
  have mono (j : ℕ) (c : K) {r} (hr : r ≤ 1) (n) : N r n (monomial j c) ≤ ‖canonicalEmbedding K c‖₊ :=
    (sum_le_sum_of_ne_zero (t := {j}) fun k _ => by contrapose!; simp +contextual [coeff_monomial]).trans
      (by simpa using mul_le_of_le_one_right' (pow_le_one' hr j))
  have key {f} (hf : f ∈ Algebra.adjoin K {X, w}) : ∃ D, ∀ r ≤ 1, ∀ n, N r n w ≤ 1 → N r n f ≤ D := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain rfl | rfl := hf
      exacts [⟨_, fun r hr n _ => mono 1 1 hr n⟩, ⟨1, fun _ _ _ h => h⟩]
    | algebraMap c => exact ⟨_, fun r hr n _ => by simpa using mono 0 c hr n⟩
    | add f g _ _ hf hg =>
      obtain ⟨⟨D, hf⟩, E, hg⟩ := hf, hg
      refine ⟨D + E, fun r hr n h => le_trans ?_ (add_le_add (hf r hr n h) (hg r hr n h))⟩
      simp only [N, ← sum_add_distrib, map_add, ← add_mul]
      gcongr
      exact nnnorm_add_le _ _
    | mul f g _ _ hf hg =>
      obtain ⟨⟨D, hf⟩, E, hg⟩ := hf, hg
      refine ⟨D * E, fun r hr n h => le_trans ?_ (mul_le_mul' (hf r hr n h) (hg r hr n h))⟩
      simp only [N, sum_mul_sum]
      refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum_of_subset (range_subset_range.2 (n.sub_le i)))
      rw [← sum_range_diag_flip]
      refine sum_le_sum fun k _ => ?_
      grw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, nnnorm_sum_le, sum_mul]
      refine sum_le_sum fun i hi => ?_
      grw [map_mul, nnnorm_mul_le, mul_mul_mul_comm, pow_mul_pow_sub _ (mem_range_succ_iff.1 hi)]
  obtain ⟨⟨D, hg⟩, E, hy⟩ := key hg, key hy
  obtain ⟨c, h1, hD, hE⟩ : ∃ c, 1 ≤ c ∧ D ≤ c ∧ E ≤ c := ⟨1 ⊔ D ⊔ E, by simp⟩
  have h0 : 0 < c := one_pos.trans_le h1
  have hr := inv_le_one_of_one_le₀ h1
  have hw (n : ℕ) : N c⁻¹ n w ≤ 1 := by
    induction n with
    | zero => simp [N]
    | succ n ih =>
      refine le_trans ?_ (mul_inv_le_one_of_le₀ ((hg _ hr n ih).trans hD) h0.le)
      simp [N, sum_range_succ', e, sum_mul, pow_succ, mul_assoc]
  refine ⟨c, h1, fun n => ?_⟩
  have := ((single_le_sum_of_canonicallyOrdered (self_mem_range_succ n)).trans (hy _ hr _ (hw (n + 1)))).trans hE
  rwa [inv_pow, mul_inv_le_iff₀ (by positivity), ← pow_succ'] at this

end PCurvatureTheory
end

-- === PCurvature.AbelianIntegrals.Main ===
section

namespace PCurvatureTheory
open MvPowerSeries NumberField NNReal
open scoped LaurentSeries PowerSeries Polynomial
variable {K : Type} [Field K] [NumberField K]

namespace Abel

private theorem mem_conv_of_weights {g : ℕ} {r ρ : ℝ≥0} (h1 : ρ ≤ 1) {b f : MvPowerSeries (Fin g) K} (hb : b ∈ conv r) {v : ℕ → K} {A : ℝ}
    (hv : ∀ n, house (v n) * (ρ : ℝ) ^ n ≤ A) (h : ∀ α, coeff α f = v (wt α) * coeff α b) : f ∈ conv (ρ ^ g * r) := by
  refine Summable.of_nonneg_of_le (fun α => mul_nonneg (house_nonneg _) (by positivity)) (fun α => ?_) (Summable.mul_left A hb)
  have := house_nonneg (v (wt α))
  have := house_nonneg (coeff α b)
  calc _ ≤ house (v (wt α)) * house (coeff α b) * ((ρ : ℝ) ^ wt α * (r : ℝ) ^ α.degree) := by
        rw [h, NNReal.coe_mul, mul_pow, NNReal.coe_pow, ← pow_mul]
        gcongr ?_ * (?_ * _)
        exacts [house_mul_le _ _, pow_le_pow_of_le_one ρ.2 h1 (wt_le α)]
    _ ≤ _ := by rw [mul_mul_mul_comm]; gcongr; exact hv _

private theorem exists_house_coe_le {ρ : ℝ≥0} (h0 : 0 < ρ) {y : K⟦X⟧} (h : y ∈ conv ρ) (k : ℤ) :
    ∃ A, ∀ n : ℕ, house ((y : K⸨X⸩).coeff (k + n)) * (ρ : ℝ) ^ n ≤ A := by
  obtain ⟨A, hA⟩ := exists_house_le h
  refine ⟨max 0 (A / (ρ : ℝ) ^ k), fun n => ?_⟩
  obtain hk | hk := lt_or_ge (k + n) 0
  · simp [PowerSeries.coeff_coe, hk, house]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).2 ?_)
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by positivity), add_comm (n : ℤ), hj, LaurentSeries.coeff_coe_powerSeries, zpow_natCast]
  have := hA (.single () j)
  rwa [Finsupp.degree_single] at this

private theorem exists_conv_of_isAlgebraic {y : K⟦X⟧} (h : IsAlgebraic K[X] y) : ∃ r > 0, y ∈ conv r := by
  obtain ⟨C, -, hC⟩ := eisenstein_house h
  refine exists_mem_conv (C := C) fun α => ?_
  rw [Finsupp.unique_single α, Finsupp.degree_single]
  exact hC _

omit [NumberField K] in private theorem two_le_order {σ : Type} {f : MvPowerSeries σ K} (h0 : constantCoeff f = 0) (h1 : ∀ i, coeff (.single i 1) f = 0) : 2 ≤ f.order := by
  refine nat_le_order (n := 2) fun α hα => ?_
  obtain h | h : α.degree = 0 ∨ α.degree = 1 := by omega
  · rwa [(Finsupp.degree_eq_zero_iff α).1 h]
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff α).1 h
    exact h1 i

end Abel

open Abel in
private theorem AlmostIntegral.isAlgebraic {u : K⟦X⟧} (h : AlmostIntegral u) (hd : IsAlgebraic K[X] (PowerSeries.derivative (R := _) u)) : IsAlgebraic K[X] u := by
  obtain ⟨O, hO⟩ := exists_isCurve hd
  obtain ⟨g, hg⟩ := hO.gaps
  obtain ⟨η, hη, fin⟩ := hO.finite
  obtain ⟨ρ, ρ0, ρ1, cη, cw⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ η ∈ conv ρ ∧ PowerSeries.derivative (R := _) u ∈ conv ρ := by
    obtain ⟨a, a0, ha⟩ := exists_conv_of_isAlgebraic hη
    obtain ⟨b, b0, hb⟩ := exists_conv_of_isAlgebraic hd
    exact ⟨min 1 (min a b), by positivity, by simp, conv_anti (by simp) ha, conv_anti (by simp) hb⟩
  obtain ⟨r, r0, (hr : geom K (g + 1) ∈ _)⟩ := exists_inv_mem_conv (K := K) (σ := Fin (g + 1))
  obtain ⟨M, M0, hM⟩ := h
  obtain ⟨T, hT⟩ := exists_thin_le
  have hc : integral (PowerSeries.derivative (R := _) u) (ev (pol X)) ∈ conv (σ := Fin (g + 1)) (ρ ^ (g + 1) * r) := by
    obtain ⟨A, hA⟩ := exists_house_coe_le ρ0 cw (-1)
    refine mem_conv_of_weights ρ1 (b := newton K _) (sum_mem fun i _ => nsmul_mem (mul_mem (X_mem_conv i) hr) _) (v := (PowerSeries.coeff · u))
      (A := max (house (PowerSeries.coeff 0 u)) A) ?_ (coeff_integral u)
    rintro (_ | n)
    · simp
    refine le_max_of_le_right (le_trans ?_ (hA (n + 1)))
    rw [show (-1 + (n + 1 : ℕ) : ℤ) = n by omega, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative, mul_comm _ (n + 1 : K), ← Nat.cast_succ,
      house_nat_mul]
    gcongr
    exact le_mul_of_one_le_left (house_nonneg _) (by simp)
  have key := isAlgebraic_axis (i := 0) <| isAlgebraic_of_expanding (by positivity) hc (D := fun n => M ^ ((g + 2) * n) * thin ((g + 1) * n))
    (C := M ^ (g + 2) * T ^ (g + 1)) (fun n => ⟨mul_pos (by positivity) (thin_pos _), by rw [mul_pow, ← pow_mul, ← pow_mul]; gcongr; exact hT _⟩)
    (fun m n => by rw [mul_mul_mul_comm, mul_add, mul_add, pow_add]; exact mul_dvd_mul_left _ (thin_mul_dvd _ _))
    (fun α => by
      rw [coeff_integral, ← mul_assoc]
      obtain rfl | h0 := eq_or_ne α 0
      · simp [newton, isIntegral_zero]
      have := mt (Finsupp.degree_eq_zero_iff α).1 h0
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (wt_le α)
      obtain ⟨c, hc⟩ : M ^ (wt α + 1) * thin (wt α) ∣ M ^ ((g + 2) * α.degree) * thin ((g + 1) * α.degree) :=
        mul_dvd_mul (pow_dvd_pow _ (by grind)) (hj ▸ dvd_of_mul_right_dvd (thin_mul_dvd _ _))
      rw [hc, mul_comm _ c, Nat.cast_mul, mul_assoc (c : K)]
      exact ((isIntegral_natCast c).mul (hM _)).mul (isIntegral_newton α))
    fun m hm => by
      obtain ⟨μ, h0, h1, mem, eq⟩ := hO.exists_expanding (g := g + 1) (M := mero (ρ ^ (g + 1) * r)) (fun _ a b _ => mem_mero_of_mul a b)
        (fun i => conv_le_mero (X_mem_conv i)) (fun n hn => hg n (by omega)) hm (f' := tw (geom K _ ^ m))
        (by rw [ev_pol_X, ← map_pow, ← map_mul, ← mul_pow, mul_geom, one_pow, map_one]) fun f hf k => by
          obtain ⟨n, y, hy, rfl⟩ := fin f hf
          obtain ⟨A, hA⟩ := exists_house_coe_le ρ0 (Algebra.adjoin_le (S := conv ρ) (Set.pair_subset (X_mem_conv ()) cη) hy) (k - n)
          exact conv_le_mero (mem_conv_of_weights ρ1 (pow_mem hr m) hA fun α => by
            rw [coeff_co_tw, HahnSeries.coeff_single_mul, one_mul, add_sub_right_comm])
      exact ⟨μ, fun j => two_le_order (by simp [h0]) (h1 · j), mem, by rw [subst_integral h0, eq]; exact neg_mem (nsmul_mem (conv_le_mero hc) m)⟩
  have hu_eq : (PowerSeries.mk fun n => coeff (Finsupp.single (0 : Fin (g + 1)) n)
      (integral (PowerSeries.derivative (R := K) u) (ev (pol X)))) +
      algebraMap K[X] K⟦X⟧ (Polynomial.C (PowerSeries.coeff 0 u)) = u := by
    ext n
    simp only [map_add, PowerSeries.coeff_mk, coeff_integral, wt_single, coeff_newton_single]
    obtain _ | n := n <;> simp [PowerSeries.algebraMap_apply']
  rw [← hu_eq]
  exact key.add (isAlgebraic_algebraMap (Polynomial.C (PowerSeries.coeff 0 u)))

end PCurvatureTheory
end

-- === PCurvature.ReductionToIrreducible.StableProjector ===
section


namespace PCurvatureTheory.Reduce
open Polynomial Matrix
open scoped PowerSeries

variable {ι κ μ : Type*}

private theorem leibniz {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Fintype κ] (D : Derivation R B B) (M : Matrix ι κ B)
    (N : Matrix κ μ B) : (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]

private theorem derivative_mul {R : Type*} [CommRing R] [Fintype κ] (M : Matrix ι κ R[X]) (N : Matrix κ μ R[X]) :
    (M * N).map derivative = M.map derivative * N + M * N.map derivative := leibniz derivative' M N

private def Over {B : Type*} [Ring B] (R : Subring B) (M : Matrix ι κ B) : Prop := ∀ i j, M i j ∈ R

private theorem Over.mul {B : Type*} [Ring B] {R : Subring B} [Fintype κ] {M : Matrix ι κ B} {N : Matrix κ μ B} (hM : Over R M) (hN : Over R N) :
    Over R (M * N) := fun i j => R.sum_mem fun k _ => mul_mem (hM i k) (hN k j)

private theorem Over.add {B : Type*} [Ring B] {R : Subring B} {M N : Matrix ι κ B} (hM : Over R M) (hN : Over R N) : Over R (M + N) :=
  fun i j => R.add_mem (hM i j) (hN i j)

variable {K : Type} [Field K]

private instance instFaithfulSMulPolynomialPowerSeries : FaithfulSMul K[X] K⟦X⟧ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun f g => by simp [algebraMap_eq]

variable (K) in
private def alg : Subring K⟦X⟧ := (Subalgebra.algebraicClosure K[X] K⟦X⟧).toSubring

private theorem Over.of_smul {M : Matrix ι κ K⟦X⟧} {d : K⟦X⟧} (h : Over (alg K) (d • M)) (h0 : d ≠ 0) (hd : d ∈ alg K) : Over (alg K) M :=
  fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h0) hd (h i j)

private theorem coe_mem_alg (f : K[X]) : (f : K⟦X⟧) ∈ alg K := algebraMap_eq f ▸ isAlgebraic_algebraMap f

private def ser (M : Matrix ι κ K[X]) : Matrix ι κ K⟦X⟧ := M.map fun a : K[X] => (a : K⟦X⟧)

private theorem ser_alg (M : Matrix ι κ K[X]) : Over (alg K) (ser M) := fun _ _ => coe_mem_alg _

private theorem ser_mul [Fintype κ] (M : Matrix ι κ K[X]) (N : Matrix κ μ K[X]) : ser (M * N) = ser M * ser N :=
  Matrix.map_mul (f := coeToPowerSeries.ringHom)

private theorem ser_sub (M N : Matrix ι κ K[X]) : ser (M - N) = ser M - ser N := Matrix.ext fun _ _ => coe_sub _ _

private theorem ser_one [DecidableEq ι] : ser (1 : Matrix ι ι K[X]) = 1 := Matrix.map_one _ coe_zero Polynomial.coe_one

private theorem constantCoeff_ser (M : Matrix ι κ K[X]) : (ser M).map PowerSeries.constantCoeff = M.map constantCoeff := by
  ext; simp [ser]

variable [Fintype ι] [DecidableEq ι]

private theorem exists_factor {P : Matrix ι ι K[X]} (hP : P * P = P) (h1 : P ≠ 1) :
    ∃ m < Fintype.card ι, ∃ (G : Matrix ι (Fin m) K[X]) (H : Matrix (Fin m) ι K[X]), G * H = P ∧ H * G = 1 := by
  let e := Pi.basisFun K[X] ι
  let f := Matrix.toLin e e P
  obtain ⟨m, b⟩ := (LinearMap.range f).basisOfPid e
  let G := LinearMap.toMatrix b e (LinearMap.range f).subtype
  let H := LinearMap.toMatrix e b f.rangeRestrict
  have h : G * H = P := by rw [← LinearMap.toMatrix_comp]; exact LinearMap.toMatrix_toLin e e P
  have h' : H * G = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, v, rfl⟩
    exact Subtype.ext (show f (f v) = f v by rw [← Matrix.toLin_mul_apply, hP])
  refine ⟨m, lt_of_le_of_ne ?_ fun hm => h1 ?_, G, H, h, h'⟩
  · simpa using e.card_le_card_of_submodule _ b
  · rw [← h, ← mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simpa using hm)), h']

variable [NumberField K] (S : Sys K ι)

private theorem derivative_ser_mul (H : Matrix κ ι K[X]) :
    (S.q : K⟦X⟧) • (ser H * S.fund).map (PowerSeries.derivative (R := K)) = ser (S.q • H.map derivative + H * S.A) * S.fund := by
  have : ser (S.q • H.map derivative + H * S.A) = (S.q : K⟦X⟧) • (ser H).map (PowerSeries.derivative (R := K)) + ser (H * S.A) :=
    Matrix.ext fun i j => by simp [ser, PowerSeries.derivative_coe]
  rw [this, leibniz, smul_add, ← Matrix.mul_smul (ser H), S.solves_fund, Matrix.add_mul, Matrix.smul_mul, ser_mul, Matrix.mul_assoc]
  rfl

private def nabla (P : Matrix ι ι K[X]) : Matrix ι ι K[X] := S.q • P.map derivative + P * S.A - S.A * P

variable {S} (ih : ∀ m < Fintype.card ι, ∀ T : Sys K (Fin m), T.Flat → T.Algebraic) (hS : S.Flat) {P : Matrix ι ι K[X]}
include ih hS

private theorem quotient_alg (hP : P * P = P) (h1 : P ≠ 1) (hE : nabla S P * P = nabla S P) : Over (alg K) (ser P * S.fund) := by
  obtain ⟨m, hm, G, H, h, h'⟩ := exists_factor hP h1
  have hH : H * P = H := by rw [← h, ← Matrix.mul_assoc, h', Matrix.one_mul]
  let T : Sys K (Fin m) := ⟨S.q, (S.q • H.map derivative + H * (nabla S P + S.A)) * G, S.unit⟩
  have hA : S.q • H.map derivative + H * S.A = T.A * H := by
    conv_lhs => rw [← hH, derivative_mul]
    simp only [T, Matrix.mul_assoc, h, Matrix.add_mul, hE]
    simp only [nabla, sub_add_cancel, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add, add_assoc]
  have hT : T.Solves (ser H * S.fund) := (derivative_ser_mul S H).trans (by rw [hA, ser_mul, Matrix.mul_assoc]; rfl)
  have hf := (hT.mul_const (G.map constantCoeff)).eq_fund (by
    rw [Matrix.map_mul, Matrix.map_mul, S.constantCoeff_fund, Matrix.mul_one, constantCoeff_ser, ← Matrix.map_one (constantCoeff (R := K)) (map_zero _) (map_one _),
      ← h', Matrix.map_mul]
    congr 1)
  have := ih m hm T (hS.within T.arithmetic ⟨1, one_ne_zero, fun i j => by
    rw [one_smul, ← hf, Sys.mem_span]
    refine ⟨.of fun k l => H i k * C ((G l j).coeff 0), ?_⟩
    rw [Finset.sum_comm]
    simp [mul_apply, ser, Finset.sum_mul, mul_right_comm]⟩)
  rw [← h, ser_mul, Matrix.mul_assoc, hT.eq_fund_mul]
  exact (ser_alg G).mul (Over.mul this fun i j => by rw [map_apply, ← coe_C]; exact coe_mem_alg _)

private theorem algebraic_of_projector (hP : P * P = P) (h0 : P ≠ 0) (h1 : P ≠ 1) (hE : nabla S P * P = nabla S P) : S.Algebraic := by
  have hPE : P * nabla S P = 0 := by
    have : nabla S (P * P) = nabla S P * P + P * nabla S P := by
      simp only [nabla, derivative_mul, smul_add, add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
      abel
    rwa [hP, hE, left_eq_add] at this
  have hd : nabla S.dual (1 - P)ᵀ = -(nabla S P)ᵀ := by
    have : (1 - Pᵀ).map derivative = -(P.map derivative)ᵀ := Matrix.ext fun i j => by simp [one_apply, apply_ite derivative]
    simp only [nabla, Sys.dual, transpose_sub, transpose_one, this, transpose_add, transpose_smul, transpose_mul, smul_neg, sub_mul, mul_sub, one_mul,
      mul_one, neg_mul, mul_neg]
    abel
  have hu := (isUnit_iff_isUnit_det _).1 S.isUnit_fund
  have right := quotient_alg ih hS hP h1 hE
  have left : Over (alg K) (S.fund⁻¹ * ser (1 - P)) := by
    have := quotient_alg (P := (1 - P)ᵀ) ih hS.dual (by rw [← transpose_mul]; simp [sub_mul, mul_sub, hP]) (by simpa using h0)
      (by rw [hd, neg_mul, ← transpose_mul, sub_mul, hPE, one_mul, sub_zero])
    rw [S.fund_dual, show ser (1 - P)ᵀ = (ser (1 - P))ᵀ from rfl, ← transpose_mul] at this
    exact fun i j => this j i
  let U := S.fund⁻¹ * (ser P * S.fund)
  have hU : S.fund * U = ser P * S.fund := mul_nonsing_inv_cancel_left _ _ hu
  have dU : (S.q : K⟦X⟧) • U.map (PowerSeries.derivative (R := K)) = S.fund⁻¹ * (ser (nabla S P) * S.fund) := by
    rw [nabla, ser_sub, sub_mul, ← derivative_ser_mul, ser_mul, mul_assoc, ← hU, leibniz _ S.fund, smul_add, ← Matrix.smul_mul, S.solves_fund, mul_assoc,
      ser, add_sub_cancel_left, Matrix.mul_smul, nonsing_inv_mul_cancel_left _ _ hu]
  have aU : Over (alg K) U := by
    have : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ x)⟩
    let I : Subring K⟦X⟧ :=
      { carrier := {y | AlmostIntegral y}, add_mem' := .add, mul_mem' := .mul, neg_mem' := .neg
        one_mem' := by simpa using AlmostIntegral.coe (f := (1 : K[X])) fun _ => Algebra.IsAlgebraic.isAlgebraic _
        zero_mem' := by simpa using AlmostIntegral.coe (f := (0 : K[X])) fun _ => Algebra.IsAlgebraic.isAlgebraic _ }
    have iU : Over I U := Over.mul (fun i j => by have := (Sys.flat_iff.1 hS.dual).2 j i; rwa [S.fund_dual] at this)
      (Over.mul (fun i j => AlmostIntegral.coe fun _ => Algebra.IsAlgebraic.isAlgebraic _) (Sys.flat_iff.1 hS).2)
    have : Over (alg K) ((S.q : K⟦X⟧) • U.map (PowerSeries.derivative (R := K))) := by
      rw [dU, show nabla S P = (1 - P) * (nabla S P * P) by rw [hE, sub_mul, hPE, one_mul, sub_zero]]
      simpa only [ser_mul, mul_assoc] using (left.mul (ser_alg (nabla S P))).mul right
    exact fun i j => AlmostIntegral.isAlgebraic (iU i j) (this.of_smul (by simpa using S.q_ne_zero) (coe_mem_alg _) i j)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = S.fund⁻¹ * ser (1 - P) + ser P := ⟨_, rfl⟩
  have aZ : Over (alg K) Z := hZ ▸ left.add (ser_alg P)
  have aZY : Over (alg K) (Z * S.fund) := by
    rw [hZ, add_mul, ser_sub, ser_one, mul_assoc, sub_mul, one_mul, mul_sub, nonsing_inv_mul _ hu, ← ser_one]
    exact Over.add (fun i j => (alg K).sub_mem (ser_alg 1 i j) (aU i j)) right
  have Z0 : Z.map PowerSeries.constantCoeff = 1 := by
    have : S.fund⁻¹.map PowerSeries.constantCoeff = 1 := by simpa [S.fund_dual, transpose_map] using S.dual.constantCoeff_fund
    rw [hZ, Matrix.map_add _ (map_add _), Matrix.map_mul, this, one_mul, ← Matrix.map_add _ (map_add _), ser_sub, sub_add_cancel, ser_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let V : Matrix ι ι (alg K) := .of fun i j => ⟨Z i j, aZ i j⟩
  have hV : Z = (alg K).subtype.mapMatrix V := rfl
  refine Over.of_smul (M := S.fund) (d := Z.det) ?_ (fun h => ?_) (by rw [hV, ← RingHom.map_det]; exact V.det.2)
  · have : Over (alg K) Z.adjugate := by rw [hV, ← RingHom.map_adjugate]; exact fun i j => (V.adjugate i j).2
    simpa [← mul_assoc, adjugate_mul] using this.mul aZY
  · simpa [h, Z0] using (PowerSeries.constantCoeff (R := K)).map_det Z

private theorem algebraic_of_pair {c : ι → K} {h : ι → K[X]} (hc : c ≠ 0) (hh : h ≠ 0) (h0 : pair S c h = 0) : S.Algebraic := by
  have : Module.Free K[X] (pair S c).range := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := (pair S c).rangeRestrict.exists_rightInverse_of_surjective (pair S c).range_rangeRestrict
  obtain ⟨P, hP⟩ := Matrix.toLinearMapRight'.surjective (LinearMap.id - s ∘ₗ (pair S c).rangeRestrict)
  replace hP (v) : v ᵥ* P = v - s ((pair S c).rangeRestrict v) := LinearMap.congr_fun hP v
  have kill (i) : pair S c (P i) = 0 := by
    rw [show P i = Pi.single i 1 ᵥ* P from (single_one_vecMul i P).symm, hP, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs ((pair S c).rangeRestrict _))).symm
  have keep (v) (hv : pair S c v = 0) : v ᵥ* P = v := by
    rw [hP, show (pair S c).rangeRestrict v = 0 from Subtype.ext hv, map_zero, sub_zero]
  refine algebraic_of_projector (P := P) ih hS (funext fun i => keep _ (kill i)) ?_ ?_ (funext fun i => keep _ ?_)
  · rintro rfl
    exact hh (by simpa using (keep h h0).symm)
  · rintro rfl
    refine hc (funext fun i => ?_)
    simpa [pair_apply, one_apply, apply_ite Polynomial.toPowerSeries, constantCoeff_sol] using congrArg PowerSeries.constantCoeff (kill i)
  · change pair S c (step S (P i) - S.A i ᵥ* P) = 0
    simp [← derivative_pair, vecMul_eq_sum, kill]

end PCurvatureTheory.Reduce
end

-- === PCurvature.ReductionToIrreducible.RankInduction ===
section

namespace PCurvatureTheory.Reduce
open Polynomial Matrix NumberField
open scoped PowerSeries

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem exists_numberField [CharZero K] {S : Sys K ι} (h : S.Arithmetic) {μ : Type} [Finite μ] (g : μ → K[X]) (hg : ∀ m k, IsAlgebraic ℤ ((g m).coeff k)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (f : F →+* K) (T : Sys F ι) (e : μ → F[X]), T.map f = S ∧ ∀ m, (e m).map f = g m := by
  let G : μ ⊕ Option (ι × ι) → K[X] := Sum.elim g fun o => o.elim S.q fun ij => S.A ij.1 ij.2
  have hG : ∀ m k, IsAlgebraic ℤ ((G m).coeff k) := by
    rintro (m | _ | ij) k
    exacts [hg m k, (h k).1, (h k).2 _ _]
  let F := IntermediateField.adjoin ℚ (Set.range fun x : Σ m, (G m).support => (G x.1).coeff x.2)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨x, rfl⟩
    exact ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).1 (hG _ _)).isIntegral)
  have lift (m) : ∃ e : F[X], e.map (algebraMap F K) = G m := (mem_lifts _).1 <| (lifts_iff_coeff_lifts _).2 fun k => by
    by_cases hk : k ∈ (G m).support
    · exact ⟨⟨_, IntermediateField.subset_adjoin _ _ ⟨⟨m, k, hk⟩, rfl⟩⟩, rfl⟩
    · exact ⟨0, (notMem_support_iff.1 hk).symm⟩
  choose e he using lift
  have hq : (e (.inr none)).map (algebraMap F K) = S.q := he _
  refine ⟨F, inferInstance, {}, algebraMap F K, ⟨e (.inr none), .of fun i j => e (.inr (i, j)), by simpa [← hq] using S.unit⟩, fun m => e (.inl m), ?_, fun m => he _⟩
  exact (Sys.mk.injEq _ _ _ S.q S.A S.unit).mpr ⟨hq, Matrix.ext fun i j => he _⟩

private theorem pair_map [CharZero K] {L : Type} [Field L] [CharZero L] (f : K →+* L) (S : Sys K ι) (c : ι → K) (h : ι → K[X]) :
    pair (S.map f) (fun i => f (c i)) (fun i => (h i).map f) = PowerSeries.map f (pair S c h) := by
  simp [pair_apply, sol, mulVec, dotProduct, Sys.fund_map]

private theorem algebraic_of_irred
    (h : ∀ (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [Fintype ι] [DecidableEq ι] (S : Sys K ι), S.Flat → S.Irred → S.Algebraic)
    [CharZero K] {S : Sys K ι} (hS : S.Flat) : S.Algebraic := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing K ι with | _ n ih
  obtain ⟨F, _, _, f, T, -, rfl, -⟩ := exists_numberField hS.1 Empty.elim nofun
  obtain ⟨L, _, _, _, _, ⟨g⟩⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (_ : Algebra.IsAlgebraic ℚ L), Nonempty (F →+* L) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, by convert Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F), ⟨algebraMap _ _⟩⟩
  rw [Sys.algebraic_map, ← Sys.algebraic_map g]
  rw [Sys.flat_map, ← Sys.flat_map g] at hS
  generalize T.map g = S at hS
  refine by_contra fun hn' => hn' (h L ι S hS (irred_of_pair S fun c hc v hv => by_contra fun h0 => hn' ?_))
  obtain ⟨E, _, _, φ, U, e, rfl, he⟩ := exists_numberField hS.1 (Sum.elim v fun i => C (c i))
    fun _ _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨c, rfl⟩ : ∃ d : ι → E, (fun i => φ (d i)) = c := ⟨fun i => (e (.inr i)).coeff 0, funext fun i => by rw [← coeff_map, he]; simp⟩
  obtain ⟨v, rfl⟩ : ∃ w : ι → E[X], (fun i => (w i).map φ) = v := ⟨fun i => e (.inl i), funext fun i => he _⟩
  rw [pair_map, map_eq_zero_iff _ (PowerSeries.map_injective φ φ.injective)] at hv
  exact (Sys.algebraic_map φ).2 (algebraic_of_pair (fun m hm V hV => ih m (hn ▸ hm) hV (by simp)) ((Sys.flat_map φ).1 hS)
    (fun h => hc (by ext; simp [h])) (fun h => h0 (by ext; simp [h])) hv)

private theorem exists_flat [NumberField K] {q : (𝓞 K)[X]} {A : Matrix ι ι (𝓞 K)[X]} (hq : q ≠ 0) (h : ∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) :
    ∃ (a : K) (S : Sys K ι), S.Flat ∧ ∀ i k, (taylor a (q.map (algebraMap _ K)) : K[X]) * PowerSeries.derivative (R := _) (S.fund i k) =
      ∑ j, (taylor a ((A i j).map (algebraMap _ K)) : K[X]) * S.fund j k := by
  obtain ⟨a, ha⟩ : ∃ a, q.eval a ≠ 0 := not_forall.1 fun h => hq (Polynomial.funext (by simpa using h))
  obtain ⟨p₀, h⟩ := h
  let S : Sys K ι := ⟨(taylor a q).map (algebraMap _ K), (A.map (taylor a)).map (Polynomial.map (algebraMap _ K)), by
    rw [coeff_map]; simpa using ha⟩
  refine ⟨algebraMap _ K a, S, ⟨S.arithmetic, p₀.factorial, p₀.factorial_pos, fun p hp i j k => ?_⟩, fun i k => ?_⟩
  · obtain ⟨c, hc⟩ : (p : 𝓞 K) ∣ p₀.factorial ^ p * (taylor a (higher q A p i j)).coeff k := by
      obtain h' | h' := le_total p p₀
      · exact (dvd_pow (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos h')) hp.ne_zero).mul_right _
      · obtain ⟨g, hg⟩ := (C_dvd_iff_dvd_coeff _ _).2 (h p h' hp i j)
        exact Dvd.dvd.mul_left (by rw [hg, taylor_mul, taylor_C, coeff_C_mul]; simp) _
    refine ⟨c, c.2, ?_⟩
    simp only [S, higher_map, higher_taylor, map_apply, coeff_map]
    simpa using congrArg (algebraMap _ K) hc
  · simpa only [S, Matrix.smul_apply, smul_eq_mul, mul_apply, map_apply, map_taylor] using congrFun₂ S.solves_fund i k

end PCurvatureTheory.Reduce
end

-- === PCurvature.ReductionToIrreducible.Derivations ===
section


namespace PCurvatureTheory.Reduce
open Polynomial
open scoped PowerSeries

private def Leibniz {R : Type*} [CommRing R] (D : R →+ R) : Prop := ∀ a b, D (a * b) = a * D b + b * D a

section
variable {R F Ω : Type} [CommRing R]

private theorem Leibniz.etale [CommRing F] [Algebra R F] [Algebra.FormallyEtale R F] {d : R →+ R} (hd : Leibniz d) :
    ∃ D : F →+ F, Leibniz D ∧ ∀ a, D (algebraMap R F a) = algebraMap R F (d a) := by
  let e : Derivation ℤ R F := .mk' ((algebraMap R F).toAddMonoidHom.comp d).toIntLinearMap fun a b => by simp [hd a b, Algebra.smul_def]
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale ℤ R F
  let D := (h.lift e.liftKaehlerDifferential).compDer (KaehlerDifferential.D ℤ F)
  refine ⟨D.toLinearMap.toAddMonoidHom, D.leibniz, fun a => ?_⟩
  have := h.lift_eq e.liftKaehlerDifferential (KaehlerDifferential.D ℤ R a)
  rwa [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D] at this

variable [IsDomain R] [CharZero R] [Field F] [Field Ω] [Algebra R F] [FaithfulSMul R F] [Algebra.IsAlgebraic R F]

variable (F) in
private theorem Leibniz.extend {d : R →+ R} (hd : Leibniz d) :
    ∃ D : F →+ F, Leibniz D ∧ ∀ a, D (algebraMap R F a) = algebraMap R F (d a) := by
  let _ := FractionRing.liftAlgebra R F
  have : CharZero (FractionRing R) := IsFractionRing.charZero_of_isFractionRing R
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing R) (nonZeroDivisors R)
  have : Algebra.IsAlgebraic (FractionRing R) F := .extendScalars (IsFractionRing.injective R _)
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing R) F
  obtain ⟨e, he, h⟩ := hd.etale (F := FractionRing R)
  obtain ⟨D, hD, h'⟩ := he.etale (F := F)
  exact ⟨D, hD, fun a => by simp only [IsScalarTower.algebraMap_apply R (FractionRing R) F, h, h']⟩

private theorem Leibniz.unique {D : F →+ F} {E : Ω →+ Ω} (hD : Leibniz D) (hE : Leibniz E) (φ : F →+* Ω)
    (h : ∀ a, E (φ (algebraMap R F a)) = φ (D (algebraMap R F a))) (z : F) : E (φ z) = φ (D z) := by
  have key (p : R[X]) : E (φ (aeval z p)) - φ (D (aeval z p)) = φ (aeval z (derivative p)) * (E (φ z) - φ (D z)) := by
    induction p using Polynomial.induction_on with
    | C a => simp [h]
    | add p q hp hq => simp only [map_add]; linear_combination hp + hq
    | monomial n a hp =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = p at hp
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X, map_add, map_mul, aeval_X, mul_one, hD _ _, hE _ _]
      linear_combination φ z * hp
  obtain ⟨p, ⟨h0, hp⟩, hm⟩ := degree_lt_wf.has_min {p : R[X] | p ≠ 0 ∧ aeval z p = 0} (Algebra.IsAlgebraic.isAlgebraic z)
  have hn := natDegree_pos_of_aeval_root h0 hp fun a => (FaithfulSMul.algebraMap_eq_zero_iff R F).1
  have : aeval z (derivative p) ≠ 0 := fun h => hm _ ⟨by simpa using hn.ne', h⟩ (degree_derivative_lt h0)
  simpa [hp, this, sub_eq_zero] using key p

end

variable {L : Type} [Field L] [CharZero L]

variable (L) in
private theorem exists_closure : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L⟦X⟧ Ω) (_ : FaithfulSMul L⟦X⟧ Ω) (_ : Algebra.IsAlgebraic L⟦X⟧ Ω)
    (D : Ω →+ Ω), Leibniz D ∧ ∀ y, D (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative (R := _) y) := by
  have : CharZero L⟦X⟧ := (PowerSeries.constantCoeff (R := L)).charZero
  have := IsLocalization.isAlgebraic (FractionRing L⟦X⟧) (nonZeroDivisors L⟦X⟧)
  have h := Algebra.IsAlgebraic.trans L⟦X⟧ (FractionRing L⟦X⟧) (AlgebraicClosure (FractionRing L⟦X⟧))
  have h' := FaithfulSMul.trans L⟦X⟧ (FractionRing L⟦X⟧) (AlgebraicClosure (FractionRing L⟦X⟧))
  exact ⟨AlgebraicClosure (FractionRing L⟦X⟧), _, inferInstance, _, h', h,
    Leibniz.extend _ (d := (PowerSeries.derivative (R := L)).toLinearMap.toAddMonoidHom) (PowerSeries.derivative (R := L)).leibniz⟩

private theorem proportional {f g : L⟦X⟧} (hf : f ≠ 0) (h : f * PowerSeries.derivative (R := _) g = PowerSeries.derivative (R := _) f * g) : ∃ c, g = f * PowerSeries.C c := by
  have key {f u : L⟦X⟧} (hf : f ≠ 0) (h : f * PowerSeries.derivative (R := _) (f * u) = PowerSeries.derivative (R := _) f * (f * u)) : ∃ c, u = PowerSeries.C c := by
    refine ⟨PowerSeries.constantCoeff u, PowerSeries.derivative.ext (mul_left_cancel₀ (mul_ne_zero hf hf) ?_) (by simp)⟩
    simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C] at h ⊢
    linear_combination h
  obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := ValuationRing.dvd_total f g
  · exact (key hf h).imp fun c hc => by rw [hc]
  · obtain ⟨c, rfl⟩ := key (u := u) (left_ne_zero_of_mul hf) (by linear_combination -h)
    exact ⟨c⁻¹, by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (by rintro rfl; simp at hf), map_one, mul_one]⟩

private theorem Leibniz.constant {Ω : Type} [Field Ω] [Algebra L⟦X⟧ Ω] [FaithfulSMul L⟦X⟧ Ω] {D : Ω →+ Ω} (hD : Leibniz D)
    (h : ∀ y, D (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative (R := _) y)) {z : Ω} (hz : IsAlgebraic L⟦X⟧ z) (h0 : D z = 0) :
    ∃ p : L[X], p ≠ 0 ∧ aeval z (p.map (PowerSeries.C (R := L))) = 0 := by
  have key (p : L⟦X⟧[X]) : ∃ p' : L⟦X⟧[X], (∀ n, p'.coeff n = PowerSeries.derivative (R := _) (p.coeff n)) ∧ aeval z p' = D (aeval z p) := by
    induction p using Polynomial.induction_on with
    | C a => exact ⟨C (PowerSeries.derivative (R := _) a), fun n => by cases n <;> simp, by simp [h]⟩
    | add p q hp hq =>
      obtain ⟨p', a, b⟩ := hp
      obtain ⟨q', c, d⟩ := hq
      exact ⟨p' + q', by simp [a, c], by simp [b, d]⟩
    | monomial n a hp =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * X ^ n = p at hp
      obtain ⟨p', a, b⟩ := hp
      exact ⟨p' * X, fun n => by cases n <;> simp [a], by simp [hD _ _, h0, b, mul_comm z]⟩
  obtain ⟨p, ⟨hp0, hp⟩, hm⟩ := degree_lt_wf.has_min {p : L⟦X⟧[X] | p ≠ 0 ∧ aeval z p = 0} hz
  obtain ⟨p', a, b⟩ := key p
  have : C p.leadingCoeff * p' - C (PowerSeries.derivative (R := _) p.leadingCoeff) * p = 0 := by
    refine by_contra fun hn => hm _ ⟨hn, by simp [b, hp]⟩ ?_
    rw [degree_eq_natDegree hp0, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, a]
    obtain rfl | hm := hm.eq_or_lt
    · rw [coeff_natDegree, mul_comm, sub_self]
    · simp [coeff_eq_zero_of_natDegree_lt hm]
  have hl := leadingCoeff_ne_zero.2 hp0
  have (n : ℕ) := proportional (g := p.coeff n) hl (by simpa [a, sub_eq_zero] using congrArg (coeff · n) this)
  choose c hc using this
  obtain ⟨q, hq⟩ : ∃ q : L[X], C p.leadingCoeff * q.map (PowerSeries.C (R := L)) = p :=
    ⟨∑ n ∈ p.support, monomial n (c n), by simp only [Polynomial.map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, ← hc, ← as_sum_support]⟩
  rw [← hq] at hp hp0
  exact ⟨q, by rintro rfl; simp at hp0, by simpa [hl] using hp⟩

end PCurvatureTheory.Reduce
end

-- === PCurvature.ReductionToIrreducible.AlgebraicBasis ===
section


namespace PCurvatureTheory
open Polynomial Matrix Reduce
open scoped PowerSeries

variable {K L ι : Type} [Field K] [Field L] [Fintype ι] [DecidableEq ι]

private def AlgebraicBasis (q : K[X]) (A : Matrix ι ι K[X]) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F) (D : Derivation ℤ F F) (Y : Matrix ι ι F),
    let j : K[X] →+* F := (algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))
    (∀ f, D (j f) = j (derivative f)) ∧ Y.det ≠ 0 ∧ j q • Y.map D = A.map j * Y

private def Reduce.expansion (φ : K →+* L) (a : L) : K[X] →+* L[X] := (taylorAlgHom a).toRingHom.comp (mapRingHom φ)

private theorem Reduce.expansion_apply (φ : K →+* L) (a : L) (f : K[X]) : expansion φ a f = taylor a (f.map φ) := rfl

private theorem Reduce.expansion_injective (φ : K →+* L) (a : L) : Function.Injective (expansion φ a) :=
  (taylor_injective a).comp (map_injective φ φ.injective)

private theorem Reduce.exists_embedding (φ : K →+* L) (a : L) {Ω : Type} [Field Ω] [Algebra L⟦X⟧ Ω] [FaithfulSMul L⟦X⟧ Ω] {E : Ω →+ Ω}
    (hE : ∀ y, E (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative (R := _) y)) : ∃ _ : Algebra (RatFunc K) Ω,
    (∀ f, algebraMap (RatFunc K) Ω (algebraMap K[X] _ f) = algebraMap L⟦X⟧ Ω (taylor a (f.map φ) : L[X])) ∧
    ∀ f, E (algebraMap (RatFunc K) Ω (algebraMap K[X] _ f)) = algebraMap (RatFunc K) Ω (algebraMap K[X] _ (derivative f)) := by
  have h : Function.Injective ((algebraMap L⟦X⟧ Ω).comp (coeToPowerSeries.ringHom.comp (expansion φ a))) :=
    (FaithfulSMul.algebraMap_injective L⟦X⟧ Ω).comp ((Polynomial.coe_injective L).comp (expansion_injective φ a))
  let i := (IsFractionRing.lift (K := RatFunc K) h).toAlgebra
  have (f : K[X]) : algebraMap (RatFunc K) Ω (algebraMap K[X] _ f) = algebraMap L⟦X⟧ Ω (taylor a (f.map φ) : L[X]) := IsFractionRing.lift_algebraMap h f
  refine ⟨i, this, fun f => ?_⟩
  rw [this, this, hE, PowerSeries.derivative_coe]
  simp [taylor_apply, derivative_comp]

variable [CharZero K] {q : K[X]} {A : Matrix ι ι K[X]}

private theorem Reduce.exists_algebra (K F : Type) [Field K] [Field F] [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] :
    ∃ (_ : Algebra K[X] F) (_ : FaithfulSMul K[X] F) (_ : Algebra.IsAlgebraic K[X] F),
      ∀ f, algebraMap K[X] F f = algebraMap (RatFunc K) F (algebraMap K[X] _ f) := by
  let i := ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  have : IsScalarTower K[X] (RatFunc K) F := .of_algebraMap_eq' rfl
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors K[X])
  exact ⟨i, .trans _ (RatFunc K) _, .trans _ (RatFunc K) _, fun _ => rfl⟩

private theorem algebraicBasis_of_series (a : K) {Y : Matrix ι ι K⟦X⟧} (hd : Y.det ≠ 0) (ha : ∀ i j, IsAlgebraic K[X] (Y i j))
    (hY : ∀ i k, (taylor a q : K[X]) * PowerSeries.derivative (R := _) (Y i k) = ∑ j, (taylor a (A i j) : K[X]) * Y j k) : AlgebraicBasis q A := by
  obtain ⟨Ω, _, _, _, _, _, E, lE, hE⟩ := exists_closure K
  obtain ⟨_, hj, dj⟩ := exists_embedding (.id K) a hE
  obtain ⟨F, _, _, _, ψ, Z, hZ⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (ψ : F →ₐ[RatFunc K] Ω) (Z : Matrix ι ι F), ∀ i j, ψ (Z i j) = algebraMap _ Ω (Y i j) := by
    let F := IntermediateField.adjoin (RatFunc K) (Set.range fun ij : ι × ι => algebraMap _ Ω (Y ij.1 ij.2))
    refine ⟨F, inferInstance, inferInstance, IntermediateField.finiteDimensional_adjoin ?_, F.val,
      fun i j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩, fun _ _ => rfl⟩
    rintro _ ⟨ij, rfl⟩
    refine ((ha ij.1 ij.2).ringHom_of_comp_eq ((algebraMap K[X] (RatFunc K)).comp (expansion (.id K) (-a))) (algebraMap K⟦X⟧ Ω)
      ((IsFractionRing.injective K[X] (RatFunc K)).comp (expansion_injective _ _)) (RingHom.ext fun f => ?_)).isIntegral
    simp [hj, expansion_apply, taylor_taylor, PowerSeries.algebraMap_apply']
  obtain ⟨_, _, _, hF⟩ := exists_algebra K F
  obtain ⟨D, lD, hD⟩ := Leibniz.extend F (d := (derivative (R := K)).toAddMonoidHom) (derivative' (R := K)).leibniz
  simp only [hF, LinearMap.toAddMonoidHom_coe] at hD
  have hψ : ∀ z, E (ψ z) = ψ (D z) := lD.unique (R := K[X]) lE ψ fun f => by simp only [hF, hD, RingHom.coe_coe, ψ.commutes, dj]
  refine ⟨F, _, _, ‹_›, .mk' D.toIntLinearMap lD, Z, hD, fun h => hd (FaithfulSMul.algebraMap_injective _ Ω ?_), Matrix.ext fun i k => ψ.injective ?_⟩
  · rw [map_zero, ← map_zero ψ, ← h, RingHom.map_det, AlgHom.map_det]
    exact congrArg det (Matrix.ext hZ).symm
  · change ψ (_ * D (Z i k)) = _
    simpa [mul_apply, ← hψ, hZ, hj, hE] using congrArg (algebraMap _ Ω) (hY i k)

private theorem AlgebraicBasis.isAlgebraic (h : AlgebraicBasis q A) (φ : K →+* L) (a : L) {y : ι → L⟦X⟧}
    (hy : ∀ i, (taylor a (q.map φ) : L[X]) * PowerSeries.derivative (R := _) (y i) = ∑ j, (taylor a ((A i j).map φ) : L[X]) * y j) (hq : q ≠ 0) (i : ι) :
    IsAlgebraic L[X] (y i) := by
  have : CharZero L := φ.charZero_iff φ.injective |>.1 ‹_›
  obtain ⟨Ω, _, _, _, _, _, E, lE, hE⟩ := exists_closure L
  obtain ⟨_, hj, dj⟩ := exists_embedding φ a hE
  obtain ⟨F, _, _, _, D, Y, hD, hd, hY⟩ := h
  obtain ⟨ψ⟩ : Nonempty (F →ₐ[RatFunc K] Ω) := ⟨IsAlgClosed.lift⟩
  obtain ⟨_, _, _, hF⟩ := exists_algebra K F
  simp only [RingHom.comp_apply] at hD
  have hψ : ∀ z, E (ψ z) = ψ (D z) := Leibniz.unique (R := K[X]) (D := D.toLinearMap.toAddMonoidHom) D.leibniz lE ψ fun f => by
    simp only [hF, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, hD, RingHom.coe_coe, ψ.commutes, dj]
  have hu : IsUnit (Y.map ψ) := ((isUnit_iff_isUnit_det Y).2 hd.isUnit).map ψ.mapMatrix
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 hu fun i => algebraMap _ Ω (y i)
  replace hc (i) : algebraMap _ Ω (y i) = ∑ k, ψ (Y i k) * c k := (congrFun hc i).symm
  have h0 : (fun k => algebraMap (RatFunc K) Ω (algebraMap K[X] _ q) * E (c k)) = 0 := by
    refine mulVec_injective_of_isUnit hu (funext fun i => ?_)
    have e (k) : algebraMap (RatFunc K) Ω (algebraMap K[X] _ q) * E (ψ (Y i k)) = ∑ j, algebraMap (RatFunc K) Ω (algebraMap K[X] _ (A i j)) * ψ (Y j k) := by
      simpa [mul_apply, hψ] using congrArg ψ (congrFun₂ hY i k)
    have := congrArg (algebraMap _ Ω) (hy i)
    simp only [map_mul, map_sum, ← hj, ← hE, hc, Finset.mul_sum, lE _ _] at this
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [mulVec_zero]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans this
    simp only [← mul_assoc, ← Finset.sum_mul, ← e, map_apply]
    ring
  let _ := ((algebraMap L⟦X⟧ Ω).comp (algebraMap L[X] L⟦X⟧)).toAlgebra
  have : IsScalarTower L[X] L⟦X⟧ Ω := .of_algebraMap_eq' rfl
  have hL (f : L[X]) : algebraMap L[X] Ω f = algebraMap L⟦X⟧ Ω f := by
    simp [IsScalarTower.algebraMap_apply L[X] L⟦X⟧ Ω, PowerSeries.algebraMap_apply']
  rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective L⟦X⟧ Ω), hc]
  refine (Subalgebra.algebraicClosure L[X] Ω).sum_mem fun k _ => mul_mem ?_ ?_
  · exact (Algebra.IsAlgebraic.isAlgebraic (R := K[X]) (Y i k)).ringHom_of_comp_eq (expansion φ a) ψ.toRingHom (expansion_injective φ a)
      (RingHom.ext fun f => by simp [hL, hF, hj, expansion_apply])
  · obtain ⟨p, p0, hp⟩ := lE.constant hE (Algebra.IsAlgebraic.isAlgebraic (c k)) (by simpa [hq] using congrFun h0 k)
    refine ⟨p.map C, by simpa using p0, ?_⟩
    rw [← hp, aeval_def, aeval_def, eval₂_map, eval₂_map]
    congr 1
    exact RingHom.ext fun t => by simp only [RingHom.comp_apply, hL, coe_C]

end PCurvatureTheory
end

-- === PCurvature.Statement ===
section

namespace PCurvatureTheory
open Polynomial NumberField
open scoped PowerSeries

private def Grothendieck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      let expand (f : (𝓞 K)[X]) : L⟦X⟧ := (taylor a (f.map (algebraMap (𝓞 K) L)) : L[X])
      (∀ i, expand q * PowerSeries.derivative (R := L) (y i) = ∑ j, expand (A i j) * y j) → ∀ i, IsAlgebraic L[X] (y i)

end PCurvatureTheory
end


-- === Reduction to Irreducible Flat Systems over ℂ ===

open Polynomial Matrix NumberField
open scoped PowerSeries

private def higherRec {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X] :=
  Nat.rec (motive := fun _ => Matrix ι ι R[X]) 1
    (fun n M => q • M.map derivative - ((n : R[X]) * derivative q) • M + M * A)

private lemma higherRec_eq_higher {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (n : ℕ) :
    higherRec q A n = PCurvatureTheory.higher q A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change q • (higherRec q A n).map derivative - ((n : R[X]) * derivative q) • higherRec q A n +
      higherRec q A n * A = _
    rw [ih]; rfl

def H1 : Prop :=
  ∀ (r : ℕ) (q : ℂ[X]) (A : Matrix (Fin r) (Fin r) ℂ[X]),
    0 < r → q.coeff 0 ≠ 0 →
    let H : ℕ → Matrix (Fin r) (Fin r) ℂ[X] :=
      Nat.rec (motive := fun _ => Matrix (Fin r) (Fin r) ℂ[X]) 1
        (fun n M => q • M.map derivative - ((n : ℂ[X]) * derivative q) • M + M * A)
    let F : Matrix (Fin r) (Fin r) ℂ⟦X⟧ :=
      .of fun i j => .mk fun n =>
        (n.factorial : ℚ)⁻¹ • ((q.coeff 0)⁻¹ ^ n * (H n i j).coeff 0)
    (∀ k, IsAlgebraic ℤ (q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((A i j).coeff k)) →
    (∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ i j k,
      ∃ c : ℂ, IsIntegral ℤ c ∧ (M : ℂ) ^ p * (H p i j).coeff k = (p : ℂ) * c) →
    (∀ h : Matrix (Fin r) (Fin r) ℂ[X], ∑ i, ∑ j, (h i j : ℂ⟦X⟧) * F i j = 0 → h = 0) →
    ∃ (E : Subfield ℂ) (B : ℂ → Matrix (Fin r) (Fin r) ℂ),
      FiniteDimensional ℚ E ∧ (∀ z, IsUnit (B z)) ∧
      ∀ (U : Set ℂ) (y : ℂ → Fin r → ℂ), IsOpen U → Convex ℝ U →
        (∀ z ∈ U, q.eval z ≠ 0 ∧ HasDerivAt y ((q.eval z)⁻¹ • A.map (eval z) *ᵥ y z) z) →
        ∀ a ∈ U, ∀ b ∈ U, (∀ i, ((B a)⁻¹ *ᵥ y a) i ∈ E) → ∀ i, ((B b)⁻¹ *ᵥ y b) i ∈ E

def H2 : Prop :=
  ∀ (r : ℕ) (q : ℂ[X]) (A : Matrix (Fin r) (Fin r) ℂ[X]),
    0 < r → q.coeff 0 ≠ 0 →
    let H : ℕ → Matrix (Fin r) (Fin r) ℂ[X] :=
      Nat.rec (motive := fun _ => Matrix (Fin r) (Fin r) ℂ[X]) 1
        (fun n M => q • M.map derivative - ((n : ℂ[X]) * derivative q) • M + M * A)
    let F : Matrix (Fin r) (Fin r) ℂ⟦X⟧ :=
      .of fun i j => .mk fun n =>
        (n.factorial : ℚ)⁻¹ • ((q.coeff 0)⁻¹ ^ n * (H n i j).coeff 0)
    (∀ k, IsAlgebraic ℤ (q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((A i j).coeff k)) →
    (∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ i j k,
      ∃ c : ℂ, IsIntegral ℤ c ∧ (M : ℂ) ^ p * (H p i j).coeff k = (p : ℂ) * c) →
    (∀ h : Matrix (Fin r) (Fin r) ℂ[X], ∑ i, ∑ j, (h i j : ℂ⟦X⟧) * F i j = 0 → h = 0) →
    (∃ (E : Subfield ℂ) (B : ℂ → Matrix (Fin r) (Fin r) ℂ),
      FiniteDimensional ℚ E ∧ (∀ z, IsUnit (B z)) ∧
      ∀ (U : Set ℂ) (y : ℂ → Fin r → ℂ), IsOpen U → Convex ℝ U →
        (∀ z ∈ U, q.eval z ≠ 0 ∧ HasDerivAt y ((q.eval z)⁻¹ • A.map (eval z) *ᵥ y z) z) →
        ∀ a ∈ U, ∀ b ∈ U, (∀ i, ((B a)⁻¹ *ᵥ y a) i ∈ E) → ∀ i, ((B b)⁻¹ *ᵥ y b) i ∈ E) →
    ∀ i j, IsAlgebraic ℂ[X] (F i j)

theorem main : H1 → H2 → OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2.H1 := by
  intro h1 h2
  have hirr : ∀ (r : ℕ) (S : PCurvatureTheory.Sys ℂ (Fin r)),
      0 < r → S.Flat → S.Irred → S.Algebraic := by
    intro r S hr hflat hirr
    have hq0 : S.q.coeff 0 ≠ 0 := S.unit.ne_zero
    have hH : ∀ n, higherRec S.q S.A n = PCurvatureTheory.higher S.q S.A n :=
      higherRec_eq_higher S.q S.A
    have hF : (Matrix.of fun i j => PowerSeries.mk fun n =>
        (n.factorial : ℚ)⁻¹ • ((S.q.coeff 0)⁻¹ ^ n * (higherRec S.q S.A n i j).coeff 0)) = S.fund := by
      ext i j n
      simp [PCurvatureTheory.Sys.fund, hH, Ring.inverse_eq_inv']
    have hflat' : ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ i j k,
        ∃ c : ℂ, IsIntegral ℤ c ∧ (M : ℂ) ^ p * (higherRec S.q S.A p i j).coeff k = (p : ℂ) * c := by
      obtain ⟨M, hM, hM'⟩ := hflat.2
      exact ⟨M, hM, fun p hp i j k => by simpa [hH] using hM' p hp i j k⟩
    have hirr' : ∀ h : Matrix (Fin r) (Fin r) ℂ[X],
        ∑ i, ∑ j, (h i j : ℂ⟦X⟧) *
          (Matrix.of fun i j => PowerSeries.mk fun n =>
            (n.factorial : ℚ)⁻¹ • ((S.q.coeff 0)⁻¹ ^ n * (higherRec S.q S.A n i j).coeff 0)) i j = 0 →
        h = 0 := by
      intro h hh
      rw [hF] at hh
      exact hirr h hh
    have hmono := h1 r S.q S.A hr hq0 hflat.1 hflat' hirr'
    have halg := h2 r S.q S.A hr hq0 hflat.1 hflat' hirr' hmono
    intro i j
    rw [← hF]
    exact halg i j
  have halg_all : ∀ {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
      {S : PCurvatureTheory.Sys K ι}, S.Flat → S.Algebraic := by
    intro K ι _ _ _ _ S hS
    refine PCurvatureTheory.Reduce.algebraic_of_irred (fun K ι _ _ _ _ _ _ S hS hi => ?_) hS
    have f : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
    rw [← PCurvatureTheory.Sys.flat_map f] at hS
    rw [← PCurvatureTheory.Sys.irred_map f] at hi
    rw [← PCurvatureTheory.Sys.algebraic_map f]
    generalize S.map f = T at hS hi
    intro i j
    let e := (Fintype.equivFin ι).symm
    have hT : (T.reindex e).Flat := PCurvatureTheory.Sys.flat_iff.2
      ⟨fun k => ⟨(hS.1 k).1, fun _ _ => (hS.1 k).2 _ _⟩, fun _ _ => by
        rw [T.fund_reindex]; exact (PCurvatureTheory.Sys.flat_iff.1 hS).2 _ _⟩
    have hres := hirr _ _ (Fintype.card_pos_iff.2 ⟨i⟩) hT (fun g hg => ?_) (e.symm i) (e.symm j)
    · simpa [T.fund_reindex] using hres
    · have := hi (g.submatrix e.symm e.symm) (by simpa [T.fund_reindex, ← e.sum_comp] using hg)
      exact Matrix.ext fun a b => by simpa using congrFun₂ this (e a) (e b)
  intro K _ _ r q A hq hp L _ _ b y hy
  have hp' : ∃ p₀, ∀ p ≥ p₀, p.Prime → PCurvatureTheory.ZeroCurvature q A p := by
    obtain ⟨p₀, hp₀⟩ := hp
    refine ⟨p₀, fun p hle hp_prime i j k => ?_⟩
    rw [← higherRec_eq_higher q A p]
    exact hp₀ p hle hp_prime i j k
  obtain ⟨a, S, hS, hY⟩ := PCurvatureTheory.Reduce.exists_flat hq hp'
  refine (PCurvatureTheory.algebraicBasis_of_series
    (A := A.map (Polynomial.map (algebraMap _ K))) a
    ((Matrix.isUnit_iff_isUnit_det _).1 S.isUnit_fund).ne_zero
    (halg_all hS) hY).isAlgebraic (algebraMap K L) b ?_
    ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective _ K)).2 hq)
  simpa only [Matrix.map_apply, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using hy

end OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2_H1_R1
