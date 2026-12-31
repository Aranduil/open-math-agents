-- Adapted from constantterm/gln (Apache 2.0, PCurvature module architecture).
-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_grothendieck_katz_p_curvature_conjecture_R1
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

namespace OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2

open Filter NumberField IsDedekindDomain Polynomial Matrix Module
open OMA.S_wp_grothendieck_katz_p_curvature_conjecture
open scoped BigOperators PowerSeries

private def higher {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (m : ℕ) : Matrix ι ι R[X] :=
  Nat.rec (motive := fun _ => Matrix ι ι R[X]) 1
    (fun n M => q • M.map derivative - ((n : R[X]) * derivative q) • M + M * A) m

private lemma higher_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) : higher q A 0 = 1 := rfl

private lemma higher_succ {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (k : ℕ) :
    higher q A (k + 1) =
      q • (higher q A k).map derivative - ((k : R[X]) * derivative q) • higher q A k +
        higher q A k * A := rfl

private def ZeroCurvature {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (higher q A p i j).coeff k

private lemma ratDeriv_div_poly {F : Type*} [Field F] (p q : F[X]) (hq : q ≠ 0) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      algebraMap F[X] (RatFunc F) (p.derivative * q - p * q.derivative) /
        (algebraMap F[X] (RatFunc F) q) ^ 2 := by
  let f : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  change rationalDerivative f = _
  have hden0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hpoly : f.num * q = p * f.denom := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden0 hq0).mp (RatFunc.num_div_denom f)
  have hderiv : f.num.derivative * q + f.num * q.derivative =
      p.derivative * f.denom + p * f.denom.derivative := by
    have hd := congr_arg Polynomial.derivative hpoly
    simpa [Polynomial.derivative_mul] using hd
  have hcross : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
    linear_combination (f.denom * q) * hderiv -
      (f.denom.derivative * q + q.derivative * f.denom) * hpoly
  unfold rationalDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 hden0) (pow_ne_zero 2 hq0)]
  have hmap := congr_arg (algebraMap F[X] (RatFunc F)) hcross
  simpa [map_mul, map_pow] using hmap

private lemma ratDeriv_poly {F : Type*} [Field F] (p : F[X]) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) p.derivative := by
  have h := ratDeriv_div_poly p 1 one_ne_zero
  simpa using h

private lemma ratDeriv_add {F : Type*} [Field F] (f g : RatFunc F) :
    rationalDerivative (f + g) = rationalDerivative f + rationalDerivative g := by
  have hfd : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hgd : algebraMap F[X] (RatFunc F) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap F[X] (RatFunc F) (f.num * g.denom + g.num * f.denom) /
      algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ hfd hgd, map_add, map_mul, map_mul, map_mul]
    ring
  rw [hsum, ratDeriv_div_poly _ _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g))]
  unfold rationalDerivative
  rw [div_add_div _ _ (pow_ne_zero 2 hfd) (pow_ne_zero 2 hgd)]
  congr 1
  · simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
    ring
  · simp only [map_mul]; ring

private lemma ratDeriv_mul {F : Type*} [Field F] (f g : RatFunc F) :
    rationalDerivative (f * g) = rationalDerivative f * g + f * rationalDerivative g := by
  have hfd : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hgd : algebraMap F[X] (RatFunc F) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hprod : f * g = algebraMap F[X] (RatFunc F) (f.num * g.num) /
      algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [hprod, ratDeriv_div_poly _ _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g))]
  unfold rationalDerivative
  have hf_eq : f = algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom :=
    (RatFunc.num_div_denom f).symm
  have hg_eq : g = algebraMap F[X] (RatFunc F) g.num / algebraMap F[X] (RatFunc F) g.denom :=
    (RatFunc.num_div_denom g).symm
  conv_rhs =>
    arg 1; arg 2; rw [hg_eq]
  conv_rhs =>
    arg 2; arg 1; rw [hf_eq]
  field_simp [hfd, hgd]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  ring

private lemma ratDeriv_zero {F : Type*} [Field F] : rationalDerivative (0 : RatFunc F) = 0 := by
  simpa using ratDeriv_poly (F := F) 0

private lemma ratDeriv_one {F : Type*} [Field F] : rationalDerivative (1 : RatFunc F) = 0 := by
  simpa using ratDeriv_poly (F := F) 1

private lemma ratDeriv_X {F : Type*} [Field F] :
    rationalDerivative (RatFunc.X : RatFunc F) = 1 := by
  rw [← RatFunc.algebraMap_X, ratDeriv_poly, Polynomial.derivative_X, map_one]

private lemma ratDeriv_natCast {F : Type*} [Field F] (n : ℕ) :
    rationalDerivative (n : RatFunc F) = 0 := by
  have h : (n : RatFunc F) = algebraMap F[X] (RatFunc F) (C (n : F)) := by
    simp
  rw [h, ratDeriv_poly, Polynomial.derivative_C, map_zero]

private lemma ratDeriv_neg {F : Type*} [Field F] (f : RatFunc F) :
    rationalDerivative (-f) = -rationalDerivative f := by
  have h := ratDeriv_add f (-f)
  rw [add_neg_cancel, ratDeriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma ratDeriv_pow {F : Type*} [Field F] (f : RatFunc F) (k : ℕ) :
    rationalDerivative (f ^ k) = (k : RatFunc F) * f ^ (k - 1) * rationalDerivative f := by
  induction k with
  | zero => simp [ratDeriv_one]
  | succ m ih =>
    rw [pow_succ, ratDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ]
      ring

private lemma ratDeriv_div_natCast {F : Type*} [Field F] (f : RatFunc F) (n : ℕ) :
    rationalDerivative (f / (n : RatFunc F)) = rationalDerivative f / (n : RatFunc F) := by
  by_cases hn : (n : RatFunc F) = 0
  · simp [hn, ratDeriv_zero]
  · have h := ratDeriv_mul (f / (n : RatFunc F)) (n : RatFunc F)
    rw [div_mul_cancel₀ _ hn, ratDeriv_natCast, mul_zero, add_zero] at h
    exact (eq_div_iff hn).mpr h.symm

private lemma connection_add {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) (y z : Fin n → RatFunc F) :
    connection B (y + z) = connection B y + connection B z := by
  ext i
  simp only [connection, Pi.add_apply, ratDeriv_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma connection_zero {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) :
    connection B 0 = 0 := by
  ext i
  simp [connection, ratDeriv_zero]

private lemma connection_sum {F : Type*} [Field F] {n : ℕ} {ι : Type*}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) (s : Finset ι) (f : ι → Fin n → RatFunc F) :
    connection B (∑ i ∈ s, f i) = ∑ i ∈ s, connection B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [connection_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, connection_add, ih, Finset.sum_insert ha]

private lemma connection_smul {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) (c : RatFunc F) (y : Fin n → RatFunc F) :
    connection B (c • y) = rationalDerivative c • y + c • connection B y := by
  ext i
  simp only [connection, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ratDeriv_mul]
  have hsum : ∑ j : Fin n, B i j * (c * y j) = c * ∑ j : Fin n, B i j * y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

private lemma connection_iter_zero {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) (k : ℕ) :
    (connection B)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, connection_zero]

private lemma connection_iter_ge {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) {p : ℕ}
    (h0 : ∀ y, (connection B)^[p] y = 0) {k : ℕ} (hk : p ≤ k) (y : Fin n → RatFunc F) :
    (connection B)^[k] y = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, h0, connection_iter_zero]

private lemma nat_factorial_ne_zero_ratFunc {F : Type*} [Field F] {p : ℕ}
    (hp : p.Prime) [CharP F p] {i : ℕ} (hi : i < p) :
    (i.factorial : RatFunc F) ≠ 0 := by
  have hndvd : ¬ p ∣ i.factorial := by
    induction i with
    | zero => exact hp.not_dvd_one
    | succ m ih =>
      rw [Nat.factorial_succ, hp.dvd_mul]
      push Not
      exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hi, ih (Nat.lt_of_succ_lt hi)⟩
  have hF : (i.factorial : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p _).mp hndvd
  intro h0
  apply hF
  have : algebraMap F (RatFunc F) (i.factorial : F) = 0 := by simpa using h0
  exact (algebraMap F (RatFunc F)).injective (this.trans (map_zero _).symm)

private def cartierProj {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) (p : ℕ) (y : Fin n → RatFunc F) :
    Fin n → RatFunc F :=
  ∑ i ∈ Finset.range p,
    (((-RatFunc.X) ^ i / (i.factorial : RatFunc F)) • (connection B)^[i] y)

private lemma connection_cartierProj {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) {p : ℕ} (hp : p.Prime) [CharP F p]
    (h0 : ∀ y, (connection B)^[p] y = 0) (y : Fin n → RatFunc F) :
    connection B (cartierProj B p y) = 0 := by
  unfold cartierProj
  rw [connection_sum]
  have hterm : ∀ i ∈ Finset.range p,
      connection B (((-RatFunc.X) ^ i / (i.factorial : RatFunc F)) • (connection B)^[i] y) =
      (if i = 0 then 0 else -(((-RatFunc.X) ^ (i - 1) / ((i - 1).factorial : RatFunc F)) •
        (connection B)^[i] y)) +
      ((-RatFunc.X) ^ i / (i.factorial : RatFunc F)) • (connection B)^[i + 1] y := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [connection_smul, ← Function.iterate_succ_apply' (connection B) i y]
    congr 1
    cases i with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ratDeriv_one, zero_smul,
        ↓reduceIte]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ratDeriv_div_natCast, ratDeriv_pow, ratDeriv_neg, ratDeriv_X]
      have hm1 : ((m + 1 : ℕ) : RatFunc F) ≠ 0 := by
        have hndvd : ¬ p ∣ (m + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hi
        have hF : ((m + 1 : ℕ) : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p _).mp hndvd
        intro h
        exact hF ((algebraMap F (RatFunc F)).injective (by simpa using h))
      have hfac : ((m + 1).factorial : RatFunc F) = ((m + 1 : ℕ) : RatFunc F) * (m.factorial : RatFunc F) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hcoef : ((m + 1 : ℕ) : RatFunc F) * (-RatFunc.X) ^ m * (-1) / ((m + 1).factorial : RatFunc F) =
          -((-RatFunc.X) ^ m / (m.factorial : RatFunc F)) := by
        rw [hfac]; field_simp [hm1]
      rw [Nat.add_sub_cancel, hcoef, neg_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hp_pos : 0 < p := hp.pos
  let g : ℕ → Fin n → RatFunc F := fun i =>
    ((-RatFunc.X) ^ (i - 1) / ((i - 1).factorial : RatFunc F)) • (connection B)^[i] y
  have hA : ∑ i ∈ Finset.range p, (if i = 0 then (0 : Fin n → RatFunc F) else -g i) =
      -∑ j ∈ Finset.range (p - 1), g (j + 1) := by
    have hsplit : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
    conv_lhs => rw [hsplit, Finset.sum_range_succ']
    simp [Finset.sum_neg_distrib]
  have hB : ∑ i ∈ Finset.range p, ((-RatFunc.X) ^ i / (i.factorial : RatFunc F)) • (connection B)^[i + 1] y =
      ∑ j ∈ Finset.range (p - 1), g (j + 1) := by
    have hsplit : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
    conv_lhs => rw [hsplit, Finset.sum_range_succ]
    have hlast : (connection B)^[p - 1 + 1] y = 0 := by
      rw [Nat.sub_add_cancel hp_pos]; exact h0 y
    rw [hlast, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  change (∑ i ∈ Finset.range p, if i = 0 then (0 : Fin n → RatFunc F) else -g i) +
    ∑ i ∈ Finset.range p, ((-RatFunc.X) ^ i / (i.factorial : RatFunc F)) • (connection B)^[i + 1] y = 0
  rw [hA, hB, neg_add_cancel]

private lemma sum_cartierProj_eq {F : Type*} [Field F] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (RatFunc F)) {p : ℕ} (hp : p.Prime) [CharP F p]
    (h0 : ∀ y, (connection B)^[p] y = 0) (y : Fin n → RatFunc F) :
    ∑ j ∈ Finset.range p,
      ((RatFunc.X ^ j / (j.factorial : RatFunc F)) • cartierProj B p ((connection B)^[j] y)) = y := by
  unfold cartierProj
  simp only [Finset.smul_sum, smul_smul, ← Function.iterate_add_apply]
  have hrew : ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range p,
      (RatFunc.X ^ j / (j.factorial : RatFunc F) * ((-RatFunc.X) ^ i / (i.factorial : RatFunc F))) •
        (connection B)^[i + j] y =
      ∑ m ∈ Finset.range p,
        (∑ a ∈ Finset.range (m + 1),
          (RatFunc.X ^ (m - a) / ((m - a).factorial : RatFunc F) *
            ((-RatFunc.X) ^ a / (a.factorial : RatFunc F)))) • (connection B)^[m] y := by
    rw [← Finset.sum_product']
    have hzero_ge : ∀ x ∈ Finset.range p ×ˢ Finset.range p, p ≤ x.2 + x.1 →
        (RatFunc.X ^ x.1 / (x.1.factorial : RatFunc F) *
          ((-RatFunc.X) ^ x.2 / (x.2.factorial : RatFunc F))) • (connection B)^[x.2 + x.1] y = 0 := by
      intro x _ hge
      rw [connection_iter_ge B h0 hge, smul_zero]
    rw [← Finset.sum_filter_of_ne (p := fun x => x.2 + x.1 < p) (fun x hx hne =>
      by_contra fun hlt => hne (hzero_ge x hx (not_lt.mp hlt)))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.2 + x.1) (t := Finset.range p)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext (by omega) h
    · intro a ha
      rw [Finset.mem_range] at ha hm
      refine ⟨(m - a, a), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hx1 : m - x.2 = x.1 := by omega
      rw [hx1, hx.2]
  rw [hrew]
  have hsingle : ∀ m ∈ Finset.range p, m ≠ 0 →
      (∑ a ∈ Finset.range (m + 1),
        (RatFunc.X ^ (m - a) / ((m - a).factorial : RatFunc F) *
          ((-RatFunc.X) ^ a / (a.factorial : RatFunc F)))) • (connection B)^[m] y = 0 := by
    intro m hm hm0
    rw [Finset.mem_range] at hm
    have hmfac : (m.factorial : RatFunc F) ≠ 0 := nat_factorial_ne_zero_ratFunc hp hm
    have hbin : ∑ a ∈ Finset.range (m + 1),
        (RatFunc.X ^ (m - a) / ((m - a).factorial : RatFunc F) *
          ((-RatFunc.X) ^ a / (a.factorial : RatFunc F))) = 0 := by
      have hmul : (m.factorial : RatFunc F) * ∑ a ∈ Finset.range (m + 1),
          (RatFunc.X ^ (m - a) / ((m - a).factorial : RatFunc F) *
            ((-RatFunc.X) ^ a / (a.factorial : RatFunc F))) =
          ((-RatFunc.X) + RatFunc.X) ^ m := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have ha_ne : (a.factorial : RatFunc F) ≠ 0 := nat_factorial_ne_zero_ratFunc hp (by omega)
        have hb_ne : ((m - a).factorial : RatFunc F) ≠ 0 := nat_factorial_ne_zero_ratFunc hp (by omega)
        have hch : (m.factorial : RatFunc F) =
            (m.choose a : RatFunc F) * (a.factorial : RatFunc F) * ((m - a).factorial : RatFunc F) := by
          have := congrArg (Nat.cast (R := RatFunc F)) (Nat.choose_mul_factorial_mul_factorial ham)
          simpa only [Nat.cast_mul] using this.symm
        rw [hch]; field_simp [ha_ne, hb_ne]
      rw [neg_add_cancel, zero_pow hm0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hmfac
    rw [hbin, zero_smul]
  rw [Finset.sum_eq_single 0 hsingle (fun h => False.elim (h (Finset.mem_range.mpr hp.pos)))]
  simp

private lemma exists_ratFunc_solution_of_goodAt {F : Type*} [Field F] {n : ℕ}
    {p : ℕ} (hp : p.Prime) [CharP F p]
    (B : Matrix (Fin n) (Fin n) (RatFunc F))
    (h0 : ∀ y : Fin n → RatFunc F, (connection B)^[p] y = 0) :
    ∃ Yrf : Matrix (Fin n) (Fin n) (RatFunc F), Yrf.det ≠ 0 ∧
      ∀ j, connection B (fun i => Yrf i j) = 0 := by
  let S : Set (Fin n → RatFunc F) := {w | connection B w = 0}
  have hspan : Submodule.span (RatFunc F) S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← sum_cartierProj_eq B hp h0 y]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (connection_cartierProj B hp h0 _)
  obtain ⟨I, hIS, hspanI, hliI⟩ := exists_linearIndependent (RatFunc F) S
  rw [hspan] at hspanI
  have hspanI' : ⊤ ≤ Submodule.span (RatFunc F) (Set.range ((↑) : I → Fin n → RatFunc F)) := by
    rw [Subtype.range_coe, hspanI]
  let bas := Basis.mk hliI hspanI'
  have : Finite I := Module.Finite.finite_basis bas
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = n := by
    have h1 := Module.finrank_eq_card_basis bas
    have h2 : Module.finrank (RatFunc F) (Fin n → RatFunc F) = n := by simp
    exact h1.symm.trans h2
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let b : Fin n → (Fin n → RatFunc F) := fun j => (e j : Fin n → RatFunc F)
  have hb_ker : ∀ j, connection B (b j) = 0 := fun j => hIS (e j).2
  have hb_li : LinearIndependent (RatFunc F) b := hliI.comp e e.injective
  let Yrf : Matrix (Fin n) (Fin n) (RatFunc F) := fun i j => b j i
  refine ⟨Yrf, ?_, hb_ker⟩
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hc0
  have hlin : ∑ j : Fin n, c j • b j = 0 := by
    ext i
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Yrf] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_comm] using hi
  exact funext (Fintype.linearIndependent_iff.mp hb_li c hlin)

private lemma poly_scale_entry {F : Type*} [Field F] {n p : ℕ} (hp : p.Prime)
    (Yrf : Matrix (Fin n) (Fin n) (RatFunc F)) (i j : Fin n) :
    let d : F[X] := ∏ ij : Fin n × Fin n, (Yrf ij.1 ij.2).denom
    let c : F[X] := ∏ kl ∈ Finset.univ.erase (i, j), (Yrf kl.1 kl.2).denom
    algebraMap F[X] (RatFunc F) ((Yrf i j).num * (d ^ (p - 1) * c)) =
      algebraMap F[X] (RatFunc F) (d ^ p) * Yrf i j := by
  intro d c
  have hdi : (Yrf i j).denom * c = d :=
    Finset.mul_prod_erase Finset.univ (fun kl : Fin n × Fin n => (Yrf kl.1 kl.2).denom)
      (Finset.mem_univ (i, j))
  have hdp : d ^ (p - 1) * c * (Yrf i j).denom = d ^ p := by
    rw [mul_assoc, mul_comm c, hdi, ← pow_succ, Nat.sub_add_cancel hp.pos]
  have hden0 : algebraMap F[X] (RatFunc F) (Yrf i j).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
  conv_rhs => rw [← RatFunc.num_div_denom (Yrf i j)]
  rw [mul_div_assoc', eq_div_iff hden0, ← map_mul, mul_assoc, hdp, map_mul, mul_comm]

private lemma exists_poly_solution_of_goodAt {F : Type*} [Field F] {n : ℕ}
    {p : ℕ} (hp : p.Prime) [CharP F p]
    {q : F[X]} (hq : q ≠ 0) (A : Matrix (Fin n) (Fin n) F[X])
    (h0 : ∀ y : Fin n → RatFunc F,
      (connection (systemMatrix (RingHom.id F) A q))^[p] y = 0) :
    ∃ Y : Matrix (Fin n) (Fin n) F[X], Y.det ≠ 0 ∧
      q • Y.map derivative = A * Y := by
  let B := systemMatrix (RingHom.id F) A q
  obtain ⟨Yrf, hYrf_det, hb_ker⟩ := exists_ratFunc_solution_of_goodAt hp B h0
  let d : F[X] := ∏ ij : Fin n × Fin n, (Yrf ij.1 ij.2).denom
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ij _ => RatFunc.denom_ne_zero _
  let Y : Matrix (Fin n) (Fin n) F[X] := fun i j =>
    (Yrf i j).num * (d ^ (p - 1) * ∏ kl ∈ Finset.univ.erase (i, j), (Yrf kl.1 kl.2).denom)
  have hY_eq : ∀ i j, algebraMap F[X] (RatFunc F) (Y i j) =
      algebraMap F[X] (RatFunc F) (d ^ p) * Yrf i j :=
    fun i j => poly_scale_entry hp Yrf i j
  refine ⟨Y, ?_, ?_⟩
  · intro hdet0
    have hmap_Y : Y.map (algebraMap F[X] (RatFunc F)) =
        algebraMap F[X] (RatFunc F) (d ^ p) • Yrf :=
      Matrix.ext fun i j => by simp [hY_eq i j]
    have hdet_rf : (Y.map (algebraMap F[X] (RatFunc F))).det = 0 := by
      rw [show Y.map (algebraMap F[X] (RatFunc F)) = (algebraMap F[X] (RatFunc F)).mapMatrix Y from rfl,
        ← RingHom.map_det, hdet0, map_zero]
    rw [hmap_Y, Matrix.det_smul, Fintype.card_fin] at hdet_rf
    have hdp0 : algebraMap F[X] (RatFunc F) (d ^ p) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero p hd_ne)
    exact hYrf_det ((mul_eq_zero.mp hdet_rf).resolve_left (pow_ne_zero n hdp0))
  · refine Matrix.ext fun i j => ?_
    apply RatFunc.algebraMap_injective F
    have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have hdp_deriv : rationalDerivative (algebraMap F[X] (RatFunc F) (d ^ p)) = 0 := by
      rw [ratDeriv_poly, Polynomial.derivative_pow]
      simp
    have hker := congrFun (hb_ker j) i
    simp only [connection, Pi.zero_apply, sub_eq_zero] at hker
    have hlhs : algebraMap F[X] (RatFunc F) ((q • Y.map derivative) i j) =
        algebraMap F[X] (RatFunc F) q * rationalDerivative (algebraMap F[X] (RatFunc F) (Y i j)) := by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, ratDeriv_poly]
    have hrhs : algebraMap F[X] (RatFunc F) ((A * Y) i j) =
        ∑ k : Fin n, algebraMap F[X] (RatFunc F) (A i k) *
          (algebraMap F[X] (RatFunc F) (d ^ p) * Yrf k j) := by
      simp only [Matrix.mul_apply, map_sum, map_mul, hY_eq]
    rw [hlhs, hrhs, hY_eq i j, ratDeriv_mul, hdp_deriv, zero_mul, zero_add, hker,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [B, systemMatrix, Polynomial.map_id]
    have hmulq : algebraMap F[X] (RatFunc F) q *
        (algebraMap F[X] (RatFunc F) (A i k) / algebraMap F[X] (RatFunc F) q) =
        algebraMap F[X] (RatFunc F) (A i k) := mul_div_cancel₀ _ hq0
    calc algebraMap F[X] (RatFunc F) q *
          (algebraMap F[X] (RatFunc F) (d ^ p) *
            (algebraMap F[X] (RatFunc F) (A i k) / algebraMap F[X] (RatFunc F) q * Yrf k j))
        = (algebraMap F[X] (RatFunc F) q *
            (algebraMap F[X] (RatFunc F) (A i k) / algebraMap F[X] (RatFunc F) q)) *
          (algebraMap F[X] (RatFunc F) (d ^ p) * Yrf k j) := by ac_rfl
      _ = algebraMap F[X] (RatFunc F) (A i k) *
          (algebraMap F[X] (RatFunc F) (d ^ p) * Yrf k j) := by rw [hmulq]

private lemma higher_mul_solution {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A Y : Matrix ι ι R[X]) (hY : q • Y.map derivative = A * Y) :
    ∀ m : ℕ, q ^ m • Y.map (derivative^[m]) = higher q A m * Y := by
  intro m
  induction m with
  | zero => simp [higher_zero]
  | succ k ih =>
    have hdiff : (q ^ k • Y.map (derivative^[k])).map derivative =
        (higher q A k * Y).map derivative := congrArg (Matrix.map · derivative) ih
    have hL : q • (q ^ k • Y.map (derivative^[k])).map derivative =
        q ^ (k + 1) • Y.map (derivative^[k + 1]) +
          ((k : R[X]) * derivative q) • (q ^ k • Y.map (derivative^[k])) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, smul_eq_mul,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Function.iterate_succ_apply',
        Polynomial.C_eq_natCast]
      cases k with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        ring
    have hR : q • (higher q A k * Y).map derivative =
        (q • (higher q A k).map derivative + higher q A k * A) * Y := by
      have hprod : (higher q A k * Y).map derivative =
          (higher q A k).map derivative * Y + higher q A k * Y.map derivative := by
        ext i j
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
          Polynomial.derivative_mul, Finset.sum_add_distrib]
      rw [hprod, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, hY, ← Matrix.mul_assoc,
        Matrix.add_mul]
    have heq := congrArg (q • ·) hdiff
    rw [hL, hR, ih] at heq
    have hgoal : q ^ (k + 1) • Y.map (derivative^[k + 1]) =
        (q • (higher q A k).map derivative + higher q A k * A) * Y -
          ((k : R[X]) * derivative q) • (higher q A k * Y) := eq_sub_of_add_eq heq
    rw [hgoal, higher_succ]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul]
    abel

private lemma iterate_derivative_charP {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p]
    (f : F[X]) : derivative^[p] f = 0 := by
  ext k
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero, nsmul_eq_mul]
  have hdvd : p ∣ (k + p).descFactorial p := by
    have h1 : p.factorial ∣ (k + p).descFactorial p := Nat.factorial_dvd_descFactorial (k + p) p
    exact (Nat.dvd_factorial hp.pos le_rfl).trans h1
  have hz : (((k + p).descFactorial p : ℕ) : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).mpr hdvd
  rw [hz, zero_mul]

private lemma higher_map_ringHom {R S ι : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [DecidableEq ι] (f : R →+* S) (q : R[X]) (A : Matrix ι ι R[X]) (m : ℕ) :
    (higher q A m).map (Polynomial.map f) = higher (q.map f) (A.map (Polynomial.map f)) m := by
  induction m with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [higher_zero, h]
  | succ k ih =>
    ext i j
    simp only [higher_succ, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_sum, Polynomial.map_natCast]
    have hih : ∀ a b, (higher q A k a b).map f = higher (q.map f) (A.map (Polynomial.map f)) k a b :=
      fun a b => congrFun (congrFun ih a) b
    simp only [← Polynomial.derivative_map, hih]

private lemma eventually_notMem_ideal {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ P : Ideal (𝓞 K), I ≤ P → (p : 𝓞 K) ∈ P → P = ⊤ := by
  filter_upwards [eventually_gt_atTop I.absNorm] with p h hp P hP hm
  obtain ⟨u, v, e⟩ := (Nat.coprime_of_lt_prime (Ideal.absNorm_eq_zero_iff.not.mpr hI) h hp).cast (R := 𝓞 K)
  exact P.eq_top_iff_one.mpr (e ▸ add_mem (P.mul_mem_left u hm) (P.mul_mem_left v (hP I.absNorm_mem)))

private lemma eventually_dvd_of_maximal {K : Type*} [Field K] [NumberField K] :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : 𝓞 K,
      (∀ P : Ideal (𝓞 K), P.IsMaximal → (p : 𝓞 K) ∈ P → x ∈ P) → (p : 𝓞 K) ∣ x := by
  let _ := FractionRing.liftAlgebra ℤ (FractionRing (𝓞 K))
  filter_upwards [eventually_notMem_ideal (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))] with p h hp x hx
  have : Fact p.Prime := ⟨hp⟩
  have sq : Squarefree (Ideal.span {(p : 𝓞 K)}) := fun P hP => Ideal.isUnit_iff.mpr <| h hp P
    (Ideal.le_of_dvd (by
      simpa using pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) P 2
        (by simpa using hp.ne_zero) (by simpa [Ideal.map_span, sq] using hP)))
    (Ideal.dvd_span_singleton.mp (dvd_of_mul_left_dvd hP))
  obtain ⟨n, hn⟩ : x ∈ (Ideal.span {(p : 𝓞 K)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun P hP => hx P
      (hP.2.isMaximal (ne_bot_of_le_ne_bot (by simpa using hp.ne_zero) hP.1))
      (hP.1 (Ideal.mem_span_singleton_self _))
  exact Ideal.mem_span_singleton.mp (Ideal.dvd_span_singleton.mp
    (sq.isRadical n _ (by rwa [Ideal.span_singleton_pow, Ideal.dvd_span_singleton])))

private lemma zeroCurvature_of_goodAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (num : Matrix (Fin n) (Fin n) (𝓞 K)[X]) (den : (𝓞 K)[X])
    (hgood : ∀ᶠ v in cofinite, goodAt num den v) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p ≥ p₀ → p.Prime → ZeroCurvature den num p := by
  have hbad_fin : {v : HeightOneSpectrum (𝓞 K) | ¬ goodAt num den v}.Finite :=
    eventually_cofinite.mp hgood
  have hbad_ev : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ v : HeightOneSpectrum (𝓞 K), ¬ goodAt num den v → (p : 𝓞 K) ∉ v.asIdeal := by
    have h1 := hbad_fin.eventually_all.mpr fun v _ => eventually_notMem_ideal v.ne_bot
    filter_upwards [h1] with p hp hpr v hv hmem
    exact v.isMaximal.ne_top (hp v hv hpr v.asIdeal le_rfl hmem)
  refine eventually_atTop.mp ?_
  filter_upwards [hbad_ev, eventually_dvd_of_maximal (K := K)] with p hbad hdvd hp i j k
  refine hdvd hp _ fun P hP hpmem => ?_
  have hPne : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, hPne⟩
  have hgv : goodAt num den v := by
    by_contra hng
    exact hbad hp v hng hpmem
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hchar : CharP (𝓞 K ⧸ v.asIdeal) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hpmem)
  have hrc : ringChar (𝓞 K ⧸ v.asIdeal) = p := ringChar.eq (𝓞 K ⧸ v.asIdeal) p
  obtain ⟨hq_ne, hiter⟩ := hgv
  rw [hrc] at hiter
  have hsys_eq : systemMatrix (RingHom.id (𝓞 K ⧸ v.asIdeal))
      (num.map (Polynomial.map (Ideal.Quotient.mk v.asIdeal)))
      (den.map (Ideal.Quotient.mk v.asIdeal)) =
      systemMatrix (Ideal.Quotient.mk v.asIdeal) num den := by
    ext a b; simp [systemMatrix]
  rw [← hsys_eq] at hiter
  obtain ⟨Y, hYdet, hYsol⟩ := exists_poly_solution_of_goodAt hp hq_ne _ hiter
  have hmul := higher_mul_solution _ _ Y hYsol p
  have hzeroY : Y.map (derivative^[p]) = 0 := by
    ext a b; simp [iterate_derivative_charP hp]
  rw [hzeroY, smul_zero] at hmul
  have hadj := congrArg (· * Y.adjugate) hmul.symm
  rw [zero_mul, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at hadj
  have hhigh0 : higher (den.map (Ideal.Quotient.mk v.asIdeal))
      (num.map (Polynomial.map (Ideal.Quotient.mk v.asIdeal))) p = 0 := by
    refine Matrix.ext fun a b => ?_
    have hab := congrFun (congrFun hadj a) b
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab
    exact (mul_eq_zero.mp hab).resolve_left hYdet
  have hmap_high := congrFun (congrFun (higher_map_ringHom (Ideal.Quotient.mk v.asIdeal) den num p) i) j
  rw [hhigh0, Matrix.map_apply, Matrix.zero_apply] at hmap_high
  have hcoeff := congrArg (fun f : (𝓞 K ⧸ v.asIdeal)[X] => f.coeff k) hmap_high
  rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
  exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

private lemma deriv_ratFunc_of_deriv_X {K L : Type} [Field K] [Field L]
    [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    (D : Derivation K L L) (hDX : D (algebraMap (RatFunc K) L RatFunc.X) = 1) :
    ∀ f : RatFunc K,
      D (algebraMap (RatFunc K) L f) = algebraMap (RatFunc K) L (rationalDerivative f) := by
  have hpoly : ∀ p : K[X],
      D (algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) p)) =
        algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) p.derivative) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | monomial m c =>
      have hmon : algebraMap K[X] (RatFunc K) (monomial m c) =
          algebraMap K (RatFunc K) c * RatFunc.X ^ m := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X]
        rfl
      rw [hmon, map_mul, map_pow, ← IsScalarTower.algebraMap_apply K (RatFunc K) L c,
        D.leibniz, D.map_algebraMap, smul_zero, add_zero, D.leibniz_pow, hDX,
        Polynomial.derivative_monomial]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_X, map_natCast]
        have hc : algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (C c)) = algebraMap K L c := by
          change algebraMap (RatFunc K) L (algebraMap K (RatFunc K) c) = algebraMap K L c
          rw [← IsScalarTower.algebraMap_apply K (RatFunc K) L]
        rw [hc]
        ring
  intro f
  have hdenK : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hden0 : algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) f.denom) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc K) L).injective).mpr hdenK
  have hEq0 : f * algebraMap K[X] (RatFunc K) f.denom = algebraMap K[X] (RatFunc K) f.num := by
    conv_lhs => arg 1; rw [← RatFunc.num_div_denom f]
    exact div_mul_cancel₀ _ hdenK
  have hEq : algebraMap (RatFunc K) L f *
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) f.denom) =
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) f.num) := by
    rw [← map_mul, hEq0]
  have hD := congrArg D hEq
  rw [D.leibniz, hpoly f.denom, hpoly f.num] at hD
  have hmul : D (algebraMap (RatFunc K) L f) *
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) f.denom) ^ 2 =
      algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
        (f.num.derivative * f.denom - f.num * f.denom.derivative)) := by
    simp only [map_sub, map_mul]
    rw [← hEq]
    linear_combination (algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) f.denom)) * hD
  unfold rationalDerivative
  rw [map_div₀, map_pow, eq_div_iff (pow_ne_zero 2 hden0)]
  exact hmul

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ)
    (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀ : ℕ, ∀ p : ℕ, p ≥ p₀ → p.Prime → ∀ i j k,
      (p : 𝓞 K) ∣ (Nat.rec (motive := fun _ => Matrix (Fin r) (Fin r) (𝓞 K)[X]) 1
        (fun n M => q • M.map derivative - ((n : (𝓞 K)[X]) * derivative q) • M + M * A) p i j).coeff k) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      (∀ i, (taylor a (q.map (algebraMap (𝓞 K) L)) : L⟦X⟧) * PowerSeries.derivative (R := L) (y i) =
        ∑ j, (taylor a ((A i j).map (algebraMap (𝓞 K) L)) : L⟦X⟧) * y j) →
      ∀ i, IsAlgebraic L[X] (y i)

def H2 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (r : ℕ)
    (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀ : ℕ, ∀ p : ℕ, p ≥ p₀ → p.Prime → ∀ i j k,
      (p : 𝓞 K) ∣ (Nat.rec (motive := fun _ => Matrix (Fin r) (Fin r) (𝓞 K)[X]) 1
        (fun n M => q • M.map derivative - ((n : (𝓞 K)[X]) * derivative q) • M + M * A) p i j).coeff k) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      (∀ i, (taylor a (q.map (algebraMap (𝓞 K) L)) : L⟦X⟧) * PowerSeries.derivative (R := L) (y i) =
        ∑ j, (taylor a ((A i j).map (algebraMap (𝓞 K) L)) : L⟦X⟧) * y j) →
      ∀ i, IsAlgebraic L[X] (y i)) →
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ)
    (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀ : ℕ, ∀ p : ℕ, p ≥ p₀ → p.Prime → ∀ i j k,
      (p : 𝓞 K) ∣ (Nat.rec (motive := fun _ => Matrix (Fin r) (Fin r) (𝓞 K)[X]) 1
        (fun n M => q • M.map derivative - ((n : (𝓞 K)[X]) * derivative q) • M + M * A) p i j).coeff k) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra (RatFunc K) F)
      (_ : IsScalarTower K (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation K F F) (Y : Matrix (Fin r) (Fin r) F),
      let x := algebraMap (RatFunc K) F RatFunc.X
      D x = 1 ∧ IsUnit Y ∧ aeval x q • Y.map D = A.map (aeval x) * Y

theorem main : H1 → H2 → OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1.H2 := by
  intro h1 h2 K _ _ _ _ n _ num den _ hden _ hgood
  have hzero : ∃ p₀ : ℕ, ∀ p : ℕ, p ≥ p₀ → p.Prime → ZeroCurvature den num p :=
    zeroCurvature_of_goodAt num den hgood
  obtain ⟨F, _, _, _, _, _, D, Y, hDX, hYunit, hYeq⟩ := h2 h1 K n den num hden hzero
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D, deriv_ratFunc_of_deriv_X D hDX, Y, (Matrix.isUnit_iff_isUnit_det Y).mp hYunit |>.ne_zero, ?_⟩
  have hq_map : ∀ p : (𝓞 K)[X],
      aeval (algebraMap (RatFunc K) F RatFunc.X) p =
        algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) (p.map (algebraMap (𝓞 K) K))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h1p h2p => simp only [map_add, Polynomial.map_add, h1p, h2p]
    | monomial m c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        RatFunc.algebraMap_X]
      congr 1
      change algebraMap (𝓞 K) F c =
        algebraMap (RatFunc K) F (algebraMap K (RatFunc K) (algebraMap (𝓞 K) K c))
      rw [← IsScalarTower.algebraMap_apply K (RatFunc K) F,
        ← IsScalarTower.algebraMap_apply (𝓞 K) K F]
  have hdenK : den.map (algebraMap (𝓞 K) K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hden
  have hdenF : aeval (algebraMap (RatFunc K) F RatFunc.X) den ≠ 0 := by
    rw [hq_map den]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr (RatFunc.algebraMap_ne_zero hdenK)
  intro i j
  have hij := congrFun (congrFun hYeq i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, smul_eq_mul] at hij
  have hmul : aeval (algebraMap (RatFunc K) F RatFunc.X) den * D (Y i j) =
      aeval (algebraMap (RatFunc K) F RatFunc.X) den *
        ∑ k, algebraMap (RatFunc K) F (systemMatrix (algebraMap (𝓞 K) K) num den i k) * Y k j := by
    rw [hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [systemMatrix, map_div₀, ← hq_map]
    field_simp [hdenF]
  exact mul_left_cancel₀ hdenF hmul

end OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R2
