import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
namespace OAI
open scoped BigOperators
namespace TPC
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qav (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)
lemma QiM (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ Qav S) : 0 < u := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  exact prod_pos (fun p hp => (hS p ((mem_powerset.mp hU) hp)).pos)
lemma Qcv (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ Qav S) : u.primeFactors ⊆ S := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  have hUS : U ⊆ S := mem_powerset.mp hU
  rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp))]
  exact hUS
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
def positivePrefix (u : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ v ∈ Finset.range Y, u (v + 1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0
lemma Qee {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]
lemma QiA {D : ℕ} [NeZero D] (A r : ZMod D) :
    residueCount A D r = 1 := by
  unfold residueCount
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin D ≃ ZMod D :=
    { toFun := fun i => (i.val : ZMod D)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  change (∑ i : Fin D, (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0) (e i)) = 1
  rw [e.sum_comp (fun z : ZMod D => if A + z = r then (1 : ℕ) else 0)]
  have htest (j : ZMod D) : A + j = r ↔ j = r - A := by
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      simpa [add_comm] using h
    · intro h
      rw [h]
      ring
  simp_rw [htest]
  simp
lemma Qiz {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, Qee, ih, QiA]
lemma QiB {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
    (hN : N ≤ D) : residueCount A N r = if (r - A).val < N then 1 else 0 := by
  unfold residueCount
  have htest (j : ℕ) (hj : j ∈ Finset.range N) :
      A + (j : ZMod D) = r ↔ j = (r - A).val := by
    have hjD : j < D := (Finset.mem_range.mp hj).trans_le hN
    constructor
    · intro h
      have heq : (j : ZMod D) = r - A := by
        apply eq_sub_iff_add_eq.mpr
        simpa [add_comm] using h
      have hv := congrArg ZMod.val heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hjD] using hv
    · intro h
      rw [h, ZMod.natCast_zmod_val]
      ring
  calc
    (∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0) =
        ∑ j ∈ Finset.range N, if j = (r - A).val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [htest j hj]
    _ = if (r - A).val < N then 1 else 0 := by simp
theorem Qiy {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := Qee A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, Qiz] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    QiB A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem Qix {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    |(residueCount A N r : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have hD : (0 : ℝ) < D := by exact_mod_cast NeZero.pos D
  have hrem₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) := by positivity
  have hrem₁ : ((N % D : ℕ) : ℝ) < D := by exact_mod_cast Nat.mod_lt N (NeZero.pos D)
  have hdiv₀ : (0 : ℝ) ≤ ((N % D : ℕ) : ℝ) / D := div_nonneg hrem₀ hD.le
  have hdiv₁ : ((N % D : ℕ) : ℝ) / D < 1 := (div_lt_one hD).mpr hrem₁
  have hquot : (N : ℝ) / D = (N / D : ℕ) + ((N % D : ℕ) : ℝ) / D := by
    have hN : (N : ℝ) = (D : ℝ) * (N / D : ℕ) + (N % D : ℕ) := by
      exact_mod_cast (Nat.div_add_mod N D).symm
    apply (div_eq_iff hD.ne').mpr
    field_simp
    nlinarith [hN]
  rw [Qiy, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def Qbi {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N
lemma QiD {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |Qbi A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : Qbi A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold Qbi
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (Qix A r N) hN'.le
noncomputable def Qcf {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |Qbi A N r - 1 / (D : ℝ)|) / 2
theorem QiE {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : Qcf A N ≤ (D : ℝ) / (2 * N) := by
  unfold Qcf
  have hsum : (∑ r : ZMod D, |Qbi A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |Qbi A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => QiD A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert! this using 1
  ring
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
noncomputable def QbR {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2
noncomputable def kernelTransport {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (y : β) : ℝ :=
  ∑ x, f x * K x y
lemma Qg5 {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * QbR f g := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x, (f x * u x - g x * u x)| = |∑ x, (f x - g x) * u x| := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ ∑ x, |(f x - g x) * u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |f x - g x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu x)
    _ = 2 * QbR f g := by unfold QbR; ring
noncomputable def QaW {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : ℝ :=
  (∑ j, if F x j = y then (1 : ℝ) else 0) / Fintype.card J
instance QjR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
noncomputable def QbC {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) : ℝ :=
  Qbi A N ((ZMod.prodEquivPi s hcop).symm r)
noncomputable def crtUniform {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (_r : ∀ i, ZMod (s i)) : ℝ := 1 / (∏ i, s i : ℕ)
lemma Qf4 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    QbC s hcop A N r =
      (∑ j ∈ Finset.range N,
        if ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r
          then (1 : ℝ) else 0) / N := by
  unfold QbC Qbi residueCount
  rw [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have heq : A + (j : ZMod (∏ i, s i)) = (ZMod.prodEquivPi s hcop).symm r ↔
      ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r :=
    (ZMod.prodEquivPi s hcop).toEquiv.eq_symm_apply
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, heq]
lemma Qf6 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) :
    QbR (QbC s hcop A N) (crtUniform s) =
      Qcf A N := by
  unfold QbR QbC crtUniform Qcf
  congr 1
  exact (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp
    (fun z => |Qbi A N z - 1 / (∏ i, s i : ℕ)|)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure FiniteLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1
namespace FiniteLaw
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
noncomputable def average (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x
noncomputable def probability (μ : FiniteLaw α) (E : α → Prop) : ℝ := by
  classical
  exact μ.average (fun x => if E x then 1 else 0)
@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
lemma average_sum (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]
noncomputable def product (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, μ.total, ν.total]
noncomputable def independent [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma Qhd [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
def ModFivePrime (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def modFiveDensity (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4
noncomputable def Qa7 (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)
noncomputable def QdW (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, QdW one p
noncomputable def Qb6 (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  Qa7 one x \ E
noncomputable def QbD (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Qb6 E one x, Real.log p
def Qaq : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))
lemma QhI (one : Bool) (x : ℝ) :
    modFiveTheta one x = ∑ p ∈ Qa7 one x, Real.log p := by
  simp [modFiveTheta, Qa7, QdW, sum_filter]
lemma QhH {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ Qa7 one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2
lemma log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
lemma Qgl (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |QbD E one x - modFiveTheta one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [QhI]
  have he : QbD E one x -
      (∑ p ∈ Qa7 one x, Real.log p) =
      -(∑ p ∈ Qa7 one x ∩ E, Real.log p) := by
    unfold QbD Qb6
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : Qa7 one x ∩ E ⊆ Qa7 one x)
    rw [sdiff_inter_self_left] at hs
    linarith
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg (fun p _ => log_nat_nonneg p))]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => log_nat_nonneg p)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def QaH (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
theorem QfF (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (QaH c b - α * b) -
      f a * (QaH c a - α * a) -
      ∫ t in a..b, deriv f t * (QaH c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * QaH c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * QaH c b - f a * QaH c a -
      ∫ t in a..b, deriv f t * QaH c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (QaH c t - α * t)) =
      (∫ t in a..b, deriv f t * QaH c t) -
        α * (∫ t in a..b, deriv f t * t) := by
    simp only [mul_sub, show ∀ t, deriv f t * (α * t) = α * (deriv f t * t) by
      intro t; ring]
    rw [intervalIntegral.integral_sub hsum (hdmain.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [herr, hAbel]
  linear_combination -α * hparts
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
@[simp] lemma Qcx {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAverage (fun _ : α => c) = c := by simp [uniformAverage]
lemma Qch {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : uniformAverage (fun x => f (e x)) = uniformAverage f := by
  unfold uniformAverage
  rw [e.sum_comp, Fintype.card_congr e]
lemma Qcy {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformAverage (fun x : α × β => f x.1 x.2) =
      uniformAverage (fun x => uniformAverage (f x)) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type', Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring
lemma Qew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (S : Finset ι)
    (f : (∀ i : S, β i) → ℝ) :
    uniformAverage (fun x : ∀ i, β i => f (fun i : S => x i)) = uniformAverage f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) β
  calc
    _ = uniformAverage (fun x : (∀ i : S, β i) × (∀ i : {i // i ∉ S}, β i) => f x.1) :=
      Qch e (fun x => f x.1)
    _ = uniformAverage f := by
      rw [Qcy (fun (x : ∀ i : S, β i)
        (_y : ∀ i : {i // i ∉ S}, β i) => f x)]
      simp only [Qcx]
lemma QeF {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |uniformAverage f| ≤ 1 := by
  unfold uniformAverage
  rw [abs_div, show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    |∑ x, f x| / (Fintype.card α : ℝ) ≤
        (∑ x, |f x|) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (∑ _x : α, (1 : ℝ)) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hf x)) (Nat.cast_nonneg _)
    _ ≤ 1 := by simp [div_self_le_one]
lemma Qf5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, QbC s hcop A N r * F r) =
      uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) := by
  simp_rw [Qf4, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => F (ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))))) N).symm
lemma QdA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, crtUniform s r * F r) = uniformAverage F := by
  unfold crtUniform uniformAverage
  rw [← Finset.mul_sum]
  simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  ring
theorem Qf7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → ℝ) (hF : ∀ r, |F r| ≤ 1) :
    |uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) -
      uniformAverage F| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  have h := Qg5 (QbC s hcop A N) (crtUniform s) F hF
  rw [Qf5, QdA] at h
  calc
    _ ≤ 2 * QbR (QbC s hcop A N) (crtUniform s) := h
    _ = 2 * Qcf A N := by rw [Qf6]
    _ ≤ 2 * ((∏ i, s i : ℕ) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (QiE A N hN) (by norm_num)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev CrudeWordCode (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qg2 (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
    Real.exp (-c * Real.sqrt (Real.log x)) ≤ 24 / (c ^ 4 * Real.log x ^ 2) := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hsq := Real.sq_sqrt hl.le
  have hpow : (c * Real.sqrt (Real.log x)) ^ 4 = c ^ 4 * Real.log x ^ 2 := by
    calc
      _ = c ^ 4 * ((Real.sqrt (Real.log x)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsq]
  have he := Real.pow_div_factorial_le_exp (c * Real.sqrt (Real.log x))
    (mul_nonneg hc.le (Real.sqrt_nonneg (Real.log x))) 4
  norm_num at he
  rw [hpow] at he
  have hmul := mul_le_mul_of_nonneg_right he
    (Real.exp_pos (-c * Real.sqrt (Real.log x))).le
  have hexp : Real.exp (c * Real.sqrt (Real.log x)) *
      Real.exp (-c * Real.sqrt (Real.log x)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp] at hmul
  apply (le_div_iff₀ (by positivity : 0 < c ^ 4 * Real.log x ^ 2)).mpr
  nlinarith [hmul]
lemma Qhw (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hh := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith
theorem Qaq.log_error (hP : Qaq) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |modFiveTheta one x - modFiveDensity one * x| ≤ K * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨24 * C / c ^ 4, by positivity, fun one x hx => ?_⟩
  apply (h one x hx).trans
  have hh := mul_le_mul_of_nonneg_left (Qg2 c x hc (by linarith))
    (mul_nonneg hC (by linarith : 0 ≤ x))
  convert! hh using 1
  ring
theorem Qaq.Qgm (hP : Qaq) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |QbD E one x - modFiveDensity one * x| ≤
        K * x / Real.log x ^ 2 := by
  obtain ⟨K, hK, h⟩ := hP.log_error
  let D : ℝ := ∑ p ∈ E, Real.log p
  have hD : 0 ≤ D := sum_nonneg (fun p _ => log_nat_nonneg p)
  refine ⟨K + 2 * D, by positivity, fun one x hx => ?_⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hd : D ≤ 2 * D * x / Real.log x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    have hh := mul_le_mul_of_nonneg_left (Qhw x (by linarith)) hD
    nlinarith [hh]
  calc
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| + D := by
      calc
        _ = |(modFiveTheta one x - modFiveDensity one * x) +
            (QbD E one x - modFiveTheta one x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (Qgl E one x)
    _ ≤ K * x / Real.log x ^ 2 + 2 * D * x / Real.log x ^ 2 :=
      add_le_add (h one x hx) hd
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def reciprocalLog (x : ℝ) : ℝ := x⁻¹ / Real.log x
lemma QcR {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
lemma Qed (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |reciprocalLog x * E| ≤ K / Real.log x := by
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [abs_mul, abs_of_nonneg (by unfold reciprocalLog; positivity)]
  calc
    _ ≤ reciprocalLog x * (K * x / Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_left hE (by unfold reciprocalLog; positivity)
    _ = K / Real.log x ^ 3 := by unfold reciprocalLog; field_simp
    _ ≤ K / Real.log x := by
      apply div_le_div_of_nonneg_left hK hlp
      nlinarith [sq_nonneg (Real.log x - 1)]
lemma Qiv (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |deriv reciprocalLog x * E| ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(QcR hx).deriv, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ ((Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) *
        (K * x / Real.log x ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < x * Real.log x ^ 4)).mp
      field_simp
      nlinarith [sq_nonneg (Real.log x - 1), mul_nonneg hK (sq_nonneg (Real.log x - 1))]
theorem Qiw (c : ℕ → ℝ) (α K a b : ℝ) (hK : 0 ≤ K)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |QaH c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog n * c n) -
      α * (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 4 * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hb1 : 1 < b := ha1.trans_le hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hla : 1 ≤ Real.log a := by
    simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ reciprocalLog x :=
    fun x hx => (QcR (hx1 x hx)).differentiableAt
  have hxn : ∀ x ∈ Set.Icc a b, x ≠ 0 :=
    fun x hx => (zero_lt_one.trans (hx1 x hx)).ne'
  have hln : ∀ x ∈ Set.Icc a b, Real.log x ≠ 0 :=
    fun x hx => (Real.log_pos (hx1 x hx)).ne'
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  have hdf : ContinuousOn (deriv reciprocalLog) (Set.Icc a b) := by
    apply ContinuousOn.congr (f := fun x => -(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2))
    · exact (hclog.add continuousOn_const).neg.div
        ((continuousOn_id.pow 2).mul (hclog.pow 2))
        (fun x hx => mul_ne_zero (pow_ne_zero 2 (hxn x hx)) (pow_ne_zero 2 (hln x hx)))
    · intro x hx
      exact (QcR (hx1 x hx)).deriv
  have hAbel := QfF c α a b ha0.le hab reciprocalLog hf hdf
  rw [show (∫ t in a..b, reciprocalLog t) =
      Real.log (Real.log b) - Real.log (Real.log a) from
    integral_inv_div_log ha1 hb1] at hAbel
  have hg : IntervalIntegrable (fun x : ℝ => 2 * K * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ hxn).div (hclog.pow 2)
      (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (2 * K)
  have hi : |∫ x in a..b, deriv reciprocalLog x * (QaH c x - α * x)| ≤
      2 * K / Real.log a := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact Qiv K x _ hK (hx1 x ⟨hx.1.le, hx.2⟩)
          (hlx x ⟨hx.1.le, hx.2⟩) (hE x ⟨hx.1.le, hx.2⟩))) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hbound
    apply hbound.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * K) hbnonneg]
  have hA := Qed K a _ hK ha0 hla (hE a ⟨le_rfl, hab⟩)
  have hB := Qed K b _ hK (zero_lt_one.trans hb1)
    (hlx b ⟨hab, le_rfl⟩) (hE b ⟨hab, le_rfl⟩)
  have hBA : K / Real.log b ≤ K / Real.log a :=
    div_le_div_of_nonneg_left hK hlap (Real.log_le_log ha0 hab)
  rw [hAbel]
  calc
    _ ≤ |reciprocalLog b * (QaH c b - α * b)| +
        |reciprocalLog a * (QaH c a - α * a)| +
        |∫ t in a..b, deriv reciprocalLog t * (QaH c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ K / Real.log a + K / Real.log a + 2 * K / Real.log a :=
      add_le_add (add_le_add (hB.trans hBA) hA) hi
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
def joinCoordinates (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
namespace FiniteLaw
variable [Fintype A]
lemma QdL (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (independent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold probability
  calc
    _ = (independent μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (independent μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := Qhd μ (fun i x => if E i x then 1 else 0)
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC.FiniteLaw
open Finset
open scoped Classical
variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
lemma average_fibers (μ : FiniteLaw α) (g : α → β) (F : β → ℝ) :
    μ.average (fun x => F (g x)) = ∑ y, μ.probability (fun x => g x = y) * F y := by
  calc
    _ = μ.average (fun x => ∑ y, if g x = y then F y else 0) := by
      congr 1
      funext x
      simp
    _ = _ := by
      rw [average_sum]
      apply sum_congr rfl
      intro y _
      simp [average, probability, sum_mul, mul_ite, ite_mul]
lemma Qhc [DecidableEq ι] (μ : ι → FiniteLaw α)
    (ν : ι → FiniteLaw β) (g : ι → α → β)
    (hg : ∀ i y, (μ i).probability (fun x => g i x = y) = (ν i).weight y)
    (F : (ι → β) → ℝ) :
    (independent μ).average (fun x => F (fun i => g i (x i))) =
      (independent ν).average F := by
  rw [average_fibers]
  unfold average
  apply sum_congr rfl
  intro y _
  congr 1
  have he : (fun x : ι → α => (fun i => g i (x i)) = y) =
      (fun x => ∀ i, g i (x i) = y i) := by
    funext x
    exact propext funext_iff
  rw [he, QdL μ (fun i x => g i x = y i)]
  simp only [hg, independent]
end TPC.FiniteLaw
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QbQ (E : Finset ℕ) (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p ∧ p ∉ E then Real.log p else 0
lemma Qh2 (E : Finset ℕ) (one : Bool) (x : ℝ) :
    QaH (QbQ E one) x =
      QbD E one x := by
  unfold QaH QbD Qb6
    Qa7 QbQ
  rw [sdiff_eq_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : ModFivePrime one p <;> by_cases he : p ∈ E <;> simp [h, he]
noncomputable def Qa1 (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)
lemma QhF {E : Finset ℕ} {one : Bool} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ Qa1 E one a b ↔
      a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ ModFivePrime one p ∧ p ∉ E := by
  simp only [Qa1, mem_filter, mem_Ioc]
  rw [Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto
lemma QhG (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ Qa1 E one a b, 1 / (p : ℝ)) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog p * QbQ E one p := by
  rw [Qa1, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    rw [if_pos hs]
    unfold QbQ
    rw [if_pos hs]
    unfold reciprocalLog
    field_simp
  · simp [QbQ, hs]
theorem Qaq.band_error (hP : Qaq) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (A B : ℝ), 1 ≤ A → A ≤ B →
      |(∑ p ∈ Qa1 E one (Real.exp A) (Real.exp B), 1 / (p : ℝ)) -
          modFiveDensity one * (Real.log B - Real.log A)| ≤ 4 * K / A := by
  obtain ⟨K, hK, h⟩ := hP.Qgm E
  refine ⟨K, hK, fun one A B hA hAB => ?_⟩
  rw [QhG]
  have hh := Qiw (QbQ E one) (modFiveDensity one)
    K (Real.exp A) (Real.exp B) hK (Real.exp_le_exp.mpr hA)
      (Real.exp_le_exp.mpr hAB) (fun x hx => by
        rw [Qh2]
        apply h one x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans ((Real.exp_le_exp.mpr hA).trans hx.1))
  simpa only [Real.log_exp] using hh
theorem Qaq.QfD (hP : Qaq)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      W ≤ (∑ p ∈ Qa1 E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ∧
      (∑ p ∈ Qa1 E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨K, hK, h⟩ := hP.band_error E
  refine ⟨max 1 (8 * K / W), le_max_left _ _, fun A hA => ?_⟩
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  have hB : A ≤ A * Real.exp (6 * W) := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ 6 * W)) hA0.le
    simpa only [mul_one] using hh
  have hmass := h true A (A * Real.exp (6 * W)) hA1 hB
  have he : Real.log (A * Real.exp (6 * W)) - Real.log A = 6 * W := by
    rw [Real.log_mul hA0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [he] at hmass
  have hsmall : 4 * K / A ≤ W / 2 := by
    have hh := (div_le_iff₀ hW).mp ((le_max_right 1 (8 * K / W)).trans hA)
    apply (div_le_iff₀ hA0).mpr
    nlinarith [hh]
  have hh := abs_le.mp hmass
  norm_num [modFiveDensity] at hh
  simp only [one_div]
  constructor <;> linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qag (A W : ℝ) (i : ℕ) : ℝ :=
  A * Real.exp (6 * W * i)
noncomputable def QaE (E : Finset ℕ) (A W : ℝ) (i : ℕ) : Finset ℕ :=
  Qa1 E true (Real.exp (Qag A W i))
    (Real.exp (Qag A W (i + 1)))
noncomputable def Qam (E : Finset ℕ) (L : ℝ) : Finset ℕ :=
  Qb6 E false (Real.exp L)
lemma Qd9 (A W : ℝ) : Qag A W 0 = A := by
  simp [Qag]
lemma Qd8 (A W : ℝ) (i : ℕ) :
    Qag A W (i + 1) = Qag A W i * Real.exp (6 * W) := by
  unfold Qag
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  ring
lemma Qcd (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Monotone (Qag A W) := by
  intro i j hij
  unfold Qag
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
lemma Qa0 {E : Finset ℕ} {A W : ℝ} {i p : ℕ}
    (hp : p ∈ QaE E A W i) :
    p.Prime ∧ p % 5 = 1 ∧ p ∉ E ∧
      Qag A W i < Real.log p ∧
      Real.log p ≤ Qag A W (i + 1) := by
  obtain ⟨hlo, hhi, hs, he⟩ := (QhF (Real.exp_pos _).le
    (Real.exp_pos _).le).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hs.1.pos
  refine ⟨hs.1, hs.2, he, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp0 hhi
lemma Qfv (E : Finset ℕ) (A W : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Pairwise (fun i j => Disjoint (QaE E A W i) (QaE E A W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := Qa0 hpi
  have hj := Qa0 hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := Qcd A W hA hW (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hh := Qcd A W hA hW (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2.2.2, hi.2.2.2.1]
lemma QfE (E : Finset ℕ) (A W L : ℝ) (i : ℕ) :
    Disjoint (QaE E A W i) (Qam E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hpc := (Qa0 hp).2.1
  have hqc := (mem_filter.mp (mem_sdiff.mp hq).1).2.2
  exact hqc hpc
lemma Qfu {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) {J i p : ℕ} (hi : i < J)
    (hL : Qag A W J ≤ L) (hp : p ∈ QaE E A W i) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  have hh := Qa0 hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hh.1.pos
  have hlo : A < Real.log p := by
    have hmono := Qcd A W hA hW (Nat.zero_le i)
    rw [Qd9] at hmono
    exact hmono.trans_lt hh.2.2.2.1
  have hhi : Real.log p ≤ L := hh.2.2.2.2.trans
    ((Qcd A W hA hW (Nat.succ_le_of_lt hi)).trans hL)
  constructor
  · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hlo
  · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hhi
lemma Qig (A W : ℝ) (hA : 0 < A) (hW : 1 ≤ W) (J : ℕ) :
    (∑ i ∈ range J, Qag A W (i + 1)) < 2 * Qag A W J := by
  have hratio : 2 ≤ Real.exp (6 * W) := by
    linarith [Real.add_one_le_exp (6 * W)]
  induction J with
  | zero => simp [Qag, hA]
  | succ J ih =>
    have he : 0 ≤ Qag A W J := by unfold Qag; positivity
    have hstep : 2 * Qag A W J ≤ Qag A W (J + 1) := by
      rw [Qd8]
      nlinarith [mul_le_mul_of_nonneg_right hratio he]
    rw [sum_range_succ]
    linarith
lemma Qfw {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : Qag A W J ≤ L)
    (p : Fin J → ℕ) (hp : ∀ i : Fin J, p i ∈ QaE E A W i.val) :
    Real.log ((∏ i, p i : ℕ) : ℝ) < 2 * L := by
  have hlog : Real.log ((∏ i, p i : ℕ) : ℝ) = ∑ i, Real.log (p i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (Qa0 (hp i)).1.ne_zero
  rw [hlog]
  calc
    _ ≤ ∑ i : Fin J, Qag A W (i.val + 1) :=
      sum_le_sum (fun i _ => (Qa0 (hp i)).2.2.2.2)
    _ = ∑ i ∈ range J, Qag A W (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => Qag A W (i + 1)) J
    _ < 2 * Qag A W J := Qig A W hA hW J
    _ ≤ 2 * L := by linarith
theorem Qaq.QfG (hP : Qaq)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ i : ℕ,
      (QaE E A W i).Nonempty ∧
      W ≤ (∑ p ∈ QaE E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ QaE E A W i, 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨A₀, hA₀, hmass⟩ := hP.QfD E W hW
  refine ⟨A₀, hA₀, fun A hA i => ?_⟩
  have hA0 : 0 ≤ A := (zero_le_one.trans hA₀).trans hA
  have hlower : A₀ ≤ Qag A W i := by
    calc
      A₀ ≤ A := hA
      _ = Qag A W 0 := (Qd9 A W).symm
      _ ≤ _ := Qcd A W hA0 hW.le (Nat.zero_le _)
  have hh := hmass (Qag A W i) hlower
  rw [← Qd8] at hh
  change W ≤ (∑ p ∈ QaE E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ QaE E A W i, 1 / (p : ℝ)) ≤ 2 * W at hh
  refine ⟨?_, hh⟩
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hh
  linarith [hh.1]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma Qa8 {E : Finset ℕ} {L : ℝ} {p : ℕ}
    (hp : p ∈ Qam E L) : p.Prime :=
  (mem_filter.mp (mem_sdiff.mp hp).1).2.1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
variable {α β : Type*} [Fintype α]
end FiniteLaw
noncomputable def paddingBin (η c x : ℝ) : ℤ := ⌊(x + c) / η⌋
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QhV (Q : Finset ℕ) : ℝ :=
  ∏ p : Q, (1 + 4 / (p : ℝ))
def Qc7 (Q : Finset ℕ) (a b : Q → Bool) : Prop :=
  ∀ p, b p = true → a p = true
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QcV (Q : Finset ℕ) (b : Q → Bool) : Finset Q :=
  univ.filter (fun p => b p = true)
noncomputable def QbS (Q : Finset ℕ) (b : Q → Bool) : ℕ :=
  ∏ p ∈ QcV Q b, p.val
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbh (Q : Finset ℕ) (a : Q → Bool) : Finset ℕ :=
  (QcV Q a).image Subtype.val
lemma QcK (Q : Finset ℕ) (a : Q → Bool) :
    Qbh Q a ⊆ Q := by
  intro p hp
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  exact u.property
lemma QbE (Q : Finset ℕ) (a : Q → Bool) (p : Q) :
    p.val ∈ Qbh Q a ↔ a p = true := by
  constructor
  · intro hp
    obtain ⟨u, hu, he⟩ := mem_image.mp hp
    have hup : u = p := Subtype.ext he
    subst u
    exact (mem_filter.mp hu).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩
lemma Qd3 (Q : Finset ℕ) (b : Q → Bool) :
    QbS Q b = ∏ p ∈ Qbh Q b, p := by
  rw [Qbh, prod_image]
  · rfl
  · intro p _ q _ hpq
    exact Subtype.ext hpq
lemma QhR (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : (QbS Q b).primeFactors = Qbh Q b := by
  rw [Qd3, Nat.primeFactors_prod]
  exact fun p hp => hQ p (QcK Q b hp)
lemma Qh1 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (a b : Q → Bool) :
    Qc7 Q a b ↔
      (QbS Q b).primeFactors ⊆ Qbh Q a := by
  rw [QhR Q hQ b]
  constructor
  · intro h p hp
    have hpQ := QcK Q b hp
    exact (QbE Q a ⟨p, hpQ⟩).mpr
      (h ⟨p, hpQ⟩ ((QbE Q b ⟨p, hpQ⟩).mp hp))
  · intro h p hp
    exact (QbE Q a p).mp
      (h ((QbE Q b p).mpr hp))
lemma Qg1 (Q : Finset ℕ) (q : ℕ) (hq : q ∈ Qav Q) :
    ∃ b : Q → Bool, QbS Q b = q := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hq
  have hSQ := mem_powerset.mp hS
  let b : Q → Bool := fun p => decide (p.val ∈ S)
  have hb : Qbh Q b = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
      simpa only [QcV, mem_filter, mem_univ, true_and, b,
        decide_eq_true_eq] using hu
    · intro hp
      exact (QbE Q b ⟨p, hSQ hp⟩).mpr (by simp [b, hp])
  exact ⟨b, by rw [Qd3, hb]⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev BooleanCube (n : ℕ) := Fin n → Bool
noncomputable def cubeAverage {n : ℕ} (f : BooleanCube n → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (BooleanCube n)
lemma cubeAverage_add {n : ℕ} (f g : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x + g x) = cubeAverage f + cubeAverage g := by
  simp [cubeAverage, Finset.sum_add_distrib, add_div]
lemma cubeAverage_sub {n : ℕ} (f g : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x - g x) = cubeAverage f - cubeAverage g := by
  simp [cubeAverage, Finset.sum_sub_distrib, sub_div]
lemma Qa6 {n : ℕ} (f : BooleanCube n → ℝ) (c : ℝ) :
    cubeAverage (fun x => c * f x) = c * cubeAverage f := by
  simp only [cubeAverage, ← Finset.mul_sum, mul_div_assoc]
@[simp] lemma QdB {n : ℕ} (c : ℝ) :
    cubeAverage (fun _ : BooleanCube n => c) = c := by
  simp [cubeAverage, Finset.sum_const]
lemma cubeAverage_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BooleanCube n → ℝ) :
    cubeAverage (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cubeAverage (f i) := by
  simp only [cubeAverage, Finset.sum_div]
  rw [Finset.sum_comm]
lemma Qgc {n : ℕ} {f g : BooleanCube n → ℝ}
    (h : ∀ x, f x ≤ g x) : cubeAverage f ≤ cubeAverage g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
def booleanSign (b : Bool) : ℝ := if b then -1 else 1
@[simp] lemma booleanSign_not (b : Bool) : booleanSign (!b) = -booleanSign b := by
  cases b <;> norm_num [booleanSign]
@[simp] lemma booleanSign_sq (b : Bool) : booleanSign b * booleanSign b = 1 := by
  cases b <;> norm_num [booleanSign]
@[simp] lemma abs_booleanSign (b : Bool) : |booleanSign b| = 1 := by
  cases b <;> norm_num [booleanSign]
def walsh {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) : ℝ :=
  ∏ i ∈ S, booleanSign (x i)
@[simp] lemma walsh_empty {n : ℕ} (x : BooleanCube n) : walsh ∅ x = 1 := by
  simp [walsh]
@[simp] lemma abs_walsh {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    |walsh S x| = 1 := by
  simp [walsh, Finset.abs_prod]
@[simp] lemma walsh_mul_self {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    walsh S x * walsh S x = 1 := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  simp
def flipBit {n : ℕ} (i : Fin n) : BooleanCube n ≃ BooleanCube n where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
lemma walsh_flipBit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : BooleanCube n) :
    walsh S (flipBit i x) = if i ∈ S then -walsh S x else walsh S x := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hrest : (∏ j ∈ S.erase i, booleanSign ((flipBit i x) j)) =
        ∏ j ∈ S.erase i, booleanSign (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [flipBit, Function.update_of_ne (mem_erase.mp hj).1]
    unfold walsh
    rw [← Finset.prod_erase_mul _ _ hi, hrest,
      ← Finset.prod_erase_mul _ (fun j => booleanSign (x j)) hi]
    simp [flipBit]
  · rw [if_neg hi]
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by intro h; subst j; exact hi hj
    simp [flipBit, Function.update_of_ne hji]
lemma QdD {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n)
    (hf : ∀ x, f (flipBit i x) = -f x) : cubeAverage f = 0 := by
  have hsum : (∑ x, f (flipBit i x)) = ∑ x, f x :=
    (flipBit i).sum_comp f
  simp_rw [hf] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, f x) = 0 := by linarith
  simp [cubeAverage, hz]
lemma QcI {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    cubeAverage (walsh S) = 0 := by
  obtain ⟨i, hi⟩ := hS
  apply QdD _ i
  intro x
  simp [walsh_flipBit, hi]
lemma Qge {n : ℕ} (S T : Finset (Fin n)) :
    cubeAverage (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst T; simp
  · rw [if_neg hST]
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      simpa only [Finset.ext_iff, not_forall] using hST
    obtain ⟨i, hi⟩ := hex
    apply QdD _ i
    intro x
    by_cases hSi : i ∈ S
    · have hTi : i ∉ T := fun h => hi ⟨fun _ => h, fun _ => hSi⟩
      simp [walsh_flipBit, hSi, hTi]
    · have hTi : i ∈ T := by
        by_contra hnot
        apply hi
        simp [hSi, hnot]
      simp [walsh_flipBit, hSi, hTi]
def lowWalshSets (n t : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (fun S => S.Nonempty ∧ S.card ≤ t)
noncomputable def QaC {n : ℕ} (f : BooleanCube n → ℝ)
    (S : Finset (Fin n)) : ℝ := cubeAverage (fun x => f x * walsh S x)
noncomputable def QaU {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : ℝ :=
  ∑ S ∈ lowWalshSets n t, QaC f S * walsh S x
noncomputable def lowWalshMass {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ lowWalshSets n t, |QaC f S|
lemma Qgb {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (QaU f t) = 0 := by
  change cubeAverage (fun x => ∑ S ∈ lowWalshSets n t, QaC f S * walsh S x) = 0
  rw [cubeAverage_sum]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Qa6, QcI (mem_filter.mp hS).2.1, mul_zero]
lemma QdT {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : |QaU f t x| ≤ lowWalshMass f t := by
  unfold QaU lowWalshMass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  simp
lemma Qhx {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    cubeAverage (fun x => QaU f t x * walsh S x) = QaC f S := by
  simp only [QaU, Finset.sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, Qa6, Qge]
  simp [hS]
noncomputable def QaJ {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (x : BooleanCube n) : ℝ :=
  (f x - QaU f t x + a) / (1 + a)
lemma QfY {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    ∀ x, 0 ≤ QaJ f t a x := by
  intro x
  apply div_nonneg _ (by linarith)
  have hH := (le_abs_self (QaU f t x)).trans
    ((QdT f t x).trans hmass)
  linarith [hf x]
lemma QdC {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : cubeAverage f = 1) (ha : 0 ≤ a) :
    cubeAverage (QaJ f t a) = 1 := by
  have hden : 1 + a ≠ 0 := by linarith
  unfold QaJ
  simp only [div_eq_mul_inv]
  simp_rw [mul_comm _ (1 + a)⁻¹]
  rw [Qa6, cubeAverage_add, cubeAverage_sub,
    hf, Qgb, QdB]
  field_simp
  ring
lemma QfX {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    QaC (QaJ f t a) S = 0 := by
  unfold QaC QaJ
  have heq : (fun x => (f x - QaU f t x + a) / (1 + a) * walsh S x) =
      fun x => (1 + a)⁻¹ *
        ((f x * walsh S x - QaU f t x * walsh S x) + a * walsh S x) := by
    funext x
    ring
  rw [heq, Qa6, cubeAverage_add, cubeAverage_sub,
    Qhx f t S hS, Qa6,
    QcI (mem_filter.mp hS).2.1]
  change (1 + a)⁻¹ * (QaC f S - QaC f S + a * 0) = 0
  ring
theorem Qf0 {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    cubeAverage (fun x => |QaJ f t a x - f x|) / 2 ≤ 3 * a / 2 := by
  have hden : 0 < 1 + a := by linarith
  have hpoint (x : BooleanCube n) :
      |QaJ f t a x - f x| ≤ a * (2 + f x) := by
    have hdiff : QaJ f t a x - f x =
        (-QaU f t x + a * (1 - f x)) / (1 + a) := by
      unfold QaJ
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hden]
    apply (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1 + a)).trans
    have hH := (QdT f t x).trans hmass
    have hF : |1 - f x| ≤ 1 + f x := by
      rw [abs_le]
      constructor <;> linarith [hf x]
    calc
      |-QaU f t x + a * (1 - f x)| ≤
          |QaU f t x| + a * |1 - f x| := by
        simpa [abs_mul, abs_of_nonneg ha] using
          abs_add_le (-QaU f t x) (a * (1 - f x))
      _ ≤ a + a * (1 + f x) := add_le_add hH (mul_le_mul_of_nonneg_left hF ha)
      _ = a * (2 + f x) := by ring
  have hav := Qgc hpoint
  rw [Qa6, cubeAverage_add, QdB, hmean] at hav
  linarith
noncomputable def cubePattern {n : ℕ} (S : Finset (Fin n))
    (z x : BooleanCube n) : ℝ := if ∀ i ∈ S, x i = z i then 1 else 0
lemma Qgf {n : ℕ} (S : Finset (Fin n))
    (z x : BooleanCube n) :
    (2 : ℝ) ^ S.card * cubePattern S z x =
      ∑ T ∈ S.powerset, walsh T z * walsh T x := by
  have hcoord (i : Fin n) : 1 + booleanSign (z i) * booleanSign (x i) =
      if x i = z i then (2 : ℝ) else 0 := by
    cases hx : x i <;> cases hz : z i <;> norm_num [booleanSign, hx, hz]
  have hprod : (∏ i ∈ S, (1 + booleanSign (z i) * booleanSign (x i))) =
      (2 : ℝ) ^ S.card * cubePattern S z x := by
    by_cases h : ∀ i ∈ S, x i = z i
    · calc
        (∏ i ∈ S, (1 + booleanSign (z i) * booleanSign (x i))) =
            ∏ _i ∈ S, (2 : ℝ) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [hcoord, if_pos (h i hi)]
        _ = (2 : ℝ) ^ S.card * cubePattern S z x := by
          rw [cubePattern, if_pos h]
          simp
    · have hex : ∃ i ∈ S, x i ≠ z i := by
        push Not at h
        exact h
      obtain ⟨i, hi, hneq⟩ := hex
      have hz : (∏ i ∈ S, (1 + booleanSign (z i) * booleanSign (x i))) = 0 := by
        apply Finset.prod_eq_zero hi
        rw [hcoord, if_neg hneq]
      simp [hz, cubePattern, h]
  rw [← hprod, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_mul_distrib]
  rfl
lemma Qgd {n : ℕ} (g : BooleanCube n → ℝ)
    (S : Finset (Fin n)) (z : BooleanCube n) (hmean : cubeAverage g = 1)
    (hcoeff : ∀ T ⊆ S, T.Nonempty → QaC g T = 0) :
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card := by
  have hsum : (∑ T ∈ S.powerset, walsh T z * QaC g T) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simpa [QaC] using hmean
    · intro T hT hne
      rw [hcoeff T (mem_powerset.mp hT) (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
    · simp
  have hscale : (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) = 1 := by
    calc
      (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) =
          cubeAverage (fun x => (2 : ℝ) ^ S.card * (g x * cubePattern S z x)) :=
        (Qa6 _ _).symm
      _ = cubeAverage (fun x => ∑ T ∈ S.powerset,
          walsh T z * (g x * walsh T x)) := by
        congr 1
        funext x
        rw [mul_left_comm, Qgf, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = ∑ T ∈ S.powerset, walsh T z * QaC g T := by
        rw [cubeAverage_sum]
        apply Finset.sum_congr rfl
        intro T hT
        exact Qa6 _ _
      _ = 1 := hsum
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mpr
  nlinarith only [hscale]
def QcA {n : ℕ} (g : BooleanCube n → ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ z : BooleanCube n,
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card
lemma QfZ {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hmean : cubeAverage f = 1) (ha : 0 ≤ a) :
    QcA (QaJ f t a) t := by
  intro S hS z
  apply Qgd _ S z (QdC f t a hmean ha)
  intro T hTS hT
  apply QfX
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ T,
    hT, (Finset.card_le_card hTS).trans hS⟩
theorem Qha {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    (∀ x, 0 ≤ QaJ f t a x) ∧
      cubeAverage (QaJ f t a) = 1 ∧
      QcA (QaJ f t a) t ∧
      cubeAverage (fun x => |QaJ f t a x - f x|) / 2 ≤ 3 * a / 2 :=
  ⟨QfY f t a hf ha hmass,
    QdC f t a hmean ha,
    QfZ f t a hmean ha,
    Qf0 f t a hf hmean ha hmass⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
inductive AC0Circuit (n : ℕ) where
  | literal (i : Fin n) (positive : Bool)
  | andGate {k : ℕ} (children : Fin k → AC0Circuit n)
  | orGate {k : ℕ} (children : Fin k → AC0Circuit n)
namespace AC0Circuit
def eval {n : ℕ} : AC0Circuit n → BooleanCube n → Bool
  | .literal i positive, x => if positive then x i else !(x i)
  | .andGate children, x => decide (∀ i, eval (children i) x = true)
  | .orGate children, x => decide (∃ i, eval (children i) x = true)
def depth {n : ℕ} : AC0Circuit n → ℕ
  | .literal _ _ => 0
  | .andGate children => 1 + Finset.univ.sup (fun i => depth (children i))
  | .orGate children => 1 + Finset.univ.sup (fun i => depth (children i))
def size {n : ℕ} : AC0Circuit n → ℕ
  | .literal _ _ => 1
  | .andGate children => 1 + ∑ i, size (children i)
  | .orGate children => 1 + ∑ i, size (children i)
lemma size_pos {n : ℕ} (c : AC0Circuit n) : 0 < c.size := by
  cases c <;> simp [size]
noncomputable def indicator {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) : ℝ :=
  if c.eval x then 1 else 0
lemma QeB {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    |c.indicator x - 1 / 2| = (1 / 2 : ℝ) := by
  unfold indicator
  cases c.eval x <;> norm_num
end AC0Circuit
def Qat : Prop :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
      (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
      ∀ g : BooleanCube n → ℝ, (∀ x, 0 ≤ g x) → cubeAverage g = 1 →
        QcA g t →
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤ ε
lemma QeC {n : ℕ} (f : BooleanCube n → ℝ) :
    |cubeAverage f| ≤ cubeAverage (fun x => |f x|) := by
  unfold cubeAverage
  rw [abs_div, show |(Fintype.card (BooleanCube n) : ℝ)| =
    (Fintype.card (BooleanCube n) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
lemma QfH {n : ℕ} (c : AC0Circuit n)
    (f g : BooleanCube n → ℝ) (hmass : cubeAverage f = cubeAverage g) :
    |cubeAverage (fun x => f x * c.indicator x) -
      cubeAverage (fun x => g x * c.indicator x)| ≤
        cubeAverage (fun x => |f x - g x|) / 2 := by
  have hzero : cubeAverage (fun x => f x - g x) = 0 := by
    rw [cubeAverage_sub, hmass, sub_self]
  have heq : cubeAverage (fun x => f x * c.indicator x) -
      cubeAverage (fun x => g x * c.indicator x) =
      cubeAverage (fun x => (f x - g x) * (c.indicator x - 1 / 2)) := by
    have hpoint : (fun x => (f x - g x) * (c.indicator x - 1 / 2)) =
        (fun x => (f x * c.indicator x - g x * c.indicator x) -
          (1 / 2 : ℝ) * (f x - g x)) := by
      funext x
      ring
    rw [hpoint, cubeAverage_sub, cubeAverage_sub, Qa6, hzero]
    ring
  rw [heq]
  apply (QeC _).trans
  have hpoint : (fun x => |(f x - g x) * (c.indicator x - 1 / 2)|) =
      (fun x => (1 / 2 : ℝ) * |f x - g x|) := by
    funext x
    rw [abs_mul, c.QeB]
    ring
  rw [hpoint, Qa6]
  exact le_of_eq (by ring)
theorem Qat.Qhb (hBraverman : Qat) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ a → lowWalshMass f t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman
  refine ⟨K, C, hK, hC, ?_⟩
  intro n c hdepth ε hε hεmax t ht f a hf hmean ha hmass
  let g := QaJ f t a
  have hcorr := Qha f t a hf hmean ha hmass
  have hBrav := hbound n c hdepth ε hε hεmax t ht g hcorr.1 hcorr.2.1 hcorr.2.2.1
  have hTV := QfH c f g (hmean.trans hcorr.2.1.symm)
  have hTVbound : cubeAverage (fun x => |f x - g x|) / 2 ≤ 3 * a / 2 := by
    simpa only [abs_sub_comm] using hcorr.2.2.2
  calc
    |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
        |cubeAverage (fun x => f x * c.indicator x) -
          cubeAverage (fun x => g x * c.indicator x)| +
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| :=
      abs_sub_le _ _ _
    _ ≤ 3 * a / 2 + ε := add_le_add (hTV.trans hTVbound) hBrav
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qg0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hcop : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ∀ i, ZMod (p i)) :
    ∃ n : ℤ, ∀ i, (n : ZMod (p i)) = r i := by
  let y : ZMod (∏ i, p i) := (ZMod.prodEquivPi p hcop).symm r
  refine ⟨(y.val : ℤ), ?_⟩
  intro i
  calc
    ((y.val : ℤ) : ZMod (p i)) =
        ZMod.prodEquivPi p hcop ((y.val : ℕ) : ZMod (∏ i, p i)) i := by
      simp only [Int.cast_natCast, ZMod.prodEquivPi_apply, map_natCast]
    _ = ZMod.prodEquivPi p hcop y i := by rw [ZMod.natCast_zmod_val]
    _ = r i := congrFun ((ZMod.prodEquivPi p hcop).apply_symm_apply r) i
lemma QbW {p : ℕ} (r : ZMod p) (n offset : ℤ)
    (hn : (n : ZMod p) = r) :
    (p : ℤ) ∣ n + offset ↔ r = -(offset : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hn, add_eq_zero_iff_eq_neg]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure PrimeMonomial (ι : Type*) where
  coefficient : ℤ
  labels : Finset ι
namespace PrimeMonomial
variable {ι : Type*} [DecidableEq ι]
def eval (m : PrimeMonomial ι) (x : ι → ℤ) : ℤ :=
  m.coefficient * ∏ j ∈ m.labels, x j
end PrimeMonomial
variable {ι τ : Type*} [DecidableEq ι] [Fintype τ]
def QjT (m : τ → PrimeMonomial ι) : Finset ι := univ.biUnion (fun t => (m t).labels)
end TPC
end OAI
namespace OAI
namespace TPC
abbrev SignedStep := Bool × ℕ × ℕ
abbrev SignedStep.mk (b : Bool) (d q : ℕ) : SignedStep := ⟨b,d,q⟩
abbrev SignedStep.forward (a : SignedStep) := a.1
abbrev SignedStep.tuple (a : SignedStep) := a.2.1
abbrev SignedStep.padding (a : SignedStep) := a.2.2
namespace SignedStep
def flip (a : SignedStep) : SignedStep := ⟨!a.forward, a.tuple, a.padding⟩
@[simp] lemma flip_flip (a : SignedStep) : a.flip.flip = a := by
  rcases a with ⟨b,d,q⟩
  cases b <;> rfl
def displacement (h : ℕ) (a : SignedStep) : ℤ :=
  (if a.forward then 1 else -1) * (h : ℤ) * a.padding * a.tuple
def divisor (a : SignedStep) : ℤ := (a.padding : ℤ) * a.tuple
@[simp] lemma Qgn (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement, forward, padding, tuple]
lemma Qgp (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring
@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl
lemma Qgo (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.Qgp h)
end SignedStep
def Qac (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum
@[simp] lemma Qc4 (h : ℕ) : Qac h [] = 0 := rfl
@[simp] lemma Qa4 (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qac h (a :: w) = a.displacement h + Qac h w := rfl
@[simp] lemma Qez (h : ℕ) (u v : List SignedStep) :
    Qac h (u ++ v) = Qac h u + Qac h v := by
  simp [Qac]
def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip
@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl
@[simp] lemma Qej (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]
@[simp] lemma QiV (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]
@[simp] lemma QjV (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]
@[simp] lemma Qel (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]
@[simp] lemma Qc5 (h : ℕ) (w : List SignedStep) :
    Qac h (reverseWord w) = -Qac h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def PositiveWord (h : ℕ) (x : ℤ) (w : List SignedStep) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.displacement h)) (fun _ => True) x
@[simp] lemma QjS (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial
@[simp] lemma Qd4 (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl
lemma Qh9 (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + Qac h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, Qd4, ih, Qa4]
      simp only [add_assoc, and_assoc]
lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + Qac h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [Qej, Qh9]
      constructor
      · simpa only [Qa4, add_assoc] using ih hw
      · have hav := a.Qgo h x ha
        simpa [PositiveWord, Qa4, add_assoc] using hav
def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + Qac h u
lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + Qac h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [Qel, QiV] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (Qac h) huv
  simp only [Qc5, Qez] at hsum ⊢
  omega
def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w
lemma Qek {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip
lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (Qek hv))
  · exact Or.inl (hu.trans (by simpa using Qek hv))
def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u
def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def QbM (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j
def QbZ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ QbM w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ Qac h (w.drop a)
def Qc8 (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
    (w : List SignedStep) : Prop :=
  PositiveWord h x w ∧ MinimalWord (QbZ h s supply) w
def ProhibitedSite (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) : Prop :=
  ∃ w, Qc8 h s supply x w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def QaN (h : ℕ) (w : List SignedStep) (i : ℕ) : ℤ :=
  ((w[i]?).map (SignedStep.displacement h)).getD 0
@[simp] lemma QjL (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    QaN h (a :: w) 0 = a.displacement h := rfl
@[simp] lemma QjK (h i : ℕ) (a : SignedStep) (w : List SignedStep) :
    QaN h (a :: w) (i + 1) = QaN h w i := rfl
lemma Qc6 (h : ℕ) (w : List SignedStep) (n : ℕ) :
    Qac h (w.take n) = ∑ i ∈ range n, QaN h w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      cases w with
      | nil => simp [QaN]
      | cons a w =>
          rw [List.take_succ_cons, Qa4, Finset.sum_range_succ']
          simp only [QjL, QjK, ih]
          ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qet (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt w p i ↔ p.Prime ∧ p ∣ w[i].tuple := by
  simp [TuplePrimeAt, List.getElem?_eq_getElem hi]
lemma QjM (h : ℕ) (w : List SignedStep) (i : ℕ) (hi : i < w.length) :
    QaN h w i = w[i].displacement h := by
  simp [QaN, List.getElem?_eq_getElem hi]
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qc0 (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt (reverseWord w) p i ↔ TuplePrimeAt w p (w.length - 1 - i) := by
  rw [Qet _ _ _ (by simpa using hi),
    Qet _ _ _ (by omega)]
  simp [reverseWord, SignedStep.flip]
lemma QbM.reverse {w : List SignedStep} (hw : QbM w) :
    QbM (reverseWord w) := by
  intro p i j k hij hjk hk hpi hpk
  have hk' : k < w.length := by simpa using hk
  rw [Qc0 w p j (by omega)]
  exact hw p (w.length - 1 - k) (w.length - 1 - j) (w.length - 1 - i)
    (by omega) (by omega) (by omega)
    ((Qc0 w p k hk').mp hpk)
    ((Qc0 w p i (by omega)).mp hpi)
lemma QiW {w : List SignedStep}
    (hw : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    (reverseWord w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  rw [List.isChain_iff_getElem] at hw ⊢
  intro i hi
  have hi' : i + 1 < w.length := by simpa using hi
  have h := hw (w.length - 2 - i) (by omega)
  have heq : w.length - 2 - i + 1 = w.length - 1 - i := by omega
  simp only [reverseWord, List.getElem_map, List.getElem_reverse,
    SignedStep.flip] at *
  simpa only [heq, show w.length - 1 - (i + 1) = w.length - 2 - i by omega] using h.symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι W A : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
noncomputable def QbJ (I : W → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ∏ w : W, (1 - if I w x then 1 else 0)
end TPC
end OAI
namespace OAI
namespace TPC
structure Qbc (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ
namespace Qbc
variable {α : Type*}
def step (w : Qbc α) (value : α → ℕ) (j : ℕ) : SignedStep :=
  ⟨w.forward j,value (w.label j) * w.otherColumns j,w.padding j⟩
def word (w : Qbc α) (value : α → ℕ) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)
def coefficient (w : Qbc α) (h j : ℕ) : ℤ :=
  (if w.forward j then 1 else -1) * (h : ℤ) * w.padding j * w.otherColumns j
@[simp] lemma word_length (w : Qbc α) (value : α → ℕ) :
    (w.word value).length = w.length := by simp [word]
lemma displacement (w : Qbc α) (h : ℕ) (value : α → ℕ)
    (j : ℕ) (hj : j < w.length) :
    QaN h (w.word value) j = w.coefficient h j * value (w.label j) := by
  rw [QjM h (w.word value) j (by simpa using hj)]
  simp only [word, List.getElem_ofFn, step, SignedStep.displacement, SignedStep.forward, SignedStep.tuple, SignedStep.padding, coefficient, Nat.cast_mul]
  ring
end Qbc
end TPC
end OAI
namespace OAI
namespace TPC
open BinaryTree
variable {V : Type*}
def forestNodes : BinaryTree V → List V
  | .nil => []
  | .node v children siblings => v :: (forestNodes children ++ forestNodes siblings)
def forestRoots : BinaryTree V → List V
  | .nil => []
  | .node v _ siblings => v :: forestRoots siblings
def forestAdjacent : BinaryTree V → V → V → Prop
  | .nil, _, _ => False
  | .node v children siblings, x, y =>
      (x = v ∧ y ∈ forestRoots children) ∨ (y = v ∧ x ∈ forestRoots children) ∨
        forestAdjacent children x y ∨ forestAdjacent siblings x y
@[simp] lemma QdK (t : BinaryTree V) : (forestNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [forestNodes, hl, hr]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
universe u
lemma Qg9 {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) :
    t.numNodes = Fintype.card V := by
  rw [← QdK]
  apply le_antisymm ht.length_le_card
  have hsurj : Function.Surjective (fun i : Fin (forestNodes t).length => (forestNodes t).get i) := by
    intro v
    exact List.mem_iff_get.mp (hcover v)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
structure ForestPathData (N segments : ℕ) where
  vertices : ℕ
  vertex_bound : vertices ≤ N
  graph : SimpleGraph (Fin vertices)
  acyclic : graph.IsAcyclic
  tree : BinaryTree (Fin vertices)
  nodup : (forestNodes tree).Nodup
  cover : ∀ v, v ∈ forestNodes tree
  adjacent : ∀ a b, forestAdjacent tree a b ↔ graph.Adj a b
  color : Fin vertices → Bool
  start : Fin segments → Fin vertices
  finish : Fin segments → Fin vertices
  walk : ∀ i, graph.Walk (start i) (finish i)
  reduced : ∀ i, List.IsChain (· ≠ ·) (walk i).edges
namespace ForestPathData
variable {N segments : ℕ}
def index (d : ForestPathData N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(forestNodes d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [QdK, Qg9 d.tree d.nodup d.cover,
      Fintype.card_fin] at hlt
    exact hlt.trans_le d.vertex_bound⟩
end ForestPathData
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qia (h : ℕ) (x : ℤ) (w : List SignedStep) :
    PositiveWord h x w ↔ ∀ i : Fin w.length,
      (w.get i).divisor ∣ x + Qac h (w.take i.val) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rw [Qd4, ih]
      constructor
      · rintro ⟨ha, hw⟩ i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => simpa using ha
        | succ i =>
            simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
              Qa4, add_assoc] using hw ⟨i, by simpa using hi⟩
      · intro hw
        refine ⟨?_, ?_⟩
        · simpa using hw ⟨0, by simp⟩
        · intro i
          simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
            Qa4, add_assoc] using hw ⟨i.val + 1, by simp⟩
namespace Qbc
variable {α : Type*} [Fintype α] [DecidableEq α]
end Qbc
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace AC0Circuit
noncomputable def finiteDNF {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) : AC0Circuit n :=
  .orGate (fun j : Fin (Fintype.card W) =>
    .andGate (fun k : Fin (Fintype.card (T ((Fintype.equivFin W).symm j))) =>
      .literal (input _ ((Fintype.equivFin _).symm k)) true))
lemma finiteDNF_eval {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) (x : BooleanCube n) :
    (finiteDNF T input).eval x = true ↔ ∃ w, ∀ t, x (input w t) = true := by
  simp only [finiteDNF, eval, ite_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(Fintype.equivFin W).symm j, ?_⟩
    intro t
    simpa only [Equiv.symm_apply_apply] using hj ((Fintype.equivFin _ ) t)
  · rintro ⟨w, hw⟩
    obtain ⟨j, rfl⟩ := (Fintype.equivFin W).symm.surjective w
    exact ⟨j, fun k => hw ((Fintype.equivFin _).symm k)⟩
lemma finiteDNF_depth {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) : (finiteDNF T input).depth ≤ 2 := by
  simp only [finiteDNF, depth]
  have h : (univ.sup fun j : Fin (Fintype.card W) =>
      1 + univ.sup (fun _ : Fin (Fintype.card (T ((Fintype.equivFin W).symm j))) => (0 : ℕ))) ≤ 1 := by
    apply Finset.sup_le
    intro j _
    simp
  omega
lemma finiteDNF_size {W : Type*} [Fintype W] (T : W → Type*) [∀ w, Fintype (T w)]
    {n : ℕ} (input : ∀ w, T w → Fin n) :
    (finiteDNF T input).size = 1 + ∑ w, (1 + Fintype.card (T w)) := by
  simp only [finiteDNF, size, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  simpa only [Nat.cast_id] using
    (Fintype.equivFin W).symm.sum_comp (fun w => 1 + Fintype.card (T w))
end AC0Circuit
abbrev StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
def decodeStep {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) : SignedStep :=
  ⟨a.1, a.2.val.1, a.2.val.2⟩
abbrev Qbx (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : Qbx pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))
lemma Qgg {pairs : Finset (ℕ × ℕ)} {s : ℕ}
    (c : Qbx pairs s) : (decodeStepWord c).length = c.1.val := by
  simp [decodeStepWord]
lemma QcZ (pairs : Finset (ℕ × ℕ)) (s : ℕ) (w : List SignedStep)
    (hlen : w.length ≤ s) (hpairs : ∀ a ∈ w, (a.tuple, a.padding) ∈ pairs) :
    ∃ c : Qbx pairs s, decodeStepWord c = w := by
  let f : Fin w.length → StepAlphabet pairs := fun i =>
    ⟨(w.get i).forward, ⟨((w.get i).tuple, (w.get i).padding), hpairs _ (List.get_mem _ _)⟩⟩
  refine ⟨⟨⟨w.length, by omega⟩, f⟩, ?_⟩
  change List.ofFn (fun i : Fin w.length => decodeStep (f i)) = w
  have he : (fun i : Fin w.length => decodeStep (f i)) = w.get := by
    funext i
    cases hw : w.get i
    simp only [f, decodeStep, hw]
  rw [he, List.ofFn_get]
abbrev Qaw (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : Qbx pairs s //
    MinimalWord (QbZ h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
abbrev Qby {pairs : Finset (ℕ × ℕ)} {h s : ℕ}
    (c : Qaw pairs h s) :=
  (i : Fin (decodeStepWord c.val).length) ×
    {p : ℕ // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}
abbrev QaI (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  (c : Qaw pairs h s) × Qby c
noncomputable def QbV (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    QaI pairs h s ≃ Fin (Fintype.card (QaI pairs h s)) :=
  Fintype.equivFin _
noncomputable def QaY (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    AC0Circuit (Fintype.card (QaI pairs h s)) :=
  AC0Circuit.finiteDNF Qby (fun c t => QbV pairs h s ⟨c, t⟩)
noncomputable def QbH (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ) :
    BooleanCube (Fintype.card (QaI pairs h s)) := fun j =>
  let t := (QbV pairs h s).symm j
  decide ((t.2.2.val : ℤ) ∣ n + Qac h ((decodeStepWord t.1.val).take t.2.1.val))
lemma Qip (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (c : Qaw pairs h s) (t : Qby c) :
    QbH pairs h s n (QbV pairs h s ⟨c, t⟩) =
      decide ((t.2.val : ℤ) ∣ n + Qac h ((decodeStepWord c.val).take t.1.val)) := by
  exact congrArg (fun u : QaI pairs h s =>
    decide ((u.2.2.val : ℤ) ∣ n + Qac h ((decodeStepWord u.1.val).take u.2.1.val)))
      ((QbV pairs h s).symm_apply_apply ⟨c, t⟩)
lemma QcY (d : ℕ) (hd : Squarefree d) (n : ℤ) :
    (d : ℤ) ∣ n ↔ ∀ p ∈ d.primeFactors, (p : ℤ) ∣ n := by
  constructor
  · intro hn p hp
    have hp' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    exact hp'.trans hn
  · intro hn
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod]
    apply prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mpr hpq).cast (R := ℤ)
    · exact hn
lemma Qd5 (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple)) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      ∀ p ∈ ((w.get i).padding * (w.get i).tuple).primeFactors,
        (p : ℤ) ∣ n + Qac h (w.take i.val) := by
  rw [Qia]
  apply forall_congr'
  intro i
  simpa only [SignedStep.divisor, Nat.cast_mul] using
    QcY _ (hsq _ (List.get_mem _ _)) (n + Qac h (w.take i.val))
theorem Qik (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1)) :
    (QaY pairs h s).eval (QbH pairs h s n) = true ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  rw [QaY, AC0Circuit.finiteDNF_eval]
  have hprime (c : Qaw pairs h s) :
      (∀ t : Qby c,
        QbH pairs h s n (QbV pairs h s ⟨c, t⟩) = true) ↔
        PositiveWord h n (decodeStepWord c.val) := by
    have hc : ∀ a ∈ decodeStepWord c.val, Squarefree (a.padding * a.tuple) := by
      intro a ha
      exact hsq _ (c.property.1.2.2.1 a ha)
    rw [Qd5 h n _ hc]
    simp only [Qip, decide_eq_true_eq]
    constructor
    · intro ht i p hp
      exact ht ⟨i, ⟨p, hp⟩⟩
    · intro ht t
      exact ht t.1 t.2.val t.2.property
  simp_rw [hprime]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨decodeStepWord c.val, hc, c.property⟩
  · rintro ⟨w, hw, hmin⟩
    obtain ⟨c, hc⟩ := QcZ pairs s w hmin.1.2.1 hmin.1.2.2.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · simpa only [hc] using hmin
    · simpa only [hc] using hw
theorem Qil (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (QaY pairs h s).depth ≤ 2 := AC0Circuit.finiteDNF_depth _ _
theorem Qim (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (QaY pairs h s).size =
      1 + ∑ c : Qaw pairs h s, (1 + Fintype.card (Qby c)) :=
  AC0Circuit.finiteDNF_size _ _
theorem Qfm (pairs : Finset (ℕ × ℕ)) (s : ℕ) :
    Fintype.card (Qbx pairs s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s := by
  rw [show Fintype.card (Qbx pairs s) =
    ∑ m : Fin (s + 1), (2 * pairs.card) ^ m.val by
      simp only [Qbx, Fintype.card_sigma, Fintype.card_fun,
        StepAlphabet, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]]
  calc
    _ ≤ ∑ _m : Fin (s + 1), (max 1 (2 * pairs.card)) ^ s := by
      apply sum_le_sum
      intro m _
      exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (by omega))
    _ = _ := by simp [Nat.mul_comm]
theorem Qfo {pairs : Finset (ℕ × ℕ)} {h s M : ℕ}
    (c : Qaw pairs h s)
    (hM : ∀ a ∈ decodeStepWord c.val, (a.padding * a.tuple).primeFactors.card ≤ M) :
    Fintype.card (Qby c) ≤ s * M := by
  change Fintype.card ((i : Fin (decodeStepWord c.val).length) ×
    {p : ℕ // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (decodeStepWord c.val).length, M := by
      apply sum_le_sum
      intro i _
      simpa only [Fintype.card_coe] using hM _ (List.get_mem _ _)
    _ = (decodeStepWord c.val).length * M := by simp
    _ ≤ s * M := Nat.mul_le_mul_right M (by
      rw [Qgg]
      exact Nat.le_of_lt_succ c.val.1.isLt)
theorem Qin (pairs : Finset (ℕ × ℕ)) (h s M : ℕ)
    (hM : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    (QaY pairs h s).size ≤
      1 + ((s + 1) * (max 1 (2 * pairs.card)) ^ s) * (1 + s * M) := by
  have htests (c : Qaw pairs h s) : Fintype.card (Qby c) ≤ s * M :=
    Qfo c (fun a ha => hM _ (c.property.1.2.2.1 a ha))
  have hcatalog : Fintype.card (Qaw pairs h s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      (Qfm pairs s)
  rw [Qim]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _c : Qaw pairs h s, (1 + s * M) :=
      sum_le_sum (fun c _ => Nat.add_le_add_left (htests c) 1)
    _ = Fintype.card (Qaw pairs h s) * (1 + s * M) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcatalog
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qae (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
variable {α : Type*} [Fintype α] [DecidableEq α]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qaz (q : ℕ) : ℝ := 4 ^ q.primeFactors.card
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qf9 (q : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hq : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    Qaz q ≤ Real.exp (200 * Real.log L) := by
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have heq : Real.log 4 = 2 * Real.log 2 := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using congrArg Real.log
        (show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num)
    linarith
  have hp : (q.primeFactors.card : ℝ) * Real.log 4 ≤ 200 * Real.log L := by
    calc
      _ ≤ (100 * Real.log L) * Real.log 4 :=
        mul_le_mul_of_nonneg_right hq (Real.log_nonneg (by norm_num))
      _ ≤ (100 * Real.log L) * 2 :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = _ := by ring
  unfold Qaz
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hp
lemma Qf8 (R : ℕ) (q : Fin R → ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    (∏ i, L * Qaz (q i)) ≤ Real.exp (201 * R * Real.log L) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hi (i : Fin R) : L * Qaz (q i) ≤
      Real.exp (201 * Real.log L) := by
    calc
      _ ≤ L * Real.exp (200 * Real.log L) :=
        mul_le_mul_of_nonneg_left (Qf9 (q i) L hL (hq i)) hLp.le
      _ = Real.exp (201 * Real.log L) := by
        conv_lhs => lhs; rw [← Real.exp_log hLp]
        rw [← Real.exp_add]
        congr 1
        ring
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (201 * Real.log L) :=
      Finset.prod_le_prod (fun _ _ => by unfold Qaz; positivity) (fun i _ => hi i)
    _ = Real.exp (201 * R * Real.log L) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1
      ring
noncomputable def Qbg (R S : ℕ) (q : Fin R → ℕ) (L external : ℝ) : ℝ :=
  external * 2 ^ S * ∏ i, L * Qaz (q i)
theorem Qga (R S : ℕ) (q : Fin R → ℕ)
    (L external Cexternal Csingle : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hR : (R : ℝ) ≤ 2 * L) (hS : (S : ℝ) ≤ Csingle * L * Real.log L)
    (hCexternal : 0 ≤ Cexternal)
    (hext : external ≤ Real.exp (Cexternal * L))
    (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    Qbg R S q L external ≤
      Real.exp ((Cexternal + Csingle + 402) * L * (Real.log L) ^ 2) := by
  have hpad := Qf8 R q L hL hq
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have htwo : (2 : ℝ) ^ S ≤ Real.exp (Csingle * L * (Real.log L) ^ 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hSpos : 0 ≤ Csingle * L * Real.log L := (Nat.cast_nonneg S).trans hS
    calc
      _ ≤ (S : ℝ) := by nlinarith
      _ ≤ Csingle * L * Real.log L := hS
      _ ≤ Csingle * L * (Real.log L) ^ 2 := by
        have ht := mul_le_mul_of_nonneg_left hlog hSpos
        nlinarith
  have hext' : external ≤ Real.exp (Cexternal * L * (Real.log L) ^ 2) := by
    apply hext.trans
    apply Real.exp_le_exp.mpr
    have ht : 1 ≤ (Real.log L) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ Cexternal * L by positivity)]
  have hpad' : (∏ i, L * Qaz (q i)) ≤
      Real.exp (402 * L * (Real.log L) ^ 2) := by
    apply hpad.trans
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hR (show 0 ≤ 201 * Real.log L by linarith)
    have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 402 * L * Real.log L by positivity)
    nlinarith
  unfold Qbg
  calc
    _ ≤ Real.exp (Cexternal * L * (Real.log L) ^ 2) *
        Real.exp (Csingle * L * (Real.log L) ^ 2) *
        Real.exp (402 * L * (Real.log L) ^ 2) := by
      apply mul_le_mul _ hpad' (by unfold Qaz; positivity) (by positivity)
      exact mul_le_mul hext' htwo (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def QdR (label : τ → ι) (i : ι) : Finset τ :=
  univ.filter (fun t => label t = i)
def singletonLabels (label : τ → ι) : Finset ι :=
  univ.filter (fun i => (QdR label i).card = 1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QaQ (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]
@[simp] lemma Qc1 (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) (hx : x.val < p) :
    (QaQ B p hp hpB).weight x = (p : ℝ)⁻¹ := by
  simp [QaQ, hx]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qey (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (QaQ B p hp hpB).probability
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (QaQ B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [Qc1 B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [Qc1 B p hp hpB x hxp, if_neg hxr,
          mul_zero, if_neg hx]
      · simp only [QaQ, if_neg hxp, zero_mul, if_neg hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp
def QbK (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
lemma QhE (w : List SignedStep) (p : ℕ) :
    p ∈ QbK w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [QbK, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get
def Qci {ι : Type*} (p : ι → ℕ) (h : ℕ) (w : List SignedStep)
    (r : ∀ i, ZMod (p i)) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      r i = -((Qac h (w.take k.val) : ℤ) : ZMod (p i))
theorem Qef {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple))
    (hcover : ∀ q ∈ QbK w, ∃ i, p i = q) :
    Qci p h w r ↔ PositiveWord h n w := by
  rw [Qd5 h n w hsq]
  constructor
  · intro hr k q hq
    have hmem : q ∈ QbK w :=
      (QhE w q).mpr ⟨k, hq⟩
    obtain ⟨i, rfl⟩ := hcover q hmem
    exact (QbW (r i) n _ (hn i)).mpr (hr k i hq)
  · intro hn' k i hi
    exact (QbW (r i) n _ (hn i)).mp (hn' k (p i) hi)
theorem Qiu {ι : Type*} (p : ι → ℕ)
    (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1))
    (hcover : ∀ c : Qaw pairs h s,
      ∀ q ∈ QbK (decodeStepWord c.val), ∃ i, p i = q) :
    (∃ c : Qaw pairs h s, Qci p h (decodeStepWord c.val) r) ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  have he (c : Qaw pairs h s) :
      Qci p h (decodeStepWord c.val) r ↔
        PositiveWord h n (decodeStepWord c.val) :=
    Qef p h _ r n hn
      (fun a ha => hsq _ (c.property.1.2.2.1 a ha)) (hcover c)
  simp_rw [he]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨decodeStepWord c.val, hc, c.property⟩
  · rintro ⟨w, hw, hmin⟩
    obtain ⟨c, hc⟩ := QcZ pairs s w hmin.1.2.1 hmin.1.2.2.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · simpa only [hc] using hmin
    · simpa only [hc] using hw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QhO (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    Qam E L = Qam E 1 ∪
      Qa1 E false (Real.exp 1) (Real.exp L) := by
  have hfloor : ⌊Real.exp 1⌋₊ ≤ ⌊Real.exp L⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr hL)
  ext p
  constructor
  · intro hp
    obtain ⟨hp, he⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    obtain ⟨hp0, hpL⟩ := mem_Icc.mp hp
    apply mem_union.mpr
    by_cases hsmall : p ≤ ⌊Real.exp 1⌋₊
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0, hsmall⟩, hprime⟩, he⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hprime, he⟩)
  · intro hp
    apply Finset.mem_sdiff.mpr
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp, he⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp, hprime⟩ := mem_filter.mp hp
      obtain ⟨hp0, hp1⟩ := mem_Icc.mp hp
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0, hp1.trans hfloor⟩, hprime⟩, he⟩
    · obtain ⟨hp, hprime, he⟩ := mem_filter.mp hp
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p, (mem_Ioc.mp hp).2⟩, hprime⟩, he⟩
lemma QhP (E : Finset ℕ) (L : ℝ) :
    Disjoint (Qam E 1)
      (Qa1 E false (Real.exp 1) (Real.exp L)) := by
  apply disjoint_left.mpr
  intro p hp hb
  have hp1 := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hp2 := (mem_Ioc.mp (mem_filter.mp hb).1).1
  omega
theorem Qaq.Qh0 (hP : Qaq) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ Qam E L, 1 / (p : ℝ)) ≤ (3 / 4 : ℝ) * Real.log L + C := by
  obtain ⟨K, hK, hband⟩ := hP.band_error E
  refine ⟨(∑ p ∈ Qam E 1, 1 / (p : ℝ)) + 4 * K,
    add_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity), fun L hL => ?_⟩
  rw [QhO E L hL, sum_union (QhP E L)]
  have hb := (abs_le.mp (hband false 1 L le_rfl hL)).2
  norm_num [modFiveDensity] at hb
  simp only [one_div]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QhQ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) (n : ℤ) :
    (QbS Q b : ℤ) ∣ n ↔
      ∀ p : Q, b p = true → (p.val : ℤ) ∣ n := by
  rw [QbS, Nat.cast_prod]
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q : Q => (q.val : ℤ))
      (mem_filter.mpr ⟨mem_univ p, hp⟩)).trans h
  · intro h
    apply prod_dvd_of_coprime
    · intro p _ q _ hpq
      apply Nat.Coprime.cast
      apply (Nat.coprime_primes (hQ p p.property) (hQ q q.property)).mpr
      exact fun he => hpq (Subtype.ext he)
    · intro p hp
      exact h p (mem_filter.mp hp).2
lemma QhZ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℤ) (q : ℕ) (hq : q ∈ Qav Q) :
    q.primeFactors ⊆ Qbh Q (fun p => decide ((p.val : ℤ) ∣ n)) ↔
      (q : ℤ) ∣ n := by
  obtain ⟨b, rfl⟩ := Qg1 Q q hq
  rw [← Qh1 Q hQ,
    QhQ Q hQ b n]
  simp only [Qc7, decide_eq_true_eq]
lemma Qd0 (η c x : ℝ) (j : ℤ) (hη : 0 < η) :
    paddingBin η c x = j ↔ (j : ℝ) * η ≤ x + c ∧ x + c < ((j : ℝ) + 1) * η := by
  rw [paddingBin, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
lemma QhK (Q : Finset ℕ) (n : ℤ) :
    Qbh Q (fun p => decide ((p.val : ℤ) ∣ n)) =
      Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    have hpQ := QcK Q _ hp
    exact mem_filter.mpr ⟨hpQ, by
      simpa using (QbE Q _ ⟨p, hpQ⟩).mp hp⟩
  · intro hp
    exact (QbE Q _ ⟨p, (mem_filter.mp hp).1⟩).mpr
      (by simpa using (mem_filter.mp hp).2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qb9 (L η : ℝ) : Finset ℤ :=
  Icc 0 ⌊100 * L / η⌋
lemma QdV (L η : ℝ) (j : ℤ) (hη : 0 < η) :
    j ∈ Qb9 L η ↔ 0 ≤ j ∧ (j : ℝ) * η ≤ 100 * L := by
  rw [Qb9, mem_Icc, Int.le_floor, le_div_iff₀ hη]
def Qbk (L η : ℝ) (d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    paddingBin η 0 (Real.log (d * q : ℕ)) ∈ Qb9 L η
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qjr (D Q : Finset ℕ) (L η : ℝ) : ℝ :=
  ∑ j ∈ Qb9 L η, ∑ d ∈ D, ∑ q ∈ Qav Q,
    if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
        (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
    then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qak (W L : ℝ) : ℕ :=
  ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊
lemma Qce (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    Qag (L ^ (199 / 200 : ℝ)) W (Qak W L) ≤ L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qak W L : ℝ) ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W) :=
    Nat.floor_le (by positivity)
  have hj' := (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
  unfold Qag
  calc
    _ = Real.exp (Real.log L * (199 / 200 : ℝ) + 6 * W * Qak W L) := by
      rw [Real.rpow_def_of_pos hLp, Real.exp_add]
    _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L := Real.exp_log hLp
lemma QgO (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ Qak W L := by
  filter_upwards [eventually_ge_atTop (Real.exp (1200 * W))] with L hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hl : 1200 * W ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hl0 : 0 ≤ Real.log L := le_trans (by positivity : (0 : ℝ) ≤ 1200 * W) hl
  unfold Qak
  apply (Nat.le_floor_iff (by positivity : 0 ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W))).mpr
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 6 * W)).mpr
  linarith
theorem Qaq.QgH (hP : Qaq)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ Qak W L ∧
      Qag (L ^ (199 / 200 : ℝ)) W (Qak W L) ≤ L ∧
      ∀ i : ℕ, (QaE E (L ^ (199 / 200 : ℝ)) W i).Nonempty ∧
        W ≤ (∑ p ∈ QaE E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ∧
        (∑ p ∈ QaE E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ≤ 2 * W := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨A₀, _, hmass⟩ := hP.QfG E W hWp
  have hlarge := (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop A₀)
  filter_upwards [eventually_ge_atTop (1 : ℝ), QgO W hWp,
    hlarge] with L hL hJ hA
  exact ⟨hJ, Qce W L hWp hL,
    hmass (L ^ (199 / 200 : ℝ)) hA⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure PrimeSlotData (R N : ℕ) where
  forward : Fin R → Bool
  row : Fin N → Fin R
  isPadding : Fin N → Bool
  prime : Fin N → ℕ
namespace PrimeSlotData
variable {R N : ℕ}
def slots (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => a.row j = i ∧ a.isPadding j = b)
def factor (a : PrimeSlotData R N) (i : Fin R) (b : Bool) : ℕ :=
  ∏ j ∈ a.slots i b, a.prime j
def word (a : PrimeSlotData R N) : List SignedStep :=
  List.ofFn (fun i => ⟨a.forward i, a.factor i false, a.factor i true⟩)
end PrimeSlotData
namespace CrudeWordCode
variable {R N : ℕ}
def usedClasses (c : CrudeWordCode R N R) : Finset (Fin N) := univ.image c.2.1
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
def tupleClasses (c : CrudeWordCode R N R) : Finset c.usedClasses :=
  univ.filter (fun z => c.2.2.2 z.val = false)
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qad (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val
def columnTupleWord {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    List SignedStep := List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def centeredTuple (P : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹)
lemma Qfz (P : Finset ℕ) (n t : ℤ)
    (ht : ∀ p ∈ P, (p : ℤ) ∣ t) : centeredTuple P (n + t) = centeredTuple P n := by
  unfold centeredTuple
  apply prod_congr rfl
  intro p hp
  simp only [dvd_add_left (ht p hp)]
noncomputable def paddingDensity (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) : ℝ := by
  classical
  exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2
noncomputable def integerEdgeKeep (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) : Prop :=
  paddingDensity Q u eligible g n ≤ K / L ∧ extra n
noncomputable def Qbq (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℝ := by
  classical
  exact if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra m
    then L * u q * center n / (g n * g m) else 0
lemma QhY (h q d : ℕ) (n m : ℤ)
    (hm : m = n + (h * q * d : ℕ)) : (q : ℤ) ∣ m ↔ (q : ℤ) ∣ n := by
  rw [hm]
  apply dvd_add_left
  norm_cast
  exact dvd_mul_of_dvd_left (dvd_mul_left q h) d
noncomputable def Qbv (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) : ℝ := by
  classical
  exact if eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
    then L * u q / (g n) ^ 2 else 0
lemma QiL (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) (hL : 0 ≤ L) (hu : 0 ≤ u q) :
    0 ≤ Qbv Q u eligible g L K extra n q := by
  unfold Qbv
  split_ifs
  · exact div_nonneg (mul_nonneg hL hu) (sq_nonneg _)
  · exact le_rfl
lemma QcF (P : Finset ℕ) (h d : ℕ)
    (hd : ∀ p ∈ P, p ∣ d) (q : ℕ) (n : ℤ) :
    centeredTuple P (n + (h * q * d : ℕ)) = centeredTuple P n := by
  apply Qfz
  intro p hp
  exact_mod_cast dvd_mul_of_dvd_right (hd p hp) (h * q)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → Type*} [∀ i, Fintype (P i)]
noncomputable def familyTuple (value : (i : α) → P i → ℕ) (x : (i : α) → P i) : ℕ :=
  ∏ i, value i (x i)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma QdJ (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) :
    (familyTuple value x).primeFactors = univ.image (fun i => value i (x i)) := by
  classical
  have hprod : (∏ p ∈ univ.image (fun i => value i (x i)), p) = familyTuple value x := by
    rw [prod_image]
    · rfl
    · exact fun i _ j _ hij => hinj hij
  rw [← hprod]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hprime i (x i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcg {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma Qdu {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors = univ.image (fun j => (w j i).val) := by
  exact QdJ (fun _ p => p.val)
    (fun j p => hprime j _ p.property) (fun j => w j i)
    (Qcg (fun j => w j i) hdisjoint)
lemma QfW {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Squarefree (columnTuple w i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ l _ hne
    change IsRelPrime (w j i).val (w l i).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime j _ (w j i).property)
      (hprime l _ (w l i).property)).mpr
      (fun he => hne (Qcg (fun j => w j i) hdisjoint he))
  · intro j _
    exact (hprime j _ (w j i).property).squarefree
theorem QcQ {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun x : (j : Fin J) → P j => ∏ j, (x j).val) := by
  intro x y he
  change (∏ j, (x j).val) = (∏ j, (y j).val) at he
  funext j
  apply Subtype.ext
  have hp := hprime j _ (x j).property
  have hd : (x j).val ∣ ∏ l, (y l).val := by
    rw [← he]
    exact dvd_prod_of_mem (fun l => (x l).val) (mem_univ j)
  obtain ⟨l, _, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun l => (y l).val)).mp hd
  have hv : (x j).val = (y l).val :=
    (Nat.prime_dvd_prime_iff_eq hp (hprime l _ (y l).property)).mp hdiv
  have hjl : j = l := by
    by_contra hne
    exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne)))
      (x j).property (hv.symm ▸ (y l).property)
  subst l
  exact hv
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qbt {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)
lemma Qfy {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : Qag A W J ≤ L)
    {d : ℕ} (hd : d ∈ Qbt (fun j : Fin J => QaE E A W j)) :
    0 < d ∧ Real.log d ≤ 2 * L := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  constructor
  · exact prod_pos fun j _ => (Qa0 (x j).property).1.pos
  · exact (Qfw hA hW hL
      (fun j => (x j).val) (fun j => (x j).property)).le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def primeTuplePool {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.biUnion P
lemma QbG {J : ℕ} {P : Fin J → Finset ℕ} {p : ℕ} :
    p ∈ primeTuplePool P ↔ ∃ j, p ∈ P j := by
  simp only [primeTuplePool, mem_biUnion, mem_univ, true_and]
lemma Qii {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime) {p : ℕ} (hp : p ∈ primeTuplePool P) :
    p.Prime := by
  obtain ⟨j, hj⟩ := QbG.mp hp
  exact hprime j p hj
lemma Qcc (S : Finset ℕ) :
    Qae S = ∑ p ∈ S, 1 / (p : ℝ) := by
  unfold Qae
  simpa only [one_div] using sum_coe_sort S (fun p : ℕ => 1 / (p : ℝ))
lemma Qib {S T : Finset ℕ} (hST : S ⊆ T) :
    Qae S ≤ Qae T := by
  rw [Qcc, Qcc]
  exact sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)
lemma Qih {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Qae (primeTuplePool P) = ∑ j, Qae (P j) := by
  simp only [Qcc, primeTuplePool]
  apply sum_biUnion
  intro j _ l _ hne
  exact hdisjoint j l (Ne.symm hne)
lemma QcP {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {d : ℕ} (hd : d ∈ Qbt P) :
    Squarefree d ∧ d.primeFactors.card = J ∧ d.primeFactors ⊆ primeTuplePool P := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  have hf : (∏ j, (x j).val).primeFactors = univ.image (fun j => (x j).val) :=
    QdJ (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) x (Qcg x hdisjoint)
  refine ⟨?_, ?_, ?_⟩
  · exact QfW (fun j (_ : Fin 1) => x j) 0 hprime hdisjoint
  · rw [hf, card_image_of_injective _ (Qcg x hdisjoint),
      card_univ, Fintype.card_fin]
  · rw [hf]
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact QbG.mpr ⟨j, (x j).property⟩
lemma Qcw (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {q : ℕ} (hq : q ∈ Qav Q) : Squarefree q := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  have hprime (p : ℕ) (hp : p ∈ U) := hQ p ((mem_powerset.mp hU) hp)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hne
    change IsRelPrime p r
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime p hp) (hprime r hr)).mpr hne
  · intro p hp
    exact (hprime p hp).squarefree
noncomputable def QaG (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Qav Q).filter (fun q => q.primeFactors.card ≤ M)
noncomputable def Qcb {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (M : ℕ) (eligible : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((Qbt P).product (QaG Q M)).filter
    (fun dq => eligible dq.1 dq.2)
lemma QbF {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {M : ℕ} {eligible : ℕ → ℕ → Prop} {dq : ℕ × ℕ} :
    dq ∈ Qcb P Q M eligible ↔
      dq.1 ∈ Qbt P ∧ dq.2 ∈ Qav Q ∧
        dq.2.primeFactors.card ≤ M ∧ eligible dq.1 dq.2 := by
  rcases dq with ⟨d, q⟩
  simp only [Qcb, QaG, Finset.product_eq_sprod,
    mem_filter, Finset.mem_product]
  tauto
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qcz (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)
namespace Qcz
variable {R T : ℕ} {P Q : Finset ℕ}
noncomputable def weight (e : Qcz R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
end Qcz
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure Qab (h J M : ℕ) where
  P : Finset ℕ
  Q : Finset ℕ
  pairs : Finset (ℕ × ℕ)
  primeP : ∀ p ∈ P, p.Prime
  primeQ : ∀ p ∈ Q, p.Prime
  disjoint : Disjoint P Q
  excluded : ∀ p ∈ P, ¬p ∣ h
  tuple_squarefree : ∀ dq ∈ pairs, Squarefree dq.1
  padding_squarefree : ∀ dq ∈ pairs, Squarefree dq.2
  tuple_card : ∀ dq ∈ pairs, dq.1.primeFactors.card = J
  padding_card : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M
  tuple_pool : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P
  padding_pool : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q
namespace Qab
variable {h J M : ℕ} (F : Qab h J M)
lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp
lemma Qc3 (dq : ℕ × ℕ) (hdq : dq ∈ F.pairs) : Squarefree (dq.2 * dq.1) := by
  apply (Nat.squarefree_mul ?_).mpr
  · exact ⟨F.padding_squarefree _ hdq, F.tuple_squarefree _ hdq⟩
  · apply (Nat.disjoint_primeFactors (F.padding_squarefree _ hdq).ne_zero
      (F.tuple_squarefree _ hdq).ne_zero).mp
    exact F.disjoint.symm.mono (F.padding_pool _ hdq) (F.tuple_pool _ hdq)
lemma support_subset (s : ℕ) (c : Qaw F.pairs h s) :
    QbK (decodeStepWord c.val) ⊆ F.P ∪ F.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hdq := c.property.1.2.2.1 a (List.mem_toFinset.mp ha)
  rw [Nat.primeFactors_mul (F.padding_squarefree _ hdq).ne_zero
    (F.tuple_squarefree _ hdq).ne_zero, mem_union] at hpa
  rcases hpa with hpa | hpa
  · exact mem_union_right _ (F.padding_pool _ hdq hpa)
  · exact mem_union_left _ (F.tuple_pool _ hdq hpa)
noncomputable def residueLaw (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.independent (fun p => QaQ B p.val (F.prime p).pos (hB _ p.property))
def deletedEvent (s B : ℕ) (x : ↥(F.P ∪ F.Q) → Fin B) : Prop :=
  ∃ c : Qaw F.pairs h s,
    Qci (fun p : ↥(F.P ∪ F.Q) => p.val) h (decodeStepWord c.val)
      (fun p => ((x p).val : ZMod p.val))
lemma QdF (s B : ℕ) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    F.deletedEvent s B x ↔ ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs) n := by
  apply Qiu (fun p : ↥(F.P ∪ F.Q) => p.val) F.pairs h s _ n hn
    F.Qc3
  intro c q hq
  exact ⟨⟨q, F.support_subset s c hq⟩, rfl⟩
end Qab
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaj (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) : Finset ℕ := QaE E A W j.val
noncomputable def QaO (E : Finset ℕ) (A W : ℝ) (J : ℕ) : Finset ℕ :=
  primeTuplePool (Qaj E A W J)
lemma Qbe (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) (p : ℕ) (hp : p ∈ Qaj E A W J j) : p.Prime :=
  (Qa0 hp).1
lemma Qbd (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (j l : Fin J) (hne : l ≠ j) :
    Disjoint (Qaj E A W J j) (Qaj E A W J l) :=
  Qfv E A W hA hW
    (fun he => hne (Fin.ext he.symm))
lemma Qfq (E : Finset ℕ) (A W L : ℝ) (J : ℕ) :
    Disjoint (QaO E A W J) (Qam E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨j, hj⟩ := QbG.mp hp
  exact (disjoint_left.mp (QfE E A W L j.val)) hj hq
noncomputable def Qbn (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) : Qab h J M where
  P := QaO E A W J
  Q := Qam E L
  pairs := Qcb (Qaj E A W J) (Qam E L) M eligible
  primeP p hp := Qii (Qbe E A W J) hp
  primeQ _ hp := Qa8 hp
  disjoint := Qfq E A W L J
  excluded p hp := by
    obtain ⟨j, hj⟩ := QbG.mp hp
    intro hph
    have hs := Qa0 hj
    exact hs.2.2.1 (hE p hs.1 hph)
  tuple_squarefree dq hdq :=
    (QcP _ (Qbe E A W J)
      (Qbd E A W J hA hW) (QbF.mp hdq).1).1
  padding_squarefree dq hdq :=
    Qcw _ (fun _ hp => Qa8 hp)
      (QbF.mp hdq).2.1
  tuple_card dq hdq :=
    (QcP _ (Qbe E A W J)
      (Qbd E A W J hA hW) (QbF.mp hdq).1).2.1
  padding_card dq hdq := (QbF.mp hdq).2.2.1
  tuple_pool dq hdq :=
    (QcP _ (Qbe E A W J)
      (Qbd E A W J hA hW) (QbF.mp hdq).1).2.2
  padding_pool dq hdq :=
    Qcv _ (fun _ hp => Qa8 hp)
      (QbF.mp hdq).2.1
lemma Qdh (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ) :
    (d, q) ∈ (Qbn h J M E A W L eligible hA hW hE).pairs ↔
      d ∈ Qbt (Qaj E A W J) ∧
        q ∈ Qav (Qam E L) ∧
          q.primeFactors.card ≤ M ∧ eligible d q := QbF
lemma Qcm (E : Finset ℕ) (A W : ℝ) (J : ℕ) (j : Fin J) :
    Qaj E A W J j ⊆ QaO E A W J := by
  intro p hp
  exact QbG.mpr ⟨j, hp⟩
lemma Qdn (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : Qag A W J ≤ L)
    {p : ℕ} (hp : p ∈ QaO E A W J) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  obtain ⟨j, hj⟩ := QbG.mp hp
  exact Qfu hA hW j.isLt hL hj
lemma Qd2 (E : Finset ℕ) (L : ℝ) {p : ℕ}
    (hp : p ∈ Qam E L) : (p : ℝ) ≤ Real.exp L :=
  QhH (Real.exp_pos _).le (Finset.mem_sdiff.mp hp).1
lemma Qe2 (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hL : Qag A W J ≤ L)
    {p : ℕ}
    (hp : p ∈ (Qbn h J M E A W L eligible hA hW hE).P ∪
      (Qbn h J M E A W L eligible hA hW hE).Q) :
    p ≤ ⌊Real.exp L⌋₊ := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  rcases mem_union.mp hp with hp | hp
  · exact (Qdn E A W L J hA hW hL hp).2
  · exact Qd2 E L hp
lemma Qfr (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : Qag A W J ≤ L)
    {p : ℕ} (hp : p ∈ QaO E A W J) : ⌈Real.exp A⌉₊ ≤ p :=
  Nat.ceil_le.mpr (Qdn E A W L J hA hW hL hp).1.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qfs (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Qae (QaO E A W J) =
      ∑ j : Fin J, Qae (Qaj E A W J j) :=
  Qih _ (Qbd E A W J hA hW)
lemma Qft (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hmass : ∀ j : Fin J,
      W ≤ Qae (Qaj E A W J j) ∧
        Qae (Qaj E A W J j) ≤ 2 * W) :
    (J : ℝ) * W ≤ Qae (QaO E A W J) ∧
      Qae (QaO E A W J) ≤ J * (2 * W) := by
  rw [Qfs E A W J hA hW]
  constructor
  · calc
      _ = ∑ _j : Fin J, W := by simp
      _ ≤ _ := sum_le_sum (fun j _ => (hmass j).1)
  · calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => (hmass j).2)
      _ = _ := by simp
lemma QcO (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    (Qak W L : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qak W L : ℝ) ≤
      ((1 / 200 : ℝ) * Real.log L) / (6 * W) := Nat.floor_le (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
theorem Qaq.QgN (hP : Qaq)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      Qae (Qam E L) ≤ Real.log L := by
  obtain ⟨C, hC, hm⟩ := hP.Qh0 E
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp (4 * C))]
      with L hL hLC
  have hlog : 4 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  rw [Qcc]
  linarith [hm L hL]
theorem Qaq.QdH (hP : Qaq)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := Qak W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ Qae (Qaj E A W J j) ∧
        Qae (Qaj E A W J j) ≤ 2 * W ∧
        Qae (Qaj E A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ Qae (QaO E A W J) ∧
      Qae (QaO E A W J) ≤ Real.log L / 600 ∧
      Qae (QaO E A W J) ≤ L ^ (2 : ℕ) ∧
      Qae (Qam E L) ≤ L ^ (2 : ℕ) := by
  filter_upwards [hP.QgH E W hW,
    hP.QgN E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  let J := Qak W L
  let A := L ^ (199 / 200 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := Real.rpow_nonneg hLp.le _
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hmass (j : Fin J) :
      W ≤ Qae (Qaj E A W J j) ∧
        Qae (Qaj E A W J j) ≤ 2 * W := by
    simpa only [Qcc, Qaj, A] using (hs.2.2 j.val).2
  have hp := Qft E A W J hA hWp.le hmass
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hs.1
  have hpoolone : 1 ≤ Qae (QaO E A W J) := by
    have hprod : 1 ≤ (J : ℝ) * W := hW.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hWp.le)
    exact hprod.trans hp.1
  have hpoollog : Qae (QaO E A W J) ≤ Real.log L / 600 := by
    have hb := QcO W L hWp hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hb
    nlinarith [hp.2]
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hLsq : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hpoolpoly : Qae (QaO E A W J) ≤ L ^ (2 : ℕ) := by
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
    exact hpoollog.trans ((by linarith : Real.log L / 600 ≤ Real.log L).trans
      (hlog.trans hLsq))
  refine ⟨hs.1, ?_, hpoolone, hpoollog, hpoolpoly, hq.trans (hlog.trans hLsq)⟩
  intro j
  refine ⟨hW.trans (hmass j).1, (hmass j).2, ?_⟩
  exact (Qib (Qcm E A W J j)).trans hpoolpoly
lemma QcE (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 < A) (hW : 1 ≤ W) (hL : Qag A W J ≤ L)
    {d : ℕ} (hd : d ∈ Qbt (Qaj E A W J)) :
    d ≤ ⌊Real.exp (2 * L)⌋₊ := by
  have hb := Qfy hA hW hL hd
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hb.1
  simpa only [Real.exp_log hdpos] using Real.exp_le_exp.mpr hb.2
lemma Qfx (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 < A) (hW : 1 ≤ W) (hL : Qag A W J ≤ L)
    (x : (j : Fin J) → Qaj E A W J j) (j : Fin J) :
    (∏ i ∈ univ.erase j, (x i).val) ≤ ⌊Real.exp (2 * L)⌋₊ := by
  apply le_trans _ (QcE E A W L J hA hW hL
    (mem_image.mpr ⟨x, mem_univ _, rfl⟩))
  exact Nat.le_of_dvd (prod_pos (fun i _ => (Qa0 (x i).property).1.pos))
    (prod_dvd_prod_of_subset (univ.erase j) univ (fun i => (x i).val) (erase_subset _ _))
lemma QhM {L η : ℝ} {d q : ℕ}
    (hη : 0 < η) (hηone : η ≤ 1) (hd : 0 < d)
    (he : Qbk L η d q) : q ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  by_cases hq : q = 0
  · simp [hq]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  let j := paddingBin η 0 (Real.log (d * q : ℕ))
  have hj := (QdV L η j hη).mp he.2
  have hx := (Qd0 η 0 (Real.log (d * q : ℕ)) j hη).mp rfl
  simp only [add_zero] at hx
  have hxupper : Real.log (d * q : ℕ) ≤ 100 * L + 1 := by
    nlinarith [hj.2, hx.2]
  have hqlog : Real.log q ≤ Real.log (d * q : ℕ) := by
    rw [Nat.cast_mul, Real.log_mul hd0 hq0]
    linarith [log_nat_nonneg d]
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hqp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  simpa only [Real.exp_log hqp] using Real.exp_le_exp.mpr (hqlog.trans hxupper)
lemma Qe0 (h J M : ℕ) (E : Finset ℕ)
    (A W L η : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → Qbk L η d q)
    {dq : ℕ × ℕ}
    (hdq : dq ∈ (Qbn h J M E A W L eligible hA hW hE).pairs) :
    dq.2 ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  have hm := (Qdh h J M E A W L eligible hA hW hE
    dq.1 dq.2).mp hdq
  have hs := (Qbn h J M E A W L eligible hA hW hE).tuple_squarefree dq hdq
  exact QhM hη hηone (Nat.pos_of_ne_zero hs.ne_zero)
    (he dq.1 dq.2 hm.2.2.2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
section Paths
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
lemma sum_fin_cons {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) :
    ∑ v, f v = ∑ a, ∑ v : Fin k → V, f (Fin.cons a v) := by
  have he := (Fin.consEquiv (fun _ : Fin (k + 1) => V)).sum_comp f
  change (∑ p : V × (Fin k → V), f (Fin.cons p.1 p.2)) = ∑ v, f v at he
  simpa only [Fintype.sum_prod_type] using he.symm
def QaF (A : Matrix V V ℝ) : ℝ := ∑ x, ∑ y, (A x y) ^ 2
end Paths
section Nonbacktracking
variable {D V : Type*} [DecidableEq D]
variable [DecidableEq V]
end Nonbacktracking
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]
noncomputable def shiftMatrix (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) : Matrix V V ℝ := by
  classical
  exact fun i j => ∑ e, if next e (embed i) = embed j then weight e (embed i) else 0
noncomputable def QaZ (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (e : E) (x : S) : ℝ := by
  classical
  exact if next e x ∈ Set.range embed then weight e x else 0
omit [DecidableEq V] [Fintype E] in
lemma QiO (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (e : E) (x : S)
    (hw : QaZ embed next weight e x ≠ 0) :
    next e x ∈ Set.range embed ∧ weight e x ≠ 0 := by
  classical
  unfold QaZ at hw
  split_ifs at hw with he
  · exact ⟨he, hw⟩
  · contradiction
def shiftWordEnd (next : E → S → S) : {k : ℕ} → S → (Fin k → E) → S
  | 0, x, _ => x
  | _k + 1, x, w => shiftWordEnd next (next (w 0) x) (Fin.tail w)
noncomputable def shiftWordWeight (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) : {k : ℕ} → S → (Fin k → E) → ℝ
  | 0, _, _ => 1
  | _k + 1, x, w => QaZ embed next weight (w 0) x *
      shiftWordWeight embed next weight (next (w 0) x) (Fin.tail w)
noncomputable def shiftWordTerm (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) {k : ℕ} (x y : S) (w : Fin k → E) : ℝ := by
  classical
  exact if shiftWordEnd next x w = y then shiftWordWeight embed next weight x w else 0
omit [DecidableEq V] [Fintype E] in
lemma Qer (embed : V → S) (hinj : Function.Injective embed)
    (z : S) (f : S → ℝ) :
    (∑ j, if z = embed j then f (embed j) else 0) =
      if z ∈ Set.range embed then f z else 0 := by
  classical
  by_cases hz : z ∈ Set.range embed
  · obtain ⟨j, rfl⟩ := hz
    have he (i : V) : embed j = embed i ↔ j = i := hinj.eq_iff
    simp [he]
  · have he (j : V) : z ≠ embed j := fun h => hz ⟨j, h.symm⟩
    simp [he, hz]
omit [DecidableEq V] in
lemma Qjd (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (i : V) (f : S → ℝ) :
    (∑ j, shiftMatrix embed next weight i j * f (embed j)) =
      ∑ e, QaZ embed next weight e (embed i) * f (next e (embed i)) := by
  classical
  simp only [shiftMatrix, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have he (j : V) :
      (if next e (embed i) = embed j then weight e (embed i) else 0) * f (embed j) =
        if next e (embed i) = embed j then weight e (embed i) * f (embed j) else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Qer embed hinj (next e (embed i))
    (fun z => weight e (embed i) * f z)]
  unfold QaZ
  split_ifs <;> simp
omit [DecidableEq V] [Fintype E] in
lemma Qji (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) {k : ℕ} (x y : S) (e : E) (w : Fin k → E) :
    shiftWordTerm embed next weight x y (Fin.cons e w) =
      QaZ embed next weight e x *
        shiftWordTerm embed next weight (next e x) y w := by
  classical
  simp only [shiftWordTerm, shiftWordEnd, shiftWordWeight, Fin.cons_zero, Fin.tail_cons]
  split_ifs <;> simp
theorem Qjg (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (k : ℕ) (i j : V) :
    (shiftMatrix embed next weight ^ k) i j =
      ∑ w : Fin k → E, shiftWordTerm embed next weight (embed i) (embed j) w := by
  classical
  induction k generalizing i with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, shiftWordTerm, shiftWordEnd, shiftWordWeight,
        hinj.eq_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        pow_zero, one_smul]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih]
      rw [Qjd embed hinj next weight i
        (fun x => ∑ w : Fin k → E, shiftWordTerm embed next weight x (embed j) w)]
      rw [sum_fin_cons]
      simp_rw [mul_sum, Qji]
theorem Qjh (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (k : ℕ) :
    QaF (shiftMatrix embed next weight ^ k) =
      ∑ i, ∑ j, ∑ u : Fin k → E, ∑ v : Fin k → E,
        shiftWordTerm embed next weight (embed i) (embed j) u *
          shiftWordTerm embed next weight (embed i) (embed j) v := by
  unfold QaF
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Qjg embed hinj, pow_two, sum_mul]
  simp_rw [mul_sum]
omit [DecidableEq V] [Fintype E] in
lemma Qjj (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) {k : ℕ} (x : S) (w : Fin k → E)
    (hx : x ∈ Set.range embed) (hw : shiftWordWeight embed next weight x w ≠ 0) :
    shiftWordEnd next x w ∈ Set.range embed := by
  classical
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
      have hp := mul_ne_zero_iff.mp hw
      have hn : next (w 0) x ∈ Set.range embed := by
        by_contra hn
        exact hp.1 (by simp [QaZ, hn])
      exact ih (next (w 0) x) (Fin.tail w) hn hp.2
omit [DecidableEq V] [Fintype E] in
lemma Qjq (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) {k : ℕ} (i : V)
    (u v : Fin k → E) :
    (∑ j, shiftWordTerm embed next weight (embed i) (embed j) u *
      shiftWordTerm embed next weight (embed i) (embed j) v) =
      if shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v then
        shiftWordWeight embed next weight (embed i) u *
          shiftWordWeight embed next weight (embed i) v else 0 := by
  classical
  by_cases he : shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v
  · have ht (j : V) : shiftWordTerm embed next weight (embed i) (embed j) u *
        shiftWordTerm embed next weight (embed i) (embed j) v =
        if shiftWordEnd next (embed i) u = embed j then
          shiftWordWeight embed next weight (embed i) u *
            shiftWordWeight embed next weight (embed i) v else 0 := by
      simp only [shiftWordTerm, ← he]
      split_ifs <;> simp
    simp_rw [ht]
    rw [Qer embed hinj _ (fun _ =>
      shiftWordWeight embed next weight (embed i) u *
        shiftWordWeight embed next weight (embed i) v)]
    by_cases hm : shiftWordEnd next (embed i) u ∈ Set.range embed
    · rw [if_pos hm, if_pos he]
    · have hz : shiftWordWeight embed next weight (embed i) u = 0 := by
        by_contra hz
        exact hm (Qjj embed next weight (embed i) u ⟨i, rfl⟩ hz)
      rw [if_neg hm, if_pos he, hz, zero_mul]
  · have ht (j : V) : shiftWordTerm embed next weight (embed i) (embed j) u *
        shiftWordTerm embed next weight (embed i) (embed j) v = 0 := by
      unfold shiftWordTerm
      split_ifs with hu hv
      · exact (he (hu.trans hv.symm)).elim
      all_goals simp
    simp [ht, he]
theorem Qjf (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : E → S → ℝ) (k : ℕ) :
    QaF (shiftMatrix embed next weight ^ k) =
      ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        if shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v then
          shiftWordWeight embed next weight (embed i) u *
            shiftWordWeight embed next weight (embed i) v else 0 := by
  classical
  rw [Qjh embed hinj]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  exact Qjq embed hinj next weight i u v
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qay (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ) : ℝ :=
  if a.forward then
    Qbq Q u eligible g center L K extra h a.tuple a.padding n
      (n + a.displacement h)
  else
    Qbq Q u eligible g center L K extra h a.tuple a.padding
      (n + a.displacement h) n
lemma Qjm (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ)
    (ha : Qay Q u eligible g center L K extra h a n ≠ 0) :
    a.padding ∈ Q ∧ eligible a.padding ∧ (a.padding : ℤ) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra (n + a.displacement h) := by
  classical
  rcases a with ⟨b, d, q⟩
  cases b
  · simp only [Qay, SignedStep.forward, SignedStep.tuple, SignedStep.padding, Bool.false_eq_true, ↓reduceIte] at ha
    unfold Qbq at ha
    split_ifs at ha with he
    · refine ⟨he.1, he.2.2.1, ?_, he.2.2.2.2.2, he.2.2.2.2.1⟩
      exact (QhY h q d _ _ he.2.1).mpr he.2.2.2.1
    · contradiction
  · simp only [Qay, SignedStep.forward, SignedStep.tuple, SignedStep.padding, ↓reduceIte] at ha
    unfold Qbq at ha
    split_ifs at ha with he
    · exact ⟨he.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩
    · contradiction
variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
def Qaf (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (e : D × (Q × Bool)) (x : D × ℤ) : D × ℤ :=
  (e.1, x.2 + (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
variable {D V : Type*}
def integerStepWord (Q : Finset ℕ) (tuple : D → ℕ) {k : ℕ}
    (w : Fin k → D × (Q × Bool)) : List SignedStep :=
  (List.ofFn w).map (fun e => ⟨e.2.2, tuple e.1, e.2.1⟩)
lemma Qcs (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    (shiftWordEnd (Qaf Q tuple h) x w).2 =
      x.2 + Qac h (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordEnd, integerStepWord]
  | succ k ih =>
      rw [shiftWordEnd, ih]
      simp only [integerStepWord, List.ofFn_succ, List.map_cons, Qa4,
        Qaf, Fin.tail_def]
      ring
lemma QdO (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ) {k : ℕ}
    (x : D × ℤ) (u v : Fin k → D × (Q × Bool))
    (he : shiftWordEnd (Qaf Q tuple h) x u =
      shiftWordEnd (Qaf Q tuple h) x v) :
    Qac h (integerStepWord Q tuple u ++ reverseWord (integerStepWord Q tuple v)) = 0 := by
  have hs := congrArg Prod.snd he
  rw [Qcs, Qcs] at hs
  rw [Qez, Qc5]
  omega
lemma Qjl (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ) :
    Qay Q u eligible g center L K extra h a.flip (n + a.displacement h) =
      Qay Q u eligible g center L K extra h a n := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [Qay, SignedStep.flip, SignedStep.displacement, SignedStep.forward, SignedStep.tuple, SignedStep.padding]
lemma QcW (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ)
    (hperiod : ∀ q ∈ Q, ∀ z, center (z + (h * q * a.tuple : ℕ)) = center z) :
    Qay Q u eligible g center L K extra h a n =
      if a.padding ∈ Q ∧ eligible a.padding ∧ (a.padding : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra (n + a.displacement h) then
        L * u a.padding * center n / (g n * g (n + a.displacement h)) else 0 := by
  classical
  rcases a with ⟨b, d, q⟩
  by_cases hq : q ∈ Q
  · cases b
    · have hd : (SignedStep.mk false d q).displacement h = -(h * q * d : ℕ) := by
        simp [SignedStep.displacement, Nat.cast_mul]
      have hn : n + -(h * q * d : ℕ) + (h * q * d : ℕ) = n := by ring
      have hc : center (n + -(h * q * d : ℕ)) = center n := by
        have hh := hperiod q hq (n + -(h * q * d : ℕ))
        rw [hn] at hh
        exact hh.symm
      have hqd : (q : ℤ) ∣ n + -(h * q * d : ℕ) ↔ (q : ℤ) ∣ n := by
        apply dvd_add_left
        apply dvd_neg.mpr
        exact_mod_cast dvd_mul_of_dvd_left (dvd_mul_left q h) d
      simp only [Qay, SignedStep.forward, SignedStep.tuple, SignedStep.padding, Bool.false_eq_true, ↓reduceIte, hd, Qbq,
        hq, hn, true_and, hqd, hc]
      rw [mul_comm (g (n + -(h * q * d : ℕ))) (g n)]
      congr 1
      apply propext
      tauto
    · have hd : (SignedStep.mk true d q).displacement h = (h * q * d : ℕ) := by
        simp [SignedStep.displacement, Nat.cast_mul]
      simp [Qay, Qbq, hd]
  · cases b <;> simp [Qay, Qbq, hq]
variable [DecidableEq D]
variable [Fintype V]
variable [Fintype D] [DecidableEq V]
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qaa (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (n : ℤ) : List SignedStep → ℝ
  | [] => 1
  | a :: w => weight a n * Qaa h weight (n + a.displacement h) w
lemma Qi2 (h : ℕ) (a b : SignedStep → ℤ → ℝ)
    (n : ℤ) (w : List SignedStep) :
    Qaa h (fun t x => a t x * b t x) n w =
      Qaa h a n w * Qaa h b n w := by
  induction w generalizing n with
  | nil => simp [Qaa]
  | cons t w ih => simp only [Qaa, ih]; ring
lemma QcU (h : ℕ) {a b : SignedStep → ℤ → ℝ}
    (hab : ∀ t x, a t x = b t x) (n : ℤ) (w : List SignedStep) :
    Qaa h a n w = Qaa h b n w := by
  have he : a = b := funext (fun t => funext (hab t))
  rw [he]
theorem Qi4 (h : ℕ) (a : SignedStep → ℤ → ℝ)
    (g : ℤ → ℝ) (hg : ∀ n, g n ≠ 0) (n : ℤ) (w : List SignedStep) :
    Qaa h (fun t x => a t x / (g x * g (x + t.displacement h))) n w =
      Qaa h (fun t x => a t x / (g x) ^ 2) n w *
        g n / g (n + Qac h w) := by
  induction w generalizing n with
  | nil => simp [Qaa, hg]
  | cons t w ih =>
      rw [Qaa, ih, Qaa, Qa4]
      rw [← add_assoc]
      field_simp [hg n, hg (n + t.displacement h),
        hg (n + t.displacement h + Qac h w)]
theorem Qi0 (h : ℕ) (a : SignedStep → ℤ → ℝ)
    (g : ℤ → ℝ) (hg : ∀ n, g n ≠ 0) (n : ℤ) (w : List SignedStep)
    (hclosed : Qac h w = 0) :
    Qaa h (fun t x => a t x / (g x * g (x + t.displacement h))) n w =
      Qaa h (fun t x => a t x / (g x) ^ 2) n w := by
  rw [Qi4 h a g hg, hclosed, add_zero, mul_div_cancel_right₀ _ (hg n)]
theorem Qjk (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (center : SignedStep → ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hg : ∀ n, g n ≠ 0)
    (hperiod : ∀ t, ∀ q ∈ Q, ∀ z, center t (z + (h * q * t.tuple : ℕ)) = center t z)
    (hclosed : Qac h w = 0) :
    Qaa h (fun t x =>
      Qay Q u (eligible t) g (center t) L K (extra t) h t x) n w =
      Qaa h (fun t x =>
        if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : ℤ) ∣ x ∧
          integerEdgeKeep Q u (eligible t) g L K (extra t) x ∧
          integerEdgeKeep Q u (eligible t) g L K (extra t) (x + t.displacement h)
        then L * u t.padding * center t x / (g x) ^ 2 else 0) n w := by
  let a : SignedStep → ℤ → ℝ := fun t x =>
    if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : ℤ) ∣ x ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) x ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) (x + t.displacement h)
    then L * u t.padding * center t x else 0
  calc
    _ = Qaa h (fun t x => a t x / (g x * g (x + t.displacement h))) n w := by
      apply QcU
      intro t x
      rw [QcW Q u (eligible t) g (center t) L K (extra t) h t x
        (hperiod t)]
      dsimp only [a]
      split_ifs <;> simp
    _ = Qaa h (fun t x => a t x / (g x) ^ 2) n w :=
      Qi0 h a g hg n w hclosed
    _ = _ := by
      apply QcU
      intro t x
      dsimp only [a]
      split_ifs <;> simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def QbT (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) {m:ℕ} : ℕ → ℤ → (Fin m → Q) → ℝ :=
  Nat.rec (motive := fun r => ℕ → ℤ → (Fin r → Q) → ℝ) (fun _ _ _ => 1)
    (fun _ prev i n q => weight i n (q 0).val * prev (i+1) (next i n (q 0).val) (Fin.tail q)) m
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QbI {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : Qad J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : Qad J (2 * k) P → ℕ → ℤ → Prop)
    (next : Qad J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (n : ℤ) (w : Qad J (2 * k) P) (q : Fin (2 * k) → Q) : ℝ :=
  QbT Q
    (fun i n q => Qbv Q u (eligible w i) g L K (extra w i) n q)
    (next w) 0 n q
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem QhX (Q : Finset ℕ)
    (weight : ℕ → ℤ → ℕ → ℝ) (next : ℕ → ℤ → ℕ → ℤ)
    {m : ℕ} (i : ℕ) (n : ℤ) (q : Fin m → Q) (site : Fin (m + 1) → ℤ)
    (hzero : site 0 = n)
    (hstep : ∀ t : Fin m, site t.succ = next (i + t.val) (site t.castSucc) (q t).val) :
    QbT Q weight next i n q =
      ∏ t : Fin m, weight (i + t.val) (site t.castSucc) (q t).val := by
  induction m generalizing i n with
  | zero => simp [QbT]
  | succ m ih =>
      change weight i n (q 0).val * QbT Q weight next (i+1) (next i n (q 0).val) (Fin.tail q) = _
      rw [Fin.prod_univ_succ]
      have hz : site (Fin.succ 0) = next i n (q 0).val := by
        simpa only [Fin.val_zero, Nat.add_zero, Fin.castSucc_zero, hzero] using hstep 0
      have hs : ∀ t : Fin m, (fun u : Fin (m + 1) => site u.succ) t.succ =
          next (i + 1 + t.val) ((fun u : Fin (m + 1) => site u.succ) t.castSucc)
            ((Fin.tail q) t).val := by
        intro t
        simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 t.val,
          Fin.succ_castSucc, Fin.tail] using hstep t.succ
      rw [ih (i + 1) _ (Fin.tail q) (fun u => site u.succ) hz hs]
      simp only [Fin.val_zero, Nat.add_zero, Fin.castSucc_zero, hzero]
      congr 1
      apply prod_congr rfl
      intro t _
      simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 t.val,
        Fin.succ_castSucc, Fin.tail]
lemma QeA (h : ℕ) (word : List SignedStep) (t : ℕ) :
    Qac h (word.take (t + 1)) =
      Qac h (word.take t) + QaN h word t := by
  simp only [Qc6, sum_range_succ]
theorem QhW {Q : Finset ℕ} {m : ℕ}
    (h : ℕ) (step : Fin m → SignedStep) (q : Fin m → Q)
    (weight : ℕ → ℤ → ℕ → ℝ) (next : ℕ → ℤ → ℕ → ℤ) (n : ℤ)
    (hnext : ∀ t : Fin m, ∀ z, next t.val z (q t).val = z + (step t).displacement h) :
    QbT Q weight next 0 n q =
      ∏ t : Fin m, weight t.val
        (n + Qac h ((List.ofFn step).take t.val)) (q t).val := by
  let site (t : Fin (m + 1)) := n + Qac h ((List.ofFn step).take t.val)
  have hz : site 0 = n := by simp [site]
  have hs (t : Fin m) : site t.succ = next (0 + t.val) (site t.castSucc) (q t).val := by
    rw [Nat.zero_add, hnext]
    simp only [site, Fin.val_succ, Fin.val_castSucc, QeA]
    have ht : QaN h (List.ofFn step) t.val = (step t).displacement h := by
      simp only [QaN, List.getElem?_ofFn, t.isLt, dite_true, Fin.eta,
        Option.map_some, Option.getD_some]
    rw [ht, add_assoc]
  simpa only [Nat.zero_add, site, Fin.val_castSucc] using
    QhX Q weight next 0 n q site hz hs
theorem QiG {J k : ℕ}
    {P : Fin J → Finset ℕ} (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : Qad J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : Qad J (2 * k) P → ℕ → ℤ → Prop)
    (next : Qad J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (h : ℕ) (n : ℤ) (w : Qad J (2 * k) P)
    (forward : Fin (2 * k) → Bool) (q : Fin (2 * k) → Q)
    (hnext : ∀ i : Fin (2 * k), ∀ z, next w i.val z (q i).val =
      z + (SignedStep.mk (forward i) (columnTuple w i) (q i).val).displacement h) :
    QbI Q u eligible g L K extra next n w q =
      ∏ i : Fin (2 * k), Qbv Q u (eligible w i.val) g L K (extra w i.val)
        (n + Qac h ((columnTupleWord w forward (fun i => (q i).val)).take i.val))
        (q i).val := by
  exact QhW h
    (fun i => SignedStep.mk (forward i) (columnTuple w i) (q i).val) q
    (fun i z r => Qbv Q u (eligible w i) g L K (extra w i) z r)
    (next w) n hnext
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qan (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (t : SignedStep) (n : ℤ) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧ (t.padding : ℤ) ∣ n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) n ∧
      integerEdgeKeep Q u (eligible t) g L K (extra t) (n + t.displacement h)
  then L * u t.padding / (g n) ^ 2 else 0
lemma QcS (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : ℤ) :
    0 ≤ Qan Q u eligible g L K extra h t n := by
  unfold Qan
  split_ifs
  · exact div_nonneg (mul_nonneg hL (hu _)) (sq_nonneg _)
  · exact le_rfl
lemma QiJ (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (t : SignedStep) (n : ℤ) :
    Qan Q u eligible g L K extra h t n ≤
      Qbv Q u (eligible t) g L K (extra t) n t.padding := by
  unfold Qan
  split_ifs with ht
  · have hs : eligible t t.padding ∧ (t.padding : ℤ) ∣ n ∧
        integerEdgeKeep Q u (eligible t) g L K (extra t) n :=
      ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    simp only [Qbv, if_pos hs, le_refl]
  · exact QiL Q u (eligible t) g L K (extra t) n t.padding hL (hu _)
theorem Qdq (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (center : SignedStep → ℤ → ℝ)
    (L K : ℝ) (extra : SignedStep → ℤ → Prop) (h : ℕ) (n : ℤ) (word : List SignedStep)
    (hg : ∀ n, g n ≠ 0)
    (hperiod : ∀ t, ∀ q ∈ Q, ∀ z, center t (z + (h * q * t.tuple : ℕ)) = center t z)
    (hclosed : Qac h word = 0) :
    Qaa h (fun t x =>
      Qay Q u (eligible t) g (center t) L K (extra t) h t x) n word =
      Qaa h (Qan Q u eligible g L K extra h) n word *
        Qaa h center n word := by
  rw [Qjk Q u eligible g center L K extra h n word
    hg hperiod hclosed]
  rw [← Qi2]
  apply QcU
  intro t x
  unfold Qan
  split_ifs <;> ring
lemma Qi3 (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (hw : ∀ t n, 0 ≤ weight t n) (n : ℤ) (word : List SignedStep) :
    0 ≤ Qaa h weight n word := by
  induction word generalizing n with
  | nil => exact zero_le_one
  | cons t word ih => exact mul_nonneg (hw t n) (ih _)
theorem Qa3 {m : ℕ} (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (step : Fin m → SignedStep) (n : ℤ) :
    Qaa h weight n (List.ofFn step) =
      ∏ i : Fin m, weight (step i) (n + Qac h ((List.ofFn step).take i.val)) := by
  induction m generalizing n with
  | zero => simp [Qaa]
  | succ m ih =>
      rw [List.ofFn_succ, Qaa, ih, Fin.prod_univ_succ]
      simp only [Fin.val_zero, List.take_zero, Qc4, add_zero]
      congr 1
      apply prod_congr rfl
      intro i _
      simp only [Fin.val_succ, List.take_succ_cons, Qa4,
        add_assoc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QbY {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + Qac h (w.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QgS :
    ∀ᶠ L : ℝ in atTop,
      L ^ (1 / 12 : ℝ) / 32 ≤ ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ∧
        ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤ L := by
  have hr := (tendsto_rpow_atTop (show 0 < (1 / 12 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 32)
  filter_upwards [eventually_ge_atTop 1, hr] with L hL hpow
  have hf := Nat.lt_floor_add_one (L ^ (1 / 12 : ℝ))
  have hd : ⌊L ^ (1 / 12 : ℝ)⌋₊ < 8 * (⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 + 1) := by
    have he := Nat.mod_add_div ⌊L ^ (1 / 12 : ℝ)⌋₊ 8
    have hm := Nat.mod_lt ⌊L ^ (1 / 12 : ℝ)⌋₊ (show 0 < 8 by decide)
    omega
  have hd' : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) <
      8 * ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) + 8 := by exact_mod_cast hd
  constructor
  · linarith
  · apply (show ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤
        (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) by exact_mod_cast Nat.div_le_self _ 8).trans
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 12 : ℝ) ≤ 1 by norm_num)
end TPC
end OAI
namespace OAI
namespace TPC.Qab
open Finset
open scoped Classical
variable {h J M : ℕ} (F : Qab h J M)
lemma catalog_pairs (s : ℕ) (c : Qaw F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : (t.tuple, t.padding) ∈ F.pairs :=
  c.property.1.2.2.1 t ht
lemma Qfp (s : ℕ) (c : Qaw F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : Squarefree (t.padding * t.tuple) :=
  F.Qc3 _ (F.catalog_pairs s c t ht)
end TPC.Qab
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qfg {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (w : List SignedStep) (a n : ℤ) (x : ι → Fin B)
    (hn : ∀ i, (n : ZMod (p i)) = ((x i).val : ZMod (p i)))
    (hsq : ∀ t ∈ w, Squarefree (t.padding * t.tuple))
    (hcover : ∀ q ∈ QbK w, ∃ i, p i = q) :
    QbY p h w a B x ↔ PositiveWord h (n + a) w := by
  let r (i : ι) : ZMod (p i) := ((x i).val : ZMod (p i)) + (a : ZMod (p i))
  have hr : ∀ i, ((n + a : ℤ) : ZMod (p i)) = r i := by
    intro i
    simp only [Int.cast_add, hn, r]
  rw [← Qef p h w r (n + a) hr hsq hcover]
  constructor
  · intro ht k i hi
    change ((x i).val : ZMod (p i)) + (a : ZMod (p i)) = _
    rw [ht k i hi, Int.cast_add]
    ring
  · intro ht k i hi
    have he := ht k i hi
    change ((x i).val : ZMod (p i)) + (a : ZMod (p i)) = _ at he
    change ((x i).val : ZMod (p i)) = _
    rw [Int.cast_add]
    calc
      _ = (((x i).val : ZMod (p i)) + (a : ZMod (p i))) - a := by ring
      _ = _ := by rw [he]; ring
noncomputable def Qbp {h J M : ℕ}
    (F : Qab h J M) (s B D : ℕ) (main : List SignedStep)
    (x : ↥(F.P ∪ F.Q) → Fin B) : ℝ :=
  QbJ
    (fun a : Fin (D + 1) × Qaw F.pairs h s => fun z => decide
      (QbY (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (Qac h (main.take (min a.1.val main.length))) B z)) x
theorem Qdl {h J M : ℕ}
    (F : Qab h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    Qbp F s B D main x ≠ 0 ↔
      ∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + Qac h (main.take v)) := by
  have htest (a : Fin (D + 1) × Qaw F.pairs h s) :
      QbY (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (Qac h (main.take (min a.1.val main.length))) B x ↔
      PositiveWord h (n + Qac h (main.take (min a.1.val main.length)))
        (decodeStepWord a.2.val) := by
    apply Qfg _ h B _ _ n x hn
    · exact F.Qfp s a.2
    · intro q hq
      exact ⟨⟨q, F.support_subset s a.2 hq⟩, rfl⟩
  have hne : Qbp F s B D main x ≠ 0 ↔
      ∀ a : Fin (D + 1) × Qaw F.pairs h s,
        ¬PositiveWord h (n + Qac h (main.take (min a.1.val main.length)))
          (decodeStepWord a.2.val) := by
    unfold Qbp QbJ
    rw [prod_ne_zero_iff]
    constructor
    · intro hx a ha
      have hz := hx a (mem_univ a)
      have ht := (htest a).mpr ha
      simp [ht] at hz
    · intro hx a _
      have ht : ¬QbY (fun p : ↥(F.P ∪ F.Q) => p.val) h
          (decodeStepWord a.2.val)
          (Qac h (main.take (min a.1.val main.length))) B x :=
        fun hp => hx a ((htest a).mp hp)
      simp [ht]
  rw [hne]
  constructor
  · intro ha v hv ⟨w, hw, hm⟩
    obtain ⟨c, hc⟩ := QcZ F.pairs s w hm.1.2.1 hm.1.2.2.1
    have hcm : MinimalWord (QbZ h s (fun d q => (d, q) ∈ F.pairs))
        (decodeStepWord c) := by rw [hc]; exact hm
    have hh := ha (⟨v, by omega⟩, ⟨c, hcm⟩)
    rw [min_eq_left hv, hc] at hh
    exact hh hw
  · intro ha a hw
    exact ha (min a.1.val main.length) (Nat.min_le_right _ _)
      ⟨decodeStepWord a.2.val, hw, a.2.property⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QjH {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) :
    QbJ I x = if ∀ w, I w x = false then 1 else 0 := by
  unfold QbJ
  split_ifs with hI
  · apply prod_eq_one
    intro w _
    simp only [hI w, Bool.false_eq_true, ite_false, sub_zero]
  · obtain ⟨w, hw⟩ := not_forall.mp hI
    have ht : I w x = true := Bool.eq_true_of_not_eq_false hw
    apply prod_eq_zero (mem_univ w)
    simp [ht]
lemma QjI {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) (hx : QbJ I x ≠ 0) :
    QbJ I x = 1 := by
  rw [QjH] at hx ⊢
  split_ifs with hI
  · rfl
  · simp [hI] at hx
theorem Qff {h J M : ℕ}
    (F : Qab h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    Qbp F s B D main x =
      if ∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + Qac h (main.take v)) then 1 else 0 := by
  split_ifs with hkeep
  · exact QjI _ x
      ((Qdl F s B D main hD x n hn).mpr hkeep)
  · by_contra hne
    exact hkeep ((Qdl F s B D main hD x n hn).mp hne)
theorem Qfe {h J M : ℕ}
    (F : Qab h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (hlen : 0 < main.length) (hclosed : Qac h main = 0)
    (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    Qbp F s B D main x =
      ∏ v : Fin main.length,
        if ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
          (n + Qac h (main.take v.val)) then (0 : ℝ) else 1 := by
  have he : (∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + Qac h (main.take v))) ↔
      (∀ v < main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + Qac h (main.take v))) := by
    constructor
    · exact fun hh v hv => hh v hv.le
    · intro hh v hv
      rcases lt_or_eq_of_le hv with hv | rfl
      · exact hh v hv
      · simpa only [List.take_length, hclosed, add_zero, List.take_zero,
          Qc4] using hh 0 hlen
  rw [Qff F s B D main hD x n hn]
  simp only [he]
  split_ifs with hkeep
  · symm
    apply prod_eq_one
    intro v _
    exact if_neg (hkeep v.val v.isLt)
  · push Not at hkeep
    obtain ⟨v, hv, hbad⟩ := hkeep
    symm
    exact prod_eq_zero (mem_univ (⟨v, hv⟩ : Fin main.length)) (if_pos hbad)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfM {m : ℕ} (hm : 0 < m)
    (site : Fin (m + 1) → ℤ) (hclosed : site (Fin.last m) = site 0)
    (mask : ℤ → ℝ) (hmask : ∀ z, mask z = 0 ∨ mask z = 1) :
    (∏ i : Fin m, mask (site i.castSucc) * mask (site i.succ)) =
      ∏ i : Fin m, mask (site i.castSucc) := by
  by_cases hz : ∃ i : Fin m, mask (site i.castSucc) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [prod_mul_distrib, prod_eq_zero (mem_univ i) hi, zero_mul]
  · have hd (i : Fin m) : mask (site i.castSucc) = 1 :=
      (hmask _).resolve_left (fun hi => hz ⟨i, hi⟩)
    have ha (i : Fin m) : mask (site i.succ) = 1 := by
      by_cases hi : i.val + 1 < m
      · have he : i.succ = (⟨i.val + 1, hi⟩ : Fin m).castSucc := Fin.ext rfl
        rw [he, hd]
      · have he : i.succ = Fin.last m := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        have he0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := Fin.ext rfl
        rw [he, hclosed, ← he0, hd]
    simp only [hd, ha, mul_one, prod_const_one]
theorem Qdp {m : ℕ} (hm : 0 < m)
    (h : ℕ) (step : Fin m → SignedStep) (n : ℤ)
    (hclosed : Qac h (List.ofFn step) = 0)
    (weight : SignedStep → ℤ → ℝ) (mask : ℤ → ℝ)
    (hmask : ∀ z, mask z = 0 ∨ mask z = 1) :
    Qaa h (fun t z => mask z * weight t z * mask (z + t.displacement h))
      n (List.ofFn step) =
      Qaa h weight n (List.ofFn step) *
        Qaa h (fun _ z => mask z) n (List.ofFn step) := by
  let site (i : Fin (m + 1)) := n + Qac h ((List.ofFn step).take i.val)
  have hsite : site (Fin.last m) = site 0 := by
    have ht : (List.ofFn step).take m = List.ofFn step :=
      List.take_of_length_le (by simp)
    simp only [site, Fin.val_last, ht, hclosed, add_zero, Fin.val_zero,
      List.take_zero, Qc4]
  have hs (i : Fin m) : site i.castSucc + (step i).displacement h = site i.succ := by
    have ht : QaN h (List.ofFn step) i.val = (step i).displacement h := by
      simp only [QaN, List.getElem?_ofFn, i.isLt, dite_true, Fin.eta,
        Option.map_some, Option.getD_some]
    simp only [site, Fin.val_castSucc, Fin.val_succ, QeA, ht, add_assoc]
  simp only [Qa3]
  change (∏ i : Fin m, mask (site i.castSucc) * weight (step i) (site i.castSucc) *
      mask (site i.castSucc + (step i).displacement h)) =
    (∏ i : Fin m, weight (step i) (site i.castSucc)) * ∏ i : Fin m, mask (site i.castSucc)
  calc
    _ = (∏ i : Fin m, weight (step i) (site i.castSucc)) *
        ∏ i : Fin m, mask (site i.castSucc) * mask (site i.succ) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [hs]
      ring
    _ = _ := by rw [QfM hm site hsite mask hmask]
end TPC
end OAI
namespace OAI
namespace TPC.Qab
open Finset
open scoped Classical
theorem QdI {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    ∃ n : ℤ, ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  apply Qg0 (fun p : ↥(data.P ∪ data.Q) => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.prime p) (data.prime q)).mpr
    (fun he => hpq (Subtype.ext he))
noncomputable def residueOrigin {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℤ :=
  (data.QdI x).choose
lemma Qbu {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :
    (data.residueOrigin x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.QdI x).choose_spec p
lemma QiC {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) (offset : ℤ) :
    (p.val : ℤ) ∣ data.residueOrigin x + offset ↔
      (p.val : ℤ) ∣ (x p).val + offset := by
  exact (QbW _ _ _ (data.Qbu x p)).trans
    (QbW ((x p).val : ZMod p.val) ((x p).val : ℤ) offset
      (by simp)).symm
noncomputable def residueValue {h J M B : ℕ} (data : Qab h J M)
    (f : ℤ → ℝ) (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ := f (data.residueOrigin x)
theorem QiF {h J M B : ℕ} {τ : Type*} [Fintype τ]
    (data : Qab h J M) (label : τ → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (f : ℤ → ℝ)
    (hf : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → f n = f m)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue f x = data.residueValue f y := by
  apply hf
  intro q hq
  let p : ↥(data.P ∪ data.Q) := ⟨q, mem_union_right _ hq⟩
  have hp : p ∉ univ.image label := by
    intro hp
    exact disjoint_left.mp data.disjoint (hlabel p hp) hq
  rw [data.Qbu x p, data.Qbu y p, hxy p hp]
end TPC.Qab
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma Qjo (label : τ → ι) :
    (univ.filter (fun t : τ => label t ∈ singletonLabels label)).card =
      (singletonLabels label).card := by
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset τ) (singletonLabels label) label
  have hs : (∑ i ∈ singletonLabels label, (QdR label i).card) =
      (singletonLabels label).card := by
    calc
      _ = ∑ _i ∈ singletonLabels label, 1 := by
        apply sum_congr rfl
        intro i hi
        exact (mem_filter.mp hi).2
      _ = _ := by simp
  exact hf.symm.trans hs
variable {n J : ℕ}
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QbL {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).padding.primeFactors →
    ((x i).val : ZMod (p i)) = -((Qac h (main.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa9 {h J M R B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) : ℝ :=
  (data.residueLaw B hB).average (fun x => weight x * (∏ t,
    ((if ((label t).val : ℤ) ∣ (x (label t)).val + Qac h (word.take t.1.val)
      then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
        Qbp data s B D word x)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdo {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    centeredTuple (columnTuple w i).primeFactors n =
      ∏ j, ((if ((w j i).val : ℤ) ∣ n then (1 : ℝ) else 0) - ((w j i).val : ℝ)⁻¹) := by
  unfold centeredTuple
  rw [Qdu w i hprime hdisjoint, prod_image]
  exact fun _ _ _ _ he => Qcg (fun j => w j i) hdisjoint he
theorem Qhv {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (w : Qad J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    Qaa h (fun t n => centeredTuple t.tuple.primeFactors n)
      (data.residueOrigin x) (columnTupleWord w forward padding) =
      ∏ t : Fin R × Fin J,
        ((if ((label t).val : ℤ) ∣ (x (label t)).val +
            Qac h ((columnTupleWord w forward padding).take t.1.val)
          then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹) := by
  simp only [columnTupleWord]
  rw [Qa3, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [Qdo w i hprime hdisjoint]
  apply prod_congr rfl
  intro j _
  rw [← hlabel i j]
  simp only [data.QiC]
  rfl
theorem Qhs {h J M R B : ℕ}
    (data : Qab h J M) (s D : ℕ) (step : Fin R → SignedStep)
    (hR : 0 < R) (hRD : R ≤ D) (hclosed : Qac h (List.ofFn step) = 0)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    Qaa h (fun _ n =>
      if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then (0 : ℝ) else 1)
      (data.residueOrigin x) (List.ofFn step) =
      Qbp data s B D (List.ofFn step) x := by
  rw [Qa3]
  have hc := Qfe data s B D (List.ofFn step)
    (by simpa only [List.length_ofFn] using hRD)
    (by simpa only [List.length_ofFn] using hR) hclosed x (data.residueOrigin x)
    (data.Qbu x)
  apply Eq.trans _ hc.symm
  apply Fintype.prod_equiv (finCongr (List.length_ofFn (f := step))).symm
  intro i
  rfl
theorem QfO {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (w : Qad J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s D : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hclosed : Qac h (columnTupleWord w forward padding) = 0)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop)
    (hg : ∀ n, g n ≠ 0) (x : ↥(data.P ∪ data.Q) → Fin B) :
    let mask := fun n => if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n
      then (0 : ℝ) else 1
    Qaa h (fun t n => mask n *
      Qay Q u (eligible t) g (centeredTuple t.tuple.primeFactors)
        L K (extra t) h t n * mask (n + t.displacement h))
      (data.residueOrigin x) (columnTupleWord w forward padding) =
      data.residueValue
        (fun n => Qaa h (Qan Q u eligible g L K extra h)
          n (columnTupleWord w forward padding)) x *
      (∏ t : Fin R × Fin J,
        ((if ((label t).val : ℤ) ∣ (x (label t)).val +
            Qac h ((columnTupleWord w forward padding).take t.1.val)
          then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
      Qbp data s B D (columnTupleWord w forward padding) x := by
  dsimp only
  unfold columnTupleWord
  rw [Qdp hR h _ (data.residueOrigin x) hclosed _ _
    (fun n => by split_ifs <;> simp)]
  rw [Qdq Q u eligible g
    (fun t n => centeredTuple t.tuple.primeFactors n) L K extra h (data.residueOrigin x)
    (List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i))) hg
    (fun t q _ n => QcF t.tuple.primeFactors h t.tuple
      (fun p hp => (Nat.mem_primeFactors.mp hp).2.1) q n) hclosed]
  have hc := Qhv data w forward padding hprime hdisjoint label hlabel x
  unfold columnTupleWord at hc
  rw [hc]
  rw [Qhs data s D _ hR hRD hclosed x]
  rfl
theorem QfN {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s D : ℕ) (hR : 0 < R) (hRD : R ≤ D)
    (hclosed : Qac h (columnTupleWord w forward padding) = 0)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop) (hg : ∀ n, g n ≠ 0) :
    let mask := fun n => if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n
      then (0 : ℝ) else 1
    (data.residueLaw B hB).average (fun x => Qaa h (fun t n => mask n *
      Qay Q u (eligible t) g (centeredTuple t.tuple.primeFactors)
        L K (extra t) h t n * mask (n + t.displacement h))
      (data.residueOrigin x) (columnTupleWord w forward padding)) =
    Qa9 data hB s D (columnTupleWord w forward padding) label
      (data.residueValue (fun n => Qaa h
        (Qan Q u eligible g L K extra h) n (columnTupleWord w forward padding))) := by
  dsimp only
  unfold Qa9
  apply congrArg (data.residueLaw B hB).average
  funext x
  exact QfO data w forward padding hprime hdisjoint
    label hlabel s D hR hRD hclosed Q u eligible g L K extra hg x
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QiK (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ) (hL : 0 ≤ L)
    (hu : ∀ q, 0 ≤ u q) (hub : ∀ q, u q ≤ Qaz q)
    (hg : ∀ n, 1 ≤ (g n) ^ 2) (t : SignedStep) (n : ℤ) :
    Qan Q u eligible g L K extra h t n ≤ L * Qaz t.padding := by
  unfold Qan
  split_ifs
  · exact (div_le_self (mul_nonneg hL (hu _)) (hg n)).trans
      (mul_le_mul_of_nonneg_left (hub _) hL)
  · exact mul_nonneg hL (by unfold Qaz; positivity)
theorem QiT {R : ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop)
    (h : ℕ) (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (hub : ∀ q, u q ≤ Qaz q) (hg : ∀ n, 1 ≤ (g n) ^ 2)
    (step : Fin R → SignedStep) (n : ℤ) :
    Qaa h (Qan Q u eligible g L K extra h) n (List.ofFn step) ≤
      ∏ i, L * Qaz (step i).padding := by
  rw [Qa3]
  apply Finset.prod_le_prod
  · intro i _
    exact QcS Q u eligible g L K extra h hL hu _ _
  · intro i _
    exact QiK Q u eligible g L K extra h hL hu hub hg _ _
theorem QiU {R : ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop)
    (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (hn : Qaa h (Qan Q u eligible g L K extra h)
      n (List.ofFn step) ≠ 0) (i : Fin R) :
    ((step i).padding : ℤ) ∣ n + Qac h ((List.ofFn step).take i.val) := by
  rw [Qa3] at hn
  have hi : Qan Q u eligible g L K extra h (step i)
      (n + Qac h ((List.ofFn step).take i.val)) ≠ 0 := by
    intro hi
    exact hn (prod_eq_zero (mem_univ i) hi)
  unfold Qan at hi
  split_ifs at hi with ht
  · exact ht.2.2.1
  · exact (hi rfl).elim
theorem Qhu {h J M R B : ℕ}
    (data : Qab h J M) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (step : Fin R → SignedStep)
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : data.residueValue (fun n => Qaa h
      (Qan Q u eligible g L K extra h) n (List.ofFn step)) x ≠ 0) :
    QbL Subtype.val h B (List.ofFn step) x := by
  intro k p hp
  have hk : k.val < R := by simpa only [List.length_ofFn] using k.isLt
  let i : Fin R := ⟨k.val, hk⟩
  have he : (List.ofFn step).get k = step i := by
    change (List.ofFn step)[k.val] = step i
    simp only [List.getElem_ofFn]
    rfl
  rw [he] at hp
  have hd := QiU Q u eligible g L K extra h step
    (data.residueOrigin x) hx i
  have hpdiv : (p.val : ℤ) ∣ data.residueOrigin x +
      Qac h ((List.ofFn step).take k.val) :=
    (show (p.val : ℤ) ∣ ((step i).padding : ℤ) by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1).trans hd
  exact (QbW ((x p).val : ZMod p.val) _ _
    (data.Qbu x p)).mp hpdiv
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcX (Qp : Finset ℕ) (q : ℕ) (hq : Squarefree q)
    (hpool : q.primeFactors ⊆ Qp) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    (q : ℤ) ∣ n ↔ (q : ℤ) ∣ m := by
  rw [QcY q hq n, QcY q hq m]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    hnm p (hpool hp)]
lemma Qd1 (Qp Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) (hg : g n = g m) :
    paddingDensity Q u eligible g n = paddingDensity Q u eligible g m := by
  unfold paddingDensity
  rw [hg]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [QcX Qp q (hsq q hq) (hpool q hq) n m hnm]
lemma QiH (Qp Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (h : ℕ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : ℤ, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (t : SignedStep) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    Qan Q u eligible g L K extra h t n =
      Qan Q u eligible g L K extra h t m := by
  by_cases hq : t.padding ∈ Q
  · have hdiv := QcX Qp t.padding (hsq _ hq) (hpool _ hq) n m hnm
    have hshift : ∀ p ∈ Qp, ((n + t.displacement h : ℤ) : ZMod p) =
        ((m + t.displacement h : ℤ) : ZMod p) := by
      intro p hp
      simp only [Int.cast_add, hnm p hp]
    have hkeep (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
        integerEdgeKeep Q u (eligible t) g L K (extra t) n ↔
          integerEdgeKeep Q u (eligible t) g L K (extra t) m := by
      unfold integerEdgeKeep
      rw [Qd1 Qp Q u (eligible t) g hsq hpool n m hnm
        (hg n m hnm), hextra t n m hnm]
    unfold Qan
    simp only [hdiv, hkeep n m hnm, hkeep _ _ hshift, hg n m hnm]
  · simp only [Qan, hq, false_and, ite_false]
theorem QiR {R : ℕ}
    (Qp Q : Finset ℕ) (u : ℕ → ℝ) (eligible : SignedStep → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : SignedStep → ℤ → Prop) (h : ℕ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (hg : ∀ n m : ℤ, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (step : Fin R → SignedStep) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    Qaa h (Qan Q u eligible g L K extra h) n (List.ofFn step) =
      Qaa h (Qan Q u eligible g L K extra h) m (List.ofFn step) := by
  rw [Qa3, Qa3]
  apply prod_congr rfl
  intro i _
  apply QiH Qp Q u eligible g L K extra h hsq hpool hg hextra
  intro p hp
  simp only [Int.cast_add, hnm p hp]
theorem Qht {h J M R B : ℕ}
    (data : Qab h J M) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : SignedStep → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : SignedStep → ℤ → Prop) (step : Fin R → SignedStep)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ t n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra t n ↔ extra t m))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ p ∈ univ.image label, p.val ∈ data.P)
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image label → x p = y p) :
    data.residueValue (fun n => Qaa h
      (Qan Q u eligible g L K extra h) n (List.ofFn step)) x =
    data.residueValue (fun n => Qaa h
      (Qan Q u eligible g L K extra h) n (List.ofFn step)) y := by
  apply data.QiF label hlabel _ _ x y hxy
  exact QiR data.Q Q u eligible g L K extra h hsq hpool hg hextra step
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbl (Q : Finset ℕ) (n : ℤ) : ℕ :=
  (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
noncomputable def Qbm (Q : Finset ℕ) (n : ℤ) : ℝ :=
  (5 : ℝ) ^ Qbl Q n
noncomputable def Qal (Q : Finset ℕ) (n : ℤ) : ℝ :=
  Real.sqrt (Qbm Q n)
noncomputable def Qai (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card
lemma QbA (q : ℕ) : 0 ≤ Qai q := by
  unfold Qai
  positivity
lemma QcB (Q : Finset ℕ) (n : ℤ) : 1 ≤ Qbm Q n :=
  one_le_pow₀ (by norm_num)
lemma QeX (Q : Finset ℕ) (n : ℤ) : 1 ≤ Qal Q n := by
  simpa only [Qal, Real.sqrt_one] using
    Real.sqrt_le_sqrt (QcB Q n)
lemma QeY (Q : Finset ℕ) (n : ℤ) : 0 < Qal Q n :=
  zero_lt_one.trans_le (QeX Q n)
lemma QeW (Q : Finset ℕ) (n : ℤ) : Qal Q n ≠ 0 :=
  (QeY Q n).ne'
lemma Qdf (Q : Finset ℕ) (n : ℤ) :
    Qal Q n ^ 2 = Qbm Q n :=
  Real.sq_sqrt (zero_le_one.trans (QcB Q n))
lemma Qdd (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    Qbl Q n = Qbl Q m := by
  unfold Qbl
  congr 1
  ext p
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]
lemma QeZ (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    Qbm Q n = Qbm Q m := by
  unfold Qbm
  rw [Qdd Q n m hnm]
lemma Qde (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    Qal Q n = Qal Q m := by
  unfold Qal
  rw [QeZ Q n m hnm]
noncomputable def Qar (Q : Finset ℕ) (L : ℝ) (n : ℤ) : Prop :=
  (Qbl Q n : ℝ) ≤ 400 * Real.log L
lemma Qdc (Q : Finset ℕ) (L : ℝ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    Qar Q L n ↔ Qar Q L m := by
  unfold Qar
  rw [Qdd Q n m hnm]
def Qdb (η c : ℝ) (j : ℤ) (q : ℕ) : Prop :=
  (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QdX (L η : ℝ) (j : ℤ) (d q : ℕ) : Prop :=
  0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    Qdb η (Real.log d) j q
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma Qhe {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A]
    (e : ι ≃ κ) (μ : κ → FiniteLaw A) (f : (κ → A) → ℝ) :
    (independent μ).average f =
      (independent (fun i => μ (e i))).average (fun x => f (fun k => x (e.symm k))) := by
  let E : (ι → A) ≃ (κ → A) := Equiv.arrowCongr e (Equiv.refl A)
  calc
    _ = ∑ x : ι → A, (independent μ).weight (E x) * f (E x) :=
      (E.sum_comp (fun x => (independent μ).weight x * f x)).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      change (∏ k, (μ k).weight (x (e.symm k))) * f (fun k => x (e.symm k)) =
        (∏ i, (μ (e i)).weight (x i)) * f (fun k => x (e.symm k))
      congr 1
      simpa only [e.apply_symm_apply] using
        e.symm.prod_comp (fun i => (μ (e i)).weight (x i))
end FiniteLaw
namespace Qab
variable {h J M B : ℕ} (data : Qab h J M)
end Qab
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qb8 (n : ℤ) : ℂ := liouville n.toNat
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qeg (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℂ :=
  if keep n ∧ keep m ∧ q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧
    eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n ∧
    integerEdgeKeep Q u eligible g L K extra m then
      (u q * center n : ℝ) * Qb8 n * Qb8 m else 0
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
def QdP (s Q : ℕ) : Fin s × Fin Q ≃ Fin Q × Fin s :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm s Q)).trans finProdFinEquiv.symm)
def jitterCode {s Q : ℕ} (r : Fin s) (j : Fin Q) : Fin Q :=
  (QdP s Q (r, j)).1
lemma jitterCode_val {s Q : ℕ} (r : Fin s) (j : Fin Q) :
    (jitterCode r j).val = (j.val + Q * r.val) / s := rfl
def jitterDecode {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) : Fin s :=
  ⟨s * k.val / Q, (Nat.div_lt_iff_lt_mul hQ).mpr
    (Nat.mul_lt_mul_of_pos_left k.isLt hs)⟩
lemma Qhn {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q)
    (r : Fin s) (j : Fin Q) (hj : s ≤ j.val) :
    jitterDecode hs hQ (jitterCode r j) = r := by
  apply Fin.ext
  change s * (jitterCode r j).val / Q = r.val
  rw [jitterCode_val]
  have hmod := Nat.mod_lt (j.val + Q * r.val) hs
  have hsplit := Nat.mod_add_div (j.val + Q * r.val) s
  have hmod0 := Nat.zero_le ((j.val + Q * r.val) % s)
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · have hjQ := j.isLt
    nlinarith
theorem Qho {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (r : Fin s) :
    (∑ j : Fin Q, if jitterDecode hs hQ (jitterCode r j) ≠ r then (1 : ℝ) else 0) /
        (Q : ℝ) ≤ (s : ℝ) / Q := by
  let E : Finset (Fin Q) := Finset.univ.filter
    (fun j => jitterDecode hs hQ (jitterCode r j) ≠ r)
  have hsmall (j : E) : j.val.val < s := by
    have he := (Finset.mem_filter.mp j.property).2
    by_contra h
    exact he (Qhn hs hQ r j.val (Nat.le_of_not_gt h))
  let emb : E → Fin s := fun j => ⟨j.val.val, hsmall j⟩
  have hinj : Function.Injective emb := by
    intro j k h
    apply Subtype.ext
    apply Fin.ext
    simpa only [emb] using congrArg (fun z : Fin s => z.val) h
  have hcard : E.card ≤ s := by
    simpa using Fintype.card_le_of_injective emb hinj
  have hsum : (∑ j : Fin Q,
      if jitterDecode hs hQ (jitterCode r j) ≠ r then (1 : ℝ) else 0) = (E.card : ℝ) := by
    exact Finset.sum_boole _ _
  rw [hsum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
  exact_mod_cast hcard
noncomputable def binaryCellEquiv (B : ℕ) : Fin (2 ^ B) ≃ BooleanCube B :=
  Fintype.equivOfCardEq (by simp [BooleanCube])
noncomputable def jitterBits {s B : ℕ} (r : Fin s) (j : Fin (2 ^ B)) : BooleanCube B :=
  binaryCellEquiv B (jitterCode r j)
noncomputable def decodeBits {s B : ℕ} (hs : 0 < s) (x : BooleanCube B) : Fin s :=
  jitterDecode hs (by positivity) ((binaryCellEquiv B).symm x)
@[simp] lemma Qgh {s B : ℕ} (hs : 0 < s) (r : Fin s) (j : Fin (2 ^ B)) :
    decodeBits hs (jitterBits r j) = jitterDecode hs (by positivity) (jitterCode r j) := by
  simp [decodeBits, jitterBits]
end TPC
end OAI
namespace OAI
namespace TPC.AC0Circuit
open Finset
def substitute {n m : ℕ} (σ : Fin n → Bool → AC0Circuit m) : AC0Circuit n → AC0Circuit m
  | .literal i positive => σ i positive
  | .andGate children => .andGate (fun i => substitute σ (children i))
  | .orGate children => .orGate (fun i => substitute σ (children i))
lemma substitute_eval {n m : ℕ} (σ : Fin n → Bool → AC0Circuit m)
    (F : BooleanCube m → BooleanCube n)
    (hσ : ∀ i positive x, (σ i positive).eval x = if positive then F x i else !(F x i))
    (c : AC0Circuit n) (x : BooleanCube m) : (substitute σ c).eval x = c.eval (F x) := by
  induction c with
  | literal i positive => exact hσ i positive x
  | andGate children ih => simp only [substitute, eval, ih]
  | orGate children ih => simp only [substitute, eval, ih]
lemma Qeq {n m d : ℕ} (σ : Fin n → Bool → AC0Circuit m)
    (hσ : ∀ i positive, (σ i positive).depth ≤ d) (c : AC0Circuit n) :
    (substitute σ c).depth ≤ c.depth + d := by
  induction c with
  | literal i positive => simpa [substitute, depth] using hσ i positive
  | andGate children ih =>
      simp only [substitute, depth]
      have hs : (Finset.univ.sup fun i => (substitute σ (children i)).depth) ≤
          (Finset.univ.sup fun i => (children i).depth) + d := by
        apply Finset.sup_le
        intro i hi
        exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun i => (children i).depth) hi) d)
      omega
  | orGate children ih =>
      simp only [substitute, depth]
      have hs : (Finset.univ.sup fun i => (substitute σ (children i)).depth) ≤
          (Finset.univ.sup fun i => (children i).depth) + d := by
        apply Finset.sup_le
        intro i hi
        exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun i => (children i).depth) hi) d)
      omega
lemma substitute_size {n m K : ℕ} (σ : Fin n → Bool → AC0Circuit m)
    (hK : 1 ≤ K) (hσ : ∀ i positive, (σ i positive).size ≤ K) (c : AC0Circuit n) :
    (substitute σ c).size ≤ K * c.size := by
  induction c with
  | literal i positive => simpa [substitute, size] using hσ i positive
  | andGate children ih =>
      simp only [substitute, size]
      calc
        1 + ∑ i, (substitute σ (children i)).size ≤ K + ∑ i, K * (children i).size :=
          Nat.add_le_add hK (Finset.sum_le_sum (fun i _ => ih i))
        _ = K * (1 + ∑ i, (children i).size) := by rw [← Finset.mul_sum]; ring
  | orGate children ih =>
      simp only [substitute, size]
      calc
        1 + ∑ i, (substitute σ (children i)).size ≤ K + ∑ i, K * (children i).size :=
          Nat.add_le_add hK (Finset.sum_le_sum (fun i _ => ih i))
        _ = K * (1 + ∑ i, (children i).size) := by rw [← Finset.mul_sum]; ring
def assignmentTerm {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) : AC0Circuit n :=
  .andGate (fun i => .literal (v i) (z i))
def falseCircuit (n : ℕ) : AC0Circuit n := .orGate (fun i : Fin 0 => Fin.elim0 i)
lemma QdS {n : ℕ} (i : Fin n) (positive : Bool) (x : BooleanCube n) :
    (.literal i positive : AC0Circuit n).eval x = true ↔ x i = positive := by
  cases h : x i <;> cases positive <;> simp [eval, h]
lemma QcC {n B : ℕ} (v : Fin B → Fin n)
    (z : BooleanCube B) (x : BooleanCube n) :
    (assignmentTerm v z).eval x = true ↔ (fun i => x (v i)) = z := by
  change (decide (∀ i : Fin B, (.literal (v i) (z i) : AC0Circuit n).eval x = true) = true) ↔ _
  constructor
  · intro h
    funext i
    exact (QdS (v i) (z i) x).mp ((of_decide_eq_true h) i)
  · intro h
    apply decide_eq_true
    intro i
    exact (QdS (v i) (z i) x).mpr (congrFun h i)
@[simp] lemma Qg3 (n : ℕ) (x : BooleanCube n) :
    (falseCircuit n).eval x = false := by simp [falseCircuit, eval]
noncomputable def truthTable {n B : ℕ} (v : Fin B → Fin n)
    (F : BooleanCube B → Bool) : AC0Circuit n :=
  .orGate (fun k : Fin (2 ^ B) =>
    if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
    else falseCircuit n)
lemma truthTable_eval {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool)
    (x : BooleanCube n) : (truthTable v F).eval x = F (fun i => x (v i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [truthTable, eval, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with hF
    · have heq := (QcC v (binaryCellEquiv B k) x).mp hk
      rwa [heq]
    · simp only [Qg3, Bool.false_eq_true] at hk
  · intro hF
    refine ⟨(binaryCellEquiv B).symm (fun i => x (v i)), ?_⟩
    simp only [Equiv.apply_symm_apply, hF, ite_true]
    exact (QcC v _ x).mpr rfl
lemma Qdj {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).depth = 1 := by simp [assignmentTerm, depth]
lemma Qdk {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).size = 1 + B := by simp [assignmentTerm, size]
lemma Qjv {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool) :
    (truthTable v F).depth ≤ 2 := by
  change 1 + (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 2
  have hs : (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    split_ifs <;> simp [Qdj, falseCircuit, depth]
  omega
lemma truthTable_size {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool) :
    (truthTable v F).size ≤ 1 + 2 ^ B * (1 + B) := by
  change 1 + (∑ k : Fin (2 ^ B),
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).size) ≤ _
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _k : Fin (2 ^ B), (1 + B) := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> simp [Qdk, falseCircuit, size]
    _ = 2 ^ B * (1 + B) := by simp
noncomputable def encodeInputs {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i positive => truthTable (v i)
    (fun z => if positive then F i z else !(F i z))) c
lemma Qgr {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) (x : BooleanCube m) :
    (encodeInputs v F c).eval x = c.eval (fun i => F i (fun j => x (v i j))) := by
  apply substitute_eval
  intro i positive y
  exact truthTable_eval _ _ y
lemma Qgq {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).depth ≤ c.depth + 2 :=
  Qeq _ (fun _ _ => Qjv _ _) c
lemma Qgs {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  substitute_size _ (by omega) (fun _ _ => truthTable_size _ _) c
end TPC.AC0Circuit
end OAI
namespace OAI
namespace TPC
open Finset
def Qdy {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
def QdQ {ι : Type*} (s : ι → ℕ) (Q : ℕ) :
    ((∀ i, Fin (s i)) × (ι → Fin Q)) ≃ ((ι → Fin Q) × (∀ i, Fin (s i))) :=
  (Qdy (fun i => Fin (s i)) (fun _ => Fin Q)).symm.trans
    ((Equiv.piCongrRight (fun i => QdP (s i) Q)).trans
      (Qdy (fun _ => Fin Q) (fun i => Fin (s i))))
def jointJitterCode {ι : Type*} {s : ι → ℕ} {Q : ℕ}
    (r : ∀ i, Fin (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  fun i => jitterCode (r i) (j i)
lemma Qhp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) (Q : ℕ) (F : (ι → Fin Q) → ℝ) :
    (∑ r : ∀ i, Fin (s i), ∑ j : ι → Fin Q, F (jointJitterCode r j)) =
      (∏ i, s i : ℕ) * ∑ k : ι → Fin Q, F k := by
  rw [← Fintype.sum_prod_type']
  change (∑ x : (∀ i, Fin (s i)) × (ι → Fin Q),
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1) (QdQ s Q x)) = _
  rw [(QdQ s Q).sum_comp
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
lemma Qhq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    (∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
      QaW (@jointJitterCode ι s Q) r k) =
        1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hJ : (Fintype.card (ι → Fin Q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD : ((∏ i, s i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (∏ i, s i)
  unfold QaW
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [Qhp s Q (fun z => if z = k then (1 : ℝ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
noncomputable def crtJitterCode {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ}
    (r : ∀ i, ZMod (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  jointJitterCode (fun i => (ZMod.finEquiv (s i)).symm (r i)) j
lemma Qf3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    kernelTransport (QaW (@crtJitterCode ι s _ Q)) (crtUniform s) k =
      1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let e : (∀ i, Fin (s i)) ≃ (∀ i, ZMod (s i)) :=
    Equiv.piCongrRight (fun i => (ZMod.finEquiv (s i)).toEquiv)
  calc
    _ = ∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
        QaW (@jointJitterCode ι s Q) r k := by
      unfold kernelTransport crtUniform
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      unfold QaW crtJitterCode
      simp [e]
    _ = _ := Qhq s hQ k
noncomputable def jointBitEquiv (ι : Type*) (B : ℕ) :
    (ι → Fin (2 ^ B)) ≃ (ι → BooleanCube B) :=
  Equiv.piCongrRight (fun _ => binaryCellEquiv B)
noncomputable def crtJitterBits {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (r : ∀ i, ZMod (s i)) (j : ι → Fin (2 ^ B)) : ι → BooleanCube B :=
  jointBitEquiv ι B (crtJitterCode s r j)
lemma Qf2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ) (x : ι → BooleanCube B) :
    kernelTransport (QaW (crtJitterBits s B)) (crtUniform s) x =
      1 / (Fintype.card (ι → BooleanCube B) : ℝ) := by
  have heq (r : ∀ i, ZMod (s i)) :
      QaW (crtJitterBits s B) r x =
        QaW (@crtJitterCode ι s _ (2 ^ B)) r ((jointBitEquiv ι B).symm x) := by
    unfold QaW
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have heq : crtJitterBits s B r j = x ↔
        crtJitterCode s r j = (jointBitEquiv ι B).symm x := by
      change jointBitEquiv ι B (crtJitterCode s r j) = x ↔ _
      exact (jointBitEquiv ι B).eq_symm_apply.symm
    simp only [heq]
  unfold kernelTransport
  simp_rw [heq]
  change kernelTransport (QaW (@crtJitterCode ι s _ (2 ^ B)))
    (crtUniform s) ((jointBitEquiv ι B).symm x) = _
  rw [Qf3 s (by positivity)]
  rw [Fintype.card_congr (jointBitEquiv ι B)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def sampleDensity {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → BooleanCube n) (x : BooleanCube n) : ℝ :=
  (Fintype.card (BooleanCube n) : ℝ) / Fintype.card α *
    ∑ a, if sample a = x then 1 else 0
lemma QiY {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → BooleanCube n) (x : BooleanCube n) : 0 ≤ sampleDensity sample x := by
  unfold sampleDensity
  positivity
lemma QcT {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) (F : BooleanCube n → ℝ) :
    cubeAverage (fun x => sampleDensity sample x * F x) =
      uniformAverage (fun a => F (sample a)) := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcube : (Fintype.card (BooleanCube n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ x : BooleanCube n,
      (∑ a, if sample a = x then (1 : ℝ) else 0) * F x) = ∑ a, F (sample a) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp
  unfold cubeAverage sampleDensity uniformAverage
  calc
    _ = ((Fintype.card (BooleanCube n) : ℝ) / Fintype.card α *
        (∑ x : BooleanCube n, (∑ a, if sample a = x then (1 : ℝ) else 0) * F x)) /
          Fintype.card (BooleanCube n) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [hsum]; field_simp
lemma QiX {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) : cubeAverage (sampleDensity sample) = 1 := by
  simpa using QcT sample (fun _ => 1)
lemma QiZ {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) (S : Finset (Fin n)) :
    QaC (sampleDensity sample) S = uniformAverage (fun a => walsh S (sample a)) :=
  QcT sample (walsh S)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qfn {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (lowWalshSets n t).card ≤ (t + 1) * n ^ t := by
  have hsub : lowWalshSets n t ⊆ (Finset.range (t + 1)).biUnion
      (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    intro S hS
    have ht := (Finset.mem_filter.mp hS).2.2
    apply Finset.mem_biUnion.mpr
    refine ⟨S.card, Finset.mem_range.mpr (by omega), ?_⟩
    simp
  calc
    (lowWalshSets n t).card ≤ ((Finset.range (t + 1)).biUnion
        (fun k => (Finset.univ : Finset (Fin n)).powersetCard k)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (t + 1), ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
      Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (t + 1), n.choose k := by simp
    _ ≤ ∑ _k ∈ Finset.range (t + 1), n ^ t := by
      apply Finset.sum_le_sum
      intro k hk
      exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hn (by
        have := Finset.mem_range.mp hk
        omega))
    _ = (t + 1) * n ^ t := by simp
lemma Qhy {n : ℕ} (hn : 0 < n)
    (f : BooleanCube n → ℝ) (t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ S ∈ lowWalshSets n t, |QaC f S| ≤ δ) :
    lowWalshMass f t ≤ δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t := by
  unfold lowWalshMass
  calc
    (∑ S ∈ lowWalshSets n t, |QaC f S|) ≤ ∑ _S ∈ lowWalshSets n t, δ :=
      Finset.sum_le_sum hf
    _ = δ * ((lowWalshSets n t).card : ℝ) := by simp [mul_comm]
    _ ≤ δ * (((t + 1) * n ^ t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Qfn hn t) hδ
    _ = _ := by push_cast; ring
theorem Qat.QfQ (hBraverman : Qat) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (δ a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ δ →
          (∀ S ∈ lowWalshSets n t, |QaC f S| ≤ δ) →
          δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.Qhb
  refine ⟨K, C, hK, hC, ?_⟩
  intro n hn c hc ε hε hεmax t ht f δ a hf hmean hδ hcoeff ha
  have hmass := Qhy hn f t δ hδ hcoeff
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  exact hbound n c hc ε hε hεmax t ht f a hf hmean ha0 (hmass.trans ha)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qg4 {α β J : Type*} [Fintype β] [DecidableEq β]
    [Fintype J] (F : α → J → β) (u : β → ℝ) (x : α) :
    (∑ y, QaW F x y * u y) = uniformAverage (fun j => u (F x j)) := by
  unfold QaW uniformAverage
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp
lemma Qhr {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (p : α → ℝ) (u : β → ℝ) :
    (∑ y, kernelTransport K p y * u y) = ∑ x, p x * ∑ y, K x y * u y := by
  unfold kernelTransport
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
lemma Qdz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (u : (ι → BooleanCube B) → ℝ) :
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : ι → Fin (2 ^ B) => u (crtJitterBits s B r j))) =
        uniformAverage u := by
  rw [← QdA s]
  simp_rw [← Qg4 (crtJitterBits s B) u]
  rw [← Qhr]
  simp_rw [Qf2]
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring
def QaK (m B : ℕ) : (Fin m → BooleanCube B) ≃ BooleanCube (m * B) :=
  (Equiv.curry (Fin m) (Fin B) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
@[simp] lemma Qg7 {m B : ℕ} (z : Fin m → BooleanCube B)
    (k : Fin (m * B)) : QaK m B z k = z k.divNat k.modNat := rfl
def bitSources {m B : ℕ} (S : Finset (Fin (m * B))) : Finset (Fin m) :=
  S.image (fun k => k.divNat)
lemma Qfl {m B : ℕ} (S : Finset (Fin (m * B))) :
    (bitSources S).card ≤ S.card := Finset.card_image_le
lemma bitSource_mem {m B : ℕ} (S : Finset (Fin (m * B))) {k : Fin (m * B)} (hk : k ∈ S) :
    k.divNat ∈ bitSources S := Finset.mem_image_of_mem _ hk
def extendBitBlocks {m B : ℕ} (C : Finset (Fin m)) (z : C → BooleanCube B) : Fin m → BooleanCube B :=
  fun i => if h : i ∈ C then z ⟨i, h⟩ else fun _ => false
noncomputable def selectedWalsh {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : ℝ :=
  walsh S (QaK m B (extendBitBlocks (bitSources S) z))
lemma Qjb {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : Fin m → BooleanCube B) :
    selectedWalsh S (fun i : bitSources S => z i) = walsh S (QaK m B z) := by
  unfold selectedWalsh walsh
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Qg7, extendBitBlocks, dif_pos (bitSource_mem S hk)]
lemma QeD {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : |selectedWalsh S z| = 1 := abs_walsh _ _
noncomputable def Qcq {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a : ℕ) {N : ℕ} (x : Fin N × (Fin m → Fin (2 ^ B))) : BooleanCube (m * B) :=
  QaK m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2)
noncomputable def Qbr {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) : BooleanCube (m * B) → ℝ :=
  sampleDensity (@Qcq m s _ B a N)
lemma Qhk {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (x : BooleanCube (m * B)) : 0 ≤ Qbr s B a N x :=
  QiY _ x
lemma Qhj {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (hN : 0 < N) : cubeAverage (Qbr s B a N) = 1 := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  exact QiX _
noncomputable def QbX {m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (S : Finset (Fin (m * B)))
    (r : ∀ i : bitSources S, ZMod (s i)) : ℝ :=
  uniformAverage (fun j : bitSources S → Fin (2 ^ B) =>
    selectedWalsh S (crtJitterBits (fun i : bitSources S => s i) B r j))
lemma QeE {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i : bitSources S, ZMod (s i)) :
    |QbX s S r| ≤ 1 := by
  apply QeF
  intro j
  exact (QeD _ _).le
lemma Qf1 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (C : Finset (Fin m)) (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) :
    (fun i : C => crtJitterBits s B r j i) =
      crtJitterBits (fun i : C => s i) B (fun i : C => r i) (fun i : C => j i) := rfl
lemma Qep {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i, ZMod (s i)) :
    QbX s S (fun i : bitSources S => r i) =
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        walsh S (QaK m B (crtJitterBits s B r j))) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [QbX, ← Qew (fun _ : Fin m => Fin (2 ^ B)) (bitSources S)]
  apply congrArg uniformAverage
  funext j
  rw [← Qf1, Qjb]
lemma Qja {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (hS : S.Nonempty) : uniformAverage (QbX s S) = 0 := by
  rw [← Qew (fun i : Fin m => ZMod (s i)) (bitSources S)]
  simp_rw [Qep]
  rw [Qdz s B (fun z => walsh S (QaK m B z))]
  have heq := Qch (QaK m B) (walsh S)
  rw [heq]
  exact QcI hS
lemma Qhg {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) :
    QaC (Qbr s B a N) S =
      uniformAverage (fun j : Fin N =>
        QbX s S (fun i : bitSources S => (a + j.val : ZMod (s i)))) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [Qbr, QiZ,
    Qcy (fun (j : Fin N) (noise : Fin m → Fin (2 ^ B)) =>
      walsh S (Qcq s B a (j, noise)))]
  apply congrArg uniformAverage
  funext j
  change uniformAverage (fun noise : Fin m → Fin (2 ^ B) =>
      walsh S (QaK m B
        (crtJitterBits s B (fun i => (a + j.val : ZMod (s i))) noise))) = _
  exact (Qep s S (fun i => (a + j.val : ZMod (s i)))).symm
theorem Qhh {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) (hS : S.Nonempty) :
    |QaC (Qbr s B a N) S| ≤
      (∏ i : bitSources S, s i : ℕ) / (N : ℝ) := by
  have hcopS : Pairwise (fun i j : bitSources S => (s i).Coprime (s j)) := by
    intro i j hij
    exact hcop (fun h => hij (Subtype.ext h))
  have h := Qf7 (fun i : bitSources S => s i) hcopS
    (a : ZMod (∏ i : bitSources S, s i)) N hN (QbX s S)
    (QeE s S)
  have hvec (j : Fin N) :
      ZMod.prodEquivPi (fun i : bitSources S => s i) hcopS
          ((a : ZMod (∏ i : bitSources S, s i)) + (j.val : ZMod (∏ i : bitSources S, s i))) =
        (fun i : bitSources S => (a + j.val : ZMod (s i))) := by
    funext i
    simp only [ZMod.prodEquivPi_apply, map_add, map_natCast]
  simp_rw [hvec, Qja s S hS, sub_zero] at h
  rw [Qhg s a N hN S]
  exact h
lemma Qjc {m B : ℕ} (s : Fin m → ℕ)
    (S : Finset (Fin (m * B))) (M : ℝ) (hM : 1 ≤ M)
    (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) (ht : S.card ≤ t) :
    ((∏ i : bitSources S, s i : ℕ) : ℝ) ≤ M ^ t := by
  calc
    ((∏ i : bitSources S, s i : ℕ) : ℝ) = ∏ i : bitSources S, (s i : ℝ) := by push_cast; rfl
    _ ≤ ∏ _i : bitSources S, M :=
      Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hs i)
    _ = M ^ (bitSources S).card := by simp
    _ ≤ M ^ t := pow_le_pow_right₀ hM ((Qfl S).trans ht)
lemma Qhi {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (M : ℝ) (hM : 1 ≤ M) (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) :
    ∀ S ∈ lowWalshSets (m * B) t,
      |QaC (Qbr s B a N) S| ≤ M ^ t / (N : ℝ) := by
  intro S hS
  have hdata := (Finset.mem_filter.mp hS).2
  exact (Qhh s hcop a N hN S hdata.1).trans
    (div_le_div_of_nonneg_right (Qjc s S M hM hs t hdata.2)
      (Nat.cast_nonneg N))
theorem Qat.Qgy (hBraverman : Qat) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (c : AC0Circuit (m * B)), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
              c.indicator (Qcq s B a x)) - cubeAverage c.indicator| ≤
            3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.QfQ
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := hbound (m * B) hn c hc ε hε hεmax t ht (Qbr s B a N)
    (M ^ t / (N : ℝ)) A (Qhk s B a N)
    (Qhj s B a N hN) (by positivity)
    (Qhi s hcop a N hN M hM hs t) hA
  simpa only [Qbr, QcT] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qex {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i, f i x) = ∑ i, uniformAverage (f i) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.sum_div]
lemma Qc9 {α : Type*} [Fintype α] (f g h : α → ℝ)
    (hfg : ∀ x, |f x - g x| ≤ h x) :
    |uniformAverage f - uniformAverage g| ≤ uniformAverage h := by
  unfold uniformAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => hfg x))
lemma Qjw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι)
    (f : β i → ℝ) :
    uniformAverage (fun x : ∀ j, β j => f (x i)) = uniformAverage f := by
  let e := Equiv.piSplitAt i β
  calc
    _ = uniformAverage (fun x : β i × (∀ j : {j // j ≠ i}, β j) => f x.1) :=
      Qch e (fun x => f x.1)
    _ = _ := by
      rw [Qcy (fun (x : β i) (_y : ∀ j : {j // j ≠ i}, β j) => f x)]
      simp only [Qcx]
noncomputable def decodedResidues {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (x : Fin m → BooleanCube B) : ∀ i, ZMod (s i) :=
  fun i => ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i)) (x i))
lemma Qgi {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) (i : Fin m) :
    decodedResidues s B (crtJitterBits s B r j) i =
      ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) (j i))) := by
  change ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i))
    (jitterBits ((ZMod.finEquiv (s i)).symm (r i)) (j i))) = _
  rw [Qgh]
lemma Qgj {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (i : Fin m) :
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0) ≤
        (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  simp_rw [Qgi]
  rw [Qjw (fun _ : Fin m => Fin (2 ^ B)) i
    (fun j => if ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
      (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) j)) ≠ r i then (1 : ℝ) else 0)]
  have heq (j : Fin (2 ^ B)) :
      (ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) j)) ≠ r i) ↔
      jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) j) ≠
          (ZMod.finEquiv (s i)).symm (r i) := by
    exact not_congr (ZMod.finEquiv (s i)).toEquiv.eq_symm_apply.symm
  simp_rw [heq]
  simpa only [uniformAverage, Fintype.card_fin] using
    Qho (NeZero.pos (s i)) (by positivity) ((ZMod.finEquiv (s i)).symm (r i))
noncomputable def eventIndicator {α : Type*} (E : α → Bool) (x : α) : ℝ := if E x then 1 else 0
lemma Qgz {m : ℕ} (s : Fin m → ℕ)
    (E : (∀ i, ZMod (s i)) → Bool) (r d : ∀ i, ZMod (s i)) :
    |eventIndicator E r - eventIndicator E d| ≤
      ∑ i : Fin m, if d i ≠ r i then (1 : ℝ) else 0 := by
  by_cases heq : d = r
  · subst d
    simp
  · have hex : ∃ i, d i ≠ r i := by
      by_contra h
      push Not at h
      exact heq (funext h)
    obtain ⟨i, hi⟩ := hex
    have hsum : (1 : ℝ) ≤ ∑ j : Fin m, if d j ≠ r j then (1 : ℝ) else 0 := by
      have h := Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin m))) (a := i)
        (f := fun j => if d j ≠ r j then (1 : ℝ) else 0)
        (by intro j _; split_ifs <;> norm_num) (Finset.mem_univ i)
      change (if d i ≠ r i then (1 : ℝ) else 0) ≤ _ at h
      rw [if_pos hi] at h
      exact h
    have hdiff : |eventIndicator E r - eventIndicator E d| ≤ 1 := by
      cases hr : E r <;> cases hd : E d <;> norm_num [eventIndicator, hr, hd]
    exact hdiff.trans hsum
theorem Qgk {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : ∀ i, ZMod (s i)) :
    |eventIndicator E r - uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))| ≤
        ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := Qc9
    (fun _j : Fin m → Fin (2 ^ B) => eventIndicator E r)
    (fun j => eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))
    (fun j => ∑ i : Fin m,
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0)
    (fun _ => Qgz s E r _)
  rw [Qcx, Qex] at h
  exact h.trans (Finset.sum_le_sum (fun i _ => Qgj s r i))
theorem QdE {α : Type*} [Fintype α] [Nonempty α]
    {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : α → ∀ i, ZMod (s i)) :
    |uniformAverage (fun x => eventIndicator E (r x)) -
      uniformAverage (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))| ≤
      ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  have h := Qc9
    (fun x => eventIndicator E (r x))
    (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))
    (fun _x : α => ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ))
    (fun x => Qgk s E (r x))
  simpa only [Qcx] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qjx {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAverage (fun x => c * f x) = c * uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring
theorem Qi8 {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c error : ι → ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error i) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ ∑ i, |c i| * error i := by
  simp_rw [Qex, Qjx]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i * uniformAverage (f i) - c i * uniformAverage (g i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |uniformAverage (f i) - uniformAverage (g i)| := by
      simp_rw [← mul_sub, abs_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
theorem Qi9 {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c : ι → ℝ) (error : ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ (∑ i, |c i|) * error := by
  simpa only [Finset.sum_mul] using Qi8 f g c (fun _ => error) h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def activeState {n : ℕ} (x : BooleanCube n) : Finset (Fin n) :=
  univ.filter (fun i => x i = true)
def QaD (n M : ℕ) : Finset (Finset (Fin n)) :=
  univ.powerset.filter (fun S => S.card ≤ M)
lemma QcJ {n M : ℕ} {S : Finset (Fin n)} :
    S ∈ QaD n M ↔ S.card ≤ M := by
  simp only [QaD, mem_filter, mem_powerset, subset_univ, true_and]
lemma Qfh (n M : ℕ) :
    (QaD n M).card ≤ (M + 1) * (n + 1) ^ M := by
  have he : QaD n M =
      (range (M + 1)).biUnion (fun r => univ.powersetCard r) := by
    ext S
    simp only [QcJ, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · intro hS
      exact ⟨S.card, by omega, rfl⟩
    · rintro ⟨r, hr, he⟩
      omega
  rw [he]
  apply (card_biUnion_le).trans
  calc
    (∑ r ∈ range (M + 1), (univ.powersetCard r : Finset (Finset (Fin n))).card) =
        ∑ r ∈ range (M + 1), n.choose r := by
      simp only [card_powersetCard, card_univ, Fintype.card_fin]
    _ ≤ ∑ _r ∈ range (M + 1), (n + 1) ^ M := by
      apply sum_le_sum
      intro r hr
      exact (Nat.choose_le_pow n r).trans
        ((Nat.pow_le_pow_left (Nat.le_succ n) r).trans
          (Nat.pow_le_pow_right (by omega) (by simp only [mem_range] at hr; omega)))
    _ = _ := by simp
def Qbz {n : ℕ} (S : Finset (Fin n)) : AC0Circuit n :=
  .andGate (fun i : Fin n => .literal i (decide (i ∈ S)))
lemma QeH {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    (Qbz S).eval x = true ↔ activeState x = S := by
  simp only [Qbz, AC0Circuit.eval, decide_eq_true_eq]
  constructor
  · intro h
    ext i
    have hi := h i
    by_cases hs : i ∈ S <;> cases hx : x i <;>
      simp_all [activeState]
  · intro h i
    have hi : x i = true ↔ i ∈ S := by
      rw [← h]
      simp only [activeState, mem_filter, mem_univ, true_and]
    by_cases hs : i ∈ S <;> cases hx : x i <;>
      simp_all [activeState]
lemma QeG {n : ℕ} (S : Finset (Fin n)) :
    (Qbz S).depth ≤ 1 := by
  simp [Qbz, AC0Circuit.depth]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaB {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (n : ℤ) : Finset (Fin m) :=
  activeState (fun i => decide (((e i).val : ℤ) ∣ n))
lemma QdZ {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (QaB Q e n).image (fun i => (e i).val) =
      Q.filter (fun p : ℕ => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨(e i).property, by simpa [QaB, activeState] using hi⟩
  · intro hp
    obtain ⟨hpQ, hd⟩ := mem_filter.mp hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hpQ⟩
    apply mem_image.mpr
    refine ⟨i, ?_, congrArg Subtype.val hi⟩
    simp only [QaB, activeState, mem_filter, mem_univ, true_and,
      decide_eq_true_eq]
    simpa only [hi] using hd
lemma QdY {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (QaB Q e n).card = Qbl Q n := by
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hh := congrArg Finset.card (QdZ Q e n)
  rw [card_image_of_injective _ hi] at hh
  exact hh
lemma Qdg {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (Qal Q n) ^ 2 = (5 : ℝ) ^ (QaB Q e n).card := by
  rw [Qdf, Qbm, QdY]
lemma Qeh {m : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (e : Fin m ≃ Q) (q : ℕ)
    (hq : q ∈ Qav Q) (n : ℤ) :
    (q : ℤ) ∣ n ↔ q.primeFactors ⊆
      (QaB Q e n).image (fun i => (e i).val) := by
  rw [QdZ, ← QhK]
  exact (QhZ Q hQ n q hq).symm
end TPC
end OAI
namespace OAI
namespace TPC
lemma QeL (L : ℝ) (n M R : ℕ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L) :
    (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R ≤ Real.exp (L ^ 4) := by
  have hLp : 0 ≤ L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hexp : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hn' : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    have he : Real.exp (2 * L) = Real.exp L * Real.exp L := by
      rw [show 2 * L = L + L by ring, Real.exp_add]
    rw [he]
    nlinarith
  have hM' : (M : ℝ) + 1 ≤ Real.exp (400 * Real.log L) := by
    linarith [Real.add_one_le_exp (400 * Real.log L)]
  have hbase : (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ≤
      Real.exp (1200 * L * Real.log L) := by
    push_cast
    calc
      _ ≤ Real.exp (400 * Real.log L) * (Real.exp (2 * L)) ^ M :=
        mul_le_mul hM' (pow_le_pow_left₀ (by positivity) hn' M) (by positivity) (by positivity)
      _ = Real.exp (400 * Real.log L + M * (2 * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_right hM (show 0 ≤ 2 * L by positivity)
        have hl := mul_le_mul_of_nonneg_right (show 1 ≤ L by linarith) hlog
        nlinarith
  have hlogL : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ ≤ (Real.exp (1200 * L * Real.log L)) ^ R :=
      pow_le_pow_left₀ (by positivity) hbase R
    _ = Real.exp (R * (1200 * L * Real.log L)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (4800 * L ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hr := mul_le_mul_of_nonneg_right hR
        (show 0 ≤ 1200 * L * Real.log L by positivity)
      have hl := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ 4800 * L ^ 2 by positivity)
      nlinarith
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ L - 4800 by linarith) (pow_nonneg hLp 3)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qb0 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : AC0Circuit m :=
  .andGate (fun r => .andGate (fun i => .literal (index r i) (decide (i ∈ S r))))
lemma QeJ {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) (x : BooleanCube m) :
    (Qb0 index S).eval x = true ↔
      ∀ r, activeState (fun i => x (index r i)) = S r := by
  change (decide (∀ r, (Qbz (S r)).eval (fun i => x (index r i)) = true) = true) ↔ _
  simp only [decide_eq_true_eq, QeH]
lemma QeI {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : (Qb0 index S).depth ≤ 2 := by
  change 1 + (univ.sup fun r : Fin R => (Qbz (S r)).depth) ≤ 2
  have hh : (univ.sup fun r : Fin R => (Qbz (S r)).depth) ≤ 1 :=
    Finset.sup_le (fun r _ => QeG (S r))
  omega
lemma QeK {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) :
    (Qb0 index S).size = 1 + R * (1 + n) := by
  simp [Qb0, AC0Circuit.size]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))
def QaL {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (r : ∀ j, ZMod (s j)) : BooleanCube n :=
  fun i => test i (r (coord i))
def Qax {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (r : ∀ j, ZMod (s j)) : Bool := c.eval (QaL s coord test r)
noncomputable def QaA {n m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (B : ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) : AC0Circuit (m * B) :=
  AC0Circuit.encodeInputs (fun i j => finProdFinEquiv (coord i, j))
    (fun i z => test i (ZMod.finEquiv (s (coord i))
      (decodeBits (NeZero.pos (s (coord i))) z))) c
lemma Qg8 {m B : ℕ} (z : Fin m → BooleanCube B) (i : Fin m) :
    (fun j => QaK m B z (finProdFinEquiv (i, j))) = z i := by
  funext j
  exact congrArg (fun p : Fin m × Fin B => z p.1 p.2)
    (finProdFinEquiv.symm_apply_apply (i, j))
lemma Qgu {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (QaA s B coord test c).eval (QaK m B z) =
      Qax s coord test c (decodedResidues s B z) := by
  unfold QaA
  rw [AC0Circuit.Qgr]
  simp only [Qg8]
  rfl
lemma QdG {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (QaA s B coord test c).indicator (QaK m B z) =
      eventIndicator (Qax s coord test c) (decodedResidues s B z) := by
  simp only [AC0Circuit.indicator, eventIndicator, Qgu]
lemma Qgt {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (QaA s B coord test c).depth ≤ c.depth + 2 :=
  AC0Circuit.Qgq _ _ c
lemma Qgw {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (QaA s B coord test c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  AC0Circuit.Qgs _ _ c
lemma Qgv {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) (a N : ℕ) :
    uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
      (QaA s B coord test c).indicator (Qcq s B a x)) =
    uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (Qax s coord test c)
        (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))) := by
  change uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
    (QaA s B coord test c).indicator
      (QaK m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2))) = _
  simp_rw [QdG]
  exact Qcy (fun (x : Fin N) (j : Fin m → Fin (2 ^ B)) =>
    eventIndicator (Qax s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))
lemma Qgx {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    cubeAverage (QaA s B coord test c).indicator =
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator (Qax s coord test c)
          (decodedResidues s B (crtJitterBits s B r j)))) := by
  calc
    _ = uniformAverage (fun z : Fin m → BooleanCube B =>
        (QaA s B coord test c).indicator (QaK m B z)) :=
      (Qch (QaK m B)
        (QaA s B coord test c).indicator).symm
    _ = uniformAverage (fun r : ∀ i, ZMod (s i) =>
        uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
          (QaA s B coord test c).indicator
            (QaK m B (crtJitterBits s B r j)))) :=
      (Qdz s B _).symm
    _ = _ := by simp_rw [QdG]
theorem Qat.Qg6 (hBraverman : Qat) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n), c.depth ≤ 20 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log
          (((QaA s B coord test c).size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N =>
              eventIndicator (Qax s coord test c)
                (fun i => (a + x.val : ZMod (s i)))) -
            uniformAverage (eventIndicator (Qax s coord test c))| ≤
              2 * (∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ)) + 3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBraverman.Qgy
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop n coord test c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdepth : (QaA s B coord test c).depth ≤ 22 :=
    (Qgt (B := B) s coord test c).trans (by omega)
  have hmiddle := hcompare m B hn s hcop (QaA s B coord test c)
    hdepth ε hε hεmax t ht a N hN M A hM hs hA
  rw [Qgv, Qgx] at hmiddle
  have hleft := QdE (B := B) s (Qax s coord test c)
    (fun x : Fin N => fun i => (a + x.val : ZMod (s i)))
  have hright := QdE (B := B) s (Qax s coord test c)
    (fun r : ∀ i, ZMod (s i) => r)
  let I := uniformAverage (fun x : Fin N =>
    eventIndicator (Qax s coord test c) (fun i => (a + x.val : ZMod (s i))))
  let J := uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
    eventIndicator (Qax s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j))))
  let U := uniformAverage (fun r : ∀ i, ZMod (s i) =>
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (Qax s coord test c)
        (decodedResidues s B (crtJitterBits s B r j))))
  let V := uniformAverage (eventIndicator (Qax s coord test c))
  change |I - J| ≤ _ at hleft
  change |J - U| ≤ _ at hmiddle
  change |V - U| ≤ _ at hright
  change |I - V| ≤ _
  have htriangle : |I - V| ≤ |I - J| + |J - U| + |U - V| := by
    calc
      _ = |(I - J) + (J - U) + (U - V)| := by congr 1; ring
      _ ≤ _ := abs_add_three (I - J) (J - U) (U - V)
  rw [abs_sub_comm] at hright
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma Qb7 (p q : ℕ) (hpq : p < q) (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, c * L ^ p ≤ L ^ q := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop c] with L hL hc
  calc
    c * L ^ p ≤ L * L ^ p := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)
    _ = L ^ (p + 1) := by rw [pow_succ]; ring
    _ ≤ L ^ q := pow_le_pow_right₀ hL hpq
lemma ceil_pow_bounds {L : ℝ} (hL : 1 ≤ L) (k : ℕ) :
    L ^ k ≤ (⌈L ^ k⌉₊ : ℝ) ∧ (⌈L ^ k⌉₊ : ℝ) ≤ 2 * L ^ k := by
  have hp : 1 ≤ L ^ k := one_le_pow₀ hL
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ k)).le.trans (by linarith)⟩
lemma QgL :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ →
      ∀ S : ℝ, S ≤ Real.exp (L ^ 6) →
      (1 + (2 : ℝ) ^ B * (1 + B)) * S ≤ Real.exp (L ^ 17) := by
  filter_upwards [eventually_ge_atTop 1,
    Qb7 15 17 (by norm_num) 7] with L hL hpow B hB S hS
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hBbound : (B : ℝ) ≤ 2 * L ^ 15 := by simpa only [hB] using (ceil_pow_bounds hL 15).2
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpowB : (2 : ℝ) ^ B ≤ Real.exp (B : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ B := pow_le_pow_left₀ (by norm_num) htwo B
      _ = Real.exp (B : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have honeB : 1 + (B : ℝ) ≤ Real.exp (B : ℝ) := by
    simpa [add_comm] using Real.add_one_le_exp (B : ℝ)
  have hfac : 1 + (2 : ℝ) ^ B * (1 + B) ≤ Real.exp (1 + 2 * (B : ℝ)) := by
    calc
      _ ≤ 1 + Real.exp (B : ℝ) * Real.exp (B : ℝ) :=
        add_le_add (le_refl 1) (mul_le_mul hpowB honeB (by positivity) (by positivity))
      _ = 1 + Real.exp (2 * (B : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (2 * (B : ℝ)) := by
        have := Real.one_le_exp_iff.mpr (show 0 ≤ 2 * (B : ℝ) by positivity)
        linarith
      _ ≤ Real.exp 1 * Real.exp (2 * (B : ℝ)) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hsmall : L ^ 6 ≤ L ^ 15 := pow_le_pow_right₀ hL (by norm_num)
  calc
    _ ≤ (1 + (2 : ℝ) ^ B * (1 + B)) * Real.exp (L ^ 6) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ Real.exp (1 + 2 * (B : ℝ)) * Real.exp (L ^ 6) :=
      mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = Real.exp (1 + 2 * (B : ℝ) + L ^ 6) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (7 * L ^ 15) := by
      apply Real.exp_le_exp.mpr
      have hp : 1 ≤ L ^ 15 := one_le_pow₀ hL
      nlinarith
    _ ≤ _ := Real.exp_le_exp.mpr hpow
lemma QgJ :
    ∀ᶠ L : ℝ in atTop, ∀ m B : ℕ, (m : ℝ) ≤ Real.exp L + 1 → B = ⌈L ^ 15⌉₊ →
      ((m * B : ℕ) : ℝ) ≤ Real.exp (2 * L) := by
  have h := (Real.isLittleO_pow_exp_atTop (n := 15)).bound (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hpow m B hm hB
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hp : 0 ≤ L ^ 15 := pow_nonneg hLp _
  have h4 : 4 * L ^ 15 ≤ Real.exp L := by
    rw [Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hpow
    linarith
  have hm' : (m : ℝ) ≤ 2 * Real.exp L := by
    have := Real.one_le_exp_iff.mpr hLp
    linarith
  have hB' : (B : ℝ) ≤ 2 * L ^ 15 := by simpa only [hB] using (ceil_pow_bounds hL 15).2
  calc
    ((m * B : ℕ) : ℝ) = (m : ℝ) * (B : ℝ) := by push_cast; rfl
    _ ≤ (2 * Real.exp L) * (2 * L ^ 15) := mul_le_mul hm' hB' (by positivity) (by positivity)
    _ = Real.exp L * (4 * L ^ 15) := by ring
    _ ≤ Real.exp L * Real.exp L := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
lemma QgK (K C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ S : ℝ, 1 ≤ S → S ≤ Real.exp (L ^ 17) →
      (K : ℝ) * (Real.log (S / Real.exp (-(L ^ 11)))) ^ C ≤
        (⌈L ^ (17 * C + 1)⌉₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    Qb7 (17 * C) (17 * C + 1) (by omega) ((K : ℝ) * 2 ^ C)]
    with L hL hpow S hS hlo
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hlog : Real.log (S / Real.exp (-(L ^ 11))) ≤ 2 * L ^ 17 := by
    rw [Real.log_div hSpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hl := Real.log_le_log hSpos hlo
    rw [Real.log_exp] at hl
    have hsmall : L ^ 11 ≤ L ^ 17 := pow_le_pow_right₀ hL (by norm_num)
    linarith
  have hlogpos : 0 ≤ Real.log (S / Real.exp (-(L ^ 11))) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have he : Real.exp (-(L ^ 11)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (le_trans zero_le_one hL) _))
    simpa using he.trans hS
  calc
    _ ≤ (K : ℝ) * (2 * L ^ 17) ^ C :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogpos hlog C) (Nat.cast_nonneg _)
    _ = ((K : ℝ) * 2 ^ C) * L ^ (17 * C) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ L ^ (17 * C + 1) := hpow
    _ ≤ _ := Nat.le_ceil _
lemma QgM (T A : ℕ) (hT : 10 ≤ T) (hA : T + 1 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ t n N : ℕ, t = ⌈L ^ T⌉₊ →
      (n : ℝ) ≤ Real.exp (2 * L) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ((Real.exp L) ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤
        Real.exp (-(L ^ 11)) := by
  filter_upwards [eventually_ge_atTop 1,
    Qb7 (T + 1) A hA 20] with L hL hpower t n N ht hn hN
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have htbound : (t : ℝ) ≤ 2 * L ^ T := by simpa only [ht] using (ceil_pow_bounds hL T).2
  have htp : 1 ≤ L ^ T := one_le_pow₀ hL
  have htadd : (t : ℝ) + 1 ≤ 3 * L ^ T := by linarith
  have hNt : 0 < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
  have htExp : ((t + 1 : ℕ) : ℝ) ≤ Real.exp ((t : ℝ) + 1) := by
    push_cast
    have h := Real.add_one_le_exp ((t : ℝ) + 1)
    linarith
  have hcalc : (((Real.exp L) ^ t / Real.exp (L ^ A / 2)) *
      Real.exp ((t : ℝ) + 1)) * (Real.exp (2 * L)) ^ t =
      Real.exp (3 * L * (t : ℝ) + ((t : ℝ) + 1) - L ^ A / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsmall : L ^ T ≤ L ^ (T + 1) := pow_le_pow_right₀ hL (by omega)
  have h11 : L ^ 11 ≤ L ^ (T + 1) := pow_le_pow_right₀ hL (by omega)
  have hterm : L * (t : ℝ) ≤ 2 * L ^ (T + 1) := by
    have h := mul_le_mul_of_nonneg_left htbound hLp
    rw [pow_succ]
    nlinarith
  calc
    _ ≤ (((Real.exp L) ^ t / Real.exp (L ^ A / 2)) *
        Real.exp ((t : ℝ) + 1)) * (Real.exp (2 * L)) ^ t := by
      gcongr
    _ = _ := hcalc
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      linarith
lemma QgT :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ → ∀ D : ℝ,
      D ≤ Real.exp (3 * L) →
      2 * D / (2 : ℝ) ^ B + 3 * Real.exp (-(L ^ 11)) / 2 +
        Real.exp (-(L ^ 11)) ≤ Real.exp (-(L ^ 10)) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 4,
    Qb7 11 15 (by norm_num) (6 / Real.log (2 : ℝ))]
    with L hL4 hpower B hB D hD
  have hL : 1 ≤ L := by linarith
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hBbound : L ^ 15 ≤ (B : ℝ) := by simpa only [hB] using (ceil_pow_bounds hL 15).1
  have hdom : 6 * L ^ 11 ≤ L ^ 15 * Real.log (2 : ℝ) := by
    apply (div_le_iff₀ hlog).mp
    convert! hpower using 1; ring
  have hlogmax : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have h11one : 1 ≤ L ^ 11 := one_le_pow₀ hL
  have hL11 : L ≤ L ^ 11 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ (11 : ℕ) by norm_num)
  have hmul : L ^ 15 * Real.log (2 : ℝ) ≤ (B : ℝ) * Real.log (2 : ℝ) :=
    mul_le_mul_of_nonneg_right hBbound hlog.le
  have hdecodeExp : Real.log (2 : ℝ) + 3 * L - (B : ℝ) * Real.log (2 : ℝ) ≤ -(L ^ 11) := by
    linarith
  have hpowB : (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log (2 : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (show 0 < (2 : ℝ) by norm_num)]
  have hdecode : 2 * D / (2 : ℝ) ^ B ≤ Real.exp (-(L ^ 11)) := by
    calc
      _ ≤ 2 * Real.exp (3 * L) / (2 : ℝ) ^ B := by gcongr
      _ = Real.exp (Real.log (2 : ℝ) + 3 * L - (B : ℝ) * Real.log (2 : ℝ)) := by
        rw [hpowB, Real.exp_sub, Real.exp_add,
          Real.exp_log (show 0 < (2 : ℝ) by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr hdecodeExp
  have h10one : 1 ≤ L ^ 10 := one_le_pow₀ hL
  have h11grow : 4 * L ^ 10 ≤ L ^ 11 := by
    calc
      4 * L ^ 10 ≤ L * L ^ 10 := mul_le_mul_of_nonneg_right hL4 (pow_nonneg hLp 10)
      _ = L ^ 11 := by ring
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by
    linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ 4 * Real.exp (-(L ^ 11)) := by linarith [Real.exp_pos (-(L ^ 11))]
    _ ≤ Real.exp 3 * Real.exp (-(L ^ 11)) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le
    _ = Real.exp (3 - L ^ 11) := by rw [← Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
lemma QgQ (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 5) * Real.exp (-(L ^ 10)) ≤ Real.exp (-(L ^ 9)) := by
  filter_upwards [eventually_ge_atTop 1,
    Qb7 9 10 (by norm_num) (C + 1)] with L hL hpower
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsmall : L ^ 5 ≤ L ^ 9 := pow_le_pow_right₀ hL (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsmall hC
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem Qat.QgP (hBr : Qat) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n),
      c.depth ≤ 20 → (c.size : ℝ) ≤ Real.exp (L ^ 6) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N =>
          eventIndicator (Qax s coord test c)
            (fun i => (a + x.val : ZMod (s i)))) -
        uniformAverage (eventIndicator (Qax s coord test c))| ≤
          Real.exp (-(L ^ 10)) := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBr.Qg6
  let T := 17 * C + 1
  let A := T + 1002
  refine ⟨A, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), QgL,
    QgJ, QgK K C,
    QgM T A (by omega) (by omega),
    QgT] with L hL hsize hbits hbr hfourier herr
  intro m s _ hm hmexp hcop hs n coord test c hc hcsize a N hN
  let B := ⌈L ^ 15⌉₊
  let t := ⌈L ^ T⌉₊
  have hLone : 1 ≤ L := by linarith
  have hLp : 0 ≤ L := by linarith
  have hBone : 0 < B := by
    have hBbound := (ceil_pow_bounds hLone 15).1
    have hone : (1 : ℝ) ≤ L ^ 15 := one_le_pow₀ hLone
    have hBp : (0 : ℝ) < B := by dsimp only [B]; linarith
    exact_mod_cast hBp
  have hBsize0 : ((QaA s B coord test c).size : ℝ) ≤
      (1 + (2 : ℝ) ^ B * (1 + B)) * c.size := by
    exact_mod_cast Qgw (B := B) s coord test c
  have hBsize : ((QaA s B coord test c).size : ℝ) ≤ Real.exp (L ^ 17) :=
    hBsize0.trans (hsize B rfl c.size hcsize)
  have hBsizeone : (1 : ℝ) ≤ (QaA s B coord test c).size := by
    exact_mod_cast (QaA s B coord test c).size_pos
  have ht := hbr (QaA s B coord test c).size hBsizeone hBsize
  have hnbits := hbits m B hmexp rfl
  have hfour := hfourier t (m * B) N rfl hnbits hN
  have hNpos : 0 < N := by
    have hNp : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast hNp
  have heps : Real.exp (-(L ^ 11)) ≤ 1 / 2 := by
    have hone : (1 : ℝ) ≤ L ^ 11 := one_le_pow₀ hLone
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (he.trans (Real.exp_le_exp.mpr hone))).trans_eq (by norm_num)
  have hb := hcompare m B (Nat.mul_pos hm hBone) s hcop n coord test c hc
    (Real.exp (-(L ^ 11))) (Real.exp_pos _) heps t ht a N hNpos (Real.exp L)
    (Real.exp (-(L ^ 11))) (Real.one_le_exp hLp) hs hfour
  have hsum : (∑ i : Fin m, (s i : ℝ)) ≤ Real.exp (3 * L) := by
    have hbound : (∑ i : Fin m, (s i : ℝ)) ≤ m * Real.exp L := by
      calc
        _ ≤ ∑ _i : Fin m, Real.exp L := sum_le_sum (fun i _ => hs i)
        _ = _ := by simp
    have hE : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hLp
    have hE2 : (2 : ℝ) ≤ Real.exp L := by
      linarith [Real.add_one_le_exp L]
    calc
      _ ≤ (Real.exp L + 1) * Real.exp L :=
        hbound.trans (mul_le_mul_of_nonneg_right hmexp (Real.exp_pos _).le)
      _ ≤ Real.exp L * Real.exp L * Real.exp L := by nlinarith
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  apply hb.trans
  simpa only [← sum_div, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] using herr B rfl _ hsum
theorem Qat.QgR
    (hBr : Qat) (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (ι : Type) [Fintype ι] (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (c : ι → AC0Circuit n) (coeff : ι → ℝ),
      (∀ i, (c i).depth ≤ 20) → (∀ i, ((c i).size : ℝ) ≤ Real.exp (L ^ 6)) →
      (∑ i, |coeff i|) ≤ Real.exp (C * L ^ 5) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => ∑ i, coeff i *
          eventIndicator (Qax s coord test (c i))
            (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage (fun r => ∑ i, coeff i *
          eventIndicator (Qax s coord test (c i)) r)| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hevent⟩ := hBr.QgP
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent, QgQ C hC] with L hevent herror
  intro m s _ hm hmexp hcop hs ι _ n coord test c coeff hc hsize hcoeff a N hN
  have hb := Qi9
    (fun i (x : Fin N) => eventIndicator (Qax s coord test (c i))
      (fun j => (a + x.val : ZMod (s j))))
    (fun i r => eventIndicator (Qax s coord test (c i)) r)
    coeff (Real.exp (-(L ^ 10)))
    (fun i => hevent m s hm hmexp hcop hs n coord test (c i) (hc i) (hsize i) a N hN)
  exact hb.trans ((mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans herror)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QjA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (F : (∀ i, ZMod (p i)) → ℝ) :
    (FiniteLaw.independent (fun i => QaQ B (p i) (hp i) (hpB i))).average
      (fun x => F (fun i => (x i).val)) = uniformAverage F := by
  let μ := FiniteLaw.independent (fun i => QaQ B (p i) (hp i) (hpB i))
  rw [μ.average_fibers (fun x i => ((x i).val : ZMod (p i))) F]
  have hprob (y : ∀ i, ZMod (p i)) :
      μ.probability (fun x => (fun i => ((x i).val : ZMod (p i))) = y) =
        ∏ i, (p i : ℝ)⁻¹ := by
    have he : (fun x : ι → Fin B => (fun i => ((x i).val : ZMod (p i))) = y) =
        (fun x => ∀ i, ((x i).val : ZMod (p i)) = y i) := by
      funext x
      exact propext funext_iff
    rw [he]
    dsimp only [μ]
    rw [FiniteLaw.QdL
      (fun i => QaQ B (p i) (hp i) (hpB i))
      (fun i (x : Fin B) => (x.val : ZMod (p i)) = y i)]
    apply prod_congr rfl
    intro i _
    exact Qey B (p i) (hp i) (hpB i) (y i)
  simp only [hprob, uniformAverage, Fintype.card_pi, ZMod.card, Nat.cast_prod,
    div_eq_mul_inv, ← prod_inv_distrib, ← mul_sum]
  ring
local instance QjU {h J M : ℕ} (data : Qab h J M)
    (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
end TPC
end OAI
namespace OAI
namespace TPC
theorem Qio (pairs : Finset (ℕ × ℕ)) (h s M : ℕ) (L : ℝ)
    (hL : 110 ≤ L) (hs : (s : ℝ) ≤ L) (hM : (M : ℝ) ≤ L ^ (2 : ℕ))
    (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((QaY pairs h s).size : ℝ) ≤ Real.exp (104 * L ^ (2 : ℕ)) := by
  have hL0 : 0 ≤ L := by linarith
  have hEL : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hmax : ((max 1 (2 * pairs.card) : ℕ) : ℝ) ≤ Real.exp (102 * L) := by
    push_cast
    apply max_le
    · have he : 1 ≤ Real.exp (102 * L) := by linarith [Real.add_one_le_exp (102 * L)]
      exact he
    · calc
        2 * (pairs.card : ℝ) ≤ Real.exp L * Real.exp (101 * L) :=
          mul_le_mul hEL hpairs (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmain : ((max 1 (2 * pairs.card) : ℕ) : ℝ) ^ s ≤ Real.exp (102 * L ^ (2 : ℕ)) := by
    calc
      _ ≤ (Real.exp (102 * L)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax _
      _ = Real.exp (102 * L * s) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 102 * L by positivity)]
  have hfirst : (s : ℝ) + 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hlast : 1 + (s : ℝ) * M ≤ Real.exp (4 * L) := by
    have hcube : L ^ (3 : ℕ) ≤ Real.exp (3 * L) := by
      have hp := pow_le_pow_left₀ hL0 hLexp 3
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hp
    have hEL3 : 1 ≤ Real.exp (3 * L) := by linarith [Real.add_one_le_exp (3 * L)]
    calc
      _ ≤ 1 + L ^ (3 : ℕ) := by
        have hm := mul_le_mul hs hM (Nat.cast_nonneg _) hL0
        nlinarith
      _ ≤ 1 + Real.exp (3 * L) := by linarith
      _ ≤ Real.exp L * Real.exp (3 * L) := by nlinarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hraw := Qin pairs h s M hcap
  have hraw' : ((QaY pairs h s).size : ℝ) ≤
      1 + ((s : ℝ) + 1) * ((max 1 (2 * pairs.card) : ℕ) : ℝ) ^ s * (1 + (s : ℝ) * M) := by
    exact_mod_cast hraw
  have h103 : 102 * L ^ (2 : ℕ) + 5 * L ≤ 103 * L ^ (2 : ℕ) := by nlinarith
  have hEL2 : 2 ≤ Real.exp (L ^ (2 : ℕ)) := by
    linarith [Real.add_one_le_exp (L ^ (2 : ℕ)), sq_nonneg (L - 1)]
  have hE103 : 1 ≤ Real.exp (103 * L ^ (2 : ℕ)) := by
    linarith [Real.add_one_le_exp (103 * L ^ (2 : ℕ)), sq_nonneg L]
  calc
    _ ≤ 1 + Real.exp L * Real.exp (102 * L ^ (2 : ℕ)) * Real.exp (4 * L) := by
      apply hraw'.trans
      gcongr
    _ = 1 + Real.exp (102 * L ^ (2 : ℕ) + 5 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ 1 + Real.exp (103 * L ^ (2 : ℕ)) :=
      add_le_add_right (Real.exp_le_exp.mpr h103) 1
    _ ≤ Real.exp (L ^ (2 : ℕ)) * Real.exp (103 * L ^ (2 : ℕ)) := by nlinarith
    _ = Real.exp (104 * L ^ (2 : ℕ)) := by rw [← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC.AC0Circuit
open Finset
def negate {n : ℕ} : AC0Circuit n → AC0Circuit n
  | .literal i b => .literal i (!b)
  | .andGate c => .orGate (fun i => negate (c i))
  | .orGate c => .andGate (fun i => negate (c i))
lemma negate_eval {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    c.negate.eval x = true ↔ c.eval x ≠ true := by
  induction c with
  | literal i b => cases b <;> cases hx : x i <;> simp [negate, eval, hx]
  | andGate c ih => simp only [negate, eval, ne_eq, decide_eq_true_eq, ih, not_forall]
  | orGate c ih => simp only [negate, eval, ne_eq, decide_eq_true_eq, ih, not_exists]
lemma negate_depth {n : ℕ} (c : AC0Circuit n) : c.negate.depth = c.depth := by
  induction c with
  | literal i b => rfl
  | andGate c ih => simp only [negate, depth, ih]
  | orGate c ih => simp only [negate, depth, ih]
lemma negate_size {n : ℕ} (c : AC0Circuit n) : c.negate.size = c.size := by
  induction c with
  | literal i b => rfl
  | andGate c ih => simp only [negate, size, ih]
  | orGate c ih => simp only [negate, size, ih]
def relabel {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i b => .literal (f i) b) c
lemma relabel_eval {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) (x : BooleanCube m) :
    (relabel f c).eval x = c.eval (fun i => x (f i)) :=
  substitute_eval _ (fun x i => x (f i)) (fun _ _ _ => rfl) c x
lemma relabel_depth {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) :
    (relabel f c).depth ≤ c.depth := by
  simpa only [relabel, Nat.add_zero] using Qeq (fun i b => literal (f i) b)
    (d := 0) (fun _ _ => Nat.le_refl 0) c
lemma relabel_size {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) :
    (relabel f c).size ≤ c.size := by
  simpa only [relabel, Nat.one_mul] using substitute_size (fun i b => literal (f i) b)
    (K := 1) (by omega) (fun _ _ => Nat.le_refl 1) c
noncomputable def conjunction {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : AC0Circuit n :=
  .andGate (fun i : Fin (Fintype.card ι) => c ((Fintype.equivFin ι).symm i))
lemma Qdw {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) (x : BooleanCube n) :
    (conjunction c).eval x = true ↔ ∀ i, (c i).eval x = true := by
  simp only [conjunction, eval, decide_eq_true_eq]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h ((Fintype.equivFin ι) i)
  · intro h i
    exact h _
lemma Qdv {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → AC0Circuit n) (hc : ∀ i, (c i).depth ≤ d) :
    (conjunction c).depth ≤ d + 1 := by
  simp only [conjunction, depth]
  have hh : (univ.sup fun i : Fin (Fintype.card ι) =>
      (c ((Fintype.equivFin ι).symm i)).depth) ≤ d :=
    Finset.sup_le (fun i _ => hc _)
  omega
lemma Qdx {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : (conjunction c).size = 1 + ∑ i, (c i).size := by
  simp only [conjunction, size]
  congr 1
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => (c i).size)
end TPC.AC0Circuit
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qas (P : Finset ℕ) : Fin (Fintype.card P) → ℕ :=
  fun i => ((Fintype.equivFin P).symm i).val
noncomputable def Qa2 (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) : Fin n → Fin (Fintype.card P) :=
  fun i => (Fintype.equivFin P) (literal i).1
noncomputable def Qcu (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n)
    (z : ZMod (Qas P (Qa2 P literal i))) : Bool :=
  decide (z = -((literal i).2 : ZMod (Qas P (Qa2 P literal i))))
lemma Qie (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n) :
    Qas P (Qa2 P literal i) = (literal i).1.val := by
  simp [Qas, Qa2]
lemma QcN (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (a : ℤ) (i : Fin n) :
    QaL (Qas P) (Qa2 P literal)
      (Qcu P literal) (fun j => (a : ZMod (Qas P j))) i =
      decide (((literal i).1.val : ℤ) ∣ a + (literal i).2) := by
  change decide ((a : ZMod (Qas P (Qa2 P literal i))) =
    -((literal i).2 : ZMod (Qas P (Qa2 P literal i)))) = _
  apply Bool.decide_congr
  exact (QbW
    (a : ZMod (Qas P (Qa2 P literal i)))
    a (literal i).2 rfl).symm.trans (by rw [Qie])
lemma QbU (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin (Fintype.card P)) : (Qas P i).Prime :=
  hP _ ((Fintype.equivFin P).symm i).property
lemma Qif (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Pairwise (fun i j => (Qas P i).Coprime (Qas P j)) := by
  intro i j hij
  apply (Nat.coprime_primes (QbU P hP i)
    (QbU P hP j)).mpr
  intro he
  apply hij
  apply (Fintype.equivFin P).symm.injective
  exact Subtype.ext he
lemma Qid (P : Finset ℕ) (B : ℝ)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ B) (i : Fin (Fintype.card P)) :
    (Qas P i : ℝ) ≤ B := hP _ ((Fintype.equivFin P).symm i).property
lemma Qic (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (B : ℕ) (hB : ∀ p ∈ P, p ≤ B) : P.card ≤ B := by
  let f : P → Fin B := fun p => ⟨p.val - 1, by have := (hP _ p.property).pos; have := hB _ p.property; omega⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    have he : p.val - 1 = q.val - 1 := congrArg Fin.val hpq
    have hp := (hP _ p.property).pos
    have hq := (hP _ q.property).pos
    omega
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qba (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (QaI pairs h s)) → Fin n) :
    AC0Circuit n :=
  AC0Circuit.conjunction (fun r => ((QaY pairs h s).negate).relabel (index r))
lemma Qir (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1))
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (QaI pairs h s)) → Fin n)
    (site : Fin R → ℤ) (x : BooleanCube n)
    (hx : ∀ r i, x (index r i) = QbH pairs h s (site r) i) :
    (Qba pairs h s index).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ pairs) (site r) := by
  rw [Qba, AC0Circuit.Qdw]
  apply forall_congr'
  intro r
  rw [AC0Circuit.relabel_eval, AC0Circuit.negate_eval]
  have hb : (fun i => x (index r i)) = QbH pairs h s (site r) := funext (hx r)
  rw [hb, ne_eq, Qik pairs h s (site r) hsq]
lemma Qiq (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (QaI pairs h s)) → Fin n) :
    (Qba pairs h s index).depth ≤ 3 := by
  apply AC0Circuit.Qdv (d := 2)
  intro r
  exact (AC0Circuit.relabel_depth _ _).trans
    ((AC0Circuit.negate_depth _).le.trans (Qil pairs h s))
lemma Qis (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (QaI pairs h s)) → Fin n) :
    (Qba pairs h s index).size ≤
      1 + R * (QaY pairs h s).size := by
  rw [Qba, AC0Circuit.Qdx]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _r : Fin R, (QaY pairs h s).size := by
      apply sum_le_sum
      intro r _
      exact (AC0Circuit.relabel_size _ _).trans (AC0Circuit.negate_size _).le
    _ = _ := by simp
lemma Qit (pairs : Finset (ℕ × ℕ)) (h s M : ℕ)
    {R n : ℕ} (index : Fin R → Fin (Fintype.card (QaI pairs h s)) → Fin n)
    (L : ℝ) (hL : 110 ≤ L) (hR : (R : ℝ) ≤ 4 * L) (hs : (s : ℝ) ≤ L)
    (hM : (M : ℝ) ≤ L ^ 2) (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((Qba pairs h s index).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hb := Qio pairs h s M L hL hs hM hpairs hcap
  have hn : (0 : ℝ) ≤ (QaY pairs h s).size := Nat.cast_nonneg _
  have hraw : ((Qba pairs h s index).size : ℝ) ≤
      1 + R * (QaY pairs h s).size := by
    exact_mod_cast Qis pairs h s index
  have hE : (1 : ℝ) ≤ Real.exp (104 * L ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h5 : (5 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hLp : 0 ≤ L := by linarith
  calc
    _ ≤ 1 + 4 * L * Real.exp (104 * L ^ 2) := by
      apply hraw.trans
      gcongr
    _ ≤ 5 * Real.exp L * Real.exp (104 * L ^ 2) := by nlinarith [Real.exp_pos L]
    _ ≤ Real.exp L * Real.exp L * Real.exp (104 * L ^ 2) := by gcongr
    _ = Real.exp (104 * L ^ 2 + 2 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (105 * L ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (show 0 ≤ L - 105 by linarith) (sq_nonneg L)]
lemma Qab.prohibited_input_mem {h J M : ℕ}
    (data : Qab h J M) (s : ℕ)
    (i : QaI data.pairs h s) : i.2.2.val ∈ data.P ∪ data.Q := by
  apply data.support_subset s i.1
  apply mem_biUnion.mpr
  refine ⟨(decodeStepWord i.1.val).get i.2.1, ?_, i.2.2.property⟩
  exact List.mem_toFinset.mpr (List.get_mem _ _)
noncomputable def Qab.prohibitedLiteral {h J M : ℕ}
    (data : Qab h J M) (s : ℕ)
    (i : Fin (Fintype.card (QaI data.pairs h s))) :
    ↥(data.P ∪ data.Q) × ℤ :=
  let v := (QbV data.pairs h s).symm i
  (⟨v.2.2.val, data.prohibited_input_mem s v⟩,
    Qac h ((decodeStepWord v.1.val).take v.2.1.val))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbb {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    AC0Circuit m :=
  AC0Circuit.conjunction (fun i : Fin 3 =>
    ![Qb0 qindex S, AC0Circuit.assignmentTerm pindex bits, c] i)
lemma Qc2 {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (x : BooleanCube m) :
    (Qbb qindex pindex S bits c).eval x = true ↔
      (∀ r, activeState (fun i => x (qindex r i)) = S r) ∧
      (fun i => x (pindex i)) = bits ∧ c.eval x = true := by
  simp only [Qbb, AC0Circuit.Qdw, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    QeJ, AC0Circuit.QcC]
  simp
lemma QjB {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hc : c.depth ≤ 19) :
    (Qbb qindex pindex S bits c).depth ≤ 20 := by
  apply AC0Circuit.Qdv (d := 19)
  intro i
  fin_cases i
  · exact (QeI qindex S).trans (by norm_num)
  · simp [AC0Circuit.Qdj]
  · exact hc
lemma QjC {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    (Qbb qindex pindex S bits c).size =
      3 + R * (1 + n) + t + c.size := by
  simp [Qbb, AC0Circuit.Qdx, Fin.sum_univ_succ,
    QeK, AC0Circuit.Qdk]
  omega
theorem QjG {R n t m : ℕ} (M : ℕ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (c : AC0Circuit m) (x : BooleanCube m) :
    (if (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
      then f (fun r => activeState (fun i => x (qindex r i))) (fun i => x (pindex i))
      else 0) =
    ∑ b : (Fin R → QaD n M) × BooleanCube t,
      f (fun r => (b.1 r).val) b.2 *
        (Qbb qindex pindex (fun r => (b.1 r).val) b.2 c).indicator x := by
  by_cases hx : (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
  · let b₀ : (Fin R → QaD n M) × BooleanCube t :=
      (fun r => ⟨activeState (fun i => x (qindex r i)), QcJ.mpr (hx.1 r)⟩,
        fun i => x (pindex i))
    rw [if_pos hx, sum_eq_single b₀]
    · have he := (Qc2 qindex pindex
        (fun r => (b₀.1 r).val) b₀.2 c x).mpr ⟨fun _ => rfl, rfl, hx.2⟩
      simp only [AC0Circuit.indicator, he, ite_true, mul_one]
      rfl
    · intro b _ hb
      have he : (Qbb qindex pindex
          (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
        intro he
        obtain ⟨hS, hp, _⟩ := (Qc2 qindex pindex _ _ c x).mp he
        apply hb
        apply Prod.ext
        · funext r
          exact Subtype.ext (hS r).symm
        · exact hp.symm
      simp [AC0Circuit.indicator, he]
    · simp
  · rw [if_neg hx]
    symm
    apply sum_eq_zero
    intro b _
    have he : (Qbb qindex pindex
        (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
      intro he
      obtain ⟨hS, _, hc⟩ := (Qc2 qindex pindex _ _ c x).mp he
      apply hx
      refine ⟨?_, hc⟩
      intro r
      rw [hS r]
      exact QcJ.mp (b.1 r).property
    simp [AC0Circuit.indicator, he]
lemma QjF {R n t M : ℕ}
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ b : (Fin R → QaD n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ C) :
    (∑ b : (Fin R → QaD n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤
        (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R * (2 : ℝ) ^ t * C := by
  calc
    _ ≤ ∑ _b : (Fin R → QaD n M) × BooleanCube t, C :=
      sum_le_sum (fun b _ => hf b)
    _ = ((QaD n M).card : ℝ) ^ R * (2 : ℝ) ^ t * C := by
      simp [BooleanCube, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Qfh n M) R)
        (by positivity)) hC
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QcL {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : ℕ → Prop) (S : Finset (Fin m)) : ℝ :=
  (∑ q ∈ Q, if eligible q ∧ q.primeFactors ⊆ S.image (fun i => (e i).val)
    then Qai q else 0) / (5 : ℝ) ^ S.card
noncomputable def Qct {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : ℕ → Prop) (L K : ℝ) (S : Finset (Fin m)) : Prop :=
  QcL Qp Q e eligible S ≤ K / L ∧ (S.card : ℝ) ≤ 400 * Real.log L
noncomputable def QaX {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) : ℝ :=
  if t.padding ∈ Q ∧ eligible t t.padding ∧
      t.padding.primeFactors ⊆ S.image (fun i => (e i).val) ∧
      Qct Qp Q e (eligible t) L K S ∧
      Qct Qp Q e (eligible t) L K T
    then L * Qai t.padding / (5 : ℝ) ^ S.card else 0
lemma QhL {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ Qav Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → Prop) (n : ℤ) :
    paddingDensity Q Qai eligible (Qal Qp) n =
      QcL Qp Q e eligible (QaB Qp e n) := by
  unfold paddingDensity QcL
  rw [Qdg Qp e n]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [Qeh Qp hQp e q (hQ hq) n]
lemma Qhm {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ Qav Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → Prop) (L K : ℝ) (n : ℤ) :
    integerEdgeKeep Q Qai eligible (Qal Qp) L K
      (Qar Qp L) n ↔
      Qct Qp Q e eligible L K (QaB Qp e n) := by
  simp only [integerEdgeKeep, Qct, QhL Qp Q hQp hQ e,
    Qar, QdY]
lemma QiI {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ Qav Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ)
    (h : ℕ) (t : SignedStep) (n : ℤ) :
    Qan Q Qai eligible (Qal Qp) L K
      (fun _ => Qar Qp L) h t n =
      QaX Qp Q e eligible L K t
        (QaB Qp e n) (QaB Qp e (n + t.displacement h)) := by
  unfold Qan QaX
  by_cases hq : t.padding ∈ Q
  · simp only [Qeh Qp hQp e t.padding (hQ hq) n,
      Qhm Qp Q hQp hQ e,
      Qdg Qp e n]
  · simp only [hq, false_and, ite_false]
lemma QhU {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    0 ≤ QaX Qp Q e eligible L K t S T := by
  unfold QaX
  split_ifs
  · exact div_nonneg (mul_nonneg hL (QbA _)) (by positivity)
  · exact le_rfl
lemma QhT {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hL : 0 ≤ L) :
    QaX Qp Q e eligible L K t S T ≤ L * Qai t.padding := by
  unfold QaX
  split_ifs
  · exact div_le_self (mul_nonneg hL (QbA _))
      (one_le_pow₀ (by norm_num))
  · exact mul_nonneg hL (QbA _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qb3 {R J : ℕ} (p : Fin R → Fin J → ℕ)
    (bits : BooleanCube (R * J)) : ℝ :=
  ∏ i : Fin R, ∏ j : Fin J,
    ((if bits (finProdFinEquiv (i, j)) then 1 else 0) - (p i j : ℝ)⁻¹)
lemma QfB {R J : ℕ} (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (bits : BooleanCube (R * J)) :
    |Qb3 p bits| ≤ 1 := by
  unfold Qb3
  simp only [abs_prod]
  apply prod_le_one
  · intro i _
    positivity
  · intro i _
    apply prod_le_one
    · intro j _
      exact abs_nonneg _
    · intro j _
      have hpos : (0 : ℝ) < p i j := by exact_mod_cast (hp i j).pos
      have hone : (1 : ℝ) ≤ p i j := by exact_mod_cast (hp i j).one_lt.le
      have hinv : (p i j : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hone
      cases bits (finProdFinEquiv (i, j)) <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · simpa only [zero_sub, abs_neg, abs_of_nonneg (inv_nonneg.mpr hpos.le)] using hinv
      · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (p i j : ℝ)⁻¹)]
        linarith [inv_nonneg.mpr hpos.le]
noncomputable def QaT {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) : ℝ :=
  (∏ i : Fin R, QaX Qp Q e eligible L K (step i)
    (S i.castSucc) (S i.succ)) * Qb3 p bits
lemma Qe5 {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (hL : 0 ≤ L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |QaT Qp Q e eligible L K step p S bits| ≤
      ∏ i : Fin R, L * Qai (step i).padding := by
  rw [QaT, abs_mul, abs_prod]
  calc
    _ ≤ (∏ i : Fin R, L * Qai (step i).padding) * 1 := by
      apply mul_le_mul _ (QfB p hp bits) (abs_nonneg _)
        (prod_nonneg (fun i _ => mul_nonneg hL (QbA _)))
      apply Finset.prod_le_prod
      · intro i _
        exact abs_nonneg _
      · intro i _
        rw [abs_of_nonneg (QhU Qp Q e eligible L K _ _ _ hL)]
        exact QhT Qp Q e eligible L K _ _ _ hL
    _ = _ := mul_one _
lemma Qe6 {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (hp : ∀ i j, (p i j).Prime) (hL : 4800 ≤ L) (hR : (R : ℝ) ≤ 4 * L)
    (hdeg : ∀ i, ((step i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J)) :
    |QaT Qp Q e eligible L K step p S bits| ≤ Real.exp (L ^ 4) := by
  have hLp : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLexp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hu (i : Fin R) : L * Qai (step i).padding ≤ Real.exp (401 * L) := by
    have hd : Qai (step i).padding ≤ Real.exp (400 * L) := by
      unfold Qai
      calc
        _ ≤ (Real.exp 4) ^ (step i).padding.primeFactors.card :=
          pow_le_pow_left₀ (by norm_num) hfour _
        _ = Real.exp ((step i).padding.primeFactors.card * 4) := by rw [Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hdeg i])
    calc
      _ ≤ Real.exp L * Real.exp (400 * L) :=
        mul_le_mul hLexp hd (QbA _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  apply (Qe5 Qp Q e eligible L K step p hp hLp S bits).trans
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (401 * L) :=
      Finset.prod_le_prod (fun i _ => mul_nonneg hLp (QbA _)) (fun i _ => hu i)
    _ = Real.exp ((R : ℝ) * (401 * L)) := by simp only [prod_const, card_univ,
      Fintype.card_fin, Real.exp_nat_mul]
    _ ≤ Real.exp (1604 * L ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hR (show 0 ≤ 401 * L by positivity)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh : 1604 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 1604 by linarith) (sq_nonneg L)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def wordVertexSite {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin (R + 1)) : ℤ :=
  n + Qac h ((List.ofFn step).take i.val)
lemma QjO {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin R) :
    wordVertexSite h step n i.succ =
      wordVertexSite h step n i.castSucc + (step i).displacement h := by
  unfold wordVertexSite
  rw [Qc6, Qc6]
  simp only [Fin.val_succ, Fin.val_castSucc, sum_range_succ]
  have he : QaN h (List.ofFn step) i.val = (step i).displacement h := by
    simp [QaN]
  rw [he]
  ring
lemma QiP {R m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ Qav Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ)
    (h : ℕ) (step : Fin R → SignedStep) (n : ℤ) :
    Qaa h
      (Qan Q Qai eligible (Qal Qp) L K
        (fun _ => Qar Qp L) h) n (List.ofFn step) =
      ∏ i : Fin R, QaX Qp Q e eligible L K (step i)
        (QaB Qp e (wordVertexSite h step n i.castSucc))
        (QaB Qp e (wordVertexSite h step n i.succ)) := by
  rw [Qa3]
  apply prod_congr rfl
  intro i _
  rw [QiI Qp Q hQp hQ e]
  change QaX Qp Q e eligible L K (step i)
      (QaB Qp e (wordVertexSite h step n i.castSucc))
      (QaB Qp e (wordVertexSite h step n i.castSucc + (step i).displacement h)) = _
  rw [← QjO]
noncomputable def Qbw {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (h : ℕ) (step : Fin R → SignedStep) (n : ℤ) :
    BooleanCube (R * J) := fun k =>
  let ij := finProdFinEquiv.symm k
  decide (((w ij.2 ij.1).val : ℤ) ∣ wordVertexSite h step n ij.1.castSucc)
lemma QjJ {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (i : Fin R) (j : Fin J) :
    Qbw w h step n (finProdFinEquiv (i, j)) =
      decide (((w j i).val : ℤ) ∣ wordVertexSite h step n i.castSucc) :=
  congrArg (fun ij : Fin R × Fin J =>
    decide (((w ij.2 ij.1).val : ℤ) ∣ wordVertexSite h step n ij.1.castSucc))
    ((finProdFinEquiv : Fin R × Fin J ≃ Fin (R * J)).symm_apply_apply (i, j))
lemma QfC {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (h : ℕ) (n : ℤ) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    Qaa h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) =
      Qb3 (fun i j => (w j i).val) (Qbw w h step n) := by
  dsimp only
  rw [Qa3]
  unfold Qb3
  apply prod_congr rfl
  intro i _
  rw [Qdo w i hprime hdisjoint]
  apply prod_congr rfl
  intro j _
  simp only [QjJ, decide_eq_true_eq]
  rfl
lemma Qe8 {J R m : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset ℕ) (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ Qav Qp)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (h : ℕ) (n : ℤ) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    QaT Qp Q e eligible L K step (fun i j => (w j i).val)
      (fun i => QaB Qp e (wordVertexSite h step n i))
      (Qbw w h step n) =
    Qaa h
      (Qan Q Qai eligible (Qal Qp) L K
        (fun _ => Qar Qp L) h) n (List.ofFn step) *
      Qaa h (fun t n => centeredTuple t.tuple.primeFactors n) n (List.ofFn step) := by
  dsimp only
  rw [QaT, QiP Qp Q hQp hQ e,
    QfC w forward padding hprime hdisjoint]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev ActualWordInput {h J M : ℕ} (data : Qab h J M)
    (s R m : ℕ) :=
  (Fin (R + 1) × Fin m) ⊕
    ((Fin R × Fin J) ⊕ (Fin (R + 1) × Fin (Fintype.card (QaI data.pairs h s))))
noncomputable def Qcl {h J M : ℕ} (data : Qab h J M)
    (s R m : ℕ) : ActualWordInput data s R m ≃ Fin (Fintype.card (ActualWordInput data s R m)) :=
  Fintype.equivFin _
noncomputable def QbO {h J M R m : ℕ} (data : Qab h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) :
    Fin (Fintype.card (ActualWordInput data s R m)) → ↥(data.P ∪ data.Q) × ℤ := fun i =>
  match (Qcl data s R m).symm i with
  | .inl (r, j) => (⟨(e j).val, mem_union_right _ (e j).property⟩, wordVertexSite h step 0 r)
  | .inr (.inl (r, j)) => (label (r, j), wordVertexSite h step 0 r.castSucc)
  | .inr (.inr (r, j)) =>
      ((data.prohibitedLiteral s j).1, wordVertexSite h step 0 r + (data.prohibitedLiteral s j).2)
noncomputable def Qb2 {h J M : ℕ} (data : Qab h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin m) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  Qcl data s R m (.inl (r, j))
noncomputable def Qb1 {h J M : ℕ} (data : Qab h J M)
    (s R m : ℕ) (k : Fin (R * J)) : Fin (Fintype.card (ActualWordInput data s R m)) :=
  Qcl data s R m (.inr (.inl (finProdFinEquiv.symm k)))
noncomputable def QbN {h J M : ℕ} (data : Qab h J M)
    (s R m : ℕ) (r : Fin (R + 1)) (j : Fin (Fintype.card (QaI data.pairs h s))) :
    Fin (Fintype.card (ActualWordInput data s R m)) :=
  Qcl data s R m (.inr (.inr (r, j)))
noncomputable def Qbo {h J M R m : ℕ} (data : Qab h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) :
    BooleanCube (Fintype.card (ActualWordInput data s R m)) :=
  QaL (Qas (data.P ∪ data.Q))
    (Qa2 (data.P ∪ data.Q) (QbO data s e step label))
    (Qcu (data.P ∪ data.Q) (QbO data s e step label))
    (fun j => (n : ZMod (Qas (data.P ∪ data.Q) j)))
lemma Qfb {h J M R m : ℕ} (data : Qab h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) (r : Fin (R + 1)) (j : Fin m) :
    Qbo data s e step label n (Qb2 data s R m r j) =
      decide (((e j).val : ℤ) ∣ wordVertexSite h step n r) := by
  rw [Qbo, QcN]
  simp only [QbO, Qb2, Equiv.symm_apply_apply, wordVertexSite,
    zero_add]
  rfl
lemma Qe3 {h J M R m : ℕ} (data : Qab h J M)
    (s : ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q)) (n : ℤ) (r : Fin (R + 1))
    (j : Fin (Fintype.card (QaI data.pairs h s))) :
    Qbo data s e step label n (QbN data s R m r j) =
      QbH data.pairs h s (wordVertexSite h step n r) j := by
  rw [Qbo, QcN]
  simp only [QbO, QbN, Equiv.symm_apply_apply,
    Qab.prohibitedLiteral, QbH, wordVertexSite, zero_add,
    add_assoc]
lemma Qfa {h J M R m : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (s : ℕ) (e : Fin m ≃ data.Q)
    (w : Qad J R P) (step : Fin R → SignedStep)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) (n : ℤ) (k : Fin (R * J)) :
    Qbo data s e step label n (Qb1 data s R m k) =
      Qbw w h step n k := by
  rw [Qbo, QcN]
  simp only [QbO, Qb1, Equiv.symm_apply_apply]
  simp only [hlabel, Qbw, wordVertexSite, zero_add]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qem (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (n : ℤ) (u v : List SignedStep) :
    Qaa h weight n (u ++ v) =
      Qaa h weight n u *
        Qaa h weight (n + Qac h u) v := by
  induction u generalizing n with
  | nil => simp [Qaa]
  | cons t u ih =>
      simp only [List.cons_append, Qaa, ih, Qa4]
      rw [← add_assoc]
      ring
lemma Qi7 (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (n : ℤ) (w : List SignedStep) :
    Qaa h weight (n + Qac h w) (reverseWord w) =
      Qaa h weight n w := by
  induction w generalizing n with
  | nil => simp [Qaa]
  | cons t w ih =>
      rw [Qa4, Qej, Qem]
      rw [show n + (t.displacement h + Qac h w) =
        (n + t.displacement h) + Qac h w by ring, ih]
      rw [Qc5]
      have he : n + t.displacement h + Qac h w + -Qac h w =
          n + t.displacement h := by ring
      rw [he]
      simp only [Qaa, hflip, mul_one]
      ring
theorem Qi1 (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (n : ℤ) (u v : List SignedStep)
    (hend : Qac h u = Qac h v) :
    Qaa h weight n u * Qaa h weight n v =
      Qaa h weight n (u ++ reverseWord v) := by
  rw [Qem, hend, Qi7 h weight hflip]
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
variable {D V : Type*}
noncomputable def integerStepMask (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (e : D × (Q × Bool)) (x : D × ℤ) : ℝ :=
  if x.1 ≠ e.1 ∧ gate e.1 x.2 (Qaf Q tuple h e x).2 ∧
    Qaf Q tuple h e x ∈ Set.range embed then 1 else 0
noncomputable def integerPathMask (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop) :
    {k : ℕ} → D × ℤ → (Fin k → D × (Q × Bool)) → ℝ
  | 0, _, _ => 1
  | _k + 1, x, w =>
      integerStepMask embed Q tuple h gate (w 0) x *
        integerPathMask embed Q tuple h gate (Qaf Q tuple h (w 0) x) (Fin.tail w)
lemma Qcr (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    {k : ℕ} (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    integerPathMask embed Q tuple h gate x w = 0 ∨
      integerPathMask embed Q tuple h gate x w = 1 := by
  induction k generalizing x with
  | zero => exact Or.inr rfl
  | succ k ih =>
      simp only [integerPathMask, integerStepMask]
      split_ifs
      · simpa only [one_mul] using ih (Qaf Q tuple h (w 0) x) (Fin.tail w)
      · exact Or.inl (zero_mul _)
variable [Fintype V] [DecidableEq D]
end TPC
end OAI
namespace OAI
namespace TPC
variable {D : Type*}
theorem QdN (Q : Finset ℕ) (tuple : D → ℕ)
    (hinj : Function.Injective tuple) (k : ℕ) :
    Function.Injective (integerStepWord (D := D) Q tuple (k := k)) := by
  intro a b hab
  have hs : (fun i => SignedStep.mk (a i).2.2 (tuple (a i).1) (a i).2.1.val) =
      (fun i => SignedStep.mk (b i).2.2 (tuple (b i).1) (b i).2.1.val) := by
    apply List.ofFn_injective
    simpa only [integerStepWord, List.map_ofFn, Function.comp_def] using hab
  funext i
  apply Prod.ext
  · exact hinj (congrArg SignedStep.tuple (congrFun hs i))
  · apply Prod.ext
    · exact Subtype.ext (congrArg SignedStep.padding (congrFun hs i))
    · exact congrArg SignedStep.forward (congrFun hs i)
def Qah (Q : Finset ℕ) (tuple : D → ℕ) {k : ℕ}
    (a : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) : List SignedStep :=
  integerStepWord Q tuple a.1 ++ reverseWord (integerStepWord Q tuple a.2)
theorem Qhl (Q : Finset ℕ) (tuple : D → ℕ)
    (hinj : Function.Injective tuple) (k : ℕ) :
    Function.Injective (Qah (D := D) Q tuple (k := k)) := by
  intro a b hab
  have hlen (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).length = k := by
    simp only [integerStepWord, List.length_map, List.length_ofFn]
  have htake (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).take k =
      integerStepWord Q tuple w := by
    simpa only [hlen] using (List.take_length (l := integerStepWord Q tuple w))
  have hdrop (w : Fin k → D × (Q × Bool)) : (integerStepWord Q tuple w).drop k = [] := by
    simpa only [hlen] using (List.drop_length (l := integerStepWord Q tuple w))
  apply Prod.ext
  · apply QdN Q tuple hinj k
    have he := congrArg (List.take k) hab
    simpa only [Qah, List.take_append, hlen, Nat.sub_self,
      List.take_zero, List.append_nil, htake] using he
  · apply QdN Q tuple hinj k
    have he := congrArg (List.drop k) hab
    have hr : reverseWord (integerStepWord Q tuple a.2) =
        reverseWord (integerStepWord Q tuple b.2) := by
      simpa only [Qah, List.drop_append, hlen, Nat.sub_self,
        List.drop_zero, hdrop, List.nil_append] using he
    simpa only [Qel] using congrArg reverseWord hr
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
variable {D V : Type*}
noncomputable def vertexIndicator (keep : ℤ → Prop) (n : ℤ) : ℝ :=
  if keep n then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
variable {D V : Type*}
lemma Qeo (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (c n : ℤ) (w : List SignedStep) :
    Qaa h (fun t z => weight t (z + c)) n w =
      Qaa h weight (n + c) w := by
  induction w generalizing n with
  | nil => rfl
  | cons t w ih =>
      simp only [Qaa, ih]
      rw [show n + t.displacement h + c = n + c + t.displacement h by ring]
noncomputable def Qap (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (e : D × (Q × Bool)) (x : D × ℤ) : ℝ :=
  if x.1 ≠ e.1 ∧ gate e.1 x.2 (Qaf Q tuple h e x).2 then
    weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0
variable [Fintype V] [DecidableEq D]
lemma QiQ (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) (e : D × (Q × Bool)) (x : D × ℤ) :
    QaZ embed (Qaf Q tuple h)
      (Qap Q tuple h gate weight) e x =
      integerStepMask embed Q tuple h gate e x *
        weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 := by
  by_cases hc : x.1 ≠ e.1
  · by_cases hg : gate e.1 x.2 (Qaf Q tuple h e x).2
    · by_cases hr : Qaf Q tuple h e x ∈ Set.range embed
      · simp [QaZ, Qap, integerStepMask, hc, hg, hr]
      · simp [QaZ, integerStepMask, hr]
    · simp [QaZ, Qap, integerStepMask, hc, hg]
  · simp [QaZ, Qap, integerStepMask, hc]
theorem Qca (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool)) :
    shiftWordWeight embed (Qaf Q tuple h)
      (Qap Q tuple h gate weight) x w =
      integerPathMask embed Q tuple h gate x w *
        Qaa h weight x.2 (integerStepWord Q tuple w) := by
  induction k generalizing x with
  | zero => simp [shiftWordWeight, integerPathMask, integerStepWord, Qaa]
  | succ k ih =>
      rw [shiftWordWeight, QiQ, ih]
      simp only [integerPathMask, integerStepWord, List.ofFn_succ, List.map_cons, Qaa]
      dsimp only [Qaf, Fin.tail_def]
      ring
theorem QcM (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (c : ℤ) {k : ℕ} (x : D × ℤ) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (Qaf Q tuple h) x a =
      shiftWordEnd (Qaf Q tuple h) x b) :
    shiftWordWeight embed (Qaf Q tuple h)
        (Qap Q tuple h gate (fun t n => weight t (n + c))) x a *
      shiftWordWeight embed (Qaf Q tuple h)
        (Qap Q tuple h gate (fun t n => weight t (n + c))) x b =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        Qaa h weight (x.2 + c) (Qah Q tuple (a, b)) := by
  have he := congrArg (fun y : D × ℤ => y.2) hend
  rw [Qcs, Qcs] at he
  have hd : Qac h (integerStepWord Q tuple a) =
      Qac h (integerStepWord Q tuple b) := by omega
  rw [Qca, Qca,
    Qeo, Qeo]
  unfold Qah
  rw [← Qi1 h weight hflip (x.2 + c) _ _ hd]
  ring
noncomputable def Qao (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (t : SignedStep) (n : ℤ) : ℝ :=
  vertexIndicator keep n *
    Qay Q u (eligible t.tuple) g (center t.tuple) L K
      (extra t.tuple) h t n * vertexIndicator keep (n + t.displacement h)
lemma QdU (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (t : SignedStep) (n : ℤ) :
    Qao Q u eligible g center L K extra h keep
      t.flip (n + t.displacement h) =
      Qao Q u eligible g center L K extra h keep t n := by
  unfold Qao
  rw [Qjl, SignedStep.Qgn]
  rw [show n + t.displacement h + -t.displacement h = n by ring]
  dsimp only [SignedStep.flip]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QjN {R : ℕ} (h : ℕ) (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : Qac h (List.ofFn step) = 0) :
    wordVertexSite h step n (Fin.last R) = wordVertexSite h step n 0 := by
  simp [wordVertexSite, List.take_of_length_le (by simp : (List.ofFn step).length ≤ R), hclosed]
lemma Qdr {R : ℕ} (hR : 0 < R) (h : ℕ)
    (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : Qac h (List.ofFn step) = 0) (keep : ℤ → Prop) :
    (∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)) ↔
      ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) := by
  constructor
  · intro hi i
    by_cases hb : i.val < R
    · have he : (⟨i.val, hb⟩ : Fin R).castSucc = i := Fin.ext rfl
      simpa only [he] using hi ⟨i.val, hb⟩
    · have he : i = Fin.last R := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [he, QjN h step n hclosed]
      exact hi ⟨0, hR⟩
  · intro hi i
    exact hi i.castSucc
lemma QfP {R : ℕ} (hR : 0 < R) (h : ℕ)
    (step : Fin R → SignedStep) (n : ℤ)
    (hclosed : Qac h (List.ofFn step) = 0) (keep : ℤ → Prop) :
    Qaa h (fun _ z => vertexIndicator keep z) n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then 1 else 0 := by
  rw [Qa3]
  change (∏ i : Fin R, vertexIndicator keep (wordVertexSite h step n i.castSucc)) = _
  by_cases hv : ∀ i : Fin R, keep (wordVertexSite h step n i.castSucc)
  · have hv' := (Qdr hR h step n hclosed keep).mp hv
    simp [vertexIndicator, hv, hv']
  · have hv' : ¬∀ i : Fin (R + 1), keep (wordVertexSite h step n i) :=
      fun hh => hv ((Qdr hR h step n hclosed keep).mpr hh)
    rw [if_neg hv']
    obtain ⟨i, hi⟩ := not_forall.mp hv
    exact prod_eq_zero (mem_univ i) (by simp [vertexIndicator, hi])
lemma QfL {J R m : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Qp Q : Finset ℕ) (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ Qav Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → ℕ → Prop) (L K : ℝ) (h : ℕ) (n : ℤ)
    (hR : 0 < R) (hclosed : Qac h (columnTupleWord w forward padding) = 0)
    (keep : ℤ → Prop) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    Qaa h
      (Qao Q Qai eligible (Qal Qp)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => Qar Qp L) h keep)
      n (List.ofFn step) =
      if ∀ i : Fin (R + 1), keep (wordVertexSite h step n i) then
        QaT Qp Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val)
          (fun i => QaB Qp e (wordVertexSite h step n i)) (Qbw w h step n)
      else 0 := by
  dsimp only
  rw [show Qao Q Qai eligible (Qal Qp)
      (fun d => centeredTuple d.primeFactors) L K (fun _ => Qar Qp L) h keep =
      fun t z => vertexIndicator keep z *
        Qay Q Qai (eligible t.tuple) (Qal Qp)
          (centeredTuple t.tuple.primeFactors) L K (Qar Qp L) h t z *
        vertexIndicator keep (z + t.displacement h) from rfl]
  rw [Qdp hR h _ n hclosed _ _
    (fun z => by unfold vertexIndicator; split_ifs <;> simp)]
  rw [Qdq Q Qai (fun t => eligible t.tuple)
    (Qal Qp) (fun t => centeredTuple t.tuple.primeFactors) L K
    (fun _ => Qar Qp L) h n
    (List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)))
    (QeW Qp)
    (fun t q _ z => QcF t.tuple.primeFactors h t.tuple
      (fun p hp => (Nat.mem_primeFactors.mp hp).2.1) q z) hclosed]
  rw [← Qe8 w forward padding hprime hdisjoint Qp Q hQp hQ e]
  rw [QfP hR h _ n hclosed keep]
  split_ifs <;> simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QhS {m : ℕ} (Qp Q : Finset ℕ)
    (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop) (L K : ℝ) (t : SignedStep)
    (S T : Finset (Fin m)) (hn : QaX Qp Q e eligible L K t S T ≠ 0) :
    (S.card : ℝ) ≤ 400 * Real.log L ∧ (T.card : ℝ) ≤ 400 * Real.log L := by
  unfold QaX at hn
  split_ifs at hn with hh
  · exact ⟨hh.2.2.2.1.2, hh.2.2.2.2.2⟩
  · contradiction
lemma Qfd {R : ℕ} (hR : 0 < R)
    (P : Fin (R + 1) → Prop) (hP : ∀ i : Fin R, P i.castSucc ∧ P i.succ) :
    ∀ i, P i := by
  cases R with
  | zero => omega
  | succ R =>
    intro i
    by_cases hi : i.val < R + 1
    · have he : (⟨i.val, hi⟩ : Fin (R + 1)).castSucc = i := Fin.ext rfl
      simpa only [he] using (hP ⟨i.val, hi⟩).1
    · have he : (Fin.last R).succ = i := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      simpa only [he] using (hP (Fin.last R)).2
lemma Qe7 {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hn : QaT Qp Q e eligible L K step p S bits ≠ 0) :
    ∀ i, ((S i).card : ℝ) ≤ 400 * Real.log L := by
  have hprod : (∏ i : Fin R, QaX Qp Q e eligible L K (step i)
      (S i.castSucc) (S i.succ)) ≠ 0 := (mul_ne_zero_iff.mp hn).1
  apply Qfd hR
  intro i
  apply QhS Qp Q e eligible L K (step i)
  exact (prod_ne_zero_iff.mp hprod) i (mem_univ i)
lemma Qe9 {R J m : ℕ}
    (Qp Q : Finset ℕ) (e : Fin m ≃ Qp) (eligible : SignedStep → ℕ → Prop)
    (L K : ℝ) (step : Fin R → SignedStep) (p : Fin R → Fin J → ℕ)
    (S : Fin (R + 1) → Finset (Fin m)) (bits : BooleanCube (R * J))
    (hR : 0 < R) (hL : 1 ≤ L) :
    (if ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊
      then QaT Qp Q e eligible L K step p S bits else 0) =
      QaT Qp Q e eligible L K step p S bits := by
  by_cases hn : QaT Qp Q e eligible L K step p S bits = 0
  · simp [hn]
  · have hcard := Qe7 Qp Q e eligible L K step p S bits hR hn
    have hm : ∀ i, (S i).card ≤ ⌊400 * Real.log L⌋₊ := fun i =>
      (Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.log_nonneg hL))).mpr (hcard i)
    exact if_pos hm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qck {h J M R m : ℕ} (data : Qab h J M)
    (s : ℕ) (Q : Finset ℕ) (e : Fin m ≃ data.Q) (step : Fin R → SignedStep)
    (p : Fin R → Fin J → ℕ) (eligible : ℕ → ℕ → Prop) (L K : ℝ)
    (x : BooleanCube (Fintype.card (ActualWordInput data s R m))) : ℝ :=
  let S := fun r => activeState (fun i => x (Qb2 data s R m r i))
  if (∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊) ∧
      (Qba data.pairs h s (QbN data s R m)).eval x = true
    then QaT data.Q Q e (fun t => eligible t.tuple) L K step p S
      (fun k => x (Qb1 data s R m k))
    else 0
lemma Qe4 {h J M R m : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (s : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ Qav data.Q) (e : Fin m ≃ data.Q)
    (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (eligible : ℕ → ℕ → Prop) (L K : ℝ) (hL : 1 ≤ L) (n : ℤ)
    (hR : 0 < R) (hclosed : Qac h (columnTupleWord w forward padding) = 0) :
    let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
    Qck data s Q e step (fun i j => (w j i).val) eligible L K
      (Qbo data s e step label n) =
    Qaa h
      (Qao Q Qai eligible (Qal data.Q)
        (fun d => centeredTuple d.primeFactors) L K (fun _ => Qar data.Q L)
        h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z))
      n (List.ofFn step) := by
  dsimp only
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let x := Qbo data s e step label n
  have hS (r : Fin (R + 1)) :
      activeState (fun i => x (Qb2 data s R m r i)) =
        QaB data.Q e (wordVertexSite h step n r) := by
    unfold QaB
    congr 1
    funext i
    exact Qfb data s e step label n r i
  have hbits : (fun k => x (Qb1 data s R m k)) = Qbw w h step n :=
    funext (Qfa data s e w step label hlabel n)
  have hmask : (Qba data.pairs h s
      (QbN data s R m)).eval x = true ↔
      ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (wordVertexSite h step n r) :=
    Qir data.pairs h s data.Qc3 _ _ x
      (Qe3 data s e step label n)
  rw [QfL w forward padding hprime hdisjoint data.Q Q
    data.primeQ hQ e eligible L K h n hR hclosed]
  change Qck data s Q e step (fun i j => (w j i).val) eligible L K x = _
  simp only [Qck, hS, hbits, hmask]
  let S := fun r => QaB data.Q e (wordVertexSite h step n r)
  let coeff := QaT data.Q Q e (fun t => eligible t.tuple) L K step
    (fun i j => (w j i).val) S (Qbw w h step n)
  have ht : (if ∀ r, (S r).card ≤ ⌊400 * Real.log L⌋₊ then coeff else 0) = coeff :=
    Qe9 data.Q Q e (fun t => eligible t.tuple) L K step
      (fun i j => (w j i).val) S _ hR hL
  dsimp only [S, coeff, step] at ht ⊢
  by_cases hm : ∀ r, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
      (wordVertexSite h (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)) n r)
  · simpa [hm] using ht
  · simp [hm]
end TPC
end OAI
namespace OAI
namespace TPC
lemma QjE {R n t M : ℕ} (L : ℝ)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2)
    (hf : ∀ b : (Fin R → QaD n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) :
    (∑ b : (Fin R → QaD n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤ Real.exp (L ^ 5) := by
  have hLp : 0 ≤ L := by linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ht' : (2 : ℝ) ^ t ≤ Real.exp (L ^ 2) := by
    calc
      _ ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) htwo t
      _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr ht
  apply (QjF f (Real.exp (L ^ 4)) (Real.exp_pos _).le hf).trans
  calc
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 2) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (QeL L n M R hL hn hM hR) ht'
          (by positivity) (by positivity)) (by positivity)
    _ = Real.exp (2 * L ^ 4 + L ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num)
      have h45 : 3 * L ^ 4 ≤ L ^ 5 := by
        calc
          _ ≤ L * L ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hLp _)
          _ = _ := by ring
      linarith
lemma QjD {R n t m : ℕ} (L : ℝ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2) (hc : (c.size : ℝ) ≤ Real.exp (L ^ 3)) :
    ((Qbb qindex pindex S bits c).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [QjC]
  push_cast
  have hLp : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hEL : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hE1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp_iff.mpr hLp
  have hE8 : (8 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hR' : (R : ℝ) * (1 + n) ≤ Real.exp (3 * L) := by
    calc
      _ ≤ (4 * L) * (2 * Real.exp L) :=
        mul_le_mul hR (by linarith) (by positivity) (by positivity)
      _ ≤ 8 * (Real.exp L * Real.exp L) := by nlinarith [Real.exp_pos L]
      _ ≤ Real.exp L * (Real.exp L * Real.exp L) :=
        mul_le_mul_of_nonneg_right hE8 (by positivity)
      _ = Real.exp (3 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hL3 : 3 * L ≤ L ^ 3 := by nlinarith
  have hE3 : Real.exp (3 * L) ≤ Real.exp (L ^ 3) := Real.exp_le_exp.mpr hL3
  have ht' : (t : ℝ) ≤ Real.exp (L ^ 3) := by
    calc
      _ ≤ L ^ 2 := ht
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ Real.exp (L ^ 3) := by linarith [Real.add_one_le_exp (L ^ 3)]
  have hE4 : (4 : ℝ) ≤ Real.exp (L ^ 3) := by
    linarith [Real.add_one_le_exp (L ^ 3)]
  have h36 : 2 * L ^ 3 ≤ L ^ 6 := by
    have h3 : 2 ≤ L ^ 3 := by nlinarith
    nlinarith [sq_nonneg (L ^ 3 - 1)]
  calc
    _ ≤ 4 * Real.exp (L ^ 3) := by linarith [hR'.trans hE3]
    _ ≤ Real.exp (L ^ 3) * Real.exp (L ^ 3) :=
      mul_le_mul_of_nonneg_right hE4 (by positivity)
    _ = Real.exp (2 * L ^ 3) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr h36
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem Qat.QgY
    (hBr : Qat) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (c : AC0Circuit Ninput),
      (∀ b : (Fin R → QaD n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := QaL s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hscalar⟩ := hBr.QgR 1 (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a N hN
  let circuits := fun b : (Fin R → QaD n M) × BooleanCube t =>
    Qbb qindex pindex (fun r => (b.1 r).val) b.2 c
  let coeff := fun b : (Fin R → QaD n M) × BooleanCube t =>
    f (fun r => (b.1 r).val) b.2
  have hb := hscalar m s hm hmexp hcop hs _ Ninput coord test circuits coeff
    (fun b => QjB qindex pindex _ _ c hc)
    (fun b => QjD L qindex pindex _ _ c (by linarith) hn hR ht hsize)
    (by simpa only [one_mul] using QjE L f hL hn hM hR ht hf)
    a N hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if (∀ r, (activeState (fun i => QaL s coord test z (qindex r i))).card ≤ M) ∧
          c.eval (QaL s coord test z) = true
        then f (fun r => activeState (fun i => QaL s coord test z (qindex r i)))
          (fun i => QaL s coord test z (pindex i)) else 0) =
      ∑ b : (Fin R → QaD n M) × BooleanCube t, coeff b *
        eventIndicator (Qax s coord test (circuits b)) z :=
    QjG M qindex pindex f c (QaL s coord test z)
  dsimp only
  simpa only [← hexpand] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
local instance QjQ {h J M : ℕ} (data : Qab h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (Qas (data.P ∪ data.Q) i) :=
  ⟨(QbU _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
lemma Qab.residue_average_canonical {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (F : (∀ i, ZMod (Qas (data.P ∪ data.Q) i)) → ℝ) :
    (data.residueLaw B hB).average
      (fun x => F (fun i => (x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val)) =
      uniformAverage F := by
  unfold Qab.residueLaw
  rw [FiniteLaw.Qhe (Fintype.equivFin ↥(data.P ∪ data.Q)).symm]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact QjA B (Qas (data.P ∪ data.Q))
    (fun i => (data.prime _).pos) (fun i => hB _ ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i).property) F
lemma Qab.canonical_origin {h J M B : ℕ}
    (data : Qab h J M) (x : ↥(data.P ∪ data.Q) → Fin B) :
    (fun i => (data.residueOrigin x : ZMod (Qas (data.P ∪ data.Q) i))) =
      (fun i => ((x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val :
        ZMod (Qas (data.P ∪ data.Q) i))) := by
  funext i
  exact data.Qbu x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
local instance QjW {h J M : ℕ} (data : Qab h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (Qas (data.P ∪ data.Q) i) :=
  ⟨(QbU _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
lemma Qab.pair_primeFactors_card {h J M : ℕ}
    (data : Qab h J M) (dq : ℕ × ℕ) (hdq : dq ∈ data.pairs) :
    (dq.2 * dq.1).primeFactors.card ≤ J + M := by
  rw [Nat.primeFactors_mul (data.padding_squarefree _ hdq).ne_zero
    (data.tuple_squarefree _ hdq).ne_zero]
  have hh := card_union_le dq.2.primeFactors dq.1.primeFactors
  rw [data.tuple_card _ hdq] at hh
  have hq := data.padding_card _ hdq
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qbf {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (i : ℕ) : ℕ :=
  if hi : i < R then columnTuple w ⟨i, hi⟩ else 1
def QcH {R : ℕ} (forward : Fin R → Bool) (i : ℕ) : Bool :=
  if hi : i < R then forward ⟨i, hi⟩ else false
def Qcj {J R : ℕ} {P : Fin J → Finset ℕ}
    (h : ℕ) (forward : Fin R → Bool) (w : Qad J R P)
    (i : ℕ) (n : ℤ) (q : ℕ) : ℤ :=
  n + (SignedStep.mk (QcH forward i) (Qbf w i) q).displacement h
lemma Qdt {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qad J R P) (i : Fin R) :
    Qbf w i.val = columnTuple w i := by
  simp only [Qbf, i.isLt, dite_true, Fin.eta]
lemma QfT {R : ℕ} (forward : Fin R → Bool) (i : Fin R) :
    QcH forward i.val = forward i := by
  simp only [QcH, i.isLt, dite_true, Fin.eta]
theorem QiS {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (w : Qad J (2 * k) P) (forward : Fin (2 * k) → Bool)
    (q : Fin (2 * k) → Q) (n : ℤ) :
    Qaa h
      (Qan Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
      n (columnTupleWord w forward (fun i => (q i).val)) ≤
      QbI Q u (fun w i => eligible (Qbf w i)) g L K
        (fun w i => extra (Qbf w i)) (Qcj h forward) n w q := by
  rw [QiG Q u _ g L K _ _ h n w forward q]
  · unfold columnTupleWord
    rw [Qa3]
    apply Finset.prod_le_prod
    · intro i _
      exact QcS Q u _ g L K _ h hL hu _ _
    · intro i _
      simp only [Qdt]
      exact QiJ Q u _ g L K _ h hL hu _ _
  · intro i z
    simp only [Qcj, QfT, Qdt]
noncomputable def columnCrudeCap {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (a : Qad J R P × (Fin R → Q)) : ℝ :=
  ∏ i, L * Qaz (a.2 i).val
lemma Qds {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (hL : 0 ≤ L) (a : Qad J R P × (Fin R → Q)) :
    0 ≤ columnCrudeCap L a := by
  unfold columnCrudeCap Qaz
  positivity
theorem QfS {J R S T : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L : ℝ) (hL : 0 ≤ L) (a : Qad J R P × (Fin R → Q)) (hST : S ≤ T) :
    columnCrudeCap L a * 2 ^ S ≤ Qbg R T (fun i => (a.2 i).val) L 1 := by
  unfold Qbg
  rw [one_mul, mul_comm (2 ^ T)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hST) (Qds L hL a)
theorem QfR {J R S : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (L Cs : ℝ) (a : Qad J R P × (Fin R → Q))
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hR : (R : ℝ) ≤ 2 * L)
    (hS : (S : ℝ) ≤ Cs * L * Real.log L)
    (hq : ∀ i, (((a.2 i).val).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    columnCrudeCap L a * 2 ^ S ≤ Real.exp ((Cs + 402) * L * (Real.log L) ^ 2) := by
  have hb := Qga R S (fun i => (a.2 i).val) L 1 0 Cs
    hL hlog hR hS (by norm_num) (by simp) hq
  simpa only [Qbg, columnCrudeCap, one_mul, zero_add, mul_comm] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbj (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) : Fin B :=
  ⟨((x.val : ZMod p) + (c : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩
lemma Qes (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) :
    ((Qbj B p hpB c x).val : ZMod p) = (x.val : ZMod p) + (c : ZMod p) := by
  exact ZMod.natCast_zmod_val _
theorem Qjz (B p : ℕ) [NeZero p] (hp : 0 < p) (hpB : p ≤ B)
    (c : ℤ) (y : Fin B) :
    (QaQ B p hp hpB).probability
      (fun x => Qbj B p hpB c x = y) =
      (QaQ B p hp hpB).weight y := by
  by_cases hy : y.val < p
  · have he (x : Fin B) : Qbj B p hpB c x = y ↔
        (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p) := by
      rw [eq_sub_iff_add_eq]
      constructor
      · intro hxy
        rw [← Qes B p hpB c x, hxy]
      · intro hxy
        apply Fin.ext
        have hv := congrArg ZMod.val hxy
        simpa only [Qbj, ZMod.val_natCast_of_lt hy] using hv
    have heq : (fun x => Qbj B p hpB c x = y) =
        (fun x : Fin B => (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p)) :=
      funext (fun x => propext (he x))
    rw [heq, Qey, Qc1 B p hp hpB y hy]
  · have hn (x : Fin B) : Qbj B p hpB c x ≠ y := by
      intro hxy
      have hx : (Qbj B p hpB c x).val < p := ZMod.val_lt _
      exact hy (hxy ▸ hx)
    simp [FiniteLaw.probability, FiniteLaw.average, hn, QaQ, hy]
theorem Qhf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B) (c : ℤ)
    (f : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => QaQ B (p i) (hp i) (hpB i))).average
      (fun x => f (fun i => Qbj B (p i) (hpB i) c (x i))) =
    (FiniteLaw.independent (fun i => QaQ B (p i) (hp i) (hpB i))).average f := by
  exact FiniteLaw.Qhc _ _ _
    (fun i y => Qjz B (p i) (hp i) (hpB i) c y) f
theorem Qab.residue_average_translate {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : ℤ → ℝ)
    (hf : ∀ n m, (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
      f n = f m) (c : ℤ) :
    (data.residueLaw B hB).average (fun x => f (data.residueOrigin x + c)) =
      (data.residueLaw B hB).average (fun x => f (data.residueOrigin x)) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  let translate (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :=
    Qbj B p.val (hB _ p.property) c (x p)
  calc
    _ = (data.residueLaw B hB).average (fun x => f (data.residueOrigin (translate x))) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      apply hf
      intro p
      rw [Int.cast_add, data.Qbu, data.Qbu]
      exact (Qes B p.val (hB _ p.property) c (x p)).symm
    _ = _ := Qhf B (fun p : ↥(data.P ∪ data.Q) => p.val)
      (fun p => (data.prime p).pos) (fun p => hB _ p.property) c
      (fun x => f (data.residueOrigin x))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfA (P : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ P, (n : ZMod p) = (m : ZMod p)) :
    centeredTuple P n = centeredTuple P m := by
  unfold centeredTuple
  apply prod_congr rfl
  intro p hp
  have he : (p : ℤ) ∣ n ↔ (p : ℤ) ∣ m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]
  simp only [he]
lemma Qab.prohibitedSite_congr {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s : ℕ) (n m : ℤ)
    (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) m := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  let x (p : ↥(data.P ∪ data.Q)) : Fin B :=
    ⟨(n : ZMod p.val).val, (ZMod.val_lt _).trans_le (hB _ p.property)⟩
  have hn (p : ↥(data.P ∪ data.Q)) : (n : ZMod p.val) = ((x p).val : ZMod p.val) :=
    (ZMod.natCast_zmod_val _).symm
  exact (data.QdF s B x n hn).symm.trans
    (data.QdF s B x m (fun p => (hnm p).symm.trans (hn p)))
lemma QhB {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (t : SignedStep) (htuple : t.tuple.primeFactors ⊆ data.P) (n m : ℤ)
    (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t n =
    Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t m := by
  have hQ : ∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p) :=
    fun p hp => hnm ⟨p, mem_union_right _ hp⟩
  have hshift : ∀ p : ↥(data.P ∪ data.Q),
      ((n + t.displacement h : ℤ) : ZMod p.val) =
        ((m + t.displacement h : ℤ) : ZMod p.val) := by
    intro p
    simp only [Int.cast_add, hnm p]
  have hkeep (a b : ℤ) (hab : ∀ p ∈ data.Q, (a : ZMod p) = (b : ZMod p)) :
      integerEdgeKeep Q u (eligible t.tuple) g L K (extra t.tuple) a ↔
        integerEdgeKeep Q u (eligible t.tuple) g L K (extra t.tuple) b := by
    unfold integerEdgeKeep
    rw [Qd1 data.Q Q u (eligible t.tuple) g hsq hpool a b hab
      (hg a b hab), hextra t.tuple a b hab]
  have hcenter : centeredTuple t.tuple.primeFactors n = centeredTuple t.tuple.primeFactors m :=
    QfA _ n m
      (fun p hp => hnm ⟨p, mem_union_left _ (htuple hp)⟩)
  have hperiod : ∀ q ∈ Q, ∀ z,
      centeredTuple t.tuple.primeFactors (z + (h * q * t.tuple : ℕ)) =
        centeredTuple t.tuple.primeFactors z :=
    fun q _ z => QcF _ h t.tuple
      (fun p hp => (Nat.mem_primeFactors.mp hp).2.1) q z
  have hedge : Qay Q u (eligible t.tuple) g (centeredTuple t.tuple.primeFactors)
      L K (extra t.tuple) h t n =
      Qay Q u (eligible t.tuple) g (centeredTuple t.tuple.primeFactors)
        L K (extra t.tuple) h t m := by
    rw [QcW Q u _ g _ L K _ h t n hperiod,
      QcW Q u _ g _ L K _ h t m hperiod]
    by_cases hq : t.padding ∈ Q
    · have hd := QcX data.Q t.padding (hsq _ hq) (hpool _ hq) n m hQ
      have hQs : ∀ p ∈ data.Q,
          ((n + t.displacement h : ℤ) : ZMod p) =
            ((m + t.displacement h : ℤ) : ZMod p) :=
        fun p hp => hshift ⟨p, mem_union_right _ hp⟩
      simp only [hq, true_and, hd, hkeep n m hQ, hkeep _ _ hQs, hcenter,
        hg n m hQ, hg _ _ hQs]
    · simp only [hq, false_and, ite_false]
  dsimp only [Qao, vertexIndicator]
  simp only [data.prohibitedSite_congr hB s n m hnm,
    data.prohibitedSite_congr hB s _ _ hshift, hedge]
  split_ifs <;> rfl
lemma Qen (P : Finset ℕ) (h : ℕ)
    (weight : SignedStep → ℤ → ℝ) (w : List SignedStep)
    (hw : ∀ t ∈ w, ∀ n m : ℤ, (∀ p ∈ P, (n : ZMod p) = (m : ZMod p)) →
      weight t n = weight t m) (n m : ℤ)
    (hnm : ∀ p ∈ P, (n : ZMod p) = (m : ZMod p)) :
    Qaa h weight n w = Qaa h weight m w := by
  induction w generalizing n m with
  | nil => rfl
  | cons t w ih =>
      rw [Qaa, Qaa, hw t (List.mem_cons_self ..) n m hnm,
        ih (fun a ha => hw a (List.mem_cons_of_mem t ha))]
      intro p hp
      simp only [Int.cast_add, hnm p hp]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {V E S Ω Ω' : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype Ω] [Fintype Ω']
noncomputable def QaM (embed : V → S) (next : E → S → S)
    (weight : E → S → ℝ) (k : ℕ) (i : V) (u v : Fin k → E) : ℝ := by
  classical
  exact if shiftWordEnd next (embed i) u = shiftWordEnd next (embed i) v then
    shiftWordWeight embed next weight (embed i) u *
      shiftWordWeight embed next weight (embed i) v else 0
theorem QcD (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : Ω → E → S → ℝ) (μ : FiniteLaw Ω) (k : ℕ) :
    μ.average (fun ω => QaF (shiftMatrix embed next (weight ω) ^ k)) =
      ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        μ.average (fun ω => QaM embed next (weight ω) k i u v) := by
  simp only [Qjf embed hinj, QaM,
    FiniteLaw.average, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
theorem Qje (embed : V → S) (hinj : Function.Injective embed)
    (next : E → S → S) (weight : Ω → E → S → ℝ) (weight' : Ω' → E → S → ℝ)
    (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (k : ℕ) (ε : ℝ)
    (hcompare : ∀ i u v,
      |μ.average (fun ω => QaM embed next (weight ω) k i u v) -
        ν.average (fun ω => QaM embed next (weight' ω) k i u v)| ≤ ε) :
    |μ.average (fun ω => QaF (shiftMatrix embed next (weight ω) ^ k)) -
      ν.average (fun ω => QaF (shiftMatrix embed next (weight' ω) ^ k))| ≤
      (Fintype.card V : ℝ) * (Fintype.card E : ℝ) ^ (2 * k) * ε := by
  classical
  rw [QcD embed hinj, QcD embed hinj,
    ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ u : Fin k → E, ∑ v : Fin k → E,
        |μ.average (fun ω => QaM embed next (weight ω) k i u v) -
          ν.average (fun ω => QaM embed next (weight' ω) k i u v)| := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro u _
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, ∑ _u : Fin k → E, ∑ _v : Fin k → E, ε :=
      sum_le_sum (fun i _ => sum_le_sum (fun u _ => sum_le_sum (fun v _ => hcompare i u v)))
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow]
      rw [show 2 * k = k + k by omega, pow_add]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {D V : Type*} [DecidableEq D] [Fintype V]
theorem Qh3 {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    {k : ℕ} (x : D × ℤ) (a b : Fin k → D × (Q × Bool))
    (hend : shiftWordEnd (Qaf Q tuple h) x a =
      shiftWordEnd (Qaf Q tuple h) x b)
    (hperiod : ∀ t ∈ Qah Q tuple (a, b), ∀ n m : ℤ,
      (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
        weight t n = weight t m) :
    |(data.residueLaw B hB).average (fun r =>
      shiftWordWeight embed (Qaf Q tuple h)
        (Qap Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x a *
      shiftWordWeight embed (Qaf Q tuple h)
        (Qap Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x b)| ≤
      |(data.residueLaw B hB).average (fun r =>
        Qaa h weight (data.residueOrigin r) (Qah Q tuple (a, b)))| := by
  have htrans := data.residue_average_translate hB
    (fun n => Qaa h weight n (Qah Q tuple (a, b)))
    (fun n m hnm => Qen (data.P ∪ data.Q) h weight _
      (fun t ht z z' hz => hperiod t ht z z' (fun p => hz p.val p.property)) n m
      (fun p hp => hnm ⟨p, hp⟩)) x.2
  have hpair : (data.residueLaw B hB).average (fun r =>
      shiftWordWeight embed (Qaf Q tuple h)
        (Qap Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x a *
      shiftWordWeight embed (Qaf Q tuple h)
        (Qap Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) x b) =
      (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
        (data.residueLaw B hB).average (fun r =>
          Qaa h weight (data.residueOrigin r) (Qah Q tuple (a, b))) := by
    calc
      _ = (data.residueLaw B hB).average (fun r =>
          (integerPathMask embed Q tuple h gate x a * integerPathMask embed Q tuple h gate x b) *
            Qaa h weight (data.residueOrigin r + x.2)
              (Qah Q tuple (a, b))) := by
        apply congrArg (data.residueLaw B hB).average
        funext r
        rw [QcM embed Q tuple h gate weight hflip _ x a b hend,
          add_comm x.2]
      _ = _ := by
        rw [← htrans]
        simp only [FiniteLaw.average, mul_sum]
        apply sum_congr rfl
        intro r _
        ring
  rw [hpair]
  rcases Qcr embed Q tuple h gate x a with ha | ha <;>
    rcases Qcr embed Q tuple h gate x b with hb | hb <;>
    simp [ha, hb]
variable [Fintype D] [DecidableEq V]
theorem Qh5 {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (embed : V → D × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (tuple : D → ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n) (k : ℕ)
    (hperiod : ∀ (a b : Fin k → D × (Q × Bool)),
      ∀ t ∈ Qah Q tuple (a, b), ∀ n m : ℤ,
        (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
          weight t n = weight t m) :
    (data.residueLaw B hB).average (fun r =>
      QaF (shiftMatrix embed (Qaf Q tuple h)
        (Qap Q tuple h gate (fun t n => weight t (n + data.residueOrigin r))) ^ k)) ≤
      ∑ i : V, ∑ a : Fin k → D × (Q × Bool), ∑ b : Fin k → D × (Q × Bool),
        if shiftWordEnd (Qaf Q tuple h) (embed i) a =
          shiftWordEnd (Qaf Q tuple h) (embed i) b ∧
            integerPathMask embed Q tuple h gate (embed i) a ≠ 0 ∧
            integerPathMask embed Q tuple h gate (embed i) b ≠ 0 then
          |(data.residueLaw B hB).average (fun r => Qaa h weight
            (data.residueOrigin r) (Qah Q tuple (a, b)))| else 0 := by
  rw [QcD embed hinj]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  by_cases hend : shiftWordEnd (Qaf Q tuple h) (embed i) a =
      shiftWordEnd (Qaf Q tuple h) (embed i) b
  · by_cases ha : integerPathMask embed Q tuple h gate (embed i) a = 0
    · simp only [QaM, hend, ite_true, Qca, ha,
        zero_mul, ne_eq, not_true_eq_false, false_and, and_false, ite_false,
        FiniteLaw.average_const, le_refl]
    · by_cases hb : integerPathMask embed Q tuple h gate (embed i) b = 0
      · simp only [QaM, hend, ite_true, Qca, hb,
          zero_mul, mul_zero, ne_eq, not_true_eq_false, and_false, ite_false,
          FiniteLaw.average_const, le_refl]
      · simp only [QaM, hend, ha, hb, ne_eq, not_false_eq_true,
          and_self, ite_true]
        exact (le_abs_self _).trans
          (Qh3 data hB embed Q tuple gate weight hflip
            (embed i) a b hend (hperiod a b))
  · simp [QaM, hend]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QhJ {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_reverse]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
def Qb4 {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    Fin (k + k) → ((j : Fin J) → P j) × (Q × Bool) :=
  Fin.append a (fun i => ((b i.rev).1, (b i.rev).2.1, !(b i.rev).2.2))
lemma QfI {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    integerStepWord Q (fun d => ∏ j, (d j).val) (Qb4 Q a b) =
      Qah Q (fun d => ∏ j, (d j).val) (a, b) := by
  unfold integerStepWord Qb4 Qah
  rw [List.ofFn_fin_append, List.map_append]
  congr 1
  rw [reverseWord]
  simp only [integerStepWord, List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [← QhJ]
  simp only [SignedStep.flip]
def Qcn {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    Qad J (k + k) P :=
  fun j i => (Qb4 Q a b i).1 j
def Qcp {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) : Fin (k + k) → Q :=
  fun i => (Qb4 Q a b i).2.1
def Qco {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) : Fin (k + k) → Bool :=
  fun i => (Qb4 Q a b i).2.2
theorem QfJ {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool)) :
    columnTupleWord (Qcn Q a b) (Qco Q a b)
      (fun i => (Qcp Q a b i).val) =
      Qah Q (fun d => ∏ j, (d j).val) (a, b) := by
  rw [← QfI]
  simp only [columnTupleWord, columnTuple, Qcn, Qco,
    Qcp, integerStepWord, List.map_ofFn, Function.comp_def]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QfV {J R S : ℕ} {P : Fin J → Finset ℕ}
    (he : R = S) (w : Qad J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    columnTupleWord (fun j i => w j (Fin.cast he.symm i))
      (fun i => forward (Fin.cast he.symm i)) (fun i => padding (Fin.cast he.symm i)) =
      columnTupleWord w forward padding := by
  subst S
  rfl
def Qau {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (p : (Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))) :
    (Fin (2 * k) → Bool) × (Qad J (2 * k) P × (Fin (2 * k) → Q)) :=
  let castIndex : Fin (2 * k) → Fin (k + k) := Fin.cast (by omega)
  (fun i => Qco Q p.1 p.2 (castIndex i),
    (fun j i => Qcn Q p.1 p.2 j (castIndex i),
      fun i => Qcp Q p.1 p.2 (castIndex i)))
theorem QbB {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (p : (Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))) :
    columnTupleWord (Qau Q p).2.1 (Qau Q p).1
      (fun i => ((Qau Q p).2.2 i).val) =
      Qah Q (fun d => ∏ j, (d j).val) p := by
  dsimp only [Qau]
  exact (QfV (show k + k = 2 * k by omega)
    (Qcn Q p.1 p.2) (Qco Q p.1 p.2)
    (fun i => (Qcp Q p.1 p.2 i).val)).trans
      (QfJ Q p.1 p.2)
theorem QfK {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (Qau (k := k) (P := P) Q) := by
  intro a b hab
  apply Qhl Q _ (QcQ hprime hdisjoint) k
  rw [← QbB Q a, ← QbB Q b, hab]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaP {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool) :
    Finset (Qad J (2 * k) P × (Fin (2 * k) → Q)) :=
  (F.filter (fun p => (Qau Q p).1 = forward)).image
    (fun p => (Qau Q p).2)
lemma QhD {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool)
    (a : Qad J (2 * k) P × (Fin (2 * k) → Q)) :
    a ∈ QaP Q F forward ↔
      ∃ p ∈ F, (Qau Q p).1 = forward ∧ (Qau Q p).2 = a := by
  simp only [QaP, mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hf⟩, ha⟩
    exact ⟨p, hp, hf, ha⟩
  · rintro ⟨p, hp, hf, ha⟩
    exact ⟨p, ⟨hp, hf⟩, ha⟩
lemma QcG {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool)))) (forward : Fin (2 * k) → Bool)
    (a : Qad J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ QaP Q F forward) :
    ∃ p ∈ F, columnTupleWord a.1 forward (fun i => (a.2 i).val) =
      Qah Q (fun d => ∏ j, (d j).val) p := by
  obtain ⟨p, hp, hf, he⟩ := (QhD Q F forward a).mp ha
  refine ⟨p, hp, ?_⟩
  simpa only [hf, he] using QbB Q p
theorem Qjp {J k : ℕ} {P : Fin J → Finset ℕ} (Q : Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (F : Finset ((Fin k → ((j : Fin J) → P j) × (Q × Bool)) ×
      (Fin k → ((j : Fin J) → P j) × (Q × Bool))))
    (term : (Fin (2 * k) → Bool) →
      (Qad J (2 * k) P × (Fin (2 * k) → Q)) → ℝ) :
    (∑ p ∈ F, term (Qau Q p).1 (Qau Q p).2) =
      ∑ forward, ∑ a ∈ QaP Q F forward, term forward a := by
  symm
  calc
    _ = ∑ forward, ∑ p ∈ F.filter (fun p => (Qau Q p).1 = forward),
        term (Qau Q p).1 (Qau Q p).2 := by
      apply sum_congr rfl
      intro forward _
      unfold QaP
      rw [sum_image]
      · apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      · intro a ha b hb hab
        apply QfK Q hprime hdisjoint
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    _ = _ := sum_fiberwise F (fun p => (Qau Q p).1)
      (fun p => term (Qau Q p).1 (Qau Q p).2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qd7 {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (a b : Fin k → ((j : Fin J) → P j) × (Q × Bool))
    (t : SignedStep)
    (ht : t ∈ Qah Q (fun d => ∏ j, (d j).val) (a, b))
    (n m : ℤ) (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t n =
    Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z) t m := by
  rw [← QbB Q (a, b)] at ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  apply QhB data hB s Q u eligible g L K extra
    hsq hpool hg hextra _ _ n m hnm
  rw [Qdu _ i hprime hdisjoint]
  intro p hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hp
  exact hP j ((Qau Q (a, b)).2.1 j i).property
lemma QhA (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (pairs : Finset (ℕ × ℕ)) (hallowed : ∀ d q, eligible d q → (d, q) ∈ pairs)
    (t : SignedStep) (n : ℤ)
    (hw : Qao Q u eligible g center L K extra h keep t n ≠ 0) :
    (t.tuple, t.padding) ∈ pairs := by
  have hs := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).1).2
  exact hallowed _ _ (Qjm Q u (eligible t.tuple) g
    (center t.tuple) L K (extra t.tuple) h t n hs).2.1
lemma Qi6 (h : ℕ) (weight : SignedStep → ℤ → ℝ)
    (pairs : Finset (ℕ × ℕ))
    (hsupport : ∀ t n, weight t n ≠ 0 → (t.tuple, t.padding) ∈ pairs)
    (w : List SignedStep) (n : ℤ) (hw : Qaa h weight n w ≠ 0) :
    ∀ t ∈ w, (t.tuple, t.padding) ∈ pairs := by
  induction w generalizing n with
  | nil => simp
  | cons t w ih =>
      have hp := mul_ne_zero_iff.mp hw
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hsupport _ _ hp.1
      · exact ih _ hp.2 a ha
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
variable {D V : Type*} [DecidableEq D] [Fintype V]
lemma Qh6 (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (e : D × (Q × Bool)) (x : D × ℤ)
    (he : Qap Q tuple h gate weight e x ≠ 0) :
    x.1 ≠ e.1 ∧ weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 ≠ 0 := by
  unfold Qap at he
  split_ifs at he with hc
  · exact ⟨hc.1, he⟩
  · contradiction
lemma Qh7 (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (Qaf Q tuple h)
      (Qap Q tuple h gate weight) x w ≠ 0) :
    (x.1 :: (List.ofFn w).map Prod.fst).IsChain (fun a b => a ≠ b) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have hp := mul_ne_zero_iff.mp hw
      have he := (QiO _ _ _ _ _ hp.1).2
      have hc := (Qh6 Q tuple h gate weight (w 0) x he).1
      have ht := ih (Qaf Q tuple h (w 0) x) (Fin.tail w) hp.2
      simp only [List.ofFn_succ, List.map_cons]
      exact ht.cons_cons hc
theorem Qh8 (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (hinj : Function.Injective tuple) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool))
    (hw : shiftWordWeight embed (Qaf Q tuple h)
      (Qap Q tuple h gate weight) x w ≠ 0) :
    (integerStepWord Q tuple w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have hc := (Qh7 embed Q tuple h gate weight x w hw).tail
  have hs := (List.isChain_map Prod.fst).mp hc
  apply (List.isChain_map (fun e : D × (Q × Bool) =>
    SignedStep.mk e.2.2 (tuple e.1) e.2.1.val)).mpr
  exact hs.imp (fun _ _ hne he => hne (hinj he))
lemma Qi5 (h : ℕ) (n : ℤ) (w : List SignedStep) :
    Qaa h (fun _ _ => 1) n w = 1 := by
  induction w generalizing n with
  | nil => rfl
  | cons t w ih => simp only [Qaa, ih, one_mul]
theorem QdM (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (hinj : Function.Injective tuple) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) {k : ℕ}
    (x : D × ℤ) (w : Fin k → D × (Q × Bool))
    (hw : integerPathMask embed Q tuple h gate x w ≠ 0) :
    (integerStepWord Q tuple w).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  apply Qh8 embed Q tuple hinj h gate (fun _ _ => 1) x w
  rw [Qca, Qi5, mul_one]
  exact hw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {D V : Type*} [DecidableEq D] [Fintype D] [Fintype V]
def Qb5 (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) {k : ℕ} (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) : Prop :=
  shiftWordEnd (Qaf Q tuple h) x p.1 =
      shiftWordEnd (Qaf Q tuple h) x p.2 ∧
    integerPathMask embed Q tuple h gate x p.1 ≠ 0 ∧
    integerPathMask embed Q tuple h gate x p.2 ≠ 0
noncomputable def QaR (embed : V → D × ℤ) (Q : Finset ℕ)
    (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ))
    (k : ℕ) (x : D × ℤ) :
    Finset ((Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool))) :=
  univ.filter (fun p => Qb5 embed Q tuple h gate x p ∧
    ∀ t ∈ Qah Q tuple p, (t.tuple, t.padding) ∈ pairs)
omit [DecidableEq D] [Fintype V] in
theorem QeO {h J M B k : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (hsupport : ∀ t n, weight t n ≠ 0 → (t.tuple, t.padding) ∈ data.pairs)
    (x : D × ℤ) :
    (∑ a : Fin k → D × (Q × Bool), ∑ b : Fin k → D × (Q × Bool),
      if Qb5 embed Q tuple h gate x (a, b) then
        |(data.residueLaw B hB).average (fun r => Qaa h weight
          (data.residueOrigin r) (Qah Q tuple (a, b)))| else 0) =
      ∑ p ∈ QaR embed Q tuple h gate data.pairs k x,
        |(data.residueLaw B hB).average (fun r => Qaa h weight
          (data.residueOrigin r) (Qah Q tuple p))| := by
  simp only [QaR, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hv : Qb5 embed Q tuple h gate x (a, b)
  · by_cases hp : ∀ t ∈ Qah Q tuple (a, b), (t.tuple, t.padding) ∈ data.pairs
    · rw [if_pos hv, if_pos ⟨hv, hp⟩]
    · have hz (r : ↥(data.P ∪ data.Q) → Fin B) :
          Qaa h weight (data.residueOrigin r) (Qah Q tuple (a, b)) = 0 := by
        by_contra hne
        exact hp (Qi6 h weight data.pairs hsupport _ _ hne)
      simp only [hv, hp, and_false, ite_true, ite_false, hz, FiniteLaw.average_const, abs_zero]
  · simp only [hv, false_and, ite_false]
omit [DecidableEq D] [Fintype V] in
theorem QeN {h k : ℕ}
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ)) (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool)))
    (hp : p ∈ QaR embed Q tuple h gate pairs k x) :
    Qac h (Qah Q tuple p) = 0 := by
  exact QdO Q tuple h x p.1 p.2 (mem_filter.mp hp).2.1.1
theorem QeM {h k : ℕ}
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (hinj : Function.Injective tuple)
    (gate : D → ℤ → ℤ → Prop) (pairs : Finset (ℕ × ℕ)) (x : D × ℤ)
    (p : (Fin k → D × (Q × Bool)) × (Fin k → D × (Q × Bool)))
    (hp : p ∈ QaR embed Q tuple h gate pairs k x) :
    ((Qah Q tuple p).take k).IsChain (fun a b => a.tuple ≠ b.tuple) ∧
      ((Qah Q tuple p).drop k).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have ht := (mem_filter.mp hp).2.1
  have ha := QdM embed Q tuple hinj h gate x p.1 ht.2.1
  have hb := QdM embed Q tuple hinj h gate x p.2 ht.2.2
  have hlen : (integerStepWord Q tuple p.1).length = k := by
    simp only [integerStepWord, List.length_map, List.length_ofFn]
  have htake : (integerStepWord Q tuple p.1).take k = integerStepWord Q tuple p.1 := by
    simpa only [hlen] using (List.take_length (l := integerStepWord Q tuple p.1))
  have hdrop : (integerStepWord Q tuple p.1).drop k = [] := by
    simpa only [hlen] using (List.drop_length (l := integerStepWord Q tuple p.1))
  simp only [Qah, List.take_append, List.drop_append, hlen, Nat.sub_self,
    List.take_zero, List.drop_zero, List.append_nil, List.nil_append, htake, hdrop]
  exact ⟨ha, QiW hb⟩
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
theorem Qhz {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (s budget : ℕ) (hR : 0 < R) (hRD : R ≤ budget)
    (hclosed : Qac h (columnTupleWord w forward padding) = 0)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (hg : ∀ n, g n ≠ 0) :
    (data.residueLaw B hB).average (fun x => Qaa h
      (Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
        L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n))
      (data.residueOrigin x) (columnTupleWord w forward padding)) =
      Qa9 data hB s budget (columnTupleWord w forward padding) label
        (data.residueValue (fun n => Qaa h
          (Qan Q u (fun t => eligible t.tuple) g L K
            (fun t => extra t.tuple) h) n (columnTupleWord w forward padding))) := by
  have hw : Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n) =
      fun t n =>
        (if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then (0 : ℝ) else 1) *
          Qay Q u (eligible t.tuple) g (centeredTuple t.tuple.primeFactors)
            L K (extra t.tuple) h t n *
          (if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + t.displacement h)
            then (0 : ℝ) else 1) := by
    funext t n
    by_cases hn : ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n <;>
      by_cases hm : ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
        (n + t.displacement h) <;>
      simp [Qao, vertexIndicator, hn, hm]
  rw [hw]
  exact QfN data hB w forward padding hprime hdisjoint label hlabel
    s budget hR hRD hclosed Q u (fun t => eligible t.tuple) g L K
    (fun t => extra t.tuple) hg
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaS {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : Qab h J M) (hP : ∀ j, P j ⊆ data.P)
    (w : Qad J R P) (t : Fin R × Fin J) : ↥(data.P ∪ data.Q) :=
  ⟨(w t.2 t.1).val, mem_union_left _ (hP t.2 (w t.2 t.1).property)⟩
theorem QfU {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s budget : ℕ) (hk : 0 < 2 * k) (hbudget : 2 * k ≤ budget)
    (embed : V → ((j : Fin J) → P j) × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n, g n ≠ 0)
    (hgdep : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (hallowed : ∀ d q, eligible d q → (d, q) ∈ data.pairs) :
    let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
    let weight := Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
    (data.residueLaw B hB).average (fun r => QaF
      (shiftMatrix embed (Qaf Q tuple h) (Qap Q tuple h gate
        (fun t n => weight t (n + data.residueOrigin r))) ^ k)) ≤
      ∑ i : V, ∑ forward, ∑ a ∈ QaP Q
        (QaR embed Q tuple h gate data.pairs k (embed i)) forward,
        |Qa9 data hB s budget
          (columnTupleWord a.1 forward (fun j => (a.2 j).val)) (QaS data hP a.1)
          (data.residueValue (fun n => Qaa h
            (Qan Q u (fun t => eligible t.tuple) g L K
              (fun t => extra t.tuple) h) n (columnTupleWord a.1 forward (fun j => (a.2 j).val))))| := by
  dsimp only
  let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
  let weight := Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
    L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
  let F (i : V) := QaR embed Q tuple h gate data.pairs k (embed i)
  have hbound := Qh5 data hB embed hinj Q tuple gate weight
    (QdU Q u eligible g _ L K extra h _) k
    (fun a b t ht n m hnm => Qd7 data hB hP hprime hdisjoint
      s Q u eligible g L K extra hsq hpool hgdep hextra a b t ht n m hnm)
  refine hbound.trans_eq ?_
  apply sum_congr rfl
  intro i _
  trans (∑ a : Fin k → ((j : Fin J) → P j) × (Q × Bool),
    ∑ b : Fin k → ((j : Fin J) → P j) × (Q × Bool),
    if Qb5 embed Q tuple h gate (embed i) (a, b) then
      |(data.residueLaw B hB).average (fun r => Qaa h weight
        (data.residueOrigin r) (Qah Q tuple (a, b)))| else 0)
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    unfold Qb5
    split_ifs <;> rfl
  rw [QeO data hB embed Q tuple gate weight
    (QhA Q u eligible g _ L K extra h _ data.pairs hallowed)]
  let term (forward : Fin (2 * k) → Bool)
      (a : Qad J (2 * k) P × (Fin (2 * k) → Q)) :=
    |(data.residueLaw B hB).average (fun r => Qaa h weight
      (data.residueOrigin r) (columnTupleWord a.1 forward (fun j => (a.2 j).val)))|
  calc
    _ = ∑ p ∈ F i, term (Qau Q p).1 (Qau Q p).2 := by
      apply sum_congr rfl
      intro p _
      simp only [term, QbB]
      rfl
    _ = ∑ forward, ∑ a ∈ QaP Q (F i) forward, term forward a :=
      Qjp Q hprime hdisjoint (F i) term
    _ = _ := by
      apply sum_congr rfl
      intro forward _
      apply sum_congr rfl
      intro a ha
      obtain ⟨p, hp, hword⟩ := QcG Q (F i) forward a ha
      have hc : Qac h (columnTupleWord a.1 forward (fun j => (a.2 j).val)) = 0 := by
        rw [hword]
        exact QeN embed Q tuple gate data.pairs (embed i) p hp
      dsimp only [term]
      apply congrArg abs
      exact Qhz data hB a.1 forward (fun j => (a.2 j).val)
        hprime hdisjoint (QaS data hP a.1) (fun _ _ => rfl)
        s budget hk hbudget hc Q u eligible g L K extra hg
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa5 {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : Qab h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (a : Qad J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  data.residueValue (fun n => Qaa h
    (Qan Q u (fun t => eligible t.tuple) g L K (fun t => extra t.tuple) h)
    n (columnTupleWord a.1 forward (fun i => (a.2 i).val))) x
lemma QeU {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : Qab h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : Qad J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    0 ≤ Qa5 data u eligible g L K extra forward a x :=
  Qi3 h _
    (QcS Q u _ g L K _ h hL hu) _ _
lemma QeS {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : Qab h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q) (hub : ∀ q, u q ≤ Qaz q)
    (hg : ∀ n, 1 ≤ (g n) ^ 2)
    (a : Qad J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    Qa5 data u eligible g L K extra forward a x ≤ columnCrudeCap L a :=
  QiT Q u _ g L K _ h hL hu hub hg
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) _
lemma QeV {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : Qab h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (a : Qad J R P × (Fin R → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : Qa5 data u eligible g L K extra forward a x ≠ 0) :
    QbL Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x :=
  Qhu data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val) x hx
lemma QeR {h J M R B : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : Qab h J M) (hP : ∀ j, P j ⊆ data.P)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (forward : Fin R → Bool)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (a : Qad J R P × (Fin R → Q))
    (x y : ↥(data.P ∪ data.Q) → Fin B)
    (hxy : ∀ p, p ∉ univ.image (QaS data hP a.1) → x p = y p) :
    Qa5 data u eligible g L K extra forward a x =
      Qa5 data u eligible g L K extra forward a y := by
  apply Qht data Q u _ g L K _
    (fun i => SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
    hsq hpool hg (fun t => hextra t.tuple) (QaS data hP a.1) _ x y hxy
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact hP i.2 (a.1 i.2 i.1).property
lemma QeT {h J M B k : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (data : Qab h J M) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (forward : Fin (2 * k) → Bool)
    (hL : 0 ≤ L) (hu : ∀ q, 0 ≤ u q)
    (a : Qad J (2 * k) P × (Fin (2 * k) → Q))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    Qa5 data u eligible g L K extra forward a x ≤
      QbI Q u (fun w i => eligible (Qbf w i)) g L K
        (fun w i => extra (Qbf w i)) (Qcj h forward)
        (data.residueOrigin x) a.1 a.2 :=
  QiS Q u eligible g L K extra h hL hu a.1 forward a.2 _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qjn {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (label : τ → ι) :
    (singletonLabels label).card ≤ Fintype.card τ := by
  rw [← Qjo label]
  exact (card_le_card (filter_subset _ _)).trans_eq (card_univ)
variable {h J M k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V]
omit [Fintype V] in
lemma Qda (data : Qab h J M)
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : Qad J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ QaP Q
      (QaR embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward)
    (i : Fin (2 * k)) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs := by
  obtain ⟨p, hp, hw⟩ := QcG Q _ forward a ha
  have hs := (mem_filter.mp hp).2.2
  apply hs (SignedStep.mk (forward i) (columnTuple a.1 i) (a.2 i).val)
  rw [← hw]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩
lemma QeP (data : Qab h J M)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : Qad J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ QaP Q
      (QaR embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take k).IsChain
        (fun a b => a.tuple ≠ b.tuple) ∧
      ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop k).IsChain
        (fun a b => a.tuple ≠ b.tuple) := by
  obtain ⟨p, hp, hw⟩ := QcG Q _ forward a ha
  rw [hw]
  exact QeM embed Q _ (QcQ hprime hdisjoint)
    gate data.pairs x p hp
omit [Fintype V] in
lemma QeQ (data : Qab h J M)
    (hP : ∀ j, P j ⊆ data.P) (L C : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hk : (k : ℝ) ≤ L)
    (hJ : (J : ℝ) ≤ C * Real.log L) (hM : (M : ℝ) ≤ 100 * Real.log L)
    (embed : V → ((j : Fin J) → P j) × ℤ) (Q : Finset ℕ)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool)
    (a : Qad J (2 * k) P × (Fin (2 * k) → Q))
    (ha : a ∈ QaP Q
      (QaR embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward) :
    columnCrudeCap L a * 2 ^ (2 * k * J + (singletonLabels (QaS data hP a.1)).card) ≤
      Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2) := by
  have hs : (singletonLabels (QaS data hP a.1)).card ≤ 2 * k * J := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Qjn (QaS data hP a.1)
  apply QfR L (4 * C) a hL hlog (by push_cast; linarith)
  · have hs' : ((singletonLabels (QaS data hP a.1)).card : ℝ) ≤ 2 * k * J := by
      exact_mod_cast hs
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (show (0 : ℝ) ≤ J by positivity) (show 0 ≤ 2 * L by positivity)
    push_cast
    nlinarith
  · intro i
    exact (show (((a.2 i).val).primeFactors.card : ℝ) ≤ M by
      exact_mod_cast data.padding_card _
        (Qda data embed Q gate x forward a ha i)).trans hM
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QgZ (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (s J S R : ℕ),
      (s : ℝ) ≤ L ^ (1 / 10 : ℝ) → (J : ℝ) ≤ C * Real.log L →
      L ^ (1 / 4 : ℝ) < S → (R : ℝ) ≤ 2 * L →
      ⌊L ^ (1 / 12 : ℝ)⌋₊ * (s * J) < S ∧
      ((R + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) ≤ 4 * L := by
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1 / 15 : ℝ) by norm_num)).bound
    (show 0 < 1 / (2 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with L hL hslog
  intro s J S R hs hJ hS hR
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hslog
  have hslog' : Real.log L ≤ L ^ (1 / 15 : ℝ) / (2 * (C + 1)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hslog
  have hlogmul := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hslog'
  have hcoeff : C * Real.log L < L ^ (1 / 15 : ℝ) := by
    have hp := Real.rpow_pos_of_pos hLp (1 / 15 : ℝ)
    nlinarith
  have hT : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ L ^ (1 / 12 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hLp.le _)
  have hTs : ((⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) ≤ L ^ (11 / 60 : ℝ) := by
    push_cast
    calc
      _ ≤ L ^ (1 / 12 : ℝ) * L ^ (1 / 10 : ℝ) :=
        mul_le_mul hT hs (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hLp]; norm_num
  have hcover : ((⌊L ^ (1 / 12 : ℝ)⌋₊ * (s * J) : ℕ) : ℝ) < S := by
    calc
      _ = ((⌊L ^ (1 / 12 : ℝ)⌋₊ * s : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ L ^ (11 / 60 : ℝ) * (C * Real.log L) :=
        mul_le_mul hTs hJ (by positivity) (by positivity)
      _ < L ^ (11 / 60 : ℝ) * L ^ (1 / 15 : ℝ) :=
        mul_lt_mul_of_pos_left hcoeff (Real.rpow_pos_of_pos hLp _)
      _ = L ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hLp]; norm_num
      _ < S := hS
  refine ⟨by exact_mod_cast hcover, ?_⟩
  have hpow : L ^ (11 / 60 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show (11 / 60 : ℝ) ≤ 1 by norm_num)
  push_cast at hTs ⊢
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QgW (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k J M : ℕ,
      (k : ℝ) ≤ L → (J + M : ℕ) ≤ C * Real.log L →
      ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤
          (2 * C + 1) * L * Real.log L ∧
      ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ 2 ∧
      ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ 2 := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < 1 / (4 * (C + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), hs] with L hL hlog hs
  intro k J M hk hJM
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log L),
    Real.norm_eq_abs, Real.rpow_one, abs_of_pos hLp] at hs
  have hs' : 4 * (C + 1) * Real.log L ≤ L := by
    have ht : Real.log L ≤ L / (4 * (C + 1)) := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hs
    have ht' := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp ht
    nlinarith
  have hJ : (J : ℝ) ≤ C * Real.log L := by
    exact (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hf : (⌊L ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg hLp.le _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  have hprod : (2 * k * J : ℕ) ≤ 2 * L * (C * Real.log L) := by
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ
      (by positivity) (by positivity)
  have hprod' : (2 * k * (J + M) : ℕ) ≤ 2 * L * (C * Real.log L) := by
    push_cast at hJM ⊢
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hJM
      (by positivity) (by positivity)
  have hCL : C * Real.log L ≤ L / 4 := by nlinarith
  have hlogL : L ≤ L * Real.log L := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left hCL (show 0 ≤ 2 * L by positivity)
    nlinarith
  · push_cast
    nlinarith
lemma QgX (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      L / 2 ≤ (⌊L⌋₊ : ℝ) ∧ (⌊L⌋₊ : ℝ) ≤ L ∧
      0 < ⌊L ^ (1 / 10 : ℝ)⌋₊ ∧
      L ^ (1 / 10 : ℝ) / 2 ≤ (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ∧
      0 < ⌊L ^ (1 / 12 : ℝ)⌋₊ ∧
      (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ 4 * L ∧
      8 * (⌊L ^ (1 / 12 : ℝ)⌋₊ / 8) ≤ ⌊L ^ (1 / 12 : ℝ)⌋₊ ∧
      L ^ (1 / 12 : ℝ) / 32 ≤ ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ∧
      ((⌊L ^ (1 / 12 : ℝ)⌋₊ / 8 : ℕ) : ℝ) ≤ L ∧
      ((2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * ⌊L ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ 4 * L ∧
      ∀ J S : ℕ, (J : ℝ) ≤ C * Real.log L → ⌊L ^ (1 / 4 : ℝ)⌋₊ < S →
        ⌊L ^ (1 / 12 : ℝ)⌋₊ * (⌊L ^ (1 / 10 : ℝ)⌋₊ * J) < S := by
  have hs := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop 2)
  have hn := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hs, hn,
    QgS, QgZ C hC] with
    L hL hs hn hfloor hcover
  have hLp : 0 < L := by linarith
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hLp.le
  have hklo : L / 2 ≤ (⌊L⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one L
    linarith
  have hslo : L ^ (1 / 10 : ℝ) / 2 ≤ (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by
    have ht := Nat.lt_floor_add_one (L ^ (1 / 10 : ℝ))
    linarith
  have hspos : 0 < ⌊L ^ (1 / 10 : ℝ)⌋₊ := by
    have ht : (0 : ℝ) < (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast ht
  have hnpos : 0 < ⌊L ^ (1 / 12 : ℝ)⌋₊ := by
    have ht := Nat.lt_floor_add_one (L ^ (1 / 12 : ℝ))
    have hp : (0 : ℝ) < (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast hp
  have hnhi : (⌊L ^ (1 / 12 : ℝ)⌋₊ : ℝ) ≤ 4 * L := by
    have hp : L ^ (1 / 12 : ℝ) ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
        (show (1 / 12 : ℝ) ≤ 1 by norm_num)
    have ht := Nat.floor_le (Real.rpow_nonneg hLp.le (1 / 12 : ℝ))
    linarith
  have hsbound := Nat.floor_le (Real.rpow_nonneg hLp.le (1 / 10 : ℝ))
  have hR : ((2 * ⌊L⌋₊ : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have hD := (hcover ⌊L ^ (1 / 10 : ℝ)⌋₊ 0 (⌊L ^ (1 / 4 : ℝ)⌋₊ + 1)
    (2 * ⌊L⌋₊) hsbound (by simpa using mul_nonneg hC (Real.log_nonneg (by linarith)))
    (by simpa using Nat.lt_floor_add_one (L ^ (1 / 4 : ℝ))) hR).2
  refine ⟨hklo, hk, hspos, hslo, hnpos, hnhi, Nat.mul_div_le _ _,
    hfloor.1, hfloor.2, hD, ?_⟩
  intro J S hJ hS
  apply (hcover _ J S _ hsbound hJ _ hR).1
  exact (Nat.floor_lt (Real.rpow_nonneg hLp.le _)).mp hS
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QgV :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) ≤ 1 := by
  have hgrow := (tendsto_rpow_atTop (show 0 < (1 / 100 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 110)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hgrow] with L hL hgrow
  have hLp : 0 < L := by linarith
  have hpower : L * L ^ (1 / 100 : ℝ) = L ^ (101 / 100 : ℝ) := by
    rw [show (101 / 100 : ℝ) = 1 + 1 / 100 by norm_num,
      Real.rpow_add hLp, Real.rpow_one]
  have hlarge : 110 * L ≤ L ^ (101 / 100 : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left hgrow hLp.le
    rw [hpower] at hb
    linarith
  have hs : Real.exp (-L ^ (21 / 20 : ℝ)) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hthree : (3 : ℝ) ≤ Real.exp (2 * L) := by
    apply le_trans (show (3 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)])
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (108 * L) * (Real.exp (-L ^ (101 / 100 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (Real.exp_pos _).le
    _ = 3 * Real.exp (108 * L - L ^ (101 / 100 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ 3 * Real.exp (-(2 * L)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ Real.exp (2 * L) * Real.exp (-(2 * L)) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp
lemma Qjs (J k : ℕ) (K W : ℝ)
    (hJ : 1 ≤ J) (hk : 1 ≤ k) (hK : 1 ≤ K) (hW : 1 ≤ W) :
    1 + (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) ≤
      (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  let b := Real.exp 150 * Real.sqrt W
  have hb : 1 ≤ b := by
    have he : (1 : ℝ) ≤ Real.exp 150 := Real.one_le_exp (by norm_num)
    have hw : (1 : ℝ) ≤ Real.sqrt W := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
    exact one_le_mul_of_one_le_of_one_le he hw
  have hA : 1 ≤ (K * b ^ J) ^ (2 * k) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hb))
  have ht : 2 ≤ (2 : ℝ) ^ (J * (2 * k)) := by
    have hn : 1 ≤ J * (2 * k) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hn
  calc
    _ = 1 + (K * b ^ J) ^ (2 * k) := rfl
    _ ≤ 2 * (K * b ^ J) ^ (2 * k) := by linarith
    _ ≤ 2 ^ (J * (2 * k)) * (K * b ^ J) ^ (2 * k) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
      rw [pow_mul, ← mul_pow]
      congr 1
      dsimp [b]
      simp only [mul_pow]
      ring
theorem QgU :
    ∀ᶠ L : ℝ in atTop, ∀ (J k : ℕ) (K W M : ℝ),
      1 ≤ J → 1 ≤ k → 1 ≤ K → 1 ≤ W →
      M ≤ Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) →
      M ≤ (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [QgV] with L herr
  intro J k K W M hJ hk hK hW hM
  exact (hM.trans (add_le_add herr le_rfl)).trans (Qjs J k K W hJ hk hK hW)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
def ColumnEstimate : Prop := ∀ (h : ℕ) (C Ce Cs Cw W : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hW : 1 ≤ W),
    ∀ᶠ L : ℝ in atTop, ∀ (J M B s D k n K₀ H Y Qmax Dmax : ℕ)
      (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (F : Finset (Qad J (2 * k) P × (Fin (2 * k) → Q)))
      (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
      (label : (Qad J (2 * k) P × (Fin (2 * k) → Q)) →
        Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qad J (2 * k) P × (Fin (2 * k) → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Qad J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
      (A external : ℝ) (cut : Fin (2 * k))
      (u : ℕ → ℝ) (eligible : Qad J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (K : ℝ)
      (extra : Qad J (2 * k) P → ℕ → ℤ → Prop)
      (next : Qad J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
      (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ j, P j ⊆ data.P) →
      (∀ j, 1 ≤ Qae (P j)) →
      (∀ j, Qae (P j) ≤ 2 * W) →
      (∀ j, Qae (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ Qae data.P →
      Qae data.P ≤ L ^ (2 : ℕ) → Qae data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
      (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ Dmax) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      0 ≤ A → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      0 ≤ external → external ≤ Real.exp (Ce * L) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, cap a * 2 ^ (2 * k * J + (singletonLabels (label a)).card) ≤ A) →
      (∀ a ∈ F, (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ →
        cap a * 2 ^ (singletonLabels (label a)).card ≤
        Qbg (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L external) →
      (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 → QbL Subtype.val h B
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      2 * k + n * s ≤ D →
      (∀ a ∈ F, ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card →
        n * (s * J) < (singletonLabels (label a)).card) →
      (D : ℝ) ≤ 4 * L → 0 < n → (n : ℝ) ≤ 4 * L → 8 * K₀ ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K₀ : ℝ) → (K₀ : ℝ) ≤ L →
      0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      0 ≤ K → (∀ q, 0 ≤ u q) →
      (∀ a ∈ F, ∀ x, weight a x ≤
        QbI Q u eligible g L K extra next (origin x) a.1 a.2) →
      Real.exp (108 * L) * (∑ a ∈ F, |Qa9 data hB s D
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤
        Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
          2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k)
theorem QgD (hcol : ColumnEstimate) (h : ℕ) (C W : ℝ)
    (hh : 0 < h) (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ Qae (P j)) →
      (∀ j, Qae (P j) ≤ 2 * W) →
      (∀ j, Qae (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ Qae data.P →
      Qae data.P ≤ L ^ (2 : ℕ) → Qae data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Squarefree q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : ℕ → ℝ) (g : ℤ → ℝ) (K : ℝ)
        (eligible : ℕ → ℕ → Prop) (extra : ℕ → ℤ → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ Qaz q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ)
        (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
        (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * ⌊L⌋₊) → Bool),
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let D := 2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * s
      Real.exp (108 * L) * (∑ a ∈ QaP Q
        (QaR embed Q (fun d => ∏ j, (d j).val) h gate data.pairs ⌊L⌋₊ x) forward,
        |Qa9 data hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (QaS data hP a.1)
          (Qa5 data u eligible g L K extra forward a)|) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [hcol h C 0 (2 * C + 1) (4 * C + 402) W
      hC (by norm_num) (by positivity) (by positivity) hW,
    QgW C hC, QgX C hC,
    QgU, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with
    L htrace hslots hwitness habs hL hlog
  intro J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra V _ _ embed gate x forward
  dsimp only
  let k := ⌊L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let n := ⌊L ^ (1 / 12 : ℝ)⌋₊
  let D := 2 * k + n * s
  let F := QaP Q
    (QaR embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward
  let label (a : Qad J (2 * k) P × (Fin (2 * k) → Q)) :=
    QaS data hP a.1
  let base (p : ↥(data.P ∪ data.Q)) : Fin B :=
    ⟨0, (data.prime p).pos.trans_le (hB p.val p.property)⟩
  have hklo : L / 2 ≤ (k : ℝ) := hwitness.1
  have hkhi : (k : ℝ) ≤ L := hwitness.2.1
  have hk : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hR : 0 < 2 * k := by omega
  have hJC : (J : ℝ) ≤ C * Real.log L :=
    (show (J : ℝ) ≤ (J + M : ℕ) by exact_mod_cast Nat.le_add_right J M).trans hJM
  have hs := hslots k J M hkhi hJM
  obtain ⟨_, _, hspos, hslo, hnpos, hnhi, hKn, hKlo, hKhi, hDL, hcover⟩ := hwitness
  have hpairs (a) (ha : a ∈ F) (i) : (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs :=
    Qda data embed Q gate x forward a ha i
  have hchains (a) (ha : a ∈ F) :=
    QeP data hprime hdisjoint embed Q gate x forward a ha
  have hb := htrace J M B s D k n (n / 8) H Y Qmax Dmax data hB P Q F hR forward label base
    (Qa5 data u eligible g L K extra forward) (columnCrudeCap L)
    (Real.exp ((4 * C + 402) * L * (Real.log L) ^ 2)) 1 ⟨k, by omega⟩
    u (fun w i => eligible (Qbf w i)) g K
    (fun w i => extra (Qbf w i)) (Qcj h forward) data.residueOrigin
    hJ hklo hkhi hJM hs.1 hs.2.1 hs.2.2 hP hVm hVM hVpoly hmass hPmass hQmass hM
    hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hpairs
    (fun a ha i => hqmax _ (hpairs a ha i))
    (fun a _ i j => hdmax (fun l => a.1 l i) j) (fun _ _ _ _ => rfl)
    (Real.exp_pos _).le le_rfl (by norm_num) (by simp)
    (fun a _ => Qds L (by linarith) a)
    (fun a _ z => QeU data u eligible g L K extra forward
      (by linarith) hu a z)
    (fun a _ z => QeS data u eligible g L K extra forward
      (by linarith) hu hub hg a z)
    (fun a ha => QeQ data hP L C (by linarith) hlog hkhi hJC hM
      embed Q gate x forward a ha)
    (fun a _ ha => QfS L (by linarith) a ha)
    (fun a _ z t ht => QeR data hP u eligible g L K extra forward
      hsq hpool hgdep hextra a z t ht)
    (fun a _ z hz => QeV data u eligible g L K extra forward a z hz)
    le_rfl (fun a _ ha => hcover J _ hJC ha) hDL hnpos hnhi hKn hKlo hKhi hh hspos hslo
    (fun a ha => (hchains a ha).1) (fun a ha => (hchains a ha).2) (by linarith) hu
    (fun a _ z => QeT data u eligible g L K extra forward
      (by linarith) hu a z)
  exact habs J k K W _ hJ (by omega) hK hW hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qjt (L : ℝ) (k N : ℕ) (_hL : 0 ≤ L)
    (hk : (k : ℝ) ≤ L) (hN : (N : ℝ) ≤ Real.exp (106 * L)) :
    (N : ℝ) * (2 : ℝ) ^ (2 * k) ≤ Real.exp (108 * L) := by
  have hlog : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    _ ≤ Real.exp (106 * L) * (2 : ℝ) ^ (2 * k) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    _ = Real.exp (106 * L + (2 * k : ℕ) * Real.log 2) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hb := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * k by positivity)
      push_cast at hb ⊢
      nlinarith
theorem QhC {h J M B k : ℕ} {P : Fin J → Finset ℕ}
    {V : Type*} [Fintype V] [DecidableEq V]
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (hP : ∀ j, P j ⊆ data.P) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (s budget : ℕ) (hk : 0 < 2 * k) (hbudget : 2 * k ≤ budget)
    (embed : V → ((j : Fin J) → P j) × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K T : ℝ) (extra : ℕ → ℤ → Prop)
    (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ data.Q)
    (hg : ∀ n, g n ≠ 0)
    (hgdep : ∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m)
    (hextra : ∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
      (extra d n ↔ extra d m))
    (hallowed : ∀ d q, eligible d q → (d, q) ∈ data.pairs)
    (hT : 0 ≤ T)
    (hdim : (Fintype.card V : ℝ) * (2 : ℝ) ^ (2 * k) ≤ Real.exp (108 * L))
    (hcolumn : ∀ (x : ((j : Fin J) → P j) × ℤ) (forward : Fin (2 * k) → Bool),
      Real.exp (108 * L) * (∑ a ∈ QaP Q
        (QaR embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k x) forward,
        |Qa9 data hB s budget
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (QaS data hP a.1)
          (Qa5 data u eligible g L K extra forward a)|) ≤ T) :
    let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
    let weight := Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
      L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
    (data.residueLaw B hB).average (fun r => QaF
      (shiftMatrix embed (Qaf Q tuple h) (Qap Q tuple h gate
        (fun t n => weight t (n + data.residueOrigin r))) ^ k)) ≤ T := by
  dsimp only
  have hb := QfU data hB hP hprime hdisjoint s budget hk hbudget
    embed hinj Q u eligible g L K extra gate hsq hpool hg hgdep hextra hallowed
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (108 * L))).mp
  calc
    _ ≤ Real.exp (108 * L) * (∑ i : V, ∑ forward, ∑ a ∈ QaP Q
        (QaR embed Q (fun d => ∏ j, (d j).val) h gate data.pairs k (embed i)) forward,
        |Qa9 data hB s budget
          (columnTupleWord a.1 forward (fun j => (a.2 j).val)) (QaS data hP a.1)
          (Qa5 data u eligible g L K extra forward a)|) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ ∑ _i : V, ∑ _forward : Fin (2 * k) → Bool, T := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro forward _
      simpa only [mul_sum] using hcolumn (embed i) forward
    _ = ((Fintype.card V : ℝ) * (2 : ℝ) ^ (2 * k)) * T := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ Real.exp (108 * L) * T := mul_le_mul_of_nonneg_right hdim hT
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QgE (hcol : ColumnEstimate) (h : ℕ) (C W : ℝ)
    (hh : 0 < h) (hC : 0 ≤ C) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B H Y Qmax Dmax : ℕ)
      (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (_hP : ∀ j, P j ⊆ data.P),
      1 ≤ J → ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      (∀ j, 1 ≤ Qae (P j)) →
      (∀ j, Qae (P j) ≤ 2 * W) →
      (∀ j, Qae (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ Qae data.P →
      Qae data.P ≤ L ^ (2 : ℕ) → Qae data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
      (∀ dq ∈ data.pairs, dq.2 ≤ Qmax) →
      (∀ w : (j : Fin J) → P j, ∀ j, (∏ l ∈ univ.erase j, (w l).val) ≤ Dmax) →
      (∀ q ∈ Q, Squarefree q) → (∀ q ∈ Q, q.primeFactors ⊆ data.Q) →
      ∀ (u : ℕ → ℝ) (g : ℤ → ℝ) (K : ℝ)
        (eligible : ℕ → ℕ → Prop) (extra : ℕ → ℤ → Prop),
      (∀ q, 0 ≤ u q) → (∀ q, u q ≤ Qaz q) →
      (∀ n, 1 ≤ (g n) ^ 2) → 1 ≤ K →
      (∀ n m : ℤ, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) → g n = g m) →
      (∀ d n m, (∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) →
        (extra d n ↔ extra d m)) →
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ), Function.Injective embed →
      (Fintype.card V : ℝ) ≤ Real.exp (106 * L) →
      ∀ (gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop),
      (∀ d q, eligible d q → (d, q) ∈ data.pairs) →
      let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
      let tuple := fun d : (j : Fin J) → P j => ∏ j, (d j).val
      let weight := Qao Q u eligible g (fun d => centeredTuple d.primeFactors)
        L K extra h (fun n => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n)
      (data.residueLaw B hB).average (fun r => QaF
        (shiftMatrix embed (Qaf Q tuple h) (Qap Q tuple h gate
          (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (K * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [QgD hcol h C W hh hC hW,
    eventually_ge_atTop (2 : ℝ)] with L hcolumn hL
  intro J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass hPmass hQmass
    hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax hsq hpool
    u g K eligible extra hu hub hg hK hgdep hextra V _ _ embed hinj hdim gate hallowed
  dsimp only
  have hkhi : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hk : 0 < ⌊L⌋₊ := by
    have ht := Nat.lt_floor_add_one L
    have hp : (0 : ℝ) < (⌊L⌋₊ : ℝ) := by linarith
    exact_mod_cast hp
  have hgzero (n : ℤ) : g n ≠ 0 := by
    intro he
    have hb := hg n
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hb
    linarith
  apply QhC data hB hP hprime hdisjoint
    ⌊L ^ (1 / 10 : ℝ)⌋₊
    (2 * ⌊L⌋₊ + ⌊L ^ (1 / 12 : ℝ)⌋₊ * ⌊L ^ (1 / 10 : ℝ)⌋₊)
    (by omega) (by omega) embed hinj Q u eligible g L K _ extra gate hsq hpool
    hgzero hgdep hextra hallowed (by positivity)
    (Qjt L ⌊L⌋₊ (Fintype.card V) (by linarith) hkhi hdim)
  exact hcolumn J M B H Y Qmax Dmax data hB P Q hP hJ hJM hVm hVM hVpoly hmass
    hPmass hQmass hM hprime hdisjoint hlo hhi hY hYexp hH hQmax hDmax hqmax hdmax
    hsq hpool u g K eligible extra hu hub hg hK hgdep hextra V embed gate
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qeb (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    ((Qak W L + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ 101 * Real.log L ∧
      (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hcount := QcO W L (by linarith) hL
  have hprod : (Qak W L : ℝ) ≤ Qak W L * (6 * W) := by
    have hb := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ Qak W L by positivity)
    nlinarith
  have hj : (Qak W L : ℝ) ≤ Real.log L := by
    nlinarith
  have hm : (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := Nat.floor_le (by positivity)
  refine ⟨?_, hm⟩
  push_cast
  linarith
lemma Qij (L : ℝ) (hL : 1 ≤ L) :
    1 ≤ ⌊Real.exp L⌋₊ ∧
      (⌊Real.exp L⌋₊ : ℝ) ≤ Real.exp L ∧
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ ⌈Real.exp (L ^ (199 / 200 : ℝ))⌉₊ ∧
      (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) ≤ Real.exp (100 * L + 1) ∧
      (⌊Real.exp (2 * L)⌋₊ : ℝ) ≤ Real.exp (2 * L) := by
  refine ⟨?_, Nat.floor_le (Real.exp_pos _).le, Nat.le_ceil _,
    Nat.floor_le (Real.exp_pos _).le, Nat.floor_le (Real.exp_pos _).le⟩
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  simpa only [Nat.cast_one] using Real.one_le_exp (by linarith : 0 ≤ L)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QaV (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    Qab h (Qak W L) ⌊100 * Real.log L⌋₊ :=
  Qbn h (Qak W L) ⌊100 * Real.log L⌋₊ E
    (L ^ (199 / 200 : ℝ)) W L eligible
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW) hE
lemma QbP (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    ∀ p ∈ (QaV h E W L eligible hL hW hE).P ∪
      (QaV h E W L eligible hL hW hE).Q, p ≤ ⌊Real.exp L⌋₊ :=
  fun _ hp => Qe2 h _ _ E _ W L eligible _ _ hE
    (Qce W L (zero_lt_one.trans_le hW) hL) hp
theorem Qaq.QgG (hcol : ColumnEstimate) (hprime : Qaq)
    (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qbk L η d q) →
      let J := Qak W L
      let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qam E L
      let Q := QaG Qp ⌊100 * Real.log L⌋₊
      let data := QaV h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := QbP h E W L eligible hL hW hE
      let g := Qal Qp
      let keep := fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      let weight := Qao Q Qai
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) (fun _ => Qar Qp L) h keep
      ∀ (V : Type) [Fintype V] [DecidableEq V]
        (embed : V → ((j : Fin J) → P j) × ℤ), Function.Injective embed →
      (Fintype.card V : ℝ) ≤ Real.exp (106 * L) →
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      (data.residueLaw B hB).average (fun r => QaF
        (shiftMatrix embed (Qaf Q (fun d => ∏ j, (d j).val) h)
          (Qap Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [QgE hcol h 101 W hh (by norm_num) hW,
    hprime.QdH E W hW] with L htrace hmasses
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qak W L
  let A := L ^ (199 / 200 : ℝ)
  let P := Qaj E A W J
  let Qp := Qam E L
  let Q := QaG Qp ⌊100 * Real.log L⌋₊
  let data := QaV h E W L eligible hL hW hE
  let hB := QbP h E W L eligible hL hW hE
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : Qag A W J ≤ L :=
    Qce W L (zero_lt_one.trans_le hW) hL
  have hP (j : Fin J) : P j ⊆ data.P := Qcm E A W J j
  have hdegree := Qeb W L hW hL
  have hep := Qij L hL
  have hq (q : ℕ) (hq : q ∈ Q) : q ∈ Qav Qp := (mem_filter.mp hq).1
  intro V _ _ embed hinj hdim gate
  apply htrace J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ ⌈Real.exp A⌉₊
    ⌊Real.exp L⌋₊ ⌊Real.exp (100 * L + 1)⌋₊ ⌊Real.exp (2 * L)⌋₊ data hB P Q hP
    hmasses.1 hdegree.1
    (fun j => (hmasses.2.1 j).1) (fun j => (hmasses.2.1 j).2.1)
    (fun j => (hmasses.2.1 j).2.2)
    hmasses.2.2.1 hmasses.2.2.2.2.1 hmasses.2.2.2.2.2 hdegree.2
    (Qbe E A W J) (Qbd E A W J hA.le (by linarith))
    (fun _ hp => Qfr E A W L J hA.le (by linarith) hend hp)
    (fun p hp => hB p (mem_union_left _ hp))
    hep.1 hep.2.1 hep.2.2.1 hep.2.2.2.1 hep.2.2.2.2
    (fun dq hdq => Qe0 h J ⌊100 * Real.log L⌋₊
      E A W L η eligible hA.le (by linarith) hE hη hηone he hdq)
    (fun w j => Qfx E A W L J hA hW hend w j)
    (fun q hqQ => Qcw Qp (fun _ hp => Qa8 hp) (hq q hqQ))
    (fun q hqQ => Qcv Qp (fun _ hp => Qa8 hp) (hq q hqQ))
    Qai (Qal Qp) (Real.exp (4 * J))
    (fun d q => (d, q) ∈ data.pairs) (fun _ => Qar Qp L)
    QbA (fun _ => le_rfl)
    (fun n => by rw [Qdf]; exact QcB Qp n)
    (Real.one_le_exp (by positivity))
    (Qde Qp)
    (fun _ n m hnm => Qdc Qp L n m hnm)
    V embed hinj hdim gate (fun _ _ hp => hp)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qab.pair_cross_coprime {h J M : ℕ}
    (data : Qab h J M) (a b : data.pairs) : a.val.1.Coprime b.val.2 := by
  apply (Nat.disjoint_primeFactors (data.tuple_squarefree _ a.property).ne_zero
    (data.padding_squarefree _ b.property).ne_zero).mp
  exact data.disjoint.mono (data.tuple_pool _ a.property) (data.padding_pool _ b.property)
lemma Qab.pair_product_injective {h J M : ℕ}
    (data : Qab h J M) :
    Function.Injective (fun a : data.pairs => a.val.1 * a.val.2) := by
  intro a b hab
  change a.val.1 * a.val.2 = b.val.1 * b.val.2 at hab
  have hdab : a.val.1 ∣ b.val.1 := (data.pair_cross_coprime a b).dvd_of_dvd_mul_right
    (hab ▸ dvd_mul_right a.val.1 a.val.2)
  have hdba : b.val.1 ∣ a.val.1 := (data.pair_cross_coprime b a).dvd_of_dvd_mul_right
    (hab.symm ▸ dvd_mul_right b.val.1 b.val.2)
  have hd : a.val.1 = b.val.1 := Nat.dvd_antisymm hdab hdba
  have hq : a.val.2 = b.val.2 := by
    rw [← hd] at hab
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (data.tuple_squarefree _ a.property).ne_zero) hab
  exact Subtype.ext (Prod.ext hd hq)
lemma Qab.pairs_card_le {h J M : ℕ}
    (data : Qab h J M) (B : ℕ)
    (hB : ∀ dq ∈ data.pairs, dq.1 * dq.2 ≤ B) : data.pairs.card ≤ B := by
  have hp (a : data.pairs) : 0 < a.val.1 * a.val.2 :=
    Nat.mul_pos (Nat.pos_of_ne_zero (data.tuple_squarefree _ a.property).ne_zero)
      (Nat.pos_of_ne_zero (data.padding_squarefree _ a.property).ne_zero)
  let f : data.pairs → Fin B := fun a =>
    ⟨a.val.1 * a.val.2 - 1, by have := hp a; have := hB _ a.property; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply data.pair_product_injective
    change a.val.1 * a.val.2 = b.val.1 * b.val.2
    have he : a.val.1 * a.val.2 - 1 = b.val.1 * b.val.2 - 1 := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    omega
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
lemma QhN {L η : ℝ} {d q : ℕ}
    (hη : 0 < η) (hηone : η ≤ 1) (he : Qbk L η d q) :
    d * q ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  by_cases hz : d * q = 0
  · simp [hz]
  let j := paddingBin η 0 (Real.log (d * q : ℕ))
  have hj := (QdV L η j hη).mp he.2
  have hx := (Qd0 η 0 (Real.log (d * q : ℕ)) j hη).mp rfl
  simp only [add_zero] at hx
  have hu : Real.log (d * q : ℕ) ≤ 100 * L + 1 := by
    nlinarith [hj.2, hx.2]
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hp : (0 : ℝ) < (d * q : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hu
lemma Qe1 (h J M : ℕ) (E : Finset ℕ)
    (A W L η : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → Qbk L η d q) :
    ((Qbn h J M E A W L eligible hA hW hE).pairs.card : ℝ) ≤
      Real.exp (101 * L) := by
  let data := Qbn h J M E A W L eligible hA hW hE
  have hb : data.pairs.card ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply data.pairs_card_le
    intro dq hdq
    have hm := (Qdh h J M E A W L eligible hA hW hE
      dq.1 dq.2).mp hdq
    exact QhN hη hηone (he _ _ hm.2.2.2)
  have hbr : (data.pairs.card : ℝ) ≤ (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) := by exact_mod_cast hb
  exact (hbr.trans (Nat.floor_le (Real.exp_pos _).le)).trans
    (Real.exp_le_exp.mpr (by linarith))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qea {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (Dmax : ℕ)
    (hmax : ∀ d : (j : Fin J) → P j, (∏ j, (d j).val) ≤ Dmax) :
    Fintype.card ((j : Fin J) → P j) ≤ Dmax := by
  have hp (d : (j : Fin J) → P j) : 0 < ∏ j, (d j).val :=
    prod_pos (fun j _ => (hprime j _ (d j).property).pos)
  let f : ((j : Fin J) → P j) → Fin Dmax := fun d =>
    ⟨(∏ j, (d j).val) - 1, by have := hmax d; have := hp d; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply QcQ hprime hdisjoint
    have he := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    change (∏ j, (a j).val) - 1 = (∏ j, (b j).val) - 1 at he
    change (∏ j, (a j).val) = (∏ j, (b j).val)
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
theorem Qdi (E : Finset ℕ) (W L : ℝ)
    (hW : 1 ≤ W) (hL : 1 ≤ L) :
    let J := Qak W L
    let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
    (Fintype.card (((j : Fin J) → P j) × Fin ⌈Real.exp (103 * L)⌉₊) : ℝ) ≤
      Real.exp (106 * L) := by
  dsimp only
  let J := Qak W L
  let A := L ^ (199 / 200 : ℝ)
  let P := Qaj E A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hend : Qag A W J ≤ L :=
    Qce W L (zero_lt_one.trans_le hW) hL
  have hd : Fintype.card ((j : Fin J) → P j) ≤ ⌊Real.exp (2 * L)⌋₊ := by
    apply Qea P (Qbe E A W J)
      (Qbd E A W J hA.le (zero_le_one.trans hW))
    intro d
    exact QcE E A W L J hA hW hend (mem_image.mpr ⟨d, mem_univ _, rfl⟩)
  have hdc : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) := by
    exact_mod_cast hd
  have hd' : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ Real.exp (2 * L) :=
    hdc.trans (Nat.floor_le (Real.exp_pos _).le)
  have hm : (⌈Real.exp (103 * L)⌉₊ : ℝ) ≤ 2 * Real.exp (103 * L) := by
    have he := Real.one_le_exp (show 0 ≤ 103 * L by linarith)
    have hc : (⌈Real.exp (103 * L)⌉₊ : ℝ) ≤ Real.exp (103 * L) + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ Real.exp (103 * L) from (Real.exp_pos _).le)).le
    linarith
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ Real.exp (2 * L) * (2 * Real.exp (103 * L)) :=
      mul_le_mul hd' hm (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = 2 * (Real.exp (2 * L) * Real.exp (103 * L)) := by ring
    _ = 2 * Real.exp (105 * L) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp L * Real.exp (105 * L) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp L]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
def Qbs {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ) :
    (((j : Fin J) → P j) × Fin N) → (((j : Fin J) → P j) × ℤ) :=
  fun x => (x.1, (x.2.val : ℤ))
lemma Qd6 {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ) :
    Function.Injective (Qbs (P := P) N) := by
  intro a b hab
  apply Prod.ext
  · exact congrArg (fun z : ((j : Fin J) → P j) × ℤ => z.1) hab
  · apply Fin.ext
    have he : (a.2.val : ℤ) = (b.2.val : ℤ) := congrArg Prod.snd hab
    exact_mod_cast he
theorem Qaq.QgC (hcol : ColumnEstimate) (hprime : Qaq)
    (h : ℕ) (hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qbk L η d q) →
      let J := Qak W L
      let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qam E L
      let Q := QaG Qp ⌊100 * Real.log L⌋₊
      let data := QaV h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := QbP h E W L eligible hL hW hE
      let g := Qal Qp
      let keep := fun n => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) n
      let weight := Qao Q Qai
        (fun d q => (d, q) ∈ data.pairs) g (fun d => centeredTuple d.primeFactors)
        L (Real.exp (4 * J)) (fun _ => Qar Qp L) h keep
      let N := ⌈Real.exp (103 * L)⌉₊
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      (data.residueLaw B hB).average (fun r => QaF
        (shiftMatrix (Qbs (P := P) N)
          (Qaf Q (fun d => ∏ j, (d j).val) h)
          (Qap Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + data.residueOrigin r))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) := by
  filter_upwards [hprime.QgG hcol h hh E hE W hW] with L htrace
  intro hL η hη hηone eligible he
  dsimp only
  intro gate
  exact htrace hL η hη hηone eligible he _ (Qbs _)
    (Qd6 _) (Qdi E W L hW hL) gate
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qfi (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L)
    (q : ℕ) (hq : q ∈ QaG (Qam E L) ⌊100 * Real.log L⌋₊) :
    (q : ℝ) ≤ Real.exp (100 * L ^ 2) := by
  have hr := (mem_filter.mp hq).1
  have hsq := Qcw (Qam E L)
    (fun _ hp => Qa8 hp) hr
  have hpool := Qcv (Qam E L)
    (fun _ hp => Qa8 hp) hr
  have hdeg : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L :=
    (show (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) by
      exact_mod_cast (mem_filter.mp hq).2).trans
        (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hL)))
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc
    _ = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    _ ≤ ∏ _p ∈ q.primeFactors, Real.exp L :=
      Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p)
        (fun p hp => Qd2 E L (hpool hp))
    _ = Real.exp ((q.primeFactors.card : ℝ) * L) := by
      rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
lemma Qfj (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ((QaG (Qam E L) ⌊100 * Real.log L⌋₊).card : ℝ) ≤
      Real.exp (100 * L ^ 2) := by
  let Q := QaG (Qam E L) ⌊100 * Real.log L⌋₊
  let N := ⌊Real.exp (100 * L ^ 2)⌋₊
  have hp (q : Q) : 0 < q.val := QiM (Qam E L)
    (fun _ hp => Qa8 hp) (mem_filter.mp q.property).1
  have hq (q : Q) : q.val ≤ N :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mpr (Qfi E L hL _ q.property)
  let f : Q → Fin N := fun q => ⟨q.val - 1, by have := hp q; have := hq q; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have he : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    omega
  have hc : Q.card ≤ N := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  exact (show (Q.card : ℝ) ≤ N by exact_mod_cast hc).trans (Nat.floor_le (Real.exp_pos _).le)
lemma Qfc (E : Finset ℕ) (W L : ℝ) (hW : 1 ≤ W) (hL : 4800 ≤ L) :
    let J := Qak W L
    let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
    let Q := QaG (Qam E L) ⌊100 * Real.log L⌋₊
    (Fintype.card (((j : Fin J) → P j) × (Q × Bool)) : ℝ) ≤ Real.exp (L ^ 4) := by
  dsimp only
  let J := Qak W L
  let A := L ^ (199 / 200 : ℝ)
  let P := Qaj E A W J
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hend : Qag A W J ≤ L := Qce W L (by linarith) (by linarith)
  have hd : Fintype.card ((j : Fin J) → P j) ≤ ⌊Real.exp (2 * L)⌋₊ := by
    apply Qea P (Qbe E A W J)
      (Qbd E A W J hA.le (by linarith))
    intro d
    exact QcE E A W L J hA hW hend (mem_image.mpr ⟨d, mem_univ _, rfl⟩)
  have hd' : (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ Real.exp (2 * L) :=
    (show (Fintype.card ((j : Fin J) → P j) : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hd).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have hq := Qfj E L (by linarith)
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ Real.exp (2 * L) * (Real.exp (100 * L ^ 2) * Real.exp L) := by gcongr
    _ = Real.exp (100 * L ^ 2 + 3 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hL2 : 103 ≤ L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ L ^ 2 - 103 by linarith) (sq_nonneg L)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def FiniteLaw.uniform (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by simp
lemma FiniteLaw.uniform_average {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (FiniteLaw.uniform α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, FiniteLaw.uniform, uniformAverage, ← mul_sum, div_eq_mul_inv]
  ring
theorem Qh4 {D V α β : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype α] [Fintype β]
    (embed : V → D × ℤ) (hinj : Function.Injective embed)
    (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (weight : SignedStep → ℤ → ℝ)
    (hflip : ∀ t n, weight t.flip (n + t.displacement h) = weight t n)
    (μ : FiniteLaw α) (ν : FiniteLaw β) (origin : α → ℤ) (origin' : β → ℤ)
    (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hcompare : ∀ (i : V) (a b : Fin k → D × (Q × Bool)),
      shiftWordEnd (Qaf Q tuple h) (embed i) a =
        shiftWordEnd (Qaf Q tuple h) (embed i) b →
      |μ.average (fun x => Qaa h weight ((embed i).2 + origin x)
          (Qah Q tuple (a, b))) -
        ν.average (fun x => Qaa h weight ((embed i).2 + origin' x)
          (Qah Q tuple (a, b)))| ≤ ε) :
    |μ.average (fun x => QaF (shiftMatrix embed (Qaf Q tuple h)
        (Qap Q tuple h gate (fun t n => weight t (n + origin x))) ^ k)) -
      ν.average (fun x => QaF (shiftMatrix embed (Qaf Q tuple h)
        (Qap Q tuple h gate (fun t n => weight t (n + origin' x))) ^ k))| ≤
      (Fintype.card V : ℝ) * (Fintype.card (D × (Q × Bool)) : ℝ) ^ (2 * k) * ε := by
  apply Qje embed hinj
  intro i a b
  by_cases hend : shiftWordEnd (Qaf Q tuple h) (embed i) a =
      shiftWordEnd (Qaf Q tuple h) (embed i) b
  · have ha (x : α) : QaM embed (Qaf Q tuple h)
        (Qap Q tuple h gate (fun t n => weight t (n + origin x))) k i a b =
        (integerPathMask embed Q tuple h gate (embed i) a *
          integerPathMask embed Q tuple h gate (embed i) b) *
          Qaa h weight ((embed i).2 + origin x) (Qah Q tuple (a, b)) := by
      rw [QaM, if_pos hend]
      exact QcM embed Q tuple h gate weight hflip _ _ a b hend
    have hb (x : β) : QaM embed (Qaf Q tuple h)
        (Qap Q tuple h gate (fun t n => weight t (n + origin' x))) k i a b =
        (integerPathMask embed Q tuple h gate (embed i) a *
          integerPathMask embed Q tuple h gate (embed i) b) *
          Qaa h weight ((embed i).2 + origin' x) (Qah Q tuple (a, b)) := by
      rw [QaM, if_pos hend]
      exact QcM embed Q tuple h gate weight hflip _ _ a b hend
    simp_rw [ha, hb]
    rcases Qcr embed Q tuple h gate (embed i) a with hma | hma <;>
      rcases Qcr embed Q tuple h gate (embed i) b with hmb | hmb
    all_goals simp only [hma, hmb, zero_mul, mul_zero, one_mul, FiniteLaw.average_const,
      sub_self, abs_zero]
    all_goals first | exact hε | exact hcompare i a b hend
  · simpa only [QaM, hend, ite_false, FiniteLaw.average_const, sub_self, abs_zero] using hε
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qju (L : ℝ) (k : ℕ) (v e : ℝ)
    (hL : 4800 ≤ L) (hk : (k : ℝ) ≤ L) (he0 : 0 ≤ e)
    (hv : v ≤ Real.exp (106 * L)) (he : e ≤ Real.exp (L ^ 4)) :
    v * e ^ (2 * k) * Real.exp (-(L ^ 9)) ≤ 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 106 ≤ L ^ 2 := by nlinarith
  have hL4 : 106 ≤ L ^ 4 := hL2.trans (pow_le_pow_right₀ hL1 (by norm_num))
  have h15 : 106 * L ≤ L ^ 5 := by
    have hh := mul_le_mul_of_nonneg_right hL4 hL0
    nlinarith
  have h59 : 3 * L ^ 5 ≤ L ^ 9 := by
    have hh := mul_le_mul_of_nonneg_right (show 3 ≤ L ^ 4 by linarith) (pow_nonneg hL0 5)
    nlinarith
  calc
    _ ≤ Real.exp (106 * L) * (Real.exp (L ^ 4)) ^ (2 * k) * Real.exp (-(L ^ 9)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hv (pow_le_pow_left₀ he0 he _) (pow_nonneg he0 _) (Real.exp_pos _).le
    _ = Real.exp (106 * L + (2 * k : ℕ) * L ^ 4 - L ^ 9) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
    _ ≤ Real.exp (106 * L + 2 * L ^ 5 - L ^ 9) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hk (pow_nonneg hL0 4)
      push_cast
      nlinarith
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma Qjy {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a l : ℕ) (hl : ∀ i, l.Coprime (s i)) (F : (∀ i, ZMod (s i)) → ℝ) :
    uniformAverage (fun z : ∀ i, ZMod (s i) =>
      F (fun i => (a : ZMod (s i)) + (l : ZMod (s i)) * z i)) =
      uniformAverage F := by
  let e : (∀ i, ZMod (s i)) ≃ (∀ i, ZMod (s i)) := Equiv.piCongrRight fun i =>
    (Units.mulLeft (ZMod.unitOfCoprime l (hl i))).trans (Equiv.addLeft (a : ZMod (s i)))
  have he (z : ∀ i, ZMod (s i)) : e z =
      fun i => (a : ZMod (s i)) + (l : ZMod (s i)) * z i := by
    funext i
    change (a : ZMod (s i)) + (ZMod.unitOfCoprime l (hl i) : ZMod (s i)) * z i = _
    rw [ZMod.coe_unitOfCoprime]
  simpa only [he] using Qch e F
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem Qat.QgI
    (hBr : Qat) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n t Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L → (t : ℝ) ≤ L ^ 2 →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (qindex : Fin R → Fin n → Fin Ninput) (pindex : Fin t → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (c : AC0Circuit Ninput),
      (∀ b : (Fin R → QaD n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a l N : ℕ, (∀ i, l.Coprime (s i)) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := QaL s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + l * x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hbase⟩ := hBr.QgY
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbase] with L hbase
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a l N hl hN
  let affineTest := fun i (z : ZMod (s (coord i))) =>
    test i ((a : ZMod (s (coord i))) + (l : ZMod (s (coord i))) * z)
  let F := fun z : ∀ j, ZMod (s j) =>
    let bits := QaL s coord test z
    if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
    then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
    else 0
  let G := fun z : ∀ j, ZMod (s j) =>
    let bits := QaL s coord affineTest z
    if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
    then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
    else 0
  have hbits (z : ∀ j, ZMod (s j)) : QaL s coord affineTest z =
      QaL s coord test (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := rfl
  have hG (z : ∀ j, ZMod (s j)) : G z =
      F (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := by
    dsimp only [G, F]
    rw [hbits]
  have hb := hbase m s hm hmexp hcop hs R n t Ninput M hn hM hR ht
    coord affineTest qindex pindex f c hf hc hsize 0 N hN
  change |uniformAverage (fun x : Fin N => G (fun j => ((0 : ℕ) : ZMod (s j)) + x.val)) -
    uniformAverage G| ≤ Real.exp (-(L ^ 9)) at hb
  have hGfun : G = fun z => F (fun j => (a : ZMod (s j)) + (l : ZMod (s j)) * z j) := funext hG
  rw [hGfun] at hb
  rw [Qjy s a l hl F] at hb
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, zero_add] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
local instance QjP {h J M : ℕ} (data : Qab h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (Qas (data.P ∪ data.Q) i) :=
  ⟨(QbU _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
theorem Qat.QgB (hBr : Qat) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M R s B : ℕ) (data : Qab h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → ((J + M : ℕ) : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      0 < R → ((R + 1 : ℕ) : ℝ) ≤ 4 * L → ((R * J : ℕ) : ℝ) ≤ L ^ 2 →
      ∀ (Q : Finset ℕ), Q ⊆ Qav data.Q →
      ∀ (P : Fin J → Finset ℕ)
        (w : Qad J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ i, ((padding i).primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (label : Fin R × Fin J → ↥(data.P ∪ data.Q)),
      (∀ i j, (label (i, j)).val = (w j i).val) →
      Qac h (columnTupleWord w forward padding) = 0 →
      ∀ (eligible : ℕ → ℕ → Prop) (K : ℝ) (a l N : ℕ),
      (∀ p ∈ data.P ∪ data.Q, l.Coprime p) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let weight := Qao Q Qai eligible
        (Qal data.Q) (fun d => centeredTuple d.primeFactors) L K
        (fun _ => Qar data.Q L) h
        (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
      |uniformAverage (fun x : Fin N => Qaa h weight (a + l * x.val)
          (columnTupleWord w forward padding)) -
        (data.residueLaw B hB).average (fun r => Qaa h weight (data.residueOrigin r)
          (columnTupleWord w forward padding))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcomp⟩ := hBr.QgI
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcomp, eventually_ge_atTop (4800 : ℝ)] with L hcomp hL
  intro h J M R s B data hB hpool hBL hs hJM hpairs hR hRL hRJ Q hQ P w forward padding
    hprime hdisjoint hdeg label hlabel hclosed eligible K a l N hl hN
  let m := Fintype.card ↥data.Q
  let e : Fin m ≃ data.Q := (Fintype.equivFin ↥data.Q).symm
  let primes := data.P ∪ data.Q
  let modulus := Qas primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨(QbU primes (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
  let step := fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)
  let literal := QbO data s e step label
  let F := fun z : ∀ i, ZMod (modulus i) => Qck data s Q e step
    (fun i j => (w j i).val) eligible L K
    (QaL modulus (Qa2 primes literal) (Qcu primes literal) z)
  have hp : ∀ p ∈ primes, p.Prime := fun p hp => data.prime ⟨p, hp⟩
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hb := Qic primes hp B hB
    have hb' : (primes.card : ℝ) ≤ B := by exact_mod_cast hb
    simpa only [Fintype.card_coe] using hb'.trans hBL
  have hm : (m : ℝ) ≤ Real.exp L := by
    have he : m = data.Q.card := by simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
    rw [he]
    have hq : (data.Q.card : ℝ) ≤ primes.card := by
      exact_mod_cast card_le_card (subset_union_right : data.Q ⊆ primes)
    exact hq.trans (by simpa only [Fintype.card_coe] using hcard)
  have hpzero : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod : ∀ i, (modulus i : ℝ) ≤ Real.exp L := by
    intro i
    exact Qid primes (Real.exp L)
      (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL) i
  have hR' : (R : ℝ) ≤ 4 * L := by push_cast at hRL; linarith
  have hsize := Qit data.pairs h s (J + M)
    (QbN data s R m) L (by linarith) hRL hs hJM hpairs
    (data.pair_primeFactors_card)
  have hc := hcomp (Fintype.card primes) modulus hpzero (by linarith)
    (Qif primes hp) hmod (R + 1) m (R * J) _ ⌊400 * Real.log L⌋₊
    hm (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) hRL hRJ
    (Qa2 primes literal) (Qcu primes literal)
    (Qb2 data s R m) (Qb1 data s R m)
    (QaT data.Q Q e (fun t => eligible t.tuple) L K step (fun i j => (w j i).val))
    (Qba data.pairs h s (QbN data s R m))
    (fun b => Qe6 data.Q Q e (fun t => eligible t.tuple) L K step _
      (fun i j => hprime j _ (w j i).property) hL hR' hdeg _ _)
    ((Qiq data.pairs h s _).trans (by norm_num)) hsize a l N (fun i => hl _ ((Fintype.equivFin primes).symm i).property) hN
  change |uniformAverage (fun x : Fin N => F (fun i => (a + l * x.val : ZMod (modulus i)))) -
    uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hc
  let weight := Qao Q Qai eligible
    (Qal data.Q) (fun d => centeredTuple d.primeFactors) L K
    (fun _ => Qar data.Q L) h
    (fun z => ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) z)
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) =
      Qaa h weight n (columnTupleWord w forward padding) :=
    Qe4 data s Q hQ e w forward padding hprime hdisjoint label hlabel
      eligible L K (by linarith) n hR hclosed
  have hmodel : (data.residueLaw B hB).average (fun r =>
      Qaa h weight (data.residueOrigin r) (columnTupleWord w forward padding)) =
      uniformAverage F := by
    rw [← data.residue_average_canonical hB F]
    apply congrArg (data.residueLaw B hB).average
    funext r
    rw [← hF, data.canonical_origin]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : Fin N => Qaa h weight (a + l * x.val)
      (columnTupleWord w forward padding)) =
      (fun x : Fin N => F (fun i => (a + l * x.val : ZMod (modulus i)))) := by
    funext x
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using
      (hF (a + l * x.val)).symm
  rw [hsample]
  exact hc
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qfk (h l : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) :
    ∀ p ∈ (QaV h E W L eligible hL hW hE).P ∪
      (QaV h E W L eligible hL hW hE).Q, l.Coprime p := by
  intro p hp
  have hprime := (QaV h E W L eligible hL hW hE).prime ⟨p, hp⟩
  have hnot : p ∉ E := by
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨j, hj⟩ := QbG.mp hp
      exact (Qa0 hj).2.2.1
    · exact (mem_sdiff.mp hp).2
  exact (hprime.coprime_iff_not_dvd.mpr (fun hd => hnot (hEl p hprime hd))).symm
theorem Qaq.QgF
    (hprime : Qaq) (hBr : Qat) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E)
    (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qbk L η d q) →
      let J := Qak W L
      let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qam E L
      let Q := QaG Qp ⌊100 * Real.log L⌋₊
      let data := QaV h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := QbP h E W L eligible hL hW hE
      let weight := Qao Q Qai
        (fun d q => (d, q) ∈ data.pairs) (Qal Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => Qar Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ (w : Qad J (2 * ⌊L⌋₊) P) (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (padding : Fin (2 * ⌊L⌋₊) → Q),
      Qac h (columnTupleWord w forward (fun i => (padding i).val)) = 0 →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => Qaa h weight (a + l * x.val)
          (columnTupleWord w forward (fun i => (padding i).val))) -
        (data.residueLaw B hB).average (fun r => Qaa h weight (data.residueOrigin r)
          (columnTupleWord w forward (fun i => (padding i).val)))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := hBr.QgB
  refine ⟨A, hA, ?_⟩
  intro h l E hE hEl W hW
  filter_upwards [hcompare, hprime.QdH E W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hcompare hmasses hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qak W L
  let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qam E L
  let Q := QaG Qp ⌊100 * Real.log L⌋₊
  let data := QaV h E W L eligible hL hW hE
  let hB := QbP h E W L eligible hL hW hE
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hmasses.2.2.1
    change 1 ≤ Qae data.P at hp
    rw [hempty] at hp
    norm_num [Qae] at hp
  have hdegree := Qeb W L hW hL
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hJM : ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ L ^ 2 :=
    hdegree.1.trans (by nlinarith)
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hkpos : 0 < ⌊L⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr
    simpa using hL
  have hRL : ((2 * ⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hJ : (J : ℝ) ≤ L / 2 := by
    have hc := QcO W L (by linarith) hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hc
    have hj : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hRJ : ((2 * ⌊L⌋₊ * J : ℕ) : ℝ) ≤ L ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hk hJ (Nat.cast_nonneg J) (by linarith : 0 ≤ L)]
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    Qe1 h J ⌊100 * Real.log L⌋₊ E
      (L ^ (199 / 200 : ℝ)) W L η eligible (Real.rpow_nonneg (by linarith) _)
      (by linarith) hE hL hη hηone he
  intro w forward padding hclosed a N hN
  have hq : Q ⊆ Qav data.Q := fun q hq => (mem_filter.mp hq).1
  exact hcompare h J ⌊100 * Real.log L⌋₊ (2 * ⌊L⌋₊) ⌊L ^ (1 / 10 : ℝ)⌋₊
    ⌊Real.exp L⌋₊ data hB hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair
    (by omega) hRL hRJ Q hq P w forward (fun i => (padding i).val)
    (Qbe E _ W J)
    (Qbd E _ W J (Real.rpow_nonneg (by linarith) _) (by linarith))
    (fun i => (show (((padding i).val.primeFactors.card : ℕ) : ℝ) ≤
      (⌊100 * Real.log L⌋₊ : ℝ) by exact_mod_cast (mem_filter.mp (padding i).property).2).trans hdegree.2)
    (QaS data (fun j => Qcm E _ W J j) w)
    (fun _ _ => rfl) hclosed (fun d q => (d, q) ∈ data.pairs) (Real.exp (4 * J)) a l N
    (Qfk h l E W L eligible hL hW hE hEl) hN
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qaq.QgA (hcol : ColumnEstimate)
    (hprime : Qaq) (hBr : Qat) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qbk L η d q) →
      let J := Qak W L
      let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qam E L
      let Q := QaG Qp ⌊100 * Real.log L⌋₊
      let data := QaV h E W L eligible hL hW hE
      let weight := Qao Q Qai
        (fun d q => (d, q) ∈ data.pairs) (Qal Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => Qar Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => QaF
        (shiftMatrix (Qbs (P := P) ⌈Real.exp (103 * L)⌉₊)
          (Qaf Q (fun d => ∏ j, (d j).val) h)
          (Qap Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, hword⟩ := hprime.QgF hBr
  refine ⟨A, hA, ?_⟩
  intro h l hh E hE hEl W hW
  have hword := hword h l E hE hEl W hW
  filter_upwards [hword, hprime.QgC hcol h hh E hE W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hword htrace hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qak W L
  let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qam E L
  let Q := QaG Qp ⌊100 * Real.log L⌋₊
  let data := QaV h E W L eligible hL hW hE
  let hB := QbP h E W L eligible hL hW hE
  let weight := Qao Q Qai
    (fun d q => (d, q) ∈ data.pairs) (Qal Qp)
    (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
    (fun _ => Qar Qp L) h
    (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
  let D := (j : Fin J) → P j
  let M := ⌈Real.exp (103 * L)⌉₊
  let V := D × Fin M
  let embed : V → D × ℤ := Qbs M
  let tuple : D → ℕ := fun d => ∏ j, (d j).val
  have hprimeP := Qbe E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := Qbd E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hP (j : Fin J) : P j ⊆ data.P := Qcm E _ W J j
  have hsq (q : ℕ) (hq : q ∈ Q) : Squarefree q :=
    Qcw Qp (fun _ hp => Qa8 hp) (mem_filter.mp hq).1
  have hpool (q : ℕ) (hq : q ∈ Q) : q.primeFactors ⊆ data.Q :=
    Qcv Qp (fun _ hp => Qa8 hp) (mem_filter.mp hq).1
  intro gate a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hcompare := Qh4 embed
    (Qd6 M) Q tuple h gate weight
    (QdU Q Qai _ _ _ _ _ _ h _)
    (FiniteLaw.uniform (Fin N)) (data.residueLaw ⌊Real.exp L⌋₊ hB)
    (fun x => (a + l * x.val : ℕ)) data.residueOrigin ⌊L⌋₊ (Real.exp (-(L ^ 9)))
    (Real.exp_pos _).le ?_
  · rw [FiniteLaw.uniform_average] at hcompare
    have herr := Qju L ⌊L⌋₊ (Fintype.card V)
      (Fintype.card (D × (Q × Bool))) hlarge (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (Qdi E W L hW hL)
      (Qfc E W L hW hlarge)
    have hupper := htrace hL η hη hηone eligible he gate
    have hdiff := (le_abs_self _).trans (hcompare.trans herr)
    dsimp only [embed, V, D, tuple, M, weight, data, Q, Qp, P, J] at hdiff
    linarith
  · intro i b c hend
    let enc := Qau Q (b, c)
    have hclosed : Qac h (columnTupleWord enc.2.1 enc.1 (fun j => (enc.2.2 j).val)) = 0 := by
      rw [QbB]
      exact QdO Q tuple h (embed i) b c hend
    have hw := hword hL η hη hηone eligible he enc.2.1 enc.1 enc.2.2 hclosed
      (a + i.2.val) N hN
    rw [QbB] at hw
    have ht := data.residue_average_translate hB
      (fun n => Qaa h weight n (Qah Q tuple (b, c)))
      (fun n m hnm => Qen (data.P ∪ data.Q) h weight _
        (fun t ht z z' hz => Qd7 data hB hP hprimeP hdisjoint
          ⌊L ^ (1 / 10 : ℝ)⌋₊ Q Qai (fun d q => (d, q) ∈ data.pairs)
          (Qal Qp) L (Real.exp (4 * J)) (fun _ => Qar Qp L)
          hsq hpool (Qde Qp)
          (fun _ n m hnm => Qdc Qp L n m hnm)
          b c t ht z z' (fun p => hz p.val p.property)) n m (fun p hp => hnm ⟨p, hp⟩))
      (embed i).2
    have havg : (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
        Qaa h weight ((embed i).2 + data.residueOrigin r)
          (Qah Q tuple (b, c))) =
        (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
          Qaa h weight (data.residueOrigin r)
            (Qah Q tuple (b, c))) := by
      simpa only [add_comm (embed i).2] using ht
    rw [FiniteLaw.uniform_average]
    rw [havg]
    simpa only [embed, Qbs, Nat.cast_add, Nat.cast_mul,
      add_assoc, add_left_comm (a : ℤ)] using hw
end TPC
end OAI
namespace OAI
namespace TPC
def Qec (h l b d : ℕ) (n m : ℤ) : Prop :=
  ∃ q : ℕ,
    (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
    (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qei {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) : ℂ :=
  if gate (∏ j, (e.1 j).val) n m ∧ keep n ∧ keep m then
    Qeg Q u (eligible (∏ j, (e.1 j).val)) (Qal Qp)
      (centeredTuple (∏ j, (e.1 j).val).primeFactors) L K (extra (∏ j, (e.1 j).val))
      (fun z => (Qbl (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        Qar Qp L z) h (∏ j, (e.1 j).val) e.2.val n m
  else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QiN {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ e : ((j : Fin J) → P j) × Q,
    Qei P Q Qp u eligible L K W extra h gate keep e n
      ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) N / (N : ℂ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qeu (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
      m = n + (h * q * d : ℕ) then
    (Qai q * centeredTuple d.primeFactors n : ℝ) *
      Qb8 n * Qb8 m
  else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qev {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ d ∈ Qbt P, ∑ q ∈ R,
    Qeu R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qdm (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (N : ℕ) : ℂ :=
  let J := Qak W L
  let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
  let R := QaG (Qam E L) ⌊100 * Real.log L⌋₊
  Qev P R eligible h (Qec h l b) N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def canonicalRawBin (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    Qdm h l b E W L (QdX L η j) ⌊T⌋₊
end TPC
end OAI
open Finset Filter OAI.TPC
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hb hp
  have hBr : Qat := by
    obtain ⟨K,C,hK,hC,hmain⟩ := hb
    refine ⟨K,C,hK,hC,?_⟩
    intro n c
    apply hmain n c.eval c.depth c.size
    intro P h0 h1
    induction c with
    | literal i b => exact h0 i b
    | andGate v ih => exact (h1 _ (fun i => (v i).eval) (fun i => (v i).depth) (fun i => (v i).size) ih).1
    | orGate v ih => exact (h1 _ (fun i => (v i).eval) (fun i => (v i).depth) (fun i => (v i).size) ih).2
  have hP : Qaq := hp
  have ecolumn : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1.column_bound_exists = (fun (h:ℕ) (C Ce Cs Cw W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)) =>
    ∀ (J M B s D k n K₀ H Y Qmax Dmax : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (F : Finset (Qad J (2 * k) P × (Fin (2 * k) → Q)))
        (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
        (label : (Qad J (2 * k) P × (Fin (2 * k) → Q)) →
          Fin (2 * k) × Fin J → ↥(dP ∪ dQ))
        (_base : ↥(dP ∪ dQ) → Fin B)
        (weight : (Qad J (2 * k) P × (Fin (2 * k) → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (Qad J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
        (A external : ℝ) (cut : Fin (2 * k))
        (u : ℕ → ℝ) (eligible : Qad J (2 * k) P → ℕ → ℕ → Prop)
        (g : ℤ → ℝ) (K : ℝ)
        (extra : Qad J (2 * k) P → ℕ → ℤ → Prop)
        (next : Qad J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
        (origin : (↥(dP ∪ dQ) → Fin B) → ℤ),
        1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
        ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
        ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
        ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        (∀ j, P j ⊆ dP) →
        (∀ j, 1 ≤ Qae (P j)) →
        (∀ j, Qae (P j) ≤ 2 * W) →
        (∀ j, Qae (P j) ≤ L ^ (2 : ℕ)) →
        1 ≤ Qae dP →
        Qae dP ≤ L ^ (2 : ℕ) → Qae dQ ≤ L ^ (2 : ℕ) →
        (M : ℝ) ≤ 100 * Real.log L →
        (∀ j, ∀ p ∈ P j, p.Prime) →
        (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
        (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
        1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
        (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
        (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
        (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
        (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ Dmax) →
        (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
        0 ≤ A → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
        0 ≤ external → external ≤ Real.exp (Ce * L) →
        (∀ a ∈ F, 0 ≤ cap a) →
        (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
        (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
        (∀ a ∈ F, cap a * 2 ^ (2 * k * J + (singletonLabels (label a)).card) ≤ A) →
        (∀ a ∈ F, (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ →
          cap a * 2 ^ (singletonLabels (label a)).card ≤
          Qbg (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L external) →
        (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 → QbL Subtype.val h B
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        2 * k + n * s ≤ D →
        (∀ a ∈ F, ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card →
          n * (s * J) < (singletonLabels (label a)).card) →
        (D : ℝ) ≤ 4 * L → 0 < n → (n : ℝ) ≤ 4 * L → 8 * K₀ ≤ n →
        L ^ (1 / 12 : ℝ) / 32 ≤ (K₀ : ℝ) → (K₀ : ℝ) ≤ L →
        0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
          (fun a b => a.tuple ≠ b.tuple)) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
          (fun a b => a.tuple ≠ b.tuple)) →
        0 ≤ K → (∀ q, 0 ≤ u q) →
        (∀ a ∈ F, ∀ x, weight a x ≤
          QbI Q u eligible g L K extra next (origin x) a.1 a.2) →
        Real.exp (108 * L) * (∑ a ∈ F, |Qa9 (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qab h J M) hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤ limit K J k) := by
    funext h C Ce Cs Cw W L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1.column_bound_exists h C Ce Cs Cw W L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qac) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@QbM) rfl
      (@QbZ) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@QbY) rfl
      (@QbJ) rfl
      (@QbL) rfl
      (@Qae) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
      (@paddingDensity) rfl
      (@integerEdgeKeep) rfl
      (@Qbv) rfl
      (@QbT) rfl
      (@QbI) rfl
      (@Qaz) rfl
      (@Qbg) rfl
  have hz : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1.matrix_bound_exists = (fun (h l:ℕ) (E:Finset ℕ) (W L:ℝ) (eligible:ℕ→ℕ→Prop) (A:ℕ) (B:ℝ) =>
    let J := Qak W L
    let P := Qaj E (L ^ (199 / 200 : ℝ)) W J
    let Qp := Qam E L
    let Q := QaG Qp ⌊100 * Real.log L⌋₊
    let pairs := Qcb P Qp ⌊100 * Real.log L⌋₊ eligible
    let weight := Qao Q Qai
      (fun d q => (d, q) ∈ pairs) (Qal Qp)
      (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
      (fun _ => Qar Qp L) h
      (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ pairs) z)
    ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
    ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
    uniformAverage (fun x : Fin N => QaF
      (shiftMatrix (Qbs (P := P) ⌈Real.exp (103 * L)⌉₊)
        (Qaf Q (fun d => ∏ j, (d j).val) h)
        (Qap Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤ B) := by
    funext h l E W L eligible A B
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1.matrix_bound_exists h l E W L eligible A B
      (@liouville) rfl
      (@Qav) rfl
      (@positivePrefix) rfl
      (@ModFivePrime) rfl
      (@Qa7) rfl
      (@Qb6) rfl
      (@uniformAverage) rfl
      (@Qa1) rfl
      (@Qag) rfl
      (@QaE) rfl
      (@Qam) rfl
      (@QhV) rfl
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@SignedStep.divisor) rfl
      (@Qac) rfl
      (@reverseWord) rfl
      (@PositiveWord) rfl
      (@WordVertex) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@QbM) rfl
      (@QbZ) rfl
      (@Qc8) rfl
      (@ProhibitedSite) rfl
      (@Qae) rfl
      (@Qb9) rfl
      (@Qjr) rfl
      (@Qak) rfl
      (@centeredTuple) rfl
      (@paddingDensity) rfl
      (@integerEdgeKeep) rfl
      (@Qbq) rfl
      (@Qbt) rfl
      (@QaG) rfl
      (@Qcb) rfl
      (@Qaj) rfl
      (@QaF) rfl
      (@shiftMatrix) rfl
      (@Qay) rfl
      (@Qaf) rfl
      (@Qbl) rfl
      (@Qbm) rfl
      (@Qal) rfl
      (@Qai) rfl
      (@Qar) rfl
      (@Qdb) rfl
      (@QdX) rfl
      (@Qb8) rfl
      (@Qeg) rfl
      (@vertexIndicator) rfl
      (@Qap) rfl
      (@Qao) rfl
      (@Qbs) rfl
      (@Qec) rfl
      (@Qei) rfl
      (@QiN) rfl
      (@Qeu) rfl
      (@Qev) rfl
      (@Qdm) rfl
      (@canonicalRawBin) rfl
  try dsimp only
  rw [ecolumn,hz]
  intro zcolumn
  have columnEst : ∀ (h : ℕ) (C Ce Cs Cw W : ℝ)
        (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hW : 1 ≤ W),
        ∀ᶠ L : ℝ in atTop, ∀ (J M B s D k n K₀ H Y Qmax Dmax : ℕ)
          (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
          (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (F : Finset (Qad J (2 * k) P × (Fin (2 * k) → Q)))
          (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
          (label : (Qad J (2 * k) P × (Fin (2 * k) → Q)) →
            Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
          (_base : ↥(data.P ∪ data.Q) → Fin B)
          (weight : (Qad J (2 * k) P × (Fin (2 * k) → Q)) →
            (↥(data.P ∪ data.Q) → Fin B) → ℝ)
          (cap : (Qad J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
          (A external : ℝ) (cut : Fin (2 * k))
          (u : ℕ → ℝ) (eligible : Qad J (2 * k) P → ℕ → ℕ → Prop)
          (g : ℤ → ℝ) (K : ℝ)
          (extra : Qad J (2 * k) P → ℕ → ℤ → Prop)
          (next : Qad J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
          (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ),
          1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
          ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
          ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
          ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
          ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
          (∀ j, P j ⊆ data.P) →
          (∀ j, 1 ≤ Qae (P j)) →
          (∀ j, Qae (P j) ≤ 2 * W) →
          (∀ j, Qae (P j) ≤ L ^ (2 : ℕ)) →
          1 ≤ Qae data.P →
          Qae data.P ≤ L ^ (2 : ℕ) → Qae data.Q ≤ L ^ (2 : ℕ) →
          (M : ℝ) ≤ 100 * Real.log L →
          (∀ j, ∀ p ∈ P j, p.Prime) →
          (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
          (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
          1 ≤ Y → (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
          (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (Dmax : ℝ) ≤ Real.exp (2 * L) →
          (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
          (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
          (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ Dmax) →
          (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
          0 ≤ A → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
          0 ≤ external → external ≤ Real.exp (Ce * L) →
          (∀ a ∈ F, 0 ≤ cap a) →
          (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
          (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
          (∀ a ∈ F, cap a * 2 ^ (2 * k * J + (singletonLabels (label a)).card) ≤ A) →
          (∀ a ∈ F, (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊ →
            cap a * 2 ^ (singletonLabels (label a)).card ≤
            Qbg (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L external) →
          (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
          (∀ a ∈ F, ∀ x, weight a x ≠ 0 → QbL Subtype.val h B
            (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
          2 * k + n * s ≤ D →
          (∀ a ∈ F, ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card →
            n * (s * J) < (singletonLabels (label a)).card) →
          (D : ℝ) ≤ 4 * L → 0 < n → (n : ℝ) ≤ 4 * L → 8 * K₀ ≤ n →
          L ^ (1 / 12 : ℝ) / 32 ≤ (K₀ : ℝ) → (K₀ : ℝ) ≤ L →
          0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
          (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
            (fun a b => a.tuple ≠ b.tuple)) →
          (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
            (fun a b => a.tuple ≠ b.tuple)) →
          0 ≤ K → (∀ q, 0 ≤ u q) →
          (∀ a ∈ F, ∀ x, weight a x ≤
            QbI Q u eligible g L K extra next (origin x) a.1 a.2) →
          Real.exp (108 * L) * (∑ a ∈ F, |Qa9 data hB s D
            (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤
            Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
              2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
            (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
    intro h C Ce Cs Cw W hC hCe hCs hCw hW
    filter_upwards [zcolumn h C Ce Cs Cw W hC hCe hCs hCw hW] with L hs J M B s D k n K₀ H Y Qmax Dmax data
    exact hs J M B s D k n K₀ H Y Qmax Dmax data.P data.Q data.pairs data.primeP data.primeQ data.disjoint data.excluded data.tuple_squarefree data.padding_squarefree data.tuple_card data.padding_card data.tuple_pool data.padding_pool
  exact hP.QgA columnEst hBr
