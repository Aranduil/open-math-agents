import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
lemma Finset.sum_le_sum_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (i : α → β) (hi : Set.InjOn i s) (hs : s.image i ⊆ t)
    (h : ∀ x ∈ s, f x ≤ g (i x)) (hn : ∀ y ∈ t, y ∉ s.image i → 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs hn
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qak (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)
lemma Qb1 (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ Qak S) : u.primeFactors ⊆ S := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  have hUS : U ⊆ S := mem_powerset.mp hU
  rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp))]
  exact hUS
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0
lemma Qd8 {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]
lemma Qi0 {D : ℕ} [NeZero D] (A r : ZMod D) :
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
lemma QiZ {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, Qd8, ih, Qi0]
lemma Qi1 {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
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
theorem QiY {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := Qd8 A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, QiZ] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    Qi1 A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem QiX {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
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
  rw [QiY, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def Qa8 {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N
lemma Qi6 {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |Qa8 A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : Qa8 A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold Qa8
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (QiX A r N) hN'.le
noncomputable def Qb0 {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |Qa8 A N r - 1 / (D : ℝ)|) / 2
theorem Qi7 {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : Qb0 A N ≤ (D : ℝ) / (2 * N) := by
  unfold Qb0
  have hsum : (∑ r : ZMod D, |Qa8 A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |Qa8 A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => Qi6 A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert! this using 1
  ring
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
noncomputable def QbB {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2
noncomputable def kernelTransport {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (y : β) : ℝ :=
  ∑ x, f x * K x y
lemma QgK {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * QbB f g := by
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
    _ = 2 * QbB f g := by unfold QbB; ring
noncomputable def QaQ {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : ℝ :=
  (∑ j, if F x j = y then (1 : ℝ) else 0) / Fintype.card J
instance QjT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
noncomputable def Qbp {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) : ℝ :=
  Qa8 A N ((ZMod.prodEquivPi s hcop).symm r)
noncomputable def crtUniform {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (_r : ∀ i, ZMod (s i)) : ℝ := 1 / (∏ i, s i : ℕ)
lemma QfG {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    Qbp s hcop A N r =
      (∑ j ∈ Finset.range N,
        if ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r
          then (1 : ℝ) else 0) / N := by
  unfold Qbp Qa8 residueCount
  rw [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have heq : A + (j : ZMod (∏ i, s i)) = (ZMod.prodEquivPi s hcop).symm r ↔
      ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r :=
    (ZMod.prodEquivPi s hcop).toEquiv.eq_symm_apply
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, heq]
lemma QfI {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) :
    QbB (Qbp s hcop A N) (crtUniform s) =
      Qb0 A N := by
  unfold QbB Qbp crtUniform Qb0
  congr 1
  exact (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp
    (fun z => |Qa8 A N z - 1 / (∏ i, s i : ℕ)|)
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
lemma average_nonneg (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.average f := sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hf x))
lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
lemma average_sum (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]
lemma QeX (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.average (fun x => f x * c) = μ.average f * c := by
  simp only [average, mul_assoc, sum_mul]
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
lemma Qb9 [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qd5 (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num
lemma Qd4 (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
  classical
  apply (μ.average_mono (g := fun _ => 1) ?_).trans_eq (μ.average_const 1)
  intro x
  split_ifs <;> norm_num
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
noncomputable def QaZ (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)
noncomputable def QdO (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, QdO one p
noncomputable def QbN (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  QaZ one x \ E
noncomputable def Qbr (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ QbN E one x, Real.log p
def Qae : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))
lemma Qho (one : Bool) (x : ℝ) :
    modFiveTheta one x = ∑ p ∈ QaZ one x, Real.log p := by
  simp [modFiveTheta, QaZ, QdO, sum_filter]
lemma Qhn {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ QaZ one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2
lemma log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
lemma QfY (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |Qbr E one x - modFiveTheta one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [Qho]
  have he : Qbr E one x -
      (∑ p ∈ QaZ one x, Real.log p) =
      -(∑ p ∈ QaZ one x ∩ E, Real.log p) := by
    unfold Qbr QbN
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : QaZ one x ∩ E ⊆ QaZ one x)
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
theorem Qfh (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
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
open scoped Classical
namespace FiniteLaw
noncomputable def Qb8 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i)) :
    FiniteLaw (∀ i, A i) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma Qf0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (f : ∀ i, A i → ℝ) :
    (Qb8 μ).average (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).average (f i) := by
  simp only [average, Qb8, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qiu {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
    μ.probability (fun x => ¬E x) = 1 - μ.probability E := by
  have hsum : μ.probability E + μ.probability (fun x => ¬E x) = 1 := by
    unfold probability average
    rw [← sum_add_distrib]
    calc
      _ = ∑ x, μ.weight x := by
        apply sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
      _ = 1 := μ.total
  linarith
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
@[simp] lemma Qck {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAverage (fun _ : α => c) = c := by simp [uniformAverage]
lemma Qcl {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : uniformAverage (fun x => f (e x)) = uniformAverage f := by
  unfold uniformAverage
  rw [e.sum_comp, Fintype.card_congr e]
lemma Qcm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformAverage (fun x : α × β => f x.1 x.2) =
      uniformAverage (fun x => uniformAverage (f x)) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type', Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring
lemma Qej {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (S : Finset ι)
    (f : (∀ i : S, β i) → ℝ) :
    uniformAverage (fun x : ∀ i, β i => f (fun i : S => x i)) = uniformAverage f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) β
  calc
    _ = uniformAverage (fun x : (∀ i : S, β i) × (∀ i : {i // i ∉ S}, β i) => f x.1) :=
      Qcl e (fun x => f x.1)
    _ = uniformAverage f := by
      rw [Qcm (fun (x : ∀ i : S, β i)
        (_y : ∀ i : {i // i ∉ S}, β i) => f x)]
      simp only [Qck]
lemma Qes {α : Type*} [Fintype α] (f : α → ℝ)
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
lemma QfH {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, Qbp s hcop A N r * F r) =
      uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) := by
  simp_rw [QfG, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => F (ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))))) N).symm
lemma Qdg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, crtUniform s r * F r) = uniformAverage F := by
  unfold crtUniform uniformAverage
  rw [← Finset.mul_sum]
  simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  ring
theorem QfJ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → ℝ) (hF : ∀ r, |F r| ≤ 1) :
    |uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) -
      uniformAverage F| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  have h := QgK (Qbp s hcop A N) (crtUniform s) F hF
  rw [QfH, Qdg] at h
  calc
    _ ≤ 2 * QbB (Qbp s hcop A N) (crtUniform s) := h
    _ = 2 * Qb0 A N := by rw [QfI]
    _ ≤ 2 * ((∏ i, s i : ℕ) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (Qi7 A N hN) (by norm_num)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [DecidableEq α] {N : ℕ}
def Qbd (label : Fin N → α) (perfect : Finset (Fin N))
    (i : Fin N) : Finset (Fin N) :=
  let p := perfect.filter (fun j => label j = label i)
  if p.Nonempty then p else univ.filter (fun j => label j = label i)
lemma Qfs (label : Fin N → α)
    (perfect : Finset (Fin N)) (i : Fin N) :
    (Qbd label perfect i).Nonempty := by
  dsimp only [Qbd]
  split_ifs with h
  · exact h
  · exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
def Qbz (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) : Fin N :=
  (Qbd label perfect i).min'
    (Qfs label perfect i)
lemma Qfu (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    Qbz label perfect i ∈ Qbd label perfect i :=
  min'_mem _ _
theorem Qb7 (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    label (Qbz label perfect i) = label i := by
  have hm := Qfu label perfect i
  dsimp only [Qbd] at hm
  split_ifs at hm <;> exact (mem_filter.mp hm).2
theorem Qft (label : Fin N → α) (perfect : Finset (Fin N))
    (i j : Fin N) : Qbz label perfect i = Qbz label perfect j ↔
      label i = label j := by
  constructor
  · intro h
    exact (Qb7 label perfect i).symm.trans
      ((congrArg label h).trans (Qb7 label perfect j))
  · intro h
    have hc : Qbd label perfect i =
        Qbd label perfect j := by
      simp only [Qbd, h]
    unfold Qbz
    simp only [hc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev CrudeWordCode (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)
theorem Qe5 (R N D : ℕ) :
    Fintype.card (CrudeWordCode R N D) = 2 ^ R * (N ^ N * (D ^ N * 2 ^ N)) := by
  simp only [CrudeWordCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
theorem FiniteLaw.Qiv {A I : Type*} [Fintype A] [Fintype I]
    (μ : FiniteLaw A) (E : I → A → Prop) :
    μ.probability (fun x => ∃ i, E i x) ≤ ∑ i, μ.probability (E i) := by
  classical
  unfold FiniteLaw.probability
  rw [← μ.average_sum]
  apply μ.average_mono
  intro x
  by_cases hx : ∃ i, E i x
  · obtain ⟨i, hi⟩ := hx
    simp only [if_pos (show ∃ j, E j x from ⟨i, hi⟩)]
    apply (le_trans ?_ (single_le_sum (f := fun i => if E i x then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ i)))
    simp [hi]
  · simp only [if_neg hx]
    exact sum_nonneg (fun i _ => by split_ifs <;> norm_num)
lemma Qe6 (R N D : ℕ) :
    (Fintype.card (CrudeWordCode R N D) : ℝ) ≤
      Real.exp (R * Real.log 2 + N * Real.log (N + 1) +
        N * Real.log (D + 1) + N * Real.log 2) := by
  have hp (n k : ℕ) : (n : ℝ) ^ k ≤ Real.exp ((k : ℝ) * Real.log (n + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < n + 1)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k
  have htwo (k : ℕ) : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [Qe5]
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ R * (Real.exp ((N : ℝ) * Real.log (N + 1)) *
        (Real.exp ((N : ℝ) * Real.log (D + 1)) * 2 ^ N)) := by
      gcongr
      · exact hp N N
      · exact hp D N
    _ = _ := by rw [htwo, htwo, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgG (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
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
lemma Qhh (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hh := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith
theorem Qae.log_error (hP : Qae) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |modFiveTheta one x - modFiveDensity one * x| ≤ K * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨24 * C / c ^ 4, by positivity, fun one x hx => ?_⟩
  apply (h one x hx).trans
  have hh := mul_le_mul_of_nonneg_left (QgG c x hc (by linarith))
    (mul_nonneg hC (by linarith : 0 ≤ x))
  convert! hh using 1
  ring
theorem Qae.QfZ (hP : Qae) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |Qbr E one x - modFiveDensity one * x| ≤
        K * x / Real.log x ^ 2 := by
  obtain ⟨K, hK, h⟩ := hP.log_error
  let D : ℝ := ∑ p ∈ E, Real.log p
  have hD : 0 ≤ D := sum_nonneg (fun p _ => log_nat_nonneg p)
  refine ⟨K + 2 * D, by positivity, fun one x hx => ?_⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hd : D ≤ 2 * D * x / Real.log x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    have hh := mul_le_mul_of_nonneg_left (Qhh x (by linarith)) hD
    nlinarith [hh]
  calc
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| + D := by
      calc
        _ = |(modFiveTheta one x - modFiveDensity one * x) +
            (Qbr E one x - modFiveTheta one x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (QfY E one x)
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
lemma QcO {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
lemma Qd6 (K x E : ℝ) (hK : 0 ≤ K)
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
lemma QiO (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |deriv reciprocalLog x * E| ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(QcO hx).deriv, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ ((Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) *
        (K * x / Real.log x ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < x * Real.log x ^ 4)).mp
      field_simp
      nlinarith [sq_nonneg (Real.log x - 1), mul_nonneg hK (sq_nonneg (Real.log x - 1))]
theorem QiP (c : ℕ → ℝ) (α K a b : ℝ) (hK : 0 ≤ K)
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
    fun x hx => (QcO (hx1 x hx)).differentiableAt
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
      exact (QcO (hx1 x hx)).deriv
  have hAbel := Qfh c α a b ha0.le hab reciprocalLog hf hdf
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
        exact QiO K x _ hK (hx1 x ⟨hx.1.le, hx.2⟩)
          (hlx x ⟨hx.1.le, hx.2⟩) (hE x ⟨hx.1.le, hx.2⟩))) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hbound
    apply hbound.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * K) hbnonneg]
  have hA := Qd6 K a _ hK ha0 hla (hE a ⟨le_rfl, hab⟩)
  have hB := Qd6 K b _ hK (zero_lt_one.trans hb1)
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
omit [Fintype ι] in
@[simp] lemma QbP (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : S) : joinCoordinates S x y i = x i := by simp [joinCoordinates, i.property]
omit [Fintype ι] in
@[simp] lemma QdH (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : {i // i ∉ S}) : joinCoordinates S x y i = y i := by simp [joinCoordinates, i.property]
namespace FiniteLaw
variable [Fintype A]
lemma QcA (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (independent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold probability
  calc
    _ = (independent μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (independent μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := Qb9 μ (fun i x => if E i x then 1 else 0)
lemma Qg1 (μ : ι → FiniteLaw A) (S : Finset ι)
    (x : S → A) (y : {i // i ∉ S} → A) :
    (independent μ).weight (joinCoordinates S x y) =
      (independent (fun i : S => μ i)).weight x *
      (independent (fun i : {i // i ∉ S} => μ i)).weight y := by
  change (∏ i, (μ i).weight (joinCoordinates S x y i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [QbP, QdH, independent]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
lemma QgV (μ : ι → FiniteLaw A) (S : Finset ι) (f : (ι → A) → ℝ) :
    (independent μ).average f =
      (independent (fun i : {i // i ∉ S} => μ i)).average (fun y =>
        (independent (fun i : S => μ i)).average (fun x => f (joinCoordinates S x y))) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => A)
  calc
    _ = ∑ z : (S → A) × ({i // i ∉ S} → A),
        (independent μ).weight (joinCoordinates S z.1 z.2) *
          f (joinCoordinates S z.1 z.2) := by
      exact (e.symm.sum_comp (fun z => (independent μ).weight z * f z)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Qg1, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring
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
lemma QdC [DecidableEq ι] (μ : ι → FiniteLaw α)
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
  rw [he, QcA μ (fun i x => g i x = y i)]
  simp only [hg, independent]
end TPC.FiniteLaw
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def booleanLaw (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw Bool where
  weight b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [hq0, sub_nonneg.mpr hq1]
  total := by simp
noncomputable def QcH (a : Bool) : FiniteLaw Bool :=
  booleanLaw (if a then 4 / 5 else 0) (by cases a <;> norm_num)
    (by cases a <;> norm_num)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QbR (Q : Finset ℕ) (a : Q → Bool) :
    FiniteLaw (Q → Bool) := FiniteLaw.independent (fun p => QcH (a p))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QbA (E : Finset ℕ) (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p ∧ p ∉ E then Real.log p else 0
lemma QhK (E : Finset ℕ) (one : Bool) (x : ℝ) :
    QaH (QbA E one) x =
      Qbr E one x := by
  unfold QaH Qbr QbN
    QaZ QbA
  rw [sdiff_eq_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : ModFivePrime one p <;> by_cases he : p ∈ E <;> simp [h, he]
noncomputable def QaW (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)
lemma Qhl {E : Finset ℕ} {one : Bool} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ QaW E one a b ↔
      a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ ModFivePrime one p ∧ p ∉ E := by
  simp only [QaW, mem_filter, mem_Ioc]
  rw [Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto
lemma Qhm (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ QaW E one a b, 1 / (p : ℝ)) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog p * QbA E one p := by
  rw [QaW, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    rw [if_pos hs]
    unfold QbA
    rw [if_pos hs]
    unfold reciprocalLog
    field_simp
  · simp [QbA, hs]
theorem Qae.band_error (hP : Qae) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (A B : ℝ), 1 ≤ A → A ≤ B →
      |(∑ p ∈ QaW E one (Real.exp A) (Real.exp B), 1 / (p : ℝ)) -
          modFiveDensity one * (Real.log B - Real.log A)| ≤ 4 * K / A := by
  obtain ⟨K, hK, h⟩ := hP.QfZ E
  refine ⟨K, hK, fun one A B hA hAB => ?_⟩
  rw [Qhm]
  have hh := QiP (QbA E one) (modFiveDensity one)
    K (Real.exp A) (Real.exp B) hK (Real.exp_le_exp.mpr hA)
      (Real.exp_le_exp.mpr hAB) (fun x hx => by
        rw [QhK]
        apply h one x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans ((Real.exp_le_exp.mpr hA).trans hx.1))
  simpa only [Real.log_exp] using hh
theorem Qae.Qff (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      W ≤ (∑ p ∈ QaW E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ∧
      (∑ p ∈ QaW E true (Real.exp A)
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
noncomputable def Qar (A W : ℝ) (i : ℕ) : ℝ :=
  A * Real.exp (6 * W * i)
noncomputable def QaJ (E : Finset ℕ) (A W : ℝ) (i : ℕ) : Finset ℕ :=
  QaW E true (Real.exp (Qar A W i))
    (Real.exp (Qar A W (i + 1)))
noncomputable def Qan (E : Finset ℕ) (L : ℝ) : Finset ℕ :=
  QbN E false (Real.exp L)
lemma Qd2 (A W : ℝ) : Qar A W 0 = A := by
  simp [Qar]
lemma Qij (A W : ℝ) (i : ℕ) :
    Qar A W (i + 1) = Qar A W i * Real.exp (6 * W) := by
  unfold Qar
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  ring
lemma QbX (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Monotone (Qar A W) := by
  intro i j hij
  unfold Qar
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
lemma Qby {E : Finset ℕ} {A W : ℝ} {i p : ℕ}
    (hp : p ∈ QaJ E A W i) :
    p.Prime ∧ p % 5 = 1 ∧ p ∉ E ∧
      Qar A W i < Real.log p ∧
      Real.log p ≤ Qar A W (i + 1) := by
  obtain ⟨hlo, hhi, hs, he⟩ := (Qhl (Real.exp_pos _).le
    (Real.exp_pos _).le).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hs.1.pos
  refine ⟨hs.1, hs.2, he, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp0 hhi
lemma Qfe (E : Finset ℕ) (A W : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Pairwise (fun i j => Disjoint (QaJ E A W i) (QaJ E A W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := Qby hpi
  have hj := Qby hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := QbX A W hA hW (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hh := QbX A W hA hW (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2.2.2, hi.2.2.2.1]
lemma Qfg (E : Finset ℕ) (A W L : ℝ) (i : ℕ) :
    Disjoint (QaJ E A W i) (Qan E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hpc := (Qby hp).2.1
  have hqc := (mem_filter.mp (mem_sdiff.mp hq).1).2.2
  exact hqc hpc
lemma Qfd {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) {J i p : ℕ} (hi : i < J)
    (hL : Qar A W J ≤ L) (hp : p ∈ QaJ E A W i) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  have hh := Qby hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hh.1.pos
  have hlo : A < Real.log p := by
    have hmono := QbX A W hA hW (Nat.zero_le i)
    rw [Qd2] at hmono
    exact hmono.trans_lt hh.2.2.2.1
  have hhi : Real.log p ≤ L := hh.2.2.2.2.trans
    ((QbX A W hA hW (Nat.succ_le_of_lt hi)).trans hL)
  constructor
  · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hlo
  · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hhi
theorem Qae.Qfi (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ i : ℕ,
      (QaJ E A W i).Nonempty ∧
      W ≤ (∑ p ∈ QaJ E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ QaJ E A W i, 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨A₀, hA₀, hmass⟩ := hP.Qff E W hW
  refine ⟨A₀, hA₀, fun A hA i => ?_⟩
  have hA0 : 0 ≤ A := (zero_le_one.trans hA₀).trans hA
  have hlower : A₀ ≤ Qar A W i := by
    calc
      A₀ ≤ A := hA
      _ = Qar A W 0 := (Qd2 A W).symm
      _ ≤ _ := QbX A W hA0 hW.le (Nat.zero_le _)
  have hh := hmass (Qar A W i) hlower
  rw [← Qij] at hh
  change W ≤ (∑ p ∈ QaJ E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ QaJ E A W i, 1 / (p : ℝ)) ≤ 2 * W at hh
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
lemma QcE {E : Finset ℕ} {L : ℝ} {p : ℕ}
    (hp : p ∈ Qan E L) : p.Prime :=
  (mem_filter.mp (mem_sdiff.mp hp).1).2.1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
variable {α β : Type*} [Fintype α]
lemma Qc6 (μ : FiniteLaw α) (s : Finset β) (F : β → α → ℝ) :
    μ.average (fun x => ∑ b ∈ s, F b x) = ∑ b ∈ s, μ.average (F b) := by
  simp only [average, mul_sum]
  exact sum_comm
end FiniteLaw
noncomputable def paddingBin (η c x : ℝ) : ℤ := ⌊(x + c) / η⌋
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa6 (p : ℕ) (hp : 2 ≤ p) : FiniteLaw Bool :=
  booleanLaw (1 / (p : ℝ)) (by positivity) (by
    apply (div_le_one (by exact_mod_cast (by omega : 0 < p))).mpr
    exact_mod_cast (by omega : 1 ≤ p))
noncomputable def QbE (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Bool) :=
  FiniteLaw.independent (fun p : Q => Qa6 p (hQ p p.property))
noncomputable def QaM (Q : Finset ℕ) (a : Q → Bool) : ℝ :=
  ∏ p : Q, if a p then 5 else 1
noncomputable def Qce (Q : Finset ℕ) (b : Q → Bool) : ℝ :=
  ∏ p : Q, if b p then 4 else 1
def Qb3 (Q : Finset ℕ) (a b : Q → Bool) : Prop :=
  ∀ p, b p = true → a p = true
lemma QhI (a b : Bool) :
    (QcH a).weight b * (if a then 5 else 1) =
      if b then (if a then 4 else 0) else 1 := by
  cases a <;> cases b <;> norm_num [QcH, booleanLaw]
lemma QhC (Q : Finset ℕ) (a b : Q → Bool) :
    (QbR Q a).weight b * QaM Q a =
      if Qb3 Q a b then Qce Q b else 0 := by
  simp only [QbR, FiniteLaw.independent, QaM,
    ← prod_mul_distrib, QhI]
  by_cases hs : Qb3 Q a b
  · rw [if_pos hs]
    unfold Qce
    apply prod_congr rfl
    intro p _
    cases hb : b p
    · simp
    · simp [hs p hb]
  · rw [if_neg hs]
    change ¬ ∀ p : Q, b p = true → a p = true at hs
    push Not at hs
    obtain ⟨p, hb, ha⟩ := hs
    apply prod_eq_zero (mem_univ p)
    simp [hb, ha]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbj (Q : Finset ℕ) (b : Q → Bool) : Finset Q :=
  univ.filter (fun p => b p = true)
lemma QdT (Q : Finset ℕ) (a : Q → Bool) :
    QaM Q a = (5 : ℝ) ^ (Qbj Q a).card := by
  rw [← prod_const]
  simp only [Qbj, prod_filter, QaM]
lemma Qhu (Q : Finset ℕ) (b : Q → Bool) :
    Qce Q b = (4 : ℝ) ^ (Qbj Q b).card := by
  rw [← prod_const]
  simp only [Qbj, prod_filter, Qce]
noncomputable def QaX (Q : Finset ℕ) (b : Q → Bool) : ℕ :=
  ∏ p ∈ Qbj Q b, p.val
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaE (Q : Finset ℕ) (a : Q → Bool) : Finset ℕ :=
  (Qbj Q a).image Subtype.val
lemma Qcd (Q : Finset ℕ) (a : Q → Bool) :
    QaE Q a ⊆ Q := by
  intro p hp
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  exact u.property
lemma Qa5 (Q : Finset ℕ) (a : Q → Bool) (p : Q) :
    p.val ∈ QaE Q a ↔ a p = true := by
  constructor
  · intro hp
    obtain ⟨u, hu, he⟩ := mem_image.mp hp
    have hup : u = p := Subtype.ext he
    subst u
    exact (mem_filter.mp hu).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩
lemma QcG (Q : Finset ℕ) (b : Q → Bool) :
    QaX Q b = ∏ p ∈ QaE Q b, p := by
  rw [QaE, prod_image]
  · rfl
  · intro p _ q _ hpq
    exact Subtype.ext hpq
lemma Qcf (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : (QaX Q b).primeFactors = QaE Q b := by
  rw [QcG, Nat.primeFactors_prod]
  exact fun p hp => hQ p (Qcd Q b hp)
lemma Qcb (Q : Finset ℕ) (a : Q → Bool) :
    (QaE Q a).card = (Qbj Q a).card := by
  exact card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)
lemma QdW (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (a b : Q → Bool) :
    Qb3 Q a b ↔
      (QaX Q b).primeFactors ⊆ QaE Q a := by
  rw [Qcf Q hQ b]
  constructor
  · intro h p hp
    have hpQ := Qcd Q b hp
    exact (Qa5 Q a ⟨p, hpQ⟩).mpr
      (h ⟨p, hpQ⟩ ((Qa5 Q b ⟨p, hpQ⟩).mp hp))
  · intro h p hp
    exact (Qa5 Q a p).mp
      (h ((Qa5 Q b p).mpr hp))
lemma QhA (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Function.Injective (QaX Q) := by
  intro b c hbc
  have hsets : QaE Q b = QaE Q c := by
    simpa only [Qcf Q hQ] using congrArg Nat.primeFactors hbc
  funext p
  have he : (b p = true) ↔ (c p = true) := by
    rw [← Qa5 Q b p, ← Qa5 Q c p, hsets]
  cases hb : b p <;> cases hc : c p <;> simp_all
lemma QhB (Q : Finset ℕ) (b : Q → Bool) :
    QaX Q b ∈ Qak Q := by
  rw [Qak, QcG]
  exact mem_image.mpr ⟨QaE Q b,
    mem_powerset.mpr (Qcd Q b), rfl⟩
lemma Qdt (Q : Finset ℕ) (q : ℕ) (hq : q ∈ Qak Q) :
    ∃ b : Q → Bool, QaX Q b = q := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hq
  have hSQ := mem_powerset.mp hS
  let b : Q → Bool := fun p => decide (p.val ∈ S)
  have hb : QaE Q b = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
      simpa only [Qbj, mem_filter, mem_univ, true_and, b,
        decide_eq_true_eq] using hu
    · intro hp
      exact (Qa5 Q b ⟨p, hSQ hp⟩).mpr (by simp [b, hp])
  exact ⟨b, by rw [QcG, hb]⟩
noncomputable def QcD (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (Q → Bool) ≃ Qak Q :=
  Equiv.ofBijective (fun b => ⟨QaX Q b, QhB Q b⟩)
    ⟨fun _ _ h => QhA Q hQ (congrArg Subtype.val h), by
      intro q
      obtain ⟨b, hb⟩ := Qdt Q q q.property
      exact ⟨b, Subtype.ext hb⟩⟩
lemma QhD (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (a : Q → Bool) :
    (∑ q ∈ Qak Q,
      if q.primeFactors ⊆ QaE Q a then (4 : ℝ) ^ q.primeFactors.card else 0) =
        QaM Q a := by
  let F (q : Qak Q) : ℝ :=
    if q.val.primeFactors ⊆ QaE Q a then (4 : ℝ) ^ q.val.primeFactors.card else 0
  have he (b : Q → Bool) : F (QcD Q hQ b) =
      (QbR Q a).weight b * QaM Q a := by
    rw [QhC]
    change (if (QaX Q b).primeFactors ⊆ QaE Q a
      then (4 : ℝ) ^ (QaX Q b).primeFactors.card else 0) = _
    have hs := QdW Q hQ a b
    rw [Qcf Q hQ b] at hs
    simp only [← hs,
      Qcf Q hQ b, Qcb,
      Qhu]
  calc
    _ = ∑ q : Qak Q, F q := (sum_coe_sort _ (fun q : ℕ =>
      if q.primeFactors ⊆ QaE Q a then (4 : ℝ) ^ q.primeFactors.card else 0)).symm
    _ = ∑ b : Q → Bool, F (QcD Q hQ b) :=
      ((QcD Q hQ).sum_comp F).symm
    _ = ∑ b : Q → Bool, (QbR Q a).weight b * QaM Q a :=
      sum_congr rfl (fun b _ => he b)
    _ = QaM Q a := by
      rw [← sum_mul, (QbR Q a).total, one_mul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def booleanCount {ι : Type*} [Fintype ι] (a : ι → Bool) : ℝ :=
  ∑ i, if a i then 1 else 0
lemma Qe0 {ι : Type*} [Fintype ι] (a : ι → Bool) :
    booleanCount a = ((univ.filter (fun i => a i = true)).card : ℝ) := by
  exact sum_boole (fun i => a i = true) univ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QdA {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (μ : ι → FiniteLaw A) (i : ι) (f : A → ℝ) :
    (FiniteLaw.independent μ).average (fun x => f (x i)) = (μ i).average f := by
  have hh := FiniteLaw.Qb9 μ (fun j x => if j = i then f x else 1)
  have he (j : ι) : (μ j).average (fun x => if j = i then f x else 1) =
      if j = i then (μ i).average f else 1 := by
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  simpa only [he, prod_ite_eq', mem_univ, ite_true] using hh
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
lemma QaY {n : ℕ} (f : BooleanCube n → ℝ) (c : ℝ) :
    cubeAverage (fun x => c * f x) = c * cubeAverage f := by
  simp only [cubeAverage, ← Finset.mul_sum, mul_div_assoc]
@[simp] lemma Qdh {n : ℕ} (c : ℝ) :
    cubeAverage (fun _ : BooleanCube n => c) = c := by
  simp [cubeAverage, Finset.sum_const]
lemma cubeAverage_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BooleanCube n → ℝ) :
    cubeAverage (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cubeAverage (f i) := by
  simp only [cubeAverage, Finset.sum_div]
  rw [Finset.sum_comm]
lemma QfL {n : ℕ} {f g : BooleanCube n → ℝ}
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
lemma Qdj {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n)
    (hf : ∀ x, f (flipBit i x) = -f x) : cubeAverage f = 0 := by
  have hsum : (∑ x, f (flipBit i x)) = ∑ x, f x :=
    (flipBit i).sum_comp f
  simp_rw [hf] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, f x) = 0 := by linarith
  simp [cubeAverage, hz]
lemma Qcy {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    cubeAverage (walsh S) = 0 := by
  obtain ⟨i, hi⟩ := hS
  apply Qdj _ i
  intro x
  simp [walsh_flipBit, hi]
lemma QfN {n : ℕ} (S T : Finset (Fin n)) :
    cubeAverage (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst T; simp
  · rw [if_neg hST]
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      simpa only [Finset.ext_iff, not_forall] using hST
    obtain ⟨i, hi⟩ := hex
    apply Qdj _ i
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
noncomputable def QaB {n : ℕ} (f : BooleanCube n → ℝ)
    (S : Finset (Fin n)) : ℝ := cubeAverage (fun x => f x * walsh S x)
noncomputable def QaO {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : ℝ :=
  ∑ S ∈ lowWalshSets n t, QaB f S * walsh S x
noncomputable def lowWalshMass {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ lowWalshSets n t, |QaB f S|
lemma QfK {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (QaO f t) = 0 := by
  change cubeAverage (fun x => ∑ S ∈ lowWalshSets n t, QaB f S * walsh S x) = 0
  rw [cubeAverage_sum]
  apply Finset.sum_eq_zero
  intro S hS
  rw [QaY, Qcy (mem_filter.mp hS).2.1, mul_zero]
lemma QdM {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : |QaO f t x| ≤ lowWalshMass f t := by
  unfold QaO lowWalshMass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  simp
lemma Qhi {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    cubeAverage (fun x => QaO f t x * walsh S x) = QaB f S := by
  simp only [QaO, Finset.sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, QaY, QfN]
  simp [hS]
noncomputable def QaK {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (x : BooleanCube n) : ℝ :=
  (f x - QaO f t x + a) / (1 + a)
lemma Qfz {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    ∀ x, 0 ≤ QaK f t a x := by
  intro x
  apply div_nonneg _ (by linarith)
  have hH := (le_abs_self (QaO f t x)).trans
    ((QdM f t x).trans hmass)
  linarith [hf x]
lemma Qdi {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : cubeAverage f = 1) (ha : 0 ≤ a) :
    cubeAverage (QaK f t a) = 1 := by
  have hden : 1 + a ≠ 0 := by linarith
  unfold QaK
  simp only [div_eq_mul_inv]
  simp_rw [mul_comm _ (1 + a)⁻¹]
  rw [QaY, cubeAverage_add, cubeAverage_sub,
    hf, QfK, Qdh]
  field_simp
  ring
lemma Qfy {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    QaB (QaK f t a) S = 0 := by
  unfold QaB QaK
  have heq : (fun x => (f x - QaO f t x + a) / (1 + a) * walsh S x) =
      fun x => (1 + a)⁻¹ *
        ((f x * walsh S x - QaO f t x * walsh S x) + a * walsh S x) := by
    funext x
    ring
  rw [heq, QaY, cubeAverage_add, cubeAverage_sub,
    Qhi f t S hS, QaY,
    Qcy (mem_filter.mp hS).2.1]
  change (1 + a)⁻¹ * (QaB f S - QaB f S + a * 0) = 0
  ring
theorem QfB {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    cubeAverage (fun x => |QaK f t a x - f x|) / 2 ≤ 3 * a / 2 := by
  have hden : 0 < 1 + a := by linarith
  have hpoint (x : BooleanCube n) :
      |QaK f t a x - f x| ≤ a * (2 + f x) := by
    have hdiff : QaK f t a x - f x =
        (-QaO f t x + a * (1 - f x)) / (1 + a) := by
      unfold QaK
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hden]
    apply (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1 + a)).trans
    have hH := (QdM f t x).trans hmass
    have hF : |1 - f x| ≤ 1 + f x := by
      rw [abs_le]
      constructor <;> linarith [hf x]
    calc
      |-QaO f t x + a * (1 - f x)| ≤
          |QaO f t x| + a * |1 - f x| := by
        simpa [abs_mul, abs_of_nonneg ha] using
          abs_add_le (-QaO f t x) (a * (1 - f x))
      _ ≤ a + a * (1 + f x) := add_le_add hH (mul_le_mul_of_nonneg_left hF ha)
      _ = a * (2 + f x) := by ring
  have hav := QfL hpoint
  rw [QaY, cubeAverage_add, Qdh, hmean] at hav
  linarith
noncomputable def cubePattern {n : ℕ} (S : Finset (Fin n))
    (z x : BooleanCube n) : ℝ := if ∀ i ∈ S, x i = z i then 1 else 0
lemma QfO {n : ℕ} (S : Finset (Fin n))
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
lemma QfM {n : ℕ} (g : BooleanCube n → ℝ)
    (S : Finset (Fin n)) (z : BooleanCube n) (hmean : cubeAverage g = 1)
    (hcoeff : ∀ T ⊆ S, T.Nonempty → QaB g T = 0) :
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card := by
  have hsum : (∑ T ∈ S.powerset, walsh T z * QaB g T) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simpa [QaB] using hmean
    · intro T hT hne
      rw [hcoeff T (mem_powerset.mp hT) (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
    · simp
  have hscale : (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) = 1 := by
    calc
      (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) =
          cubeAverage (fun x => (2 : ℝ) ^ S.card * (g x * cubePattern S z x)) :=
        (QaY _ _).symm
      _ = cubeAverage (fun x => ∑ T ∈ S.powerset,
          walsh T z * (g x * walsh T x)) := by
        congr 1
        funext x
        rw [mul_left_comm, QfO, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = ∑ T ∈ S.powerset, walsh T z * QaB g T := by
        rw [cubeAverage_sum]
        apply Finset.sum_congr rfl
        intro T hT
        exact QaY _ _
      _ = 1 := hsum
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mpr
  nlinarith only [hscale]
def Qcr {n : ℕ} (g : BooleanCube n → ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ z : BooleanCube n,
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card
lemma QfA {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hmean : cubeAverage f = 1) (ha : 0 ≤ a) :
    Qcr (QaK f t a) t := by
  intro S hS z
  apply QfM _ S z (Qdi f t a hmean ha)
  intro T hTS hT
  apply Qfy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ T,
    hT, (Finset.card_le_card hTS).trans hS⟩
theorem QgP {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    (∀ x, 0 ≤ QaK f t a x) ∧
      cubeAverage (QaK f t a) = 1 ∧
      Qcr (QaK f t a) t ∧
      cubeAverage (fun x => |QaK f t a x - f x|) / 2 ≤ 3 * a / 2 :=
  ⟨Qfz f t a hf ha hmass,
    Qdi f t a hmean ha,
    QfA f t a hmean ha,
    QfB f t a hf hmean ha hmass⟩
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
lemma Qeo {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    |c.indicator x - 1 / 2| = (1 / 2 : ℝ) := by
  unfold indicator
  cases c.eval x <;> norm_num
end AC0Circuit
def Qai : Prop :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
      (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
      ∀ g : BooleanCube n → ℝ, (∀ x, 0 ≤ g x) → cubeAverage g = 1 →
        Qcr g t →
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤ ε
lemma Qep {n : ℕ} (f : BooleanCube n → ℝ) :
    |cubeAverage f| ≤ cubeAverage (fun x => |f x|) := by
  unfold cubeAverage
  rw [abs_div, show |(Fintype.card (BooleanCube n) : ℝ)| =
    (Fintype.card (BooleanCube n) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
lemma Qfj {n : ℕ} (c : AC0Circuit n)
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
    rw [hpoint, cubeAverage_sub, cubeAverage_sub, QaY, hzero]
    ring
  rw [heq]
  apply (Qep _).trans
  have hpoint : (fun x => |(f x - g x) * (c.indicator x - 1 / 2)|) =
      (fun x => (1 / 2 : ℝ) * |f x - g x|) := by
    funext x
    rw [abs_mul, c.Qeo]
    ring
  rw [hpoint, QaY]
  exact le_of_eq (by ring)
theorem Qai.QgQ (hBraverman : Qai) :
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
  let g := QaK f t a
  have hcorr := QgP f t a hf hmean ha hmass
  have hBrav := hbound n c hdepth ε hε hεmax t ht g hcorr.1 hcorr.2.1 hcorr.2.2.1
  have hTV := Qfj c f g (hmean.trans hcorr.2.1.symm)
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
theorem Qds {ι : Type*} [Fintype ι] [DecidableEq ι]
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
lemma QbH {p : ℕ} (r : ZMod p) (n offset : ℤ)
    (hn : (n : ZMod p) = r) :
    (p : ℤ) ∣ n + offset ↔ r = -(offset : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hn, add_eq_zero_iff_eq_neg]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem QiQ (S : Finset ℕ) (H N p : ℕ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : 0 < p)
    (hlower : ∀ x ∈ S, H ≤ x) (hupper : ∀ x ∈ S, x ≤ N)
    (hcongruent : ∀ x ∈ S, ∀ y ∈ S, Nat.ModEq p x y) :
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  classical
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have ha : a ∈ S := min'_mem S hS
    let R := S.erase a
    let k : ℕ → ℕ := fun x => (x - a) / p
    have hkprod (x : ℕ) (hx : x ∈ R) : p * k x = x - a := by
      exact Nat.mul_div_cancel' ((hcongruent a ha x (mem_erase.mp hx).2).dvd')
    have hkpositive (x : ℕ) (hx : x ∈ R) : 0 < k x := by
      have hax := min'_le S x (mem_erase.mp hx).2
      have hne := (mem_erase.mp hx).1
      have hprod := hkprod x hx
      by_contra hn
      have hz : k x = 0 := by omega
      rw [hz, mul_zero] at hprod
      omega
    have hkupper (x : ℕ) (hx : x ∈ R) : k x ≤ N :=
      (Nat.div_le_self (x - a) p).trans ((Nat.sub_le x a).trans (hupper x (mem_erase.mp hx).2))
    have hkinj : Set.InjOn k R := by
      intro x hx y hy heq
      have hxprod := hkprod x hx
      have hyprod := hkprod y hy
      have hax := min'_le S x (mem_erase.mp hx).2
      have hay := min'_le S y (mem_erase.mp hy).2
      rw [heq] at hxprod
      omega
    have hweight (x : ℕ) (hx : x ∈ R) :
        (x : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * (k x : ℝ)⁻¹ := by
      have hprod : (p : ℝ) * (k x : ℝ) ≤ x := by
        exact_mod_cast (show p * k x ≤ x by rw [hkprod x hx]; exact Nat.sub_le _ _)
      have hpos : 0 < (p : ℝ) * (k x : ℝ) := by
        exact mul_pos (by exact_mod_cast hp) (by exact_mod_cast hkpositive x hx)
      simpa only [mul_inv] using ((inv_le_inv₀ (lt_of_lt_of_le hpos hprod) hpos).mpr hprod)
    have hsubset : R.image k ⊆ Icc 1 N := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr ⟨hkpositive x hx, hkupper x hx⟩
    have hrest : ∑ x ∈ R, (x : ℝ)⁻¹ ≤ (1 + Real.log N) / p := by
      calc
        _ ≤ ∑ x ∈ R, (p : ℝ)⁻¹ * (k x : ℝ)⁻¹ := sum_le_sum hweight
        _ = ∑ j ∈ R.image k, (p : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
          rw [sum_image hkinj]
        _ ≤ ∑ j ∈ Icc 1 N, (p : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg hsubset
          intro j _ _
          positivity
        _ = (p : ℝ)⁻¹ * (harmonic N : ℝ) := by
          simp only [← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        _ ≤ (p : ℝ)⁻¹ * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
        _ = (1 + Real.log N) / p := by rw [div_eq_mul_inv]; ring
    have hHreal : (0 : ℝ) < H := by exact_mod_cast hH
    have hHale : (H : ℝ) ≤ a := by exact_mod_cast hlower a ha
    have hfirst : (a : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le hHreal hHale) hHreal).mpr hHale
    calc
      _ = (a : ℝ)⁻¹ + ∑ x ∈ R, (x : ℝ)⁻¹ := by
        rw [← sum_erase_add S (fun x : ℕ => (x : ℝ)⁻¹) ha]
        simp only [R]
        ring
      _ ≤ _ := add_le_add hfirst hrest
  · have hzero : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp only [hzero, sum_empty]
    positivity
lemma Qfw {p x y : ℕ} (hp : p.Prime) {A B : ℤ}
    (hA : ¬(p : ℤ) ∣ A)
    (hx : (p : ℤ) ∣ A * x + B) (hy : (p : ℤ) ∣ A * y + B) :
    Nat.ModEq p x y := by
  have hprime : Prime (p : ℤ) := Int.prime_ofNat_iff.mpr hp
  have hdiff : (p : ℤ) ∣ A * ((y : ℤ) - x) := by
    convert! hy.sub hx using 1
    ring
  exact Nat.modEq_iff_dvd.mpr ((hprime.dvd_mul.mp hdiff).resolve_left hA)
theorem QiR (S : Finset ℕ) (H N p : ℕ) (A B : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime) (hA : ¬(p : ℤ) ∣ A)
    (hlower : ∀ x ∈ S, H ≤ x) (hupper : ∀ x ∈ S, x ≤ N)
    (hcongruence : ∀ x ∈ S, (p : ℤ) ∣ A * x + B) :
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  apply QiQ S H N p hH hN hp.pos hlower hupper
  intro x hx y hy
  exact Qfw hp hA (hcongruence x hx) (hcongruence y hy)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
namespace FiniteLaw
omit [DecidableEq A] in
lemma QeW (μ : FiniteLaw A) (c : ℝ) (f : A → ℝ) :
    μ.average (fun x => c * f x) = c * μ.average f := by
  simp only [average, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  ring
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
def Qav (i : ι) (a : A) (y : {j : ι // j ≠ i} → A) (j : ι) : A :=
  if h : j = i then a else y ⟨j, h⟩
omit [Fintype ι] [Fintype A] in
@[simp] lemma Qjb (i : ι) (a : A) (y : {j : ι // j ≠ i} → A) :
    Qav i a y i = a := by simp [Qav]
omit [Fintype ι] [Fintype A] in
@[simp] lemma Qja (i : ι) (a : A) (y : {j : ι // j ≠ i} → A)
    (j : {j : ι // j ≠ i}) : Qav i a y j = y j := by
  simp [Qav, j.property]
omit [Fintype ι] [Fintype A] in
lemma Qd9 (i : ι) (a b : A) (y : {j : ι // j ≠ i} → A) :
    Function.update (Qav i a y) i b = Qav i b y := by
  funext j
  by_cases hj : j = i <;> simp [Qav, hj]
namespace FiniteLaw
lemma Qg2 (μ : ι → FiniteLaw A) (i : ι)
    (a : A) (y : {j : ι // j ≠ i} → A) :
    (independent μ).weight (Qav i a y) =
      (μ i).weight a * (independent (fun j : {j : ι // j ≠ i} => μ j)).weight y := by
  change (∏ j, (μ j).weight (Qav i a y j)) = _
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
  rw [Qjb]
  congr 1
  rw [Finset.prod_subtype (p := fun j : ι => j ≠ i) (univ \ {i}) (by intro j; simp)]
  apply prod_congr rfl
  intro j _
  rw [Qja]
lemma QdD (μ : ι → FiniteLaw A) (i : ι)
    (F : (ι → A) → ℝ) :
    (independent μ).average F =
      (independent (fun j : {j : ι // j ≠ i} => μ j)).average (fun y =>
        (μ i).average (fun a => F (Qav i a y))) := by
  let e := Equiv.funSplitAt i A
  have he (a : A) (y : {j : ι // j ≠ i} → A) : e.symm (a, y) = Qav i a y := by
    funext j
    by_cases hj : j = i <;> simp [e, Equiv.funSplitAt, Equiv.piSplitAt, Qav, hj]
  calc
    _ = ∑ z : A × ({j : ι // j ≠ i} → A),
        (independent μ).weight (Qav i z.1 z.2) * F (Qav i z.1 z.2) := by
      simpa only [he, average] using (e.symm.sum_comp (fun x => (independent μ).weight x * F x)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Qg2, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro a _
      ring
theorem Qf2 [Nonempty A] (μ : ι → FiniteLaw A) (i : ι)
    (E F : (ι → A) → Prop) (δ : ℝ)
    (hE : ∀ x a, E (Function.update x i a) ↔ E x)
    (hF : ∀ x, (μ i).probability (fun a => F (Function.update x i a)) ≤ δ) :
    (independent μ).probability (fun x => E x ∧ F x) ≤
      δ * (independent μ).probability E := by
  classical
  let a₀ : A := Classical.choice inferInstance
  let ν := independent (fun j : {j : ι // j ≠ i} => μ j)
  have hE' (y : {j : ι // j ≠ i} → A) (a : A) :
      E (Qav i a y) ↔ E (Qav i a₀ y) := by
    simpa only [Qd9] using hE (Qav i a₀ y) a
  have hF' (y : {j : ι // j ≠ i} → A) :
      (μ i).probability (fun a => F (Qav i a y)) ≤ δ := by
    simpa only [Qd9] using hF (Qav i a₀ y)
  have hrest : (independent μ).probability E =
      ν.average (fun y => if E (Qav i a₀ y) then 1 else 0) := by
    rw [probability, QdD μ i]
    apply congrArg ν.average
    funext y
    simp only [hE']
    exact (μ i).average_const _
  rw [hrest, ← QeW]
  unfold probability
  rw [QdD μ i]
  apply ν.average_mono
  intro y
  by_cases hy : E (Qav i a₀ y)
  · simpa only [probability, hE', hy, true_and, ite_true, mul_one] using hF' y
  · simp only [hE', hy, false_and, ite_false, average_const, mul_zero]
    exact le_rfl
end FiniteLaw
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
def coefficientAt (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  if i ∈ m.labels then m.coefficient * ∏ j ∈ m.labels.erase i, x j else 0
def constantAt (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  if i ∈ m.labels then 0 else m.eval x
lemma eval_affine (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    m.eval x = x i * m.coefficientAt i x + m.constantAt i x := by
  by_cases hi : i ∈ m.labels
  · simp only [eval, coefficientAt, constantAt, hi, ite_true, add_zero]
    rw [← Finset.mul_prod_erase m.labels x hi]
    ring
  · simp only [coefficientAt, constantAt, hi, ite_false, mul_zero, zero_add]
lemma Qdo (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ)
    (hi : i ∉ m.labels) : m.eval (Function.update x i a) = m.eval x := by
  unfold eval
  congr 1
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [hji]
lemma Qfq (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ) :
    m.coefficientAt i (Function.update x i a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  · rfl
lemma Qfx (m : PrimeMonomial ι) (i : ι) (x : ι → ℤ) (a : ℤ) :
    m.constantAt i (Function.update x i a) = m.constantAt i x := by
  unfold constantAt
  split
  · rfl
  · exact m.Qdo i x a ‹i ∉ m.labels›
lemma Qfp (m : PrimeMonomial ι) (i j : ι)
    (x : ι → ℤ) (a : ℤ) (hj : j ∉ m.labels) :
    m.coefficientAt i (Function.update x j a) = m.coefficientAt i x := by
  unfold coefficientAt
  split
  · congr 1
    apply prod_congr rfl
    intro k hk
    have hkj : k ≠ j := fun h => hj (h ▸ (mem_erase.mp hk).2)
    simp [hkj]
  · rfl
end PrimeMonomial
variable {ι τ : Type*} [DecidableEq ι] [Fintype τ]
def QaS (m : τ → PrimeMonomial ι) (x : ι → ℤ) : ℤ := ∑ t, (m t).eval x
def Qas (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, (m t).coefficientAt i x
def Qa7 (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, (m t).constantAt i x
def QbV (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) : ℤ :=
  ∑ t, if i ∈ (m t).labels then (m t).eval x else 0
def Qbu (m : τ → PrimeMonomial ι) : Finset ι := univ.biUnion (fun t => (m t).labels)
lemma Qh8 (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    QaS m x = x i * Qas m i x + Qa7 m i x := by
  unfold QaS Qas Qa7
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  exact (m t).eval_affine i x
lemma Qic (m : τ → PrimeMonomial ι) (i : ι) (x : ι → ℤ) :
    QbV m i x = x i * Qas m i x := by
  unfold QbV Qas
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases hi : i ∈ (m t).labels
  · rw [if_pos hi, (m t).eval_affine i x]
    simp only [PrimeMonomial.constantAt, hi, ite_true, add_zero]
  · simp only [hi, ite_false, PrimeMonomial.coefficientAt, mul_zero]
lemma Qd1 (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    Qas m i (Function.update x i a) = Qas m i x := by
  unfold Qas
  exact sum_congr rfl (fun t _ => (m t).Qfq i x a)
lemma Qib (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    Qa7 m i (Function.update x i a) = Qa7 m i x := by
  unfold Qa7
  exact sum_congr rfl (fun t _ => (m t).Qfx i x a)
lemma Qid (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) :
    QaS m (Function.update x i a) =
      a * Qas m i x + Qa7 m i x := by
  rw [Qh8 m i, Function.update_self,
    Qd1, Qib]
lemma Qie (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (a : ℤ) (hi : i ∉ Qbu m) :
    QaS m (Function.update x i a) = QaS m x := by
  unfold QaS
  apply sum_congr rfl
  intro t _
  apply (m t).Qdo
  exact fun hit => hi (mem_biUnion.mpr ⟨t, mem_univ _, hit⟩)
lemma Qia (m : τ → PrimeMonomial ι)
    (i j : ι) (x : ι → ℤ) (a : ℤ) (hj : j ∉ Qbu m) :
    Qas m i (Function.update x j a) = Qas m i x := by
  unfold Qas
  apply sum_congr rfl
  intro t _
  apply (m t).Qfp
  exact fun hjt => hj (mem_biUnion.mpr ⟨t, mem_univ _, hjt⟩)
lemma Qh9 (m : τ → PrimeMonomial ι)
    (i : ι) (x : ι → ℤ) (p : ℤ)
    (hnonzero : ¬p ∣ QbV m i x) :
    ¬p ∣ Qas m i x := by
  intro hd
  apply hnonzero
  rw [Qic]
  exact hd.mul_left (x i)
def QaI (m : τ → PrimeMonomial ι) (selected control : ι) (x : ι → ℤ) : Prop :=
  x control ∣ QaS m x ∧ ¬x control ∣ Qas m selected x
lemma Qh5 (m : τ → PrimeMonomial ι) (selected control j : ι)
    (x : ι → ℤ) (a : ℤ) (hj : j ∉ Qbu m) (hjc : control ≠ j) :
    QaI m selected control (Function.update x j a) ↔
      QaI m selected control x := by
  unfold QaI
  rw [Function.update_of_ne hjc, Qie m j x a hj,
    Qia m selected j x a hj]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace FiniteLaw
variable {A : Type*} [Fintype A]
theorem QiS (μ : FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N p : ℕ) (C D : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime) (hC : ¬(p : ℤ) ∣ C)
    (hlo : ∀ a, H ≤ value a) (hhi : ∀ a, value a ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (value a : ℝ)⁻¹)
    (E : A → Prop) (hE : ∀ a, E a → (p : ℤ) ∣ C * value a + D) :
    μ.probability E ≤ (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  classical
  let S : Finset A := univ.filter E
  let T : Finset ℕ := S.image value
  have hprob : μ.probability E = ∑ a ∈ S, μ.weight a := by
    simp only [probability, average, S, sum_filter, mul_ite, mul_one, mul_zero]
  have himage : (∑ a ∈ S, (value a : ℝ)⁻¹) = ∑ x ∈ T, (x : ℝ)⁻¹ := by
    dsimp [T]
    rw [sum_image (fun a _ b _ hab => hinj hab)]
  rw [hprob]
  apply (sum_le_sum (fun a _ => hweight a)).trans
  rw [himage]
  apply QiR T H N p C D hH hN hp hC
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hlo a
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hhi a
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hE a (mem_filter.mp ha).2
theorem Qhp (μ : FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N p : ℕ) (C D : ℤ)
    (hH : 0 < H) (hN : 1 ≤ N) (hp : p.Prime)
    (hlo : ∀ a, H ≤ value a) (hhi : ∀ a, value a ≤ N)
    (hweight : ∀ a, μ.weight a ≤ (value a : ℝ)⁻¹) :
    μ.probability (fun a => (p : ℤ) ∣ C * value a + D ∧ ¬(p : ℤ) ∣ C) ≤
      (H : ℝ)⁻¹ + (1 + Real.log N) / p := by
  by_cases hC : (p : ℤ) ∣ C
  · have hzero : μ.probability (fun a => (p : ℤ) ∣ C * value a + D ∧ ¬(p : ℤ) ∣ C) = 0 := by
      simp [probability, average, hC]
    rw [hzero]
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  · exact QiS μ value hinj H N p C D hH hN hp hC hlo hhi hweight
      _ (fun _ ha => ha.1)
end FiniteLaw
variable {ι A : Type*} [DecidableEq ι]
def Qam (value : A → ℕ) (x : ι → A) : ι → ℤ := fun i => value (x i)
lemma QdF (value : A → ℕ) (x : ι → A) (i : ι) (a : A) :
    Qam value (Function.update x i a) =
      Function.update (Qam value x) i (value a) := by
  funext j
  by_cases hji : j = i <;> simp [Qam, hji]
lemma Qh7 {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control : ι) (hne : control ≠ selected)
    (value : A → ℕ) (x : ι → A) (a : A) :
    QaI m selected control
        (Qam value (Function.update x selected a)) ↔
      (value (x control) : ℤ) ∣
          Qas m selected (Qam value x) * value a +
          Qa7 m selected (Qam value x) ∧
        ¬(value (x control) : ℤ) ∣
          Qas m selected (Qam value x) := by
  rw [QdF]
  unfold QaI
  rw [Function.update_of_ne hne, Qid,
    Qd1]
  simp only [Qam]
  rw [mul_comm (value a : ℤ)]
lemma Qh6 {τ : Type*} [Fintype τ]
    (m : τ → PrimeMonomial ι) (selected control j : ι)
    (value : A → ℕ) (x : ι → A) (a : A)
    (hj : j ∉ Qbu m) (hjc : control ≠ j) :
    QaI m selected control (Qam value (Function.update x j a)) ↔
      QaI m selected control (Qam value x) := by
  rw [QdF]
  exact Qh5 m selected control j _ _ hj hjc
namespace FiniteLaw
end FiniteLaw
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
@[simp] lemma QjS (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement, forward, padding, tuple]
lemma Qdm (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring
@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl
lemma Qf1 (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.Qdm h)
lemma Qiq (h p : ℕ) (hp : p.Prime) (a : SignedStep)
    (hh : ¬p ∣ h) (hq : ¬p ∣ a.padding) (hd : ¬p ∣ a.tuple) :
    ¬(p : ℤ) ∣ a.displacement h := by
  have hn : ¬p ∣ h * a.padding * a.tuple := hp.not_dvd_mul (hp.not_dvd_mul hh hq) hd
  have hi : ¬(p : ℤ) ∣ ((h * a.padding * a.tuple : ℕ) : ℤ) := by exact_mod_cast hn
  rcases a with ⟨b, d, q⟩
  cases b <;> simpa [displacement, Int.natCast_mul, mul_assoc] using hi
end SignedStep
def Qag (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum
@[simp] lemma QjX (h : ℕ) : Qag h [] = 0 := rfl
@[simp] lemma QbL (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qag h (a :: w) = a.displacement h + Qag h w := rfl
@[simp] lemma Qem (h : ℕ) (u v : List SignedStep) :
    Qag h (u ++ v) = Qag h u + Qag h v := by
  simp [Qag]
def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip
@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl
@[simp] lemma Qjd (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]
@[simp] lemma Qjc (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]
@[simp] lemma QjW (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]
@[simp] lemma Qje (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]
@[simp] lemma QjL (h : ℕ) (w : List SignedStep) :
    Qag h (reverseWord w) = -Qag h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def PositiveWord (h : ℕ) (x : ℤ) (w : List SignedStep) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.displacement h)) (fun _ => True) x
@[simp] lemma QjU (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial
@[simp] lemma QdZ (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl
lemma QhS (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + Qag h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, QdZ, ih, QbL]
      simp only [add_assoc, and_assoc]
lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + Qag h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [Qjd, QhS]
      constructor
      · simpa only [QbL, add_assoc] using ih hw
      · have hav := a.Qf1 h x ha
        simpa [PositiveWord, QbL, add_assoc] using hav
def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + Qag h u
lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + Qag h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [Qje, Qjc] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (Qag h) huv
  simp only [QjL, Qem] at hsum ⊢
  omega
def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w
lemma Qeb {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip
lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (Qeb hv))
  · exact Or.inl (hu.trans (by simpa using Qeb hv))
def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u
def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def Qcs (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j
def QaN (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ Qcs w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ Qag h (w.drop a)
def QcW (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
    (w : List SignedStep) : Prop :=
  PositiveWord h x w ∧ MinimalWord (QaN h s supply) w
def ProhibitedSite (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) : Prop :=
  ∃ w, QcW h s supply x w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def QbC (D : ℕ → ℤ) (a b : ℕ) : ℤ := ∑ i ∈ Ico a b, D i
lemma Qg8 (D : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    QbC D a b = (∑ i ∈ range b, D i) - ∑ i ∈ range a, D i :=
  sum_Ico_eq_sub D hab
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qaw (h : ℕ) (w : List SignedStep) (i : ℕ) : ℤ :=
  ((w[i]?).map (SignedStep.displacement h)).getD 0
@[simp] lemma QjP (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qaw h (a :: w) 0 = a.displacement h := rfl
@[simp] lemma QjO (h i : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qaw h (a :: w) (i + 1) = Qaw h w i := rfl
lemma Qen (h : ℕ) (w : List SignedStep) (n : ℕ) :
    Qag h (w.take n) = ∑ i ∈ range n, Qaw h w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      cases w with
      | nil => simp [Qaw]
      | cons a w =>
          rw [List.take_succ_cons, QbL, Finset.sum_range_succ']
          simp only [QjP, QjO, ih]
          ring
def wordSlice (w : List SignedStep) (a b : ℕ) : List SignedStep := (w.drop a).take (b - a)
lemma wordSlice_split (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    w.take a ++ wordSlice w a b = w.take b := by
  have h := List.take_append_drop a (w.take b)
  simpa only [List.take_take, Nat.min_eq_left hab, List.drop_take, wordSlice] using h
lemma QjN (h : ℕ) (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    Qag h (wordSlice w a b) = QbC (Qaw h w) a b := by
  have hs := congrArg (Qag h) (wordSlice_split w hab)
  rw [Qem, Qen, Qen] at hs
  rw [Qg8 _ hab]
  omega
lemma TuplePrimeAt.index_lt {w : List SignedStep} {p i : ℕ} (hp : TuplePrimeAt w p i) :
    i < w.length := by
  obtain ⟨_, a, ha, _⟩ := hp
  exact (List.getElem?_eq_some_iff.mp ha).1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QbK (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt w p i ↔ p.Prime ∧ p ∣ w[i].tuple := by
  simp [TuplePrimeAt, List.getElem?_eq_getElem hi]
lemma QcT (h : ℕ) (w : List SignedStep) (i : ℕ) (hi : i < w.length) :
    Qaw h w i = w[i].displacement h := by
  simp [Qaw, List.getElem?_eq_getElem hi]
lemma Qjx {h p i : ℕ} {w : List SignedStep} (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ Qaw h w i := by
  have hi := hp.index_lt
  have hpd := ((QbK w p i hi).mp hp).2
  have hcast : (p : ℤ) ∣ (w[i].tuple : ℤ) := by exact_mod_cast hpd
  rw [QcT h w i hi]
  exact (hcast.mul_left (w[i].padding : ℤ)).trans (w[i].Qdm h)
lemma QjQ {h : ℕ} {w : List SignedStep}
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding) :
    ∀ p i, (∃ j, j < w.length ∧ TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ Qaw h w i := by
  intro p i hseen hi hnot
  obtain ⟨j, _, hpj⟩ := hseen
  have hp := hpj.1
  have hdata := hsupport p j hpj
  have ha := List.getElem_mem hi
  have htuple : ¬p ∣ w[i].tuple := by
    intro hdiv
    exact hnot ((QbK w p i hi).mpr ⟨hp, hdiv⟩)
  rw [QcT h w i hi]
  exact w[i].Qiq h p hp hdata.1 (hdata.2 _ ha) htuple
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qa2 (h : ℕ) (w : List SignedStep) (p a b : ℕ) : ℤ := by
  classical
  exact ∑ i ∈ Ico a b, if TuplePrimeAt w p i then Qaw h w i else 0
def ActivePrime (h : ℕ) (w : List SignedStep) (p : ℕ) : Prop :=
  ∃ c a b, a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
    (c : ℤ) ∣ QbC (Qaw h w) a b ∧
    ¬(c : ℤ) ∣ Qa2 h w p a b
lemma QjM (h : ℕ) (w : List SignedStep) (p a b j : ℕ)
    (hj : j ∈ Ico a b) (hp : TuplePrimeAt w p j)
    (hunique : ∀ i ∈ Ico a b, TuplePrimeAt w p i → i = j) :
    Qa2 h w p a b = Qaw h w j := by
  classical
  unfold Qa2
  rw [sum_eq_single j]
  · simp only [hp, ite_true]
  · intro i hi hne
    have hnot : ¬TuplePrimeAt w p i := fun hpi => hne (hunique i hi hpi)
    simp only [hnot, ite_false]
  · exact fun h => False.elim (h hj)
lemma QaN.last_new_active {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : QaN h s supply w) {z : ℕ}
    (hz : TuplePrimeAt w z (w.length - 1))
    (hearlier : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i)
    (hoff : ∀ p i, (∃ j, TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ Qaw h w i) :
    ActivePrime h w z := by
  rcases hw with ⟨hlen, _, _, _, _, c, hc, hclast, a, ha, halast, hdiv⟩
  refine ⟨c, a, w.length, by omega, le_rfl, ⟨0, hc⟩, ?_, ?_⟩
  · simpa only [wordSlice, Nat.sub_self, List.take_length, List.length_drop] using
      (show (c : ℤ) ∣ QbC (Qaw h w) a w.length from by
        rw [← QjN h w (by omega)]
        simpa only [wordSlice, ← List.length_drop, List.take_length] using hdiv)
  · rw [QjM h w z a w.length (w.length - 1)
      (by simp only [mem_Ico]; omega) hz]
    · exact hoff c (w.length - 1) ⟨0, hc⟩ (by omega) hclast
    · intro i hi hzi
      have hi' := (mem_Ico.mp hi).2
      by_contra hne
      exact hearlier i (by omega) hzi
lemma Qip (h : ℕ) (w : List SignedStep) (p a b : ℕ) :
    (p : ℤ) ∣ Qa2 h w p a b := by
  classical
  unfold Qa2
  apply Finset.dvd_sum
  intro i _
  by_cases hpi : TuplePrimeAt w p i
  · simpa only [hpi, ite_true] using (Qjx (h := h) hpi)
  · simp only [hpi, ite_false, dvd_zero]
lemma ActivePrime.distinct_controller {h p : ℕ} {w : List SignedStep}
    (hp : ActivePrime h w p) :
    ∃ c a b, c ≠ p ∧ a ≤ b ∧ b ≤ w.length ∧ (∃ i, TuplePrimeAt w c i) ∧
      (c : ℤ) ∣ QbC (Qaw h w) a b ∧
      ¬(c : ℤ) ∣ Qa2 h w p a b := by
  obtain ⟨c, a, b, hab, hb, hc, hd, hn⟩ := hp
  refine ⟨c, a, b, ?_, hab, hb, hc, hd, hn⟩
  intro heq
  subst c
  exact hn (Qip h w p a b)
lemma QeV (w : List SignedStep) (J : ℕ)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ i, i + 1 < w.length → ∃ p, TuplePrimeAt w p (i + 1) ∧ ¬TuplePrimeAt w p i := by
  intro i hi
  have hi0 : i < w.length := by omega
  have ha := List.getElem_mem hi0
  have hb := List.getElem_mem hi
  have hneq : w[i].tuple ≠ w[i + 1].tuple := (List.isChain_iff_getElem.mp hchain) i hi
  have hsets : w[i + 1].tuple.primeFactors ≠ w[i].tuple.primeFactors := by
    intro heq
    apply hneq
    calc
      _ = ∏ p ∈ w[i].tuple.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq _ ha)).symm
      _ = ∏ p ∈ w[i + 1].tuple.primeFactors, p := by rw [heq]
      _ = _ := Nat.prod_primeFactors_of_squarefree (hsq _ hb)
  have hnot : ¬w[i + 1].tuple.primeFactors ⊆ w[i].tuple.primeFactors := by
    intro hsub
    apply hsets
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard _ ha, hcard _ hb])
  obtain ⟨p, hpb, hpa⟩ := Finset.not_subset.mp hnot
  have hp := Nat.mem_primeFactors.mp hpb
  refine ⟨p, (QbK w p (i + 1) hi).mpr ⟨hp.1, hp.2.1⟩, ?_⟩
  intro hpi
  have hpai := (QbK w p i hi0).mp hpi
  exact hpa (Nat.mem_primeFactors.mpr ⟨hpai.1, hpai.2, (hsq _ ha).ne_zero⟩)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qcp : List SignedStep → Finset ℕ
  | [] => ∅
  | a :: w => a.tuple.primeFactors ∪ Qcp w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure Qac (ι : Type*) where
  word : List SignedStep
  labels : Fin word.length → Finset ι
namespace Qac
variable {ι : Type*} [DecidableEq ι]
def Realizes (w : Qac ι) (value : ι → ℕ) : Prop :=
  ∀ i, ∏ j ∈ w.labels i, value j = (w.word[i.val]'i.isLt).tuple
def monomial (w : Qac ι) (h : ℕ) (i : Fin w.word.length) : PrimeMonomial ι where
  coefficient := (if (w.word[i.val]'i.isLt).forward then 1 else -1) * (h : ℤ) * (w.word[i.val]'i.isLt).padding
  labels := w.labels i
omit [DecidableEq ι] in
lemma monomial_eval (w : Qac ι) (h : ℕ) (value : ι → ℕ)
    (hw : w.Realizes value) (i : Fin w.word.length) :
    (w.monomial h i).eval (fun j => (value j : ℤ)) = Qaw h w.word i := by
  rw [QcT h w.word i i.isLt]
  unfold monomial PrimeMonomial.eval SignedStep.displacement
  rw [← Nat.cast_prod, hw i]
omit [DecidableEq ι] in
lemma QdJ (w : Qac ι) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι) (i : Fin w.word.length) :
    y ∈ w.labels i ↔ TuplePrimeAt w.word (value y) i := by
  rw [QbK w.word (value y) i i.isLt, ← hw i]
  constructor
  · intro hy
    exact ⟨hprime y, Finset.dvd_prod_of_mem value hy⟩
  · rintro ⟨_, hy⟩
    obtain ⟨j, hj, hyj⟩ := ((hprime y).prime.dvd_finsetProd_iff value).mp hy
    have heq := hinj ((Nat.prime_dvd_prime_iff_eq (hprime y) (hprime j)).mp hyj)
    exact heq.symm ▸ hj
def QaA (w : Qac ι) (h a b : ℕ) (i : Fin w.word.length) : PrimeMonomial ι :=
  if a ≤ i.val ∧ i.val < b then w.monomial h i else ⟨0, ∅⟩
end Qac
lemma Qeg (n a b : ℕ) (D : ℕ → ℤ) (hb : b ≤ n) :
    (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then D i.val else 0) = ∑ i ∈ Ico a b, D i := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if a ≤ i ∧ i < b then D i else 0) n]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  omega
namespace Qac
variable {ι : Type*} [DecidableEq ι]
omit [DecidableEq ι] in
lemma Qha (w : Qac ι) (h a b : ℕ) (value : ι → ℕ)
    (hw : w.Realizes value) (hb : b ≤ w.word.length) :
    QaS (w.QaA h a b) (fun j => (value j : ℤ)) =
      QbC (Qaw h w.word) a b := by
  unfold QaS
  have ht (i : Fin w.word.length) :
      (w.QaA h a b i).eval (fun j => (value j : ℤ)) =
        if a ≤ i.val ∧ i.val < b then Qaw h w.word i.val else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [QaA, if_pos hi]
      exact w.monomial_eval h value hw i
    · simp only [QaA, if_neg hi, PrimeMonomial.eval, zero_mul]
  simp_rw [ht]
  exact Qeg _ _ _ _ hb
lemma Qg9 (w : Qac ι) (h a b : ℕ)
    (value : ι → ℕ) (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (hb : b ≤ w.word.length) (y : ι) :
    QbV (w.QaA h a b) y (fun j => (value j : ℤ)) =
      Qa2 h w.word (value y) a b := by
  classical
  unfold QbV
  have ht (i : Fin w.word.length) :
      (if y ∈ (w.QaA h a b i).labels
        then (w.QaA h a b i).eval (fun j => (value j : ℤ)) else 0) =
      if a ≤ i.val ∧ i.val < b then
        (if TuplePrimeAt w.word (value y) i.val then Qaw h w.word i.val else 0)
      else 0 := by
    by_cases hi : a ≤ i.val ∧ i.val < b
    · simp only [QaA, if_pos hi, monomial]
      by_cases hy : y ∈ w.labels i
      · have hp := (w.QdJ value hinj hprime hw y i).mp hy
        simp only [hy, hp, ite_true]
        exact w.monomial_eval h value hw i
      · have hp : ¬TuplePrimeAt w.word (value y) i.val := fun hp =>
          hy ((w.QdJ value hinj hprime hw y i).mpr hp)
        simp only [hy, hp, ite_false]
    · simp only [QaA, if_neg hi, notMem_empty, ite_false]
  simp_rw [ht]
  unfold Qa2
  exact Qeg w.word.length a b
    (fun i => if TuplePrimeAt w.word (value y) i then Qaw h w.word i else 0) hb
end Qac
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]
def relationAdd (m : τ → PrimeMonomial ι) (n : σ → PrimeMonomial ι) : τ ⊕ σ → PrimeMonomial ι :=
  Sum.elim m n
def relationNeg (m : τ → PrimeMonomial ι) (t : τ) : PrimeMonomial ι :=
  ⟨-(m t).coefficient, (m t).labels⟩
namespace Qac
variable {ι : Type*} [DecidableEq ι]
omit [DecidableEq ι] in
lemma QdQ (w : Qac ι) (value : ι → ℕ)
    (hprime : ∀ j, (value j).Prime) (hw : w.Realizes value)
    (p : ℕ) (i : Fin w.word.length) (hp : TuplePrimeAt w.word p i) :
    ∃ c ∈ w.labels i, value c = p := by
  rw [QbK w.word p i i.isLt, ← hw i] at hp
  obtain ⟨c, hc, hpc⟩ := (hp.1.prime.dvd_finsetProd_iff value).mp hp.2
  exact ⟨c, hc, ((Nat.prime_dvd_prime_iff_eq hp.1 (hprime c)).mp hpc).symm⟩
theorem active_relation (w : Qac ι) (h : ℕ) (value : ι → ℕ)
    (hinj : Function.Injective value) (hprime : ∀ j, (value j).Prime)
    (hw : w.Realizes value) (y : ι) (hy : ActivePrime h w.word (value y)) :
    ∃ c a b, c ≠ y ∧ a ≤ b ∧ b ≤ w.word.length ∧
      QaI (w.QaA h a b) y c (fun j => (value j : ℤ)) := by
  obtain ⟨p, a, b, hpy, hab, hb, ⟨r, hpr⟩, hdiv, hnonzero⟩ := hy.distinct_controller
  obtain ⟨c, _, hc⟩ := w.QdQ value hprime hw p ⟨r, hpr.index_lt⟩ hpr
  refine ⟨c, a, b, ?_, hab, hb, ?_, ?_⟩
  · intro heq
    exact hpy (by simpa only [heq] using hc.symm)
  · rw [w.Qha h a b value hw hb]
    change (value c : ℤ) ∣ _
    simpa only [hc] using hdiv
  · apply Qh9
    rw [w.Qg9 h a b value hinj hprime hw hb y]
    change ¬(value c : ℤ) ∣ _
    simpa only [hc] using hnonzero
end Qac
def Qdd {ι : Type*} [DecidableEq ι]
    (main wi wj : Qac ι) (h aj ai ri rj : ℕ) :=
  relationAdd (main.QaA h aj ai)
    (relationAdd (wi.QaA h 0 ri) (relationNeg (wj.QaA h 0 rj)))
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
@[simp] lemma Qdy (t : BinaryTree V) : (forestNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [forestNodes, hl, hr]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
universe u
lemma Qdz {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) :
    t.numNodes = Fintype.card V := by
  rw [← Qdy]
  apply le_antisymm ht.length_le_card
  have hsurj : Function.Surjective (fun i : Fin (forestNodes t).length => (forestNodes t).get i) := by
    intro v
    exact List.mem_iff_get.mp (hcover v)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
end TPC
end OAI
namespace OAI
namespace TPC
open BinaryTree
variable {V W : Type*}
@[simp] lemma QgO (f : V → W) (t : BinaryTree V) :
    (t.map f).numNodes = t.numNodes := by
  induction t <;> simp [BinaryTree.map, *]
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
def shape (d : ForestPathData N segments) : {t : BinaryTree Bool // t.numNodes ≤ N} :=
  ⟨d.tree.map d.color, by
    rw [QgO, Qdz d.tree d.nodup d.cover]
    simpa only [Fintype.card_fin] using d.vertex_bound⟩
def index (d : ForestPathData N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(forestNodes d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [Qdy, Qdz d.tree d.nodup d.cover,
      Fintype.card_fin] at hlt
    exact hlt.trans_le d.vertex_bound⟩
abbrev Code (N segments : ℕ) :=
  {t : BinaryTree Bool // t.numNodes ≤ N} × (Fin segments → Fin N × Fin N)
def code (d : ForestPathData N segments) : Code N segments :=
  (d.shape, fun i => (d.index (d.start i), d.index (d.finish i)))
end ForestPathData
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem QhT (h : ℕ) (x : ℤ) (w : List SignedStep) :
    PositiveWord h x w ↔ ∀ i : Fin w.length,
      (w.get i).divisor ∣ x + Qag h (w.take i.val) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rw [QdZ, ih]
      constructor
      · rintro ⟨ha, hw⟩ i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => simpa using ha
        | succ i =>
            simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
              QbL, add_assoc] using hw ⟨i, by simpa using hi⟩
      · intro hw
        refine ⟨?_, ?_⟩
        · simpa using hw ⟨0, by simp⟩
        · intro i
          simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
            QbL, add_assoc] using hw ⟨i.val + 1, by simp⟩
namespace ColumnWordPattern
variable {α : Type*} [Fintype α] [DecidableEq α]
end ColumnWordPattern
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
abbrev Qbk (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : Qbk pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))
lemma Qdk {pairs : Finset (ℕ × ℕ)} {s : ℕ}
    (c : Qbk pairs s) : (decodeStepWord c).length = c.1.val := by
  simp [decodeStepWord]
lemma Qee (pairs : Finset (ℕ × ℕ)) (s : ℕ) (w : List SignedStep)
    (hlen : w.length ≤ s) (hpairs : ∀ a ∈ w, (a.tuple, a.padding) ∈ pairs) :
    ∃ c : Qbk pairs s, decodeStepWord c = w := by
  let f : Fin w.length → StepAlphabet pairs := fun i =>
    ⟨(w.get i).forward, ⟨((w.get i).tuple, (w.get i).padding), hpairs _ (List.get_mem _ _)⟩⟩
  refine ⟨⟨⟨w.length, by omega⟩, f⟩, ?_⟩
  change List.ofFn (fun i : Fin w.length => decodeStep (f i)) = w
  have he : (fun i : Fin w.length => decodeStep (f i)) = w.get := by
    funext i
    cases hw : w.get i
    simp only [f, decodeStep, hw]
  rw [he, List.ofFn_get]
abbrev Qal (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : Qbk pairs s //
    MinimalWord (QaN h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
abbrev Qbl {pairs : Finset (ℕ × ℕ)} {h s : ℕ}
    (c : Qal pairs h s) :=
  (i : Fin (decodeStepWord c.val).length) ×
    {p : ℕ // p ∈ (((decodeStepWord c.val).get i).padding *
      ((decodeStepWord c.val).get i).tuple).primeFactors}
abbrev Qa3 (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  (c : Qal pairs h s) × Qbl c
noncomputable def QbF (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    Qa3 pairs h s ≃ Fin (Fintype.card (Qa3 pairs h s)) :=
  Fintype.equivFin _
noncomputable def Qbh (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    AC0Circuit (Fintype.card (Qa3 pairs h s)) :=
  AC0Circuit.finiteDNF Qbl (fun c t => QbF pairs h s ⟨c, t⟩)
noncomputable def QbY (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ) :
    BooleanCube (Fintype.card (Qa3 pairs h s)) := fun j =>
  let t := (QbF pairs h s).symm j
  decide ((t.2.2.val : ℤ) ∣ n + Qag h ((decodeStepWord t.1.val).take t.2.1.val))
lemma QiK (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (c : Qal pairs h s) (t : Qbl c) :
    QbY pairs h s n (QbF pairs h s ⟨c, t⟩) =
      decide ((t.2.val : ℤ) ∣ n + Qag h ((decodeStepWord c.val).take t.1.val)) := by
  exact congrArg (fun u : Qa3 pairs h s =>
    decide ((u.2.2.val : ℤ) ∣ n + Qag h ((decodeStepWord u.1.val).take u.2.1.val)))
      ((QbF pairs h s).symm_apply_apply ⟨c, t⟩)
lemma QcQ (d : ℕ) (hd : Squarefree d) (n : ℤ) :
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
lemma Qd0 (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple)) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      ∀ p ∈ ((w.get i).padding * (w.get i).tuple).primeFactors,
        (p : ℤ) ∣ n + Qag h (w.take i.val) := by
  rw [QhT]
  apply forall_congr'
  intro i
  simpa only [SignedStep.divisor, Nat.cast_mul] using
    QcQ _ (hsq _ (List.get_mem _ _)) (n + Qag h (w.take i.val))
theorem QiB (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (n : ℤ)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1)) :
    (Qbh pairs h s).eval (QbY pairs h s n) = true ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  rw [Qbh, AC0Circuit.finiteDNF_eval]
  have hprime (c : Qal pairs h s) :
      (∀ t : Qbl c,
        QbY pairs h s n (QbF pairs h s ⟨c, t⟩) = true) ↔
        PositiveWord h n (decodeStepWord c.val) := by
    have hc : ∀ a ∈ decodeStepWord c.val, Squarefree (a.padding * a.tuple) := by
      intro a ha
      exact hsq _ (c.property.1.2.2.1 a ha)
    rw [Qd0 h n _ hc]
    simp only [QiK, decide_eq_true_eq]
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
    obtain ⟨c, hc⟩ := Qee pairs s w hmin.1.2.1 hmin.1.2.2.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · simpa only [hc] using hmin
    · simpa only [hc] using hw
theorem QiC (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (Qbh pairs h s).depth ≤ 2 := AC0Circuit.finiteDNF_depth _ _
theorem QiD (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    (Qbh pairs h s).size =
      1 + ∑ c : Qal pairs h s, (1 + Fintype.card (Qbl c)) :=
  AC0Circuit.finiteDNF_size _ _
theorem Qe4 (pairs : Finset (ℕ × ℕ)) (s : ℕ) :
    Fintype.card (Qbk pairs s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s := by
  rw [show Fintype.card (Qbk pairs s) =
    ∑ m : Fin (s + 1), (2 * pairs.card) ^ m.val by
      simp only [Qbk, Fintype.card_sigma, Fintype.card_fun,
        StepAlphabet, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]]
  calc
    _ ≤ ∑ _m : Fin (s + 1), (max 1 (2 * pairs.card)) ^ s := by
      apply sum_le_sum
      intro m _
      exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (by omega))
    _ = _ := by simp [Nat.mul_comm]
theorem Qe8 {pairs : Finset (ℕ × ℕ)} {h s M : ℕ}
    (c : Qal pairs h s)
    (hM : ∀ a ∈ decodeStepWord c.val, (a.padding * a.tuple).primeFactors.card ≤ M) :
    Fintype.card (Qbl c) ≤ s * M := by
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
      rw [Qdk]
      exact Nat.le_of_lt_succ c.val.1.isLt)
theorem QiE (pairs : Finset (ℕ × ℕ)) (h s M : ℕ)
    (hM : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    (Qbh pairs h s).size ≤
      1 + ((s + 1) * (max 1 (2 * pairs.card)) ^ s) * (1 + s * M) := by
  have htests (c : Qal pairs h s) : Fintype.card (Qbl c) ≤ s * M :=
    Qe8 c (fun a ha => hM _ (c.property.1.2.2.1 a ha))
  have hcatalog : Fintype.card (Qal pairs h s) ≤
      (s + 1) * (max 1 (2 * pairs.card)) ^ s :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
      (Qe4 pairs s)
  rw [QiD]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _c : Qal pairs h s, (1 + s * M) :=
      sum_le_sum (fun c _ => Nat.add_le_add_left (htests c) 1)
    _ = Fintype.card (Qal pairs h s) * (1 + s * M) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcatalog
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaa (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
noncomputable def Qcg (P : Finset ℕ) (hV : 0 < Qaa P) : FiniteLaw P where
  weight p := (p.val : ℝ)⁻¹ / Qaa P
  nonneg p := div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hV.le
  total := by
    rw [← sum_div]
    exact div_self hV.ne'
variable {α : Type*} [Fintype α] [DecidableEq α]
lemma QhZ (P : Finset ℕ) (hV : 0 < Qaa P)
    (x : α → P) :
    Qaa P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => Qcg P hV)).weight x =
      ∏ z, ((x z).val : ℝ)⁻¹ := by
  change Qaa P ^ Fintype.card α *
    (∏ z, ((x z).val : ℝ)⁻¹ / Qaa P) = _
  rw [prod_div_distrib]
  simp only [prod_const, card_univ]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hV.ne')
lemma Qh0 (P : Finset ℕ) (hV : 0 < Qaa P)
    (E : (α → P) → Prop) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) =
      Qaa P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => Qcg P hV)).probability E := by
  classical
  simp only [FiniteLaw.probability, FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : E x
  · simp only [hx, ite_true, mul_one]
    exact (QhZ P hV x).symm
  · simp only [hx, ite_false, mul_zero]
lemma Qh1 (P : Finset ℕ) (hV : 0 < Qaa P)
    (E : (α → P) → Prop) (B : ℝ)
    (hB : (FiniteLaw.independent (fun _ : α => Qcg P hV)).probability E ≤ B) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      Qaa P ^ Fintype.card α * B := by
  rw [Qh0 P hV E]
  exact mul_le_mul_of_nonneg_left hB (pow_nonneg hV.le _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qah (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]
@[simp] lemma QcR (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) (hx : x.val < p) :
    (Qah B p hp hpB).weight x = (p : ℝ)⁻¹ := by
  simp [Qah, hx]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.Qiw {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp only [if_pos he, if_pos (h x he), le_refl]
  · simp only [if_neg he]
    split_ifs <;> norm_num
theorem Qcn (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (Qah B p hp hpB).probability
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (Qah B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [QcR B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [QcR B p hp hpB x hxp, if_neg hxr,
          mul_zero, if_neg hx]
      · simp only [Qah, if_neg hxp, zero_mul, if_neg hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp
def Qao (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
lemma QdN (w : List SignedStep) (p : ℕ) :
    p ∈ Qao w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [Qao, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get
def Qba {ι : Type*} (p : ι → ℕ) (h : ℕ) (w : List SignedStep)
    (r : ∀ i, ZMod (p i)) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      r i = -((Qag h (w.take k.val) : ℤ) : ZMod (p i))
theorem Qi3 {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple))
    (hcover : ∀ q ∈ Qao w, ∃ i, p i = q) :
    Qba p h w r ↔ PositiveWord h n w := by
  rw [Qd0 h n w hsq]
  constructor
  · intro hr k q hq
    have hmem : q ∈ Qao w :=
      (QdN w q).mpr ⟨k, hq⟩
    obtain ⟨i, rfl⟩ := hcover q hmem
    exact (QbH (r i) n _ (hn i)).mpr (hr k i hq)
  · intro hn' k i hi
    exact (QbH (r i) n _ (hn i)).mp (hn' k (p i) hi)
theorem Qi5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (h : ℕ) (w : List SignedStep) :
    (FiniteLaw.independent (fun i => Qah B (p i) (hp i) (hpB i))).probability
      (fun x => Qba p h w (fun i => ((x i).val : ZMod (p i)))) ≤
      ∏ i ∈ univ.filter (fun i => p i ∈ Qao w), (p i : ℝ)⁻¹ := by
  let E : ∀ i, Fin B → Prop := fun i x => ∀ k : Fin w.length,
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      (x.val : ZMod (p i)) = -((Qag h (w.take k.val) : ℤ) : ZMod (p i))
  have he : (fun x : ι → Fin B => Qba p h w
      (fun i => ((x i).val : ZMod (p i)))) = (fun x => ∀ i, E i (x i)) := by
    funext x
    exact propext (forall_comm)
  rw [he, FiniteLaw.QcA]
  rw [prod_filter]
  apply Finset.prod_le_prod
  · intro i _
    exact FiniteLaw.Qd5 _ _
  · intro i _
    by_cases hi : p i ∈ Qao w
    · rw [if_pos hi]
      obtain ⟨k, hk⟩ := (QdN w (p i)).mp hi
      exact ((Qah B (p i) (hp i) (hpB i)).Qiw
        (fun x hx => hx k hk)).trans_eq
          (Qcn B (p i) (hp i) (hpB i)
            (-((Qag h (w.take k.val) : ℤ) : ZMod (p i))))
    · rw [if_neg hi]
      exact FiniteLaw.Qd4 _ _
theorem Qi4 {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (h : ℕ) (w : List SignedStep)
    (hcover : ∀ q ∈ Qao w, ∃ i, p i = q) :
    (FiniteLaw.independent (fun i => Qah B (p i) (hp i) (hpB i))).probability
      (fun x => Qba p h w (fun i => ((x i).val : ZMod (p i)))) ≤
      ∏ q ∈ Qao w, (q : ℝ)⁻¹ := by
  have himage : (univ.filter (fun i => p i ∈ Qao w)).image p =
      Qao w := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hq
      obtain ⟨i, rfl⟩ := hcover q hq
      exact ⟨i, hq, rfl⟩
  have hbound := Qi5 B p hp hpB h w
  rw [← himage, prod_image (fun i _ j _ hij => hinj hij)]
  exact hbound
theorem QiM {ι : Type*} (p : ι → ℕ)
    (pairs : Finset (ℕ × ℕ)) (h s : ℕ) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ dq ∈ pairs, Squarefree (dq.2 * dq.1))
    (hcover : ∀ c : Qal pairs h s,
      ∀ q ∈ Qao (decodeStepWord c.val), ∃ i, p i = q) :
    (∃ c : Qal pairs h s, Qba p h (decodeStepWord c.val) r) ↔
      ProhibitedSite h s (fun d q => (d, q) ∈ pairs) n := by
  have he (c : Qal pairs h s) :
      Qba p h (decodeStepWord c.val) r ↔
        PositiveWord h n (decodeStepWord c.val) :=
    Qi3 p h _ r n hn
      (fun a ha => hsq _ (c.property.1.2.2.1 a ha)) (hcover c)
  simp_rw [he]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨decodeStepWord c.val, hc, c.property⟩
  · rintro ⟨w, hw, hmin⟩
    obtain ⟨c, hc⟩ := Qee pairs s w hmin.1.2.1 hmin.1.2.2.1
    refine ⟨⟨c, ?_⟩, ?_⟩
    · simpa only [hc] using hmin
    · simpa only [hc] using hw
theorem QiN {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (pairs : Finset (ℕ × ℕ)) (h s : ℕ)
    (hcover : ∀ c : Qal pairs h s,
      ∀ q ∈ Qao (decodeStepWord c.val), ∃ i, p i = q) :
    (FiniteLaw.independent (fun i => Qah B (p i) (hp i) (hpB i))).probability
      (fun x => ∃ c : Qal pairs h s,
        Qba p h (decodeStepWord c.val)
          (fun i => ((x i).val : ZMod (p i)))) ≤
      ∑ c : Qal pairs h s,
        ∏ q ∈ Qao (decodeStepWord c.val), (q : ℝ)⁻¹ := by
  apply (FiniteLaw.Qiv _ _).trans
  apply sum_le_sum
  intro c _
  exact Qi4 B p hinj hp hpB h _ (hcover c)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbf (Q : Finset ℕ) (B : ℕ)
    (n : ℤ) (z : Q → Fin B) (p : Q) : Bool :=
  decide ((p.val : ℤ) ∣ (z p).val + n)
lemma QhH (B p : ℕ) (hp : 2 ≤ p) (hpB : p ≤ B)
    (n : ℤ) (b : Bool) :
    (Qah B p (by omega) hpB).probability
      (fun z => decide ((p : ℤ) ∣ (z.val : ℤ) + n) = b) =
        (Qa6 p hp).weight b := by
  have he (z : Fin B) : (p : ℤ) ∣ (z.val : ℤ) + n ↔
      (z.val : ZMod p) = -(n : ZMod p) :=
    QbH (z.val : ZMod p) z.val n (by simp)
  have hh : (Qah B p (by omega) hpB).probability
      (fun z => (p : ℤ) ∣ (z.val : ℤ) + n) = (p : ℝ)⁻¹ := by
    simpa only [he] using Qcn B p (by omega) hpB (-(n : ZMod p))
  cases b
  · have hc := FiniteLaw.Qiu (Qah B p (by omega) hpB)
      (fun z => (p : ℤ) ∣ (z.val : ℤ) + n)
    rw [hh] at hc
    simpa [Qa6, booleanLaw, one_div] using hc
  · simpa [Qa6, booleanLaw, one_div] using hh
lemma QdV (Q : Finset ℕ) (B : ℕ)
    (hQ : ∀ p ∈ Q, 2 ≤ p) (hQB : ∀ p ∈ Q, p ≤ B) (n : ℤ)
    (F : (Q → Bool) → ℝ) :
    (FiniteLaw.independent (fun p : Q =>
      Qah B p.val (by have := hQ p p.property; omega) (hQB p p.property))).average
        (fun z => F (Qbf Q B n z)) =
          (QbE Q hQ).average F := by
  exact FiniteLaw.QdC
    (fun p : Q => Qah B p.val (by have := hQ p p.property; omega) (hQB p p.property))
    (fun p : Q => Qa6 p (hQ p p.property))
    (fun p (z : Fin B) => decide ((p.val : ℤ) ∣ (z.val : ℤ) + n))
    (fun p b => QhH B p (hQ p p.property) (hQB p p.property) n b) F
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qhx (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    Qan E L = Qan E 1 ∪
      QaW E false (Real.exp 1) (Real.exp L) := by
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
lemma Qhy (E : Finset ℕ) (L : ℝ) :
    Disjoint (Qan E 1)
      (QaW E false (Real.exp 1) (Real.exp L)) := by
  apply disjoint_left.mpr
  intro p hp hb
  have hp1 := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hp2 := (mem_Ioc.mp (mem_filter.mp hb).1).1
  omega
theorem Qae.QhG (hP : Qae) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ Qan E L, 1 / (p : ℝ)) ≤ (3 / 4 : ℝ) * Real.log L + C := by
  obtain ⟨K, hK, hband⟩ := hP.band_error E
  refine ⟨(∑ p ∈ Qan E 1, 1 / (p : ℝ)) + 4 * K,
    add_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity), fun L hL => ?_⟩
  rw [Qhx E L hL, sum_union (Qhy E L)]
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
lemma Qhz (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) (n : ℤ) :
    (QaX Q b : ℤ) ∣ n ↔
      ∀ p : Q, b p = true → (p.val : ℤ) ∣ n := by
  rw [QaX, Nat.cast_prod]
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
lemma QdU (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℤ) (q : ℕ) (hq : q ∈ Qak Q) :
    q.primeFactors ⊆ QaE Q (fun p => decide ((p.val : ℤ) ∣ n)) ↔
      (q : ℤ) ∣ n := by
  obtain ⟨b, rfl⟩ := Qdt Q q hq
  rw [← QdW Q hQ,
    Qhz Q hQ b n]
  simp only [Qb3, decide_eq_true_eq]
lemma Qht (η c x : ℝ) (j : ℤ) (hη : 0 < η) :
    paddingBin η c x = j ↔ (j : ℝ) * η ≤ x + c ∧ x + c < ((j : ℝ) + 1) * η := by
  rw [paddingBin, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
lemma Qcc (Q : Finset ℕ) (n : ℤ) :
    QaE Q (fun p => decide ((p.val : ℤ) ∣ n)) =
      Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    have hpQ := Qcd Q _ hp
    exact mem_filter.mpr ⟨hpQ, by
      simpa using (Qa5 Q _ ⟨p, hpQ⟩).mp hp⟩
  · intro hp
    exact (Qa5 Q _ ⟨p, (mem_filter.mp hp).1⟩).mpr
      (by simpa using (mem_filter.mp hp).2)
lemma QhE (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (n : ℤ) :
    (∑ q ∈ Qak Q, if (q : ℤ) ∣ n then (4 : ℝ) ^ q.primeFactors.card else 0) =
      (5 : ℝ) ^ (Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n)).card := by
  have hh := QhD Q hQ (fun p => decide ((p.val : ℤ) ∣ n))
  rw [QdT, ← Qcb,
    Qcc] at hh
  convert! hh using 1
  apply sum_congr rfl
  intro q hq
  have hd := QdU Q hQ n q hq
  rw [Qcc] at hd
  simp only [hd]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QcC (L η : ℝ) : Finset ℤ :=
  Icc 0 ⌊100 * L / η⌋
lemma Qhk (L η : ℝ) (j : ℤ) (hη : 0 < η) :
    j ∈ QcC L η ↔ 0 ≤ j ∧ (j : ℝ) * η ≤ 100 * L := by
  rw [QcC, mem_Icc, Int.le_floor, le_div_iff₀ hη]
def Qb2 (L η : ℝ) (d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    paddingBin η 0 (Real.log (d * q : ℕ)) ∈ QcC L η
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qad (W L : ℝ) : ℕ :=
  ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊
lemma QcL (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    Qar (L ^ (199 / 200 : ℝ)) W (Qad W L) ≤ L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qad W L : ℝ) ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W) :=
    Nat.floor_le (by positivity)
  have hj' := (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
  unfold Qar
  calc
    _ = Real.exp (Real.log L * (199 / 200 : ℝ) + 6 * W * Qad W L) := by
      rw [Real.rpow_def_of_pos hLp, Real.exp_add]
    _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L := Real.exp_log hLp
lemma Qgq (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ Qad W L := by
  filter_upwards [eventually_ge_atTop (Real.exp (1200 * W))] with L hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hl : 1200 * W ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hl0 : 0 ≤ Real.log L := le_trans (by positivity : (0 : ℝ) ≤ 1200 * W) hl
  unfold Qad
  apply (Nat.le_floor_iff (by positivity : 0 ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W))).mpr
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 6 * W)).mpr
  linarith
theorem Qae.Qdq (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ Qad W L ∧
      Qar (L ^ (199 / 200 : ℝ)) W (Qad W L) ≤ L ∧
      ∀ i : ℕ, (QaJ E (L ^ (199 / 200 : ℝ)) W i).Nonempty ∧
        W ≤ (∑ p ∈ QaJ E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ∧
        (∑ p ∈ QaJ E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ≤ 2 * W := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨A₀, _, hmass⟩ := hP.Qfi E W hWp
  have hlarge := (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop A₀)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Qgq W hWp,
    hlarge] with L hL hJ hA
  exact ⟨hJ, QcL W L hWp hL,
    hmass (L ^ (199 / 200 : ℝ)) hA⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ σ : Type*} [DecidableEq ι] [Fintype τ] [Fintype σ]
omit [DecidableEq ι] in
lemma Qh3 (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (x : ι → ℤ) :
    QaS n x = QaS m x := by
  unfold QaS
  rw [← e.sum_comp (fun i => (n i).eval x)]
  exact sum_congr rfl (fun i _ => by rw [hm])
lemma Qh2 (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i) (y : ι) (x : ι → ℤ) :
    Qas n y x = Qas m y x := by
  unfold Qas
  rw [← e.sum_comp (fun i => (n i).coefficientAt y x)]
  exact sum_congr rfl (fun i _ => by rw [hm])
lemma Qh4 (e : τ ≃ σ) (m : τ → PrimeMonomial ι)
    (n : σ → PrimeMonomial ι) (hm : ∀ i, n (e i) = m i)
    (selected control : ι) (x : ι → ℤ) :
    QaI n selected control x ↔ QaI m selected control x := by
  unfold QaI
  rw [Qh3 e m n hm, Qh2 e m n hm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev QcX (n N : ℕ) (ι : Type*) :=
  ι × ι × Fin n × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)
structure Qax (n N : ℕ) (ι : Type*) where
  mode : Fin 4
  chosen : Finset (Fin n)
  slot : chosen → QcX n N ι
noncomputable def Qco {n N : ℕ} {ι : Type*} (d : Qax n N ι) :
    Fin 4 × (Fin n → Option (QcX n N ι)) := by
  classical
  exact (d.mode, fun i => if hi : i ∈ d.chosen then some (d.slot ⟨i, hi⟩) else none)
lemma QjK (n N : ℕ) (ι : Type*) :
    Function.Injective (@Qco n N ι) := by
  classical
  rintro ⟨mode, chosen, slot⟩ ⟨mode', chosen', slot'⟩ heq
  have hmode : mode = mode' := congrArg Prod.fst heq
  have hfun := congrArg Prod.snd heq
  have hchosen : chosen = chosen' := by
    ext i
    have hi := congrFun hfun i
    by_cases h : i ∈ chosen
    · by_cases h' : i ∈ chosen'
      · exact iff_of_true h h'
      · exfalso
        simp [Qco, h, h'] at hi
    · by_cases h' : i ∈ chosen'
      · exfalso
        simp [Qco, h, h'] at hi
      · exact iff_of_false h h'
  subst mode'
  subst chosen'
  congr 1
  funext i
  have hi := congrFun hfun i.val
  simpa [Qco, i.property] using hi
instance (n N : ℕ) (ι : Type*) [Finite ι] : Finite (Qax n N ι) :=
  Finite.of_injective _ (QjK n N ι)
noncomputable instance (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype (Qax n N ι) := Fintype.ofFinite _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace FiniteLaw
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
theorem Qhr {κ : Type*} [LinearOrder κ]
    [Nonempty A] (coordinate : κ → ι)
    (μ : ι → FiniteLaw A) (E : κ → (ι → A) → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (R : Finset κ)
    (hdepends : ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ x a,
      E i (Function.update x (coordinate j) a) ↔ E i x)
    (hconditional : ∀ i ∈ R, ∀ x,
      (μ (coordinate i)).probability (fun a => E i (Function.update x (coordinate i) a)) ≤ δ) :
    (independent μ).probability (fun x => ∀ i ∈ R, E i x) ≤ δ ^ R.card := by
  classical
  revert hdepends hconditional
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hdepends hconditional
    by_cases hR : R.Nonempty
    · let i := R.max' hR
      have hi : i ∈ R := max'_mem R hR
      have hjlt (j : κ) (hj : j ∈ R.erase i) : j < i := by
        have hjR := (mem_erase.mp hj).2
        have hji := (mem_erase.mp hj).1
        exact lt_of_le_of_ne (le_max' R j hjR) hji
      have hretained : ∀ x a,
          (∀ j ∈ R.erase i, E j (Function.update x (coordinate i) a)) ↔ ∀ j ∈ R.erase i, E j x := by
        intro x a
        constructor <;> intro hx j hj
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mp (hx j hj)
        · exact (hdepends j (mem_erase.mp hj).2 i hi (hjlt j hj) x a).mpr (hx j hj)
      have hstep := Qf2 μ (coordinate i) (fun x => ∀ j ∈ R.erase i, E j x)
        (E i) δ hretained (hconditional i hi)
      have hevent : (fun x => ∀ j ∈ R, E j x) =
          (fun x => (∀ j ∈ R.erase i, E j x) ∧ E i x) := by
        funext x
        apply propext
        constructor
        · intro hx
          exact ⟨fun j hj => hx j (mem_erase.mp hj).2, hx i hi⟩
        · rintro ⟨hx, hxi⟩ j hj
          by_cases hji : j = i
          · simpa only [hji] using hxi
          · exact hx j (mem_erase.mpr ⟨hji, hj⟩)
      rw [hevent]
      apply hstep.trans
      have hrest := ih (R.erase i) (Finset.erase_ssubset hi)
        (fun j hj k hk hjk x a => hdepends j (mem_erase.mp hj).2 k (mem_erase.mp hk).2 hjk x a)
        (fun j hj => hconditional j (mem_erase.mp hj).2)
      have hmul := mul_le_mul_of_nonneg_left hrest hδ
      have hcard : R.card = (R.erase i).card + 1 := by
        rw [card_erase_of_mem hi]
        have hpos := card_pos.mpr hR
        omega
      simpa only [hcard, pow_succ, mul_comm] using hmul
    · have hzero : R = ∅ := not_nonempty_iff_eq_empty.mp hR
      rw [hzero, card_empty, pow_zero]
      exact Qd4 _ _
theorem Qhs {κ : Type*} [LinearOrder κ]
    (τ : κ → Type*) [∀ i, Fintype (τ i)]
    [Nonempty A] (μ : ι → FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, (value a).Prime) (hlo : ∀ a, H ≤ value a)
    (hhi : ∀ a, value a ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (value a : ℝ)⁻¹)
    (m : (i : κ) → τ i → PrimeMonomial ι) (selected control : κ → ι) (R : Finset κ)
    (hcontrol : ∀ i ∈ R, control i ≠ selected i)
    (htriangular : ∀ i ∈ R, ∀ j ∈ R, i < j →
      selected j ∉ Qbu (m i) ∧ control i ≠ selected j) :
    (independent μ).probability (fun x => ∀ i ∈ R,
      QaI (m i) (selected i) (control i) (Qam value x)) ≤
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ R.card := by
  classical
  let E : κ → (ι → A) → Prop := fun i x =>
    QaI (m i) (selected i) (control i) (Qam value x)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  apply Qhr selected μ E _ (by positivity) R ?_ ?_
  · intro i hi j hj hij x a
    exact Qh6 (m i) (selected i) (control i) (selected j)
      value x a (htriangular i hi j hj hij).1 (htriangular i hi j hj hij).2
  · intro i hi x
    have hlinear := Qhp (μ (selected i)) value hinj
      H N (value (x (control i)))
      (Qas (m i) (selected i) (Qam value x))
      (Qa7 (m i) (selected i) (Qam value x))
      hH hN (hprime _) hlo hhi (hweight (selected i))
    have hevent : (fun a => E i (Function.update x (selected i) a)) =
        (fun a => (value (x (control i)) : ℤ) ∣
          Qas (m i) (selected i) (Qam value x) * value a +
          Qa7 (m i) (selected i) (Qam value x) ∧
          ¬(value (x (control i)) : ℤ) ∣
            Qas (m i) (selected i) (Qam value x)) := by
      funext a
      exact propext (Qh7 (m i) (selected i) (control i)
        (hcontrol i hi) value x a)
    rw [hevent]
    apply hlinear.trans
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hH)
      (by exact_mod_cast hlo (x (control i)))
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure QaU (ι : Type*) [DecidableEq ι] where
  Index : Type
  [indexFintype : Fintype Index]
  [indexOrder : LinearOrder Index]
  Term : Index → Type
  [termFintype : ∀ i, Fintype (Term i)]
  relation : (i : Index) → Term i → PrimeMonomial ι
  selected : Index → ι
  control : Index → ι
  control_ne : ∀ i, control i ≠ selected i
  triangular : ∀ i j, i < j →
    selected j ∉ Qbu (relation i) ∧ control i ≠ selected j
namespace QaU
variable {ι : Type*} [DecidableEq ι]
instance (S : QaU ι) : Fintype S.Index := S.indexFintype
instance (S : QaU ι) : LinearOrder S.Index := S.indexOrder
instance (S : QaU ι) (i : S.Index) : Fintype (S.Term i) := S.termFintype i
def size (S : QaU ι) : ℕ := Fintype.card S.Index
def Holds (S : QaU ι) (x : ι → ℤ) : Prop :=
  ∀ i, QaI (S.relation i) (S.selected i) (S.control i) x
theorem QcN [Fintype ι] {A : Type*} [Fintype A] [Nonempty A]
    (S : QaU ι) (μ : ι → FiniteLaw A) (value : A → ℕ)
    (hinj : Function.Injective value) (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hprime : ∀ a, (value a).Prime) (hlo : ∀ a, H ≤ value a)
    (hhi : ∀ a, value a ≤ N) (hweight : ∀ i a, (μ i).weight a ≤ (value a : ℝ)⁻¹) :
    (FiniteLaw.independent μ).probability (fun x => S.Holds (Qam value x)) ≤
      ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ S.size := by
  simpa only [Holds, Finset.mem_univ, forall_true_left, card_univ, size] using
    FiniteLaw.Qhs S.Term μ value hinj H N hH hN hprime
      hlo hhi hweight S.relation S.selected S.control univ
      (fun i _ => S.control_ne i) (fun i _ j _ hij => S.triangular i j hij)
theorem QiU [Fintype ι] (S : QaU ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qaa P)
    (H N : ℕ) (hH : 0 < H) (hN : 1 ≤ N)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ N) :
    (∑ x : ι → P, if S.Holds (Qam Subtype.val x)
      then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      Qaa P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log N) / H) ^ S.size := by
  classical
  have hVp : 0 < Qaa P := lt_of_lt_of_le zero_lt_one hV
  have hPnonempty : Nonempty P := by
    have hPn : P.Nonempty := by
      by_contra hn
      have hpempty : P = ∅ := not_nonempty_iff_eq_empty.mp hn
      have hz : Qaa P = 0 := by
        subst P
        simp [Qaa]
      linarith
    obtain ⟨p, hp⟩ := hPn
    exact ⟨⟨p, hp⟩⟩
  have : Nonempty P := hPnonempty
  apply Qh1 P hVp _ _
  apply S.QcN (fun _ => Qcg P hVp) Subtype.val
    Subtype.val_injective H N hH hN (fun p => hP p.val p.property)
    (fun p => hlo p.val p.property) (fun p => hhi p.val p.property)
  intro i p
  change (p.val : ℝ)⁻¹ / Qaa P ≤ (p.val : ℝ)⁻¹
  exact div_le_self (by positivity) hV
end QaU
end TPC
end OAI
namespace OAI
namespace TPC
structure QcV (ι : Type*) where
  Term : Type
  [termFintype : Fintype Term]
  monomial : Term → PrimeMonomial ι
instance {ι : Type*} (p : QcV ι) : Fintype p.Term := p.termFintype
namespace Qax
variable {n N : ℕ} {ι : Type*} [DecidableEq ι]
abbrev selected (d : Qax n N ι) (i : d.chosen) : ι := (d.slot i).1
abbrev control (d : Qax n N ι) (i : d.chosen) : ι := (d.slot i).2.1
abbrev partner (d : Qax n N ι) (i : d.chosen) : Fin n := (d.slot i).2.2.1
abbrev left (d : Qax n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.1
abbrev right (d : Qax n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.1
abbrev departure (d : Qax n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.1
abbrev QdX (d : Qax n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.2.2
def relation (d : Qax n N ι) (main : Qac ι)
    (word : Fin n → Qac ι) (h : ℕ) (i : d.chosen) : QcV ι :=
  if d.mode.val < 2 then {
    Term := Fin (word i).word.length
    termFintype := inferInstance
    monomial := (word i).QaA h (d.left i) (d.right i) }
  else if d.mode.val = 2 then {
    Term := Fin main.word.length ⊕ (Fin (word i).word.length ⊕ Fin (word (d.partner i)).word.length)
    termFintype := inferInstance
    monomial := Qdd main (word i) (word (d.partner i)) h
      (d.left i) (d.right i) (d.departure i) (d.QdX i) }
  else {
    Term := Fin main.word.length ⊕ (Fin (word (d.partner i)).word.length ⊕ Fin (word i).word.length)
    termFintype := inferInstance
    monomial := Qdd main (word (d.partner i)) (word i) h
      (d.left i) (d.right i) (d.QdX i) (d.departure i) }
noncomputable abbrev chosenOrder (d : Qax n N ι) : LinearOrder d.chosen :=
  if d.mode.val % 2 = 0 then inferInstance
  else (inferInstance : LinearOrder (OrderDual d.chosen))
def Triangular (d : Qax n N ι) (main : Qac ι)
    (word : Fin n → Qac ι) (h : ℕ) : Prop :=
  (∀ i, d.control i ≠ d.selected i) ∧
    ∀ i j, @LT.lt d.chosen d.chosenOrder.toLT i j →
      d.selected j ∉ Qbu (d.relation main word h i).monomial ∧
        d.control i ≠ d.selected j
def Holds (d : Qax n N ι) (main : Qac ι)
    (word : Fin n → Qac ι) (h : ℕ) (x : ι → ℤ) : Prop :=
  ∀ i, QaI (d.relation main word h i).monomial (d.selected i) (d.control i) x
noncomputable def toSystem (d : Qax n N ι) (main : Qac ι)
    (word : Fin n → Qac ι) (h : ℕ) (ht : d.Triangular main word h) :
    QaU ι where
  Index := d.chosen
  indexFintype := inferInstance
  indexOrder := d.chosenOrder
  Term i := (d.relation main word h i).Term
  termFintype i := (d.relation main word h i).termFintype
  relation i := (d.relation main word h i).monomial
  selected := d.selected
  control := d.control
  control_ne := ht.1
  triangular := ht.2
@[simp] lemma toSystem_size (d : Qax n N ι) (main : Qac ι)
    (word : Fin n → Qac ι) (h : ℕ) (ht : d.Triangular main word h) :
    (d.toSystem main word h ht).size = d.chosen.card := by
  exact Fintype.card_coe d.chosen
end Qax
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace Qac
variable {ι : Type*} [DecidableEq ι]
structure PatternEquiv (w v : Qac ι) where
  index : Fin w.word.length ≃ Fin v.word.length
  index_val : ∀ i, (index i).val = i.val
  monomial : ∀ h i, v.monomial h (index i) = w.monomial h i
omit [DecidableEq ι] in
lemma PatternEquiv.interval {w v : Qac ι} (e : PatternEquiv w v)
    (h a b : ℕ) (i : Fin w.word.length) :
    v.QaA h a b (e.index i) = w.QaA h a b i := by
  simp only [QaA, e.index_val, e.monomial]
def resample (w : Qac ι) (value : ι → ℕ) : Qac ι where
  word := List.ofFn (fun i : Fin w.word.length =>
    ⟨(w.word[i.val]'i.isLt).forward, ∏ z ∈ w.labels i, value z,
      (w.word[i.val]'i.isLt).padding⟩)
  labels i := w.labels ⟨i.val, by simpa using i.isLt⟩
omit [DecidableEq ι] in
@[simp] lemma resample_length (w : Qac ι) (value : ι → ℕ) :
    (w.resample value).word.length = w.word.length := by
  simp [resample]
omit [DecidableEq ι] in
lemma Qd7 (w : Qac ι) (value : ι → ℕ) :
    (w.resample value).Realizes value := by
  intro i
  simp [resample, List.getElem_ofFn]
def resamplePattern (w : Qac ι) (value : ι → ℕ) :
    PatternEquiv w (w.resample value) where
  index := finCongr (w.resample_length value).symm
  index_val _ := rfl
  monomial h i := by
    simp only [monomial, resample, List.getElem_ofFn]
    rfl
end Qac
variable {ι : Type*} [DecidableEq ι]
namespace Qax
variable {n N : ℕ}
end Qax
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QaN.exists_active {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    {w : List SignedStep} (hw : QaN h s supply w)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding) :
    ∃ z, ActivePrime h w z := by
  have hlen : 3 ≤ w.length := hw.1
  have hinter : Qcs w := hw.2.2.2.2.1
  obtain ⟨z, hz, hzprev⟩ := QeV w J hsq hcard hw.2.2.2.1
    (w.length - 2) (by omega)
  have hlast : w.length - 2 + 1 = w.length - 1 := by omega
  have hzlast : TuplePrimeAt w z (w.length - 1) := hlast ▸ hz
  have hearly : ∀ i, i < w.length - 1 → ¬TuplePrimeAt w z i := by
    intro i hi hzi
    exact hzprev (hinter z i (w.length - 2) (w.length - 1)
      (by omega) (by omega) (by omega) hzi hzlast)
  refine ⟨z, hw.last_new_active hzlast hearly ?_⟩
  intro p i hp hi hnot
  apply QjQ hsupport p i ?_ hi hnot
  obtain ⟨j, hj⟩ := hp
  exact ⟨j, hj.index_lt, hj⟩
abbrev BadRelationCode (N : ℕ) (ι : Type*) := ι × ι × Fin (N + 1) × Fin (N + 1)
namespace BadRelationCode
variable {N : ℕ} {ι : Type*} [DecidableEq ι]
def Holds (d : BadRelationCode N ι) (w : Qac ι) (h : ℕ) (x : ι → ℤ) : Prop :=
  d.2.1 ≠ d.1 ∧ QaI (w.QaA h d.2.2.1 d.2.2.2) d.1 d.2.1 x
def toSystem (d : BadRelationCode N ι) (w : Qac ι) (h : ℕ)
    (hne : d.2.1 ≠ d.1) : QaU ι where
  Index := Fin 1
  Term _ := Fin w.word.length
  relation _ := w.QaA h d.2.2.1 d.2.2.2
  selected _ := d.1
  control _ := d.2.1
  control_ne _ := hne
  triangular i j hij := by have hi := i.isLt; have hj := j.isLt; omega
lemma toSystem_size (d : BadRelationCode N ι) (w : Qac ι) (h : ℕ)
    (hne : d.2.1 ≠ d.1) : (d.toSystem w h hne).size = 1 := by
  change Fintype.card (Fin 1) = 1
  exact Fintype.card_fin 1
end BadRelationCode
def Qbm {ι : Type*} [DecidableEq ι]
    (w : Qac ι) (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (value : ι → ℕ) : Prop :=
  Function.Injective value ∧ (∀ i, (value i).Prime) ∧
  QaN h s supply (w.resample value).word ∧
  (∀ a ∈ (w.resample value).word, Squarefree a.tuple) ∧
  (∀ a ∈ (w.resample value).word, a.tuple.primeFactors.card = J) ∧
  (∀ p j, TuplePrimeAt (w.resample value).word p j →
    ¬p ∣ h ∧ ∀ a ∈ (w.resample value).word, ¬p ∣ a.padding)
theorem QiW {ι : Type*} [DecidableEq ι]
    {h s J N : ℕ} {supply : ℕ → ℕ → Prop}
    (w : Qac ι) (hN : w.word.length ≤ N) (value : ι → ℕ)
    (hevent : Qbm w h s J supply value) :
    ∃ d : BadRelationCode N ι, d.Holds w h (fun i => (value i : ℤ)) := by
  rcases hevent with ⟨hinj, hprime, hpro, hsq, hcard, hsupport⟩
  obtain ⟨z, hz⟩ := hpro.exists_active hsq hcard hsupport
  have hzseen : ∃ r, TuplePrimeAt (w.resample value).word z r := by
    by_contra! hn
    rcases hz with ⟨c, a, b, _, _, _, _, hnonzero⟩
    apply hnonzero
    have he : Qa2 h (w.resample value).word z a b = 0 := by
      unfold Qa2
      simp only [hn, ite_false, sum_const_zero]
    rw [he]
    exact dvd_zero _
  obtain ⟨rz, hrz⟩ := hzseen
  obtain ⟨y, _, hy⟩ := (w.resample value).QdQ value hprime
    (w.Qd7 value) z ⟨rz, hrz.index_lt⟩ hrz
  have hyactive : ActivePrime h (w.resample value).word (value y) := by simpa only [hy] using hz
  obtain ⟨control, a, b, hne, hab, hb, he⟩ := (w.resample value).active_relation h value
    hinj hprime (w.Qd7 value) y hyactive
  have hbn : b ≤ N := hb.trans (by simpa only [Qac.resample_length] using hN)
  refine ⟨⟨y, control, ⟨a, by omega⟩, ⟨b, by omega⟩⟩, hne, ?_⟩
  exact (Qh4 (w.resamplePattern value).index _ _
    ((w.resamplePattern value).interval h a b) y control _).mp he
theorem QeZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N h : ℕ) (w : Qac ι)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ x : ι → P, if ∃ d : BadRelationCode N ι,
      d.Holds w h (Qam Subtype.val x)
      then ∏ i, ((x i).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card ι ^ 2 * (N + 1) ^ 2 : ℕ) * Qaa P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  let D := {d : BadRelationCode N ι // d.2.1 ≠ d.1}
  have hone (d : D) :
      (∑ x : ι → P, if d.val.Holds w h (Qam Subtype.val x)
        then ∏ i, ((x i).val : ℝ)⁻¹ else 0) ≤
      Qaa P ^ Fintype.card ι * ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
    have hs := (d.val.toSystem w h d.property).QiU P hP hV H B hH hB hlo hhi
    rw [BadRelationCode.toSystem_size, pow_one] at hs
    have he (x : ι → ℤ) : d.val.Holds w h x ↔ (d.val.toSystem w h d.property).Holds x := by
      constructor
      · intro hx _
        exact hx.2
      · intro hx
        exact ⟨d.property, hx (0 : Fin 1)⟩
    simpa only [he] using hs
  calc
    _ ≤ ∑ d : D, ∑ x : ι → P,
        if d.val.Holds w h (Qam Subtype.val x)
          then ∏ i, ((x i).val : ℝ)⁻¹ else 0 := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      by_cases hx : ∃ d : BadRelationCode N ι, d.Holds w h (Qam Subtype.val x)
      · rw [if_pos hx]
        obtain ⟨d, hd⟩ := hx
        have hi := single_le_sum (f := fun d : D =>
          if d.val.Holds w h (Qam Subtype.val x)
            then ∏ i, ((x i).val : ℝ)⁻¹ else 0)
          (fun _ _ => by split_ifs <;> positivity) (mem_univ (⟨d, hd.1⟩ : D))
        simpa only [if_pos hd] using hi
      · rw [if_neg hx]
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    _ ≤ (Fintype.card D : ℝ) * (Qaa P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H)) := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        (sum_le_sum (s := (univ : Finset D)) (fun d _ => hone d))
    _ ≤ _ := by
      have hc : Fintype.card D ≤ Fintype.card ι ^ 2 * (N + 1) ^ 2 := by
        apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
        simp only [BadRelationCode, Fintype.card_prod, Fintype.card_fin]
        ring
      have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
      calc
        _ ≤ (Fintype.card ι ^ 2 * (N + 1) ^ 2 : ℕ) *
            (Qaa P ^ Fintype.card ι * ((H : ℝ)⁻¹ + (1 + Real.log B) / H)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by ring
theorem QiV {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s J : ℕ} {supply : ℕ → ℕ → Prop}
    (N h : ℕ) (w : Qac ι) (hN : w.word.length ≤ N)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hV : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ x : ι → P, if Qbm w h s J supply (fun i => (x i).val)
      then ∏ i, ((x i).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card ι ^ 2 * (N + 1) ^ 2 : ℕ) * Qaa P ^ Fintype.card ι *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  apply le_trans _ (QeZ N h w P hP hV H B hH hB hlo hhi)
  apply sum_le_sum
  intro x _
  by_cases he : Qbm w h s J supply (fun i => (x i).val)
  · have hd : ∃ d : BadRelationCode N ι, d.Holds w h (Qam Subtype.val x) :=
      QiW w hN (fun i => (x i).val) he
    rw [if_pos he, if_pos hd]
  · rw [if_neg he]
    split_ifs <;> positivity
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
noncomputable def code (a : PrimeSlotData R N) : CrudeWordCode R N R :=
  (a.forward, Qbz a.prime ∅, a.row, a.isPadding)
lemma Qdb (a : PrimeSlotData R N) (i j : Fin N) :
    a.code.2.1 i = a.code.2.1 j ↔ a.prime i = a.prime j :=
  Qft a.prime ∅ i j
lemma Qb6 (a : PrimeSlotData R N) (i : Fin N) :
    a.prime (a.code.2.1 i) = a.prime i :=
  Qb7 a.prime ∅ i
end PrimeSlotData
namespace CrudeWordCode
variable {R N : ℕ}
def usedClasses (c : CrudeWordCode R N R) : Finset (Fin N) := univ.image c.2.1
def classAt (c : CrudeWordCode R N R) (i : Fin N) : c.usedClasses :=
  ⟨c.2.1 i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
def primeData (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : PrimeSlotData R N where
  forward := c.1
  row := c.2.2.1
  isPadding := c.2.2.2
  prime i := value (c.classAt i)
def numericalWord (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : List SignedStep :=
  (c.primeData value).word
lemma QhW (a : PrimeSlotData R N) :
    a.code.primeData (fun c => a.prime c.val) = a := by
  cases a with
  | mk forward row isPadding prime =>
      unfold primeData PrimeSlotData.code
      congr 1
      funext i
      exact Qb7 prime ∅ i
lemma Qhq (a : PrimeSlotData R N) :
    a.code.numericalWord (fun c => a.prime c.val) = a.word := by
  exact congrArg PrimeSlotData.word (QhW a)
lemma QbQ (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) :
    (c.numericalWord value).length = R := by
  simp [numericalWord, PrimeSlotData.word]
lemma QdP (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) (i : Fin R) :
    (c.numericalWord value)[i.val]'(by rw [QbQ]; exact i.isLt) =
      ⟨c.1 i,
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = false), value (c.classAt j),
        ∏ j ∈ univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = true), value (c.classAt j)⟩ := by
  simp [numericalWord, PrimeSlotData.word, PrimeSlotData.factor, PrimeSlotData.slots, primeData]
  constructor <;> congr 1
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
def recordedSlots (c : CrudeWordCode R N R) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = b)
def KindConsistent (c : CrudeWordCode R N R) : Prop :=
  ∀ j, c.2.2.2 (c.2.1 j) = c.2.2.2 j
def RowInjective (c : CrudeWordCode R N R) : Prop :=
  ∀ i b, Set.InjOn c.2.1 (c.recordedSlots i b)
def tupleClasses (c : CrudeWordCode R N R) : Finset c.usedClasses :=
  univ.filter (fun z => c.2.2.2 z.val = false)
def tupleLabels (c : CrudeWordCode R N R) (i : Fin R) : Finset c.tupleClasses :=
  ((c.recordedSlots i false).image c.classAt).subtype (fun z => z ∈ c.tupleClasses)
lemma Qfk (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = false) : c.classAt j ∈ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  exact (hc j).trans hj
lemma Qfl (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (j : Fin N) (hj : c.2.2.2 j = true) : c.classAt j ∉ c.tupleClasses := by
  simp only [tupleClasses, mem_filter, mem_univ, true_and, classAt]
  rw [hc j, hj]
  decide
lemma tuple_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (i : Fin R) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i false,
      joinCoordinates c.tupleClasses a b (c.classAt j)) =
        ∏ z ∈ c.tupleLabels i, a z := by
  let f (j : Fin N) (hj : j ∈ c.recordedSlots i false) : c.tupleClasses :=
    ⟨c.classAt j, c.Qfk hc j (mem_filter.mp hj).2.2⟩
  apply prod_bij f
  · intro j hj
    exact mem_subtype.mpr (mem_image.mpr ⟨j, hj, rfl⟩)
  · intro j hj k hk he
    exact hi i false hj hk (congrArg (fun z : c.tupleClasses => z.val.val) he)
  · intro z hz
    obtain ⟨j, hj, he⟩ := mem_image.mp (mem_subtype.mp hz)
    exact ⟨j, hj, Subtype.ext he⟩
  · intro j hj
    exact QbP c.tupleClasses a b (f j hj)
lemma padding_product (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (i : Fin R) (a a' : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a b (c.classAt j)) =
      ∏ j ∈ c.recordedSlots i true, joinCoordinates c.tupleClasses a' b (c.classAt j) := by
  apply prod_congr rfl
  intro j hj
  have hn := c.Qfl hc j (mem_filter.mp hj).2.2
  simp only [joinCoordinates, hn, dite_false]
def labeledWord (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) : Qac c.tupleClasses where
  word := c.numericalWord (joinCoordinates c.tupleClasses (fun _ => 1) b)
  labels i := c.tupleLabels ⟨i.val, by
    exact lt_of_lt_of_eq i.isLt (QbQ c _)⟩
lemma QdK (c : CrudeWordCode R N R)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    (c.labeledWord b).word.length = R := c.QbQ _
theorem Qhg (c : CrudeWordCode R N R) (hc : c.KindConsistent)
    (hi : c.RowInjective) (a : c.tupleClasses → ℕ)
    (b : {z : c.usedClasses // z ∉ c.tupleClasses} → ℕ) :
    ((c.labeledWord b).resample a).word =
      c.numericalWord (joinCoordinates c.tupleClasses a b) := by
  apply List.ext_getElem
  · rw [Qac.resample_length, QdK, QbQ]
  · intro i hi₁ hi₂
    have hiR : i < R := by simpa only [QbQ] using hi₂
    let j : Fin R := ⟨i, hiR⟩
    have hp := c.padding_product hc j (fun _ => 1) a b
    have ht := c.tuple_product hc hi j a b
    have hf := c.QdP (joinCoordinates c.tupleClasses (fun _ => 1) b) j
    simp only [Qac.resample, List.getElem_ofFn, labeledWord]
    rw [c.QdP _ j]
    congr 1
    · exact congrArg SignedStep.forward hf
    · exact Prod.ext ht.symm ((congrArg SignedStep.padding hf).trans hp)
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qjv {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :
    (∑ x : ι → P, ∏ i, ((x i).val : ℝ)⁻¹) = Qaa P ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, Qaa] using
    (Fintype.prod_sum (fun (_ : ι) (p : P) => (p.val : ℝ)⁻¹)).symm
lemma QiT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : S → ℕ) (b : {i // i ∉ S} → ℕ) :
    (∏ i, ((joinCoordinates S a b i : ℕ) : ℝ)⁻¹) =
      (∏ i : S, (a i : ℝ)⁻¹) * ∏ i : {i // i ∉ S}, (b i : ℝ)⁻¹ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [QbP, QdH]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
theorem Qjs {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {s J : ℕ} {supply : ℕ → ℕ → Prop}
    (R h : ℕ) (P Q : Finset ℕ) (word : (κ → Q) → Qac ι)
    (hlen : ∀ b, (word b).word.length ≤ R)
    (hP : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ b : κ → Q, (∏ j, ((b j).val : ℝ)⁻¹) *
      ∑ a : ι → P, if Qbm (word b) h s J supply (fun i => (a i).val)
        then ∏ i, ((a i).val : ℝ)⁻¹ else 0) ≤
      (Fintype.card ι ^ 2 * (R + 1) ^ 2 : ℕ) *
        Qaa P ^ Fintype.card ι * Qaa Q ^ Fintype.card κ *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  let C : ℝ := (Fintype.card ι ^ 2 * (R + 1) ^ 2 : ℕ) *
    Qaa P ^ Fintype.card ι * ((H : ℝ)⁻¹ + (1 + Real.log B) / H)
  have hinner (b : κ → Q) :
      (∑ a : ι → P, if Qbm (word b) h s J supply (fun i => (a i).val)
        then ∏ i, ((a i).val : ℝ)⁻¹ else 0) ≤ C :=
    QiV R h (word b) (hlen b)
      P hP hVP H B hH hB hlo hhi
  calc
    _ ≤ ∑ b : κ → Q, (∏ j, ((b j).val : ℝ)⁻¹) * C := by
      exact sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hinner b)
        (prod_nonneg (fun j _ => by positivity)))
    _ = (∑ b : κ → Q, ∏ j, ((b j).val : ℝ)⁻¹) * C := (sum_mul _ _ _).symm
    _ = Qaa Q ^ Fintype.card κ * C := by
      rw [Qjv (ι := κ) Q]
    _ = _ := by dsimp [C]; ring
theorem Qjr {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {s J : ℕ} {supply : ℕ → ℕ → Prop}
    (R h : ℕ) (P Q : Finset ℕ) (word : (κ → Q) → Qac ι)
    (hlen : ∀ b, (word b).word.length ≤ R)
    (E : (ι → P) → (κ → Q) → Prop)
    (hE : ∀ a b, E a b →
      Qbm (word b) h s J supply (fun i => (a i).val))
    (hP : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ b : κ → Q, ∑ a : ι → P, if E a b then
      (∏ i, ((a i).val : ℝ)⁻¹) * (∏ j, ((b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card ι ^ 2 * (R + 1) ^ 2 : ℕ) *
        Qaa P ^ Fintype.card ι * Qaa Q ^ Fintype.card κ *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  apply le_trans _ (Qjs (s := s) (J := J) (supply := supply)
    R h P Q word hlen
    hP hVP H B hH hB hlo hhi)
  apply sum_le_sum
  intro b _
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  by_cases he : E a b
  · simp only [if_pos he, if_pos (hE a b he)]
    exact le_of_eq (mul_comm _ _)
  · simp only [if_neg he]
    split_ifs <;> positivity
theorem CrudeWordCode.prohibited_fiber_reciprocal_bound {R N s J h : ℕ}
    {supply : ℕ → ℕ → Prop} (c : CrudeWordCode R N R)
    (hc : c.KindConsistent) (hi : c.RowInjective) (P Q : Finset ℕ)
    (E : (c.tupleClasses → P) → ({z : c.usedClasses // z ∉ c.tupleClasses} → Q) → Prop)
    (hE : ∀ a b, E a b →
      let w := c.numericalWord (joinCoordinates c.tupleClasses
        (fun i => (a i).val) (fun j => (b j).val))
      Function.Injective (fun i => (a i).val) ∧
      QaN h s supply w ∧
      (∀ t ∈ w, Squarefree t.tuple) ∧
      (∀ t ∈ w, t.tuple.primeFactors.card = J) ∧
      (∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ t ∈ w, ¬p ∣ t.padding))
    (hP : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
      ∑ a : c.tupleClasses → P, if E a b then
        (∏ i, ((a i).val : ℝ)⁻¹) * (∏ j, ((b j).val : ℝ)⁻¹) else 0) ≤
      (Fintype.card c.tupleClasses ^ 2 * (R + 1) ^ 2 : ℕ) *
        Qaa P ^ Fintype.card c.tupleClasses *
        Qaa Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  apply Qjr (s := s) (J := J) (supply := supply) R h P Q
    (fun b => c.labeledWord (fun j => (b j).val))
    (fun b => (c.QdK _).le) E ?_ hP hVP H B hH hB hlo hhi
  intro a b hab
  have he := hE a b hab
  unfold Qbm
  rw [c.Qhg hc hi]
  exact ⟨he.1, fun i => hP (a i).val (a i).property, he.2⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev QcU (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : QcU J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val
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
lemma Qdw (value : (i : α) → P i → ℕ)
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
lemma Qcj {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma Qfv {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : QcU J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Squarefree (columnTuple w i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ l _ hne
    change IsRelPrime (w j i).val (w l i).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime j _ (w j i).property)
      (hprime l _ (w l i).property)).mpr
      (fun he => hne (Qcj (fun j => w j i) hdisjoint he))
  · intro j _
    exact (hprime j _ (w j i).property).squarefree
theorem Qim {J : ℕ} {P : Fin J → Finset ℕ}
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
noncomputable def Qau {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def primeTuplePool {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.biUnion P
lemma QbD {J : ℕ} {P : Fin J → Finset ℕ} {p : ℕ} :
    p ∈ primeTuplePool P ↔ ∃ j, p ∈ P j := by
  simp only [primeTuplePool, mem_biUnion, mem_univ, true_and]
lemma Qil {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime) {p : ℕ} (hp : p ∈ primeTuplePool P) :
    p.Prime := by
  obtain ⟨j, hj⟩ := QbD.mp hp
  exact hprime j p hj
lemma Qbt (S : Finset ℕ) :
    Qaa S = ∑ p ∈ S, 1 / (p : ℝ) := by
  unfold Qaa
  simpa only [one_div] using sum_coe_sort S (fun p : ℕ => 1 / (p : ℝ))
lemma QhX {S T : Finset ℕ} (hST : S ⊆ T) :
    Qaa S ≤ Qaa T := by
  rw [Qbt, Qbt]
  exact sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)
lemma Qik {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Qaa (primeTuplePool P) = ∑ j, Qaa (P j) := by
  simp only [Qbt, primeTuplePool]
  apply sum_biUnion
  intro j _ l _ hne
  exact hdisjoint j l (Ne.symm hne)
lemma Qci {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {d : ℕ} (hd : d ∈ Qau P) :
    Squarefree d ∧ d.primeFactors.card = J ∧ d.primeFactors ⊆ primeTuplePool P := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  have hf : (∏ j, (x j).val).primeFactors = univ.image (fun j => (x j).val) :=
    Qdw (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) x (Qcj x hdisjoint)
  refine ⟨?_, ?_, ?_⟩
  · exact Qfv (fun j (_ : Fin 1) => x j) 0 hprime hdisjoint
  · rw [hf, card_image_of_injective _ (Qcj x hdisjoint),
      card_univ, Fintype.card_fin]
  · rw [hf]
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact QbD.mpr ⟨j, (x j).property⟩
lemma Qea (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {q : ℕ} (hq : q ∈ Qak Q) : Squarefree q := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  have hprime (p : ℕ) (hp : p ∈ U) := hQ p ((mem_powerset.mp hU) hp)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hne
    change IsRelPrime p r
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime p hp) (hprime r hr)).mpr hne
  · intro p hp
    exact (hprime p hp).squarefree
noncomputable def Qb5 (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Qak Q).filter (fun q => q.primeFactors.card ≤ M)
noncomputable def QbT {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (M : ℕ) (eligible : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((Qau P).product (Qb5 Q M)).filter
    (fun dq => eligible dq.1 dq.2)
lemma Qbs {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {M : ℕ} {eligible : ℕ → ℕ → Prop} {dq : ℕ × ℕ} :
    dq ∈ QbT P Q M eligible ↔
      dq.1 ∈ Qau P ∧ dq.2 ∈ Qak Q ∧
        dq.2.primeFactors.card ≤ M ∧ eligible dq.1 dq.2 := by
  rcases dq with ⟨d, q⟩
  simp only [QbT, Qb5, Finset.product_eq_sprod,
    mem_filter, Finset.mem_product]
  tauto
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {R : ℕ}
abbrev ActualPrimeSlot (w : Fin R → SignedStep) :=
  Σ i : Fin R, (w i).tuple.primeFactors ⊕ (w i).padding.primeFactors
def actualSlotPrime (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : ℕ :=
  match s.2 with
  | .inl p => p.val
  | .inr p => p.val
def actualSlotKind (w : Fin R → SignedStep) (s : ActualPrimeSlot w) : Bool :=
  match s.2 with
  | .inl _ => false
  | .inr _ => true
theorem QeK (w : Fin R → SignedStep) (J M : ℕ)
    (hJ : ∀ i, (w i).tuple.primeFactors.card ≤ J)
    (hM : ∀ i, (w i).padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot w) ≤ R * (J + M) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ i : Fin R, ((w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
    _ ≤ ∑ _i : Fin R, (J + M) := sum_le_sum (fun i _ => Nat.add_le_add (hJ i) (hM i))
    _ = _ := by simp
noncomputable def QaV (w : Fin R → SignedStep) :
    ActualPrimeSlot w ≃ Fin (Fintype.card (ActualPrimeSlot w)) :=
  Fintype.equivFin (ActualPrimeSlot w)
noncomputable def Qaq (w : Fin R → SignedStep) :
    PrimeSlotData R (Fintype.card (ActualPrimeSlot w)) where
  forward i := (w i).forward
  row j := ((QaV w).symm j).1
  isPadding j := actualSlotKind w ((QaV w).symm j)
  prime j := actualSlotPrime w ((QaV w).symm j)
lemma QeR (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (∏ s : ActualPrimeSlot w,
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1) =
        if b then (w i).padding else (w i).tuple := by
  rw [Fintype.prod_sigma]
  rw [prod_eq_single i]
  · rw [Fintype.prod_sum_type]
    cases b
    · have hp := (Finset.prod_coe_sort (s := (w i).tuple.primeFactors)
        (f := fun p : ℕ => p)).trans (Nat.prod_primeFactors_of_squarefree ht)
      simpa [actualSlotKind, actualSlotPrime] using hp
    · have hp := (Finset.prod_coe_sort (s := (w i).padding.primeFactors)
        (f := fun p : ℕ => p)).trans (Nat.prod_primeFactors_of_squarefree hq)
      simpa [actualSlotKind, actualSlotPrime] using hp
  · intro j _ hji
    simp only [hji, false_and, ite_false, prod_const_one]
  · simp
lemma Qc2 (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (Qaq w).factor i b = if b then (w i).padding else (w i).tuple := by
  have he := (QaV w).symm.prod_comp
    (fun s : ActualPrimeSlot w =>
      if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1)
  calc
    _ = ∏ s : ActualPrimeSlot w,
        if s.1 = i ∧ actualSlotKind w s = b then actualSlotPrime w s else 1 := by
      unfold PrimeSlotData.factor PrimeSlotData.slots
      rw [prod_filter]
      refine Eq.trans ?_ he
      apply prod_congr rfl
      intro j _
      dsimp only [Qaq]
      congr 1
    _ = _ := QeR w i b ht hq
theorem QeJ (w : Fin R → SignedStep)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding) :
    (Qaq w).word = List.ofFn w := by
  unfold PrimeSlotData.word
  congr 1
  funext i
  rw [Qc2 w i false (ht i) (hq i),
    Qc2 w i true (ht i) (hq i)]
  cases he : w i
  simp [Qaq, he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace PrimeSlotData
variable {R N : ℕ}
lemma Qdc (a : PrimeSlotData R N) :
    Function.Injective (fun z : a.code.usedClasses => a.prime z.val) := by
  intro z t h
  obtain ⟨i, _, hi⟩ := mem_image.mp z.property
  obtain ⟨j, _, hj⟩ := mem_image.mp t.property
  apply Subtype.ext
  rw [← hi, ← hj]
  apply (a.Qdb i j).mpr
  have he : a.prime (a.code.2.1 i) = a.prime (a.code.2.1 j) := by
    simpa only [hi, hj] using h
  exact (a.Qb6 i).symm.trans (he.trans
    (a.Qb6 j))
lemma Qfo (a : PrimeSlotData R N) :
    (univ.image (fun z : a.code.usedClasses => a.prime z.val)) = univ.image a.prime := by
  ext p
  constructor
  · rintro hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨z.val, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a.code.classAt i, mem_univ _, a.Qb6 i⟩
lemma Qfm (a : PrimeSlotData R N)
    (hk : ∀ i j, a.prime i = a.prime j → a.isPadding i = a.isPadding j) :
    a.code.KindConsistent := by
  intro j
  exact hk _ _ (a.Qb6 j)
lemma Qfn (a : PrimeSlotData R N)
    (hi : ∀ i j, a.row i = a.row j → a.isPadding i = a.isPadding j →
      a.prime i = a.prime j → i = j) : a.code.RowInjective := by
  intro r b i hi' j hj' he
  have hir := (mem_filter.mp hi').2
  have hjr := (mem_filter.mp hj').2
  exact hi i j (hir.1.trans hjr.1.symm) (hir.2.trans hjr.2.symm)
    ((a.Qdb i j).mp he)
end PrimeSlotData
variable {R : ℕ}
lemma QeQ (w : Fin R → SignedStep) (s t : ActualPrimeSlot w)
    (hr : s.1 = t.1) (hk : actualSlotKind w s = actualSlotKind w t)
    (hp : actualSlotPrime w s = actualSlotPrime w t) : s = t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩ <;> cases hr
  · congr 2
    exact Subtype.ext hp
  · cases hk
  · cases hk
  · congr 2
    exact Subtype.ext hp
lemma QeS (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (s t : ActualPrimeSlot w) (hp : actualSlotPrime w s = actualSlotPrime w t) :
    actualSlotKind w s = actualSlotKind w t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩
  · rfl
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd i j)) p.property
      (by simpa only [hp] using q.property))
  · change p.val = q.val at hp
    exact False.elim ((disjoint_left.mp (hd j i)) q.property
      (by simpa only [← hp] using p.property))
  · rfl
theorem QeG (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (Qaq w).code.KindConsistent := by
  apply PrimeSlotData.Qfm
  intro i j hp
  exact QeS w hd _ _ hp
theorem QeH (w : Fin R → SignedStep) :
    (Qaq w).code.RowInjective := by
  apply PrimeSlotData.Qfn
  intro i j hr hk hp
  apply (QaV w).symm.injective
  exact QeQ w _ _ hr hk hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {R : ℕ}
lemma QeP (w : Fin R → SignedStep) (P : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = false) : actualSlotPrime w s ∈ P := by
  rcases s with ⟨i, p | p⟩
  · exact hP i p.property
  · cases hs
lemma QeO (w : Fin R → SignedStep) (Q : Finset ℕ)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = true) : actualSlotPrime w s ∈ Q := by
  rcases s with ⟨i, p | p⟩
  · cases hs
  · exact hQ i p.property
lemma QeI (w : Fin R → SignedStep) :
    univ.image (Qaq w).prime = univ.image (actualSlotPrime w) := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(QaV w).symm i, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨QaV w s, mem_univ _, ?_⟩
    change actualSlotPrime w ((QaV w).symm (QaV w s)) = _
    rw [Equiv.symm_apply_apply]
lemma QeL (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    Qao (List.ofFn w) = univ.image (actualSlotPrime w) := by
  ext p
  simp only [Qao, mem_biUnion, List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    rw [Nat.primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact mem_image.mpr ⟨⟨i, Sum.inr ⟨p, hp⟩⟩, mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨⟨i, Sum.inl ⟨p, hp⟩⟩, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨⟨i, p | p⟩, _, rfl⟩ := mem_image.mp hp
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inr p.property
    · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl p.property
theorem QeU (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    (∏ z : (Qaq w).code.usedClasses,
      ((Qaq w).prime z.val : ℝ)⁻¹) =
      ∏ p ∈ Qao (List.ofFn w), (p : ℝ)⁻¹ := by
  rw [QeL w ht hq, ← QeI]
  rw [← PrimeSlotData.Qfo, prod_image]
  exact fun z _ t _ h => (Qaq w).Qdc h
theorem QeT (w : Fin R → SignedStep) (P Q : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) :
    ∃ a : (Qaq w).code.tupleClasses → P,
      ∃ b : {z : (Qaq w).code.usedClasses //
        z ∉ (Qaq w).code.tupleClasses} → Q,
      joinCoordinates (Qaq w).code.tupleClasses
        (fun z => (a z).val) (fun z => (b z).val) =
          fun z => (Qaq w).prime z.val := by
  let c := (Qaq w).code
  have htuple (z : c.tupleClasses) : (Qaq w).prime z.val.val ∈ P := by
    apply QeP w P hP
      ((QaV w).symm z.val.val)
    exact (mem_filter.mp z.property).2
  have hpadding (z : {z : c.usedClasses // z ∉ c.tupleClasses}) :
      (Qaq w).prime z.val.val ∈ Q := by
    apply QeO w Q hQ
      ((QaV w).symm z.val.val)
    have hn : ¬c.2.2.2 z.val.val = false := by
      intro hz
      exact z.property (mem_filter.mpr ⟨mem_univ _, hz⟩)
    change c.2.2.2 z.val.val = true
    cases he : c.2.2.2 z.val.val <;> simp_all
  refine ⟨(fun z => ⟨_, htuple z⟩), (fun z => ⟨_, hpadding z⟩), ?_⟩
  funext z
  dsimp only [joinCoordinates]
  split_ifs <;> rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qap (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)
namespace Qap
variable {R T : ℕ} {P Q : Finset ℕ}
def decode (e : Qap R T P Q) : List SignedStep :=
  e.2.1.numericalWord (joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val))
noncomputable def weight (e : Qap R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
lemma weight_nonneg (e : Qap R T P Q) : 0 ≤ e.weight := by
  unfold weight
  exact prod_nonneg (fun _ _ => by positivity)
theorem covers (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    ∃ e : Qap R T P Q, e.decode = List.ofFn w ∧
      e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
      Function.Injective (fun z => (e.2.2.1 z).val) ∧
      e.weight = ∏ p ∈ Qao (List.ofFn w), (p : ℝ)⁻¹ := by
  obtain ⟨a, b, hab⟩ := QeT w P Q hP hQ
  let c := (Qaq w).code
  let e : Qap R T P Q :=
    ⟨⟨Fintype.card (ActualPrimeSlot w), by omega⟩, c, a, b⟩
  refine ⟨e, ?_, QeG w hd,
    QeH w, ?_, ?_⟩
  · change c.numericalWord (joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val)) = _
    rw [hab, CrudeWordCode.Qhq]
    exact QeJ w ht hq
  · have ha (z : c.tupleClasses) : (a z).val = (Qaq w).prime z.val.val := by
      have hz := congrFun hab z.val
      simpa only [QbP] using hz
    intro u v huv
    apply Subtype.ext
    apply (Qaq w).Qdc
    change (Qaq w).prime u.val.val = (Qaq w).prime v.val.val
    exact (ha u).symm.trans (huv.trans (ha v))
  · change (∏ z : c.usedClasses, ((joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val) z : ℕ) : ℝ)⁻¹) = _
    rw [hab]
    exact QeU w (fun i => (ht i).ne_zero) (fun i => (hq i).ne_zero)
end Qap
theorem QgJ {W C : Type*} [DecidableEq W] [Fintype C]
    (F : Finset W) (decode : C → W) (weight : W → ℝ) (cost : C → ℝ)
    (hcost : ∀ c, 0 ≤ cost c)
    (hcover : ∀ w ∈ F, ∃ c, decode c = w ∧ weight w ≤ cost c) :
    (∑ w ∈ F, weight w) ≤ ∑ c, cost c := by
  let choose (w : F) : C := Classical.choose (hcover w.val w.property)
  have hchoose (w : F) : decode (choose w) = w.val ∧ weight w.val ≤ cost (choose w) :=
    Classical.choose_spec (hcover w.val w.property)
  have hinj : Function.Injective choose := by
    intro u v h
    apply Subtype.ext
    exact (hchoose u).1.symm.trans ((congrArg decode h).trans (hchoose v).1)
  calc
    _ = ∑ w : F, weight w.val := (Finset.sum_coe_sort F weight).symm
    _ ≤ ∑ c, cost c := sum_le_sum_of_injOn choose
      (fun u _ v _ h => hinj h) (subset_univ _)
      (fun w _ => (hchoose w).2) (fun c _ _ => hcost c)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace Qap
variable {R T : ℕ} {P Q : Finset ℕ}
def Prohibited (e : Qap R T P Q) (h s J : ℕ)
    (supply : ℕ → ℕ → Prop) : Prop :=
  e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
  Function.Injective (fun z => (e.2.2.1 z).val) ∧
  QaN h s supply e.decode ∧
  (∀ a ∈ e.decode, Squarefree a.tuple) ∧
  (∀ a ∈ e.decode, a.tuple.primeFactors.card = J) ∧
  (∀ p j, TuplePrimeAt e.decode p j → ¬p ∣ h ∧ ∀ a ∈ e.decode, ¬p ∣ a.padding)
theorem QfC (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop)
    (hw : QaN h s supply (List.ofFn w))
    (hJ : ∀ i, (w i).tuple.primeFactors.card = J)
    (hsupport : ∀ p j, TuplePrimeAt (List.ofFn w) p j →
      ¬p ∣ h ∧ ∀ a ∈ List.ofFn w, ¬p ∣ a.padding) :
    ∃ e : Qap R T P Q, e.Prohibited h s J supply ∧
      e.decode = List.ofFn w ∧
      e.weight = ∏ p ∈ Qao (List.ofFn w), (p : ℝ)⁻¹ := by
  obtain ⟨e, he, hc, hi, hinj, hweight⟩ := covers w hT ht hq hP hQ hd
  refine ⟨e, ⟨hc, hi, hinj, ?_⟩, he, hweight⟩
  rw [he]
  refine ⟨hw, ?_, ?_, hsupport⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ht i
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hJ i
end Qap
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QgD (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      C * L ^ (1 / 10 : ℝ) * (Real.log L) ^ 2 ≤
        (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (179 / 200 : ℝ)) (by norm_num)).bound
      (show 0 < (1 / 2 : ℝ) / (C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hh
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hh
  have hs : C * (Real.log L) ^ 2 ≤ (1 / 2 : ℝ) * L ^ (179 / 200 : ℝ) := by
    calc
      _ ≤ (C + 1) * (Real.log L) ^ 2 := by nlinarith [sq_nonneg (Real.log L)]
      _ ≤ (C + 1) * (((1 / 2 : ℝ) / (C + 1)) * L ^ (179 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [show C + 1 ≠ 0 by linarith]
  have ht := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hLp.le (1 / 10 : ℝ))
  have he : L ^ (179 / 200 : ℝ) * L ^ (1 / 10 : ℝ) = L ^ (199 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  nlinarith
theorem Qgj (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : ℕ) (H B cost total : ℝ),
      (s : ℝ) ≤ L ^ (1 / 10 : ℝ) → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      1 ≤ B → B ≤ Real.exp L →
      cost ≤ Real.exp (C * s * (Real.log L) ^ 2) →
      total ≤ cost * (H⁻¹ + (1 + Real.log B) / H) →
      total ≤ Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    QgD (C + 2) (by positivity)] with L hL hlog hshort
  intro s H B cost total hs hH hB hBupper hcost htotal
  have hLp : 0 < L := by linarith
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hBp : 0 < B := by linarith
  have hlogB : Real.log B ≤ L := by
    have hh := Real.log_le_log hBp hBupper
    simpa only [Real.log_exp] using hh
  have hlogBpos : 0 ≤ Real.log B := Real.log_nonneg hB
  have hinv : H⁻¹ ≤ Real.exp (-L ^ (199 / 200 : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hH
  have hpoly : 2 + Real.log B ≤ Real.exp (2 * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hLp] using Real.exp_nat_mul (Real.log L) 2
    rw [he]
    nlinarith
  have hbase : H⁻¹ + (1 + Real.log B) / H ≤
      Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) := by
    calc
      _ = (2 + Real.log B) * H⁻¹ := by ring
      _ ≤ Real.exp (2 * Real.log L) * Real.exp (-L ^ (199 / 200 : ℝ)) :=
        mul_le_mul hpoly hinv (inv_nonneg.mpr hHp.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; rfl
  have hone : 1 ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hexp : C * s * (Real.log L) ^ 2 + 2 * Real.log L ≤
      (C + 2) * L ^ (1 / 10 : ℝ) * (Real.log L) ^ 2 := by
    have hterm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hC) (sq_nonneg (Real.log L))
    have hlog2 : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hone) (sq_nonneg (Real.log L))]
  calc
    total ≤ Real.exp (C * s * (Real.log L) ^ 2) *
        (H⁻¹ + (1 + Real.log B) / H) :=
      htotal.trans (mul_le_mul_of_nonneg_right hcost (by positivity))
    _ ≤ Real.exp (C * s * (Real.log L) ^ 2) *
        Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
    _ = Real.exp (C * s * (Real.log L) ^ 2 + 2 * Real.log L - L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
noncomputable def Qbb (c : CrudeWordCode R N R) (VP VQ : ℝ) : ℝ :=
  (Fintype.card c.tupleClasses ^ 2 * (R + 1) ^ 2 : ℕ) *
    VP ^ Fintype.card c.tupleClasses *
    VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}
lemma Qc7 (c : CrudeWordCode R N R) {VP VQ : ℝ}
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ) : 0 ≤ c.Qbb VP VQ := by
  unfold Qbb
  positivity
lemma Qjy (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} =
        Fintype.card c.usedClasses := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le (fun z => z ∈ c.tupleClasses))
lemma Qda (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ N := by
  rw [c.Qjy]
  simpa only [Fintype.card_fin] using
    (Fintype.card_subtype_le (fun z : Fin N => z ∈ c.usedClasses))
lemma class_mass_le (c : CrudeWordCode R N R) {VP VQ A : ℝ}
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ) (hPA : VP ≤ A) (hQA : VQ ≤ A)
    (hA : 1 ≤ A) :
    VP ^ Fintype.card c.tupleClasses *
      VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ A ^ N := by
  calc
    _ ≤ A ^ Fintype.card c.tupleClasses *
        A ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} :=
      mul_le_mul (pow_le_pow_left₀ hP hPA _) (pow_le_pow_left₀ hQ hQA _)
        (pow_nonneg hQ _) (pow_nonneg (zero_le_one.trans hA) _)
    _ = A ^ (Fintype.card c.tupleClasses +
        Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) := (pow_add _ _ _).symm
    _ ≤ A ^ N := pow_le_pow_right₀ hA c.Qda
end CrudeWordCode
noncomputable def badCatalogCost (s T : ℕ) (VP VQ : ℝ) : ℝ :=
  ∑ R : Fin (s + 1), ∑ N : Fin (T + 1),
    ∑ c : CrudeWordCode R.val N.val R.val, c.Qbb VP VQ
lemma Qjq (s : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hlog : 1 ≤ Real.log L) : Real.log L ≤ s * (Real.log L) ^ 2 := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (sq_nonneg (Real.log L))]
lemma Qed (s k : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hL : 0 < L) (hlog : 1 ≤ Real.log L) :
    L ^ k ≤ Real.exp ((k : ℝ) * s * (Real.log L) ^ 2) := by
  calc
    _ = Real.exp ((k : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (Qjq s L hs hlog)
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      nlinarith
lemma Qjp (R N s : ℕ) (L C : ℝ)
    (hlog : 1 ≤ Real.log L) (hR : R ≤ s)
    (hslots : (N : ℝ) ≤ C * s * Real.log L)
    (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hspoly : (s : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (CrudeWordCode R N R) : ℝ) ≤
      Real.exp ((1 + 5 * C) * s * (Real.log L) ^ 2) := by
  have hlog2 : Real.log 2 ≤ Real.log L := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < N + 1) hN
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have hr : (R : ℝ) ≤ s := by exact_mod_cast hR
    linarith
  have hlogR : Real.log ((R : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hRpoly
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h1 : (R : ℝ) * Real.log 2 ≤ s * Real.log L :=
    mul_le_mul (by exact_mod_cast hR) hlog2
      (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h3 := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h4 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h5 := mul_le_mul_of_nonneg_right hslots (show 0 ≤ Real.log L by linarith)
  have h6 : (s : ℝ) * Real.log L ≤ s * (Real.log L) ^ 2 := by
    have hh : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  apply (Qe6 R N R).trans
  apply Real.exp_le_exp.mpr
  nlinarith
lemma Qjo {R N s : ℕ} (c : CrudeWordCode R N R)
    (VP VQ L C : ℝ) (hs : 1 ≤ s) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hR : R ≤ s) (hslots : (N : ℝ) ≤ C * s * Real.log L)
    (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hspoly : (s : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ)
    (hPupper : VP ≤ L ^ (2 : ℕ)) (hQupper : VQ ≤ L ^ (2 : ℕ)) :
    c.Qbb VP VQ ≤
      Real.exp ((8 + 2 * C) * s * (Real.log L) ^ 2) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have htu : Fintype.card c.tupleClasses ≤ N := by
    have hh := c.Qda
    omega
  have ht : (Fintype.card c.tupleClasses : ℝ) ≤ L ^ (2 : ℕ) := by
    have hh : (Fintype.card c.tupleClasses : ℝ) ≤ N := by exact_mod_cast htu
    linarith
  have hr : (R : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    have hh : (R : ℝ) ≤ s := by exact_mod_cast hR
    linarith
  have hmeta : (Fintype.card c.tupleClasses ^ 2 * (R + 1) ^ 2 : ℕ) ≤
      Real.exp ((8 : ℝ) * s * (Real.log L) ^ 2) := by
    calc
      _ = (Fintype.card c.tupleClasses : ℝ) ^ 2 * ((R : ℝ) + 1) ^ 2 := by
        push_cast
        rfl
      _ ≤ (L ^ (2 : ℕ)) ^ 2 * (L ^ (2 : ℕ)) ^ 2 := by gcongr
      _ = L ^ (8 : ℕ) := by ring
      _ ≤ _ := Qed s 8 L hs hLp hlog
  have hmass : VP ^ Fintype.card c.tupleClasses *
      VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤
        Real.exp (2 * C * s * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ (2 : ℕ)) ^ N :=
        c.class_mass_le hP hQ hPupper hQupper (one_le_pow₀ hL)
      _ = Real.exp ((N : ℝ) * (2 * Real.log L)) := by
        rw [Real.exp_nat_mul]
        congr 1
        rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
          Real.exp_add, Real.exp_log hLp]
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right hslots
          (show 0 ≤ 2 * Real.log L by linarith)
        nlinarith
  calc
    c.Qbb VP VQ =
        (Fintype.card c.tupleClasses ^ 2 * (R + 1) ^ 2 : ℕ) *
          (VP ^ Fintype.card c.tupleClasses *
            VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) := by
      unfold CrudeWordCode.Qbb
      ring
    _ ≤ Real.exp ((8 : ℝ) * s * (Real.log L) ^ 2) *
        Real.exp (2 * C * s * (Real.log L) ^ 2) :=
      mul_le_mul hmeta hmass (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
lemma Qjn (R N s : ℕ) (VP VQ L C : ℝ)
    (hs : 1 ≤ s) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hR : R ≤ s) (hslots : (N : ℝ) ≤ C * s * Real.log L)
    (hN : (N : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hspoly : (s : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ)
    (hPupper : VP ≤ L ^ (2 : ℕ)) (hQupper : VQ ≤ L ^ (2 : ℕ)) :
    (∑ c : CrudeWordCode R N R, c.Qbb VP VQ) ≤
      Real.exp ((9 + 7 * C) * s * (Real.log L) ^ 2) := by
  calc
    _ ≤ ∑ _c : CrudeWordCode R N R,
        Real.exp ((8 + 2 * C) * s * (Real.log L) ^ 2) := by
      exact sum_le_sum (fun c _ => Qjo c VP VQ L C
        hs hL hlog hR hslots hN hspoly hP hQ hPupper hQupper)
    _ = (Fintype.card (CrudeWordCode R N R) : ℝ) *
        Real.exp ((8 + 2 * C) * s * (Real.log L) ^ 2) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ Real.exp ((1 + 5 * C) * s * (Real.log L) ^ 2) *
        Real.exp ((8 + 2 * C) * s * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_right
        (Qjp R N s L C hlog hR hslots hN hspoly)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
theorem QeY (s T : ℕ) (VP VQ L C : ℝ)
    (hs : 1 ≤ s) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * s * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hspoly : (s : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ)
    (hPupper : VP ≤ L ^ (2 : ℕ)) (hQupper : VQ ≤ L ^ (2 : ℕ)) :
    badCatalogCost s T VP VQ ≤
      Real.exp ((13 + 7 * C) * s * (Real.log L) ^ 2) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hfactor : ((s + 1) * (T + 1) : ℕ) ≤
      Real.exp ((4 : ℝ) * s * (Real.log L) ^ 2) := by
    calc
      _ = ((s : ℝ) + 1) * ((T : ℝ) + 1) := by push_cast; rfl
      _ ≤ L ^ (2 : ℕ) * L ^ (2 : ℕ) := by gcongr
      _ = L ^ (4 : ℕ) := by ring
      _ ≤ _ := Qed s 4 L hs hLp hlog
  calc
    badCatalogCost s T VP VQ ≤ ∑ _R : Fin (s + 1), ∑ _N : Fin (T + 1),
        Real.exp ((9 + 7 * C) * s * (Real.log L) ^ 2) := by
      apply sum_le_sum
      intro R _
      apply sum_le_sum
      intro N _
      apply Qjn R.val N.val s VP VQ L C hs hL hlog
        (Nat.le_of_lt_succ R.isLt) _ _ hspoly hP hQ hPupper hQupper
      · have hh : (N.val : ℝ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ N.isLt
        exact hh.trans hslots
      · have hh : (N.val : ℝ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ N.isLt
        linarith
    _ = (((s + 1) * (T + 1) : ℕ) : ℝ) *
        Real.exp ((9 + 7 * C) * s * (Real.log L) ^ 2) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ Real.exp ((4 : ℝ) * s * (Real.log L) ^ 2) *
        Real.exp ((9 + 7 * C) * s * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
open Filter
theorem Qgh (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (s T : ℕ) (VP VQ : ℝ),
      1 ≤ s → (s : ℝ) ≤ L ^ (1 / 10 : ℝ) →
      (T : ℝ) ≤ C * s * Real.log L →
      0 ≤ VP → 0 ≤ VQ → VP ≤ L ^ (2 : ℕ) → VQ ≤ L ^ (2 : ℕ) →
      badCatalogCost s T VP VQ ≤
        Real.exp ((13 + 7 * C) * s * (Real.log L) ^ 2) := by
  have hsmall := (isLittleO_log_rpow_atTop
    (show 0 < (9 / 10 : ℝ) by norm_num)).bound
      (show 0 < 1 / (C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), hsmall] with L hL hlog hh
  intro s T VP VQ hs hsupper hslots hP hQ hPupper hQupper
  have hLp : 0 < L := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log L by linarith),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hh
  have hClog : C * Real.log L ≤ L ^ (9 / 10 : ℝ) := by
    calc
      _ ≤ (C + 1) * Real.log L := by nlinarith
      _ ≤ (C + 1) * ((1 / (C + 1)) * L ^ (9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [show C + 1 ≠ 0 by linarith]
  have hsL : (s : ℝ) ≤ L := by
    apply hsupper.trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ L by linarith)
        (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hTL : (T : ℝ) ≤ L := by
    calc
      _ ≤ (s : ℝ) * (C * Real.log L) := by nlinarith [hslots]
      _ ≤ L ^ (1 / 10 : ℝ) * L ^ (9 / 10 : ℝ) :=
        mul_le_mul hsupper hClog (by positivity) (by positivity)
      _ = L := by rw [← Real.rpow_add hLp]; norm_num
  exact QeY s T VP VQ L C hs (by linarith) hlog hslots
    (by nlinarith) (by nlinarith) hP hQ hPupper hQupper
theorem Qgi (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (s T : ℕ) (VP VQ H B total : ℝ),
      1 ≤ s → (s : ℝ) ≤ L ^ (1 / 10 : ℝ) →
      (T : ℝ) ≤ C * s * Real.log L →
      0 ≤ VP → 0 ≤ VQ → VP ≤ L ^ (2 : ℕ) → VQ ≤ L ^ (2 : ℕ) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → 1 ≤ B → B ≤ Real.exp L →
      total ≤ badCatalogCost s T VP VQ * (H⁻¹ + (1 + Real.log B) / H) →
      total ≤ Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  filter_upwards [Qgh C hC,
    Qgj (13 + 7 * C) (by positivity)] with L hcost hdecay
  intro s T VP VQ H B total hs hsupper hslots hP hQ hPupper hQupper hH hB hBupper htotal
  exact hdecay s H B (badCatalogCost s T VP VQ) total hsupper hH hB hBupper
    (hcost s T VP VQ hs hsupper hslots hP hQ hPupper hQupper) htotal
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qgc (R T h s J : ℕ) (P Q : Finset ℕ)
    (supply : ℕ → ℕ → Prop)
    (hP : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ e : Qap R T P Q,
      if e.Prohibited h s J supply then e.weight else 0) ≤
      (∑ n : Fin (T + 1), ∑ c : CrudeWordCode R n.val R,
        c.Qbb (Qaa P) (Qaa Q)) *
          ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  rw [Fintype.sum_sigma]
  rw [sum_mul]
  apply sum_le_sum
  intro n _
  rw [Fintype.sum_sigma]
  rw [sum_mul]
  apply sum_le_sum
  intro c _
  rw [Fintype.sum_prod_type]
  by_cases hc : c.KindConsistent
  · by_cases hi : c.RowInjective
    · rw [sum_comm]
      let E (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) : Prop :=
        Qap.Prohibited ⟨n, c, a, b⟩ h s J supply
      have hE : ∀ a b, E a b →
          let w := c.numericalWord (joinCoordinates c.tupleClasses
            (fun z => (a z).val) (fun z => (b z).val))
          Function.Injective (fun z => (a z).val) ∧
          QaN h s supply w ∧
          (∀ t ∈ w, Squarefree t.tuple) ∧
          (∀ t ∈ w, t.tuple.primeFactors.card = J) ∧
          (∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ t ∈ w, ¬p ∣ t.padding) := by
        intro a b he
        exact he.2.2
      have hb := c.prohibited_fiber_reciprocal_bound hc hi P Q E hE
        hP hVP H B hH hB hlo hhi
      have heq : (∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
          ∑ a : c.tupleClasses → P,
            if Qap.Prohibited ⟨n, c, a, b⟩ h s J supply
              then Qap.weight ⟨n, c, a, b⟩ else 0) =
          ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
            ∑ a : c.tupleClasses → P, if E a b then
              (∏ i, ((a i).val : ℝ)⁻¹) * ∏ j, ((b j).val : ℝ)⁻¹ else 0 := by
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro a _
        dsimp only [E, Qap.weight]
        rw [QiT]
      rw [heq]
      exact hb
    · have he (a : c.tupleClasses → P)
          (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
          ¬Qap.Prohibited ⟨n, c, a, b⟩ h s J supply := fun he => hi he.2.1
      simp only [he, ite_false, sum_const_zero]
      exact mul_nonneg (c.Qc7
        (by unfold Qaa; positivity) (by unfold Qaa; positivity))
        (by positivity)
  · have he (a : c.tupleClasses → P)
        (b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q) :
        ¬Qap.Prohibited ⟨n, c, a, b⟩ h s J supply := fun he => hc he.1
    simp only [he, ite_false, sum_const_zero]
    exact mul_nonneg (c.Qc7
      (by unfold Qaa; positivity) (by unfold Qaa; positivity))
      (by positivity)
theorem Qe2 (T h s J : ℕ) (P Q : Finset ℕ)
    (supply : ℕ → ℕ → Prop)
    (hP : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ R : Fin (s + 1), ∑ e : Qap R.val T P Q,
      if e.Prohibited h s J supply then e.weight else 0) ≤
      badCatalogCost s T (Qaa P) (Qaa Q) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  unfold badCatalogCost
  rw [sum_mul]
  exact sum_le_sum (fun R _ => Qgc R.val T h s J P Q supply
    hP hVP H B hH hB hlo hhi)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QfQ {pairs : Finset (ℕ × ℕ)} :
    Function.Injective (decodeStep (pairs := pairs)) := by
  intro a b h
  apply Prod.ext
  · exact congrArg SignedStep.forward h
  · apply Subtype.ext
    exact Prod.ext (congrArg SignedStep.tuple h) (congrArg SignedStep.padding h)
lemma QfP {pairs : Finset (ℕ × ℕ)} {s : ℕ} :
    Function.Injective (decodeStepWord (pairs := pairs) (s := s)) := by
  rintro ⟨m, a⟩ ⟨n, b⟩ h
  have hm : m = n := by
    apply Fin.ext
    simpa only [Qdk] using congrArg List.length h
  subst n
  have hab : a = b := by
    funext i
    apply QfQ
    exact congrFun (List.ofFn_injective h) i
  cases hab
  rfl
lemma Qix (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :
    Function.Injective (fun c : Qal pairs h s => decodeStepWord c.val) := by
  intro a b hab
  exact Subtype.ext (QfP hab)
theorem Qiy (pairs : Finset (ℕ × ℕ)) (P Q : Finset ℕ)
    (h s J M : ℕ)
    (ht : ∀ dq ∈ pairs, Squarefree dq.1) (hq : ∀ dq ∈ pairs, Squarefree dq.2)
    (hJ : ∀ dq ∈ pairs, dq.1.primeFactors.card = J)
    (hM : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M)
    (hP : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P)
    (hQ : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q)
    (hd : Disjoint P Q) (hh : ∀ p ∈ P, ¬p ∣ h)
    (c : Qal pairs h s) :
    ∃ e : Qap c.val.1.val (s * (J + M)) P Q,
      e.Prohibited h s J (fun d q => (d, q) ∈ pairs) ∧
      e.decode = decodeStepWord c.val ∧
      e.weight = ∏ p ∈ Qao (decodeStepWord c.val), (p : ℝ)⁻¹ := by
  let w : Fin c.val.1.val → SignedStep := fun i => decodeStep (c.val.2 i)
  have hw (i : Fin c.val.1.val) : ((w i).tuple, (w i).padding) ∈ pairs :=
    (c.val.2 i).2.property
  have hpairs (a : SignedStep) (ha : a ∈ List.ofFn w) : (a.tuple, a.padding) ∈ pairs := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hw i
  have hT : Fintype.card (ActualPrimeSlot w) ≤ s * (J + M) := by
    apply (QeK w J M (fun i => (hJ _ (hw i)).le)
      (fun i => hM _ (hw i))).trans
    exact Nat.mul_le_mul_right (J + M) (Nat.le_of_lt_succ c.val.1.isLt)
  apply Qap.QfC w hT
    (fun i => ht _ (hw i)) (fun i => hq _ (hw i))
    (fun i => hP _ (hw i)) (fun i => hQ _ (hw i))
    (fun i j => hd.mono (hP _ (hw i)) (hQ _ (hw j))) h s J _ c.property.1
    (fun i => hJ _ (hw i))
  intro p j hp
  obtain ⟨hpprime, a, ha, hpa⟩ := hp
  have hapairs := hpairs a (List.mem_of_getElem? ha)
  have hpP : p ∈ P := hP _ hapairs (hpprime.mem_primeFactors hpa (ht _ hapairs).ne_zero)
  refine ⟨hh p hpP, ?_⟩
  intro b hb hpb
  have hbpairs := hpairs b hb
  have hpQ : p ∈ Q := hQ _ hbpairs (hpprime.mem_primeFactors hpb (hq _ hbpairs).ne_zero)
  exact disjoint_left.mp hd hpP hpQ
theorem QiA
    (pairs : Finset (ℕ × ℕ)) (P Q : Finset ℕ) (h s J M : ℕ)
    (ht : ∀ dq ∈ pairs, Squarefree dq.1) (hq : ∀ dq ∈ pairs, Squarefree dq.2)
    (hJ : ∀ dq ∈ pairs, dq.1.primeFactors.card = J)
    (hM : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M)
    (hP : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P)
    (hQ : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q)
    (hd : Disjoint P Q) (hh : ∀ p ∈ P, ¬p ∣ h) :
    (∑ c : Qal pairs h s,
      ∏ p ∈ Qao (decodeStepWord c.val), (p : ℝ)⁻¹) ≤
      ∑ R : Fin (s + 1), ∑ e : Qap R.val (s * (J + M)) P Q,
        if e.Prohibited h s J (fun d q => (d, q) ∈ pairs) then e.weight else 0 := by
  let F := (univ : Finset (Qal pairs h s)).image (fun c => decodeStepWord c.val)
  let C := (R : Fin (s + 1)) × Qap R.val (s * (J + M)) P Q
  let decode : C → List SignedStep := fun e => e.2.decode
  let weight (w : List SignedStep) : ℝ := ∏ p ∈ Qao w, (p : ℝ)⁻¹
  let cost (e : C) : ℝ :=
    if e.2.Prohibited h s J (fun d q => (d, q) ∈ pairs) then e.2.weight else 0
  have hsum : (∑ c : Qal pairs h s, weight (decodeStepWord c.val)) =
      ∑ w ∈ F, weight w := by
    symm
    exact sum_image (fun a _ b _ hab => Qix pairs h s hab)
  have hcost (e : C) : 0 ≤ cost e := by
    dsimp only [cost]
    split_ifs
    · exact e.2.weight_nonneg
    · exact le_rfl
  have hcover (w : List SignedStep) (hw : w ∈ F) :
      ∃ e : C, decode e = w ∧ weight w ≤ cost e := by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hw
    obtain ⟨e, he, hdecode, hweight⟩ :=
      Qiy pairs P Q h s J M ht hq hJ hM hP hQ hd hh c
    refine ⟨⟨c.val.1, e⟩, hdecode, ?_⟩
    dsimp only [cost, weight]
    rw [if_pos he, hweight]
  rw [hsum]
  exact (QgJ F decode weight cost hcost hcover).trans_eq
    (Fintype.sum_sigma cost)
theorem Qiz
    (pairs : Finset (ℕ × ℕ)) (P Q : Finset ℕ) (h s J M : ℕ)
    (ht : ∀ dq ∈ pairs, Squarefree dq.1) (hq : ∀ dq ∈ pairs, Squarefree dq.2)
    (hJ : ∀ dq ∈ pairs, dq.1.primeFactors.card = J)
    (hM : ∀ dq ∈ pairs, dq.2.primeFactors.card ≤ M)
    (hP : ∀ dq ∈ pairs, dq.1.primeFactors ⊆ P)
    (hQ : ∀ dq ∈ pairs, dq.2.primeFactors ⊆ Q)
    (hd : Disjoint P Q) (hh : ∀ p ∈ P, ¬p ∣ h)
    (hprime : ∀ p ∈ P, p.Prime) (hVP : 1 ≤ Qaa P)
    (H B : ℕ) (hH : 0 < H) (hB : 1 ≤ B)
    (hlo : ∀ p ∈ P, H ≤ p) (hhi : ∀ p ∈ P, p ≤ B) :
    (∑ c : Qal pairs h s,
      ∏ p ∈ Qao (decodeStepWord c.val), (p : ℝ)⁻¹) ≤
      badCatalogCost s (s * (J + M)) (Qaa P) (Qaa Q) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) :=
  (QiA pairs P Q h s J M
    ht hq hJ hM hP hQ hd hh).trans
    (Qe2 (s * (J + M)) h s J P Q
      (fun d q => (d, q) ∈ pairs) hprime hVP H B hH hB hlo hhi)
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
lemma Qel (dq : ℕ × ℕ) (hdq : dq ∈ F.pairs) : Squarefree (dq.2 * dq.1) := by
  apply (Nat.squarefree_mul ?_).mpr
  · exact ⟨F.padding_squarefree _ hdq, F.tuple_squarefree _ hdq⟩
  · apply (Nat.disjoint_primeFactors (F.padding_squarefree _ hdq).ne_zero
      (F.tuple_squarefree _ hdq).ne_zero).mp
    exact F.disjoint.symm.mono (F.padding_pool _ hdq) (F.tuple_pool _ hdq)
lemma support_subset (s : ℕ) (c : Qal F.pairs h s) :
    Qao (decodeStepWord c.val) ⊆ F.P ∪ F.Q := by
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
  FiniteLaw.independent (fun p => Qah B p.val (F.prime p).pos (hB _ p.property))
def deletedEvent (s B : ℕ) (x : ↥(F.P ∪ F.Q) → Fin B) : Prop :=
  ∃ c : Qal F.pairs h s,
    Qba (fun p : ↥(F.P ∪ F.Q) => p.val) h (decodeStepWord c.val)
      (fun p => ((x p).val : ZMod p.val))
lemma Qcz (s B : ℕ) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    F.deletedEvent s B x ↔ ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs) n := by
  apply QiM (fun p : ↥(F.P ∪ F.Q) => p.val) F.pairs h s _ n hn
    F.Qel
  intro c q hq
  exact ⟨⟨q, F.support_subset s c hq⟩, rfl⟩
theorem QcN (s B H : ℕ)
    (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B)
    (hVP : 1 ≤ Qaa F.P) (hH : 0 < H) (hBone : 1 ≤ B)
    (hlo : ∀ p ∈ F.P, H ≤ p) :
    (F.residueLaw B hB).probability (F.deletedEvent s B) ≤
      badCatalogCost s (s * (J + M)) (Qaa F.P) (Qaa F.Q) *
        ((H : ℝ)⁻¹ + (1 + Real.log B) / H) := by
  have hc : ∀ c : Qal F.pairs h s,
      ∀ q ∈ Qao (decodeStepWord c.val),
      ∃ p : ↥(F.P ∪ F.Q), p.val = q := by
    intro c q hq
    exact ⟨⟨q, F.support_subset s c hq⟩, rfl⟩
  exact (QiN B (fun p : ↥(F.P ∪ F.Q) => p.val)
    Subtype.val_injective (fun p => (F.prime p).pos) (fun p => hB _ p.property)
    F.pairs h s hc).trans
      (Qiz F.pairs F.P F.Q h s J M
        F.tuple_squarefree F.padding_squarefree F.tuple_card F.padding_card
        F.tuple_pool F.padding_pool F.disjoint F.excluded F.primeP hVP
        H B hH hBone hlo (fun p hp => hB p (mem_union_left _ hp)))
end Qab
open Filter
theorem Qgs (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h s J M B H : ℕ) (F : Qab h J M)
      (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B),
      1 ≤ s → (s : ℝ) ≤ L ^ (1 / 10 : ℝ) →
      ((s * (J + M) : ℕ) : ℝ) ≤ C * s * Real.log L →
      1 ≤ Qaa F.P →
      Qaa F.P ≤ L ^ (2 : ℕ) → Qaa F.Q ≤ L ^ (2 : ℕ) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → 1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ F.P, H ≤ p) →
      (F.residueLaw B hB).probability (F.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  filter_upwards [Qgi C hC] with L hdecay
  intro h s J M B H F hB hs hsupper hslots hVP hPupper hQupper hH hBone hBupper hlo
  have hHpos : 0 < H := by
    exact_mod_cast (Real.exp_pos _).trans_le hH
  exact hdecay s (s * (J + M)) (Qaa F.P) (Qaa F.Q)
    H B ((F.residueLaw B hB).probability (F.deletedEvent s B)) hs hsupper hslots
    (by unfold Qaa; positivity) (by unfold Qaa; positivity)
    hPupper hQupper hH (by exact_mod_cast hBone) hBupper
    (F.QcN s B H hB hVP hHpos hBone hlo)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaf (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) : Finset ℕ := QaJ E A W j.val
noncomputable def QaD (E : Finset ℕ) (A W : ℝ) (J : ℕ) : Finset ℕ :=
  primeTuplePool (Qaf E A W J)
lemma Qbx (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) (p : ℕ) (hp : p ∈ Qaf E A W J j) : p.Prime :=
  (Qby hp).1
lemma Qbo (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (j l : Fin J) (hne : l ≠ j) :
    Disjoint (Qaf E A W J j) (Qaf E A W J l) :=
  Qfe E A W hA hW
    (fun he => hne (Fin.ext he.symm))
lemma Qe9 (E : Finset ℕ) (A W L : ℝ) (J : ℕ) :
    Disjoint (QaD E A W J) (Qan E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨j, hj⟩ := QbD.mp hp
  exact (disjoint_left.mp (Qfg E A W L j.val)) hj hq
noncomputable def Qbv (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) : Qab h J M where
  P := QaD E A W J
  Q := Qan E L
  pairs := QbT (Qaf E A W J) (Qan E L) M eligible
  primeP p hp := Qil (Qbx E A W J) hp
  primeQ _ hp := QcE hp
  disjoint := Qe9 E A W L J
  excluded p hp := by
    obtain ⟨j, hj⟩ := QbD.mp hp
    intro hph
    have hs := Qby hj
    exact hs.2.2.1 (hE p hs.1 hph)
  tuple_squarefree dq hdq :=
    (Qci _ (Qbx E A W J)
      (Qbo E A W J hA hW) (Qbs.mp hdq).1).1
  padding_squarefree dq hdq :=
    Qea _ (fun _ hp => QcE hp)
      (Qbs.mp hdq).2.1
  tuple_card dq hdq :=
    (Qci _ (Qbx E A W J)
      (Qbo E A W J hA hW) (Qbs.mp hdq).1).2.1
  padding_card dq hdq := (Qbs.mp hdq).2.2.1
  tuple_pool dq hdq :=
    (Qci _ (Qbx E A W J)
      (Qbo E A W J hA hW) (Qbs.mp hdq).1).2.2
  padding_pool dq hdq :=
    Qb1 _ (fun _ hp => QcE hp)
      (Qbs.mp hdq).2.1
lemma Qc3 (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ) :
    (d, q) ∈ (Qbv h J M E A W L eligible hA hW hE).pairs ↔
      d ∈ Qau (Qaf E A W J) ∧
        q ∈ Qak (Qan E L) ∧
          q.primeFactors.card ≤ M ∧ eligible d q := Qbs
lemma Qc8 (E : Finset ℕ) (A W : ℝ) (J : ℕ) (j : Fin J) :
    Qaf E A W J j ⊆ QaD E A W J := by
  intro p hp
  exact QbD.mpr ⟨j, hp⟩
lemma Qc9 (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : Qar A W J ≤ L)
    {p : ℕ} (hp : p ∈ QaD E A W J) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  obtain ⟨j, hj⟩ := QbD.mp hp
  exact Qfd hA hW j.isLt hL hj
lemma Qhw (E : Finset ℕ) (L : ℝ) {p : ℕ}
    (hp : p ∈ Qan E L) : (p : ℝ) ≤ Real.exp L :=
  Qhn (Real.exp_pos _).le (Finset.mem_sdiff.mp hp).1
lemma QeN (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hL : Qar A W J ≤ L)
    {p : ℕ}
    (hp : p ∈ (Qbv h J M E A W L eligible hA hW hE).P ∪
      (Qbv h J M E A W L eligible hA hW hE).Q) :
    p ≤ ⌊Real.exp L⌋₊ := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  rcases mem_union.mp hp with hp | hp
  · exact (Qc9 E A W L J hA hW hL hp).2
  · exact Qhw E L hp
lemma Qfa (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : Qar A W J ≤ L)
    {p : ℕ} (hp : p ∈ QaD E A W J) : ⌈Real.exp A⌉₊ ≤ p :=
  Nat.ceil_le.mpr (Qc9 E A W L J hA hW hL hp).1.le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qfb (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Qaa (QaD E A W J) =
      ∑ j : Fin J, Qaa (Qaf E A W J j) :=
  Qik _ (Qbo E A W J hA hW)
lemma Qfc (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hmass : ∀ j : Fin J,
      W ≤ Qaa (Qaf E A W J j) ∧
        Qaa (Qaf E A W J j) ≤ 2 * W) :
    (J : ℝ) * W ≤ Qaa (QaD E A W J) ∧
      Qaa (QaD E A W J) ≤ J * (2 * W) := by
  rw [Qfb E A W J hA hW]
  constructor
  · calc
      _ = ∑ _j : Fin J, W := by simp
      _ ≤ _ := sum_le_sum (fun j _ => (hmass j).1)
  · calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => (hmass j).2)
      _ = _ := by simp
lemma QcK (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    (Qad W L : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qad W L : ℝ) ≤
      ((1 / 200 : ℝ) * Real.log L) / (6 * W) := Nat.floor_le (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
theorem Qae.Qdr (hP : Qae)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      Qaa (Qan E L) ≤ Real.log L := by
  obtain ⟨C, hC, hm⟩ := hP.QhG E
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp (4 * C))]
      with L hL hLC
  have hlog : 4 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  rw [Qbt]
  linarith [hm L hL]
theorem Qae.Qdp (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := Qad W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ Qaa (Qaf E A W J j) ∧
        Qaa (Qaf E A W J j) ≤ 2 * W ∧
        Qaa (Qaf E A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ Qaa (QaD E A W J) ∧
      Qaa (QaD E A W J) ≤ Real.log L / 600 ∧
      Qaa (QaD E A W J) ≤ L ^ (2 : ℕ) ∧
      Qaa (Qan E L) ≤ L ^ (2 : ℕ) := by
  filter_upwards [hP.Qdq E W hW,
    hP.Qdr E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  let J := Qad W L
  let A := L ^ (199 / 200 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := Real.rpow_nonneg hLp.le _
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hmass (j : Fin J) :
      W ≤ Qaa (Qaf E A W J j) ∧
        Qaa (Qaf E A W J j) ≤ 2 * W := by
    simpa only [Qbt, Qaf, A] using (hs.2.2 j.val).2
  have hp := Qfc E A W J hA hWp.le hmass
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hs.1
  have hpoolone : 1 ≤ Qaa (QaD E A W J) := by
    have hprod : 1 ≤ (J : ℝ) * W := hW.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hWp.le)
    exact hprod.trans hp.1
  have hpoollog : Qaa (QaD E A W J) ≤ Real.log L / 600 := by
    have hb := QcK W L hWp hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hb
    nlinarith [hp.2]
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hLsq : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hpoolpoly : Qaa (QaD E A W J) ≤ L ^ (2 : ℕ) := by
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
    exact hpoollog.trans ((by linarith : Real.log L / 600 ≤ Real.log L).trans
      (hlog.trans hLsq))
  refine ⟨hs.1, ?_, hpoolone, hpoollog, hpoolpoly, hq.trans (hlog.trans hLsq)⟩
  intro j
  refine ⟨hW.trans (hmass j).1, (hmass j).2, ?_⟩
  exact (QhX (Qc8 E A W J j)).trans hpoolpoly
end TPC
end OAI
namespace OAI
namespace TPC
def Qcq {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep) (value : ι → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.length) ∧
    Function.Injective value ∧ (∀ j, (value j).Prime) ∧
    (∀ i, MinimalWord (QaN h s supply) (word i)) ∧
    (∀ i t, t ∈ word i → Squarefree t.tuple) ∧
    (∀ i t, t ∈ word i → t.tuple.primeFactors.card = J) ∧
    (∀ i p j, TuplePrimeAt (word i) p j → ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding) ∧
    (∀ i, value (mark i) ∈ Qcp (word i)) ∧
    (∀ i j, j ≠ i → value (mark i) ∉ Qcp (word j)) ∧
    (∀ i v, TuplePrimeAt main (value (mark i)) v → v = position i) ∧
    ∃ x : ℤ, ∀ i, PositiveWord h
      (x + Qag h (main.take (attachment i))) (word i)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
theorem Qcq.relabel {n : ℕ} {ι κ : Type*}
    {main : List SignedStep} {word : Fin n → List SignedStep}
    {p : ι → ℕ} {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    (he : Qcq main word p h s J supply)
    (q : κ → ℕ) (hq : Function.Injective q) (hprime : ∀ j, (q j).Prime)
    (hcover : ∀ i r, r ∈ Qcp (word i) → ∃ j, q j = r) :
    Qcq main word q h s J supply := by
  obtain ⟨mark, attachment, position, horder, hbound, _hp, _hprime,
    hminimal, hsq, hcard, hsupport, hmark, hprivate, hmain, origin, hpositive⟩ := he
  have hex (i : Fin n) : ∃ j, q j = p (mark i) := hcover i _ (hmark i)
  choose mark' hmark' using hex
  refine ⟨mark', attachment, position, horder, hbound, hq, hprime,
    hminimal, hsq, hcard, hsupport, ?_, ?_, ?_, origin, hpositive⟩
  · intro i
    rw [hmark' i]
    exact hmark i
  · intro i j hji
    rw [hmark' i]
    exact hprivate i j hji
  · intro i v hv
    rw [hmark' i] at hv
    exact hmain i v hv
end TPC
end OAI
namespace OAI
namespace TPC.Qab
open Finset
open scoped Classical
theorem Qdv {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    ∃ n : ℤ, ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  apply Qds (fun p : ↥(data.P ∪ data.Q) => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.prime p) (data.prime q)).mpr
    (fun he => hpq (Subtype.ext he))
noncomputable def residueOrigin {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℤ :=
  (data.Qdv x).choose
lemma QbG {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :
    (data.residueOrigin x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.Qdv x).choose_spec p
lemma Qi2 {h J M B : ℕ} (data : Qab h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) (offset : ℤ) :
    (p.val : ℤ) ∣ data.residueOrigin x + offset ↔
      (p.val : ℤ) ∣ (x p).val + offset := by
  exact (QbH _ _ _ (data.QbG x p)).trans
    (QbH ((x p).val : ZMod p.val) ((x p).val : ℤ) offset
      (by simp)).symm
end TPC.Qab
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qju (Qp : Finset ℕ) (q : ℕ) (hq : Squarefree q)
    (hpool : q.primeFactors ⊆ Qp) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    (q : ℤ) ∣ n ↔ (q : ℤ) ∣ m := by
  rw [QcQ q hq n, QcQ q hq m]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    hnm p (hpool hp)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa4 (Q : Finset ℕ) (n : ℤ) : ℕ :=
  (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
noncomputable def QaP (Q : Finset ℕ) (n : ℤ) : ℝ :=
  (5 : ℝ) ^ Qa4 Q n
noncomputable def QaC (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card
lemma QeA (q : ℕ) : 0 ≤ QaC q := by
  unfold QaC
  positivity
lemma Qc0 (Q : Finset ℕ) (n : ℤ) : 1 ≤ QaP Q n :=
  one_le_pow₀ (by norm_num)
lemma QeB (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    Qa4 Q n = Qa4 Q m := by
  unfold Qa4
  congr 1
  ext p
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]
lemma QeF (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    QaP Q n = QaP Q m := by
  unfold QaP
  rw [QeB Q n m hnm]
lemma QcZ (Q : Finset ℕ) (n : ℤ) :
    Qa4 Q n =
      (QaE Q (fun p => decide ((p.val : ℤ) ∣ n))).card := by
  rw [Qcc]
  rfl
lemma QeD (Q : Finset ℕ) (n : ℤ) :
    QaP Q n = QaM Q (fun p => decide ((p.val : ℤ) ∣ n)) := by
  rw [QdT, ← Qcb,
    ← QcZ]
  rfl
lemma QeC (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (n : ℤ) :
    QaP Q n = ∑ q ∈ Qak Q,
      if (q : ℤ) ∣ n then QaC q else 0 := by
  simpa only [QaP, Qa4, QaC] using
    (QhE Q hQ n).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qez (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    (fun p : Q => decide ((p.val : ℤ) ∣ n)) = Qbf Q B site z := by
  funext p
  have hd : (p.val : ℤ) ∣ n ↔ (p.val : ℤ) ∣ ((z p).val : ℤ) + site := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_natCast, hn p]
  simp only [Qbf, hd]
lemma QeE (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    QaP Q n = QaM Q (Qbf Q B site z) := by
  rw [QeD, Qez Q B site z n hn]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma QdE {ι κ A : Type*} [Fintype ι] [Fintype κ]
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
lemma QgU {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype A]
    (μ : ι → FiniteLaw A) (S : Finset ι) (f : (S → A) → ℝ) :
    (independent μ).average (fun x => f (fun i : S => x i)) =
      (independent (fun i : S => μ i)).average f := by
  rw [QgV μ S]
  simp only [QbP, average_const]
lemma QdB {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A]
    (e : κ → ι) (he : Function.Injective e) (μ : ι → FiniteLaw A)
    (f : (κ → A) → ℝ) :
    (independent μ).average (fun x => f (fun k => x (e k))) =
      (independent (fun k => μ (e k))).average f := by
  let S : Finset ι := univ.image e
  let E : κ ≃ S := Equiv.ofBijective
    (fun k => ⟨e k, mem_image.mpr ⟨k, mem_univ _, rfl⟩⟩) (by
      constructor
      · intro x y hxy
        exact he (congrArg Subtype.val hxy)
      · intro y
        obtain ⟨k, _, hk⟩ := mem_image.mp y.property
        exact ⟨k, Subtype.ext hk⟩)
  calc
    _ = (independent (fun i : S => μ i)).average
        (fun x => f (fun k => x (E k))) :=
      QgU μ S (fun x => f (fun k => x (E k)))
    _ = _ := by
      rw [QdE E]
      simp only [E.symm_apply_apply]
      rfl
end FiniteLaw
namespace Qab
variable {h J M B : ℕ} (data : Qab h J M)
def QdR (p : data.Q) : ↥(data.P ∪ data.Q) :=
  ⟨p.val, mem_union_right _ p.property⟩
def QcF (x : ↥(data.P ∪ data.Q) → Fin B) : data.Q → Fin B :=
  fun p => x (data.QdR p)
noncomputable def QbS (B : ℕ)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) : FiniteLaw (data.Q → Fin B) :=
  FiniteLaw.independent (fun p : data.Q =>
    Qah B p.val (data.primeQ _ p.property).pos
      (hB _ (mem_union_right _ p.property)))
lemma Qdu (x : data.Q → Fin B) :
    ∃ n : ℤ, ∀ p : data.Q, (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : data.Q) : NeZero p.val := ⟨(data.primeQ _ p.property).ne_zero⟩
  apply Qds (fun p : data.Q => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.primeQ _ p.property) (data.primeQ _ q.property)).mpr
    (fun he => hpq (Subtype.ext he))
noncomputable def Qbg (x : data.Q → Fin B) : ℤ :=
  (data.Qdu x).choose
lemma QdS (x : data.Q → Fin B) (p : data.Q) :
    (data.Qbg x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.Qdu x).choose_spec p
end Qab
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qaj (S : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ S, ((if (p : ℤ) ∣ n then 1 else 0) + 1 / (p : ℝ))
lemma QdY (S : Finset ℕ) (n : ℤ) :
    0 ≤ Qaj S n := by
  apply prod_nonneg
  intro p _
  split_ifs <;> positivity
lemma Qc1 (P : Finset ℕ) (n : ℤ) :
    (Qa4 P n : ℝ) =
      booleanCount (fun p : P => decide ((p.val : ℤ) ∣ n)) := by
  rw [QcZ, Qcb, Qe0]
  rfl
namespace Qab
variable {h J M B : ℕ} (data : Qab h J M)
end Qab
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma QgW {ι κ A : Type*}
    [Fintype ι] [Fintype κ] [Fintype A] [DecidableEq ι] [DecidableEq κ]
    (μ : ι → FiniteLaw A) (ν : κ → FiniteLaw A)
    (f : (ι → A) → ℝ) (g : (κ → A) → ℝ) :
    (independent (Sum.elim μ ν)).average
      (fun x => f (fun i => x (Sum.inl i)) * g (fun k => x (Sum.inr k))) =
      (independent μ).average f * (independent ν).average g := by
  let e := Equiv.sumArrowEquivProdArrow ι κ A
  calc
    _ = ∑ xy : (ι → A) × (κ → A),
        (independent (Sum.elim μ ν)).weight (Sum.elim xy.1 xy.2) * (f xy.1 * g xy.2) :=
      (e.symm.sum_comp (fun x => (independent (Sum.elim μ ν)).weight x *
        (f (fun i => x (Sum.inl i)) * g (fun k => x (Sum.inr k))))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, independent, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr, average]
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
end FiniteLaw
namespace Qab
variable {h J M B : ℕ} (data : Qab h J M)
def Qei (x : ↥(data.P ∪ data.Q) → Fin B) : data.P → Fin B :=
  fun p => x ⟨p.val, mem_union_left _ p.property⟩
noncomputable def tupleResidueLaw (B : ℕ)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) : FiniteLaw (data.P → Fin B) :=
  FiniteLaw.independent (fun p : data.P =>
    Qah B p.val (data.primeP _ p.property).pos
      (hB _ (mem_union_left _ p.property)))
lemma Qi9
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : (data.P → Fin B) → ℝ) (g : (data.Q → Fin B) → ℝ) :
    (data.residueLaw B hB).average (fun x =>
      f (data.Qei x) * g (data.QcF x)) =
      (data.tupleResidueLaw B hB).average f *
        (data.QbS B hB).average g := by
  let e : data.P ⊕ data.Q → ↥(data.P ∪ data.Q) := Sum.elim
    (fun p => ⟨p.val, mem_union_left _ p.property⟩)
    (fun p => ⟨p.val, mem_union_right _ p.property⟩)
  have he : Function.Injective e := by
    intro x y hxy
    have hv := congrArg (fun p : ↥(data.P ∪ data.Q) => p.val) hxy
    cases x with
    | inl p =>
      cases y with
      | inl q => exact congrArg Sum.inl (Subtype.ext hv)
      | inr q =>
        exact False.elim (disjoint_left.mp data.disjoint p.property (hv.symm ▸ q.property))
    | inr p =>
      cases y with
      | inl q =>
        exact False.elim (disjoint_left.mp data.disjoint q.property (hv ▸ p.property))
      | inr q => exact congrArg Sum.inr (Subtype.ext hv)
  let μ := fun p : ↥(data.P ∪ data.Q) =>
    Qah B p.val (data.prime p).pos (hB _ p.property)
  have hμ : (fun i => μ (e i)) = Sum.elim
      (fun p : data.P => Qah B p.val (data.primeP _ p.property).pos
        (hB _ (mem_union_left _ p.property)))
      (fun p : data.Q => Qah B p.val (data.primeQ _ p.property).pos
        (hB _ (mem_union_right _ p.property))) := by
    funext i
    cases i <;> rfl
  have ht := FiniteLaw.QdB e he μ
    (fun x => f (fun p => x (Sum.inl p)) * g (fun p => x (Sum.inr p)))
  rw [hμ, FiniteLaw.QgW] at ht
  exact ht
lemma Qi8
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ)
    (F : (data.P → Bool) → ℝ) (g : ℤ → ℝ)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.residueLaw B hB).average (fun x =>
      F (fun p : data.P => decide ((p.val : ℤ) ∣ data.residueOrigin x + site)) *
        g (data.residueOrigin x + site)) =
      (QbE data.P (fun p hp => (data.primeP p hp).two_le)).average F *
        (data.QbS B hB).average (fun z =>
          g (data.Qbg z + site)) := by
  calc
    _ = (data.residueLaw B hB).average (fun x =>
        F (Qbf data.P B site (data.Qei x)) *
          g (data.Qbg (data.QcF x) + site)) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      apply congrArg₂ (fun a b : ℝ => a * b)
      · apply congrArg F
        funext p
        change decide ((p.val : ℤ) ∣ data.residueOrigin x + site) =
          decide ((p.val : ℤ) ∣ (x ⟨p.val, mem_union_left _ p.property⟩).val + site)
        have hdiv : (p.val : ℤ) ∣ data.residueOrigin x + site ↔
            (p.val : ℤ) ∣ (x ⟨p.val, mem_union_left _ p.property⟩).val + site :=
          data.Qi2 x ⟨p.val, mem_union_left _ p.property⟩ site
        simp only [hdiv]
      · apply hg
        intro q hq
        let p : data.Q := ⟨q, hq⟩
        rw [Int.cast_add, Int.cast_add]
        exact congrArg (fun a : ZMod q => a + (site : ZMod q))
          ((data.QbG x (data.QdR p)).trans
            (data.QdS (data.QcF x) p).symm)
    _ = (data.tupleResidueLaw B hB).average
        (fun z => F (Qbf data.P B site z)) *
          (data.QbS B hB).average
            (fun z => g (data.Qbg z + site)) :=
      data.Qi9 hB
        (fun z : data.P → Fin B => F (Qbf data.P B site z))
        (fun z : data.Q → Fin B => g (data.Qbg z + site))
    _ = _ := by
      congr 1
      exact QdV data.P B (fun p hp => (data.primeP p hp).two_le)
        (fun p hp => hB p (mem_union_left _ hp)) site F
end Qab
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma average_add {α : Type*} [Fintype α] (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.average (fun x => f x + g x) = μ.average f + μ.average g := by
  simp only [average, mul_add, sum_add_distrib]
lemma QgR {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (μ : ι → FiniteLaw α) (i j : ι) (hij : i ≠ j) (f g : α → ℝ) :
    (independent μ).average (fun x => f (x i) * g (x j)) =
      (μ i).average f * (μ j).average g := by
  let F : ι → α → ℝ := fun k a =>
    (if k = i then f a else 1) * (if k = j then g a else 1)
  have he (x : ι → α) : (∏ k, F k (x k)) = f (x i) * g (x j) := by
    simp only [F, prod_mul_distrib]
    simp
  have hm (k : ι) : (μ k).average (F k) =
      (if k = i then (μ i).average f else 1) *
        (if k = j then (μ j).average g else 1) := by
    by_cases hki : k = i
    · subst k
      simp [F, hij]
    · by_cases hkj : k = j
      · subst k
        simp [F, hki]
      · simp [F, hki, hkj]
  calc
    _ = (independent μ).average (fun x => ∏ k, F k (x k)) := by simp only [he]
    _ = ∏ k, (μ k).average (F k) := Qb9 μ F
    _ = _ := by simp only [hm, prod_mul_distrib]; simp
end FiniteLaw
lemma Qb4 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (booleanLaw q hq0 hq1).average (fun b => if b then (1 : ℝ) else 0) = q := by
  simp [booleanLaw, FiniteLaw.average]
lemma QgX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      booleanCount = ∑ i, q i := by
  rw [show booleanCount = (fun a : ι → Bool => ∑ i, if a i then (1 : ℝ) else 0) from rfl,
    FiniteLaw.average_sum]
  apply sum_congr rfl
  intro i _
  rw [FiniteLaw.QdA
    (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
    (fun b => if b then (1 : ℝ) else 0), Qb4]
lemma QgY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => (booleanCount a) ^ 2) ≤ (∑ i, q i) ^ 2 + ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  have hp (i j : ι) : μ.average (fun a =>
      (if a i then (1 : ℝ) else 0) * (if a j then 1 else 0)) ≤
        q i * q j + if i = j then q i else 0 := by
    by_cases hij : i = j
    · subst j
      have he (a : ι → Bool) :
          (if a i then (1 : ℝ) else 0) * (if a i then 1 else 0) =
            if a i then 1 else 0 := by cases a i <;> norm_num
      simp only [he, ite_true]
      rw [FiniteLaw.QdA
        (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
        (fun b => if b then (1 : ℝ) else 0), Qb4]
      nlinarith [sq_nonneg (q i)]
    · simp only [hij, ite_false, add_zero]
      exact le_of_eq ((FiniteLaw.QgR
        (fun i => booleanLaw (q i) (hq0 i) (hq1 i)) i j hij
        (fun b => if b then (1 : ℝ) else 0) (fun b => if b then (1 : ℝ) else 0)).trans
          (by rw [Qb4, Qb4]))
  have he (a : ι → Bool) : (booleanCount a) ^ 2 =
      ∑ i, ∑ j, (if a i then (1 : ℝ) else 0) * (if a j then 1 else 0) := by
    simp only [booleanCount, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  change μ.average (fun a => (booleanCount a) ^ 2) ≤ (∑ i, q i) ^ 2 + ∑ i, q i
  simp_rw [he, μ.average_sum]
  calc
    _ ≤ ∑ i, ∑ j, (q i * q j + if i = j then q i else 0) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => hp i j))
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
      ring
lemma QgZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => (booleanCount a + ∑ i, q i) ^ 2) ≤
        4 * (∑ i, q i) ^ 2 + ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have he (a : ι → Bool) : (booleanCount a + V) ^ 2 =
      (booleanCount a) ^ 2 + booleanCount a * (2 * V) + V ^ 2 := by ring
  change μ.average (fun a => (booleanCount a + V) ^ 2) ≤ 4 * V ^ 2 + V
  simp_rw [he]
  rw [μ.average_add, μ.average_add, μ.QeX, μ.average_const]
  have hm := QgX q hq0 hq1
  have hs := QgY q hq0 hq1
  change μ.average booleanCount = V at hm
  change μ.average (fun a => (booleanCount a) ^ 2) ≤ V ^ 2 + V at hs
  change μ.average (fun a => (booleanCount a) ^ 2) +
      μ.average booleanCount * (2 * V) + V ^ 2 ≤ 4 * V ^ 2 + V
  rw [hm]
  nlinarith
lemma QhJ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (QbE Q hQ).average (fun a => (QaM Q a) ^ 2) =
      ∏ p : Q, (1 + 24 / (p.val : ℝ)) := by
  have he (a : Q → Bool) : (QaM Q a) ^ 2 =
      ∏ p : Q, if a p then (25 : ℝ) else 1 := by
    rw [QaM, ← prod_pow]
    apply prod_congr rfl
    intro p _
    cases a p <;> norm_num
  simp_rw [he]
  rw [QbE, FiniteLaw.Qb9
    (fun p : Q => Qa6 p (hQ p p.property))
    (fun _ b => if b then (25 : ℝ) else 1)]
  apply prod_congr rfl
  intro p _
  simp [Qa6, booleanLaw, FiniteLaw.average]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma QgT {ι A : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype A]
    (μ : (i : ι) → κ i → FiniteLaw A) (F : ((i : ι) → κ i → A) → ℝ) :
    (independent (fun p : Sigma κ => μ p.1 p.2)).average
      (fun x => F (fun i k => x ⟨i, k⟩)) =
        (Qb8 (fun i => independent (μ i))).average F := by
  let e := Equiv.piCurry (fun (i : ι) (_ : κ i) => A)
  calc
    _ = ∑ x : (i : ι) → κ i → A,
        (independent (fun p : Sigma κ => μ p.1 p.2)).weight (e.symm x) * F x :=
      (e.symm.sum_comp (fun x : Sigma κ → A =>
        (independent (fun p : Sigma κ => μ p.1 p.2)).weight x *
          F (fun i k => x ⟨i, k⟩))).symm
    _ = _ := by
      simp only [average, Qb8, independent, Fintype.prod_sigma]
      rfl
lemma QgS {ι I A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype A]
    (μ : ι → FiniteLaw A) (e : (i : I) → κ i → ι)
    (he : Function.Injective (fun p : Sigma κ => e p.1 p.2))
    (f : (i : I) → (κ i → A) → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (fun k => x (e i k))) =
      ∏ i, (independent (fun k => μ (e i k))).average (f i) := by
  have hb := QdB (fun p : Sigma κ => e p.1 p.2) he μ
    (fun x : Sigma κ → A => ∏ i, f i (fun k => x ⟨i, k⟩))
  rw [QgT (fun i k => μ (e i k))
    (fun x => ∏ i, f i (x i)), Qf0] at hb
  exact hb
end FiniteLaw
lemma Qin {J : ℕ} (P : Fin J → Finset ℕ)
    (hP : ∀ j p, p ∈ P j → 2 ≤ p) (ambient : Finset ℕ)
    (hambient : ∀ p ∈ ambient, 2 ≤ p) (hsub : ∀ j, P j ⊆ ambient)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (QbE ambient hambient).average (fun x =>
      ∏ j : Fin J, (booleanCount (fun p : P j => x ⟨p.val, hsub j p.property⟩) +
        Qaa (P j)) ^ 2) ≤
      ∏ j : Fin J, (4 * (Qaa (P j)) ^ 2 + Qaa (P j)) := by
  let e : (j : Fin J) → P j → ambient := fun j p => ⟨p.val, hsub j p.property⟩
  have he : Function.Injective (fun p : Sigma (fun j => P j) => e p.1 p.2) := by
    rintro ⟨j, p⟩ ⟨l, q⟩ hpq
    have hv : p.val = q.val := congrArg Subtype.val hpq
    have hjl : j = l := by
      by_contra hne
      exact disjoint_left.mp (hdisjoint j l (Ne.symm hne)) p.property (hv.symm ▸ q.property)
    subst l
    exact congrArg (Sigma.mk j) (Subtype.ext hv)
  rw [QbE,
    FiniteLaw.QgS
      (fun p : ambient => Qa6 p (hambient p p.property)) e he
      (fun j a => (booleanCount a + Qaa (P j)) ^ 2)]
  apply Finset.prod_le_prod
  · intro j _
    exact FiniteLaw.average_nonneg _ (fun _ => sq_nonneg _)
  · intro j _
    have hm : (∑ p : P j, 1 / (p.val : ℝ)) = Qaa (P j) := by
      simp only [Qaa, one_div]
    simpa only [Qa6, e, hm] using
      QgZ
        (fun p : P j => 1 / (p.val : ℝ)) (fun _ => by positivity)
        (fun p => by
          apply (div_le_one (by exact_mod_cast (show 0 < p.val by have := hP j p p.property; omega))).mpr
          exact_mod_cast (show 1 ≤ p.val by have := hP j p p.property; omega))
noncomputable def QaT {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (n : ℤ) : ℝ :=
  QaP Q n *
    ∏ j : Fin J, ((Qa4 (P j) n : ℝ) + Qaa (P j))
namespace Qab
variable {h J M B : ℕ} (data : Qab h J M)
theorem Qis (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (P : Fin J → Finset ℕ) (hsub : ∀ j, P j ⊆ data.P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      (QaT P data.Q (data.residueOrigin x + site)) ^ 2) ≤
      (∏ q : data.Q, (1 + 24 / (q.val : ℝ))) *
        ∏ j : Fin J, (4 * (Qaa (P j)) ^ 2 + Qaa (P j)) := by
  let F := fun x : data.P → Bool =>
    ∏ j : Fin J, (booleanCount (fun p : P j => x ⟨p.val, hsub j p.property⟩) +
      Qaa (P j)) ^ 2
  let g := fun n : ℤ => (QaP data.Q n) ^ 2
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      (QaT P data.Q (data.residueOrigin x + site)) ^ 2 =
        F (fun p => decide ((p.val : ℤ) ∣ data.residueOrigin x + site)) *
          g (data.residueOrigin x + site) := by
    simp only [QaT, mul_pow, prod_pow, F, g, Qc1]
    ring
  simp_rw [he]
  rw [data.Qi8 hB site F g
    (fun n m hnm => congrArg (fun t : ℝ => t ^ 2)
      (QeF data.Q n m hnm))]
  have hq : (data.QbS B hB).average
      (fun z => g (data.Qbg z + site)) =
        ∏ q : data.Q, (1 + 24 / (q.val : ℝ)) := by
    have hl (z : data.Q → Fin B) : g (data.Qbg z + site) =
        (QaM data.Q (Qbf data.Q B site z)) ^ 2 := by
      dsimp only [g]
      rw [QeE data.Q B site z (data.Qbg z + site)
        (fun p => by rw [Int.cast_add, data.QdS])]
    simp_rw [hl]
    rw [QbS, QdV data.Q B
      (fun p hp => (data.primeQ p hp).two_le)
      (fun p hp => hB p (mem_union_right _ hp)) site
      (fun a => (QaM data.Q a) ^ 2)]
    exact QhJ data.Q _
  rw [hq, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
  exact Qin P
    (fun j p hp => (data.primeP p (hsub j hp)).two_le) data.P
    (fun p hp => (data.primeP p hp).two_le) hsub hdisjoint
end Qab
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QhQ {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (d : (j : Fin J) → P j) (n : ℤ) :
    Qaj (∏ j, (d j).val).primeFactors n =
      ∏ j, ((if ((d j).val : ℤ) ∣ n then 1 else 0) + 1 / ((d j).val : ℝ)) := by
  have hinj := Qcj d hdisjoint
  have hf : (∏ j, (d j).val).primeFactors = univ.image (fun j => (d j).val) :=
    Qdw (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) d hinj
  rw [Qaj, hf]
  rw [prod_image]
  intro i _ j _ hij
  exact hinj hij
lemma QhR {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    (∑ d ∈ Qau P, Qaj d.primeFactors n) =
      ∏ j, ((Qa4 (P j) n : ℝ) + Qaa (P j)) := by
  rw [Qau, sum_image]
  · simp_rw [QhQ P hprime hdisjoint]
    have he := (Fintype.prod_sum (fun j (p : P j) =>
      (if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p.val : ℝ))).symm
    apply he.trans
    apply prod_congr rfl
    intro j _
    rw [sum_add_distrib, Qc1]
    simp only [booleanCount, Qaa, decide_eq_true_eq, one_div]
  · intro x _ y _ hxy
    exact Qim hprime hdisjoint hxy
lemma QhV {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q D : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hD : D ⊆ Qau P)
    (padding : ℕ → Finset ℕ) (hpadding : ∀ d ∈ D, padding d ⊆ Qak Q)
    (n : ℤ) :
    (∑ d ∈ D, ∑ q ∈ padding d,
      QaC q * Qaj d.primeFactors n *
        if (q : ℤ) ∣ n then 1 else 0) ≤ QaT P Q n := by
  calc
    _ ≤ ∑ d ∈ D, Qaj d.primeFactors n * QaP Q n := by
      apply sum_le_sum
      intro d hd
      calc
        _ = Qaj d.primeFactors n *
            (∑ q ∈ padding d, if (q : ℤ) ∣ n then QaC q else 0) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro q _
          split_ifs <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          rw [QeC Q hQ n]
          exact sum_le_sum_of_subset_of_nonneg (hpadding d hd) (by
            intro q _ _
            split_ifs
            · exact QeA q
            · exact le_rfl)) (QdY _ _)
    _ ≤ ∑ d ∈ Qau P,
        Qaj d.primeFactors n * QaP Q n :=
      sum_le_sum_of_subset_of_nonneg hD (by
        intro d _ _
        exact mul_nonneg (QdY _ _) (by
          exact zero_le_one.trans (Qc0 Q n)))
    _ = _ := by
      rw [← sum_mul, QhR P hprime hdisjoint]
      exact mul_comm _ _
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
def QdG (s Q : ℕ) : Fin s × Fin Q ≃ Fin Q × Fin s :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm s Q)).trans finProdFinEquiv.symm)
def jitterCode {s Q : ℕ} (r : Fin s) (j : Fin Q) : Fin Q :=
  (QdG s Q (r, j)).1
lemma jitterCode_val {s Q : ℕ} (r : Fin s) (j : Fin Q) :
    (jitterCode r j).val = (j.val + Q * r.val) / s := rfl
def jitterDecode {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) : Fin s :=
  ⟨s * k.val / Q, (Nat.div_lt_iff_lt_mul hQ).mpr
    (Nat.mul_lt_mul_of_pos_left k.isLt hs)⟩
lemma Qhb {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q)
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
theorem Qhc {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (r : Fin s) :
    (∑ j : Fin Q, if jitterDecode hs hQ (jitterCode r j) ≠ r then (1 : ℝ) else 0) /
        (Q : ℝ) ≤ (s : ℝ) / Q := by
  let E : Finset (Fin Q) := Finset.univ.filter
    (fun j => jitterDecode hs hQ (jitterCode r j) ≠ r)
  have hsmall (j : E) : j.val.val < s := by
    have he := (Finset.mem_filter.mp j.property).2
    by_contra h
    exact he (Qhb hs hQ r j.val (Nat.le_of_not_gt h))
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
@[simp] lemma QfR {s B : ℕ} (hs : 0 < s) (r : Fin s) (j : Fin (2 ^ B)) :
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
lemma Qef {n m d : ℕ} (σ : Fin n → Bool → AC0Circuit m)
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
lemma QdL {n : ℕ} (i : Fin n) (positive : Bool) (x : BooleanCube n) :
    (.literal i positive : AC0Circuit n).eval x = true ↔ x i = positive := by
  cases h : x i <;> cases positive <;> simp [eval, h]
lemma Qct {n B : ℕ} (v : Fin B → Fin n)
    (z : BooleanCube B) (x : BooleanCube n) :
    (assignmentTerm v z).eval x = true ↔ (fun i => x (v i)) = z := by
  change (decide (∀ i : Fin B, (.literal (v i) (z i) : AC0Circuit n).eval x = true) = true) ↔ _
  constructor
  · intro h
    funext i
    exact (QdL (v i) (z i) x).mp ((of_decide_eq_true h) i)
  · intro h
    apply decide_eq_true
    intro i
    exact (QdL (v i) (z i) x).mpr (congrFun h i)
@[simp] lemma QgH (n : ℕ) (x : BooleanCube n) :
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
    · have heq := (Qct v (binaryCellEquiv B k) x).mp hk
      rwa [heq]
    · simp only [QgH, Bool.false_eq_true] at hk
  · intro hF
    refine ⟨(binaryCellEquiv B).symm (fun i => x (v i)), ?_⟩
    simp only [Equiv.apply_symm_apply, hF, ite_true]
    exact (Qct v _ x).mpr rfl
lemma Qc4 {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).depth = 1 := by simp [assignmentTerm, depth]
lemma Qc5 {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).size = 1 + B := by simp [assignmentTerm, size]
lemma Qjw {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool) :
    (truthTable v F).depth ≤ 2 := by
  change 1 + (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 2
  have hs : (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    split_ifs <;> simp [Qc4, falseCircuit, depth]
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
      split_ifs <;> simp [Qc5, falseCircuit, size]
    _ = 2 ^ B * (1 + B) := by simp
noncomputable def encodeInputs {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i positive => truthTable (v i)
    (fun z => if positive then F i z else !(F i z))) c
lemma Qf4 {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) (x : BooleanCube m) :
    (encodeInputs v F c).eval x = c.eval (fun i => F i (fun j => x (v i j))) := by
  apply substitute_eval
  intro i positive y
  exact truthTable_eval _ _ y
lemma Qf3 {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).depth ≤ c.depth + 2 :=
  Qef _ (fun _ _ => Qjw _ _) c
lemma Qf5 {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  substitute_size _ (by omega) (fun _ _ => truthTable_size _ _) c
end TPC.AC0Circuit
end OAI
namespace OAI
namespace TPC
open Finset
def Qde {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
def QdI {ι : Type*} (s : ι → ℕ) (Q : ℕ) :
    ((∀ i, Fin (s i)) × (ι → Fin Q)) ≃ ((ι → Fin Q) × (∀ i, Fin (s i))) :=
  (Qde (fun i => Fin (s i)) (fun _ => Fin Q)).symm.trans
    ((Equiv.piCongrRight (fun i => QdG (s i) Q)).trans
      (Qde (fun _ => Fin Q) (fun i => Fin (s i))))
def jointJitterCode {ι : Type*} {s : ι → ℕ} {Q : ℕ}
    (r : ∀ i, Fin (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  fun i => jitterCode (r i) (j i)
lemma Qhd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) (Q : ℕ) (F : (ι → Fin Q) → ℝ) :
    (∑ r : ∀ i, Fin (s i), ∑ j : ι → Fin Q, F (jointJitterCode r j)) =
      (∏ i, s i : ℕ) * ∑ k : ι → Fin Q, F k := by
  rw [← Fintype.sum_prod_type']
  change (∑ x : (∀ i, Fin (s i)) × (ι → Fin Q),
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1) (QdI s Q x)) = _
  rw [(QdI s Q).sum_comp
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
lemma Qhe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    (∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
      QaQ (@jointJitterCode ι s Q) r k) =
        1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hJ : (Fintype.card (ι → Fin Q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD : ((∏ i, s i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (∏ i, s i)
  unfold QaQ
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [Qhd s Q (fun z => if z = k then (1 : ℝ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
noncomputable def crtJitterCode {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ}
    (r : ∀ i, ZMod (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  jointJitterCode (fun i => (ZMod.finEquiv (s i)).symm (r i)) j
lemma QfF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    kernelTransport (QaQ (@crtJitterCode ι s _ Q)) (crtUniform s) k =
      1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let e : (∀ i, Fin (s i)) ≃ (∀ i, ZMod (s i)) :=
    Equiv.piCongrRight (fun i => (ZMod.finEquiv (s i)).toEquiv)
  calc
    _ = ∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
        QaQ (@jointJitterCode ι s Q) r k := by
      unfold kernelTransport crtUniform
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      unfold QaQ crtJitterCode
      simp [e]
    _ = _ := Qhe s hQ k
noncomputable def jointBitEquiv (ι : Type*) (B : ℕ) :
    (ι → Fin (2 ^ B)) ≃ (ι → BooleanCube B) :=
  Equiv.piCongrRight (fun _ => binaryCellEquiv B)
noncomputable def crtJitterBits {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (r : ∀ i, ZMod (s i)) (j : ι → Fin (2 ^ B)) : ι → BooleanCube B :=
  jointBitEquiv ι B (crtJitterCode s r j)
lemma QfE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ) (x : ι → BooleanCube B) :
    kernelTransport (QaQ (crtJitterBits s B)) (crtUniform s) x =
      1 / (Fintype.card (ι → BooleanCube B) : ℝ) := by
  have heq (r : ∀ i, ZMod (s i)) :
      QaQ (crtJitterBits s B) r x =
        QaQ (@crtJitterCode ι s _ (2 ^ B)) r ((jointBitEquiv ι B).symm x) := by
    unfold QaQ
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
  change kernelTransport (QaQ (@crtJitterCode ι s _ (2 ^ B)))
    (crtUniform s) ((jointBitEquiv ι B).symm x) = _
  rw [QfF s (by positivity)]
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
lemma Qjg {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → BooleanCube n) (x : BooleanCube n) : 0 ≤ sampleDensity sample x := by
  unfold sampleDensity
  positivity
lemma QcP {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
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
lemma Qjf {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) : cubeAverage (sampleDensity sample) = 1 := by
  simpa using QcP sample (fun _ => 1)
lemma Qjh {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) (S : Finset (Fin n)) :
    QaB (sampleDensity sample) S = uniformAverage (fun a => walsh S (sample a)) :=
  QcP sample (walsh S)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qe7 {n : ℕ} (hn : 0 < n) (t : ℕ) :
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
lemma Qhj {n : ℕ} (hn : 0 < n)
    (f : BooleanCube n → ℝ) (t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ S ∈ lowWalshSets n t, |QaB f S| ≤ δ) :
    lowWalshMass f t ≤ δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t := by
  unfold lowWalshMass
  calc
    (∑ S ∈ lowWalshSets n t, |QaB f S|) ≤ ∑ _S ∈ lowWalshSets n t, δ :=
      Finset.sum_le_sum hf
    _ = δ * ((lowWalshSets n t).card : ℝ) := by simp [mul_comm]
    _ ≤ δ * (((t + 1) * n ^ t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Qe7 hn t) hδ
    _ = _ := by push_cast; ring
theorem Qai.Qfr (hBraverman : Qai) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (δ a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ δ →
          (∀ S ∈ lowWalshSets n t, |QaB f S| ≤ δ) →
          δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.QgQ
  refine ⟨K, C, hK, hC, ?_⟩
  intro n hn c hc ε hε hεmax t ht f δ a hf hmean hδ hcoeff ha
  have hmass := Qhj hn f t δ hδ hcoeff
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  exact hbound n c hc ε hε hεmax t ht f a hf hmean ha0 (hmass.trans ha)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QgI {α β J : Type*} [Fintype β] [DecidableEq β]
    [Fintype J] (F : α → J → β) (u : β → ℝ) (x : α) :
    (∑ y, QaQ F x y * u y) = uniformAverage (fun j => u (F x j)) := by
  unfold QaQ uniformAverage
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp
lemma Qhf {α β : Type*} [Fintype α] [Fintype β]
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
lemma Qdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (u : (ι → BooleanCube B) → ℝ) :
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : ι → Fin (2 ^ B) => u (crtJitterBits s B r j))) =
        uniformAverage u := by
  rw [← Qdg s]
  simp_rw [← QgI (crtJitterBits s B) u]
  rw [← Qhf]
  simp_rw [QfE]
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring
def QaL (m B : ℕ) : (Fin m → BooleanCube B) ≃ BooleanCube (m * B) :=
  (Equiv.curry (Fin m) (Fin B) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
@[simp] lemma QgM {m B : ℕ} (z : Fin m → BooleanCube B)
    (k : Fin (m * B)) : QaL m B z k = z k.divNat k.modNat := rfl
def bitSources {m B : ℕ} (S : Finset (Fin (m * B))) : Finset (Fin m) :=
  S.image (fun k => k.divNat)
lemma Qe3 {m B : ℕ} (S : Finset (Fin (m * B))) :
    (bitSources S).card ≤ S.card := Finset.card_image_le
lemma bitSource_mem {m B : ℕ} (S : Finset (Fin (m * B))) {k : Fin (m * B)} (hk : k ∈ S) :
    k.divNat ∈ bitSources S := Finset.mem_image_of_mem _ hk
def extendBitBlocks {m B : ℕ} (C : Finset (Fin m)) (z : C → BooleanCube B) : Fin m → BooleanCube B :=
  fun i => if h : i ∈ C then z ⟨i, h⟩ else fun _ => false
noncomputable def selectedWalsh {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : ℝ :=
  walsh S (QaL m B (extendBitBlocks (bitSources S) z))
lemma Qjl {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : Fin m → BooleanCube B) :
    selectedWalsh S (fun i : bitSources S => z i) = walsh S (QaL m B z) := by
  unfold selectedWalsh walsh
  apply Finset.prod_congr rfl
  intro k hk
  simp only [QgM, extendBitBlocks, dif_pos (bitSource_mem S hk)]
lemma Qeq {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : |selectedWalsh S z| = 1 := abs_walsh _ _
noncomputable def Qca {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a : ℕ) {N : ℕ} (x : Fin N × (Fin m → Fin (2 ^ B))) : BooleanCube (m * B) :=
  QaL m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2)
noncomputable def Qbe {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) : BooleanCube (m * B) → ℝ :=
  sampleDensity (@Qca m s _ B a N)
lemma Qg7 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (x : BooleanCube (m * B)) : 0 ≤ Qbe s B a N x :=
  Qjg _ x
lemma Qg6 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (hN : 0 < N) : cubeAverage (Qbe s B a N) = 1 := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  exact Qjf _
noncomputable def QbI {m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (S : Finset (Fin (m * B)))
    (r : ∀ i : bitSources S, ZMod (s i)) : ℝ :=
  uniformAverage (fun j : bitSources S → Fin (2 ^ B) =>
    selectedWalsh S (crtJitterBits (fun i : bitSources S => s i) B r j))
lemma Qer {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i : bitSources S, ZMod (s i)) :
    |QbI s S r| ≤ 1 := by
  apply Qes
  intro j
  exact (Qeq _ _).le
lemma QfD {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (C : Finset (Fin m)) (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) :
    (fun i : C => crtJitterBits s B r j i) =
      crtJitterBits (fun i : C => s i) B (fun i : C => r i) (fun i : C => j i) := rfl
lemma Qec {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i, ZMod (s i)) :
    QbI s S (fun i : bitSources S => r i) =
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        walsh S (QaL m B (crtJitterBits s B r j))) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [QbI, ← Qej (fun _ : Fin m => Fin (2 ^ B)) (bitSources S)]
  apply congrArg uniformAverage
  funext j
  rw [← QfD, Qjl]
lemma Qjk {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (hS : S.Nonempty) : uniformAverage (QbI s S) = 0 := by
  rw [← Qej (fun i : Fin m => ZMod (s i)) (bitSources S)]
  simp_rw [Qec]
  rw [Qdf s B (fun z => walsh S (QaL m B z))]
  have heq := Qcl (QaL m B) (walsh S)
  rw [heq]
  exact Qcy hS
lemma Qg3 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) :
    QaB (Qbe s B a N) S =
      uniformAverage (fun j : Fin N =>
        QbI s S (fun i : bitSources S => (a + j.val : ZMod (s i)))) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [Qbe, Qjh,
    Qcm (fun (j : Fin N) (noise : Fin m → Fin (2 ^ B)) =>
      walsh S (Qca s B a (j, noise)))]
  apply congrArg uniformAverage
  funext j
  change uniformAverage (fun noise : Fin m → Fin (2 ^ B) =>
      walsh S (QaL m B
        (crtJitterBits s B (fun i => (a + j.val : ZMod (s i))) noise))) = _
  exact (Qec s S (fun i => (a + j.val : ZMod (s i)))).symm
theorem Qg4 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) (hS : S.Nonempty) :
    |QaB (Qbe s B a N) S| ≤
      (∏ i : bitSources S, s i : ℕ) / (N : ℝ) := by
  have hcopS : Pairwise (fun i j : bitSources S => (s i).Coprime (s j)) := by
    intro i j hij
    exact hcop (fun h => hij (Subtype.ext h))
  have h := QfJ (fun i : bitSources S => s i) hcopS
    (a : ZMod (∏ i : bitSources S, s i)) N hN (QbI s S)
    (Qer s S)
  have hvec (j : Fin N) :
      ZMod.prodEquivPi (fun i : bitSources S => s i) hcopS
          ((a : ZMod (∏ i : bitSources S, s i)) + (j.val : ZMod (∏ i : bitSources S, s i))) =
        (fun i : bitSources S => (a + j.val : ZMod (s i))) := by
    funext i
    simp only [ZMod.prodEquivPi_apply, map_add, map_natCast]
  simp_rw [hvec, Qjk s S hS, sub_zero] at h
  rw [Qg3 s a N hN S]
  exact h
lemma Qjm {m B : ℕ} (s : Fin m → ℕ)
    (S : Finset (Fin (m * B))) (M : ℝ) (hM : 1 ≤ M)
    (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) (ht : S.card ≤ t) :
    ((∏ i : bitSources S, s i : ℕ) : ℝ) ≤ M ^ t := by
  calc
    ((∏ i : bitSources S, s i : ℕ) : ℝ) = ∏ i : bitSources S, (s i : ℝ) := by push_cast; rfl
    _ ≤ ∏ _i : bitSources S, M :=
      Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hs i)
    _ = M ^ (bitSources S).card := by simp
    _ ≤ M ^ t := pow_le_pow_right₀ hM ((Qe3 S).trans ht)
lemma Qg5 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (M : ℝ) (hM : 1 ≤ M) (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) :
    ∀ S ∈ lowWalshSets (m * B) t,
      |QaB (Qbe s B a N) S| ≤ M ^ t / (N : ℝ) := by
  intro S hS
  have hdata := (Finset.mem_filter.mp hS).2
  exact (Qg4 s hcop a N hN S hdata.1).trans
    (div_le_div_of_nonneg_right (Qjm s S M hM hs t hdata.2)
      (Nat.cast_nonneg N))
theorem Qai.Qgb (hBraverman : Qai) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (c : AC0Circuit (m * B)), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
              c.indicator (Qca s B a x)) - cubeAverage c.indicator| ≤
            3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.Qfr
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := hbound (m * B) hn c hc ε hε hεmax t ht (Qbe s B a N)
    (M ^ t / (N : ℝ)) A (Qg7 s B a N)
    (Qg6 s B a N hN) (by positivity)
    (Qg5 s hcop a N hN M hM hs t) hA
  simpa only [Qbe, QcP] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qek {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i, f i x) = ∑ i, uniformAverage (f i) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.sum_div]
lemma QcY {α : Type*} [Fintype α] (f g h : α → ℝ)
    (hfg : ∀ x, |f x - g x| ≤ h x) :
    |uniformAverage f - uniformAverage g| ≤ uniformAverage h := by
  unfold uniformAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => hfg x))
lemma Qjz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι)
    (f : β i → ℝ) :
    uniformAverage (fun x : ∀ j, β j => f (x i)) = uniformAverage f := by
  let e := Equiv.piSplitAt i β
  calc
    _ = uniformAverage (fun x : β i × (∀ j : {j // j ≠ i}, β j) => f x.1) :=
      Qcl e (fun x => f x.1)
    _ = _ := by
      rw [Qcm (fun (x : β i) (_y : ∀ j : {j // j ≠ i}, β j) => f x)]
      simp only [Qck]
noncomputable def decodedResidues {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (x : Fin m → BooleanCube B) : ∀ i, ZMod (s i) :=
  fun i => ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i)) (x i))
lemma QfS {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) (i : Fin m) :
    decodedResidues s B (crtJitterBits s B r j) i =
      ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) (j i))) := by
  change ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i))
    (jitterBits ((ZMod.finEquiv (s i)).symm (r i)) (j i))) = _
  rw [QfR]
lemma QfT {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (i : Fin m) :
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0) ≤
        (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  simp_rw [QfS]
  rw [Qjz (fun _ : Fin m => Fin (2 ^ B)) i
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
    Qhc (NeZero.pos (s i)) (by positivity) ((ZMod.finEquiv (s i)).symm (r i))
noncomputable def eventIndicator {α : Type*} (E : α → Bool) (x : α) : ℝ := if E x then 1 else 0
lemma Qgd {m : ℕ} (s : Fin m → ℕ)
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
theorem QfU {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : ∀ i, ZMod (s i)) :
    |eventIndicator E r - uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))| ≤
        ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := QcY
    (fun _j : Fin m → Fin (2 ^ B) => eventIndicator E r)
    (fun j => eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))
    (fun j => ∑ i : Fin m,
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0)
    (fun _ => Qgd s E r _)
  rw [Qck, Qek] at h
  exact h.trans (Finset.sum_le_sum (fun i _ => QfT s r i))
theorem Qdl {α : Type*} [Fintype α] [Nonempty α]
    {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : α → ∀ i, ZMod (s i)) :
    |uniformAverage (fun x => eventIndicator E (r x)) -
      uniformAverage (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))| ≤
      ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  have h := QcY
    (fun x => eventIndicator E (r x))
    (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))
    (fun _x : α => ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ))
    (fun x => QfU s E (r x))
  simpa only [Qck] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QjB {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAverage (fun x => c * f x) = c * uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring
theorem Qji {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c error : ι → ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error i) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ ∑ i, |c i| * error i := by
  simp_rw [Qek, QjB]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i * uniformAverage (f i) - c i * uniformAverage (g i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |uniformAverage (f i) - uniformAverage (g i)| := by
      simp_rw [← mul_sub, abs_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
theorem Qjj {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c : ι → ℝ) (error : ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ (∑ i, |c i|) * error := by
  simpa only [Finset.sum_mul] using Qji f g c (fun _ => error) h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def activeState {n : ℕ} (x : BooleanCube n) : Finset (Fin n) :=
  univ.filter (fun i => x i = true)
def QaG (n M : ℕ) : Finset (Finset (Fin n)) :=
  univ.powerset.filter (fun S => S.card ≤ M)
lemma QcB {n M : ℕ} {S : Finset (Fin n)} :
    S ∈ QaG n M ↔ S.card ≤ M := by
  simp only [QaG, mem_filter, mem_powerset, subset_univ, true_and]
lemma Qe1 (n M : ℕ) :
    (QaG n M).card ≤ (M + 1) * (n + 1) ^ M := by
  have he : QaG n M =
      (range (M + 1)).biUnion (fun r => univ.powersetCard r) := by
    ext S
    simp only [QcB, mem_biUnion, mem_range, mem_powersetCard,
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
def Qbn {n : ℕ} (S : Finset (Fin n)) : AC0Circuit n :=
  .andGate (fun i : Fin n => .literal i (decide (i ∈ S)))
lemma Qeu {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    (Qbn S).eval x = true ↔ activeState x = S := by
  simp only [Qbn, AC0Circuit.eval, decide_eq_true_eq]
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
lemma Qet {n : ℕ} (S : Finset (Fin n)) :
    (Qbn S).depth ≤ 1 := by
  simp [Qbn, AC0Circuit.depth]
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qey (L : ℝ) (n M R : ℕ)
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
def QbM {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : AC0Circuit m :=
  .andGate (fun r => .andGate (fun i => .literal (index r i) (decide (i ∈ S r))))
lemma Qew {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) (x : BooleanCube m) :
    (QbM index S).eval x = true ↔
      ∀ r, activeState (fun i => x (index r i)) = S r := by
  change (decide (∀ r, (Qbn (S r)).eval (fun i => x (index r i)) = true) = true) ↔ _
  simp only [decide_eq_true_eq, Qeu]
lemma Qev {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : (QbM index S).depth ≤ 2 := by
  change 1 + (univ.sup fun r : Fin R => (Qbn (S r)).depth) ≤ 2
  have hh : (univ.sup fun r : Fin R => (Qbn (S r)).depth) ≤ 1 :=
    Finset.sup_le (fun r _ => Qet (S r))
  omega
lemma Qex {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) :
    (QbM index S).size = 1 + R * (1 + n) := by
  simp [QbM, AC0Circuit.size]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))
def QaF {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (r : ∀ j, ZMod (s j)) : BooleanCube n :=
  fun i => test i (r (coord i))
def Qay {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (r : ∀ j, ZMod (s j)) : Bool := c.eval (QaF s coord test r)
noncomputable def Qaz {n m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (B : ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) : AC0Circuit (m * B) :=
  AC0Circuit.encodeInputs (fun i j => finProdFinEquiv (coord i, j))
    (fun i z => test i (ZMod.finEquiv (s (coord i))
      (decodeBits (NeZero.pos (s (coord i))) z))) c
lemma QgN {m B : ℕ} (z : Fin m → BooleanCube B) (i : Fin m) :
    (fun j => QaL m B z (finProdFinEquiv (i, j))) = z i := by
  funext j
  exact congrArg (fun p : Fin m × Fin B => z p.1 p.2)
    (finProdFinEquiv.symm_apply_apply (i, j))
lemma Qf7 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (Qaz s B coord test c).eval (QaL m B z) =
      Qay s coord test c (decodedResidues s B z) := by
  unfold Qaz
  rw [AC0Circuit.Qf4]
  simp only [QgN]
  rfl
lemma Qdn {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (Qaz s B coord test c).indicator (QaL m B z) =
      eventIndicator (Qay s coord test c) (decodedResidues s B z) := by
  simp only [AC0Circuit.indicator, eventIndicator, Qf7]
lemma Qf6 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (Qaz s B coord test c).depth ≤ c.depth + 2 :=
  AC0Circuit.Qf3 _ _ c
lemma Qf9 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (Qaz s B coord test c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  AC0Circuit.Qf5 _ _ c
lemma Qf8 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) (a N : ℕ) :
    uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
      (Qaz s B coord test c).indicator (Qca s B a x)) =
    uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (Qay s coord test c)
        (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))) := by
  change uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
    (Qaz s B coord test c).indicator
      (QaL m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2))) = _
  simp_rw [Qdn]
  exact Qcm (fun (x : Fin N) (j : Fin m → Fin (2 ^ B)) =>
    eventIndicator (Qay s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))
lemma Qga {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    cubeAverage (Qaz s B coord test c).indicator =
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator (Qay s coord test c)
          (decodedResidues s B (crtJitterBits s B r j)))) := by
  calc
    _ = uniformAverage (fun z : Fin m → BooleanCube B =>
        (Qaz s B coord test c).indicator (QaL m B z)) :=
      (Qcl (QaL m B)
        (Qaz s B coord test c).indicator).symm
    _ = uniformAverage (fun r : ∀ i, ZMod (s i) =>
        uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
          (Qaz s B coord test c).indicator
            (QaL m B (crtJitterBits s B r j)))) :=
      (Qdf s B _).symm
    _ = _ := by simp_rw [Qdn]
theorem Qai.QgL (hBraverman : Qai) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n), c.depth ≤ 20 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log
          (((Qaz s B coord test c).size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N =>
              eventIndicator (Qay s coord test c)
                (fun i => (a + x.val : ZMod (s i)))) -
            uniformAverage (eventIndicator (Qay s coord test c))| ≤
              2 * (∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ)) + 3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBraverman.Qgb
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop n coord test c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdepth : (Qaz s B coord test c).depth ≤ 22 :=
    (Qf6 (B := B) s coord test c).trans (by omega)
  have hmiddle := hcompare m B hn s hcop (Qaz s B coord test c)
    hdepth ε hε hεmax t ht a N hN M A hM hs hA
  rw [Qf8, Qga] at hmiddle
  have hleft := Qdl (B := B) s (Qay s coord test c)
    (fun x : Fin N => fun i => (a + x.val : ZMod (s i)))
  have hright := Qdl (B := B) s (Qay s coord test c)
    (fun r : ∀ i, ZMod (s i) => r)
  let I := uniformAverage (fun x : Fin N =>
    eventIndicator (Qay s coord test c) (fun i => (a + x.val : ZMod (s i))))
  let J := uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
    eventIndicator (Qay s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j))))
  let U := uniformAverage (fun r : ∀ i, ZMod (s i) =>
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (Qay s coord test c)
        (decodedResidues s B (crtJitterBits s B r j))))
  let V := uniformAverage (eventIndicator (Qay s coord test c))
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
lemma QbO (p q : ℕ) (hpq : p < q) (c : ℝ) :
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
lemma Qgm :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ →
      ∀ S : ℝ, S ≤ Real.exp (L ^ 6) →
      (1 + (2 : ℝ) ^ B * (1 + B)) * S ≤ Real.exp (L ^ 17) := by
  filter_upwards [eventually_ge_atTop 1,
    QbO 15 17 (by norm_num) 7] with L hL hpow B hB S hS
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
lemma Qgk :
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
lemma Qgl (K C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ S : ℝ, 1 ≤ S → S ≤ Real.exp (L ^ 17) →
      (K : ℝ) * (Real.log (S / Real.exp (-(L ^ 11)))) ^ C ≤
        (⌈L ^ (17 * C + 1)⌉₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    QbO (17 * C) (17 * C + 1) (by omega) ((K : ℝ) * 2 ^ C)]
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
lemma Qgn (T A : ℕ) (hT : 10 ≤ T) (hA : T + 1 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ t n N : ℕ, t = ⌈L ^ T⌉₊ →
      (n : ℝ) ≤ Real.exp (2 * L) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ((Real.exp L) ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤
        Real.exp (-(L ^ 11)) := by
  filter_upwards [eventually_ge_atTop 1,
    QbO (T + 1) A hA 20] with L hL hpower t n N ht hn hN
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
lemma QgE :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ → ∀ D : ℝ,
      D ≤ Real.exp (3 * L) →
      2 * D / (2 : ℝ) ^ B + 3 * Real.exp (-(L ^ 11)) / 2 +
        Real.exp (-(L ^ 11)) ≤ Real.exp (-(L ^ 10)) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 4,
    QbO 11 15 (by norm_num) (6 / Real.log (2 : ℝ))]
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
lemma Qgx (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 5) * Real.exp (-(L ^ 10)) ≤ Real.exp (-(L ^ 9)) := by
  filter_upwards [eventually_ge_atTop 1,
    QbO 9 10 (by norm_num) (C + 1)] with L hL hpower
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
theorem Qai.Qgw (hBr : Qai) :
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
          eventIndicator (Qay s coord test c)
            (fun i => (a + x.val : ZMod (s i)))) -
        uniformAverage (eventIndicator (Qay s coord test c))| ≤
          Real.exp (-(L ^ 10)) := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBr.QgL
  let T := 17 * C + 1
  let A := T + 1002
  refine ⟨A, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), Qgm,
    Qgk, Qgl K C,
    Qgn T A (by omega) (by omega),
    QgE] with L hL hsize hbits hbr hfourier herr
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
  have hBsize0 : ((Qaz s B coord test c).size : ℝ) ≤
      (1 + (2 : ℝ) ^ B * (1 + B)) * c.size := by
    exact_mod_cast Qf9 (B := B) s coord test c
  have hBsize : ((Qaz s B coord test c).size : ℝ) ≤ Real.exp (L ^ 17) :=
    hBsize0.trans (hsize B rfl c.size hcsize)
  have hBsizeone : (1 : ℝ) ≤ (Qaz s B coord test c).size := by
    exact_mod_cast (Qaz s B coord test c).size_pos
  have ht := hbr (Qaz s B coord test c).size hBsizeone hBsize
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
theorem Qai.Qgy
    (hBr : Qai) (C : ℝ) (hC : 0 ≤ C) :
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
          eventIndicator (Qay s coord test (c i))
            (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage (fun r => ∑ i, coeff i *
          eventIndicator (Qay s coord test (c i)) r)| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hevent⟩ := hBr.Qgw
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent, Qgx C hC] with L hevent herror
  intro m s _ hm hmexp hcop hs ι _ n coord test c coeff hc hsize hcoeff a N hN
  have hb := Qjj
    (fun i (x : Fin N) => eventIndicator (Qay s coord test (c i))
      (fun j => (a + x.val : ZMod (s j))))
    (fun i r => eventIndicator (Qay s coord test (c i)) r)
    coeff (Real.exp (-(L ^ 10)))
    (fun i => hevent m s hm hmexp hcop hs n coord test (c i) (hc i) (hsize i) a N hN)
  exact hb.trans ((mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans herror)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QjD {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (F : (∀ i, ZMod (p i)) → ℝ) :
    (FiniteLaw.independent (fun i => Qah B (p i) (hp i) (hpB i))).average
      (fun x => F (fun i => (x i).val)) = uniformAverage F := by
  let μ := FiniteLaw.independent (fun i => Qah B (p i) (hp i) (hpB i))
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
    rw [FiniteLaw.QcA
      (fun i => Qah B (p i) (hp i) (hpB i))
      (fun i (x : Fin B) => (x.val : ZMod (p i)) = y i)]
    apply prod_congr rfl
    intro i _
    exact Qcn B (p i) (hp i) (hpB i) (y i)
  simp only [hprob, uniformAverage, Fintype.card_pi, ZMod.card, Nat.cast_prod,
    div_eq_mul_inv, ← prod_inv_distrib, ← mul_sum]
  ring
local instance QjV {h J M : ℕ} (data : Qab h J M)
    (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
end TPC
end OAI
namespace OAI
namespace TPC
theorem QiF (pairs : Finset (ℕ × ℕ)) (h s M : ℕ) (L : ℝ)
    (hL : 110 ≤ L) (hs : (s : ℝ) ≤ L) (hM : (M : ℝ) ≤ L ^ (2 : ℕ))
    (hpairs : (pairs.card : ℝ) ≤ Real.exp (101 * L))
    (hcap : ∀ dq ∈ pairs, (dq.2 * dq.1).primeFactors.card ≤ M) :
    ((Qbh pairs h s).size : ℝ) ≤ Real.exp (104 * L ^ (2 : ℕ)) := by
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
  have hraw := QiE pairs h s M hcap
  have hraw' : ((Qbh pairs h s).size : ℝ) ≤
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
def relabel {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i b => .literal (f i) b) c
lemma relabel_eval {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) (x : BooleanCube m) :
    (relabel f c).eval x = c.eval (fun i => x (f i)) :=
  substitute_eval _ (fun x i => x (f i)) (fun _ _ _ => rfl) c x
lemma relabel_depth {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) :
    (relabel f c).depth ≤ c.depth := by
  simpa only [relabel, Nat.add_zero] using Qef (fun i b => literal (f i) b)
    (d := 0) (fun _ _ => Nat.le_refl 0) c
lemma relabel_size {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) :
    (relabel f c).size ≤ c.size := by
  simpa only [relabel, Nat.one_mul] using substitute_size (fun i b => literal (f i) b)
    (K := 1) (by omega) (fun _ _ => Nat.le_refl 1) c
noncomputable def conjunction {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : AC0Circuit n :=
  .andGate (fun i : Fin (Fintype.card ι) => c ((Fintype.equivFin ι).symm i))
lemma Qcw {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) (x : BooleanCube n) :
    (conjunction c).eval x = true ↔ ∀ i, (c i).eval x = true := by
  simp only [conjunction, eval, decide_eq_true_eq]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h ((Fintype.equivFin ι) i)
  · intro h i
    exact h _
lemma Qcv {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → AC0Circuit n) (hc : ∀ i, (c i).depth ≤ d) :
    (conjunction c).depth ≤ d + 1 := by
  simp only [conjunction, depth]
  have hh : (univ.sup fun i : Fin (Fintype.card ι) =>
      (c ((Fintype.equivFin ι).symm i)).depth) ≤ d :=
    Finset.sup_le (fun i _ => hc _)
  omega
lemma Qcx {ι : Type*} [Fintype ι] {n : ℕ}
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
noncomputable def Qat (P : Finset ℕ) : Fin (Fintype.card P) → ℕ :=
  fun i => ((Fintype.equivFin P).symm i).val
noncomputable def QaR (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) : Fin n → Fin (Fintype.card P) :=
  fun i => (Fintype.equivFin P) (literal i).1
noncomputable def QbU (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n)
    (z : ZMod (Qat P (QaR P literal i))) : Bool :=
  decide (z = -((literal i).2 : ZMod (Qat P (QaR P literal i))))
lemma Qig (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n) :
    Qat P (QaR P literal i) = (literal i).1.val := by
  simp [Qat, QaR]
lemma QcI (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (a : ℤ) (i : Fin n) :
    QaF (Qat P) (QaR P literal)
      (QbU P literal) (fun j => (a : ZMod (Qat P j))) i =
      decide (((literal i).1.val : ℤ) ∣ a + (literal i).2) := by
  change decide ((a : ZMod (Qat P (QaR P literal i))) =
    -((literal i).2 : ZMod (Qat P (QaR P literal i)))) = _
  apply Bool.decide_congr
  exact (QbH
    (a : ZMod (Qat P (QaR P literal i)))
    a (literal i).2 rfl).symm.trans (by rw [Qig])
lemma Qch (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin (Fintype.card P)) : (Qat P i).Prime :=
  hP _ ((Fintype.equivFin P).symm i).property
lemma Qih (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Pairwise (fun i j => (Qat P i).Coprime (Qat P j)) := by
  intro i j hij
  apply (Nat.coprime_primes (Qch P hP i)
    (Qch P hP j)).mpr
  intro he
  apply hij
  apply (Fintype.equivFin P).symm.injective
  exact Subtype.ext he
lemma Qif (P : Finset ℕ) (B : ℝ)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ B) (i : Fin (Fintype.card P)) :
    (Qat P i : ℝ) ≤ B := hP _ ((Fintype.equivFin P).symm i).property
lemma QhY (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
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
lemma Qab.prohibited_input_mem {h J M : ℕ}
    (data : Qab h J M) (s : ℕ)
    (i : Qa3 data.pairs h s) : i.2.2.val ∈ data.P ∪ data.Q := by
  apply data.support_subset s i.1
  apply mem_biUnion.mpr
  refine ⟨(decodeStepWord i.1.val).get i.2.1, ?_, i.2.2.property⟩
  exact List.mem_toFinset.mpr (List.get_mem _ _)
noncomputable def Qab.prohibitedLiteral {h J M : ℕ}
    (data : Qab h J M) (s : ℕ)
    (i : Fin (Fintype.card (Qa3 data.pairs h s))) :
    ↥(data.P ∪ data.Q) × ℤ :=
  let v := (QbF data.pairs h s).symm i
  (⟨v.2.2.val, data.prohibited_input_mem s v⟩,
    Qag h ((decodeStepWord v.1.val).take v.2.1.val))
lemma Qab.prohibitedLiteral_integer_input {h J M : ℕ}
    (data : Qab h J M) (s : ℕ) (a : ℤ)
    (i : Fin (Fintype.card (Qa3 data.pairs h s))) :
    QaF (Qat (data.P ∪ data.Q))
      (QaR (data.P ∪ data.Q) (data.prohibitedLiteral s))
      (QbU (data.P ∪ data.Q) (data.prohibitedLiteral s))
      (fun j => (a : ZMod (Qat (data.P ∪ data.Q) j))) i =
      QbY data.pairs h s a i := by
  rw [QcI]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa1 {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    AC0Circuit m :=
  AC0Circuit.conjunction (fun i : Fin 3 =>
    ![QbM qindex S, AC0Circuit.assignmentTerm pindex bits, c] i)
lemma QcS {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (x : BooleanCube m) :
    (Qa1 qindex pindex S bits c).eval x = true ↔
      (∀ r, activeState (fun i => x (qindex r i)) = S r) ∧
      (fun i => x (pindex i)) = bits ∧ c.eval x = true := by
  simp only [Qa1, AC0Circuit.Qcw, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    Qew, AC0Circuit.Qct]
  simp
lemma QjE {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hc : c.depth ≤ 19) :
    (Qa1 qindex pindex S bits c).depth ≤ 20 := by
  apply AC0Circuit.Qcv (d := 19)
  intro i
  fin_cases i
  · exact (Qev qindex S).trans (by norm_num)
  · simp [AC0Circuit.Qc4]
  · exact hc
lemma QjF {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m) :
    (Qa1 qindex pindex S bits c).size =
      3 + R * (1 + n) + t + c.size := by
  simp [Qa1, AC0Circuit.Qcx, Fin.sum_univ_succ,
    Qex, AC0Circuit.Qc5]
  omega
theorem QjJ {R n t m : ℕ} (M : ℕ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (c : AC0Circuit m) (x : BooleanCube m) :
    (if (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
      then f (fun r => activeState (fun i => x (qindex r i))) (fun i => x (pindex i))
      else 0) =
    ∑ b : (Fin R → QaG n M) × BooleanCube t,
      f (fun r => (b.1 r).val) b.2 *
        (Qa1 qindex pindex (fun r => (b.1 r).val) b.2 c).indicator x := by
  by_cases hx : (∀ r, (activeState (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
  · let b₀ : (Fin R → QaG n M) × BooleanCube t :=
      (fun r => ⟨activeState (fun i => x (qindex r i)), QcB.mpr (hx.1 r)⟩,
        fun i => x (pindex i))
    rw [if_pos hx, sum_eq_single b₀]
    · have he := (QcS qindex pindex
        (fun r => (b₀.1 r).val) b₀.2 c x).mpr ⟨fun _ => rfl, rfl, hx.2⟩
      simp only [AC0Circuit.indicator, he, ite_true, mul_one]
      rfl
    · intro b _ hb
      have he : (Qa1 qindex pindex
          (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
        intro he
        obtain ⟨hS, hp, _⟩ := (QcS qindex pindex _ _ c x).mp he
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
    have he : (Qa1 qindex pindex
        (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
      intro he
      obtain ⟨hS, _, hc⟩ := (QcS qindex pindex _ _ c x).mp he
      apply hx
      refine ⟨?_, hc⟩
      intro r
      rw [hS r]
      exact QcB.mp (b.1 r).property
    simp [AC0Circuit.indicator, he]
lemma QjI {R n t M : ℕ}
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ b : (Fin R → QaG n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ C) :
    (∑ b : (Fin R → QaG n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤
        (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R * (2 : ℝ) ^ t * C := by
  calc
    _ ≤ ∑ _b : (Fin R → QaG n M) × BooleanCube t, C :=
      sum_le_sum (fun b _ => hf b)
    _ = ((QaG n M).card : ℝ) ^ R * (2 : ℝ) ^ t * C := by
      simp [BooleanCube, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Qe1 n M) R)
        (by positivity)) hC
end TPC
end OAI
namespace OAI
namespace TPC
lemma QjH {R n t M : ℕ} (L : ℝ)
    (f : (Fin R → Finset (Fin n)) → BooleanCube t → ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2)
    (hf : ∀ b : (Fin R → QaG n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) :
    (∑ b : (Fin R → QaG n M) × BooleanCube t,
      |f (fun r => (b.1 r).val) b.2|) ≤ Real.exp (L ^ 5) := by
  have hLp : 0 ≤ L := by linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ht' : (2 : ℝ) ^ t ≤ Real.exp (L ^ 2) := by
    calc
      _ ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) htwo t
      _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr ht
  apply (QjI f (Real.exp (L ^ 4)) (Real.exp_pos _).le hf).trans
  calc
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 2) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (Qey L n M R hL hn hM hR) ht'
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
lemma QjG {R n t m : ℕ} (L : ℝ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : BooleanCube t) (c : AC0Circuit m)
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2) (hc : (c.size : ℝ) ≤ Real.exp (L ^ 3)) :
    ((Qa1 qindex pindex S bits c).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [QjF]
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
theorem Qai.QgF
    (hBr : Qai) :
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
      (∀ b : (Fin R → QaG n M) × BooleanCube t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := QaF s coord test z
        if (∀ r, (activeState (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => activeState (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hscalar⟩ := hBr.Qgy 1 (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a N hN
  let circuits := fun b : (Fin R → QaG n M) × BooleanCube t =>
    Qa1 qindex pindex (fun r => (b.1 r).val) b.2 c
  let coeff := fun b : (Fin R → QaG n M) × BooleanCube t =>
    f (fun r => (b.1 r).val) b.2
  have hb := hscalar m s hm hmexp hcop hs _ Ninput coord test circuits coeff
    (fun b => QjE qindex pindex _ _ c hc)
    (fun b => QjG L qindex pindex _ _ c (by linarith) hn hR ht hsize)
    (by simpa only [one_mul] using QjH L f hL hn hM hR ht hf)
    a N hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if (∀ r, (activeState (fun i => QaF s coord test z (qindex r i))).card ≤ M) ∧
          c.eval (QaF s coord test z) = true
        then f (fun r => activeState (fun i => QaF s coord test z (qindex r i)))
          (fun i => QaF s coord test z (pindex i)) else 0) =
      ∑ b : (Fin R → QaG n M) × BooleanCube t, coeff b *
        eventIndicator (Qay s coord test (circuits b)) z :=
    QjJ M qindex pindex f c (QaF s coord test z)
  dsimp only
  simpa only [← hexpand] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
local instance QjR {h J M : ℕ} (data : Qab h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (Qat (data.P ∪ data.Q) i) :=
  ⟨(Qch _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
lemma Qab.residue_average_canonical {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (F : (∀ i, ZMod (Qat (data.P ∪ data.Q) i)) → ℝ) :
    (data.residueLaw B hB).average
      (fun x => F (fun i => (x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val)) =
      uniformAverage F := by
  unfold Qab.residueLaw
  rw [FiniteLaw.QdE (Fintype.equivFin ↥(data.P ∪ data.Q)).symm]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact QjD B (Qat (data.P ∪ data.Q))
    (fun i => (data.prime _).pos) (fun i => hB _ ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i).property) F
lemma Qab.canonical_origin {h J M B : ℕ}
    (data : Qab h J M) (x : ↥(data.P ∪ data.Q) → Fin B) :
    (fun i => (data.residueOrigin x : ZMod (Qat (data.P ∪ data.Q) i))) =
      (fun i => ((x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val :
        ZMod (Qat (data.P ∪ data.Q) i))) := by
  funext i
  exact data.QbG x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa9 (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) : Fin B :=
  ⟨((x.val : ZMod p) + (c : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩
lemma Qeh (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) :
    ((Qa9 B p hpB c x).val : ZMod p) = (x.val : ZMod p) + (c : ZMod p) := by
  exact ZMod.natCast_zmod_val _
theorem QjC (B p : ℕ) [NeZero p] (hp : 0 < p) (hpB : p ≤ B)
    (c : ℤ) (y : Fin B) :
    (Qah B p hp hpB).probability
      (fun x => Qa9 B p hpB c x = y) =
      (Qah B p hp hpB).weight y := by
  by_cases hy : y.val < p
  · have he (x : Fin B) : Qa9 B p hpB c x = y ↔
        (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p) := by
      rw [eq_sub_iff_add_eq]
      constructor
      · intro hxy
        rw [← Qeh B p hpB c x, hxy]
      · intro hxy
        apply Fin.ext
        have hv := congrArg ZMod.val hxy
        simpa only [Qa9, ZMod.val_natCast_of_lt hy] using hv
    have heq : (fun x => Qa9 B p hpB c x = y) =
        (fun x : Fin B => (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p)) :=
      funext (fun x => propext (he x))
    rw [heq, Qcn, QcR B p hp hpB y hy]
  · have hn (x : Fin B) : Qa9 B p hpB c x ≠ y := by
      intro hxy
      have hx : (Qa9 B p hpB c x).val < p := ZMod.val_lt _
      exact hy (hxy ▸ hx)
    simp [FiniteLaw.probability, FiniteLaw.average, hn, Qah, hy]
theorem Qg0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B) (c : ℤ)
    (f : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => Qah B (p i) (hp i) (hpB i))).average
      (fun x => f (fun i => Qa9 B (p i) (hpB i) c (x i))) =
    (FiniteLaw.independent (fun i => Qah B (p i) (hp i) (hpB i))).average f := by
  exact FiniteLaw.QdC _ _ _
    (fun i y => QjC B (p i) (hp i) (hpB i) c y) f
theorem Qab.residue_average_translate {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : ℤ → ℝ)
    (hf : ∀ n m, (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
      f n = f m) (c : ℤ) :
    (data.residueLaw B hB).average (fun x => f (data.residueOrigin x + c)) =
      (data.residueLaw B hB).average (fun x => f (data.residueOrigin x)) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  let translate (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :=
    Qa9 B p.val (hB _ p.property) c (x p)
  calc
    _ = (data.residueLaw B hB).average (fun x => f (data.residueOrigin (translate x))) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      apply hf
      intro p
      rw [Int.cast_add, data.QbG, data.QbG]
      exact (Qeh B p.val (hB _ p.property) c (x p)).symm
    _ = _ := Qg0 B (fun p : ↥(data.P ∪ data.Q) => p.val)
      (fun p => (data.prime p).pos) (fun p => hB _ p.property) c
      (fun x => f (data.residueOrigin x))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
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
  exact (data.Qcz s B x n hn).symm.trans
    (data.Qcz s B x m (fun p => (hnm p).symm.trans (hn p)))
end TPC
end OAI
namespace OAI
namespace TPC
lemma QcM (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    ((Qad W L + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ 101 * Real.log L ∧
      (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hcount := QcK W L (by linarith) hL
  have hprod : (Qad W L : ℝ) ≤ Qad W L * (6 * W) := by
    have hb := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ Qad W L by positivity)
    nlinarith
  have hj : (Qad W L : ℝ) ≤ Real.log L := by
    nlinarith
  have hm : (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := Nat.floor_le (by positivity)
  refine ⟨?_, hm⟩
  push_cast
  linarith
lemma Qd3 (L : ℝ) (hL : 1 ≤ L) :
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
noncomputable def Qbc (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    Qab h (Qad W L) ⌊100 * Real.log L⌋₊ :=
  Qbv h (Qad W L) ⌊100 * Real.log L⌋₊ E
    (L ^ (199 / 200 : ℝ)) W L eligible
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW) hE
lemma Qcu (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    ∀ p ∈ (Qbc h E W L eligible hL hW hE).P ∪
      (Qbc h E W L eligible hL hW hE).Q, p ≤ ⌊Real.exp L⌋₊ :=
  fun _ hp => QeN h _ _ E _ W L eligible _ _ hE
    (QcL W L (zero_lt_one.trans_le hW) hL) hp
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
lemma Qhv {L η : ℝ} {d q : ℕ}
    (hη : 0 < η) (hηone : η ≤ 1) (he : Qb2 L η d q) :
    d * q ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  by_cases hz : d * q = 0
  · simp [hz]
  let j := paddingBin η 0 (Real.log (d * q : ℕ))
  have hj := (Qhk L η j hη).mp he.2
  have hx := (Qht η 0 (Real.log (d * q : ℕ)) j hη).mp rfl
  simp only [add_zero] at hx
  have hu : Real.log (d * q : ℕ) ≤ 100 * L + 1 := by
    nlinarith [hj.2, hx.2]
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hp : (0 : ℝ) < (d * q : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hu
lemma QeM (h J M : ℕ) (E : Finset ℕ)
    (A W L η : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1)
    (he : ∀ d q, eligible d q → Qb2 L η d q) :
    ((Qbv h J M E A W L eligible hA hW hE).pairs.card : ℝ) ≤
      Real.exp (101 * L) := by
  let data := Qbv h J M E A W L eligible hA hW hE
  have hb : data.pairs.card ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply data.pairs_card_le
    intro dq hdq
    have hm := (Qc3 h J M E A W L eligible hA hW hE
      dq.1 dq.2).mp hdq
    exact Qhv hη hηone (he _ _ hm.2.2.2)
  have hbr : (data.pairs.card : ℝ) ≤ (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) := by exact_mod_cast hb
  exact (hbr.trans (Nat.floor_le (Real.exp_pos _).le)).trans
    (Real.exp_le_exp.mpr (by linarith))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace AC0Circuit
end AC0Circuit
noncomputable def Qbq {n : ℕ} (S : Finset (Fin n)) : AC0Circuit n :=
  AC0Circuit.conjunction (fun i : S => .literal i.val true)
lemma QfW {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    (Qbq S).eval x = true ↔ S ⊆ activeState x := by
  rw [Qbq, AC0Circuit.Qcw]
  simp only [AC0Circuit.eval, ite_true]
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ i, h ⟨i, hi⟩⟩
  · intro h i
    exact (mem_filter.mp (h i.property)).2
lemma QfV {n : ℕ} (S : Finset (Fin n)) :
    (Qbq S).depth ≤ 1 :=
  AC0Circuit.Qcv _ (fun _ => Nat.le_refl 0)
lemma QfX {n : ℕ} (S : Finset (Fin n)) :
    (Qbq S).size = 1 + S.card := by
  simp [Qbq, AC0Circuit.Qcx, AC0Circuit.size]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QbW (U S : Finset ℕ) (hS : S ⊆ U) :
    Fin (Fintype.card S) → Fin (Fintype.card U) :=
  fun i => (Fintype.equivFin U)
    ⟨((Fintype.equivFin S).symm i).val, hS ((Fintype.equivFin S).symm i).property⟩
lemma QcJ (U S : Finset ℕ) (hS : S ⊆ U)
    (i : Fin (Fintype.card S)) :
    ((Fintype.equivFin U).symm (QbW U S hS i)).val =
      ((Fintype.equivFin S).symm i).val := by
  simp only [QbW, Equiv.symm_apply_apply]
noncomputable def primeSiteBits (U : Finset ℕ) (n : ℤ) :
    BooleanCube (Fintype.card U) :=
  fun i => decide ((((Fintype.equivFin U).symm i).val : ℤ) ∣ n)
lemma Qio (U Q : Finset ℕ) (hQU : Q ⊆ U)
    (hQ : ∀ p ∈ Q, p.Prime) (q : ℕ) (hq : q ∈ Qak Q) (n : ℤ) :
    (∀ i : Fin (Fintype.card q.primeFactors),
      primeSiteBits U n (QbW U q.primeFactors
        ((Qb1 Q hQ hq).trans hQU) i) = true) ↔
      (q : ℤ) ∣ n := by
  rw [← QdU Q hQ n q hq, Qcc]
  constructor
  · intro hb p hp
    let i := (Fintype.equivFin q.primeFactors) ⟨p, hp⟩
    have hi := hb i
    simp only [primeSiteBits, QcJ, i, Equiv.symm_apply_apply,
      decide_eq_true_eq] at hi
    exact mem_filter.mpr ⟨Qb1 Q hQ hq hp, hi⟩
  · intro hb i
    have hh := hb ((Fintype.equivFin q.primeFactors).symm i).property
    simpa only [primeSiteBits, QcJ, decide_eq_true_eq] using (mem_filter.mp hh).2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qa0 {t : ℕ} (p : Fin t → ℕ) (r : ℕ)
    (bits : BooleanCube t) : ℝ :=
  (4 : ℝ) ^ r * ∏ i, ((if bits i then 1 else 0) + 1 / (p i : ℝ))
lemma QhO {t : ℕ} (p : Fin t → ℕ) (r : ℕ)
    (bits : BooleanCube t) : 0 ≤ Qa0 p r bits := by
  apply mul_nonneg (pow_nonneg (by norm_num) _)
  apply prod_nonneg
  intro i _
  split_ifs <;> positivity
lemma QhM {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, 1 ≤ p i) (r : ℕ) (bits : BooleanCube t) :
    Qa0 p r bits ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ t := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  calc
    _ ≤ ∏ _i : Fin t, (2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro i _
        split_ifs <;> positivity
      · intro i _
        have hpi : (1 : ℝ) ≤ p i := by exact_mod_cast hp i
        have hi : 1 / (p i : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hpi
        split_ifs <;> linarith
    _ = _ := by simp
lemma QhN {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, 1 ≤ p i) (r : ℕ) (L : ℝ)
    (hL : 4800 ≤ L) (ht : (t : ℝ) ≤ L ^ 2)
    (hr : (r : ℝ) ≤ 100 * Real.log L) (bits : BooleanCube t) :
    |Qa0 p r bits| ≤ Real.exp (L ^ 4) := by
  rw [abs_of_nonneg (QhO p r bits)]
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ t := QhM p hp r bits
    _ ≤ (Real.exp 4) ^ r * (Real.exp 2) ^ t :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h4 r)
        (pow_le_pow_left₀ (by norm_num) h2 t) (by positivity) (by positivity)
    _ = Real.exp ((r : ℝ) * 4 + (t : ℝ) * 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hquad := mul_nonneg hL0 (show 0 ≤ L - 400 by linarith)
      have hfour := mul_nonneg (sq_nonneg L) (show 0 ≤ L ^ 2 - 3 by nlinarith)
      nlinarith
lemma QhL {t : ℕ} (S : Finset ℕ) (e : Fin t ≃ S)
    (r : ℕ) (n : ℤ) :
    Qa0 (fun i => (e i).val) r (fun i => decide (((e i).val : ℤ) ∣ n)) =
      (4 : ℝ) ^ r * Qaj S n := by
  unfold Qa0 Qaj
  simp only [decide_eq_true_eq]
  congr 1
  rw [← prod_coe_sort S (fun p : ℕ => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ))]
  exact e.prod_comp (fun p : S =>
    (if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p.val : ℝ))
theorem Qai.Qgp
    (hBr : Qai) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (t r Ninput : ℕ) (p : Fin t → ℕ),
      (∀ i, 1 ≤ p i) → (t : ℝ) ≤ L ^ 2 → (r : ℝ) ≤ 100 * Real.log L →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (pindex : Fin t → Fin Ninput)
        (c : AC0Circuit Ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := QaF s coord test z
        Qa0 p r (fun i => bits (pindex i)) * c.indicator bits
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.QgF
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro m s _ hm hmexp hcop hs t r Ninput p hp ht hr coord test pindex c hc hsize a N hN
  let qindex : Fin 0 → Fin 0 → Fin Ninput := fun i => Fin.elim0 i
  let f : (Fin 0 → Finset (Fin 0)) → BooleanCube t → ℝ :=
    fun _ bits => Qa0 p r bits
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hh := hb m s hm hmexp hcop hs 0 0 t Ninput 0
    (by simpa only [Nat.cast_zero] using (Real.exp_pos L).le)
    (by simpa only [Nat.cast_zero] using hlog)
    (by simp only [Nat.cast_zero]; linarith) ht coord test qindex pindex f c
    (fun b => QhN p hp r L hL ht hr b.2) hc hsize a N hN
  have he (z : ∀ j, ZMod (s j)) :
      (if (∀ i : Fin 0, (activeState (fun j => QaF s coord test z
          (qindex i j))).card ≤ 0) ∧ c.eval (QaF s coord test z) = true
        then f (fun i => activeState (fun j => QaF s coord test z (qindex i j)))
          (fun i => QaF s coord test z (pindex i)) else 0) =
      Qa0 p r (fun i => QaF s coord test z (pindex i)) *
        c.indicator (QaF s coord test z) := by
    simp only [Fin.forall_fin_zero, true_and, f, AC0Circuit.indicator]
    split_ifs <;> simp
  dsimp only at hh ⊢
  simpa only [he] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qai.Qgo
    (hBr : Qai) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : Qab h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (r ninput : ℕ), (r : ℝ) ≤ 100 * Real.log L →
      ∀ (literal : Fin ninput → ↥(data.P ∪ data.Q) × ℤ)
        (index : Fin (Fintype.card S) → Fin ninput) (site : ℤ),
      (∀ i, (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site) →
      ∀ (c : AC0Circuit ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ (bad : ℤ → Prop),
      (∀ n, c.eval (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) = true ↔
        bad n) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => (4 : ℝ) ^ r * Qaj S (n + site) *
        if bad n then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.Qgp
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL S hS hSL r ninput hr literal index site hindex
    c hc hsize bad hbad a N hN
  let primes := data.P ∪ data.Q
  let modulus := Qat primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨(Qch primes (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let p : Fin (Fintype.card S) → ℕ := fun i => (e i).val
  let F := fun z : ∀ i, ZMod (modulus i) =>
    let bits := QaF modulus (QaR primes literal)
      (QbU primes literal) z
    Qa0 p r (fun i => bits (index i)) * c.indicator bits
  let cost := fun n : ℤ => (4 : ℝ) ^ r * Qaj S (n + site) *
    if bad n then 1 else 0
  have hp (i : Fin (Fintype.card S)) : 1 ≤ p i :=
    (data.prime ⟨p i, hS (e i).property⟩).one_lt.le
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hh := QhY primes (fun p hp => data.prime ⟨p, hp⟩) B hB
    have hh' : (primes.card : ℝ) ≤ B := by exact_mod_cast hh
    simpa only [Fintype.card_coe] using hh'.trans hBL
  have hm : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod (i : Fin (Fintype.card primes)) : (modulus i : ℝ) ≤ Real.exp L :=
    Qif primes (Real.exp L)
      (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL) i
  have hh := hb (Fintype.card primes) modulus hm (by linarith)
    (Qih primes (fun p hp => data.prime ⟨p, hp⟩)) hmod
    (Fintype.card S) r ninput p hp (by simpa only [Fintype.card_coe] using hSL) hr
    (QaR primes literal) (QbU primes literal) index c
    hc hsize a N hN
  change |uniformAverage (fun x : Fin N => F (fun i => (a + x.val : ZMod (modulus i)))) -
    uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hh
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) = cost n := by
    let bits := QaF modulus (QaR primes literal)
      (QbU primes literal) (fun i => (n : ZMod (modulus i)))
    have hall : bits = fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2) := by
      funext i
      exact QcI primes literal n i
    have hbits (i : Fin (Fintype.card S)) : bits (index i) =
        decide ((p i : ℤ) ∣ n + site) := by
      rw [hall]
      simp only [(hindex i).1, (hindex i).2, p, e]
    have hgate : c.indicator bits = if bad n then 1 else 0 := by
      have heval : c.eval bits = true ↔ bad n := by
        simpa only [hall] using hbad n
      simp only [AC0Circuit.indicator, heval]
    change Qa0 p r (fun i => bits (index i)) * c.indicator bits = cost n
    simp only [hbits, hgate]
    rw [QhL S e r (n + site)]
  have hmodel : (data.residueLaw B hB).average (fun x => cost (data.residueOrigin x)) =
      uniformAverage F := by
    rw [← data.residue_average_canonical hB F]
    apply congrArg (data.residueLaw B hB).average
    funext x
    rw [← hF, data.canonical_origin]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : Fin N => cost (a + x.val)) =
      (fun x : Fin N => F (fun i => (a + x.val : ZMod (modulus i)))) := by
    funext x
    simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add] using (hF (a + x.val)).symm
  rw [hsample]
  exact hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qdx {ι : Type*} (I : Finset ι) (f g ε : ι → ℝ)
    (h : ∀ i ∈ I, |f i - g i| ≤ ε i) :
    |(∑ i ∈ I, f i) - ∑ i ∈ I, g i| ≤ ∑ i ∈ I, ε i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qbi {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) : AC0Circuit m :=
  AC0Circuit.conjunction (fun b : Bool => if b then c.relabel index else
    (Qbq univ).relabel qindex)
lemma QiH {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (x : BooleanCube m) :
    (Qbi c index qindex).eval x = true ↔
      (∀ i, x (qindex i) = true) ∧ c.eval (fun i => x (index i)) = true := by
  rw [Qbi, AC0Circuit.Qcw]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true,
    AC0Circuit.relabel_eval, QfW]
  have he : (univ : Finset (Fin t)) ⊆ activeState (fun i => x (qindex i)) ↔
      ∀ i, x (qindex i) = true := by
    simp only [subset_iff, mem_univ, activeState, mem_filter, true_and, forall_const]
  rw [he]
lemma QiG {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (hc : c.depth ≤ 2) :
    (Qbi c index qindex).depth ≤ 3 := by
  apply AC0Circuit.Qcv
  intro b
  cases b
  · exact (AC0Circuit.relabel_depth _ _).trans ((QfV _).trans (by omega))
  · exact (AC0Circuit.relabel_depth _ _).trans hc
lemma QiI {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) :
    (Qbi c index qindex).size ≤ 2 + t + c.size := by
  rw [Qbi, AC0Circuit.Qcx]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  have hq := AC0Circuit.relabel_size qindex (Qbq (univ : Finset (Fin t)))
  have hp := AC0Circuit.relabel_size index c
  simp only [QfX, card_univ, Fintype.card_fin] at hq
  omega
lemma QiJ {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (L : ℝ)
    (hL : 4800 ≤ L) (ht : (t : ℝ) ≤ 100 * Real.log L)
    (hc : (c.size : ℝ) ≤ Real.exp (104 * L ^ 2)) :
    ((Qbi c index qindex).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hraw : ((Qbi c index qindex).size : ℝ) ≤ 2 + t + c.size := by
    exact_mod_cast QiI c index qindex
  have hsmall : 2 + (t : ℝ) ≤ Real.exp (104 * L ^ 2) := by
    have he := Real.add_one_le_exp (104 * L ^ 2)
    nlinarith [sq_nonneg (L - 1)]
  calc
    _ ≤ 2 * Real.exp (104 * L ^ 2) := by linarith
    _ ≤ Real.exp (1 + 104 * L ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have hh := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 105 by linarith)
      nlinarith)
theorem Qai.Qgr
    (hBr : Qai) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B s cap : ℕ) (data : Qab h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ Qak data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => QaC q * Qaj S (n + site) *
        if (q : ℤ) ∣ n + site ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + site) then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.Qgo
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro h J M B s cap data hB hpool hBL hs hcap hpair hdegree S hS hSL q hq hqdegree site a N hN
  let U := data.P ∪ data.Q
  let n := Fintype.card (Qa3 data.pairs h s)
  let I := Fin n ⊕ Fin (Fintype.card U)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let cindex : Fin n → Fin (Fintype.card I) := fun i => e (Sum.inl i)
  let uindex : Fin (Fintype.card U) → Fin (Fintype.card I) := fun i => e (Sum.inr i)
  let literal : Fin (Fintype.card I) → U × ℤ := fun i =>
    Sum.elim (fun j => ((data.prohibitedLiteral s j).1, site + (data.prohibitedLiteral s j).2))
      (fun j => ((Fintype.equivFin U).symm j, site)) (e.symm i)
  let index : Fin (Fintype.card S) → Fin (Fintype.card I) :=
    fun i => uindex (QbW U S hS i)
  let qindex : Fin (Fintype.card q.primeFactors) → Fin (Fintype.card I) :=
    fun i => uindex (QbW U q.primeFactors
      ((Qb1 data.Q data.primeQ hq).trans subset_union_right) i)
  let c := Qbi (Qbh data.pairs h s) cindex qindex
  let bad := fun n : ℤ => (q : ℤ) ∣ n + site ∧
    ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + site)
  have hindex (i : Fin (Fintype.card S)) :
      (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site := by
    simp only [literal, index, uindex, Equiv.symm_apply_apply, Sum.elim_inr]
    exact ⟨QcJ U S hS i, trivial⟩
  have hbad (n0 : ℤ) : c.eval
      (fun i => decide (((literal i).1.val : ℤ) ∣ n0 + (literal i).2)) = true ↔ bad n0 := by
    rw [QiH]
    have hqbits : (∀ i, decide (((literal (qindex i)).1.val : ℤ) ∣
        n0 + (literal (qindex i)).2) = true) ↔ (q : ℤ) ∣ n0 + site := by
      simpa only [literal, qindex, uindex, Equiv.symm_apply_apply, Sum.elim_inr,
        primeSiteBits] using
        Qio U data.Q subset_union_right data.primeQ q hq (n0 + site)
    have hcbits : (fun i => decide (((literal (cindex i)).1.val : ℤ) ∣
        n0 + (literal (cindex i)).2)) = QbY data.pairs h s (n0 + site) := by
      funext i
      have hi := data.prohibitedLiteral_integer_input s (n0 + site) i
      rw [QcI] at hi
      simpa only [literal, cindex, Equiv.symm_apply_apply, Sum.elim_inl, add_assoc] using hi
    rw [hqbits, hcbits, QiB data.pairs h s (n0 + site) data.Qel]
  have hsize : (c.size : ℝ) ≤ Real.exp (L ^ 3) := by
    apply QiJ _ _ _ L hL
    · simpa only [Fintype.card_coe] using hqdegree
    · exact QiF data.pairs h s cap L (by linarith)
        hs hcap hpair hdegree
  have hc : c.depth ≤ 19 :=
    (QiG _ _ _ (QiC data.pairs h s)).trans (by omega)
  have hh := hb h J M B data hB hpool hBL S hS hSL q.primeFactors.card
    (Fintype.card I) hqdegree literal index site hindex c hc hsize bad hbad a N hN
  simpa [QaC, bad] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qir {J : ℕ} (Q : Finset ℕ) (V : Fin J → ℝ)
    (L W : ℝ) (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hQ : (∑ p ∈ Q, 1 / (p : ℝ)) ≤ Real.log L)
    (hV0 : ∀ j, 0 ≤ V j) (hV : ∀ j, V j ≤ 2 * W)
    (hJ : (J : ℝ) * (6 * W) ≤ Real.log L) :
    (∏ q : Q, (1 + 24 / (q.val : ℝ))) *
      (∏ j : Fin J, (4 * (V j) ^ 2 + V j)) ≤ L ^ (25 : ℕ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hQprod : (∏ q : Q, (1 + 24 / (q.val : ℝ))) ≤ Real.exp (24 * Real.log L) := by
    calc
      _ ≤ ∏ q : Q, Real.exp (24 / (q.val : ℝ)) := by
        apply Finset.prod_le_prod
        · intro q _
          positivity
        · intro q _
          simpa only [add_comm] using Real.add_one_le_exp (24 / (q.val : ℝ))
      _ = Real.exp (24 * ∑ p ∈ Q, 1 / (p : ℝ)) := by
        rw [← Real.exp_sum, ← sum_coe_sort Q (fun p : ℕ => 1 / (p : ℝ)), mul_sum]
        congr 1
        apply sum_congr rfl
        intro q _
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hbase : 18 * W ^ 2 ≤ Real.exp (6 * W) := by
    have hE : W ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
    have hE4 : (18 : ℝ) ≤ Real.exp (4 * W) := by
      linarith [Real.add_one_le_exp (4 * W)]
    calc
      _ ≤ Real.exp (4 * W) * (Real.exp W) ^ 2 :=
        mul_le_mul hE4 (pow_le_pow_left₀ (by linarith) hE 2)
          (sq_nonneg W) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
  have hVprod : (∏ j : Fin J, (4 * (V j) ^ 2 + V j)) ≤ Real.exp (Real.log L) := by
    calc
      _ ≤ ∏ _j : Fin J, Real.exp (6 * W) := by
        apply Finset.prod_le_prod
        · intro j _
          exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hV0 j)
        · intro j _
          have hv : 4 * (V j) ^ 2 + V j ≤ 18 * W ^ 2 := by
            have hs := mul_nonneg (hV0 j) (sub_nonneg.mpr (hV j))
            have ht := sq_nonneg (2 * W - V j)
            nlinarith [hV j, hV0 j]
          exact hv.trans hbase
      _ = Real.exp ((J : ℝ) * (6 * W)) := by
        simp only [prod_const, card_univ, Fintype.card_fin]
        rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr hJ
  calc
    _ ≤ Real.exp (24 * Real.log L) * Real.exp (Real.log L) :=
      mul_le_mul hQprod hVprod (prod_nonneg (fun j _ =>
        add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hV0 j))) (Real.exp_pos _).le
    _ = L ^ (25 : ℕ) := by
      rw [← Real.exp_add]
      rw [show 24 * Real.log L + Real.log L = (25 : ℕ) * Real.log L by norm_num; ring]
      rw [Real.exp_nat_mul, Real.exp_log hLp]
namespace FiniteLaw
lemma Qjt {α : Type*} [Fintype α] (μ : FiniteLaw α)
    (f : α → ℝ) (E : α → Prop) :
    (μ.average (fun x => f x * if E x then 1 else 0)) ^ 2 ≤
      μ.average (fun x => (f x) ^ 2) * μ.probability E := by
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun x => μ.weight x * (f x) ^ 2)
    (g := fun x => μ.weight x * if E x then 1 else 0)
    (r := fun x => μ.weight x * (f x * if E x then 1 else 0))
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => mul_nonneg (μ.nonneg x) (by split_ifs <;> norm_num))
    (fun x _ => by split_ifs <;> ring_nf <;> exact le_rfl)
  exact hh
end FiniteLaw
namespace Qab
variable {h J M B : ℕ} (data : Qab h J M)
theorem Qit (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (P : Fin J → Finset ℕ) (hsub : ∀ j, P j ⊆ data.P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (site : ℤ)
    (L W : ℝ) (hL : 1 ≤ L) (hW : 10 ≤ W)
    (hQ : (∑ p ∈ data.Q, 1 / (p : ℝ)) ≤ Real.log L)
    (hV : ∀ j, Qaa (P j) ≤ 2 * W)
    (hJ : (J : ℝ) * (6 * W) ≤ Real.log L) :
    (data.residueLaw B hB).average (fun x =>
      (QaT P data.Q (data.residueOrigin x + site)) ^ 2) ≤ L ^ (25 : ℕ) := by
  apply (data.Qis hB P hsub hdisjoint site).trans
  exact Qir data.Q (fun j => Qaa (P j)) L W
    hL hW hQ (fun j => by unfold Qaa; positivity) hV hJ
end Qab
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qgv (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      (2 * C + 25) * Real.log L + 2 * L ^ (9 / 10 : ℝ) ≤
        (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).bound
    (show 0 < 1 / (8 * (2 * C + 26)) by positivity)
  have hpower := (tendsto_rpow_atTop (y := (19 / 200 : ℝ)) (by norm_num)).eventually
    (eventually_ge_atTop (8 : ℝ))
  filter_upwards [hlog, hpower, eventually_ge_atTop (1 : ℝ)] with L hl hp hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hln : 0 ≤ Real.log L := Real.log_nonneg hL
  have hR : 0 ≤ L ^ (199 / 200 : ℝ) := Real.rpow_nonneg hLp.le _
  rw [Real.norm_eq_abs, abs_of_nonneg hln, Real.norm_eq_abs, abs_of_nonneg hR] at hl
  have hc : (2 * C + 25) * Real.log L ≤ (1 / 8 : ℝ) * L ^ (199 / 200 : ℝ) := by
    calc
      _ ≤ (2 * C + 26) * Real.log L := by nlinarith
      _ ≤ (2 * C + 26) * ((1 / (8 * (2 * C + 26))) * L ^ (199 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp
  have hh := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hLp.le (9 / 10 : ℝ))
  have he : L ^ (9 / 10 : ℝ) * L ^ (19 / 200 : ℝ) = L ^ (199 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he] at hh
  nlinarith
theorem Qgu (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ A x : ℝ, 0 ≤ A → 0 ≤ x →
      A ≤ Real.exp (C * Real.log L) →
      x ^ 2 ≤ L ^ (25 : ℕ) * Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      A * x ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [Qgv C hC, eventually_ge_atTop (1 : ℝ)]
      with L hscale hL
  intro A x hA hx hAbound hxbound
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA2 := pow_le_pow_left₀ hA hAbound 2
  have hh := mul_le_mul hA2 hxbound (sq_nonneg x)
    (sq_nonneg (Real.exp (C * Real.log L)))
  have hL25 : Real.exp ((25 : ℕ) * Real.log L) = L ^ (25 : ℕ) := by
    rw [Real.exp_nat_mul, Real.exp_log hLp]
  have he : (Real.exp (C * Real.log L)) ^ 2 *
      (L ^ (25 : ℕ) * Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) =
        Real.exp ((2 * C + 25) * Real.log L -
          (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
    rw [← Real.exp_nat_mul, ← hL25, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  have hexp := Real.exp_le_exp.mpr
    (show (2 * C + 25) * Real.log L - (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ) ≤
      -(2 * L ^ (9 / 10 : ℝ)) by linarith)
  have hsq : (A * x) ^ 2 ≤ (Real.exp (-L ^ (9 / 10 : ℝ))) ^ 2 := by
    calc
      _ = A ^ 2 * x ^ 2 := mul_pow _ _ _
      _ ≤ Real.exp ((2 * C + 25) * Real.log L -
          (1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := hh
      _ ≤ Real.exp (-(2 * L ^ (9 / 10 : ℝ))) := hexp
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hAx : 0 ≤ A * x := mul_nonneg hA hx
  have hpos := Real.exp_pos (-L ^ (9 / 10 : ℝ))
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qii {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ) (n : ℤ) :
    0 ≤ QaT P Q n := by
  apply mul_nonneg (zero_le_one.trans (Qc0 Q n))
  apply prod_nonneg
  intro j _
  apply add_nonneg (Nat.cast_nonneg _)
  unfold Qaa
  positivity
theorem Qae.Qgg (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 10 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : Qab h (Qad W L) M),
      data.P = QaD E (L ^ (199 / 200 : ℝ)) W (Qad W L) →
      data.Q = Qan E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ),
      (data.residueLaw B hB).average (fun x =>
        (QaT (Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L))
          data.Q (data.residueOrigin x + site)) ^ 2) ≤ L ^ (25 : ℕ) := by
  filter_upwards [hP.Qdq E W (by linarith),
    hP.Qdr E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  intro h M B data hp hqeq hB site
  let J := Qad W L
  let A := L ^ (199 / 200 : ℝ)
  let P := Qaf E A W J
  have hA : 0 ≤ A := Real.rpow_nonneg (by linarith) _
  have hsub (j : Fin J) : P j ⊆ data.P := by
    rw [hp]
    exact Qc8 E A W J j
  have hdisjoint (j l : Fin J) (hne : l ≠ j) : Disjoint (P j) (P l) :=
    Qbo E A W J hA (by linarith) j l hne
  have hV (j : Fin J) : Qaa (P j) ≤ 2 * W := by
    simpa only [P, Qaf, Qbt, A] using (hs.2.2 j.val).2.2
  have hQ : (∑ p ∈ data.Q, 1 / (p : ℝ)) ≤ Real.log L := by
    rw [hqeq, ← Qbt]
    exact hq
  have hJ : (J : ℝ) * (6 * W) ≤ Real.log L := by
    have hj := QcK W L (by linarith) hL
    have hl := Real.log_nonneg hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hj
    linarith
  exact data.Qit hB P hsub hdisjoint site L W hL hW hQ hV hJ
theorem Qae.Qgf (hP : Qae)
    (E : Finset ℕ) (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B : ℕ)
      (data : Qab h (Qad W L) M),
      data.P = QaD E (L ^ (199 / 200 : ℝ)) W (Qad W L) →
      data.Q = Qan E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ)
        (bad : (↥(data.P ∪ data.Q) → Fin B) → Prop),
      (data.residueLaw B hB).probability bad ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ A : ℝ, 0 ≤ A → A ≤ Real.exp (C * Real.log L) →
      A * (data.residueLaw B hB).average (fun x =>
        QaT (Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L))
          data.Q (data.residueOrigin x + site) * if bad x then 1 else 0) ≤
            Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [hP.Qgg E W hW,
    Qgu C hC, eventually_ge_atTop (1 : ℝ)] with L hm hd hL
  intro h M B data hp hq hB site bad hbad A hA hAcap
  let P := Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L)
  let F := fun x : ↥(data.P ∪ data.Q) → Fin B =>
    QaT P data.Q (data.residueOrigin x + site)
  have hF : ∀ x, 0 ≤ F x := fun x => Qii P data.Q _
  have hs := (data.residueLaw B hB).Qjt F bad
  have hL0 : 0 ≤ L := by linarith
  have hmoment : (data.residueLaw B hB).average (fun x => (F x) ^ 2) ≤ L ^ (25 : ℕ) :=
    hm h M B data hp hq hB site
  have hsq := hs.trans (mul_le_mul hmoment hbad
    ((data.residueLaw B hB).Qd5 bad) (by positivity))
  exact hd A _ hA ((data.residueLaw B hB).average_nonneg (fun x =>
    mul_nonneg (hF x) (by split_ifs <;> norm_num))) hAcap hsq
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QhU {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q D : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hD : D ⊆ Qau P)
    (padding : ℕ → Finset ℕ) (hpadding : ∀ d ∈ D, padding d ⊆ Qak Q)
    (n : ℤ) (bad : Prop) :
    (∑ d ∈ D, ∑ q ∈ padding d,
      QaC q * Qaj d.primeFactors n *
        if (q : ℤ) ∣ n ∧ bad then 1 else 0) ≤
      QaT P Q n * if bad then 1 else 0 := by
  by_cases hb : bad
  · simp only [hb, and_true, ite_true, mul_one]
    exact QhV P hprime hdisjoint Q D hQ hD padding hpadding n
  · simp only [hb, and_false, ite_false, mul_zero, sum_const_zero, le_refl]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QbZ {h J M : ℕ}
    (data : Qab h J M) (s : ℕ) (D : Finset ℕ)
    (padding : ℕ → Finset ℕ) (n : ℤ) : ℝ :=
  ∑ d ∈ D, ∑ q ∈ padding d,
    QaC q * Qaj d.primeFactors n *
      if (q : ℤ) ∣ n ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0
lemma Qab.prohibited_probability_translate {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s : ℕ) (site : ℤ) :
    (data.residueLaw B hB).probability (fun x =>
      ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x + site)) =
      (data.residueLaw B hB).probability (data.deletedEvent s B) := by
  let f := fun n : ℤ => if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n
    then (1 : ℝ) else 0
  have hf (n m : ℤ)
      (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) : f n = f m := by
    simp only [f, data.prohibitedSite_congr hB s n m hnm]
  have ht := data.residue_average_translate hB f hf site
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x) ↔
        data.deletedEvent s B x :=
    (data.Qcz s B x (data.residueOrigin x) (data.QbG x)).symm
  simpa [FiniteLaw.probability, f, he] using ht
lemma QiL {h J M : ℕ}
    (data : Qab h J M) (s : ℕ) (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (D : Finset ℕ) (hD : D ⊆ Qau P)
    (padding : ℕ → Finset ℕ) (hpadding : ∀ d ∈ D, padding d ⊆ Qak data.Q)
    (n : ℤ) :
    QbZ data s D padding n ≤ QaT P data.Q n *
      if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0 :=
  QhU P hprime hdisjoint data.Q D data.primeQ hD padding hpadding n _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QjA {α ι : Type*} [Fintype α]
    (S : Finset ι) (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, uniformAverage (f i) := by
  unfold uniformAverage
  rw [sum_comm, sum_div]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QhP (S : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ S, (n : ZMod p) = (m : ZMod p)) :
    Qaj S n = Qaj S m := by
  unfold Qaj
  apply prod_congr rfl
  intro p hp
  have he : (p : ℤ) ∣ n ↔ (p : ℤ) ∣ m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]
  simp only [he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qab.prohibited_cost_average_translate {h J M B : ℕ}
    (data : Qab h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hS : S ⊆ data.P ∪ data.Q) (s q : ℕ)
    (hq : q ∈ Qak data.Q) (site : ℤ) :
    (data.residueLaw B hB).average (fun x => QaC q *
      Qaj S (data.residueOrigin x + site) *
        if (q : ℤ) ∣ data.residueOrigin x + site ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x + site)
          then 1 else 0) =
    (data.residueLaw B hB).average (fun x => QaC q *
      Qaj S (data.residueOrigin x) *
        if (q : ℤ) ∣ data.residueOrigin x ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x)
          then 1 else 0) := by
  let F := fun n : ℤ => QaC q * Qaj S n *
    if (q : ℤ) ∣ n ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0
  have hF (n m : ℤ)
      (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) : F n = F m := by
    have hw := QhP S n m (fun p hp => hnm ⟨p, hS hp⟩)
    have hd := Qju data.Q q
      (Qea data.Q data.primeQ hq)
      (Qb1 data.Q data.primeQ hq) n m
      (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
    have hp := data.prohibitedSite_congr hB s n m hnm
    simp only [F, hw, hd, hp]
  exact data.residue_average_translate hB F hF site
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QbJ {h J M : ℕ} (data : Qab h J M)
    (s : ℕ) (D : Finset ℕ) (padding : ℕ → Finset ℕ) (site : ℕ → ℕ → ℤ) (n : ℤ) : ℝ :=
  ∑ d ∈ D, ∑ q ∈ padding d, QaC q *
    Qaj d.primeFactors (n + site d q) *
      if (q : ℤ) ∣ n + site d q ∧
        ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + site d q) then 1 else 0
theorem Qai.QgB
    (hBr : Qai) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B s cap : ℕ) (data : Qab h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      ∀ (D : Finset ℕ),
      (∀ d ∈ D, d.primeFactors ⊆ data.P ∪ data.Q) →
      (∀ d ∈ D, (d.primeFactors.card : ℝ) ≤ L ^ 2) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ Qak data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |(∑ d ∈ D, ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
          QaC q * Qaj d.primeFactors ((a + x.val : ℤ) + site d q) *
            if (q : ℤ) ∣ (a + x.val : ℤ) + site d q ∧
              ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) ((a + x.val : ℤ) + site d q)
              then 1 else 0)) -
        (data.residueLaw B hB).average (fun x =>
          QbZ data s D padding (data.residueOrigin x))| ≤
            (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.Qgr
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B s cap data hB hpool hBL hs hcap hpair hdegree D hD hcard
    padding hpadding hqdegree site a N hN
  let μ := data.residueLaw B hB
  let atom := fun d q n => QaC q * Qaj (Nat.primeFactors d) n *
    if (q : ℤ) ∣ n ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0
  have hpoint (d : ℕ) (hd : d ∈ D) (q : ℕ) (hq : q ∈ padding d) :
      |uniformAverage (fun x : Fin N => atom d q ((a + x.val : ℤ) + site d q)) -
        μ.average (fun x => atom d q (data.residueOrigin x))| ≤ Real.exp (-(L ^ 9)) := by
    have hx := hb h J M B s cap data hB hpool hBL hs hcap hpair hdegree
      d.primeFactors (hD d hd) (hcard d hd) q (hpadding d hd hq) (hqdegree d hd q hq)
      (site d q) a N hN
    dsimp only at hx
    rw [data.prohibited_cost_average_translate hB d.primeFactors (hD d hd) s q
      (hpadding d hd hq) (site d q)] at hx
    exact hx
  have hinner (d : ℕ) (hd : d ∈ D) :
      |(∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
          atom d q ((a + x.val : ℤ) + site d q))) -
        μ.average (fun x => ∑ q ∈ padding d, atom d q (data.residueOrigin x))| ≤
          (padding d).card * Real.exp (-(L ^ 9)) := by
    rw [μ.Qc6]
    simpa only [sum_const, nsmul_eq_mul] using Qdx (padding d)
      (fun q => uniformAverage (fun x : Fin N => atom d q ((a + x.val : ℤ) + site d q)))
      (fun q => μ.average (fun x => atom d q (data.residueOrigin x)))
      (fun _ => Real.exp (-(L ^ 9))) (hpoint d hd)
  have hout := Qdx D
    (fun d => ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
      atom d q ((a + x.val : ℤ) + site d q)))
    (fun d => μ.average (fun x => ∑ q ∈ padding d, atom d q (data.residueOrigin x)))
    (fun d => (padding d).card * Real.exp (-(L ^ 9))) hinner
  rw [← μ.Qc6, ← sum_mul, ← Nat.cast_sum] at hout
  exact hout
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QhF (D : Finset ℕ) (padding : ℕ → Finset ℕ)
    (pairs : Finset (ℕ × ℕ))
    (hp : ∀ d ∈ D, ∀ q ∈ padding d, (d, q) ∈ pairs) :
    (∑ d ∈ D, (padding d).card) ≤ pairs.card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun z : (d : ℕ) × ℕ => (z.1, z.2))
  · intro z hz
    obtain ⟨hd, hq⟩ := mem_sigma.mp hz
    exact hp z.1 hd z.2 hq
  · intro x _ y _ hxy
    exact Sigma.ext (congrArg Prod.fst hxy) (by simpa using congrArg Prod.snd hxy)
theorem Qae.Qgt (hP : Qae)
    (E : Finset ℕ) (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B s : ℕ)
      (data : Qab h (Qad W L) M),
      data.P = QaD E (L ^ (199 / 200 : ℝ)) W (Qad W L) →
      data.Q = Qan E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.residueLaw B hB).probability (data.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ (D : Finset ℕ), D ⊆ Qau
        (Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ Qak data.Q) →
      ∀ (A : ℝ), 0 ≤ A → A ≤ Real.exp (C * Real.log L) → ∀ site : ℤ,
      A * (data.residueLaw B hB).average (fun x =>
        QbZ data s D padding (data.residueOrigin x + site)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [hP.Qgf E W C hW hC,
    eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h M B s data hp hq hB hprob D hD padding hpadding A hA hAcap site
  let P := Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L)
  let bad := fun x : ↥(data.P ∪ data.Q) → Fin B =>
    ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x + site)
  have hpbad : (data.residueLaw B hB).probability bad ≤
      Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
    rw [data.prohibited_probability_translate hB s site]
    exact hprob
  have hrow (x : ↥(data.P ∪ data.Q) → Fin B) :
      QbZ data s D padding (data.residueOrigin x + site) ≤
        QaT P data.Q (data.residueOrigin x + site) * if bad x then 1 else 0 := by
    apply QiL data s P (Qbx E _ W _)
      (Qbo E _ W _ (Real.rpow_nonneg (by linarith) _) (by linarith))
      D hD padding hpadding
  exact (mul_le_mul_of_nonneg_left ((data.residueLaw B hB).average_mono hrow) hA).trans
    (hb h M B data hp hq hB site bad hpbad A hA hAcap)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qab.whole_factor_card_le {h J M : ℕ}
    (data : Qab h J M) (dq : ℕ × ℕ) (hdq : dq ∈ data.pairs) :
    (dq.2 * dq.1).primeFactors.card ≤ J + M := by
  rw [Nat.primeFactors_mul (data.padding_squarefree dq hdq).ne_zero
    (data.tuple_squarefree dq hdq).ne_zero]
  have hc := card_union_le dq.2.primeFactors dq.1.primeFactors
  rw [data.tuple_card dq hdq] at hc
  have hm := data.padding_card dq hdq
  omega
theorem Qae.Qge
    (hP : Qae) (h : ℕ) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (eligible : ℕ → ℕ → Prop),
      let data := Qbc h E W L eligible hL hW hE
      let B := ⌊Real.exp L⌋₊
      let hB := Qcu h E W L eligible hL hW hE
      (data.residueLaw B hB).probability (data.deletedEvent ⌊L ^ (1 / 10 : ℝ)⌋₊ B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
  have hs := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop 1)
  filter_upwards [Qgs 101 (by norm_num),
    hP.Qdp E W hW, hs] with L hd hm hs
  intro hL eligible
  let J := Qad W L
  let M := ⌊100 * Real.log L⌋₊
  let s := ⌊L ^ (1 / 10 : ℝ)⌋₊
  let data := Qbc h E W L eligible hL hW hE
  let B := ⌊Real.exp L⌋₊
  let H := ⌈Real.exp (L ^ (199 / 200 : ℝ))⌉₊
  let hB := Qcu h E W L eligible hL hW hE
  have hspos : 1 ≤ s := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hL) _)).mpr
    simpa only [Nat.cast_one] using hs
  have hsupper : (s : ℝ) ≤ L ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hslots : ((s * (J + M) : ℕ) : ℝ) ≤ 101 * s * Real.log L := by
    have hb := mul_le_mul_of_nonneg_left (QcM W L hW hL).1
      (show (0 : ℝ) ≤ s by positivity)
    push_cast at hb ⊢
    nlinarith
  have hlo (p : ℕ) (hp : p ∈ data.P) : H ≤ p := by
    apply Qfa E (L ^ (199 / 200 : ℝ)) W L J
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
      (QcL W L (zero_lt_one.trans_le hW) hL)
    exact hp
  exact hd h s J M B H data hB hspos hsupper hslots hm.2.2.1 hm.2.2.2.2.1
    hm.2.2.2.2.2 (Nat.le_ceil _) (Qd3 L hL).1
    (Qd3 L hL).2.1 hlo
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qbw (Q : Finset ℕ) (M : ℕ)
    (eligible : ℕ → ℕ → Prop) (d : ℕ) : Finset ℕ :=
  (Qb5 Q M).filter (eligible d)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qai.Qgz
    (hBr : Qai) (hP : Qae) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (E : Finset ℕ) (W C : ℝ),
      10 ≤ W → 0 ≤ C → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B s cap : ℕ) (data : Qab h (Qad W L) M),
      data.P = QaD E (L ^ (199 / 200 : ℝ)) W (Qad W L) →
      data.Q = Qan E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      (data.residueLaw B hB).probability (data.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      (Qad W L : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ Qau
        (Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ Qak data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      (∀ d ∈ D, ∀ q ∈ padding d, (d, q) ∈ data.pairs) →
      ∀ (T : ℝ), 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        QbJ data s D padding site (a + x.val)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) +
            T * data.pairs.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hc⟩ := hBr.QgB
  refine ⟨A, hA, ?_⟩
  intro E W C hW hC
  filter_upwards [hc, hP.Qgt E W C hW hC,
    eventually_ge_atTop (1 : ℝ)] with L hc hm hL
  intro h M B s cap data hp hq hB hpool hBL hs hcap hpair hdegree hprob hJ D hD
    padding hpadding hqdegree hpairs T hT hTcap site a N hN
  let P := Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L)
  have hprime := Qbx E (L ^ (199 / 200 : ℝ)) W (Qad W L)
  have hdisj := Qbo E (L ^ (199 / 200 : ℝ)) W (Qad W L)
    (Real.rpow_nonneg (by linarith) _) (by linarith : 0 ≤ W)
  have hd (d : ℕ) (hd : d ∈ D) := Qci P hprime hdisj (hD hd)
  have hsupport (d : ℕ) (hmem : d ∈ D) : d.primeFactors ⊆ data.P ∪ data.Q := by
    apply (hd d hmem).2.2.trans
    rw [hp]
    exact subset_union_left
  have hcard (d : ℕ) (hmem : d ∈ D) : (d.primeFactors.card : ℝ) ≤ L ^ 2 := by
    rw [(hd d hmem).2.1]
    exact hJ
  have hcompare := hc h (Qad W L) M B s cap data hB hpool hBL hs hcap
    hpair hdegree D hsupport hcard padding hpadding hqdegree site a N hN
  have hcompare' : |uniformAverage (fun x : Fin N =>
      QbJ data s D padding site (a + x.val)) -
        (data.residueLaw B hB).average (fun x =>
          QbZ data s D padding (data.residueOrigin x))| ≤
      (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
    simpa only [QbJ, QjA] using hcompare
  have hmodel := hm h M B s data hp hq hB hprob D hD padding hpadding T hT hTcap 0
  simp only [add_zero] at hmodel
  have hcount : ((∑ d ∈ D, (padding d).card : ℕ) : ℝ) ≤ data.pairs.card := by
    exact_mod_cast QhF D padding data.pairs hpairs
  have hdiff := (le_abs_self _).trans hcompare'
  have hdiffT := mul_le_mul_of_nonneg_left hdiff hT
  have hcountT := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-(L ^ 9))).le) hT
  nlinarith
theorem Qae.QgA
    (hP : Qae) (hBr : Qai) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (h : ℕ) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ (W C : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → Qb2 L η d q) →
      let J := Qad W L
      let P := Qaf E (L ^ (199 / 200 : ℝ)) W J
      let Q := Qan E L
      let M := ⌊100 * Real.log L⌋₊
      let data := Qbc h E W L eligible hL (by linarith) hE
      let padding := Qbw Q M eligible
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        QbJ data ⌊L ^ (1 / 10 : ℝ)⌋₊ (Qau P) padding
          site (a + x.val)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.Qgz hP
  refine ⟨A, hA, ?_⟩
  intro h E hE W C hW hC
  have hWone : 1 ≤ W := by linarith
  have hb := hb E W C hW hC
  filter_upwards [hb, hP.Qge h E hE W hWone,
    hP.Qdp E W hWone, eventually_ge_atTop (4800 : ℝ)]
      with L hb hd hm hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qad W L
  let M := ⌊100 * Real.log L⌋₊
  let P := Qaf E (L ^ (199 / 200 : ℝ)) W J
  let Q := Qan E L
  let data := Qbc h E W L eligible hL hWone hE
  let padding := Qbw Q M eligible
  let hB := Qcu h E W L eligible hL hWone hE
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hm.2.2.1
    change 1 ≤ Qaa data.P at hp
    rw [hempty] at hp
    norm_num [Qaa] at hp
  have hJM : ((J + M : ℕ) : ℝ) ≤ L ^ 2 :=
    (QcM W L hWone hL).1.trans (by
      have hlog : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith)
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have hjle : (J : ℝ) ≤ ((J + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J M
    exact hjle.trans hJM
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    QeM h J M E (L ^ (199 / 200 : ℝ)) W L η eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hE hL hη hηone he
  have hpadding (d : ℕ) (_hd : d ∈ Qau P) :
      padding d ⊆ Qak data.Q := by
    intro q hq
    exact (mem_filter.mp (mem_filter.mp hq).1).1
  have hqdegree (d : ℕ) (_hd : d ∈ Qau P) (q : ℕ) (hq : q ∈ padding d) :
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    have hM : q.primeFactors.card ≤ M := (mem_filter.mp (mem_filter.mp hq).1).2
    have hMr : (q.primeFactors.card : ℝ) ≤ M := by exact_mod_cast hM
    exact hMr.trans (QcM W L hWone hL).2
  have hpairs (d : ℕ) (hd : d ∈ Qau P) (q : ℕ) (hq : q ∈ padding d) :
      (d, q) ∈ data.pairs := by
    have hm := mem_filter.mp hq
    have hq' := mem_filter.mp hm.1
    exact (Qc3 h J M E (L ^ (199 / 200 : ℝ)) W L eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hE d q).mpr
      ⟨hd, hq'.1, hq'.2, hm.2⟩
  intro T hT hTcap site a N hN
  have ht := hb h M ⌊Real.exp L⌋₊ ⌊L ^ (1 / 10 : ℝ)⌋₊ (J + M) data rfl rfl hB
    hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair data.whole_factor_card_le
    (hd hL eligible) hJ (Qau P) subset_rfl padding hpadding hqdegree hpairs
    T hT hTcap site a N hN
  apply ht.trans
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hT)
    (Real.exp_pos (-(L ^ 9))).le
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qae.QgC
    (hP : Qae) (hBr : Qai) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (h : ℕ) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ (W C : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → Qb2 L η d q) →
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      let J := Qad W L
      let P := Qaf E (L ^ (199 / 200 : ℝ)) W J
      let Q := Qan E L
      let M := ⌊100 * Real.log L⌋₊
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, uniformAverage (fun x : Fin (N j) =>
        QbJ (Qbc h E W L (eligible j) hL (by linarith) hE)
          ⌊L ^ (1 / 10 : ℝ)⌋₊ (Qau P) (Qbw Q M (eligible j))
            (site j) (a j + x.val))) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hP.QgA hBr
  refine ⟨A, hA, ?_⟩
  intro h E hE W C hW hC
  have hb := hb h E hE W C hW hC
  filter_upwards [hb] with L hb
  intro hL η hη hηone bins eligible he hbins
  dsimp only
  intro site a N hN
  by_cases hempty : bins = ∅
  · subst bins
    simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  let T : ℝ := bins.card
  let cost := fun j : ℤ => uniformAverage (fun x : Fin (N j) =>
    QbJ (Qbc h E W L (eligible j) hL (by linarith) hE)
      ⌊L ^ (1 / 10 : ℝ)⌋₊
      (Qau (Qaf E (L ^ (199 / 200 : ℝ)) W (Qad W L)))
      (Qbw (Qan E L) ⌊100 * Real.log L⌋₊ (eligible j))
      (site j) (a j + x.val))
  have hT : 0 < T := by
    dsimp only [T]
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
  have heach (j : ℤ) (hj : j ∈ bins) : T * cost j ≤
      Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) :=
    hb hL η hη hηone (eligible j) (he j hj) T hT.le hbins (site j) (a j) (N j) (hN j hj)
  have hsum : T * (∑ j ∈ bins, cost j) ≤
      T * (Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ bins, (Real.exp (-L ^ (9 / 10 : ℝ)) +
          T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
  exact le_of_mul_le_mul_left hsum hT
end TPC
end OAI
open Finset Filter OAI.TPC
open scoped Classical
set_option maxHeartbeats 920000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro hb hp
  have hBr : Qai := by
    obtain ⟨K,C,hK,hC,hmain⟩ := hb
    refine ⟨K,C,hK,hC,?_⟩
    intro n c
    apply hmain n c.eval c.depth c.size
    intro P h0 h1
    induction c with
    | literal i b => exact h0 i b
    | andGate v ih => exact (h1 _ (fun i => (v i).eval) (fun i => (v i).depth) (fun i => (v i).size) ih).1
    | orGate v ih => exact (h1 _ (fun i => (v i).eval) (fun i => (v i).depth) (fun i => (v i).size) ih).2
  have hP : Qae := hp
  have hz : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1.shifted_exists = (fun (h:ℕ) (E:Finset ℕ) (W L:ℝ) (u:ℕ→ℕ→Prop) (site:ℕ→ℕ→ℤ) (n:ℤ) =>
    let J := Qad W L
    let P := Qaf E (L ^ (199 / 200 : ℝ)) W J
    let Q := Qan E L
    let M := ⌊100 * Real.log L⌋₊
    let S := QbT P Q M u
    ∑ d ∈ Qau P, ∑ q ∈ Qbw Q M u d, QaC q *
      Qaj d.primeFactors (n + site d q) *
        if (q : ℤ) ∣ n + site d q ∧
          ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ S) (n + site d q) then 1 else 0) := by
    funext h E W L u site n
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1.shifted_exists h E W L u site n
      (@Qak) rfl
      (@ModFivePrime) rfl
      (@QaZ) rfl
      (@QbN) rfl
      (@QaW) rfl
      (@Qar) rfl
      (@QaJ) rfl
      (@Qan) rfl
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@SignedStep.divisor) rfl
      (@Qag) rfl
      (@reverseWord) rfl
      (@PositiveWord) rfl
      (@WordVertex) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@Qcs) rfl
      (@QaN) rfl
      (@QcW) rfl
      (@ProhibitedSite) rfl
      (@Qad) rfl
      (@Qau) rfl
      (@Qb5) rfl
      (@QbT) rfl
      (@Qaf) rfl
      (@QaC) rfl
      (@Qaj) rfl
      (@Qbw) rfl
  try dsimp only
  rw [hz]
  exact hP.QgC hBr
