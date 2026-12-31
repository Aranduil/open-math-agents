import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
namespace OAI
open scoped BigOperators
namespace TPC
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n
def OneBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
@[simp] theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  have h : (ArithmeticFunction.liouville n) ^ 2 = (1 : ℤ) := by
    rw [ArithmeticFunction.liouville_apply hn, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  unfold liouville
  exact_mod_cast h
theorem QgG : OneBounded liouville := by
  intro n hn
  have hs : ‖liouville n‖ ^ 2 = 1 := by
    rw [← norm_pow, liouville_sq hn.ne', norm_one]
  nlinarith [norm_nonneg (liouville n)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaF (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)
lemma QiG (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ QaF S) : 0 < u := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  exact prod_pos (fun p hp => (hS p ((mem_powerset.mp hU) hp)).pos)
lemma QiF (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ QaF S) : u.primeFactors ⊆ S := by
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
noncomputable def QbD (u : ℕ → ℂ) (Y D : ℕ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D, positivePrefix (fun n => u (n + (m + 1))) Y
theorem QhB (u : ℕ → ℂ) (Y m : ℕ) :
    positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y =
      positivePrefix (fun n => u (n + Y)) m - positivePrefix u m := by
  have hsplit : positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m =
      positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
    have h₁ : positivePrefix u (Y + m) =
        positivePrefix u Y + positivePrefix (fun n => u (n + Y)) m := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) Y m
    have h₂ : positivePrefix u (m + Y) =
        positivePrefix u m + positivePrefix (fun n => u (n + m)) Y := by
      simpa only [positivePrefix, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        Finset.sum_range_add (fun n => u (n + 1)) m Y
    exact h₁.symm.trans ((congrArg (positivePrefix u) (Nat.add_comm Y m)).trans h₂)
  linear_combination -hsplit
theorem Qdi (u : ℕ → ℂ) (Y : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) : ‖positivePrefix u Y‖ ≤ Y * B := by
  calc
    _ ≤ ∑ v ∈ Finset.range Y, ‖u (v + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ Finset.range Y, B :=
      Finset.sum_le_sum (fun v _ => hu (v + 1) (by omega))
    _ = _ := by simp
theorem Qg7 (u : ℕ → ℂ) (Y m : ℕ) (B : ℝ)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖positivePrefix (fun n => u (n + m)) Y - positivePrefix u Y‖ ≤ 2 * m * B := by
  rw [QhB]
  calc
    _ ≤ ‖positivePrefix (fun n => u (n + Y)) m‖ + ‖positivePrefix u m‖ :=
      norm_sub_le _ _
    _ ≤ (m : ℝ) * B + m * B := add_le_add
      (Qdi _ _ _ (fun n hn => hu _ (by omega)))
      (Qdi _ _ _ hu)
    _ = _ := by ring
theorem Qg8 (u : ℕ → ℂ) (Y D : ℕ)
    (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖QbD u Y D - positivePrefix u Y‖ ≤ 2 * D * B := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : QbD u Y D - positivePrefix u Y =
      (D : ℂ)⁻¹ * ∑ m ∈ Finset.range D,
        (positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y) := by
    simp only [QbD, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (D : ℝ)⁻¹ * ∑ m ∈ Finset.range D,
        ‖positivePrefix (fun n => u (n + (m + 1))) Y - positivePrefix u Y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hDr.le)
    _ ≤ (D : ℝ)⁻¹ * ∑ _m ∈ Finset.range D, (2 * D * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      apply Finset.sum_le_sum
      intro m hm
      apply (Qg7 u Y (m + 1) B hu).trans
      have hmD : ((m + 1 : ℕ) : ℝ) ≤ D := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmD (by norm_num : (0 : ℝ) ≤ 2)) hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
theorem Qg6 (u : ℕ → ℂ) (Y D : ℕ)
    (hY : 0 < Y) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖(QbD u Y D - positivePrefix u Y) / (Y : ℂ)‖ ≤
      2 * (D : ℝ) / Y * B := by
  rw [norm_div, Complex.norm_natCast]
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  apply (div_le_div_of_nonneg_right
    (Qg8 u Y D hD B hB hu) hYr.le).trans
  exact le_of_eq (by ring)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def residueCount {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0
lemma Qdz {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    residueCount A (M + N) r = residueCount A M r + residueCount (A + (M : ZMod D)) N r := by
  unfold residueCount
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]
lemma Qix {D : ℕ} [NeZero D] (A r : ZMod D) :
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
lemma Qiw {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    residueCount A (D * k) r = k := by
  induction k with
  | zero => simp [residueCount]
  | succ k ih =>
      rw [Nat.mul_succ, Qdz, ih, Qix]
lemma Qiy {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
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
theorem Qiv {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    residueCount A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := Qdz A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, Qiw] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    Qiy A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem Qiu {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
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
  rw [Qiv, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def Qbe {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (residueCount A N r : ℝ) / N
lemma Qiz {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |Qbe A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : Qbe A N r - 1 / (D : ℝ) =
      ((residueCount A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold Qbe
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (Qiu A r N) hN'.le
noncomputable def QbX {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |Qbe A N r - 1 / (D : ℝ)|) / 2
theorem QiA {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : QbX A N ≤ (D : ℝ) / (2 * N) := by
  unfold QbX
  have hsum : (∑ r : ZMod D, |Qbe A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |Qbe A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => Qiz A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert! this using 1
  ring
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
noncomputable def QbH {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2
noncomputable def kernelTransport {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (y : β) : ℝ :=
  ∑ x, f x * K x y
lemma Qgd {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * QbH f g := by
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
    _ = 2 * QbH f g := by unfold QbH; ring
noncomputable def QaX {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : ℝ :=
  (∑ j, if F x j = y then (1 : ℝ) else 0) / Fintype.card J
instance QjA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
noncomputable def Qbs {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) : ℝ :=
  Qbe A N ((ZMod.prodEquivPi s hcop).symm r)
noncomputable def crtUniform {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (_r : ∀ i, ZMod (s i)) : ℝ := 1 / (∏ i, s i : ℕ)
lemma QeX {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    Qbs s hcop A N r =
      (∑ j ∈ Finset.range N,
        if ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r
          then (1 : ℝ) else 0) / N := by
  unfold Qbs Qbe residueCount
  rw [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have heq : A + (j : ZMod (∏ i, s i)) = (ZMod.prodEquivPi s hcop).symm r ↔
      ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r :=
    (ZMod.prodEquivPi s hcop).toEquiv.eq_symm_apply
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, heq]
lemma QeZ {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) :
    QbH (Qbs s hcop A N) (crtUniform s) =
      QbX A N := by
  unfold QbH Qbs crtUniform QbX
  congr 1
  exact (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp
    (fun z => |Qbe A N z - 1 / (∏ i, s i : ℕ)|)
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
lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
lemma average_sum (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]
lemma QcL (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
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
lemma Qgn [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qh4 (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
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
noncomputable def QaY (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)
noncomputable def Qdg (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p then Real.log p else 0
noncomputable def modFiveTheta (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, Qdg one p
noncomputable def Qbt (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  QaY one x \ E
noncomputable def Qbu (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Qbt E one x, Real.log p
def Qae : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |modFiveTheta one x - modFiveDensity one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))
lemma Qg2 (one : Bool) (x : ℝ) :
    modFiveTheta one x = ∑ p ∈ QaY one x, Real.log p := by
  simp [modFiveTheta, QaY, Qdg, sum_filter]
lemma Qg1 {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ QaY one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2
lemma log_nat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
lemma Qfa (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |Qbu E one x - modFiveTheta one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [Qg2]
  have he : Qbu E one x -
      (∑ p ∈ QaY one x, Real.log p) =
      -(∑ p ∈ QaY one x ∩ E, Real.log p) := by
    unfold Qbu Qbt
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : QaY one x ∩ E ⊆ QaY one x)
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
noncomputable def Qas (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
theorem QcO (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (Qas c b - α * b) -
      f a * (Qas c a - α * a) -
      ∫ t in a..b, deriv f t * (Qas c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * Qas c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * Qas c b - f a * Qas c a -
      ∫ t in a..b, deriv f t * Qas c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (Qas c t - α * t)) =
      (∫ t in a..b, deriv f t * Qas c t) -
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
@[simp] lemma QbM {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAverage (fun _ : α => c) = c := by simp [uniformAverage]
lemma QbN {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : uniformAverage (fun x => f (e x)) = uniformAverage f := by
  unfold uniformAverage
  rw [e.sum_comp, Fintype.card_congr e]
lemma QbE {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformAverage (fun x : α × β => f x.1 x.2) =
      uniformAverage (fun x => uniformAverage (f x)) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type', Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring
lemma QdM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (S : Finset ι)
    (f : (∀ i : S, β i) → ℝ) :
    uniformAverage (fun x : ∀ i, β i => f (fun i : S => x i)) = uniformAverage f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) β
  calc
    _ = uniformAverage (fun x : (∀ i : S, β i) × (∀ i : {i // i ∉ S}, β i) => f x.1) :=
      QbN e (fun x => f x.1)
    _ = uniformAverage f := by
      rw [QbE (fun (x : ∀ i : S, β i)
        (_y : ∀ i : {i // i ∉ S}, β i) => f x)]
      simp only [QbM]
lemma QdY {α : Type*} [Fintype α] (f : α → ℝ)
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
lemma QeY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, Qbs s hcop A N r * F r) =
      uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) := by
  simp_rw [QeX, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => F (ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))))) N).symm
lemma QcR {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, crtUniform s r * F r) = uniformAverage F := by
  unfold crtUniform uniformAverage
  rw [← Finset.mul_sum]
  simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  ring
theorem Qe0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → ℝ) (hF : ∀ r, |F r| ≤ 1) :
    |uniformAverage (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) -
      uniformAverage F| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  have h := Qgd (Qbs s hcop A N) (crtUniform s) F hF
  rw [QeY, QcR] at h
  calc
    _ ≤ 2 * QbH (Qbs s hcop A N) (crtUniform s) := h
    _ = 2 * QbX A N := by rw [QeZ]
    _ ≤ 2 * ((∏ i, s i : ℕ) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (QiA A N hN) (by norm_num)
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
lemma Qf7 (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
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
lemma QgI (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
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
  have hh := mul_le_mul_of_nonneg_left (Qf7 c x hc (by linarith))
    (mul_nonneg hC (by linarith : 0 ≤ x))
  convert! hh using 1
  ring
theorem Qae.QcW (hP : Qae) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |Qbu E one x - modFiveDensity one * x| ≤
        K * x / Real.log x ^ 2 := by
  obtain ⟨K, hK, h⟩ := hP.log_error
  let D : ℝ := ∑ p ∈ E, Real.log p
  have hD : 0 ≤ D := sum_nonneg (fun p _ => log_nat_nonneg p)
  refine ⟨K + 2 * D, by positivity, fun one x hx => ?_⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hd : D ≤ 2 * D * x / Real.log x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    have hh := mul_le_mul_of_nonneg_left (QgI x (by linarith)) hD
    nlinarith [hh]
  calc
    _ ≤ |modFiveTheta one x - modFiveDensity one * x| + D := by
      calc
        _ = |(modFiveTheta one x - modFiveDensity one * x) +
            (Qbu E one x - modFiveTheta one x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (Qfa E one x)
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
lemma Qcy {x : ℝ} (hx : 1 < x) :
    HasDerivAt reciprocalLog
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
lemma Qdy (K x E : ℝ) (hK : 0 ≤ K)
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
lemma Qil (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |deriv reciprocalLog x * E| ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(Qcy hx).deriv, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ ((Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) *
        (K * x / Real.log x ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < x * Real.log x ^ 4)).mp
      field_simp
      nlinarith [sq_nonneg (Real.log x - 1), mul_nonneg hK (sq_nonneg (Real.log x - 1))]
theorem Qim (c : ℕ → ℝ) (α K a b : ℝ) (hK : 0 ≤ K)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |Qas c x - α * x| ≤ K * x / Real.log x ^ 2) :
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
    fun x hx => (Qcy (hx1 x hx)).differentiableAt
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
      exact (Qcy (hx1 x hx)).deriv
  have hAbel := QcO c α a b ha0.le hab reciprocalLog hf hdf
  rw [show (∫ t in a..b, reciprocalLog t) =
      Real.log (Real.log b) - Real.log (Real.log a) from
    integral_inv_div_log ha1 hb1] at hAbel
  have hg : IntervalIntegrable (fun x : ℝ => 2 * K * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ hxn).div (hclog.pow 2)
      (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (2 * K)
  have hi : |∫ x in a..b, deriv reciprocalLog x * (Qas c x - α * x)| ≤
      2 * K / Real.log a := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact Qil K x _ hK (hx1 x ⟨hx.1.le, hx.2⟩)
          (hlx x ⟨hx.1.le, hx.2⟩) (hE x ⟨hx.1.le, hx.2⟩))) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hbound
    apply hbound.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * K) hbnonneg]
  have hA := Qdy K a _ hK ha0 hla (hE a ⟨le_rfl, hab⟩)
  have hB := Qdy K b _ hK (zero_lt_one.trans hb1)
    (hlx b ⟨hab, le_rfl⟩) (hE b ⟨hab, le_rfl⟩)
  have hBA : K / Real.log b ≤ K / Real.log a :=
    div_le_div_of_nonneg_left hK hlap (Real.log_le_log ha0 hab)
  rw [hAbel]
  calc
    _ ≤ |reciprocalLog b * (Qas c b - α * b)| +
        |reciprocalLog a * (Qas c a - α * a)| +
        |∫ t in a..b, deriv reciprocalLog t * (Qas c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ K / Real.log a + K / Real.log a + 2 * K / Real.log a :=
      add_le_add (add_le_add (hB.trans hBA) hA) hi
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
theorem Qjv (c : ℕ → ℝ) (α K F D a b : ℝ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hsize : ∀ x ∈ Set.Icc a b, |f x| ≤ F / x)
    (hdsize : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ D / x ^ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |Qas c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ x in a..b, f x)| ≤
      (2 * F + D) * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb1 : 1 < b := ha1.trans_le hab
  have hla : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlap : 0 < Real.log a := Real.log_pos ha1
  have hxp (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hlx (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x :=
    hla.trans (Real.log_le_log ha0 hx.1)
  have hln (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log x ≠ 0 :=
    (zero_lt_one.trans_le (hlx x hx)).ne'
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |f x * (Qas c x - α * x)| ≤ F * K / Real.log a := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (F / x) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = F * K / Real.log x ^ 2 := by field_simp
      _ ≤ F * K / Real.log a := by
        apply div_le_div_of_nonneg_left (mul_nonneg hF hK) hlap
        have hm := Real.log_le_log ha0 hx.1
        nlinarith [sq_nonneg (Real.log x - 1), hlx x hx]
  have hderror (x : ℝ) (hx : x ∈ Set.Icc a b) :
      |deriv f x * (Qas c x - α * x)| ≤
        (D * K) * (x⁻¹ / Real.log x ^ 2) := by
    have hx0 := hxp x hx
    have hl0 := hln x hx
    rw [abs_mul]
    calc
      _ ≤ (D / x ^ 2) * (K * x / Real.log x ^ 2) :=
        mul_le_mul (hdsize x hx) (hE x hx) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxp x hx).ne').continuousWithinAt
  have hg : IntervalIntegrable (fun x : ℝ => (D * K) * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ (fun x hx => (hxp x hx).ne')).div
      (hclog.pow 2) (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (D * K)
  have hi : |∫ x in a..b, deriv f x * (Qas c x - α * x)| ≤
      D * K / Real.log a := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hderror x ⟨hx.1.le, hx.2⟩)) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hh
    apply hh.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (mul_nonneg hD hK) hbnonneg]
  rw [QcO c α a b ha0.le hab f hf hdf]
  calc
    _ ≤ |f b * (Qas c b - α * b)| +
        |f a * (Qas c a - α * a)| +
        |∫ t in a..b, deriv f t * (Qas c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ F * K / Real.log a + F * K / Real.log a + D * K / Real.log a :=
      add_le_add (add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound a ⟨le_rfl, hab⟩)) hi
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
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def booleanLaw (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw Bool where
  weight b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [hq0, sub_nonneg.mpr hq1]
  total := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def paddingLog (Q : Finset ℕ) (b : Q → Bool) : ℝ :=
  ∑ p : Q, if b p then Real.log p else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qa7 (E : Finset ℕ) (one : Bool) (p : ℕ) : ℝ :=
  if ModFivePrime one p ∧ p ∉ E then Real.log p else 0
lemma Qdr (E : Finset ℕ) (one : Bool) (x : ℝ) :
    Qas (Qa7 E one) x =
      Qbu E one x := by
  unfold Qas Qbu Qbt
    QaY Qa7
  rw [sdiff_eq_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : ModFivePrime one p <;> by_cases he : p ∈ E <;> simp [h, he]
noncomputable def QaQ (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)
lemma QgZ {E : Finset ℕ} {one : Bool} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ QaQ E one a b ↔
      a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ ModFivePrime one p ∧ p ∉ E := by
  simp only [QaQ, mem_filter, mem_Ioc]
  rw [Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto
lemma Qg0 (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ QaQ E one a b, 1 / (p : ℝ)) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, reciprocalLog p * Qa7 E one p := by
  rw [QaQ, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    rw [if_pos hs]
    unfold Qa7
    rw [if_pos hs]
    unfold reciprocalLog
    field_simp
  · simp [Qa7, hs]
theorem Qae.band_error (hP : Qae) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (A B : ℝ), 1 ≤ A → A ≤ B →
      |(∑ p ∈ QaQ E one (Real.exp A) (Real.exp B), 1 / (p : ℝ)) -
          modFiveDensity one * (Real.log B - Real.log A)| ≤ 4 * K / A := by
  obtain ⟨K, hK, h⟩ := hP.QcW E
  refine ⟨K, hK, fun one A B hA hAB => ?_⟩
  rw [Qg0]
  have hh := Qim (Qa7 E one) (modFiveDensity one)
    K (Real.exp A) (Real.exp B) hK (Real.exp_le_exp.mpr hA)
      (Real.exp_le_exp.mpr hAB) (fun x hx => by
        rw [Qdr]
        apply h one x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans ((Real.exp_le_exp.mpr hA).trans hx.1))
  simpa only [Real.log_exp] using hh
theorem Qae.QeG (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      W ≤ (∑ p ∈ QaQ E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ∧
      (∑ p ∈ QaQ E true (Real.exp A)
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
noncomputable def Qal (A W : ℝ) (i : ℕ) : ℝ :=
  A * Real.exp (6 * W * i)
noncomputable def QaH (E : Finset ℕ) (A W : ℝ) (i : ℕ) : Finset ℕ :=
  QaQ E true (Real.exp (Qal A W i))
    (Real.exp (Qal A W (i + 1)))
noncomputable def Qab (E : Finset ℕ) (L : ℝ) : Finset ℕ :=
  Qbt E false (Real.exp L)
lemma QhT (A W : ℝ) : Qal A W 0 = A := by
  simp [Qal]
lemma Qdu (A W : ℝ) (i : ℕ) :
    Qal A W (i + 1) = Qal A W i * Real.exp (6 * W) := by
  unfold Qal
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  ring
lemma Qcv (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Monotone (Qal A W) := by
  intro i j hij
  unfold Qal
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
lemma Qbk {E : Finset ℕ} {A W : ℝ} {i p : ℕ}
    (hp : p ∈ QaH E A W i) :
    p.Prime ∧ p % 5 = 1 ∧ p ∉ E ∧
      Qal A W i < Real.log p ∧
      Real.log p ≤ Qal A W (i + 1) := by
  obtain ⟨hlo, hhi, hs, he⟩ := (QgZ (Real.exp_pos _).le
    (Real.exp_pos _).le).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hs.1.pos
  refine ⟨hs.1, hs.2, he, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp0 hhi
lemma QeD (E : Finset ℕ) (A W : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Pairwise (fun i j => Disjoint (QaH E A W i) (QaH E A W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := Qbk hpi
  have hj := Qbk hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := Qcv A W hA hW (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hh := Qcv A W hA hW (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2.2.2, hi.2.2.2.1]
lemma QeH (E : Finset ℕ) (A W L : ℝ) (i : ℕ) :
    Disjoint (QaH E A W i) (Qab E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hpc := (Qbk hp).2.1
  have hqc := (mem_filter.mp (mem_sdiff.mp hq).1).2.2
  exact hqc hpc
lemma QhS (A W : ℝ) (hA : 0 < A) (hW : 1 ≤ W) (J : ℕ) :
    (∑ i ∈ range J, Qal A W (i + 1)) < 2 * Qal A W J := by
  have hratio : 2 ≤ Real.exp (6 * W) := by
    linarith [Real.add_one_le_exp (6 * W)]
  induction J with
  | zero => simp [Qal, hA]
  | succ J ih =>
    have he : 0 ≤ Qal A W J := by unfold Qal; positivity
    have hstep : 2 * Qal A W J ≤ Qal A W (J + 1) := by
      rw [Qdu]
      nlinarith [mul_le_mul_of_nonneg_right hratio he]
    rw [sum_range_succ]
    linarith
lemma QeE {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : Qal A W J ≤ L)
    (p : Fin J → ℕ) (hp : ∀ i : Fin J, p i ∈ QaH E A W i.val) :
    Real.log ((∏ i, p i : ℕ) : ℝ) < 2 * L := by
  have hlog : Real.log ((∏ i, p i : ℕ) : ℝ) = ∑ i, Real.log (p i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (Qbk (hp i)).1.ne_zero
  rw [hlog]
  calc
    _ ≤ ∑ i : Fin J, Qal A W (i.val + 1) :=
      sum_le_sum (fun i _ => (Qbk (hp i)).2.2.2.2)
    _ = ∑ i ∈ range J, Qal A W (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => Qal A W (i + 1)) J
    _ < 2 * Qal A W J := QhS A W hA hW J
    _ ≤ 2 * L := by linarith
theorem Qae.QeI (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ i : ℕ,
      (QaH E A W i).Nonempty ∧
      W ≤ (∑ p ∈ QaH E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ QaH E A W i, 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨A₀, hA₀, hmass⟩ := hP.QeG E W hW
  refine ⟨A₀, hA₀, fun A hA i => ?_⟩
  have hA0 : 0 ≤ A := (zero_le_one.trans hA₀).trans hA
  have hlower : A₀ ≤ Qal A W i := by
    calc
      A₀ ≤ A := hA
      _ = Qal A W 0 := (QhT A W).symm
      _ ≤ _ := Qcv A W hA0 hW.le (Nat.zero_le _)
  have hh := hmass (Qal A W i) hlower
  rw [← Qdu] at hh
  change W ≤ (∑ p ∈ QaH E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ QaH E A W i, 1 / (p : ℝ)) ≤ 2 * W at hh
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
lemma Qbz {E : Finset ℕ} {L : ℝ} {p : ℕ}
    (hp : p ∈ Qab E L) : p.Prime :=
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
noncomputable def Qad (Q : Finset ℕ) : ℝ :=
  ∏ p : Q, (1 + 4 / (p : ℝ))
lemma Qcu (Q : Finset ℕ) : 0 < Qad Q := by
  apply prod_pos
  intro p _
  positivity
noncomputable def Qb6 (Q : Finset ℕ) (b : Q → Bool) : ℝ :=
  ∏ p : Q, if b p then 4 else 1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbn (Q : Finset ℕ) (b : Q → Bool) : Finset Q :=
  univ.filter (fun p => b p = true)
lemma Qhh (Q : Finset ℕ) (b : Q → Bool) :
    Qb6 Q b = (4 : ℝ) ^ (Qbn Q b).card := by
  rw [← prod_const]
  simp only [Qbn, prod_filter, Qb6]
noncomputable def Qaq (Q : Finset ℕ) (b : Q → Bool) : ℕ :=
  ∏ p ∈ Qbn Q b, p.val
lemma Qhp (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : Real.log (Qaq Q b) = paddingLog Q b := by
  rw [Qaq, Nat.cast_prod, Real.log_prod]
  · simp only [Qbn, sum_filter, paddingLog]
  · intro p _
    exact_mod_cast (hQ p p.property).ne_zero
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaZ (Q : Finset ℕ) (a : Q → Bool) : Finset ℕ :=
  (Qbn Q a).image Subtype.val
lemma Qcq (Q : Finset ℕ) (a : Q → Bool) :
    QaZ Q a ⊆ Q := by
  intro p hp
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  exact u.property
lemma QbT (Q : Finset ℕ) (a : Q → Bool) (p : Q) :
    p.val ∈ QaZ Q a ↔ a p = true := by
  constructor
  · intro hp
    obtain ⟨u, hu, he⟩ := mem_image.mp hp
    have hup : u = p := Subtype.ext he
    subst u
    exact (mem_filter.mp hu).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩
lemma Qcs (Q : Finset ℕ) (b : Q → Bool) :
    Qaq Q b = ∏ p ∈ QaZ Q b, p := by
  rw [QaZ, prod_image]
  · rfl
  · intro p _ q _ hpq
    exact Subtype.ext hpq
lemma Qct (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : (Qaq Q b).primeFactors = QaZ Q b := by
  rw [Qcs, Nat.primeFactors_prod]
  exact fun p hp => hQ p (Qcq Q b hp)
lemma Qcp (Q : Finset ℕ) (a : Q → Bool) :
    (QaZ Q a).card = (Qbn Q a).card := by
  exact card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)
lemma Qho (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Function.Injective (Qaq Q) := by
  intro b c hbc
  have hsets : QaZ Q b = QaZ Q c := by
    simpa only [Qct Q hQ] using congrArg Nat.primeFactors hbc
  funext p
  have he : (b p = true) ↔ (c p = true) := by
    rw [← QbT Q b p, ← QbT Q c p, hsets]
  cases hb : b p <;> cases hc : c p <;> simp_all
lemma Qdn (Q : Finset ℕ) (b : Q → Bool) :
    Qaq Q b ∈ QaF Q := by
  rw [QaF, Qcs]
  exact mem_image.mpr ⟨QaZ Q b,
    mem_powerset.mpr (Qcq Q b), rfl⟩
lemma Qf5 (Q : Finset ℕ) (q : ℕ) (hq : q ∈ QaF Q) :
    ∃ b : Q → Bool, Qaq Q b = q := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hq
  have hSQ := mem_powerset.mp hS
  let b : Q → Bool := fun p => decide (p.val ∈ S)
  have hb : QaZ Q b = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
      simpa only [Qbn, mem_filter, mem_univ, true_and, b,
        decide_eq_true_eq] using hu
    · intro hp
      exact (QbT Q b ⟨p, hSQ hp⟩).mpr (by simp [b, hp])
  exact ⟨b, by rw [Qcs, hb]⟩
noncomputable def Qdj (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (Q → Bool) ≃ QaF Q :=
  Equiv.ofBijective (fun b => ⟨Qaq Q b, Qdn Q b⟩)
    ⟨fun _ _ h => Qho Q hQ (congrArg Subtype.val h), by
      intro q
      obtain ⟨b, hb⟩ := Qf5 Q q q.property
      exact ⟨b, Subtype.ext hb⟩⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def booleanCount {ι : Type*} [Fintype ι] (a : ι → Bool) : ℝ :=
  ∑ i, if a i then 1 else 0
lemma QcM {ι : Type*} [Fintype ι] (a : ι → Bool) :
    booleanCount a = ((univ.filter (fun i => a i = true)).card : ℝ) := by
  exact sum_boole (fun i => a i = true) univ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbd (p : ℕ) : FiniteLaw Bool :=
  booleanLaw (4 / ((p : ℝ) + 4)) (by positivity) (by
    apply (div_le_one (by positivity)).mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg p))
noncomputable def QaI (Q : Finset ℕ) : FiniteLaw (Q → Bool) :=
  FiniteLaw.independent (fun p : Q => Qbd p)
lemma Qin (p : ℕ) (hp : 0 < p) (b : Bool) :
    (Qbd p).weight b * (1 + 4 / (p : ℝ)) =
      if b then 4 / (p : ℝ) else 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hp4 : (p : ℝ) + 4 ≠ 0 := by positivity
  cases b <;> simp only [Qbd, booleanLaw, Bool.false_eq_true, ↓reduceIte]
  all_goals field_simp <;> ring
lemma Qhm (Q : Finset ℕ) (b : Q → Bool) :
    (Qaq Q b : ℝ) = ∏ p : Q, if b p then (p.val : ℝ) else 1 := by
  rw [Qaq, Nat.cast_prod]
  simp only [Qbn, prod_filter]
lemma Qis (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (b : Q → Bool) :
    (QaI Q).weight b * Qad Q =
      Qb6 Q b / (Qaq Q b : ℝ) := by
  simp only [QaI, FiniteLaw.independent, Qad,
    ← prod_mul_distrib]
  rw [Qb6, Qhm, ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  rw [Qin p (hQ p p.property).pos]
  cases b p <;> simp
lemma Qio (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (F : ℕ → ℝ) :
    (QaI Q).average (fun b => F (Qaq Q b)) =
      (Qad Q)⁻¹ *
        ∑ q ∈ QaF Q, ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * F q := by
  have hS := Qcu Q
  let G (q : QaF Q) : ℝ :=
    ((4 : ℝ) ^ q.val.primeFactors.card / (q.val : ℝ)) * F q.val
  have hatom (b : Q → Bool) :
      (QaI Q).weight b * F (Qaq Q b) =
        (Qad Q)⁻¹ * G (Qdj Q hQ b) := by
    have hw := Qis Q hQ b
    change _ = (Qad Q)⁻¹ *
      ((4 : ℝ) ^ (Qaq Q b).primeFactors.card /
        (Qaq Q b : ℝ) * F (Qaq Q b))
    rw [Qct Q hQ b, Qcp,
      ← Qhh]
    calc
      _ = (Qad Q)⁻¹ *
          (((QaI Q).weight b * Qad Q) *
            F (Qaq Q b)) := by field_simp [hS.ne']
      _ = _ := by rw [hw]
  unfold FiniteLaw.average
  simp_rw [hatom]
  rw [← mul_sum, (Qdj Q hQ).sum_comp G]
  congr 1
  exact sum_coe_sort (QaF Q)
    (fun q : ℕ => ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * F q)
lemma FiniteLaw.Qc5 {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (μ : ι → FiniteLaw A) (i : ι) (f : A → ℝ) :
    (FiniteLaw.independent μ).average (fun x => f (x i)) = (μ i).average f := by
  have hh := FiniteLaw.Qgn μ (fun j x => if j = i then f x else 1)
  have he (j : ι) : (μ j).average (fun x => if j = i then f x else 1) =
      if j = i then (μ i).average f else 1 := by
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  simpa only [he, prod_ite_eq', mem_univ, ite_true] using hh
lemma Qip (Q : Finset ℕ) :
    (QaI Q).average booleanCount = ∑ p : Q, 4 / ((p.val : ℝ) + 4) := by
  change (FiniteLaw.independent (fun p : Q => Qbd p)).average
    (fun b : Q → Bool => ∑ p : Q, if b p then 1 else 0) = _
  rw [FiniteLaw.average_sum]
  apply sum_congr rfl
  intro p _
  rw [FiniteLaw.Qc5 (fun p : Q => Qbd p) p
    (fun b : Bool => if b then 1 else 0)]
  simp [Qbd, booleanLaw, FiniteLaw.average]
lemma Qir (Q : Finset ℕ) :
    (QaI Q).average (paddingLog Q) =
      ∑ p : Q, (4 / ((p.val : ℝ) + 4)) * Real.log p.val := by
  change (FiniteLaw.independent (fun p : Q => Qbd p)).average
    (fun b : Q → Bool => ∑ p : Q, if b p then Real.log p.val else 0) = _
  rw [FiniteLaw.average_sum]
  apply sum_congr rfl
  intro p _
  rw [FiniteLaw.Qc5 (fun p : Q => Qbd p) p
    (fun b : Bool => if b then Real.log p.val else 0)]
  simp [Qbd, booleanLaw, FiniteLaw.average]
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
@[simp] lemma QcS {n : ℕ} (c : ℝ) :
    cubeAverage (fun _ : BooleanCube n => c) = c := by
  simp [cubeAverage, Finset.sum_const]
lemma cubeAverage_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BooleanCube n → ℝ) :
    cubeAverage (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cubeAverage (f i) := by
  simp only [cubeAverage, Finset.sum_div]
  rw [Finset.sum_comm]
lemma Qe2 {n : ℕ} {f g : BooleanCube n → ℝ}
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
lemma QcU {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n)
    (hf : ∀ x, f (flipBit i x) = -f x) : cubeAverage f = 0 := by
  have hsum : (∑ x, f (flipBit i x)) = ∑ x, f x :=
    (flipBit i).sum_comp f
  simp_rw [hf] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, f x) = 0 := by linarith
  simp [cubeAverage, hz]
lemma Qci {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    cubeAverage (walsh S) = 0 := by
  obtain ⟨i, hi⟩ := hS
  apply QcU _ i
  intro x
  simp [walsh_flipBit, hi]
lemma Qe4 {n : ℕ} (S T : Finset (Fin n)) :
    cubeAverage (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst T; simp
  · rw [if_neg hST]
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      simpa only [Finset.ext_iff, not_forall] using hST
    obtain ⟨i, hi⟩ := hex
    apply QcU _ i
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
noncomputable def QaG {n : ℕ} (f : BooleanCube n → ℝ)
    (S : Finset (Fin n)) : ℝ := cubeAverage (fun x => f x * walsh S x)
noncomputable def QaU {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : ℝ :=
  ∑ S ∈ lowWalshSets n t, QaG f S * walsh S x
noncomputable def lowWalshMass {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ lowWalshSets n t, |QaG f S|
lemma Qe1 {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (QaU f t) = 0 := by
  change cubeAverage (fun x => ∑ S ∈ lowWalshSets n t, QaG f S * walsh S x) = 0
  rw [cubeAverage_sum]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Qa6, Qci (mem_filter.mp hS).2.1, mul_zero]
lemma Qdc {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : |QaU f t x| ≤ lowWalshMass f t := by
  unfold QaU lowWalshMass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  simp
lemma QgJ {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    cubeAverage (fun x => QaU f t x * walsh S x) = QaG f S := by
  simp only [QaU, Finset.sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, Qa6, Qe4]
  simp [hS]
noncomputable def QaN {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (x : BooleanCube n) : ℝ :=
  (f x - QaU f t x + a) / (1 + a)
lemma QeR {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    ∀ x, 0 ≤ QaN f t a x := by
  intro x
  apply div_nonneg _ (by linarith)
  have hH := (le_abs_self (QaU f t x)).trans
    ((Qdc f t x).trans hmass)
  linarith [hf x]
lemma QcT {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : cubeAverage f = 1) (ha : 0 ≤ a) :
    cubeAverage (QaN f t a) = 1 := by
  have hden : 1 + a ≠ 0 := by linarith
  unfold QaN
  simp only [div_eq_mul_inv]
  simp_rw [mul_comm _ (1 + a)⁻¹]
  rw [Qa6, cubeAverage_add, cubeAverage_sub,
    hf, Qe1, QcS]
  field_simp
  ring
lemma QeQ {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    QaG (QaN f t a) S = 0 := by
  unfold QaG QaN
  have heq : (fun x => (f x - QaU f t x + a) / (1 + a) * walsh S x) =
      fun x => (1 + a)⁻¹ *
        ((f x * walsh S x - QaU f t x * walsh S x) + a * walsh S x) := by
    funext x
    ring
  rw [heq, Qa6, cubeAverage_add, cubeAverage_sub,
    QgJ f t S hS, Qa6,
    Qci (mem_filter.mp hS).2.1]
  change (1 + a)⁻¹ * (QaG f S - QaG f S + a * 0) = 0
  ring
theorem QeT {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    cubeAverage (fun x => |QaN f t a x - f x|) / 2 ≤ 3 * a / 2 := by
  have hden : 0 < 1 + a := by linarith
  have hpoint (x : BooleanCube n) :
      |QaN f t a x - f x| ≤ a * (2 + f x) := by
    have hdiff : QaN f t a x - f x =
        (-QaU f t x + a * (1 - f x)) / (1 + a) := by
      unfold QaN
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hden]
    apply (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1 + a)).trans
    have hH := (Qdc f t x).trans hmass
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
  have hav := Qe2 hpoint
  rw [Qa6, cubeAverage_add, QcS, hmean] at hav
  linarith
noncomputable def cubePattern {n : ℕ} (S : Finset (Fin n))
    (z x : BooleanCube n) : ℝ := if ∀ i ∈ S, x i = z i then 1 else 0
lemma Qe5 {n : ℕ} (S : Finset (Fin n))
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
lemma Qe3 {n : ℕ} (g : BooleanCube n → ℝ)
    (S : Finset (Fin n)) (z : BooleanCube n) (hmean : cubeAverage g = 1)
    (hcoeff : ∀ T ⊆ S, T.Nonempty → QaG g T = 0) :
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card := by
  have hsum : (∑ T ∈ S.powerset, walsh T z * QaG g T) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simpa [QaG] using hmean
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
        rw [mul_left_comm, Qe5, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = ∑ T ∈ S.powerset, walsh T z * QaG g T := by
        rw [cubeAverage_sum]
        apply Finset.sum_congr rfl
        intro T hT
        exact Qa6 _ _
      _ = 1 := hsum
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mpr
  nlinarith only [hscale]
def Qcc {n : ℕ} (g : BooleanCube n → ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ z : BooleanCube n,
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card
lemma QeS {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hmean : cubeAverage f = 1) (ha : 0 ≤ a) :
    Qcc (QaN f t a) t := by
  intro S hS z
  apply Qe3 _ S z (QcT f t a hmean ha)
  intro T hTS hT
  apply QeQ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ T,
    hT, (Finset.card_le_card hTS).trans hS⟩
theorem Qgk {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    (∀ x, 0 ≤ QaN f t a x) ∧
      cubeAverage (QaN f t a) = 1 ∧
      Qcc (QaN f t a) t ∧
      cubeAverage (fun x => |QaN f t a x - f x|) / 2 ≤ 3 * a / 2 :=
  ⟨QeR f t a hf ha hmass,
    QcT f t a hmean ha,
    QeS f t a hmean ha,
    QeT f t a hf hmean ha hmass⟩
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
lemma QdU {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    |c.indicator x - 1 / 2| = (1 / 2 : ℝ) := by
  unfold indicator
  cases c.eval x <;> norm_num
end AC0Circuit
def Qaj : Prop :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
      (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
      ∀ g : BooleanCube n → ℝ, (∀ x, 0 ≤ g x) → cubeAverage g = 1 →
        Qcc g t →
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤ ε
lemma QdV {n : ℕ} (f : BooleanCube n → ℝ) :
    |cubeAverage f| ≤ cubeAverage (fun x => |f x|) := by
  unfold cubeAverage
  rw [abs_div, show |(Fintype.card (BooleanCube n) : ℝ)| =
    (Fintype.card (BooleanCube n) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
lemma QeJ {n : ℕ} (c : AC0Circuit n)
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
  apply (QdV _).trans
  have hpoint : (fun x => |(f x - g x) * (c.indicator x - 1 / 2)|) =
      (fun x => (1 / 2 : ℝ) * |f x - g x|) := by
    funext x
    rw [abs_mul, c.QdU]
    ring
  rw [hpoint, Qa6]
  exact le_of_eq (by ring)
theorem Qaj.Qgl (hBraverman : Qaj) :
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
  let g := QaN f t a
  have hcorr := Qgk f t a hf hmean ha hmass
  have hBrav := hbound n c hdepth ε hε hεmax t ht g hcorr.1 hcorr.2.1 hcorr.2.2.1
  have hTV := QeJ c f g (hmean.trans hcorr.2.1.symm)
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
@[simp] lemma Qjz (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement, forward, padding, tuple]
lemma Qfi (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring
@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl
lemma Qfh (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.Qfi h)
end SignedStep
def Qay (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum
@[simp] lemma QjD (h : ℕ) : Qay h [] = 0 := rfl
@[simp] lemma QcB (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qay h (a :: w) = a.displacement h + Qay h w := rfl
@[simp] lemma Qjw (h : ℕ) (u v : List SignedStep) :
    Qay h (u ++ v) = Qay h u + Qay h v := by
  simp [Qay]
def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip
@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl
@[simp] lemma QiS (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]
@[simp] lemma QiR (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]
@[simp] lemma QjC (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]
@[simp] lemma QiT (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]
@[simp] lemma Qjx (h : ℕ) (w : List SignedStep) :
    Qay h (reverseWord w) = -Qay h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def PositiveWord (h : ℕ) (x : ℤ) (w : List SignedStep) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.displacement h)) (fun _ => True) x
@[simp] lemma QjB (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial
@[simp] lemma QhG (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl
lemma QhF (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + Qay h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, QhG, ih, QcB]
      simp only [add_assoc, and_assoc]
lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + Qay h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [QiS, QhF]
      constructor
      · simpa only [QcB, add_assoc] using ih hw
      · have hav := a.Qfh h x ha
        simpa [PositiveWord, QcB, add_assoc] using hav
def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + Qay h u
lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + Qay h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [QiT, QiR] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (Qay h) huv
  simp only [Qjx, Qjw] at hsum ⊢
  omega
def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w
lemma QdF {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip
lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (QdF hv))
  · exact Or.inl (hu.trans (by simpa using QdF hv))
def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u
def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def Qcd (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j
def QbZ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ Qcd w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ Qay h (w.drop a)
def Qca (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
    (w : List SignedStep) : Prop :=
  PositiveWord h x w ∧ MinimalWord (QbZ h s supply) w
def ProhibitedSite (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) : Prop :=
  ∃ w, Qca h s supply x w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def QcC : List SignedStep → Finset ℕ
  | [] => ∅
  | a :: w => a.tuple.primeFactors ∪ QcC w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure QbO (ι : Type*) where
  word : List SignedStep
  labels : Fin word.length → Finset ι
namespace QbO
variable {ι : Type*} [DecidableEq ι]
def Realizes (w : QbO ι) (value : ι → ℕ) : Prop :=
  ∀ i, ∏ j ∈ w.labels i, value j = (w.word[i.val]'i.isLt).tuple
end QbO
namespace QbO
variable {ι : Type*} [DecidableEq ι]
end QbO
end TPC
end OAI
namespace OAI
namespace TPC
structure QbY (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ
namespace QbY
variable {α : Type*}
def step (w : QbY α) (value : α → ℕ) (j : ℕ) : SignedStep :=
  ⟨w.forward j,value (w.label j) * w.otherColumns j,w.padding j⟩
def word (w : QbY α) (value : α → ℕ) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)
end QbY
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qc3 (d C : ℝ) (hd : d < 1) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L ^ d * Real.log L ≤ L := by
  by_cases hzero : C = 0
  · filter_upwards [eventually_ge_atTop 0] with L hL
    simpa only [hzero, zero_mul] using hL
  have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hzero)
  have hb := (isLittleO_log_rpow_atTop (show 0 < 1 - d by linarith)).bound
    (show 0 < 1 / C by positivity)
  filter_upwards [eventually_ge_atTop 1, hb] with L hL hb
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hb
  calc
    C * L ^ d * Real.log L ≤ C * L ^ d * ((1 / C) * L ^ (1 - d)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (C * (1 / C)) * (L ^ d * L ^ (1 - d)) := by ring
    _ = L := by
      rw [mul_one_div_cancel hzero, one_mul, ← Real.rpow_add hLp,
        show d + (1 - d) = 1 by ring, Real.rpow_one]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qac (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
variable {α : Type*} [Fintype α] [DecidableEq α]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qjy (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qdl (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    Qab E L = Qab E 1 ∪
      QaQ E false (Real.exp 1) (Real.exp L) := by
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
lemma Qdm (E : Finset ℕ) (L : ℝ) :
    Disjoint (Qab E 1)
      (QaQ E false (Real.exp 1) (Real.exp L)) := by
  apply disjoint_left.mpr
  intro p hp hb
  have hp1 := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hp2 := (mem_Ioc.mp (mem_filter.mp hb).1).1
  omega
theorem Qae.Qdq (hP : Qae) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ Qab E L, 1 / (p : ℝ)) ≤ (3 / 4 : ℝ) * Real.log L + C := by
  obtain ⟨K, hK, hband⟩ := hP.band_error E
  refine ⟨(∑ p ∈ Qab E 1, 1 / (p : ℝ)) + 4 * K,
    add_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity), fun L hL => ?_⟩
  rw [Qdl E L hL, sum_union (Qdm E L)]
  have hb := (abs_le.mp (hband false 1 L le_rfl hL)).2
  norm_num [modFiveDensity] at hb
  simp only [one_div]
  linarith
lemma Qhv (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (∑ p : Q, 5 / ((p.val : ℝ) + 4)) ≤ 5 * ∑ p ∈ Q, 1 / (p : ℝ) := by
  rw [← sum_coe_sort Q (fun p : ℕ => 1 / (p : ℝ)), mul_sum]
  apply sum_le_sum
  intro p _
  have hp : (0 : ℝ) < p.val := by exact_mod_cast (by have := hQ p p.property; omega : 0 < p.val)
  calc
    5 / ((p.val : ℝ) + 4) ≤ 5 / (p.val : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    _ = _ := by ring
theorem Qae.QfO (hP : Qae) (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (∑ p : Qab E L, 5 / ((p.val : ℝ) + 4)) ≤ 4 * Real.log L := by
  obtain ⟨C, hC, hmass⟩ := hP.Qdq E
  filter_upwards [eventually_ge_atTop (Real.exp (20 * C)), eventually_ge_atTop (1 : ℝ)]
    with L hLC hL
  have hlog : 20 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  have hh := Qhv (Qab E L)
    (fun _ hp => (Qbz hp).two_le)
  nlinarith [hmass L hL]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
lemma QgY (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ QaQ E one a b, Real.log p / p) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (p : ℝ)⁻¹ * Qa7 E one p := by
  rw [QaQ, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hs : ModFivePrime one p ∧ p ∉ E
  · simp only [if_pos hs, Qa7]
    ring
  · simp [Qa7, hs]
theorem Qae.Qhu (hP : Qae) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ Qab E L, Real.log p / p) ≤ (3 / 4 : ℝ) * L + C := by
  obtain ⟨K, hK, herror⟩ := hP.QcW E
  let C₀ := ∑ p ∈ Qab E 1, Real.log p / p
  have hC₀ : 0 ≤ C₀ := sum_nonneg (fun p _ => div_nonneg (log_nat_nonneg p) (Nat.cast_nonneg p))
  refine ⟨C₀ + 3 * K, by positivity, fun L hL => ?_⟩
  have hab : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL
  have hxp (x : ℝ) (hx : x ∈ Set.Icc (Real.exp 1) (Real.exp L)) : 0 < x :=
    (Real.exp_pos 1).trans_le hx.1
  have hh := Qjv (Qa7 E false) (modFiveDensity false)
    K 1 1 (Real.exp 1) (Real.exp L) hK (by norm_num) (by norm_num) le_rfl hab
    (fun x : ℝ => x⁻¹)
    (fun x hx => (hasDerivAt_inv (hxp x hx).ne').differentiableAt)
    (fun x hx => by
      have hxn : x ≠ 0 := (hxp x hx).ne'
      have hc : ContDiffAt ℝ 2 (fun y : ℝ => y⁻¹) x := by fun_prop (disch := assumption)
      exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
    (fun x hx => by rw [abs_of_pos (inv_pos.mpr (hxp x hx))]; simp)
    (fun x hx => by
      rw [(hasDerivAt_inv (hxp x hx).ne').deriv]
      simp [abs_of_pos (hxp x hx), one_div])
    (fun x hx => by
      rw [Qdr]
      apply herror false x
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact he.trans hx.1)
  rw [← QgY] at hh
  have hi : (∫ x in Real.exp 1..Real.exp L, x⁻¹) = L - 1 := by
    rw [integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _),
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  rw [hi, Real.log_exp] at hh
  norm_num [modFiveDensity] at hh
  rw [Qdl E L hL, sum_union (Qdm E L)]
  have hu := (abs_le.mp hh).2
  change C₀ + _ ≤ _
  linarith
theorem Qae.QfW (hP : Qae)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (∑ p : Qab E L, (4 / ((p.val : ℝ) + 4)) * Real.log p.val) ≤ 4 * L := by
  obtain ⟨C, hC, hbound⟩ := hP.Qhu E
  filter_upwards [eventually_ge_atTop (4 * C), eventually_ge_atTop (1 : ℝ)] with L hLC hL
  have hh : (∑ p : Qab E L, (4 / ((p.val : ℝ) + 4)) * Real.log p.val) ≤
      4 * ∑ p ∈ Qab E L, Real.log p / p := by
    rw [← sum_coe_sort _ (fun p : ℕ => Real.log p / p), mul_sum]
    apply sum_le_sum
    intro p _
    have hp : (0 : ℝ) < p.val := by exact_mod_cast (Qbz p.property).pos
    calc
      (4 / ((p.val : ℝ) + 4)) * Real.log p.val ≤ (4 / p.val) * Real.log p.val :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hp (by linarith)) (log_nat_nonneg p.val)
      _ = _ := by ring
  nlinarith [hbound L hL]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma FiniteLaw.Qdw {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (Z : A → ℝ) (hZ : ∀ x, 0 ≤ Z x) (t : ℝ) (ht : 0 < t) :
    μ.probability (fun x => t < Z x) ≤ μ.average Z / t := by
  calc
    _ ≤ μ.average (fun x => Z x / t) := by
      apply μ.average_mono
      intro x
      by_cases hx : t < Z x
      · rw [if_pos hx]
        exact (one_le_div ht).mpr hx.le
      · rw [if_neg hx]
        exact div_nonneg (hZ x) ht.le
    _ = _ := by
      simp only [div_eq_mul_inv, μ.QcL]
lemma FiniteLaw.Qh3 {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (E F : A → Prop) :
    1 - μ.probability (fun x => ¬ E x) - μ.probability (fun x => ¬ F x) ≤
      μ.probability (fun x => E x ∧ F x) := by
  have hh := μ.average_mono (f := fun x =>
    1 - (if ¬ E x then 1 else 0) - (if ¬ F x then 1 else 0))
    (g := fun x => if E x ∧ F x then 1 else 0) (fun x => by
      by_cases he : E x <;> by_cases hf : F x <;> simp [he, hf])
  simpa [FiniteLaw.average, FiniteLaw.probability, mul_sub,
    sum_sub_distrib, μ.total] using hh
lemma Qes {ι : Type*} [Fintype ι] (a : ι → Bool) : 0 ≤ booleanCount a := by
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num
lemma Qhi (Q : Finset ℕ) (b : Q → Bool) : 0 ≤ paddingLog Q b := by
  apply sum_nonneg
  intro p _
  split_ifs
  · exact log_nat_nonneg p.val
  · exact le_refl _
theorem Qae.QfV (hP : Qae)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (QaI (Qab E L)).average booleanCount ≤ 4 * Real.log L := by
  filter_upwards [hP.QfO E] with L hL
  rw [Qip]
  refine le_trans (sum_le_sum fun p _ => ?_) hL
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
theorem Qae.QfY (hP : Qae)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (1 / 2 : ℝ) ≤ (QaI (Qab E L)).probability
        (fun b => booleanCount b ≤ 100 * Real.log L ∧
          paddingLog (Qab E L) b ≤ 98 * L) := by
  filter_upwards [hP.QfV E,
    hP.QfW E, eventually_ge_atTop (2 : ℝ)]
      with L hc hl hL
  let Q := Qab E L
  let μ := QaI Q
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlog : 0 < Real.log L := Real.log_pos (lt_of_lt_of_le (by norm_num) hL)
  have hcount : μ.probability (fun b => 100 * Real.log L < booleanCount b) ≤ 1 / 25 := by
    apply (μ.Qdw booleanCount Qes
      (100 * Real.log L) (by positivity)).trans
    calc
      _ ≤ (4 * Real.log L) / (100 * Real.log L) :=
        div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; norm_num
  have hsize : μ.probability (fun b => 98 * L < paddingLog Q b) ≤ 2 / 49 := by
    apply (μ.Qdw (paddingLog Q) (Qhi Q)
      (98 * L) (by positivity)).trans
    calc
      _ ≤ (4 * L) / (98 * L) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        change (QaI Q).average (paddingLog Q) ≤ 4 * L
        rw [Qir]
        exact hl
      _ = _ := by field_simp; norm_num
  have hh := μ.Qh3 (fun b => booleanCount b ≤ 100 * Real.log L)
    (fun b => paddingLog Q b ≤ 98 * L)
  simp only [not_le] at hh
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcr (η c x : ℝ) (j : ℤ) (hη : 0 < η) :
    paddingBin η c x = j ↔ (j : ℝ) * η ≤ x + c ∧ x + c < ((j : ℝ) + 1) * η := by
  rw [paddingBin, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
lemma Qhd (Q : Finset ℕ) (n : ℤ) :
    QaZ Q (fun p => decide ((p.val : ℤ) ∣ n)) =
      Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    have hpQ := Qcq Q _ hp
    exact mem_filter.mpr ⟨hpQ, by
      simpa using (QbT Q _ ⟨p, hpQ⟩).mp hp⟩
  · intro hp
    exact (QbT Q _ ⟨p, (mem_filter.mp hp).1⟩).mpr
      (by simpa using (mem_filter.mp hp).2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qau (L η : ℝ) : Finset ℤ :=
  Icc 0 ⌊100 * L / η⌋
lemma Qdf (L η : ℝ) (j : ℤ) (hη : 0 < η) :
    j ∈ Qau L η ↔ 0 ≤ j ∧ (j : ℝ) * η ≤ 100 * L := by
  rw [Qau, mem_Icc, Int.le_floor, le_div_iff₀ hη]
lemma Qhg {L η x : ℝ} (hη : 0 < η)
    (hx : 0 ≤ x) (hxL : x ≤ 100 * L) :
    paddingBin η 0 x ∈ Qau L η := by
  change ⌊(x + 0) / η⌋ ∈ Icc 0 ⌊100 * L / η⌋
  rw [add_zero, mem_Icc]
  exact ⟨Int.floor_nonneg.mpr (div_nonneg hx hη.le),
    Int.floor_mono (div_le_div_of_nonneg_right hxL hη.le)⟩
lemma Qhe (L η : ℝ) (hL : 0 ≤ L) (hη : 0 < η) :
    ((Qau L η).card : ℝ) ≤ 100 * L / η + 1 := by
  have hf : 0 ≤ ⌊100 * L / η⌋ := Int.floor_nonneg.mpr (by positivity)
  have hc : ((Qau L η).card : ℝ) = (⌊100 * L / η⌋ : ℝ) + 1 := by
    have hh := Int.card_Icc_of_le 0 ⌊100 * L / η⌋
      (show (0 : ℤ) ≤ ⌊100 * L / η⌋ + 1 by omega)
    simp only [sub_zero] at hh
    change ((Icc (0 : ℤ) ⌊100 * L / η⌋).card : ℝ) = _
    exact_mod_cast hh
  rw [hc]
  linarith [Int.floor_le (100 * L / η)]
def Qar (L η : ℝ) (d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    paddingBin η 0 (Real.log (d * q : ℕ)) ∈ Qau L η
lemma Qhn (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) :
    ((Qaq Q b).primeFactors.card : ℝ) = booleanCount b := by
  rw [Qct Q hQ b, Qcp,
    QcM]
  rfl
lemma Qhw (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {L η : ℝ} (hη : 0 < η) (d : ℕ) (hd : 0 < d)
    (hdL : Real.log d ≤ 2 * L) (b : Q → Bool)
    (hb : booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L) :
    Qar L η d (Qaq Q b) := by
  refine ⟨?_, ?_⟩
  · rw [Qhn Q hQ b]
    exact hb.1
  · apply Qhg hη (log_nat_nonneg _)
    have hq : 0 < Qaq Q b :=
      QiG Q hQ (Qdn Q b)
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hq0 : (Qaq Q b : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Nat.cast_mul, Real.log_mul hd0 hq0, Qhp Q hQ b]
    linarith [hb.2]
lemma Qiq (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (QaI Q).probability
      (fun b => booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L))
    (d : ℕ) (hd : 0 < d) (hdL : Real.log d ≤ 2 * L) :
    (1 / 2 : ℝ) ≤ (QaI Q).probability
      (fun b => Qar L η d (Qaq Q b)) := by
  apply hhalf.trans
  apply FiniteLaw.average_mono
  intro b
  by_cases hb : booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L
  · have he := Qhw Q hQ hη d hd hdL b hb
    simp only [if_pos hb, if_pos he, le_refl]
  · simp only [if_neg hb]
    split_ifs <;> norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qby (Q : Finset ℕ) (L η : ℝ) (d : ℕ) : ℝ :=
  ∑ q ∈ QaF Q,
    if Qar L η d q then
      (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0
noncomputable def QaR (D Q : Finset ℕ) (L η : ℝ) : ℝ :=
  ∑ j ∈ Qau L η, ∑ d ∈ D, ∑ q ∈ QaF Q,
    if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
        (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
    then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0
lemma Qhs (L η : ℝ) (d q : ℕ) (hη : 0 < η) :
    (∑ j ∈ Qau L η,
      if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
          Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
      then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0) =
      if Qar L η d q then
        (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0 := by
  have hi (j : ℤ) :
      ((j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η) ↔
        paddingBin η 0 (Real.log (d * q : ℕ)) = j := by
    simpa only [add_zero] using
      (Qcr η 0 (Real.log (d * q : ℕ)) j hη).symm
  simp only [hi, Qar]
  by_cases hc : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L
  · simp [hc]
  · simp [hc]
lemma Qi8 (D Q : Finset ℕ) (L η : ℝ) (hη : 0 < η) :
    QaR D Q L η = ∑ d ∈ D, Qby Q L η d := by
  unfold QaR Qby
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  exact Qhs L η d q hη
lemma Qhk (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (L η : ℝ) (d : ℕ) :
    Qby Q L η d =
      (Qad Q / d) * (QaI Q).probability
        (fun b => Qar L η d (Qaq Q b)) := by
  let T : ℝ := ∑ q ∈ QaF Q,
    ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
      (if Qar L η d q then 1 else 0)
  have hP := Qio Q hQ
    (fun q => if Qar L η d q then 1 else 0)
  change (QaI Q).probability
    (fun b => Qar L η d (Qaq Q b)) =
      (Qad Q)⁻¹ * T at hP
  have he : Qby Q L η d = (1 / (d : ℝ)) * T := by
    unfold Qby T
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    by_cases h : Qar L η d q
    · simp only [if_pos h, mul_one, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [if_neg h, mul_zero]
  rw [he, hP]
  have hS := Qcu Q
  simp only [div_eq_mul_inv, one_mul]
  symm
  calc
    _ = (Qad Q * (Qad Q)⁻¹) *
        ((d : ℝ)⁻¹ * T) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hS.ne', one_mul]
lemma Qdk (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (QaI Q).probability
      (fun b => booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L))
    (d : ℕ) (hd : 0 < d) (hdL : Real.log d ≤ 2 * L) :
    (Qad Q / d) * (1 / 2) ≤ Qby Q L η d ∧
      Qby Q L η d ≤ Qad Q / d := by
  rw [Qhk Q hQ]
  have hfactor : 0 ≤ Qad Q / (d : ℝ) :=
    div_nonneg (Qcu Q).le (Nat.cast_nonneg d)
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Qiq Q hQ hη hhalf d hd hdL) hfactor
  · exact (mul_le_mul_of_nonneg_left
      ((QaI Q).Qh4 _) hfactor).trans_eq (mul_one _)
theorem Qi7 (D Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (QaI Q).probability
      (fun b => booleanCount b ≤ 100 * Real.log L ∧ paddingLog Q b ≤ 98 * L))
    (hD : ∀ d ∈ D, 0 < d ∧ Real.log d ≤ 2 * L) :
    (1 / 2 : ℝ) * Qad Q * (∑ d ∈ D, 1 / (d : ℝ)) ≤
        QaR D Q L η ∧
      QaR D Q L η ≤
        Qad Q * (∑ d ∈ D, 1 / (d : ℝ)) := by
  rw [Qi8 D Q L η hη]
  have hl : (1 / 2 : ℝ) * Qad Q * (∑ d ∈ D, 1 / (d : ℝ)) =
      ∑ d ∈ D, (Qad Q / d) * (1 / 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  have hu : Qad Q * (∑ d ∈ D, 1 / (d : ℝ)) =
      ∑ d ∈ D, Qad Q / d := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [hl, hu]
  constructor
  · exact sum_le_sum fun d hd =>
      (Qdk Q hQ hη hhalf d (hD d hd).1 (hD d hd).2).1
  · exact sum_le_sum fun d hd =>
      (Qdk Q hQ hη hhalf d (hD d hd).1 (hD d hd).2).2
theorem Qae.Qf2 (hP : Qae)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : Finset ℕ) (η : ℝ), 0 < η →
      (∀ d ∈ D, 0 < d ∧ Real.log d ≤ 2 * L) →
      (1 / 2 : ℝ) * Qad (Qab E L) *
          (∑ d ∈ D, 1 / (d : ℝ)) ≤ QaR D (Qab E L) L η ∧
        QaR D (Qab E L) L η ≤
          Qad (Qab E L) * (∑ d ∈ D, 1 / (d : ℝ)) := by
  filter_upwards [hP.QfY E] with L hL
  intro D η hη hD
  exact Qi7 D _ (fun _ hp => Qbz hp) hη hL hD
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qaa (W L : ℝ) : ℕ :=
  ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊
lemma Qdv (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    Qal (L ^ (199 / 200 : ℝ)) W (Qaa W L) ≤ L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qaa W L : ℝ) ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W) :=
    Nat.floor_le (by positivity)
  have hj' := (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
  unfold Qal
  calc
    _ = Real.exp (Real.log L * (199 / 200 : ℝ) + 6 * W * Qaa W L) := by
      rw [Real.rpow_def_of_pos hLp, Real.exp_add]
    _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L := Real.exp_log hLp
lemma Qc2 (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ Qaa W L := by
  filter_upwards [eventually_ge_atTop (Real.exp (1200 * W))] with L hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hl : 1200 * W ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hl0 : 0 ≤ Real.log L := le_trans (by positivity : (0 : ℝ) ≤ 1200 * W) hl
  unfold Qaa
  apply (Nat.le_floor_iff (by positivity : 0 ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W))).mpr
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 6 * W)).mpr
  linarith
theorem Qae.Qc0 (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ Qaa W L ∧
      Qal (L ^ (199 / 200 : ℝ)) W (Qaa W L) ≤ L ∧
      ∀ i : ℕ, (QaH E (L ^ (199 / 200 : ℝ)) W i).Nonempty ∧
        W ≤ (∑ p ∈ QaH E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ∧
        (∑ p ∈ QaH E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ≤ 2 * W := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨A₀, _, hmass⟩ := hP.QeI E W hWp
  have hlarge := (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop A₀)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Qc2 W hWp,
    hlarge] with L hL hJ hA
  exact ⟨hJ, Qdv W L hWp hL,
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
def classAt (c : CrudeWordCode R N R) (i : Fin N) : c.usedClasses :=
  ⟨c.2.1 i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
def primeData (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : PrimeSlotData R N where
  forward := c.1
  row := c.2.2.1
  isPadding := c.2.2.2
  prime i := value (c.classAt i)
def numericalWord (c : CrudeWordCode R N R) (value : c.usedClasses → ℕ) : List SignedStep :=
  (c.primeData value).word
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
end CrudeWordCode
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev QcD (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : QcD J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι δ : Type*} [Fintype ι] [Fintype δ]
lemma Qju (B : ι → ι → ℝ) (g a : ι → ℝ) (c : ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hg : ∀ i, 0 < g i)
    (hrow : ∀ i, ∑ j, B i j * g j / g i ≤ c * a i)
    (v : ι → ℝ) (i : ι) :
    (∑ j, B i j * v j) ^ 2 ≤
      (c * a i) * ∑ j, B i j * g i / g j * (v j) ^ 2 := by
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun j => B i j * g j / g i)
    (g := fun j => B i j * g i / g j * (v j) ^ 2)
    (r := fun j => B i j * v j)
    (fun j _ => div_nonneg (mul_nonneg (hB i j) (hg j).le) (hg i).le)
    (fun j _ => mul_nonneg (div_nonneg (mul_nonneg (hB i j) (hg i).le) (hg j).le) (sq_nonneg _))
    (fun j _ => le_of_eq (by field_simp [(hg i).ne', (hg j).ne']))
  exact hcs.trans (mul_le_mul_of_nonneg_right (hrow i)
    (sum_nonneg (fun j _ => mul_nonneg
      (div_nonneg (mul_nonneg (hB i j) (hg i).le) (hg j).le) (sq_nonneg _))))
lemma Qjp (B : ι → ι → ℝ) (g a : ι → ℝ) (c : ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hsymm : ∀ i j, B i j = B j i)
    (hlevel : ∀ i j, B i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, B i j * g j / g i ≤ c * a i) (j : ι) :
    ∑ i, a i * B i j * g i / g j ≤ c * (a j) ^ 2 := by
  have heq : (∑ i, a i * B i j * g i / g j) =
      a j * ∑ i, B j i * g i / g j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hij : B i j = 0
    · simp [hij, ← hsymm i j]
    · rw [hlevel i j hij, hsymm i j]
      ring
  rw [heq]
  calc
    _ ≤ a j * (c * a j) := mul_le_mul_of_nonneg_left (hrow j) (ha j)
    _ = _ := by ring
theorem Qjq (B : ι → ι → ℝ)
    (g a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hB : ∀ i j, 0 ≤ B i j) (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 ≤ a i)
    (hsymm : ∀ i j, B i j = B j i)
    (hlevel : ∀ i j, B i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, B i j * g j / g i ≤ c * a i)
    (v : ι → ℝ) :
    ∑ i, (∑ j, B i j * v j) ^ 2 ≤ c ^ 2 * ∑ i, (a i) ^ 2 * (v i) ^ 2 := by
  calc
    _ ≤ ∑ i, (c * a i) * ∑ j, B i j * g i / g j * (v j) ^ 2 :=
      sum_le_sum (fun i _ => Qju B g a c hB hg hrow v i)
    _ = c * ∑ j, (∑ i, a i * B i j * g i / g j) * (v j) ^ 2 := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ c * ∑ j, (c * (a j) ^ 2) * (v j) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right
        (Qjp B g a c ha hsymm hlevel hrow j) (sq_nonneg _)
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
theorem QdO (A : ι → ι → ℂ)
    (g a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 ≤ a i)
    (hsymm : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i j, A i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * g j / g i ≤ c * a i)
    (v : ι → ℂ) :
    ∑ i, ‖∑ j, A i j * v j‖ ^ 2 ≤ c ^ 2 * ∑ i, (a i) ^ 2 * ‖v i‖ ^ 2 := by
  apply le_trans _ (Qjq (fun i j => ‖A i j‖) g a c hc
    (fun i j => norm_nonneg _) hg ha hsymm
    (fun i j hij => hlevel i j (fun hz => hij (by simp [hz]))) hrow (fun i => ‖v i‖))
  apply sum_le_sum
  intro i _
  apply (sq_le_sq₀ (norm_nonneg _)
    (sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr
  simpa only [norm_mul] using norm_sum_le univ (fun j => A i j * v j)
theorem QgH (A : δ → ι → ι → ℂ) (a : δ → ι → ℝ)
    (c M : ℝ) (v : ι → ℂ)
    (hlocal : ∀ d, ∑ i, ‖∑ j, A d i j * v j‖ ^ 2 ≤
      c ^ 2 * ∑ i, (a d i) ^ 2 * ‖v i‖ ^ 2)
    (hdegree : ∀ i, v i ≠ 0 → ∑ d, (a d i) ^ 2 ≤ M) :
    ∑ d, ∑ i, ‖∑ j, A d i j * v j‖ ^ 2 ≤ c ^ 2 * M * ∑ i, ‖v i‖ ^ 2 := by
  calc
    _ ≤ ∑ d, c ^ 2 * ∑ i, (a d i) ^ 2 * ‖v i‖ ^ 2 := sum_le_sum (fun d _ => hlocal d)
    _ = c ^ 2 * ∑ i, (∑ d, (a d i) ^ 2) * ‖v i‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      simp only [sum_mul]
    _ ≤ c ^ 2 * ∑ i, M * ‖v i‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_right (hdegree i hi) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, mul_assoc]
theorem Qjt
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (A : ι → ι → ℂ) (hT : ∀ v i, T v i = ∑ j, A i j * v j)
    (g a : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ i, 0 < g i) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hsymm : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i j, A i j ≠ 0 → a i = a j)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * g j / g i ≤ c * a i) : ‖T‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro v
  have hlocal := QdO A g a c hc hg ha hsymm hlevel hrow
    (fun i => v i)
  have hsum : (∑ i, (a i) ^ 2 * ‖v i‖ ^ 2) ≤ ∑ i, ‖v i‖ ^ 2 := by
    apply sum_le_sum
    intro i _
    have hi : (a i) ^ 2 ≤ 1 := by nlinarith [ha i, ha1 i]
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans_eq (one_mul _)
  have hs : ‖T v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [hT] using hlocal.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have hn : 0 ≤ c * ‖v‖ := mul_nonneg hc (norm_nonneg _)
  nlinarith [norm_nonneg (T v)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qdh {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (C : ℝ) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∑ i, b i ≤ C * Fintype.card ι) :
    ∏ i, b i ≤ C ^ Fintype.card ι := by
  classical
  by_cases hn : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp
  have hp : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmean := Real.geom_mean_le_arith_mean (univ : Finset ι) (fun _ => (1 : ℝ)) b
    (fun _ _ => zero_le_one) (by simpa using hp) (fun i _ => hb i)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at hmean
  have hbound : (∏ i, b i) ^ ((Fintype.card ι : ℝ)⁻¹) ≤ C :=
    hmean.trans ((div_le_iff₀ hp).mpr hsum)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg (fun i _ => hb i)) _) hbound
    (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun i _ => hb i)) hn] at hpow
  exact hpow
noncomputable def centerMagnitude (θ : ℝ) (lit : Bool) : ℝ :=
  |(if lit then 1 else 0) - θ|
lemma Qb0 (θ : ℝ) (lit : Bool) : 0 ≤ centerMagnitude θ lit :=
  abs_nonneg _
lemma QcN (θ : ℝ) (lit : Bool) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    centerMagnitude θ lit ≤ 1 := by
  cases lit <;> simp [centerMagnitude, abs_of_nonneg, abs_of_nonpos, hθ, sub_nonneg.mpr hθ1]
  all_goals linarith
lemma Qex (θ : ℝ) (lit : Bool) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    centerMagnitude θ lit ≤ (if lit then 1 else 0) + θ := by
  cases lit <;> simp [centerMagnitude, abs_of_nonneg, abs_of_nonpos, hθ, sub_nonneg.mpr hθ1]
  all_goals linarith
lemma Qey {α : Type*} [Fintype α]
    (θ : α → ℝ) (lit : α → Bool) (hθ : ∀ p, 0 ≤ θ p) (hθ1 : ∀ p, θ p ≤ 1) :
    (∑ p, centerMagnitude (θ p) (lit p)) ≤
      (∑ p, if lit p then (1 : ℝ) else 0) + ∑ p, θ p := by
  rw [← sum_add_distrib]
  exact sum_le_sum (fun p _ => Qex _ _ (hθ p) (hθ1 p))
lemma Qi4
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*} [∀ i, Fintype (P i)]
    (θ : (i : ι) → P i → ℝ) (lit : (i : ι) → P i → Bool)
    (hθ : ∀ i p, 0 ≤ θ i p) (hθ1 : ∀ i p, θ i p ≤ 1) :
    (∑ x : (i : ι) → P i, (∏ i, centerMagnitude (θ i (x i)) (lit i (x i))) ^ 2) ≤
      ∏ i, ((∑ p : P i, if lit i p then (1 : ℝ) else 0) + ∑ p, θ i p) := by
  classical
  calc
    _ ≤ ∑ x : (i : ι) → P i, ∏ i, centerMagnitude (θ i (x i)) (lit i (x i)) := by
      apply sum_le_sum
      intro x _
      have h0 : 0 ≤ ∏ i, centerMagnitude (θ i (x i)) (lit i (x i)) :=
        prod_nonneg (fun i _ => Qb0 _ _)
      have h1 : (∏ i, centerMagnitude (θ i (x i)) (lit i (x i))) ≤ 1 :=
        prod_le_one (fun i _ => Qb0 _ _) (fun i _ =>
          QcN _ _ (hθ i _) (hθ1 i _))
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h1 h0
    _ = ∏ i, ∑ p, centerMagnitude (θ i p) (lit i p) :=
      (Fintype.prod_sum (fun i p => centerMagnitude (θ i p) (lit i p))).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i _
        exact sum_nonneg (fun p _ => Qb0 _ _)
      · intro i _
        exact Qey (θ i) (lit i) (hθ i) (hθ1 i)
lemma QdI {ι : Type*} [Fintype ι] (ω V : ι → ℝ) (W : ℝ)
    (hV : ∀ i, V i ≤ 2 * W)
    (hdegree : ∑ i, ω i ≤ 6 * W * Fintype.card ι) :
    ∑ i, (ω i + V i) ≤ (8 * W) * Fintype.card ι := by
  have hv : (∑ i, V i) ≤ (2 * W) * Fintype.card ι := by
    calc
      _ ≤ ∑ _i : ι, 2 * W := sum_le_sum (fun i _ => hV i)
      _ = _ := by simp; ring
  rw [sum_add_distrib]
  exact (add_le_add hdegree hv).trans_eq (by ring)
theorem Qi3
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*} [∀ i, Fintype (P i)]
    (θ : (i : ι) → P i → ℝ) (lit : (i : ι) → P i → Bool)
    (W : ℝ)
    (hθ : ∀ i p, 0 ≤ θ i p) (hθ1 : ∀ i p, θ i p ≤ 1)
    (hV : ∀ i, ∑ p, θ i p ≤ 2 * W)
    (hdegree : (∑ i, ∑ p : P i, if lit i p then (1 : ℝ) else 0) ≤
      6 * W * Fintype.card ι) :
    (∑ x : (i : ι) → P i, (∏ i, centerMagnitude (θ i (x i)) (lit i (x i))) ^ 2) ≤
      (8 * W) ^ Fintype.card ι := by
  classical
  apply (Qi4 θ lit hθ hθ1).trans
  apply Qdh
  · intro i
    exact add_nonneg (sum_nonneg (fun p _ => by split_ifs <;> norm_num))
      (sum_nonneg (fun p _ => hθ i p))
  · exact QdI (fun i => ∑ p : P i, if lit i p then (1 : ℝ) else 0)
      (fun i => ∑ p, θ i p) W hV hdegree
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def centeredTuple (P : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹)
noncomputable def paddingDensity (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) : ℝ := by
  classical
  exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2
noncomputable def integerEdgeKeep (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) : Prop :=
  paddingDensity Q u eligible g n ≤ K / L ∧ extra n
noncomputable def Qai (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℝ := by
  classical
  exact if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra m
    then L * u q * center n / (g n * g m) else 0
noncomputable def QaP {ι : Type*} [Fintype ι]
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d : ℕ) (i j : ι) : ℝ :=
  ∑ q ∈ Q, (Qai Q u eligible g center L K extra h d q (site i) (site j) +
    Qai Q u eligible g center L K extra h d q (site j) (site i))
lemma Qgv {ι : Type*} [Fintype ι]
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d : ℕ) (i j : ι) :
    QaP site Q u eligible g center L K extra h d i j =
      QaP site Q u eligible g center L K extra h d j i := by
  simp only [QaP, add_comm]
lemma QdK {ι : Type*} [Fintype ι]
    (site : ι → ℤ) (hinj : Function.Injective site) (n : ℤ)
    (C : ℝ) (hC : 0 ≤ C) : (∑ i, if site i = n then C else 0) ≤ C := by
  classical
  by_cases hex : ∃ i, site i = n
  · obtain ⟨i, hi⟩ := hex
    have heq (j : ι) : site j = n ↔ j = i := by
      constructor
      · intro hj
        exact hinj (hj.trans hi.symm)
      · rintro rfl
        exact hi
    simp [heq]
  · have hn (i : ι) : site i ≠ n := fun hi => hex ⟨i, hi⟩
    simpa [hn] using hC
lemma Qht (h q d : ℕ) (n m : ℤ)
    (hm : m = n + (h * q * d : ℕ)) : (q : ℤ) ∣ m ↔ (q : ℤ) ∣ n := by
  rw [hm]
  apply dvd_add_left
  norm_cast
  exact dvd_mul_of_dvd_left (dvd_mul_left q h) d
noncomputable def QaE (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) : ℝ := by
  classical
  exact if eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
    then L * u q / (g n) ^ 2 else 0
lemma QbK (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) (hL : 0 ≤ L) (hu : 0 ≤ u q) :
    0 ≤ QaE Q u eligible g L K extra n q := by
  unfold QaE
  split_ifs
  · exact div_nonneg (mul_nonneg hL hu) (sq_nonneg _)
  · exact le_rfl
lemma QdD (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (hL : 0 < L) (hK : 0 ≤ K) :
    ∑ q ∈ Q, QaE Q u eligible g L K extra n q ≤ K := by
  classical
  by_cases hk : integerEdgeKeep Q u eligible g L K extra n
  · have heq : (∑ q ∈ Q, QaE Q u eligible g L K extra n q) =
        L * paddingDensity Q u eligible g n := by
      simp only [QaE, paddingDensity]
      rw [← mul_div_assoc, mul_sum, sum_div]
      apply sum_congr rfl
      intro q _
      by_cases hq : eligible q ∧ (q : ℤ) ∣ n
      · simp [hq.1, hq.2, hk]
      · simp only [show ¬(eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n) from
          fun hh => hq ⟨hh.1, hh.2.1⟩, hq, ite_false, mul_zero, zero_div]
    rw [heq]
    calc
      _ ≤ L * (K / L) := mul_le_mul_of_nonneg_left hk.1 hL.le
      _ = K := by field_simp
  · simpa [QaE, hk] using hK
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → Type*} [∀ i, Fintype (P i)]
noncomputable def familyCenter (value : (i : α) → P i → ℕ)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (n : ℤ) : ℝ :=
  ∏ i, ((if (value i (x i) : ℤ) ∣ offset i (x i) + n then 1 else 0) - (value i (x i) : ℝ)⁻¹)
noncomputable def familyTuple (value : (i : α) → P i → ℕ) (x : (i : α) → P i) : ℕ :=
  ∏ i, value i (x i)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma Qc4 (value : (i : α) → P i → ℕ)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (n : ℤ) :
    |familyCenter value offset x n| =
      ∏ i, centerMagnitude (value i (x i) : ℝ)⁻¹ (decide ((value i (x i) : ℤ) ∣ offset i (x i) + n)) := by
  simp [familyCenter, abs_prod, centerMagnitude]
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma Qf9 (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (n : ℤ) :
    |familyCenter value offset x n| ≤ 1 := by
  rw [Qc4]
  apply prod_le_one
  · intro i _
    exact Qb0 _ _
  · intro i _
    have hp : (1 : ℝ) ≤ value i (x i) := by exact_mod_cast (hprime i (x i)).one_lt.le
    exact QcN _ _ (by positivity) ((inv_le_one₀ (by positivity)).mpr hp)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma Qck (value : (i : α) → P i → ℕ)
    (offset : (i : α) → P i → ℤ) (x : (i : α) → P i) (h q : ℕ) (n : ℤ) :
    familyCenter value offset x (n + (h * q * familyTuple value x : ℕ)) =
      familyCenter value offset x n := by
  unfold familyCenter
  apply prod_congr rfl
  intro i _
  have hdiv : value i (x i) ∣ h * q * familyTuple value x :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => value i (x i)) (mem_univ i)) (h * q)
  have hdivInt : (value i (x i) : ℤ) ∣ (h * q * familyTuple value x : ℕ) := by exact_mod_cast hdiv
  simp only [← add_assoc, dvd_add_left hdivInt]
theorem Qga (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (n : ℤ) (W : ℝ)
    (hV : ∀ i, ∑ p, (value i p : ℝ)⁻¹ ≤ 2 * W)
    (hdegree : (∑ i, ∑ p : P i, if (value i p : ℤ) ∣ offset i p + n then (1 : ℝ) else 0) ≤
      6 * W * Fintype.card α) :
    (∑ x : (i : α) → P i, |familyCenter value offset x n| ^ 2) ≤
      (8 * W) ^ Fintype.card α := by
  simp only [Qc4]
  apply Qi3 (fun i p => (value i p : ℝ)⁻¹)
    (fun i p => decide ((value i p : ℤ) ∣ offset i p + n)) W
  · intro i p
    positivity
  · intro i p
    have hp : (1 : ℝ) ≤ value i p := by exact_mod_cast (hprime i p).one_lt.le
    exact (inv_le_one₀ (by positivity)).mpr hp
  · exact hV
  · simpa using hdegree
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma Qcl (value : (i : α) → P i → ℕ)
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
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma Qb1 (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) (n : ℤ) :
    familyCenter value (fun _ _ => 0) x n = centeredTuple (familyTuple value x).primeFactors n := by
  classical
  rw [Qcl value hprime x hinj, centeredTuple, prod_image]
  · simp only [familyCenter, zero_add]
  · exact fun i _ j _ hij => hinj hij
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qbo {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma QeM {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : QcD J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Squarefree (columnTuple w i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ l _ hne
    change IsRelPrime (w j i).val (w l i).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime j _ (w j i).property)
      (hprime l _ (w l i).property)).mpr
      (fun he => hne (Qbo (fun j => w j i) hdisjoint he))
  · intro j _
    exact (hprime j _ (w j i).property).squarefree
theorem Qcx {J : ℕ} {P : Fin J → Finset ℕ}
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
noncomputable def Qat {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)
lemma QhU {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∑ d ∈ Qat P, 1 / (d : ℝ)) =
      ∏ j, ∑ p ∈ P j, 1 / (p : ℝ) := by
  rw [Qat, sum_image]
  · calc
      _ = ∑ x : (j : Fin J) → P j, ∏ j, 1 / ((x j).val : ℝ) := by
        apply sum_congr rfl
        intro x _
        simp only [Nat.cast_prod, one_div, prod_inv_distrib]
      _ = ∏ j, ∑ p : P j, 1 / (p.val : ℝ) :=
        (Fintype.prod_sum (fun j (p : P j) => 1 / (p.val : ℝ))).symm
      _ = _ := by
        apply prod_congr rfl
        intro j _
        exact sum_coe_sort (P j) (fun p : ℕ => 1 / (p : ℝ))
  · intro x _ y _ hxy
    exact Qcx hprime hdisjoint hxy
lemma QeF {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : Qal A W J ≤ L)
    {d : ℕ} (hd : d ∈ Qat (fun j : Fin J => QaH E A W j)) :
    0 < d ∧ Real.log d ≤ 2 * L := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  constructor
  · exact prod_pos fun j _ => (Qbk (x j).property).1.pos
  · exact (QeE hA hW hL
      (fun j => (x j).val) (fun j => (x j).property)).le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def primeTuplePool {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.biUnion P
lemma QbU {J : ℕ} {P : Fin J → Finset ℕ} {p : ℕ} :
    p ∈ primeTuplePool P ↔ ∃ j, p ∈ P j := by
  simp only [primeTuplePool, mem_biUnion, mem_univ, true_and]
lemma QhW {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime) {p : ℕ} (hp : p ∈ primeTuplePool P) :
    p.Prime := by
  obtain ⟨j, hj⟩ := QbU.mp hp
  exact hprime j p hj
lemma QbB (S : Finset ℕ) :
    Qac S = ∑ p ∈ S, 1 / (p : ℝ) := by
  unfold Qac
  simpa only [one_div] using sum_coe_sort S (fun p : ℕ => 1 / (p : ℝ))
lemma QhN {S T : Finset ℕ} (hST : S ⊆ T) :
    Qac S ≤ Qac T := by
  rw [QbB, QbB]
  exact sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)
lemma QhV {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Qac (primeTuplePool P) = ∑ j, Qac (P j) := by
  simp only [QbB, primeTuplePool]
  apply sum_biUnion
  intro j _ l _ hne
  exact hdisjoint j l (Ne.symm hne)
lemma Qcw {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {d : ℕ} (hd : d ∈ Qat P) :
    Squarefree d ∧ d.primeFactors.card = J ∧ d.primeFactors ⊆ primeTuplePool P := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  have hf : (∏ j, (x j).val).primeFactors = univ.image (fun j => (x j).val) :=
    Qcl (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) x (Qbo x hdisjoint)
  refine ⟨?_, ?_, ?_⟩
  · exact QeM (fun j (_ : Fin 1) => x j) 0 hprime hdisjoint
  · rw [hf, card_image_of_injective _ (Qbo x hdisjoint),
      card_univ, Fintype.card_fin]
  · rw [hf]
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact QbU.mpr ⟨j, (x j).property⟩
lemma QiH (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {q : ℕ} (hq : q ∈ QaF Q) : Squarefree q := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  have hprime (p : ℕ) (hp : p ∈ U) := hQ p ((mem_powerset.mp hU) hp)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hne
    change IsRelPrime p r
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime p hp) (hprime r hr)).mpr hne
  · intro p hp
    exact (hprime p hp).squarefree
noncomputable def Qaw (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (QaF Q).filter (fun q => q.primeFactors.card ≤ M)
noncomputable def QbA {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (M : ℕ) (eligible : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((Qat P).product (Qaw Q M)).filter
    (fun dq => eligible dq.1 dq.2)
lemma Qbv {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {M : ℕ} {eligible : ℕ → ℕ → Prop} {dq : ℕ × ℕ} :
    dq ∈ QbA P Q M eligible ↔
      dq.1 ∈ Qat P ∧ dq.2 ∈ QaF Q ∧
        dq.2.primeFactors.card ≤ M ∧ eligible dq.1 dq.2 := by
  rcases dq with ⟨d, q⟩
  simp only [QbA, Qaw, Finset.product_eq_sprod,
    mem_filter, Finset.mem_product]
  tauto
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qbb (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)
namespace Qbb
variable {R T : ℕ} {P Q : Finset ℕ}
def decode (e : Qbb R T P Q) : List SignedStep :=
  e.2.1.numericalWord (joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val))
noncomputable def weight (e : Qbb R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
end Qbb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure Qbg (h J M : ℕ) where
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
namespace Qbg
variable {h J M : ℕ} (F : Qbg h J M)
lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp
end Qbg
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qah (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) : Finset ℕ := QaH E A W j.val
noncomputable def QaW (E : Finset ℕ) (A W : ℝ) (J : ℕ) : Finset ℕ :=
  primeTuplePool (Qah E A W J)
lemma Qbj (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) (p : ℕ) (hp : p ∈ Qah E A W J j) : p.Prime :=
  (Qbk hp).1
lemma Qbi (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (j l : Fin J) (hne : l ≠ j) :
    Disjoint (Qah E A W J j) (Qah E A W J l) :=
  QeD E A W hA hW
    (fun he => hne (Fin.ext he.symm))
lemma QeA (E : Finset ℕ) (A W L : ℝ) (J : ℕ) :
    Disjoint (QaW E A W J) (Qab E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨j, hj⟩ := QbU.mp hp
  exact (disjoint_left.mp (QeH E A W L j.val)) hj hq
noncomputable def QcJ (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) : Qbg h J M where
  P := QaW E A W J
  Q := Qab E L
  pairs := QbA (Qah E A W J) (Qab E L) M eligible
  primeP p hp := QhW (Qbj E A W J) hp
  primeQ _ hp := Qbz hp
  disjoint := QeA E A W L J
  excluded p hp := by
    obtain ⟨j, hj⟩ := QbU.mp hp
    intro hph
    have hs := Qbk hj
    exact hs.2.2.1 (hE p hs.1 hph)
  tuple_squarefree dq hdq :=
    (Qcw _ (Qbj E A W J)
      (Qbi E A W J hA hW) (Qbv.mp hdq).1).1
  padding_squarefree dq hdq :=
    QiH _ (fun _ hp => Qbz hp)
      (Qbv.mp hdq).2.1
  tuple_card dq hdq :=
    (Qcw _ (Qbj E A W J)
      (Qbi E A W J hA hW) (Qbv.mp hdq).1).2.1
  padding_card dq hdq := (Qbv.mp hdq).2.2.1
  tuple_pool dq hdq :=
    (Qcw _ (Qbj E A W J)
      (Qbi E A W J hA hW) (Qbv.mp hdq).1).2.2
  padding_pool dq hdq :=
    QiF _ (fun _ hp => Qbz hp)
      (Qbv.mp hdq).2.1
lemma Qeb (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ) :
    (d, q) ∈ (QcJ h J M E A W L eligible hA hW hE).pairs ↔
      d ∈ Qat (Qah E A W J) ∧
        q ∈ QaF (Qab E L) ∧
          q.primeFactors.card ≤ M ∧ eligible d q := Qbv
lemma Qez (E : Finset ℕ) (A W : ℝ) (J : ℕ) (j : Fin J) :
    Qah E A W J j ⊆ QaW E A W J := by
  intro p hp
  exact QbU.mpr ⟨j, hp⟩
lemma Qhl (E : Finset ℕ) (L : ℝ) {p : ℕ}
    (hp : p ∈ Qab E L) : (p : ℝ) ≤ Real.exp L :=
  Qg1 (Real.exp_pos _).le (Finset.mem_sdiff.mp hp).1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QeB (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Qac (QaW E A W J) =
      ∑ j : Fin J, Qac (Qah E A W J j) :=
  QhV _ (Qbi E A W J hA hW)
lemma QeC (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hmass : ∀ j : Fin J,
      W ≤ Qac (Qah E A W J j) ∧
        Qac (Qah E A W J j) ≤ 2 * W) :
    (J : ℝ) * W ≤ Qac (QaW E A W J) ∧
      Qac (QaW E A W J) ≤ J * (2 * W) := by
  rw [QeB E A W J hA hW]
  constructor
  · calc
      _ = ∑ _j : Fin J, W := by simp
      _ ≤ _ := sum_le_sum (fun j _ => (hmass j).1)
  · calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => (hmass j).2)
      _ = _ := by simp
lemma Qdt (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    (Qaa W L : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (Qaa W L : ℝ) ≤
      ((1 / 200 : ℝ) * Real.log L) / (6 * W) := Nat.floor_le (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
theorem Qae.QfP (hP : Qae)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      Qac (Qab E L) ≤ Real.log L := by
  obtain ⟨C, hC, hm⟩ := hP.Qdq E
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp (4 * C))]
      with L hL hLC
  have hlog : 4 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  rw [QbB]
  linarith [hm L hL]
theorem Qae.Qcj (hP : Qae)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := Qaa W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ Qac (Qah E A W J j) ∧
        Qac (Qah E A W J j) ≤ 2 * W ∧
        Qac (Qah E A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ Qac (QaW E A W J) ∧
      Qac (QaW E A W J) ≤ Real.log L / 600 ∧
      Qac (QaW E A W J) ≤ L ^ (2 : ℕ) ∧
      Qac (Qab E L) ≤ L ^ (2 : ℕ) := by
  filter_upwards [hP.Qc0 E W hW,
    hP.QfP E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  let J := Qaa W L
  let A := L ^ (199 / 200 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := Real.rpow_nonneg hLp.le _
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hmass (j : Fin J) :
      W ≤ Qac (Qah E A W J j) ∧
        Qac (Qah E A W J j) ≤ 2 * W := by
    simpa only [QbB, Qah, A] using (hs.2.2 j.val).2
  have hp := QeC E A W J hA hWp.le hmass
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hs.1
  have hpoolone : 1 ≤ Qac (QaW E A W J) := by
    have hprod : 1 ≤ (J : ℝ) * W := hW.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hWp.le)
    exact hprod.trans hp.1
  have hpoollog : Qac (QaW E A W J) ≤ Real.log L / 600 := by
    have hb := Qdt W L hWp hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hb
    nlinarith [hp.2]
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hLsq : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hpoolpoly : Qac (QaW E A W J) ≤ L ^ (2 : ℕ) := by
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
    exact hpoollog.trans ((by linarith : Real.log L / 600 ≤ Real.log L).trans
      (hlog.trans hLsq))
  refine ⟨hs.1, ?_, hpoolone, hpoollog, hpoolpoly, hq.trans (hlog.trans hLsq)⟩
  intro j
  refine ⟨hW.trans (hmass j).1, (hmass j).2, ?_⟩
  exact (QhN (Qez E A W J j)).trans hpoolpoly
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qds (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    (Qaa W L : ℝ) ≤ Real.log L := by
  have hb := Qdt W L (by linarith) hL
  have hJ : 0 ≤ (Qaa W L : ℝ) := Nat.cast_nonneg _
  nlinarith [Real.log_nonneg hL]
lemma QiP (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    Real.exp (4 * Qaa W L) / L *
        (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ Qaa W L ≤
      Real.exp ((4 + 400 * Real.log 5 + Real.log (8 * W)) * Real.log L) := by
  have hLp : 0 < L := by linarith
  have hJ := Qds W L hW hL
  have h8 : 1 ≤ 8 * W := by linarith
  have he : Real.exp (4 * Qaa W L) ≤ Real.exp (4 * Real.log L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp : (8 * W) ^ Qaa W L ≤ Real.exp (Real.log (8 * W) * Real.log L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ (Real.log_nonneg h8))
  have h5 : (5 : ℝ) ^ (400 * Real.log L) = Real.exp ((400 * Real.log 5) * Real.log L) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ Real.exp (4 * Qaa W L) *
        (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ Qaa W L := by
      gcongr
      exact div_le_self (Real.exp_pos _).le hL
    _ ≤ Real.exp (4 * Real.log L) *
        Real.exp ((400 * Real.log 5) * Real.log L) *
        Real.exp (Real.log (8 * W) * Real.log L) := by
      rw [h5]
      gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
lemma QfZ (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (4 * Qaa W L) / L *
        (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ Qaa W L ≤
          Real.exp (L / 4) := by
  let C := 4 + 400 * Real.log 5 + Real.log (8 * W)
  have hC : 0 ≤ C := by
    have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have h8 : 0 ≤ Real.log (8 * W) := Real.log_nonneg (by linarith)
    dsimp [C]
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Qc3 0 (4 * C) (by norm_num) (by positivity)] with L hL hb
  simp only [Real.rpow_zero, mul_one] at hb
  exact (QiP W L hW hL).trans
    (Real.exp_le_exp.mpr (by dsimp only [C] at hb ⊢; linarith))
lemma Qc1 (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C ≤ Real.exp (L / 4) := by
  filter_upwards [eventually_ge_atTop (4 * |C|)] with L hL
  have ha := le_abs_self C
  have he := Real.add_one_le_exp (L / 4)
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qid (C W : ℝ) (J : ℕ) (hC : 0 ≤ C) (hW : 0 < W)
    (hchoice : Real.exp 5 * (C / Real.sqrt W) ≤ Real.exp (-1)) :
    Real.exp (5 * (J : ℝ)) * (C / Real.sqrt W) ^ J ≤ Real.exp (-(J : ℝ)) := by
  have he : Real.exp (5 * (J : ℝ)) = (Real.exp 5) ^ J := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [he, ← mul_pow]
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by positivity)) hchoice J
  calc
    _ ≤ (Real.exp (-1)) ^ J := hp
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
lemma Qf4 (C : ℝ) (hC : 0 ≤ C) :
    ∃ W : ℝ, 10 ≤ W ∧ Real.exp 5 * (C / Real.sqrt W) ≤ Real.exp (-1) := by
  let a := Real.exp 6 * C + 4
  have ha : 4 ≤ a := by
    have hp := mul_nonneg (Real.exp_pos (6 : ℝ)).le hC
    dsimp only [a]
    linarith
  have hap : 0 < a := by linarith
  refine ⟨a ^ 2, by nlinarith, ?_⟩
  rw [Real.sqrt_sq hap.le, ← mul_div_assoc]
  apply (div_le_iff₀ hap).mpr
  have he : Real.exp (-1) * Real.exp 6 = Real.exp 5 := by
    rw [← Real.exp_add]
    norm_num
  dsimp [a]
  rw [mul_add, ← mul_assoc, he]
  linarith [Real.exp_pos (-1)]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QfG (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      (L / Real.exp (-(Qaa W L : ℝ))) * Real.exp (-L) ≤
        Real.exp (-(Qaa W L : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Qc3 0 3 (by norm_num) (by norm_num)] with L hL hs
  simp only [Real.rpow_zero, mul_one] at hs
  have hLp : 0 < L := by linarith
  have hj := Qds W L hW hL
  have he : L / Real.exp (-(Qaa W L : ℝ)) =
      Real.exp (Real.log L + (Qaa W L : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hLp, Real.exp_neg, div_inv_eq_mul]
  rw [he, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
section Paths
variable {V : Type*} [Fintype V] [DecidableEq V]
def QaV (A : Matrix V V ℝ) : ℝ := ∑ x, ∑ y, (A x y) ^ 2
omit [DecidableEq V] in
lemma Qco (A : Matrix V V ℝ) : 0 ≤ QaV A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
end Paths
section Nonbacktracking
variable {D V : Type*} [DecidableEq D]
def Qbh (A : D → Matrix V V ℝ) : Matrix (D × V) (D × V) ℝ :=
  fun x y => if x.1 ≠ y.1 then A y.1 x.2 y.2 else 0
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qba (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h : ℕ) (a : SignedStep) (n : ℤ) : ℝ :=
  if a.forward then
    Qai Q u eligible g center L K extra h a.tuple a.padding n
      (n + a.displacement h)
  else
    Qai Q u eligible g center L K extra h a.tuple a.padding
      (n + a.displacement h) n
lemma Qgj (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) :
    Qai Q u eligible g center L K extra h d q n m =
      if m = n + (SignedStep.mk true d q).displacement h then
        Qba Q u eligible g center L K extra h ⟨true, d, q⟩ n else 0 := by
  classical
  have hd : (SignedStep.mk true d q).displacement h = (h * q * d : ℕ) := by
    simp [SignedStep.displacement, Nat.cast_mul]
  rw [hd]
  by_cases he : m = n + (h * q * d : ℕ)
  · subst m
    simp only [Qba, ↓reduceIte, hd]
  · have hf : ¬(q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra m) := fun hh => he hh.2.1
    rw [Qai, if_neg hf, if_neg he]
lemma Qei (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) :
    Qai Q u eligible g center L K extra h d q m n =
      if m = n + (SignedStep.mk false d q).displacement h then
        Qba Q u eligible g center L K extra h ⟨false, d, q⟩ n else 0 := by
  classical
  have hd : (SignedStep.mk false d q).displacement h = -(h * q * d : ℕ) := by
    simp [SignedStep.displacement, Nat.cast_mul]
  rw [hd]
  by_cases he : m = n + -(h * q * d : ℕ)
  · subst m
    simp only [Qba, SignedStep.forward, SignedStep.tuple, SignedStep.padding, Bool.false_eq_true, ↓reduceIte, hd]
  · have hn : n ≠ m + (h * q * d : ℕ) := by omega
    have hf : ¬(q ∈ Q ∧ n = m + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ m ∧
        integerEdgeKeep Q u eligible g L K extra m ∧
        integerEdgeKeep Q u eligible g L K extra n) := fun hh => hn hh.2.1
    rw [Qai, if_neg hf, if_neg he]
lemma Qgu {V : Type*} [Fintype V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (h d : ℕ) (i j : V) :
    QaP site Q u eligible g center L K extra h d i j =
      ∑ q : Q, ∑ b : Bool,
        if site j = site i + (SignedStep.mk b d q).displacement h then
          Qba Q u eligible g center L K extra h ⟨b, d, q⟩ (site i)
        else 0 := by
  classical
  rw [QaP, ← sum_coe_sort Q]
  apply sum_congr rfl
  intro q _
  rw [Fintype.sum_bool, Qgj, Qei]
variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
def Qao (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (e : D × (Q × Bool)) (x : D × ℤ) : D × ℤ :=
  (e.1, x.2 + (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h)
noncomputable def QbI (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : D → ℕ → Prop) (g : ℤ → ℝ) (center : D → ℤ → ℝ)
    (L K : ℝ) (extra : D → ℤ → Prop) (h : ℕ) (gate : D → ℤ → ℤ → Prop)
    (e : D × (Q × Bool)) (x : D × ℤ) : ℝ := by
  classical
  exact if x.1 ≠ e.1 ∧ gate e.1 x.2 (Qao Q tuple h e x).2 then
    Qba Q u (eligible e.1) g (center e.1) L K (extra e.1) h
      ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0
omit [DecidableEq V] in
theorem Qep
    (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : D → ℕ → Prop) (g : ℤ → ℝ) (center : D → ℤ → ℝ)
    (L K : ℝ) (extra : D → ℤ → Prop) (h : ℕ) (gate : D → ℤ → ℤ → Prop) :
    Qbh (fun d i j =>
      if gate d (site i) (site j) then
        QaP site Q u (eligible d) g (center d) L K (extra d) h (tuple d) i j
      else 0) =
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (Qao Q tuple h)
      (QbI Q tuple u eligible g center L K extra h gate) := by
  classical
  ext x y
  change (if x.1 ≠ y.1 then
    (if gate y.1 (site x.2) (site y.2) then
      QaP site Q u (eligible y.1) g (center y.1) L K (extra y.1) h
        (tuple y.1) x.2 y.2 else 0) else 0) =
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (Qao Q tuple h)
      (QbI Q tuple u eligible g center L K extra h gate) x y
  rw [shiftMatrix, Fintype.sum_prod_type]
  rw [sum_eq_single y.1]
  · rw [Fintype.sum_prod_type]
    have ht (q : Q) (b : Bool) :
        (if Qao Q tuple h (y.1, q, b) (x.1, site x.2) = (y.1, site y.2)
          then QbI Q tuple u eligible g center L K extra h gate
            (y.1, q, b) (x.1, site x.2) else 0) =
        if x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2) then
          if site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h then
            Qba Q u (eligible y.1) g (center y.1) L K (extra y.1) h
              ⟨b, tuple y.1, q⟩ (site x.2) else 0
        else 0 := by
      by_cases he : site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h
      · simp only [Qao, ← he, ↓reduceIte]
        simp [QbI, Qao, ← he]
      · simp [Qao, Ne.symm he, he]
    trans ∑ q : Q, ∑ b : Bool,
      if x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2) then
        if site y.2 = site x.2 + (SignedStep.mk b (tuple y.1) q).displacement h then
          Qba Q u (eligible y.1) g (center y.1) L K (extra y.1) h
            ⟨b, tuple y.1, q⟩ (site x.2) else 0
      else 0
    · by_cases hc : x.1 ≠ y.1 ∧ gate y.1 (site x.2) (site y.2)
      · rw [if_pos hc.1, if_pos hc.2]
        simp only [if_pos hc]
        exact Qgu site Q u (eligible y.1) g (center y.1)
          L K (extra y.1) h (tuple y.1) x.2 y.2
      · simp only [hc, ↓reduceIte, sum_const_zero]
        by_cases hd : x.1 ≠ y.1
        · have hg : ¬gate y.1 (site x.2) (site y.2) := fun hg => hc ⟨hd, hg⟩
          simp [hd, hg]
        · simp [hd]
    · apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro b _
      convert! (ht q b).symm using 1
      split_ifs <;> rfl
  · intro d _ hd
    apply sum_eq_zero
    intro e _
    have hn : Qao Q tuple h (d, e) (x.1, site x.2) ≠ (y.1, site y.2) := by
      intro he
      exact hd (congrArg Prod.fst he)
    simp only [hn, ↓reduceIte]
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def matrixOperator (A : ι → ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap
@[simp] lemma QbJ (A : ι → ι → ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    matrixOperator A v i = ∑ j, A i j * v j := rfl
lemma Qde (A : ι → ι → ℂ)
    (hA : ∀ i j, A i j = star (A j i)) : IsSelfAdjoint (matrixOperator A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  change (Matrix.toEuclideanLin A).IsSymmetric
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  ext i j
  exact (hA i j).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
lemma Qij (A : Matrix V V ℝ) (v : V → ℂ) (i : V) :
    ‖∑ j, (A i j : ℂ) * v j‖ ^ 2 ≤
      (∑ j, (A i j) ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
  have htri : ‖∑ j, (A i j : ℂ) * v j‖ ≤ ∑ j, |A i j| * ‖v j‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_sum_le univ (fun j => (A i j : ℂ) * v j)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j => |A i j|) (fun j => ‖v j‖)
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)))).mpr htri
  exact hsq.trans (by simpa only [sq_abs] using hcs)
theorem Qih (A : Matrix V V ℝ) :
    ‖matrixOperator (fun i j => (A i j : ℂ))‖ ≤ Real.sqrt (QaV A) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hsum : ‖matrixOperator (fun i j => (A i j : ℂ)) v‖ ^ 2 ≤
      QaV A * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [QbJ]
    calc
      _ ≤ ∑ i, (∑ j, (A i j) ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
        sum_le_sum (fun i _ => Qij A (fun j => v j) i)
      _ = _ := by rw [← sum_mul]; rfl
  have hroot := Real.sq_sqrt (Qco A)
  have hn := norm_nonneg (matrixOperator (fun i j => (A i j : ℂ)) v)
  have hprod : 0 ≤ Real.sqrt (QaV A) * ‖v‖ := by positivity
  nlinarith
lemma QgS (A B : Matrix V V ℂ) :
    matrixOperator (A * B) = matrixOperator A * matrixOperator B := by
  ext v i
  change (∑ j, (A * B) i j * v j) =
    ∑ j, A i j * (∑ k, B j k * v k)
  simp only [Matrix.mul_apply]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring
lemma QgT : matrixOperator (1 : Matrix V V ℂ) = 1 := by
  ext v i
  change (∑ j, (1 : Matrix V V ℂ) i j * v j) = v i
  simp [Matrix.one_apply]
lemma QgU (A : Matrix V V ℂ) (k : ℕ) :
    matrixOperator (A ^ k) = matrixOperator A ^ k := by
  induction k with
  | zero => simp only [pow_zero, QgT]
  | succ k ih => rw [pow_succ, QgS, ih, pow_succ]
def QbF (A : Matrix V V ℝ) : Matrix V V ℂ := A.map Complex.ofReal
omit [DecidableEq V] in
lemma Qif (A B : Matrix V V ℝ) :
    QbF (A * B) = QbF A * QbF B := by
  ext i j
  change ((∑ x, A i x * B x j : ℝ) : ℂ) = ∑ x, (A i x : ℂ) * (B x j : ℂ)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
lemma Qig (A : Matrix V V ℝ) (k : ℕ) :
    QbF (A ^ k) = QbF A ^ k := by
  induction k with
  | zero =>
      ext i j
      change (((1 : Matrix V V ℝ) i j : ℝ) : ℂ) = (1 : Matrix V V ℂ) i j
      simp only [Matrix.one_apply]
      split_ifs <;> simp
  | succ k ih => rw [pow_succ, Qif, ih, pow_succ]
theorem Qii (A : Matrix V V ℝ) (k : ℕ) :
    ‖matrixOperator (fun i j => (A i j : ℂ)) ^ k‖ ≤
      Real.sqrt (QaV (A ^ k)) := by
  have hpow := QgU (QbF A) k
  have hcast := congrArg matrixOperator (Qig A k)
  calc
    _ = ‖matrixOperator (fun i j => ((A ^ k) i j : ℂ))‖ :=
      congrArg norm (hpow.symm.trans hcast.symm)
    _ ≤ _ := Qih (A ^ k)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QdP {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + Qay h (w.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC
def QdQ {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep) (value : ι → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.length) ∧
    Function.Injective value ∧ (∀ j, (value j).Prime) ∧
    (∀ i, MinimalWord (QbZ h s supply) (word i)) ∧
    (∀ i t, t ∈ word i → Squarefree t.tuple) ∧
    (∀ i t, t ∈ word i → t.tuple.primeFactors.card = J) ∧
    (∀ i p j, TuplePrimeAt (word i) p j → ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding) ∧
    (∀ i, value (mark i) ∈ QcC (word i)) ∧
    (∀ i j, j ≠ i → value (mark i) ∉ QcC (word j)) ∧
    (∀ i v, TuplePrimeAt main (value (mark i)) v → v = position i) ∧
    ∃ x : ℤ, ∀ i, PositiveWord h
      (x + Qay h (main.take (attachment i))) (word i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qbb.Witnesses {R T : ℕ} {P Q : Finset ℕ}
    (e : Qbb R T P Q) (n mainLength : ℕ) (start len : Fin n → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
    QdQ (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i))
      (fun z => (e.2.2.1 z).val) h s J supply
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev QdR (n R : ℕ) :=
  Fin (R + 1) × (Fin n → Fin (R + 1)) × (Fin n → Fin (R + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
def Qit {n : ℕ} (main : List SignedStep) (word : Fin n → List SignedStep) :
    List SignedStep := main ++ (List.ofFn word).flatten
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
abbrev WitnessRecord (n R : ℕ) :=
  QdR n R × (Fin n → Fin (R + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def WitnessRecord.Realizes {R T n : ℕ} {P Q : Finset ℕ}
    (d : WitnessRecord n R) (e : Qbb R T P Q) (main : List SignedStep) : Prop :=
  e.decode.take d.1.1.val = main ∧
    e.decode = Qit main
      (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val) ∧
    e.weight = ∏ q ∈ Qjy e.decode, (q : ℝ)⁻¹
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qcb {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
    (h B : ℕ) (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ k : Fin main.length,
    p i ∈ ((main.get k).padding * (main.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) = -((Qay h (main.take k.val) : ℤ) : ZMod (p i))
theorem QdC {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    Qcb p S h B main x ↔ Qcb p S h B main y := by
  constructor
  · intro hx i hi k hk
    rw [← hxy i hi]
    exact hx i hi k hk
  · intro hy i hi k hk
    rw [hxy i hi]
    exact hy i hi k hk
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qak (Q : Finset ℕ) (n : ℤ) : ℕ :=
  (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
noncomputable def Qbc (Q : Finset ℕ) (n : ℤ) : ℝ :=
  (5 : ℝ) ^ Qak Q n
noncomputable def Qaf (Q : Finset ℕ) (n : ℤ) : ℝ :=
  Real.sqrt (Qbc Q n)
noncomputable def Qan (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card
lemma Qcf (q : ℕ) : 0 ≤ Qan q := by
  unfold Qan
  positivity
lemma QcH (Q : Finset ℕ) (n : ℤ) : 1 ≤ Qbc Q n :=
  one_le_pow₀ (by norm_num)
lemma Qea (Q : Finset ℕ) (n : ℤ) : 1 ≤ Qaf Q n := by
  simpa only [Qaf, Real.sqrt_one] using
    Real.sqrt_le_sqrt (QcH Q n)
lemma Qa5 (Q : Finset ℕ) (n : ℤ) : 0 < Qaf Q n :=
  zero_lt_one.trans_le (Qea Q n)
lemma QcG (Q : Finset ℕ) (n : ℤ) : Qaf Q n ≠ 0 :=
  (Qa5 Q n).ne'
lemma Qcg (Q : Finset ℕ) (n : ℤ) :
    Qaf Q n ^ 2 = Qbc Q n :=
  Real.sq_sqrt (zero_le_one.trans (QcH Q n))
noncomputable def Qag (Q : Finset ℕ) (L : ℝ) (n : ℤ) : Prop :=
  (Qak Q n : ℝ) ≤ 400 * Real.log L
lemma Qd9 (Q : Finset ℕ) (n : ℤ) :
    Qak Q n =
      (QaZ Q (fun p => decide ((p.val : ℤ) ∣ n))).card := by
  rw [Qhd]
  rfl
def QbP (η c : ℝ) (j : ℤ) (q : ℕ) : Prop :=
  (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qgh (T : ℝ) (hT : 0 < T) :
    ‖(⌊T⌋₊ : ℂ) / (T : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  exact (div_le_one hT).mpr (Nat.floor_le hT.le)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qbw (L η : ℝ) (j : ℤ) (d q : ℕ) : Prop :=
  0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    QbP η (Real.log d) j q
lemma Qg9 (L η : ℝ) (hη : 0 < η) (j : ℤ)
    (hj : j ∈ Qau L η) (d q : ℕ) (he : Qbw L η j d q) :
    Qar L η d q := by
  refine ⟨he.2.2.1, ?_⟩
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast he.1.ne'
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast he.2.1.ne'
  have hlog : Real.log (d * q : ℕ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hd hq]
    ring
  have hb : paddingBin η 0 (Real.log (d * q : ℕ)) = j := by
    apply (Qcr η 0 (Real.log (d * q : ℕ)) j hη).mpr
    simpa only [QbP, hlog, add_zero] using he.2.2.2
  rw [hb]
  exact hj
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QbV (S : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ S, ((if (p : ℤ) ∣ n then 1 else 0) + 1 / (p : ℝ))
lemma QdS (S : Finset ℕ) (n : ℤ) :
    |centeredTuple S n| ≤ QbV S n := by
  rw [centeredTuple, abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro p _
  have hi : 0 ≤ (if (p : ℤ) ∣ n then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hp : 0 ≤ (p : ℝ)⁻¹ := by positivity
  simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hi, abs_of_nonneg hp, one_div] using
    abs_sub_le (if (p : ℤ) ∣ n then (1 : ℝ) else 0) 0 (p : ℝ)⁻¹
lemma QcI (P : Finset ℕ) (n : ℤ) :
    (Qak P n : ℝ) =
      booleanCount (fun p : P => decide ((p.val : ℤ) ∣ n)) := by
  rw [Qd9, Qcp, QcM]
  rfl
namespace Qbg
variable {h J M B : ℕ} (data : Qbg h J M)
end Qbg
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcF {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    Qak (univ.biUnion P) n = ∑ j, Qak (P j) n := by
  have he : (univ.biUnion P).filter (fun p : ℕ => (p : ℤ) ∣ n) =
      univ.biUnion (fun j => (P j).filter (fun p : ℕ => (p : ℤ) ∣ n)) := by
    ext p
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    aesop
  unfold Qak
  rw [he, card_biUnion]
  intro j _ l _ hjl
  exact (hdisjoint j l (Ne.symm hjl)).mono (filter_subset _ _) (filter_subset _ _)
lemma QhX {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    (∑ j : Fin J, ∑ p : P j, if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) =
      (Qak (univ.biUnion P) n : ℝ) := by
  rw [QcF P hdisjoint, Nat.cast_sum]
  simp [QcI, booleanCount]
end TPC
end OAI
namespace OAI
open scoped BigOperators
namespace TPC
section
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup E] [Module ℂ E]
def nonbacktracking (B : ι → E →ₗ[ℂ] E) : (ι → E) →ₗ[ℂ] (ι → E) where
  toFun z i := ∑ j ∈ Finset.univ.erase i, B j (z j)
  map_add' x y := by
    funext i
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [Finset.smul_sum, smul_sub]
theorem QiB (B : ι → E →ₗ[ℂ] E) (u : ℂ)
    (R : ι → E →ₗ[ℂ] E)
    (hR : ∀ i v, R i v + u • B i (R i v) = v)
    (hinj : Function.Injective (fun z : ι → E => z - u • nonbacktracking B z)) :
    Function.Injective (fun v : E => v - ∑ i, u • B i (R i v)) := by
  intro v w hvw
  let z : ι → E := fun i => R i (v - w)
  have hsum : ∑ i, u • B i (z i) = v - w := by
    have hs : (∑ i, u • B i (R i v)) - (∑ i, u • B i (R i w)) = v - w := by
      exact (sub_eq_sub_iff_sub_eq_sub.mp hvw).symm
    simpa only [z, map_sub, smul_sub, Finset.sum_sub_distrib] using hs
  have hkernel : z - u • nonbacktracking B z = 0 := by
    funext i
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset ι)
      (fun j => u • B j (z j)) (Finset.mem_univ i)
    have hri := hR i (v - w)
    change z i - u • (∑ j ∈ Finset.univ.erase i, B j (z j)) = 0
    rw [Finset.smul_sum]
    change z i - (∑ j ∈ Finset.univ.erase i, u • B j (z j)) = 0
    change z i + u • B i (z i) = v - w at hri
    rw [hsum] at hsplit
    exact sub_eq_zero.mpr (add_right_cancel (hri.trans hsplit.symm))
  have hz : z = 0 := hinj (by simpa using hkernel)
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have hzi : R i (v - w) = 0 := by
      simpa [z] using congrFun hz i
    have hvwzero := hR i (v - w)
    rw [hzi, map_zero, smul_zero, add_zero] at hvwzero
    exact sub_eq_zero.mp hvwzero.symm
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    simpa using hvw
end
end TPC
end OAI
namespace OAI
open Filter
namespace TPC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
noncomputable def leastRayleigh (T : E →L[ℂ] E) : ℝ :=
  ⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x
omit [Nontrivial E] in
lemma Qie (T : E →L[ℂ] E) :
    BddBelow (Set.range fun x : {x : E // x ≠ 0} => T.rayleighQuotient x) := by
  refine ⟨-‖T‖, ?_⟩
  rintro y ⟨x, rfl⟩
  exact (abs_le.mp (T.rayleighQuotient_le_norm x)).1
omit [Nontrivial E] in
lemma Qc9 (T : E →L[ℂ] E) (x : E) (hx : x ≠ 0) :
    leastRayleigh T ≤ T.rayleighQuotient x :=
  ciInf_le (Qie T) ⟨x, hx⟩
lemma Qda (T S : E →L[ℂ] E) :
    leastRayleigh T ≤ leastRayleigh S + ‖T - S‖ := by
  let : Nonempty {x : E // x ≠ 0} := ⟨⟨Classical.choose (exists_ne (0 : E)),
    Classical.choose_spec (exists_ne (0 : E))⟩⟩
  have hpoint (x : {x : E // x ≠ 0}) :
      leastRayleigh T - ‖T - S‖ ≤ S.rayleighQuotient x := by
    have ht := Qc9 T x x.property
    have hb := (abs_le.mp ((T - S).rayleighQuotient_le_norm x)).2
    have heq : (T - S).rayleighQuotient x =
        T.rayleighQuotient x - S.rayleighQuotient x := by
      simp [sub_eq_add_neg, ContinuousLinearMap.rayleighQuotient_add]
    rw [heq] at hb
    linarith
  have hi : leastRayleigh T - ‖T - S‖ ≤ leastRayleigh S := le_ciInf hpoint
  linarith
lemma QgD : LipschitzWith 1 (leastRayleigh (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro T S
  have hTS := Qda T S
  have hST := Qda S T
  rw [norm_sub_rev S T] at hST
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩
@[simp] lemma QgC : leastRayleigh (ContinuousLinearMap.id ℂ E) = 1 := by
  let : Nonempty {x : E // x ≠ 0} := ⟨⟨Classical.choose (exists_ne (0 : E)),
    Classical.choose_spec (exists_ne (0 : E))⟩⟩
  have hpoint (x : {x : E // x ≠ 0}) :
      (ContinuousLinearMap.id ℂ E).rayleighQuotient x = 1 := by
    have hn : ‖(x : E)‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr x.property)
    simp only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.id_apply,
      inner_self_eq_norm_sq_to_K]
    norm_cast
    exact div_self hn
  simp [leastRayleigh, hpoint]
lemma QgE [FiniteDimensional ℂ E] (T : E →L[ℂ] E)
    (hself : T.IsSymmetric) (hinj : Function.Injective T) : leastRayleigh T ≠ 0 := by
  intro hz
  have heig := hself.hasEigenvalue_iInf_of_finiteDimensional
  change Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) (leastRayleigh T : ℂ) at heig
  rw [hz, Complex.ofReal_zero] at heig
  obtain ⟨x, hx, hxne⟩ := heig.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hx
  have hzero : T x = T 0 := by simpa using hx
  exact hxne (hinj hzero)
theorem Qi2 [FiniteDimensional ℂ E]
    (F : ℝ → E →L[ℂ] E) (a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn F (Set.Icc a b)) (hstart : F a = ContinuousLinearMap.id ℂ E)
    (hself : ∀ t ∈ Set.Icc a b, (F t).IsSymmetric)
    (hinj : ∀ t ∈ Set.Icc a b, Function.Injective (F t)) :
    ∀ x : E, x ≠ 0 → 0 < (inner ℂ (F b x) x).re := by
  have hc : ContinuousOn (fun t => leastRayleigh (F t)) (Set.Icc a b) :=
    QgD.continuous.comp_continuousOn hcont
  have hstart' : leastRayleigh (F a) = 1 := by rw [hstart, QgC]
  have hend : 0 < leastRayleigh (F b) := by
    by_contra! hn
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hab hc
      (show (0 : ℝ) ∈ Set.Icc (leastRayleigh (F b)) (leastRayleigh (F a)) by
        exact ⟨hn, by rw [hstart']; norm_num⟩)
    exact QgE (F t) (hself t ht) (hinj t ht) heq
  intro x hx
  have hr : 0 < (F b).rayleighQuotient x := hend.trans_le (Qc9 (F b) x hx)
  have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact (div_pos_iff_of_pos_right hn).mp hr
end TPC
end OAI
namespace OAI
open scoped BigOperators NNReal ENNReal
namespace TPC
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
noncomputable def edgeResolvent (B : E →L[ℂ] E) (u : ℝ) : E →L[ℂ] E :=
  Ring.inverse (1 + u • B)
noncomputable def QaS (B : ι → E →L[ℂ] E) (u : ℝ) : E →L[ℂ] E :=
  1 - ∑ i, u • (B i * edgeResolvent (B i) u)
noncomputable def Qa1 (B : ι → E →L[ℂ] E) :
    (ι → E) →L[ℂ] (ι → E) :=
  (nonbacktracking (fun i => (B i).toLinearMap)).toContinuousLinearMap
lemma Qb4 (B : E →L[ℂ] E) (u : ℝ) (h : ‖u • B‖ < 1) :
    IsUnit (1 + u • B) := by
  simpa only [norm_neg, sub_neg_eq_add] using
    (isUnit_one_sub_of_norm_lt_one (x := -(u • B)) (by simpa using h))
omit [FiniteDimensional ℂ E] in
lemma QcY (B : E →L[ℂ] E) (u : ℝ) (h : IsUnit (1 + u • B)) :
    (1 + u • B) * edgeResolvent B u = 1 :=
  Ring.mul_inverse_cancel _ h
omit [FiniteDimensional ℂ E] in
lemma QcX (B : E →L[ℂ] E) (u : ℝ) (h : IsUnit (1 + u • B)) :
    B * edgeResolvent B u = edgeResolvent B u * B := by
  let A := 1 + u • B
  let R := edgeResolvent B u
  have hAR : A * R = 1 := Ring.mul_inverse_cancel _ h
  have hRA : R * A = 1 := Ring.inverse_mul_cancel _ h
  have hAB : A * B = B * A := by
    simp [A, add_mul, mul_add]
  calc
    B * R = (R * A) * (B * R) := by rw [hRA, one_mul]
    _ = R * (A * B) * R := by simp only [mul_assoc]
    _ = R * (B * A) * R := by rw [hAB]
    _ = (R * B) * (A * R) := by simp only [mul_assoc]
    _ = R * B := by rw [hAR, mul_one]
omit [DecidableEq ι] in
lemma Qje (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i)) : IsSelfAdjoint (QaS B u) := by
  unfold QaS
  apply IsSelfAdjoint.sub (by simp)
  apply isSelfAdjoint_sum
  intro i _
  apply (isSelfAdjoint_iff.mpr (by rfl) : IsSelfAdjoint u).smul
  have hR : IsSelfAdjoint (edgeResolvent (B i) u) :=
    ((IsSelfAdjoint.one (E →L[ℂ] E)).add ((isSelfAdjoint_iff.mpr (by rfl) : IsSelfAdjoint u).smul
      (hB i))).ringInverse
  change star (B i * edgeResolvent (B i) u) = B i * edgeResolvent (B i) u
  rw [star_mul, hR.star_eq, (hB i).star_eq]
  exact (QcX (B i) u (hunit i)).symm
lemma QeK {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (T : V →L[ℂ] V) (h : IsUnit T) : Function.Injective T := by
  obtain ⟨v, rfl⟩ := h
  exact (ContinuousLinearEquiv.ofUnit v).injective
theorem Qjc (B : ι → E →L[ℂ] E) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i))
    (hH : IsUnit (1 - (u : ℂ) • Qa1 B)) :
    Function.Injective (QaS B u) := by
  have hR (i : ι) (v : E) : edgeResolvent (B i) u v +
      (u : ℂ) • B i (edgeResolvent (B i) u v) = v := by
    have h := congrArg (fun T : E →L[ℂ] E => T v) (QcY (B i) u (hunit i))
    simpa using h
  have h := QiB (fun i => (B i).toLinearMap) (u : ℂ)
    (fun i => (edgeResolvent (B i) u).toLinearMap) hR
    (QeK (1 - (u : ℂ) • Qa1 B) hH)
  intro v w hvw
  apply h
  change v - ∑ i, u • B i (edgeResolvent (B i) u v) =
    w - ∑ i, u • B i (edgeResolvent (B i) u w)
  simpa only [QaS, sub_apply, one_apply_eq_self, sum_apply,
    smul_apply, mul_apply_eq_comp] using hvw
omit [DecidableEq ι] in
theorem Qjb (B : ι → E →L[ℂ] E) (a b : ℝ)
    (hunit : ∀ u ∈ Set.Icc a b, ∀ i, IsUnit (1 + u • B i)) :
    ContinuousOn (QaS B) (Set.Icc a b) := by
  apply continuousOn_const.sub
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_id.smul
  apply continuousOn_const.mul
  intro u hu
  obtain ⟨v, hv⟩ := hunit u hu i
  have hi := NormedRing.inverse_continuousAt v
  rw [hv] at hi
  have hc : ContinuousWithinAt (fun s : ℝ => (1 : E →L[ℂ] E) + s • B i)
      (Set.Icc a b) u := by fun_prop
  change ContinuousWithinAt (fun s : ℝ => Ring.inverse ((1 : E →L[ℂ] E) + s • B i))
    (Set.Icc a b) u
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) hi hc
lemma Qfm [Nontrivial E] (B : E →L[ℂ] E) (u : ℝ)
    (hnorm : ‖u • B‖ ≤ 1 / 2) : ‖edgeResolvent B u‖ ≤ 2 := by
  let x : E →L[ℂ] E := -(u • B)
  have hx : ‖x‖ < 1 := by simpa [x] using hnorm.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hbound := tsum_geometric_le_of_norm_lt_one x hx
  have hinv : (1 - ‖x‖)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖x‖)).mpr
    have : ‖x‖ ≤ 1 / 2 := by simpa [x] using hnorm
    linarith
  have heq : edgeResolvent B u = ↑(Units.oneSub x hx)⁻¹ := by
    simpa [edgeResolvent, x] using NormedRing.inverse_one_sub x hx
  rw [heq]
  change ‖∑' n : ℕ, x ^ n‖ ≤ 2
  simpa only [norm_one, sub_self, zero_add] using hbound.trans
    (show ‖(1 : E →L[ℂ] E)‖ - 1 + (1 - ‖x‖)⁻¹ ≤ 2 by simpa using hinv)
lemma Qg3 (B : ι → E →L[ℂ] E) (m : ℝ≥0)
    (hm : 0 < m) (hrad : spectralRadius ℂ (Qa1 B) ≤ (m : ℝ≥0∞))
    (u : ℝ) (hu : |u| < (m : ℝ)⁻¹) :
    IsUnit (1 - (u : ℂ) • Qa1 B) := by
  apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius (𝕜 := ℂ)
    (a := Qa1 B) (z := (u : ℂ))
  apply lt_of_lt_of_le _ (ENNReal.inv_le_inv.mpr hrad)
  have hnn : ‖(u : ℂ)‖₊ < m⁻¹ := by
    exact_mod_cast (by simpa using hu : ‖(u : ℂ)‖ < ((m⁻¹ : ℝ≥0) : ℝ))
  rw [← ENNReal.coe_inv hm.ne']
  exact_mod_cast hnn
end TPC
end OAI
namespace OAI
open scoped BigOperators
namespace TPC
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem Qjd [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (t : ℝ)
    (hsmall : ∀ u : ℝ, |u| ≤ |t| → ∀ i, ‖u • B i‖ < 1)
    (hH : ∀ u : ℝ, |u| ≤ |t| →
      IsUnit (1 - (u : ℂ) • Qa1 B)) :
    ∀ v : E, v ≠ 0 → 0 < (inner ℂ (QaS B t v) v).re := by
  have hu (u : ℝ) (h : |u| ≤ |t|) (i : ι) : IsUnit (1 + u • B i) :=
    Qb4 _ _ (hsmall u h i)
  have hmul (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |s * t| ≤ |t| := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg t) hs.2
  have hc := Qjb B (-|t|) |t|
    (fun u hu' i => hu u (abs_le.mpr hu') i)
  have hpath : ContinuousOn (fun s : ℝ => QaS B (s * t))
      (Set.Icc 0 1) := hc.comp (by fun_prop) (fun s hs => abs_le.mp (hmul s hs))
  have h := Qi2 (fun s : ℝ => QaS B (s * t)) 0 1
    zero_le_one hpath (by ext v; simp [QaS])
    (fun s hs => (Qje B hB (s * t)
      (hu (s * t) (hmul s hs))).isSymmetric)
    (fun s hs => Qjc B (s * t)
      (hu (s * t) (hmul s hs)) (hH (s * t) (hmul s hs)))
  simpa only [one_mul] using h
omit [DecidableEq ι] [FiniteDimensional ℂ E] in
theorem Qja (B : ι → E →L[ℂ] E) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i)) (v : E) :
    QaS B u v = v - u • (∑ i, B i v) +
      u ^ 2 • (∑ i, B i (B i (edgeResolvent (B i) u v))) := by
  have hi (i : ι) : u • B i (edgeResolvent (B i) u v) =
      u • B i v - u ^ 2 • B i (B i (edgeResolvent (B i) u v)) := by
    have hR := congrArg (fun T : E →L[ℂ] E => T v) (QcY (B i) u (hunit i))
    have h := congrArg (fun z : E => u • B i z) hR
    simp only [add_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp,
      map_add, ContinuousLinearMap.map_smul_of_tower, smul_add, smul_smul, ← pow_two] at h
    exact eq_sub_of_add_eq h
  simp only [QaS, sub_apply, one_apply_eq_self, sum_apply,
    smul_apply, mul_apply_eq_comp]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  abel
omit [DecidableEq ι] in
theorem QdA [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (u : ℝ)
    (hsmall : ∀ i, ‖u • B i‖ ≤ 1 / 2) (v : E) :
    |(inner ℂ (∑ i, B i (B i (edgeResolvent (B i) u v))) v).re| ≤
      2 * ∑ i, ‖B i v‖ ^ 2 := by
  have hi (i : ι) : |(inner ℂ (B i (B i (edgeResolvent (B i) u v))) v).re| ≤
      2 * ‖B i v‖ ^ 2 := by
    have hu := Qb4 (B i) u ((hsmall i).trans_lt (by norm_num))
    have hc := congrArg (fun T : E →L[ℂ] E => T v) (QcX (B i) u hu)
    have heq : inner ℂ (B i (B i (edgeResolvent (B i) u v))) v =
        inner ℂ (edgeResolvent (B i) u (B i v)) (B i v) := by
      calc
        _ = inner ℂ (B i (edgeResolvent (B i) u v)) (B i v) := (hB i).isSymmetric _ _
        _ = _ := by
          simpa only [mul_apply_eq_comp] using congrArg (fun w => inner ℂ w (B i v)) hc
    rw [heq]
    calc
      |(inner ℂ (edgeResolvent (B i) u (B i v)) (B i v)).re| ≤
          ‖inner ℂ (edgeResolvent (B i) u (B i v)) (B i v)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖edgeResolvent (B i) u (B i v)‖ * ‖B i v‖ := norm_inner_le_norm _ _
      _ ≤ (2 * ‖B i v‖) * ‖B i v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (Qfm (B i) u (hsmall i))
            (norm_nonneg _))
      _ = 2 * ‖B i v‖ ^ 2 := by ring
  simp only [sum_inner, Complex.re_sum]
  calc
    |∑ i, (inner ℂ (B i (B i (edgeResolvent (B i) u v))) v).re| ≤
        ∑ i, |(inner ℂ (B i (B i (edgeResolvent (B i) u v))) v).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * ‖B i v‖ ^ 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := (Finset.mul_sum ..).symm
omit [DecidableEq ι] [FiniteDimensional ℂ E] in
theorem QdL (B : ι → E →L[ℂ] E) (u : ℝ)
    (hunit : ∀ i, IsUnit (1 + u • B i)) (v : E) :
    (inner ℂ (QaS B u v) v).re = ‖v‖ ^ 2 -
      u * (inner ℂ (∑ i, B i v) v).re +
      u ^ 2 * (inner ℂ (∑ i, B i (B i (edgeResolvent (B i) u v))) v).re := by
  rw [Qja B u hunit v]
  simp only [inner_add_left, inner_sub_left, inner_smul_left_eq_star_smul,
    Complex.add_re, Complex.sub_re, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow, sum_inner, Complex.re_sum]
omit [DecidableEq ι] in
theorem Qfn [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hB : ∀ i, IsSelfAdjoint (B i)) (t b : ℝ) (ht : 0 < t)
    (hsmall : ∀ i, ‖t • B i‖ ≤ 1 / 2)
    (hplus : ∀ v : E, 0 ≤ (inner ℂ (QaS B t v) v).re)
    (hminus : ∀ v : E, 0 ≤ (inner ℂ (QaS B (-t) v) v).re)
    (v : E) (hsq : ∑ i, ‖B i v‖ ^ 2 ≤ b ^ 2 * ‖v‖ ^ 2) :
    |(inner ℂ (∑ i, B i v) v).re| ≤ ((1 + 2 * t ^ 2 * b ^ 2) / t) * ‖v‖ ^ 2 := by
  have hsmallNeg (i : ι) : ‖(-t) • B i‖ ≤ 1 / 2 := by simpa using hsmall i
  have hup := (QdA B hB t hsmall v).trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hum := (QdA B hB (-t) hsmallNeg v).trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hp := hplus v
  have hm := hminus v
  rw [QdL B t
    (fun i => Qb4 _ _ ((hsmall i).trans_lt (by norm_num)))] at hp
  rw [QdL B (-t)
    (fun i => Qb4 _ _ ((hsmallNeg i).trans_lt (by norm_num)))] at hm
  rw [abs_le] at hup hum ⊢
  have hup' := mul_le_mul_of_nonneg_left hup.2 (sq_nonneg t)
  have hum' := mul_le_mul_of_nonneg_left hum.2 (sq_nonneg t)
  rw [div_mul_eq_mul_div]
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ ht).mpr
    nlinarith only [hm, hum']
  · apply (le_div_iff₀ ht).mpr
    nlinarith only [hp, hup']
end TPC
end OAI
namespace OAI
open scoped BigOperators NNReal ENNReal
namespace TPC
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
lemma Qic (P : E →L[ℂ] E) (hP : IsSelfAdjoint P)
    (hPP : P * P = P) (v : E) : ‖P v‖ ≤ ‖v‖ := by
  have heq : inner ℂ (P v) (P v) = inner ℂ (P v) v := by
    have h := congrArg (fun T : E →L[ℂ] E => T v) hPP
    calc
      _ = inner ℂ (P (P v)) v := (hP.isSymmetric _ _).symm
      _ = _ := by
        simpa only [mul_apply_eq_comp] using congrArg (fun w => inner ℂ w v) h
  have hi := Complex.abs_re_le_norm (inner ℂ (P v) v)
  have hj := norm_inner_le_norm (𝕜 := ℂ) (P v) v
  have heq' : (inner ℂ (P v) v).re = ‖P v‖ ^ 2 := by
    rw [← heq, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [heq', abs_of_nonneg (sq_nonneg _)] at hi
  by_cases hzero : ‖P v‖ = 0
  · simp [hzero]
  · have hp : 0 < ‖P v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith [hi.trans hj]
lemma QeN (S P : E →L[ℂ] E)
    (hS : IsSelfAdjoint S) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (c : ℝ) (hc : 0 ≤ c)
    (hform : ∀ v : E, P v = v → |(inner ℂ (S v) v).re| ≤ c * ‖v‖ ^ 2) :
    ‖P * S * P‖ ≤ c := by
  have hself : IsSelfAdjoint (P * S * P) := by
    change star (P * S * P) = P * S * P
    simp only [star_mul, hP.star_eq, hS.star_eq, mul_assoc]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hself.isSymmetric]
  apply ciSup_le
  intro v
  have hPv : P (P v) = P v := by
    simpa only [mul_apply_eq_comp] using
      congrArg (fun T : E →L[ℂ] E => T v) hPP
  have hbound := hform (P v) hPv
  have hnorm := Qic P hP hPP v
  have heq : inner ℂ ((P * S * P) v) v = inner ℂ (S (P v)) (P v) := by
    simp only [mul_apply_eq_comp]
    exact hP.isSymmetric _ _
  by_cases hv : v = 0
  · simpa [hv] using hc
  · have hvp : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    simp only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, heq, abs_div, abs_sq]
    apply (div_le_iff₀ hvp).mpr
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hnorm) hc)
theorem Qg4
    (B : ι → E →L[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    (P : E →L[ℂ] E) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (m : ℝ≥0) (hnorm : ∀ i, ‖B i‖ ≤ (m : ℝ))
    (hsq : ∀ v : E, P v = v → ∑ i, ‖B i v‖ ^ 2 ≤ (m : ℝ) ^ 2 * ‖v‖ ^ 2)
    (hrad : spectralRadius ℂ (Qa1 B) ≤ (m : ℝ≥0∞)) :
    ‖P * (∑ i, B i) * P‖ ≤ 3 * (m : ℝ) := by
  nontriviality E
  by_cases hm : m = 0
  · have hzero (i : ι) : B i = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hm] using hnorm i) (norm_nonneg _))
    simp [hzero, hm]
  have hmpos : 0 < m := pos_iff_ne_zero.mpr hm
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hmpos
  let t : ℝ := (2 * (m : ℝ))⁻¹
  have ht : 0 < t := by positivity
  have htm : t * (m : ℝ) = 1 / 2 := by dsimp [t]; field_simp
  have htinv : t < (m : ℝ)⁻¹ := by
    dsimp [t]
    exact (inv_lt_inv₀ (by positivity) hmr).mpr (by linarith)
  have hsmall (u : ℝ) (hu : |u| ≤ t) (i : ι) : ‖u • B i‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |u| * ‖B i‖ ≤ t * (m : ℝ) := mul_le_mul hu (hnorm i) (norm_nonneg _) ht.le
      _ = _ := htm
  have hform (v : E) (hv : P v = v) :
      |(inner ℂ (∑ i, B i v) v).re| ≤ 3 * (m : ℝ) * ‖v‖ ^ 2 := by
    have hpositive (u : ℝ) (hu : |u| = t) (w : E) :
        0 ≤ (inner ℂ (QaS B u w) w).re := by
      by_cases hw : w = 0
      · simp [hw]
      · apply (Qjd B hB u
          (fun s hs i => (hsmall s (hs.trans_eq hu) i).trans_lt (by norm_num))
          (fun s hs => Qg3 B m hmpos hrad s
            ((hs.trans_eq hu).trans_lt htinv)) w hw).le
    have h := Qfn B hB t m ht (hsmall t (by rw [abs_of_pos ht]))
      (hpositive t (abs_of_pos ht))
      (hpositive (-t) (by simp [abs_of_pos ht])) v (hsq v hv)
    have hc : (1 + 2 * t ^ 2 * (m : ℝ) ^ 2) / t = 3 * (m : ℝ) := by
      dsimp [t]
      field_simp
      ring
    simpa only [hc] using h
  apply QeN (∑ i, B i) P
    (isSelfAdjoint_sum _ (fun i _ => hB i)) hP hPP (3 * (m : ℝ)) (by positivity)
  intro v hv
  simpa only [sum_apply] using hform v hv
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def Qaz (keep : V → Prop) :
    EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  matrixOperator (Matrix.diagonal (fun i => if keep i then (1 : ℂ) else 0))
lemma QbG (keep : V → Prop) (v : EuclideanSpace ℂ V) (i : V) :
    Qaz keep v i = if keep i then v i else 0 := by
  change (∑ j, Matrix.diagonal (fun i => if keep i then (1 : ℂ) else 0) i j * v j) = _
  simp [Matrix.diagonal_apply]
lemma Qch (keep : V → Prop) :
    IsSelfAdjoint (Qaz keep) := by
  apply Qde
  intro i j
  by_cases hij : i = j
  · subst j
    by_cases hi : keep i <;> simp [hi]
  · simp [hij, Ne.symm hij]
lemma QeO (keep : V → Prop) :
    Qaz keep * Qaz keep = Qaz keep := by
  ext v i
  change Qaz keep (Qaz keep v) i = Qaz keep v i
  simp only [QbG]
  split_ifs <;> rfl
lemma QeP (keep : V → Prop) (v : EuclideanSpace ℂ V)
    (hv : Qaz keep v = v) (i : V) (hi : v i ≠ 0) : keep i := by
  by_contra hkeep
  have he := congrArg (fun w : EuclideanSpace ℂ V => w i) hv
  rw [QbG, if_neg hkeep] at he
  exact hi he.symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
  (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
lemma Qfe
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (q : ℕ) (hq : q ∈ Q) (n m : ℤ) :
    |Qai Q u eligible g center L K extra h d q n m| * g m / g n ≤
      if m = n + (h * q * d : ℕ) then
        |center n| * QaE Q u eligible g L K extra n q else 0 := by
  classical
  unfold Qai
  by_cases he : q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
      integerEdgeKeep Q u eligible g L K extra n ∧ integerEdgeKeep Q u eligible g L K extra m
  · rw [if_pos he]
    have hkeep : eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.1, he.2.2.2.1, he.2.2.2.2.1⟩
    rw [if_pos he.2.1, QaE, if_pos hkeep]
    simp only [abs_div, abs_mul, abs_of_nonneg hL, abs_of_nonneg (hu q hq),
      abs_of_pos (hg n), abs_of_pos (hg m)]
    apply le_of_eq
    field_simp [(hg n).ne', (hg m).ne']
  · rw [if_neg he, abs_zero, zero_mul, zero_div]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (QbK Q u eligible g L K extra n q hL (hu q hq))
    · exact le_rfl
lemma Qfc
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (q : ℕ) (hq : q ∈ Q) (n m : ℤ) :
    |Qai Q u eligible g center L K extra h d q m n| * g m / g n ≤
      if m = n - (h * q * d : ℕ) then
        |center n| * QaE Q u eligible g L K extra n q else 0 := by
  classical
  unfold Qai
  by_cases he : q ∈ Q ∧ n = m + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ m ∧
      integerEdgeKeep Q u eligible g L K extra m ∧ integerEdgeKeep Q u eligible g L K extra n
  · rw [if_pos he]
    have hm : m = n - (h * q * d : ℕ) := by omega
    have hdiv : (q : ℤ) ∣ n := (Qht h q d m n he.2.1).mpr he.2.2.2.1
    have hkeep : eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.1, hdiv, he.2.2.2.2.2⟩
    have hc : center m = center n := by rw [he.2.1, hperiod q hq m]
    rw [if_pos hm, QaE, if_pos hkeep, hc]
    simp only [abs_div, abs_mul, abs_of_nonneg hL, abs_of_nonneg (hu q hq),
      abs_of_pos (hg n), abs_of_pos (hg m)]
    apply le_of_eq
    field_simp [(hg n).ne', (hg m).ne']
  · rw [if_neg he, abs_zero, zero_mul, zero_div]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (QbK Q u eligible g L K extra n q hL (hu q hq))
    · exact le_rfl
lemma Qff
    {ι : Type*} [Fintype ι] (site : ι → ℤ) (hinj : Function.Injective site)
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (q : ℕ) (hq : q ∈ Q) (i : ι) :
    (∑ j, |Qai Q u eligible g center L K extra h d q (site i) (site j)| *
      g (site j) / g (site i)) ≤
      |center (site i)| * QaE Q u eligible g L K extra (site i) q := by
  apply le_trans (sum_le_sum (fun j _ =>
    Qfe Q u eligible g center L K extra h d hL hu hg q hq _ _))
  exact QdK site hinj _ _ (mul_nonneg (abs_nonneg _)
    (QbK Q u eligible g L K extra _ q hL (hu q hq)))
lemma Qfd
    {ι : Type*} [Fintype ι] (site : ι → ℤ) (hinj : Function.Injective site)
    (hL : 0 ≤ L) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (q : ℕ) (hq : q ∈ Q) (i : ι) :
    (∑ j, |Qai Q u eligible g center L K extra h d q (site j) (site i)| *
      g (site j) / g (site i)) ≤
      |center (site i)| * QaE Q u eligible g L K extra (site i) q := by
  apply le_trans (sum_le_sum (fun j _ =>
    Qfc Q u eligible g center L K extra h d hL hu hg hperiod q hq _ _))
  exact QdK site hinj _ _ (mul_nonneg (abs_nonneg _)
    (QbK Q u eligible g L K extra _ q hL (hu q hq)))
theorem Qgw
    {ι : Type*} [Fintype ι] (site : ι → ℤ) (hinj : Function.Injective site)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (i : ι) :
    ∑ j, |QaP site Q u eligible g center L K extra h d i j| *
      g (site j) / g (site i) ≤ 2 * K * |center (site i)| := by
  have habs (j : ι) : |QaP site Q u eligible g center L K extra h d i j| ≤
      ∑ q ∈ Q, (|Qai Q u eligible g center L K extra h d q (site i) (site j)| +
        |Qai Q u eligible g center L K extra h d q (site j) (site i)|) := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun q _ => abs_add_le _ _)
  calc
    _ ≤ ∑ j, (∑ q ∈ Q, (|Qai Q u eligible g center L K extra h d q (site i) (site j)| +
        |Qai Q u eligible g center L K extra h d q (site j) (site i)|)) *
        g (site j) / g (site i) := by
      apply sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (habs j) (hg _).le) (hg _).le
    _ = ∑ q ∈ Q, ∑ j, (|Qai Q u eligible g center L K extra h d q (site i) (site j)| +
        |Qai Q u eligible g center L K extra h d q (site j) (site i)|) *
        g (site j) / g (site i) := by
      simp only [sum_mul, sum_div]
      rw [sum_comm]
    _ = ∑ q ∈ Q,
        ((∑ j, |Qai Q u eligible g center L K extra h d q (site i) (site j)| * g (site j) / g (site i)) +
          ∑ j, |Qai Q u eligible g center L K extra h d q (site j) (site i)| * g (site j) / g (site i)) := by
      simp only [add_mul, add_div, sum_add_distrib]
    _ ≤ ∑ q ∈ Q, 2 * |center (site i)| * QaE Q u eligible g L K extra (site i) q := by
      apply sum_le_sum
      intro q hq
      have hf := Qff Q u eligible g center L K extra h d site hinj hL.le hu hg q hq i
      have hb := Qfd Q u eligible g center L K extra h d site hinj hL.le hu hg hperiod q hq i
      exact (add_le_add hf hb).trans_eq (by ring)
    _ = 2 * |center (site i)| * (∑ q ∈ Q, QaE Q u eligible g L K extra (site i) q) :=
      (mul_sum ..).symm
    _ ≤ 2 * |center (site i)| * K := mul_le_mul_of_nonneg_left
      (QdD Q u eligible g L K extra _ hL hK) (by positivity)
    _ = _ := by ring
lemma Qgt
    {ι : Type*} [Fintype ι] (site : ι → ℤ)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (i j : ι)
    (hA : QaP site Q u eligible g center L K extra h d i j ≠ 0) :
    center (site i) = center (site j) := by
  classical
  by_contra hc
  apply hA
  unfold QaP
  apply sum_eq_zero
  intro q hq
  have hf : Qai Q u eligible g center L K extra h d q (site i) (site j) = 0 := by
    unfold Qai
    split_ifs with he
    · exact False.elim (hc (by rw [he.2.1, hperiod q hq (site i)]))
    · rfl
  have hb : Qai Q u eligible g center L K extra h d q (site j) (site i) = 0 := by
    unfold Qai
    split_ifs with he
    · exact False.elim (hc (by rw [he.2.1, hperiod q hq (site j)]))
    · rfl
  simp only [hf, hb, add_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι : Type*} [Fintype ι]
noncomputable def maskMatrix (gate : ι → ι → Prop) (A : ι → ι → ℂ) (i j : ι) : ℂ := by
  classical
  exact if gate i j then A i j else 0
omit [Fintype ι] in
lemma QgM (gate : ι → ι → Prop) (A : ι → ι → ℂ) (i j : ι) :
    ‖maskMatrix gate A i j‖ ≤ ‖A i j‖ := by
  classical
  unfold maskMatrix
  split_ifs
  · exact le_rfl
  · simp
omit [Fintype ι] in
lemma QgL (gate : ι → ι → Prop) (A : ι → ι → ℂ) (a : ι → ℝ)
    (hlevel : ∀ i j, A i j ≠ 0 → a i = a j) (i j : ι)
    (hij : maskMatrix gate A i j ≠ 0) : a i = a j := by
  classical
  apply hlevel i j
  intro hz
  exact hij (by simp [maskMatrix, hz])
lemma QgN (gate : ι → ι → Prop) (A : ι → ι → ℂ)
    (g a : ι → ℝ) (c : ℝ) (hg : ∀ i, 0 < g i)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * g j / g i ≤ c * a i) (i : ι) :
    ∑ j, ‖maskMatrix gate A i j‖ * g j / g i ≤ c * a i := by
  apply le_trans _ (hrow i)
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (QgM gate A i j) (hg j).le) (hg i).le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι : Type*} [Fintype ι]
noncomputable def QaK
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop) : ι → ι → ℂ :=
  maskMatrix gate (fun i j => (QaP site Q u eligible g center L K extra h d i j : ℂ))
lemma Qcm
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop) (hgate : ∀ i j, gate i j ↔ gate j i) (i j : ι) :
    QaK site Q u eligible g center L K extra h d gate i j =
      star (QaK site Q u eligible g center L K extra h d gate j i) := by
  classical
  simp only [QaK, maskMatrix, hgate i j]
  split_ifs
  · simp only [Complex.star_def, Complex.conj_ofReal]
    rw [Qgv site Q u eligible g center L K extra h d i j]
  · simp
lemma Qcn
    (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n) (i : ι) :
    ∑ j, ‖QaK site Q u eligible g center L K extra h d gate i j‖ *
      g (site j) / g (site i) ≤ 2 * K * |center (site i)| := by
  apply QgN gate _ (fun i => g (site i)) (fun i => |center (site i)|)
    (2 * K) (fun i => hg _)
  intro k
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    Qgw Q u eligible g center L K extra h d site hinj hL hK hu hg hperiod k
lemma Qdd
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n) (i j : ι)
    (hij : QaK site Q u eligible g center L K extra h d gate i j ≠ 0) :
    |center (site i)| = |center (site j)| := by
  apply QgL gate _ (fun i => |center (site i)|) _ i j hij
  intro k m hkm
  exact congrArg abs (Qgt Q u eligible g center L K extra h d
    site hperiod k m (fun hz => hkm (by simp [hz])))
theorem QgP
    (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : ι → ι → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n)
    (v : ι → ℂ) :
    (∑ i, ‖∑ j, QaK site Q u eligible g center L K extra h d gate i j * v j‖ ^ 2) ≤
      4 * K ^ 2 * ∑ i, |center (site i)| ^ 2 * ‖v i‖ ^ 2 := by
  have hs := QdO
    (QaK site Q u eligible g center L K extra h d gate)
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _)
    (fun i j => by rw [Qcm site Q u eligible g center L K extra h d gate hgate i j, norm_star])
    (Qdd site Q u eligible g center L K extra h d gate hperiod)
    (Qcn site hinj Q u eligible g center L K extra h d gate hL hK hu hg hperiod) v
  convert! hs using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  {P : α → Type*} [∀ i, Fintype (P i)]
noncomputable def Qax
    (value : (i : α) → P i → ℕ) (offset : (i : α) → P i → ℤ)
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (x : (i : α) → P i) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  matrixOperator (QaK site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x)))
omit [DecidableEq α] [∀ i, Fintype (P i)] in
theorem QhL
    (value : (i : α) → P i → ℕ) (offset : (i : α) → P i → ℤ)
    (site : ι → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (x : (i : α) → P i) :
    IsSelfAdjoint (Qax value offset site Q u eligible g L K extra h gate x) := by
  apply Qde
  exact Qcm site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x)) (hgate _)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
theorem QhK
    (value : (i : α) → P i → ℕ) (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (x : (i : α) → P i) :
    ‖Qax value offset site Q u eligible g L K extra h gate x‖ ≤ 2 * K := by
  let d := familyTuple value x
  let center := familyCenter value offset x
  let A := QaK site Q u (eligible d) g center L K (extra d) h d (gate d)
  have hperiod : ∀ q ∈ Q, ∀ n, center (n + (h * q * d : ℕ)) = center n :=
    fun q _ n => Qck value offset x h q n
  change ‖matrixOperator A‖ ≤ _
  apply Qjt (matrixOperator A) A (QbJ A)
    (fun i => g (site i)) (fun i => |center (site i)|) (2 * K) (by positivity)
    (fun i => hg _) (fun i => abs_nonneg _) (fun i => Qf9 value hprime offset x _)
  · intro i j
    dsimp [A]
    rw [Qcm site Q u (eligible d) g center L K (extra d) h d (gate d) (hgate d) i j, norm_star]
  · exact Qdd site Q u (eligible d) g center L K (extra d) h d (gate d) hperiod
  · exact Qcn site hinj Q u (eligible d) g center L K (extra d) h d (gate d) hL hK hu hg hperiod
theorem QhM
    (value : (i : α) → P i → ℕ) (hprime : ∀ i p, (value i p).Prime)
    (offset : (i : α) → P i → ℤ) (site : ι → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ι → ι → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ i, ∑ p, (value i p : ℝ)⁻¹ ≤ 2 * W)
    (v : EuclideanSpace ℂ ι)
    (hdegree : ∀ k, v k ≠ 0 →
      (∑ i, ∑ p : P i, if (value i p : ℤ) ∣ offset i p + site k then (1 : ℝ) else 0) ≤
        6 * W * Fintype.card α) :
    (∑ x, ‖Qax value offset site Q u eligible g L K extra h gate x v‖ ^ 2) ≤
      4 * K ^ 2 * (8 * W) ^ Fintype.card α * ‖v‖ ^ 2 := by
  let A (x : (i : α) → P i) := QaK site Q u (eligible (familyTuple value x))
    g (familyCenter value offset x) L K (extra (familyTuple value x)) h
    (familyTuple value x) (gate (familyTuple value x))
  have hlocal (x : (i : α) → P i) :
      (∑ i, ‖∑ j, A x i j * v j‖ ^ 2) ≤
        (2 * K) ^ 2 * ∑ i, |familyCenter value offset x (site i)| ^ 2 * ‖v i‖ ^ 2 := by
    have hh := QgP site hinj Q u (eligible (familyTuple value x))
      g (familyCenter value offset x) L K (extra (familyTuple value x)) h (familyTuple value x)
      (gate (familyTuple value x)) (hgate _) hL hK hu hg
      (fun q _ n => Qck value offset x h q n) (fun i => v i)
    convert! hh using 1
    ring
  have hs := QgH A (fun x i => |familyCenter value offset x (site i)|)
    (2 * K) ((8 * W) ^ Fintype.card α) (fun i => v i) hlocal
    (fun i hi => Qga value hprime offset (site i) W hV (hdegree i hi))
  calc
    _ = ∑ x, ∑ i, ‖∑ j, A x i j * v j‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Qax, QbJ, A]
    _ ≤ (2 * K) ^ 2 * (8 * W) ^ Fintype.card α * ∑ i, ‖v i‖ ^ 2 := hs
    _ = _ := by rw [EuclideanSpace.norm_sq_eq]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical NNReal ENNReal
theorem QhY {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, Qac (P j) ≤ 2 * W) :
    let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible g L K extra h gate
    let proj := Qaz (fun i : V =>
      (Qak (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    ∀ R : ℝ, 0 ≤ R → 2 * K ≤ R → 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2 →
      spectralRadius ℂ (Qa1 B) ≤ ENNReal.ofReal R →
      ‖proj * (∑ d, B d) * proj‖ ≤ 3 * R := by
  dsimp only
  intro R hR hsingle hsquare hradius
  let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
    site Q u eligible g L K extra h gate
  let keep := fun i : V => (Qak (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J
  let proj := Qaz keep
  apply Qg4 B
    (fun d => QhL _ _ _ _ _ _ _ _ _ _ _ _ hgate d)
    proj (Qch keep) (QeO keep)
    ⟨R, hR⟩
  · intro d
    exact (QhK _ (fun j p => hprime j _ p.property)
      _ _ hinj _ _ _ _ _ _ _ _ _ hgate hL hK hu hg d).trans hsingle
  · intro v hv
    change (∑ d, ‖B d v‖ ^ 2) ≤ R ^ 2 * ‖v‖ ^ 2
    have hs := QhM (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) (fun _ _ => 0) site hinj
      Q u eligible g L K W extra h gate hgate hL hK hu hg hV v ?_
    · apply hs.trans
      exact mul_le_mul_of_nonneg_right (by simpa only [Fintype.card_fin] using hsquare)
        (sq_nonneg ‖v‖)
    · intro i hi
      have hk := QeP keep v hv i hi
      simpa only [zero_add, QhX P hdisjoint, Fintype.card_fin] using hk
  · convert! hradius using 1
    exact (ENNReal.ofReal_eq_coe_nnreal hR).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa3 {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℝ :=
  (spectralRadius ℂ (matrixOperator (fun i j => (A i j : ℂ)))).toReal
private lemma end_spectral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) : spectralRadius ℂ A ≤ ‖A‖₊ := by
  rcases subsingleton_or_nontrivial E with h | h
  · letI : Subsingleton (E →L[ℂ] E) :=
      ⟨fun S T => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
    rw [spectrum.SpectralRadius.of_subsingleton]
    exact bot_le
  · exact spectrum.spectralRadius_le_nnnorm A
lemma Qik {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (k : ℕ) (hk : 0 < k) :
    Qa3 A ^ (2 * k) ≤ QaV (A ^ k) := by
  let T := matrixOperator (fun i j => (A i j : ℂ))
  have hp := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) T k (by omega)).trans
    (end_spectral_le (T ^ k))
  have hr : Qa3 A ^ k ≤ ‖T ^ k‖ := by
    have ht := ENNReal.toReal_mono (by exact ENNReal.coe_ne_top) hp
    simpa only [Qa3, ENNReal.toReal_pow, ENNReal.coe_toReal,
      coe_nnnorm] using ht
  have hm := hr.trans (Qii A k)
  have hnonneg : 0 ≤ Qa3 A ^ k := pow_nonneg ENNReal.toReal_nonneg _
  have hs := (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mpr hm
  rw [Real.sq_sqrt (Qco _)] at hs
  simpa only [Nat.mul_comm 2 k, pow_mul] using hs
theorem FiniteLaw.QgW {V Ω : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω]
    (μ : FiniteLaw Ω) (A : Ω → Matrix V V ℝ) (k : ℕ) (hk : 0 < k)
    (B : ℝ) (hB : 0 < B)
    (hmoment : μ.average (fun x => QaV (A x ^ k)) ≤ B ^ (2 * k)) :
    μ.probability (fun x => Real.exp 1 * B < Qa3 (A x)) ≤
      Real.exp (-(2 * k : ℕ)) := by
  have hden : 0 < (Real.exp 1 * B) ^ (2 * k) := pow_pos (mul_pos (Real.exp_pos _) hB) _
  calc
    _ ≤ μ.average (fun x => QaV (A x ^ k) / (Real.exp 1 * B) ^ (2 * k)) := by
      apply μ.average_mono
      intro x
      by_cases hx : Real.exp 1 * B < Qa3 (A x)
      · rw [if_pos hx]
        apply (one_le_div hden).mpr
        exact (pow_le_pow_left₀ (by positivity) hx.le _).trans
          (Qik (A x) k hk)
      · rw [if_neg hx]
        exact div_nonneg (Qco _) hden.le
    _ = μ.average (fun x => QaV (A x ^ k)) / (Real.exp 1 * B) ^ (2 * k) := by
      simp only [div_eq_mul_inv, μ.QcL]
    _ ≤ B ^ (2 * k) / (Real.exp 1 * B) ^ (2 * k) :=
      div_le_div_of_nonneg_right hmoment hden.le
    _ = ((Real.exp 1) ^ (2 * k))⁻¹ := by
      rw [mul_pow]
      field_simp
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      simp
lemma Qi9 (B : ℝ) (hB : 1 ≤ B) (n : ℕ) (hn : 0 < n) :
    B ^ n + 1 ≤ (2 * B) ^ n := by
  have hb : 1 ≤ B ^ n := one_le_pow₀ hB
  have ht : (2 : ℝ) ≤ 2 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ]
    nlinarith [(one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ m)]
  rw [mul_pow]
  nlinarith
theorem FiniteLaw.QgX {V Ω : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω]
    (μ : FiniteLaw Ω) (A : Ω → Matrix V V ℝ) (k : ℕ) (hk : 0 < k)
    (B : ℝ) (hB : 1 ≤ B)
    (hmoment : μ.average (fun x => QaV (A x ^ k)) ≤ B ^ (2 * k) + 1) :
    μ.probability (fun x => Real.exp 1 * (2 * B) < Qa3 (A x)) ≤
      Real.exp (-(2 * k : ℕ)) := by
  exact μ.QgW A k hk (2 * B) (by linarith)
    (hmoment.trans (Qi9 B hB (2 * k) (by omega)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {D V : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
noncomputable def QbQ :
    (D → EuclideanSpace ℂ V) ≃L[ℂ] EuclideanSpace ℂ (D × V) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 (fun x => v x.1 x.2)
      invFun := fun v d => WithLp.toLp 2 (fun i => v (d, i))
      left_inv := by intro v; ext d i; rfl
      right_inv := by intro v; ext x; rfl
      map_add' := by intro v w; ext x; rfl
      map_smul' := by intro c v; ext x; rfl }
omit [DecidableEq D] [DecidableEq V] in
lemma Qej (v : D → EuclideanSpace ℂ V) (d : D) (i : V) :
    QbQ v (d, i) = v d i := rfl
omit [DecidableEq D] [DecidableEq V] in
lemma Qek (v : EuclideanSpace ℂ (D × V)) (d : D) (i : V) :
    QbQ.symm v d i = v (d, i) := rfl
set_option maxHeartbeats 850000 in
lemma Qel (A : D → Matrix V V ℝ) :
    QbQ.conjContinuousAlgEquiv
      (Qa1 (fun d => matrixOperator (fun i j => (A d i j : ℂ)))) =
      matrixOperator (fun i j => (Qbh A i j : ℂ)) := by
  ext v x
  rcases x with ⟨d, i⟩
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, Qej]
  change (∑ l ∈ univ.erase d, matrixOperator (fun i j => (A l i j : ℂ))
    (QbQ.symm v l)) i = _
  simp only [WithLp.ofLp_sum, Finset.sum_apply, QbJ,
    Qek]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ l : D, if d ≠ l then ∑ j : V, (A l i j : ℂ) * v (l, j) else 0 := by
      have he : univ.erase d = univ.filter (fun l : D => d ≠ l) := by
        ext l
        simp [ne_comm]
      rw [he, sum_filter]
    _ = _ := by
      apply sum_congr rfl
      intro l _
      by_cases hd : d ≠ l <;> simp [Qbh, hd]
theorem Qem (A : D → Matrix V V ℝ) :
    spectralRadius ℂ
      (Qa1 (fun d => matrixOperator (fun i j => (A d i j : ℂ)))) =
      spectralRadius ℂ (matrixOperator (fun i j => (Qbh A i j : ℂ))) := by
  let e := (QbQ (D := D) (V := V)).conjContinuousAlgEquiv
  have hs := AlgEquiv.spectrum_eq e
    (Qa1 (fun d => matrixOperator (fun i j => (A d i j : ℂ))))
  rw [Qel] at hs
  simp only [spectralRadius, hs]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical NNReal ENNReal
noncomputable def QbC {J : ℕ} {V : Type*} [Fintype V]
    (P : Fin J → Finset ℕ) (site : V → ℤ) (Q : Finset ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (d : (j : Fin J) → P j) : Matrix V V ℝ :=
  fun i j => if gate (∏ k, (d k).val) i j then
    QaP site Q u (eligible (∏ k, (d k).val)) g
      (centeredTuple (∏ k, (d k).val).primeFactors) L K
      (extra (∏ k, (d k).val)) h (∏ k, (d k).val) i j else 0
lemma QhJ {J : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (d : (j : Fin J) → P j) :
    Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible g L K extra h gate d =
    matrixOperator (fun i j => (QbC P site Q u eligible g L K extra h gate d i j : ℂ)) := by
  have hc : familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d =
      centeredTuple (∏ j, (d j).val).primeFactors := by
    funext n
    exact Qb1 _ (fun j p => hprime j _ p.property)
      d (Qbo d hdisjoint) n
  unfold Qax
  rw [hc]
  congr 1
  funext i j
  simp only [QaK, maskMatrix, QbC, familyTuple]
  split_ifs <;> simp
theorem QhZ {J : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, Qac (P j) ≤ 2 * W)
    (R : ℝ) (hR : 0 ≤ R) (hsingle : 2 * K ≤ R)
    (hsquare : 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2)
    (hradius : Qa3 (Qbh
      (QbC P site Q u eligible g L K extra h gate)) ≤ R) :
    let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible g L K extra h gate
    let proj := Qaz (fun i : V =>
      (Qak (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    ‖proj * (∑ d, B d) * proj‖ ≤ 3 * R := by
  apply QhY P hprime hdisjoint site hinj Q u eligible g
    L K W extra h gate hgate hL hK hu hg hV R hR hsingle hsquare
  have he : Qax (fun j (p : P j) => p.val)
      (fun _ _ => 0) site Q u eligible g L K extra h gate =
      (fun d => matrixOperator (fun i j =>
        (QbC P site Q u eligible g L K extra h gate d i j : ℂ))) := by
    funext d
    exact QhJ P hprime hdisjoint site Q u eligible g
      L K extra h gate d
  rw [he, Qem]
  have ht : spectralRadius ℂ (matrixOperator (fun i j =>
      (Qbh
        (QbC P site Q u eligible g L K extra h gate) i j : ℂ))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (end_spectral_le _)
  rw [← ENNReal.ofReal_toReal ht]
  exact ENNReal.ofReal_le_ofReal hradius
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QhC {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (d : (j : Fin J) → P j) (n : ℤ) :
    QbV (∏ j, (d j).val).primeFactors n =
      ∏ j, ((if ((d j).val : ℤ) ∣ n then 1 else 0) + 1 / ((d j).val : ℝ)) := by
  have hinj := Qbo d hdisjoint
  have hf : (∏ j, (d j).val).primeFactors = univ.image (fun j => (d j).val) :=
    Qcl (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) d hinj
  rw [QbV, hf]
  rw [prod_image]
  intro i _ j _ hij
  exact hinj hij
lemma QhD {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) :
    (∑ d ∈ Qat P, QbV d.primeFactors n) =
      ∏ j, ((Qak (P j) n : ℝ) + Qac (P j)) := by
  rw [Qat, sum_image]
  · simp_rw [QhC P hprime hdisjoint]
    have he := (Fintype.prod_sum (fun j (p : P j) =>
      (if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p.val : ℝ))).symm
    apply he.trans
    apply prod_congr rfl
    intro j _
    rw [sum_add_distrib, QcI]
    simp only [booleanCount, Qac, decide_eq_true_eq, one_div]
  · intro x _ y _ hxy
    exact Qcx hprime hdisjoint hxy
lemma QhE {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) (W : ℝ)
    (hV : ∀ j, Qac (P j) ≤ 2 * W)
    (hdegree : (Qak (univ.biUnion P) n : ℝ) ≤ 6 * W * J) :
    (∑ d ∈ Qat P, QbV d.primeFactors n) ≤ (8 * W) ^ J := by
  rw [QhD P hprime hdisjoint]
  have hd : (∑ j, (Qak (P j) n : ℝ)) ≤ 6 * W * J := by
    rw [← Nat.cast_sum, ← QcF P hdisjoint]
    exact hdegree
  have hb := Qdh
    (fun j => (Qak (P j) n : ℝ) + Qac (P j)) (8 * W)
    (fun j => add_nonneg (Nat.cast_nonneg _) (by unfold Qac; positivity))
    (QdI (fun j => (Qak (P j) n : ℝ))
      (fun j => Qac (P j)) W hV (by simpa only [Fintype.card_fin] using hd))
  simpa only [Fintype.card_fin] using hb
lemma QdT {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) (W : ℝ)
    (hV : ∀ j, Qac (P j) ≤ 2 * W)
    (hdegree : (Qak (univ.biUnion P) n : ℝ) ≤ 6 * W * J) :
    (∑ d ∈ Qat P, |centeredTuple d.primeFactors n|) ≤ (8 * W) ^ J := by
  exact (sum_le_sum (fun d _ => QdS d.primeFactors n)).trans
    (QhE P hprime hdisjoint n W hV hdegree)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qjr {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℂ) (g R : V → ℝ) (hg : ∀ i, 0 < g i)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, ‖v i‖ ≤ g i)
    (hrow : ∀ i, v i ≠ 0 → ∑ j, ‖A i j‖ * g j / g i ≤ R i) :
    ‖inner ℂ v (matrixOperator A v)‖ ≤
      ∑ i, if v i = 0 then 0 else R i * (g i) ^ 2 := by
  rw [PiLp.inner_apply]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  · rw [if_neg hi]
    calc
      ‖inner ℂ (v i) (matrixOperator A v i)‖ ≤ ‖v i‖ * ‖matrixOperator A v i‖ :=
        norm_inner_le_norm _ _
      _ ≤ g i * (∑ j, ‖A i j‖ * g j) := by
        apply mul_le_mul (hv i) _ (norm_nonneg _) (hg i).le
        rw [QbJ]
        apply (norm_sum_le _ _).trans
        exact sum_le_sum (fun j _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))
      _ = (∑ j, ‖A i j‖ * g j / g i) * (g i) ^ 2 := by
        rw [← sum_div]
        field_simp [(hg i).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
lemma Qjs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℂ) (g : V → ℝ) (R G : ℝ)
    (hg : ∀ i, 0 < g i) (hR : 0 ≤ R) (hGnonneg : 0 ≤ G)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, ‖v i‖ ≤ g i)
    (hrow : ∀ i, v i ≠ 0 → ∑ j, ‖A i j‖ * g j / g i ≤ R)
    (hG : ∀ i, v i ≠ 0 → (g i) ^ 2 ≤ G) :
    ‖inner ℂ v (matrixOperator A v)‖ ≤ Fintype.card V * R * G := by
  apply (Qjr A g (fun _ => R) hg v hv hrow).trans
  calc
    (∑ i, if v i = 0 then 0 else R * (g i) ^ 2) ≤ ∑ _i : V, R * G := by
      apply sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · rw [if_pos hi]
        exact mul_nonneg hR hGnonneg
      · rw [if_neg hi]
        exact mul_le_mul_of_nonneg_left (hG i hi) hR
    _ = _ := by simp; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QgV {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (A : D → V → V → ℂ) :
    matrixOperator (fun i j => ∑ d, A d i j) = ∑ d, matrixOperator (A d) := by
  ext v i
  simp only [_root_.sum_apply, QbJ,
    WithLp.ofLp_sum, Finset.sum_apply, sum_mul]
  rw [sum_comm]
lemma QdJ {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (n : ℤ) (W : ℝ)
    (hV : ∀ j, Qac (P j) ≤ 2 * W)
    (hdegree : (Qak (univ.biUnion P) n : ℝ) ≤ 6 * W * J) :
    (∑ d : (j : Fin J) → P j,
      |familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d n|) ≤ (8 * W) ^ J := by
  have hb := QdT P hprime hdisjoint n W hV hdegree
  rw [Qat, sum_image] at hb
  · simpa only [Qb1 _ (fun j p => hprime j _ p.property)
      _ (Qbo _ hdisjoint), familyTuple] using hb
  · intro d _ e _ hde
    exact Qcx hprime hdisjoint hde
theorem Qh1 {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, Qac (P j) ≤ 2 * W)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, ‖v i‖ ≤ g (site i))
    (hdegree : ∀ i, v i ≠ 0 →
      (Qak (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    (G : ℝ) (hG : 0 ≤ G) (hweight : ∀ i, v i ≠ 0 → (g (site i)) ^ 2 ≤ G) :
    ‖inner ℂ v ((∑ d, Qax (fun j (p : P j) => p.val)
      (fun _ _ => 0) site Q u eligible g L K extra h gate d) v)‖ ≤
        Fintype.card V * (2 * K * (8 * W) ^ J) * G := by
  let A (d : (j : Fin J) → P j) := QaK site Q u
    (eligible (familyTuple (fun j (p : P j) => p.val) d)) g
    (familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d)
    L K (extra (familyTuple (fun j (p : P j) => p.val) d)) h
    (familyTuple (fun j (p : P j) => p.val) d)
    (gate (familyTuple (fun j (p : P j) => p.val) d))
  have hrow (i : V) (hi : v i ≠ 0) :
      (∑ j, ‖∑ d, A d i j‖ * g (site j) / g (site i)) ≤ 2 * K * (8 * W) ^ J := by
    calc
      _ ≤ ∑ j, (∑ d, ‖A d i j‖) * g (site j) / g (site i) := by
        apply sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hg _).le) (hg _).le
      _ = ∑ d, ∑ j, ‖A d i j‖ * g (site j) / g (site i) := by
        simp only [sum_mul, sum_div]
        rw [sum_comm]
      _ ≤ ∑ d : (j : Fin J) → P j,
          2 * K * |familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d (site i)| := by
        apply sum_le_sum
        intro d _
        exact Qcn site hinj Q u _ g _ L K _ h _ _
          hL hK hu hg (fun q _ n => Qck _ _ d h q n) i
      _ = 2 * K * ∑ d : (j : Fin J) → P j,
          |familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d (site i)| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (QdJ P hprime hdisjoint (site i) W hV (hdegree i hi)) (by positivity)
  have ht := Qjs (fun i j => ∑ d, A d i j)
    (fun i => g (site i)) (2 * K * (8 * W) ^ J) G
    (fun i => hg _) (by positivity) hG v hv hrow hweight
  rw [QgV] at ht
  exact ht
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qap (n : ℤ) : ℂ := liouville n.toNat
lemma QgF (n : ℕ) : ‖liouville n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [liouville]
  · exact QgG n (Nat.pos_of_ne_zero hn)
lemma Qc6 (n : ℤ) : ‖Qap n‖ ≤ 1 :=
  QgF _
lemma QdH (n : ℤ) : star (Qap n) = Qap n := by
  simp [Qap, liouville]
lemma Qfb (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ)
    (hg : ∀ z, g z ≠ 0) :
    star ((g n : ℂ) * Qap n) *
        (Qai Q u eligible g center L K extra h d q n m : ℂ) *
        ((g m : ℂ) * Qap m) =
      if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra m then
          (L * u q * center n : ℝ) * Qap n * Qap m else 0 := by
  unfold Qai
  split_ifs with he
  · simp only [star_mul, Complex.star_def, Complex.conj_ofReal, QdH,
      Complex.ofReal_div, Complex.ofReal_mul]
    have hn : (g n : ℂ) ≠ 0 := by exact_mod_cast hg n
    have hm : (g m : ℂ) ≠ 0 := by exact_mod_cast hg m
    field_simp
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qi6 {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℝ) (v : EuclideanSpace ℂ V) (hv : ∀ i, star (v i) = v i) :
    inner ℂ v (matrixOperator (fun i j => ((a i j + a j i : ℝ) : ℂ)) v) =
      2 * ∑ i, ∑ j, (a i j : ℂ) * v i * v j := by
  change (∑ i, (∑ j, ((a i j + a j i : ℝ) : ℂ) * v j) * star (v i)) = _
  have hf : (∑ i, ∑ j, (a i j : ℂ) * v j * v i) =
      ∑ i, ∑ j, (a i j : ℂ) * v i * v j := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have hr : (∑ i, ∑ j, (a j i : ℂ) * v j * v i) =
      ∑ i, ∑ j, (a i j : ℂ) * v i * v j := by
    rw [sum_comm]
  calc
    _ = (∑ i, ∑ j, (a i j : ℂ) * v j * v i) +
        (∑ i, ∑ j, (a j i : ℂ) * v j * v i) := by
      simp only [hv, Complex.ofReal_add, add_mul, sum_add_distrib, sum_mul]
    _ = _ := by rw [hf, hr]; ring
lemma QgO {V : Type*} [Fintype V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : V → V → Prop) (hgate : ∀ i j, gate i j ↔ gate j i) (i j : V) :
    QaK site Q u eligible g center L K extra h d gate i j =
      ((if gate i j then ∑ q ∈ Q, Qai Q u eligible g center L K extra h d q
        (site i) (site j) else 0) +
       (if gate j i then ∑ q ∈ Q, Qai Q u eligible g center L K extra h d q
        (site j) (site i) else 0) : ℝ) := by
  simp only [QaK, maskMatrix, QaP,
    hgate i j, sum_add_distrib]
  split_ifs <;> simp
theorem QgQ {V : Type*} [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (h d : ℕ)
    (gate : V → V → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (v : EuclideanSpace ℂ V) (hv : ∀ i, star (v i) = v i) :
    inner ℂ v (matrixOperator
      (QaK site Q u eligible g center L K extra h d gate) v) =
      2 * ∑ i, ∑ j,
        ((if gate i j then ∑ q ∈ Q, Qai Q u eligible g center L K extra h d q
          (site i) (site j) else 0) : ℝ) * v i * v j := by
  have hm : QaK site Q u eligible g center L K extra h d gate =
      fun i j => (((if gate i j then ∑ q ∈ Q,
          Qai Q u eligible g center L K extra h d q (site i) (site j) else 0) +
        (if gate j i then ∑ q ∈ Q,
          Qai Q u eligible g center L K extra h d q (site j) (site i) else 0) : ℝ) : ℂ) := by
    funext i j
    exact QgO site Q u eligible g center L K extra h d gate hgate i j
  rw [hm]
  exact Qi6 _ v hv
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def QaM (g : ℤ → ℝ) (keep : ℤ → Prop) (n : ℤ) : ℂ :=
  if keep n then (g n : ℂ) * Qap n else 0
noncomputable def QaD (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℂ :=
  if keep n ∧ keep m ∧ q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧
    eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n ∧
    integerEdgeKeep Q u eligible g L K extra m then
      (u q * center n : ℝ) * Qap n * Qap m else 0
lemma QdB (g : ℤ → ℝ) (keep : ℤ → Prop) (n : ℤ) :
    star (QaM g keep n) = QaM g keep n := by
  unfold QaM
  split_ifs <;> simp [star_mul, QdH, mul_comm]
theorem QiE (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q : ℕ) (n m : ℤ) (hg : ∀ z, g z ≠ 0) :
    star (QaM g keep n) *
        (Qai Q u eligible g center L K extra h d q n m : ℂ) *
        QaM g keep m =
      (L : ℂ) * QaD Q u eligible g center L K extra keep h d q n m := by
  by_cases hn : keep n
  · by_cases hm : keep m
    · simp only [QaM, if_pos hn, if_pos hm]
      rw [Qfb Q u eligible g center L K extra h d q n m hg]
      simp only [QaD, hn, hm, true_and]
      split_ifs <;> simp only [Complex.ofReal_mul, mul_zero]
      ring
    · simp [QaM, QaD, hm]
  · simp [QaM, QaD, hn]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def edgeBlockSum {E : Type*} (edges : Finset E) (r : E → ℕ)
    (c : E → ℕ → ℂ) (M t : ℕ) : ℂ :=
  ∑ i ∈ range M, ∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0
noncomputable def fullBlockSum {E : Type*} (edges : Finset E)
    (c : E → ℕ → ℂ) (M t : ℕ) : ℂ :=
  ∑ i ∈ range M, ∑ e ∈ edges, c e (t + i + 2)
lemma Qfj {E : Type*} (edges : Finset E) (r : E → ℕ)
    (c : E → ℕ → ℂ) (M R t : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hr : ∀ e ∈ edges, r e ≤ R)
    (hc : ∀ n, 0 < n → (∑ e ∈ edges, ‖c e n‖) ≤ D) :
    ‖edgeBlockSum edges r c M t - fullBlockSum edges c M t‖ ≤ R * D := by
  have hterm (i : ℕ) :
      ‖(∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0) -
        ∑ e ∈ edges, c e (t + i + 2)‖ ≤ if M - R ≤ i then D else 0 := by
    by_cases hi : M - R ≤ i
    · rw [if_pos hi, ← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (hc (t + i + 2) (by omega))
      apply sum_le_sum
      intro e _
      split_ifs <;> simp
    · rw [if_neg hi]
      have he (e : E) (he : e ∈ edges) : i + 1 + r e ≤ M := by
        have := hr e he
        omega
      have hz : (∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0) =
          ∑ e ∈ edges, c e (t + i + 2) := by
        apply sum_congr rfl
        intro e he'
        rw [if_pos (he e he')]
      simp only [hz, sub_self, norm_zero, le_refl]
  have hfilter : (range M).filter (fun i => M - R ≤ i) = Ico (M - R) M := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc
    _ = ‖∑ i ∈ range M,
        ((∑ e ∈ edges, if i + 1 + r e ≤ M then c e (t + i + 2) else 0) -
          ∑ e ∈ edges, c e (t + i + 2))‖ := by rw [sum_sub_distrib]; rfl
    _ ≤ ∑ i ∈ range M, ‖(∑ e ∈ edges,
        if i + 1 + r e ≤ M then c e (t + i + 2) else 0) -
          ∑ e ∈ edges, c e (t + i + 2)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range M, if M - R ≤ i then D else 0 := sum_le_sum (fun i _ => hterm i)
    _ = (M - (M - R) : ℕ) * D := by
      rw [← sum_filter, hfilter]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show M - (M - R) ≤ R by omega)) hD
lemma Qgm {E : Type*} (edges : Finset E)
    (c : E → ℕ → ℂ) (M N : ℕ) :
    (M : ℂ)⁻¹ * ∑ t ∈ range N, fullBlockSum edges c M t =
      QbD (fun n => ∑ e ∈ edges, c e n) N M := by
  unfold fullBlockSum QbD positivePrefix
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  rw [show t + i + 2 = t + 1 + (i + 1) by omega]
lemma Qfl {E : Type*} (edges : Finset E) (r : E → ℕ)
    (c : E → ℕ → ℂ) (M R N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (D : ℝ) (hD : 0 ≤ D) (hr : ∀ e ∈ edges, r e ≤ R)
    (hc : ∀ n, 0 < n → (∑ e ∈ edges, ‖c e n‖) ≤ D) :
    ‖((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) / (N : ℂ) -
        positivePrefix (fun n => ∑ e ∈ edges, c e n) N / (N : ℂ)‖ ≤
      (R : ℝ) / M * D + 2 * (M : ℝ) / N * D := by
  let F := fun n => ∑ e ∈ edges, c e n
  let T := QbD F N M
  have htranslate := Qg6 F N M hN hM D hD
    (fun n hn => (norm_sum_le _ _).trans (hc n hn))
  have hblock : ‖((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
      (N : ℂ) - T / (N : ℂ)‖ ≤ (R : ℝ) / M * D := by
    have heq : ((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
        (N : ℂ) - T / (N : ℂ) =
        ((∑ t ∈ range N, (edgeBlockSum edges r c M t - fullBlockSum edges c M t)) /
          (M : ℂ)) / (N : ℂ) := by
      dsimp [T, F]
      rw [← Qgm edges c M N, sum_sub_distrib]
      ring
    rw [heq, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hs : ‖∑ t ∈ range N, (edgeBlockSum edges r c M t - fullBlockSum edges c M t)‖ ≤
        (N : ℝ) * ((R : ℝ) * D) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _t ∈ range N, (R : ℝ) * D :=
          sum_le_sum (fun t _ => Qfj edges r c M R t D hD hr hc)
        _ = _ := by simp
    have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    calc
      _ ≤ ((N : ℝ) * ((R : ℝ) * D) / M) / N :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs hMr.le) hNr.le
      _ = _ := by field_simp
  calc
    _ ≤ ‖((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
        (N : ℂ) - T / (N : ℂ)‖ + ‖(T - positivePrefix F N) / (N : ℂ)‖ := by
      have heq : ((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
          (N : ℂ) - positivePrefix F N / (N : ℂ) =
          (((∑ t ∈ range N, edgeBlockSum edges r c M t) / (M : ℂ)) /
            (N : ℂ) - T / (N : ℂ)) + (T - positivePrefix F N) / (N : ℂ) := by ring
      rw [heq]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add hblock htranslate
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qen (M r : ℕ) (i : Fin M) (c : ℤ) (F : ℤ → ℂ) :
    (∑ j : Fin M, if (j.val : ℤ) + c = (i.val : ℤ) + c + r then F ((j.val : ℤ) + c) else 0) =
      if i.val + r < M then F ((i.val : ℤ) + c + r) else 0 := by
  by_cases hi : i.val + r < M
  · let j₀ : Fin M := ⟨i.val + r, hi⟩
    have he (j : Fin M) : (j.val : ℤ) + c = (i.val : ℤ) + c + r ↔ j = j₀ := by
      constructor
      · intro hj
        apply Fin.ext
        dsimp only [j₀]
        omega
      · rintro rfl
        dsimp only [j₀]
        push_cast
        ring
    simp only [he, sum_ite_eq', mem_univ, ite_true, hi]
    congr 1
    dsimp [j₀]
    ring
  · have he (j : Fin M) : (j.val : ℤ) + c ≠ (i.val : ℤ) + c + r := by
      intro hj
      have hjM := j.isLt
      omega
    simp [he, hi]
lemma Qeq (M r : ℕ) (c : ℤ) (F : ℤ → ℤ → ℂ)
    (hsupport : ∀ n m : ℤ, m ≠ n + r → F n m = 0) (i : Fin M) :
    (∑ j : Fin M, F ((i.val : ℤ) + c) ((j.val : ℤ) + c)) =
      if i.val + r < M then F ((i.val : ℤ) + c) ((i.val : ℤ) + c + r) else 0 := by
  have he (j : Fin M) : F ((i.val : ℤ) + c) ((j.val : ℤ) + c) =
      if (j.val : ℤ) + c = (i.val : ℤ) + c + r then
        F ((i.val : ℤ) + c) ((j.val : ℤ) + c) else 0 := by
    split_ifs with h
    · rfl
    · exact hsupport _ _ h
  calc
    _ = ∑ j : Fin M, if (j.val : ℤ) + c = (i.val : ℤ) + c + r then
        F ((i.val : ℤ) + c) ((j.val : ℤ) + c) else 0 := sum_congr rfl (fun j _ => he j)
    _ = _ := Qen M r i c (F ((i.val : ℤ) + c))
lemma QiD (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q : ℕ) (n m : ℤ) (hm : m ≠ n + (h * q * d : ℕ)) :
    QaD Q u eligible g center L K extra keep h d q n m = 0 := by
  unfold QaD
  split_ifs with he
  · exact (hm he.2.2.2.1).elim
  · rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QgR {V : Type*} [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → Prop)
    (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop) (h d : ℕ)
    (gate : V → V → Prop) (hgate : ∀ i j, gate i j ↔ gate j i)
    (hg : ∀ z, g z ≠ 0) :
    let v := WithLp.toLp 2 (fun i => QaM g keep (site i))
    inner ℂ v (matrixOperator
      (QaK site Q u eligible g center L K extra h d gate) v) =
      (2 * (L : ℂ)) * ∑ i, ∑ j, if gate i j then
        ∑ q ∈ Q, QaD Q u eligible g center L K extra keep h d q (site i) (site j)
      else 0 := by
  dsimp only
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 (fun i => QaM g keep (site i))
  have hv (i : V) : star (v i) = v i := QdB g keep (site i)
  have hterm (i j : V) :
      ((if gate i j then ∑ q ∈ Q,
        Qai Q u eligible g center L K extra h d q (site i) (site j)
        else 0) : ℝ) * v i * v j =
        (L : ℂ) * (if gate i j then ∑ q ∈ Q,
          QaD Q u eligible g center L K extra keep h d q (site i) (site j)
          else 0) := by
    by_cases hij : gate i j
    · simp only [if_pos hij, Complex.ofReal_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro q _
      have ht := QiE Q u eligible g center L K extra keep h d q
        (site i) (site j) hg
      rw [QdB] at ht
      calc
        _ = QaM g keep (site i) *
            (Qai Q u eligible g center L K extra h d q (site i) (site j) : ℂ) *
            QaM g keep (site j) := by dsimp [v]; ring
        _ = _ := ht
    · simp [hij]
  rw [QgQ site Q u eligible g center L K extra h d gate hgate v hv]
  simp_rw [hterm]
  simp only [← mul_sum, mul_assoc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qh0 {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (keep : ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hg : ∀ z, g z ≠ 0) :
    let v := WithLp.toLp 2 (fun i => QaM g keep (site i))
    inner ℂ v ((∑ d, Qax (fun j (p : P j) => p.val)
      (fun _ _ => 0) site Q u eligible g L K extra h gate d) v) =
      (2 * (L : ℂ)) * ∑ d : (j : Fin J) → P j, ∑ i, ∑ j,
        if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
          QaD Q u (eligible (∏ k, (d k).val)) g
            (centeredTuple (∏ k, (d k).val).primeFactors) L K
            (extra (∏ k, (d k).val)) keep h (∏ k, (d k).val) q (site i) (site j)
        else 0 := by
  dsimp only
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 (fun i => QaM g keep (site i))
  have hd (d : (j : Fin J) → P j) :
      inner ℂ v (Qax (fun j (p : P j) => p.val)
        (fun _ _ => 0) site Q u eligible g L K extra h gate d v) =
        (2 * (L : ℂ)) * ∑ i, ∑ j,
          if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
            QaD Q u (eligible (∏ k, (d k).val)) g
              (centeredTuple (∏ k, (d k).val).primeFactors) L K
              (extra (∏ k, (d k).val)) keep h (∏ k, (d k).val) q (site i) (site j)
          else 0 := by
    have hc : familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d =
        centeredTuple (∏ j, (d j).val).primeFactors := by
      funext n
      exact Qb1 _ (fun j p => hprime j _ p.property)
        d (Qbo d hdisjoint) n
    unfold Qax
    rw [hc]
    exact QgR site Q u _ g _ L K _ keep h _ _ (hgate _) hg
  change inner ℂ v ((∑ d, Qax (fun j (p : P j) => p.val)
    (fun _ _ => 0) site Q u eligible g L K extra h gate d) v) = _
  rw [_root_.sum_apply, inner_sum]
  simp_rw [hd]
  rw [mul_sum]
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
def Qc7 (s Q : ℕ) : Fin s × Fin Q ≃ Fin Q × Fin s :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm s Q)).trans finProdFinEquiv.symm)
def jitterCode {s Q : ℕ} (r : Fin s) (j : Fin Q) : Fin Q :=
  (Qc7 s Q (r, j)).1
lemma jitterCode_val {s Q : ℕ} (r : Fin s) (j : Fin Q) :
    (jitterCode r j).val = (j.val + Q * r.val) / s := rfl
def jitterDecode {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) : Fin s :=
  ⟨s * k.val / Q, (Nat.div_lt_iff_lt_mul hQ).mpr
    (Nat.mul_lt_mul_of_pos_left k.isLt hs)⟩
lemma Qgx {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q)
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
theorem Qgy {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (r : Fin s) :
    (∑ j : Fin Q, if jitterDecode hs hQ (jitterCode r j) ≠ r then (1 : ℝ) else 0) /
        (Q : ℝ) ≤ (s : ℝ) / Q := by
  let E : Finset (Fin Q) := Finset.univ.filter
    (fun j => jitterDecode hs hQ (jitterCode r j) ≠ r)
  have hsmall (j : E) : j.val.val < s := by
    have he := (Finset.mem_filter.mp j.property).2
    by_contra h
    exact he (Qgx hs hQ r j.val (Nat.le_of_not_gt h))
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
@[simp] lemma Qe6 {s B : ℕ} (hs : 0 < s) (r : Fin s) (j : Fin (2 ^ B)) :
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
lemma Qi5 {n m d : ℕ} (σ : Fin n → Bool → AC0Circuit m)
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
lemma Qdb {n : ℕ} (i : Fin n) (positive : Bool) (x : BooleanCube n) :
    (.literal i positive : AC0Circuit n).eval x = true ↔ x i = positive := by
  cases h : x i <;> cases positive <;> simp [eval, h]
lemma QcK {n B : ℕ} (v : Fin B → Fin n)
    (z : BooleanCube B) (x : BooleanCube n) :
    (assignmentTerm v z).eval x = true ↔ (fun i => x (v i)) = z := by
  change (decide (∀ i : Fin B, (.literal (v i) (z i) : AC0Circuit n).eval x = true) = true) ↔ _
  constructor
  · intro h
    funext i
    exact (Qdb (v i) (z i) x).mp ((of_decide_eq_true h) i)
  · intro h
    apply decide_eq_true
    intro i
    exact (Qdb (v i) (z i) x).mpr (congrFun h i)
@[simp] lemma Qf8 (n : ℕ) (x : BooleanCube n) :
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
    · have heq := (QcK v (binaryCellEquiv B k) x).mp hk
      rwa [heq]
    · simp only [Qf8, Bool.false_eq_true] at hk
  · intro hF
    refine ⟨(binaryCellEquiv B).symm (fun i => x (v i)), ?_⟩
    simp only [Equiv.apply_symm_apply, hF, ite_true]
    exact (QcK v _ x).mpr rfl
lemma Qef {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).depth = 1 := by simp [assignmentTerm, depth]
lemma Qeg {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).size = 1 + B := by simp [assignmentTerm, size]
lemma Qjf {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool) :
    (truthTable v F).depth ≤ 2 := by
  change 1 + (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 2
  have hs : (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    split_ifs <;> simp [Qef, falseCircuit, depth]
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
      split_ifs <;> simp [Qeg, falseCircuit, size]
    _ = 2 ^ B * (1 + B) := by simp
noncomputable def encodeInputs {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i positive => truthTable (v i)
    (fun z => if positive then F i z else !(F i z))) c
lemma Qfp {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) (x : BooleanCube m) :
    (encodeInputs v F c).eval x = c.eval (fun i => F i (fun j => x (v i j))) := by
  apply substitute_eval
  intro i positive y
  exact truthTable_eval _ _ y
lemma Qfo {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).depth ≤ c.depth + 2 :=
  Qi5 _ (fun _ _ => Qjf _ _) c
lemma Qfq {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  substitute_size _ (by omega) (fun _ _ => truthTable_size _ _) c
end TPC.AC0Circuit
end OAI
namespace OAI
namespace TPC
open Finset
def QcP {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
def Qc8 {ι : Type*} (s : ι → ℕ) (Q : ℕ) :
    ((∀ i, Fin (s i)) × (ι → Fin Q)) ≃ ((ι → Fin Q) × (∀ i, Fin (s i))) :=
  (QcP (fun i => Fin (s i)) (fun _ => Fin Q)).symm.trans
    ((Equiv.piCongrRight (fun i => Qc7 (s i) Q)).trans
      (QcP (fun _ => Fin Q) (fun i => Fin (s i))))
def jointJitterCode {ι : Type*} {s : ι → ℕ} {Q : ℕ}
    (r : ∀ i, Fin (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  fun i => jitterCode (r i) (j i)
lemma Qgz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) (Q : ℕ) (F : (ι → Fin Q) → ℝ) :
    (∑ r : ∀ i, Fin (s i), ∑ j : ι → Fin Q, F (jointJitterCode r j)) =
      (∏ i, s i : ℕ) * ∑ k : ι → Fin Q, F k := by
  rw [← Fintype.sum_prod_type']
  change (∑ x : (∀ i, Fin (s i)) × (ι → Fin Q),
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1) (Qc8 s Q x)) = _
  rw [(Qc8 s Q).sum_comp
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
lemma QgA {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    (∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
      QaX (@jointJitterCode ι s Q) r k) =
        1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hJ : (Fintype.card (ι → Fin Q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD : ((∏ i, s i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (∏ i, s i)
  unfold QaX
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [Qgz s Q (fun z => if z = k then (1 : ℝ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
noncomputable def crtJitterCode {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ}
    (r : ∀ i, ZMod (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  jointJitterCode (fun i => (ZMod.finEquiv (s i)).symm (r i)) j
lemma QeW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    kernelTransport (QaX (@crtJitterCode ι s _ Q)) (crtUniform s) k =
      1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let e : (∀ i, Fin (s i)) ≃ (∀ i, ZMod (s i)) :=
    Equiv.piCongrRight (fun i => (ZMod.finEquiv (s i)).toEquiv)
  calc
    _ = ∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
        QaX (@jointJitterCode ι s Q) r k := by
      unfold kernelTransport crtUniform
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      unfold QaX crtJitterCode
      simp [e]
    _ = _ := QgA s hQ k
noncomputable def jointBitEquiv (ι : Type*) (B : ℕ) :
    (ι → Fin (2 ^ B)) ≃ (ι → BooleanCube B) :=
  Equiv.piCongrRight (fun _ => binaryCellEquiv B)
noncomputable def crtJitterBits {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (r : ∀ i, ZMod (s i)) (j : ι → Fin (2 ^ B)) : ι → BooleanCube B :=
  jointBitEquiv ι B (crtJitterCode s r j)
lemma QeV {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ) (x : ι → BooleanCube B) :
    kernelTransport (QaX (crtJitterBits s B)) (crtUniform s) x =
      1 / (Fintype.card (ι → BooleanCube B) : ℝ) := by
  have heq (r : ∀ i, ZMod (s i)) :
      QaX (crtJitterBits s B) r x =
        QaX (@crtJitterCode ι s _ (2 ^ B)) r ((jointBitEquiv ι B).symm x) := by
    unfold QaX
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
  change kernelTransport (QaX (@crtJitterCode ι s _ (2 ^ B)))
    (crtUniform s) ((jointBitEquiv ι B).symm x) = _
  rw [QeW s (by positivity)]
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
lemma QiV {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → BooleanCube n) (x : BooleanCube n) : 0 ≤ sampleDensity sample x := by
  unfold sampleDensity
  positivity
lemma QcA {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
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
lemma QiU {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) : cubeAverage (sampleDensity sample) = 1 := by
  simpa using QcA sample (fun _ => 1)
lemma QiW {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → BooleanCube n) (S : Finset (Fin n)) :
    QaG (sampleDensity sample) S = uniformAverage (fun a => walsh S (sample a)) :=
  QcA sample (walsh S)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qew {n : ℕ} (hn : 0 < n) (t : ℕ) :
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
lemma QgK {n : ℕ} (hn : 0 < n)
    (f : BooleanCube n → ℝ) (t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ S ∈ lowWalshSets n t, |QaG f S| ≤ δ) :
    lowWalshMass f t ≤ δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t := by
  unfold lowWalshMass
  calc
    (∑ S ∈ lowWalshSets n t, |QaG f S|) ≤ ∑ _S ∈ lowWalshSets n t, δ :=
      Finset.sum_le_sum hf
    _ = δ * ((lowWalshSets n t).card : ℝ) := by simp [mul_comm]
    _ ≤ δ * (((t + 1) * n ^ t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Qew hn t) hδ
    _ = _ := by push_cast; ring
theorem Qaj.QeL (hBraverman : Qaj) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (c : AC0Circuit n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : BooleanCube n → ℝ) (δ a : ℝ),
          (∀ x, 0 ≤ f x) → cubeAverage f = 1 → 0 ≤ δ →
          (∀ S ∈ lowWalshSets n t, |QaG f S| ≤ δ) →
          δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤ a →
          |cubeAverage (fun x => f x * c.indicator x) - cubeAverage c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.Qgl
  refine ⟨K, C, hK, hC, ?_⟩
  intro n hn c hc ε hε hεmax t ht f δ a hf hmean hδ hcoeff ha
  have hmass := QgK hn f t δ hδ hcoeff
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  exact hbound n c hc ε hε hεmax t ht f a hf hmean ha0 (hmass.trans ha)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qgc {α β J : Type*} [Fintype β] [DecidableEq β]
    [Fintype J] (F : α → J → β) (u : β → ℝ) (x : α) :
    (∑ y, QaX F x y * u y) = uniformAverage (fun j => u (F x j)) := by
  unfold QaX uniformAverage
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp
lemma QgB {α β : Type*} [Fintype α] [Fintype β]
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
lemma QcQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (u : (ι → BooleanCube B) → ℝ) :
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : ι → Fin (2 ^ B) => u (crtJitterBits s B r j))) =
        uniformAverage u := by
  rw [← QcR s]
  simp_rw [← Qgc (crtJitterBits s B) u]
  rw [← QgB]
  simp_rw [QeV]
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring
def QaO (m B : ℕ) : (Fin m → BooleanCube B) ≃ BooleanCube (m * B) :=
  (Equiv.curry (Fin m) (Fin B) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
@[simp] lemma Qgf {m B : ℕ} (z : Fin m → BooleanCube B)
    (k : Fin (m * B)) : QaO m B z k = z k.divNat k.modNat := rfl
def bitSources {m B : ℕ} (S : Finset (Fin (m * B))) : Finset (Fin m) :=
  S.image (fun k => k.divNat)
lemma Qev {m B : ℕ} (S : Finset (Fin (m * B))) :
    (bitSources S).card ≤ S.card := Finset.card_image_le
lemma bitSource_mem {m B : ℕ} (S : Finset (Fin (m * B))) {k : Fin (m * B)} (hk : k ∈ S) :
    k.divNat ∈ bitSources S := Finset.mem_image_of_mem _ hk
def extendBitBlocks {m B : ℕ} (C : Finset (Fin m)) (z : C → BooleanCube B) : Fin m → BooleanCube B :=
  fun i => if h : i ∈ C then z ⟨i, h⟩ else fun _ => false
noncomputable def selectedWalsh {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : ℝ :=
  walsh S (QaO m B (extendBitBlocks (bitSources S) z))
lemma Qi0 {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : Fin m → BooleanCube B) :
    selectedWalsh S (fun i : bitSources S => z i) = walsh S (QaO m B z) := by
  unfold selectedWalsh walsh
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Qgf, extendBitBlocks, dif_pos (bitSource_mem S hk)]
lemma QdW {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : bitSources S → BooleanCube B) : |selectedWalsh S z| = 1 := abs_walsh _ _
noncomputable def Qb2 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a : ℕ) {N : ℕ} (x : Fin N × (Fin m → Fin (2 ^ B))) : BooleanCube (m * B) :=
  QaO m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2)
noncomputable def Qbl {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) : BooleanCube (m * B) → ℝ :=
  sampleDensity (@Qb2 m s _ B a N)
lemma Qgs {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (x : BooleanCube (m * B)) : 0 ≤ Qbl s B a N x :=
  QiV _ x
lemma Qgr {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (hN : 0 < N) : cubeAverage (Qbl s B a N) = 1 := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  exact QiU _
noncomputable def QbL {m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (S : Finset (Fin (m * B)))
    (r : ∀ i : bitSources S, ZMod (s i)) : ℝ :=
  uniformAverage (fun j : bitSources S → Fin (2 ^ B) =>
    selectedWalsh S (crtJitterBits (fun i : bitSources S => s i) B r j))
lemma QdX {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i : bitSources S, ZMod (s i)) :
    |QbL s S r| ≤ 1 := by
  apply QdY
  intro j
  exact (QdW _ _).le
lemma QeU {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (C : Finset (Fin m)) (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) :
    (fun i : C => crtJitterBits s B r j i) =
      crtJitterBits (fun i : C => s i) B (fun i : C => r i) (fun i : C => j i) := rfl
lemma QdG {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i, ZMod (s i)) :
    QbL s S (fun i : bitSources S => r i) =
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        walsh S (QaO m B (crtJitterBits s B r j))) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [QbL, ← QdM (fun _ : Fin m => Fin (2 ^ B)) (bitSources S)]
  apply congrArg uniformAverage
  funext j
  rw [← QeU, Qi0]
lemma QiZ {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (hS : S.Nonempty) : uniformAverage (QbL s S) = 0 := by
  rw [← QdM (fun i : Fin m => ZMod (s i)) (bitSources S)]
  simp_rw [QdG]
  rw [QcQ s B (fun z => walsh S (QaO m B z))]
  have heq := QbN (QaO m B) (walsh S)
  rw [heq]
  exact Qci hS
lemma Qgo {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) :
    QaG (Qbl s B a N) S =
      uniformAverage (fun j : Fin N =>
        QbL s S (fun i : bitSources S => (a + j.val : ZMod (s i)))) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [Qbl, QiW,
    QbE (fun (j : Fin N) (noise : Fin m → Fin (2 ^ B)) =>
      walsh S (Qb2 s B a (j, noise)))]
  apply congrArg uniformAverage
  funext j
  change uniformAverage (fun noise : Fin m → Fin (2 ^ B) =>
      walsh S (QaO m B
        (crtJitterBits s B (fun i => (a + j.val : ZMod (s i))) noise))) = _
  exact (QdG s S (fun i => (a + j.val : ZMod (s i)))).symm
theorem Qgp {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) (hS : S.Nonempty) :
    |QaG (Qbl s B a N) S| ≤
      (∏ i : bitSources S, s i : ℕ) / (N : ℝ) := by
  have hcopS : Pairwise (fun i j : bitSources S => (s i).Coprime (s j)) := by
    intro i j hij
    exact hcop (fun h => hij (Subtype.ext h))
  have h := Qe0 (fun i : bitSources S => s i) hcopS
    (a : ZMod (∏ i : bitSources S, s i)) N hN (QbL s S)
    (QdX s S)
  have hvec (j : Fin N) :
      ZMod.prodEquivPi (fun i : bitSources S => s i) hcopS
          ((a : ZMod (∏ i : bitSources S, s i)) + (j.val : ZMod (∏ i : bitSources S, s i))) =
        (fun i : bitSources S => (a + j.val : ZMod (s i))) := by
    funext i
    simp only [ZMod.prodEquivPi_apply, map_add, map_natCast]
  simp_rw [hvec, QiZ s S hS, sub_zero] at h
  rw [Qgo s a N hN S]
  exact h
lemma Qi1 {m B : ℕ} (s : Fin m → ℕ)
    (S : Finset (Fin (m * B))) (M : ℝ) (hM : 1 ≤ M)
    (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) (ht : S.card ≤ t) :
    ((∏ i : bitSources S, s i : ℕ) : ℝ) ≤ M ^ t := by
  calc
    ((∏ i : bitSources S, s i : ℕ) : ℝ) = ∏ i : bitSources S, (s i : ℝ) := by push_cast; rfl
    _ ≤ ∏ _i : bitSources S, M :=
      Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hs i)
    _ = M ^ (bitSources S).card := by simp
    _ ≤ M ^ t := pow_le_pow_right₀ hM ((Qev S).trans ht)
lemma Qgq {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (M : ℝ) (hM : 1 ≤ M) (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) :
    ∀ S ∈ lowWalshSets (m * B) t,
      |QaG (Qbl s B a N) S| ≤ M ^ t / (N : ℝ) := by
  intro S hS
  have hdata := (Finset.mem_filter.mp hS).2
  exact (Qgp s hcop a N hN S hdata.1).trans
    (div_le_div_of_nonneg_right (Qi1 s S M hM hs t hdata.2)
      (Nat.cast_nonneg N))
theorem Qaj.Qfw (hBraverman : Qaj) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (c : AC0Circuit (m * B)), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
              c.indicator (Qb2 s B a x)) - cubeAverage c.indicator| ≤
            3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.QeL
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := hbound (m * B) hn c hc ε hε hεmax t ht (Qbl s B a N)
    (M ^ t / (N : ℝ)) A (Qgs s B a N)
    (Qgr s B a N hN) (by positivity)
    (Qgq s hcop a N hN M hM hs t) hA
  simpa only [Qbl, QcA] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QdN {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i, f i x) = ∑ i, uniformAverage (f i) := by
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.sum_div]
lemma QcE {α : Type*} [Fintype α] (f g h : α → ℝ)
    (hfg : ∀ x, |f x - g x| ≤ h x) :
    |uniformAverage f - uniformAverage g| ≤ uniformAverage h := by
  unfold uniformAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => hfg x))
lemma Qjg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι)
    (f : β i → ℝ) :
    uniformAverage (fun x : ∀ j, β j => f (x i)) = uniformAverage f := by
  let e := Equiv.piSplitAt i β
  calc
    _ = uniformAverage (fun x : β i × (∀ j : {j // j ≠ i}, β j) => f x.1) :=
      QbN e (fun x => f x.1)
    _ = _ := by
      rw [QbE (fun (x : β i) (_y : ∀ j : {j // j ≠ i}, β j) => f x)]
      simp only [QbM]
noncomputable def decodedResidues {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (x : Fin m → BooleanCube B) : ∀ i, ZMod (s i) :=
  fun i => ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i)) (x i))
lemma Qe7 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) (i : Fin m) :
    decodedResidues s B (crtJitterBits s B r j) i =
      ZMod.finEquiv (s i) (jitterDecode (NeZero.pos (s i)) (by positivity)
        (jitterCode ((ZMod.finEquiv (s i)).symm (r i)) (j i))) := by
  change ZMod.finEquiv (s i) (decodeBits (NeZero.pos (s i))
    (jitterBits ((ZMod.finEquiv (s i)).symm (r i)) (j i))) = _
  rw [Qe6]
lemma Qe8 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (i : Fin m) :
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0) ≤
        (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  simp_rw [Qe7]
  rw [Qjg (fun _ : Fin m => Fin (2 ^ B)) i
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
    Qgy (NeZero.pos (s i)) (by positivity) ((ZMod.finEquiv (s i)).symm (r i))
noncomputable def eventIndicator {α : Type*} (E : α → Bool) (x : α) : ℝ := if E x then 1 else 0
lemma Qfx {m : ℕ} (s : Fin m → ℕ)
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
theorem Qe9 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : ∀ i, ZMod (s i)) :
    |eventIndicator E r - uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))| ≤
        ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := QcE
    (fun _j : Fin m → Fin (2 ^ B) => eventIndicator E r)
    (fun j => eventIndicator E (decodedResidues s B (crtJitterBits s B r j)))
    (fun j => ∑ i : Fin m,
      if decodedResidues s B (crtJitterBits s B r j) i ≠ r i then (1 : ℝ) else 0)
    (fun _ => Qfx s E r _)
  rw [QbM, QdN] at h
  exact h.trans (Finset.sum_le_sum (fun i _ => Qe8 s r i))
theorem QcV {α : Type*} [Fintype α] [Nonempty α]
    {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : α → ∀ i, ZMod (s i)) :
    |uniformAverage (fun x => eventIndicator E (r x)) -
      uniformAverage (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))| ≤
      ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  have h := QcE
    (fun x => eventIndicator E (r x))
    (fun x => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator E (decodedResidues s B (crtJitterBits s B (r x) j))))
    (fun _x : α => ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ))
    (fun x => Qe9 s E (r x))
  simpa only [QbM] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qjj {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAverage (fun x => c * f x) = c * uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring
theorem QiX {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c error : ι → ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error i) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ ∑ i, |c i| * error i := by
  simp_rw [QdN, Qjj]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i * uniformAverage (f i) - c i * uniformAverage (g i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |uniformAverage (f i) - uniformAverage (g i)| := by
      simp_rw [← mul_sub, abs_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
theorem QiY {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c : ι → ℝ) (error : ℝ)
    (h : ∀ i, |uniformAverage (f i) - uniformAverage (g i)| ≤ error) :
    |uniformAverage (fun x => ∑ i, c i * f i x) -
      uniformAverage (fun y => ∑ i, c i * g i y)| ≤ (∑ i, |c i|) * error := by
  simpa only [Finset.sum_mul] using QiX f g c (fun _ => error) h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def activeState {n : ℕ} (x : BooleanCube n) : Finset (Fin n) :=
  univ.filter (fun i => x i = true)
def QaJ (n M : ℕ) : Finset (Finset (Fin n)) :=
  univ.powerset.filter (fun S => S.card ≤ M)
lemma Qb5 {n M : ℕ} {S : Finset (Fin n)} :
    S ∈ QaJ n M ↔ S.card ≤ M := by
  simp only [QaJ, mem_filter, mem_powerset, subset_univ, true_and]
lemma Qet (n M : ℕ) :
    (QaJ n M).card ≤ (M + 1) * (n + 1) ^ M := by
  have he : QaJ n M =
      (range (M + 1)).biUnion (fun r => univ.powersetCard r) := by
    ext S
    simp only [Qb5, mem_biUnion, mem_range, mem_powersetCard,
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
def Qbp {n : ℕ} (S : Finset (Fin n)) : AC0Circuit n :=
  .andGate (fun i : Fin n => .literal i (decide (i ∈ S)))
lemma Qd0 {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    (Qbp S).eval x = true ↔ activeState x = S := by
  simp only [Qbp, AC0Circuit.eval, decide_eq_true_eq]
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
lemma QdZ {n : ℕ} (S : Finset (Fin n)) :
    (Qbp S).depth ≤ 1 := by
  simp [Qbp, AC0Circuit.depth]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qbx {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (n : ℤ) : Finset (Fin m) :=
  activeState (fun i => decide (((e i).val : ℤ) ∣ n))
lemma Qhb {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (Qbx Q e n).image (fun i => (e i).val) =
      Q.filter (fun p : ℕ => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨(e i).property, by simpa [Qbx, activeState] using hi⟩
  · intro hp
    obtain ⟨hpQ, hd⟩ := mem_filter.mp hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hpQ⟩
    apply mem_image.mpr
    refine ⟨i, ?_, congrArg Subtype.val hi⟩
    simp only [Qbx, activeState, mem_filter, mem_univ, true_and,
      decide_eq_true_eq]
    simpa only [hi] using hd
lemma Qha {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (Qbx Q e n).card = Qak Q n := by
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hh := congrArg Finset.card (Qhb Q e n)
  rw [card_image_of_injective _ hi] at hh
  exact hh
lemma Qhc {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (z : ∀ i, ZMod (e i).val) (n : ℤ)
    (hn : ∀ i, (n : ZMod (e i).val) = z i) :
    Qbx Q e n = activeState (fun i => decide (z i = 0)) := by
  ext i
  simp only [Qbx, activeState, mem_filter, mem_univ, true_and,
    decide_eq_true_eq]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hn i]
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qd8 (L : ℝ) (n M R : ℕ)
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
def Qa4 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : AC0Circuit m :=
  .andGate (fun r => .andGate (fun i => .literal (index r i) (decide (i ∈ S r))))
lemma Qce {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) (x : BooleanCube m) :
    (Qa4 index S).eval x = true ↔
      ∀ r, activeState (fun i => x (index r i)) = S r := by
  change (decide (∀ r, (Qbp (S r)).eval (fun i => x (index r i)) = true) = true) ↔ _
  simp only [decide_eq_true_eq, Qd0]
lemma Qd1 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : (Qa4 index S).depth ≤ 2 := by
  change 1 + (univ.sup fun r : Fin R => (Qbp (S r)).depth) ≤ 2
  have hh : (univ.sup fun r : Fin R => (Qbp (S r)).depth) ≤ 1 :=
    Finset.sup_le (fun r _ => QdZ (S r))
  omega
lemma Qd2 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) :
    (Qa4 index S).size = 1 + R * (1 + n) := by
  simp [Qa4, AC0Circuit.size]
theorem Qd5 {R n m : ℕ} (M : ℕ)
    (index : Fin R → Fin n → Fin m) (f : (Fin R → Finset (Fin n)) → ℝ)
    (x : BooleanCube m) :
    (if ∀ r, (activeState (fun i => x (index r i))).card ≤ M
      then f (fun r => activeState (fun i => x (index r i))) else 0) =
      ∑ b : Fin R → QaJ n M,
        f (fun r => (b r).val) *
          (Qa4 index (fun r => (b r).val)).indicator x := by
  by_cases hx : ∀ r, (activeState (fun i => x (index r i))).card ≤ M
  · let b₀ : Fin R → QaJ n M := fun r =>
      ⟨activeState (fun i => x (index r i)), Qb5.mpr (hx r)⟩
    rw [if_pos hx, sum_eq_single b₀]
    · have he : (Qa4 index (fun r => (b₀ r).val)).eval x = true :=
        (Qce index _ x).mpr (fun _ => rfl)
      simp only [AC0Circuit.indicator, he, ite_true, mul_one]
      rfl
    · intro b _ hb
      have he : (Qa4 index (fun r => (b r).val)).eval x ≠ true := by
        intro he
        have hs := (Qce index _ x).mp he
        apply hb
        funext r
        exact Subtype.ext (hs r).symm
      simp [AC0Circuit.indicator, he]
    · simp
  · rw [if_neg hx]
    symm
    apply sum_eq_zero
    intro b _
    have he : (Qa4 index (fun r => (b r).val)).eval x ≠ true := by
      intro he
      have hs := (Qce index _ x).mp he
      apply hx
      intro r
      rw [hs r]
      exact Qb5.mp (b r).property
    simp [AC0Circuit.indicator, he]
lemma Qd4 {R n M : ℕ}
    (f : (Fin R → Finset (Fin n)) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ b : Fin R → QaJ n M, |f (fun r => (b r).val)| ≤ C) :
    (∑ b : Fin R → QaJ n M, |f (fun r => (b r).val)|) ≤
      (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R * C := by
  calc
    _ ≤ ∑ _b : Fin R → QaJ n M, C := sum_le_sum (fun b _ => hf b)
    _ = ((QaJ n M).card : ℝ) ^ R * C := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Qet n M) R) hC
lemma Qd6 {R n m : ℕ} (L : ℝ)
    (index : Fin R → Fin n → Fin m) (S : Fin R → Finset (Fin n))
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L) :
    ((Qa4 index S).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [Qd2]
  push_cast
  have hE : (9 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hEL : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hE1 : (1 : ℝ) ≤ Real.exp L := by linarith
  have hprod := mul_le_mul hR (show (1 : ℝ) + n ≤ 2 * Real.exp L by linarith)
    (show (0 : ℝ) ≤ 1 + n by positivity) (show 0 ≤ 4 * L by linarith)
  have h2 : Real.exp (2 * L) = Real.exp L * Real.exp L := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
  have h3 : Real.exp (3 * L) = Real.exp L * Real.exp (2 * L) := by
    rw [show 3 * L = L + 2 * L by ring, Real.exp_add]
  have h26 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by norm_num)
  calc
    _ ≤ 9 * Real.exp (2 * L) := by rw [h2]; nlinarith
    _ ≤ Real.exp (3 * L) := by rw [h3]; exact mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
lemma Qd3 {R n M : ℕ} (L : ℝ)
    (f : (Fin R → Finset (Fin n)) → ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L)
    (hf : ∀ b : Fin R → QaJ n M,
      |f (fun r => (b r).val)| ≤ Real.exp (L ^ 4)) :
    (∑ b : Fin R → QaJ n M, |f (fun r => (b r).val)|) ≤
      Real.exp (L ^ 5) := by
  apply (Qd4 f (Real.exp (L ^ 4)) (Real.exp_pos _).le hf).trans
  calc
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right (Qd8 L n M R hL hn hM hR) (Real.exp_pos _).le
    _ = Real.exp (2 * L ^ 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith)
        (pow_nonneg (show 0 ≤ L by linarith) 4)
      calc
        2 * L ^ 4 ≤ L * L ^ 4 := ht
        _ = L ^ 5 := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))
def Qbm {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (r : ∀ j, ZMod (s j)) : BooleanCube n :=
  fun i => test i (r (coord i))
def QaA {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (r : ∀ j, ZMod (s j)) : Bool := c.eval (Qbm s coord test r)
noncomputable def QaC {n m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (B : ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) : AC0Circuit (m * B) :=
  AC0Circuit.encodeInputs (fun i j => finProdFinEquiv (coord i, j))
    (fun i z => test i (ZMod.finEquiv (s (coord i))
      (decodeBits (NeZero.pos (s (coord i))) z))) c
lemma Qgg {m B : ℕ} (z : Fin m → BooleanCube B) (i : Fin m) :
    (fun j => QaO m B z (finProdFinEquiv (i, j))) = z i := by
  funext j
  exact congrArg (fun p : Fin m × Fin B => z p.1 p.2)
    (finProdFinEquiv.symm_apply_apply (i, j))
lemma Qfs {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (QaC s B coord test c).eval (QaO m B z) =
      QaA s coord test c (decodedResidues s B z) := by
  unfold QaC
  rw [AC0Circuit.Qfp]
  simp only [Qgg]
  rfl
lemma QcZ {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n)
    (z : Fin m → BooleanCube B) :
    (QaC s B coord test c).indicator (QaO m B z) =
      eventIndicator (QaA s coord test c) (decodedResidues s B z) := by
  simp only [AC0Circuit.indicator, eventIndicator, Qfs]
lemma Qfr {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (QaC s B coord test c).depth ≤ c.depth + 2 :=
  AC0Circuit.Qfo _ _ c
lemma Qfu {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    (QaC s B coord test c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  AC0Circuit.Qfq _ _ c
lemma Qft {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) (a N : ℕ) :
    uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
      (QaC s B coord test c).indicator (Qb2 s B a x)) =
    uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (QaA s coord test c)
        (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))) := by
  change uniformAverage (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
    (QaC s B coord test c).indicator
      (QaO m B (crtJitterBits s B (fun i => (a + x.1.val : ZMod (s i))) x.2))) = _
  simp_rw [QcZ]
  exact QbE (fun (x : Fin N) (j : Fin m → Fin (2 ^ B)) =>
    eventIndicator (QaA s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j)))
lemma Qfv {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n) :
    cubeAverage (QaC s B coord test c).indicator =
    uniformAverage (fun r : ∀ i, ZMod (s i) =>
      uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
        eventIndicator (QaA s coord test c)
          (decodedResidues s B (crtJitterBits s B r j)))) := by
  calc
    _ = uniformAverage (fun z : Fin m → BooleanCube B =>
        (QaC s B coord test c).indicator (QaO m B z)) :=
      (QbN (QaO m B)
        (QaC s B coord test c).indicator).symm
    _ = uniformAverage (fun r : ∀ i, ZMod (s i) =>
        uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
          (QaC s B coord test c).indicator
            (QaO m B (crtJitterBits s B r j)))) :=
      (QcQ s B _).symm
    _ = _ := by simp_rw [QcZ]
theorem Qaj.Qge (hBraverman : Qaj) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : AC0Circuit n), c.depth ≤ 20 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log
          (((QaC s B coord test c).size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |uniformAverage (fun x : Fin N =>
              eventIndicator (QaA s coord test c)
                (fun i => (a + x.val : ZMod (s i)))) -
            uniformAverage (eventIndicator (QaA s coord test c))| ≤
              2 * (∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ)) + 3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBraverman.Qfw
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop n coord test c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdepth : (QaC s B coord test c).depth ≤ 22 :=
    (Qfr (B := B) s coord test c).trans (by omega)
  have hmiddle := hcompare m B hn s hcop (QaC s B coord test c)
    hdepth ε hε hεmax t ht a N hN M A hM hs hA
  rw [Qft, Qfv] at hmiddle
  have hleft := QcV (B := B) s (QaA s coord test c)
    (fun x : Fin N => fun i => (a + x.val : ZMod (s i)))
  have hright := QcV (B := B) s (QaA s coord test c)
    (fun r : ∀ i, ZMod (s i) => r)
  let I := uniformAverage (fun x : Fin N =>
    eventIndicator (QaA s coord test c) (fun i => (a + x.val : ZMod (s i))))
  let J := uniformAverage (fun x : Fin N => uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
    eventIndicator (QaA s coord test c)
      (decodedResidues s B (crtJitterBits s B (fun i => (a + x.val : ZMod (s i))) j))))
  let U := uniformAverage (fun r : ∀ i, ZMod (s i) =>
    uniformAverage (fun j : Fin m → Fin (2 ^ B) =>
      eventIndicator (QaA s coord test c)
        (decodedResidues s B (crtJitterBits s B r j))))
  let V := uniformAverage (eventIndicator (QaA s coord test c))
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
lemma QbS (p q : ℕ) (hpq : p < q) (c : ℝ) :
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
lemma QfM :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ →
      ∀ S : ℝ, S ≤ Real.exp (L ^ 6) →
      (1 + (2 : ℝ) ^ B * (1 + B)) * S ≤ Real.exp (L ^ 17) := by
  filter_upwards [eventually_ge_atTop 1,
    QbS 15 17 (by norm_num) 7] with L hL hpow B hB S hS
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
lemma QfH :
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
lemma QfI (K C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ S : ℝ, 1 ≤ S → S ≤ Real.exp (L ^ 17) →
      (K : ℝ) * (Real.log (S / Real.exp (-(L ^ 11)))) ^ C ≤
        (⌈L ^ (17 * C + 1)⌉₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    QbS (17 * C) (17 * C + 1) (by omega) ((K : ℝ) * 2 ^ C)]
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
lemma QfN (T A : ℕ) (hT : 10 ≤ T) (hA : T + 1 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ t n N : ℕ, t = ⌈L ^ T⌉₊ →
      (n : ℝ) ≤ Real.exp (2 * L) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ((Real.exp L) ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤
        Real.exp (-(L ^ 11)) := by
  filter_upwards [eventually_ge_atTop 1,
    QbS (T + 1) A hA 20] with L hL hpower t n N ht hn hN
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
lemma Qf3 :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ → ∀ D : ℝ,
      D ≤ Real.exp (3 * L) →
      2 * D / (2 : ℝ) ^ B + 3 * Real.exp (-(L ^ 11)) / 2 +
        Real.exp (-(L ^ 11)) ≤ Real.exp (-(L ^ 10)) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 4,
    QbS 11 15 (by norm_num) (6 / Real.log (2 : ℝ))]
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
lemma Qf0 (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 5) * Real.exp (-(L ^ 10)) ≤ Real.exp (-(L ^ 9)) := by
  filter_upwards [eventually_ge_atTop 1,
    QbS 9 10 (by norm_num) (C + 1)] with L hL hpower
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
theorem Qaj.QfX (hBr : Qaj) :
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
          eventIndicator (QaA s coord test c)
            (fun i => (a + x.val : ZMod (s i)))) -
        uniformAverage (eventIndicator (QaA s coord test c))| ≤
          Real.exp (-(L ^ 10)) := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBr.Qge
  let T := 17 * C + 1
  let A := T + 1002
  refine ⟨A, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), QfM,
    QfH, QfI K C,
    QfN T A (by omega) (by omega),
    Qf3] with L hL hsize hbits hbr hfourier herr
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
  have hBsize0 : ((QaC s B coord test c).size : ℝ) ≤
      (1 + (2 : ℝ) ^ B * (1 + B)) * c.size := by
    exact_mod_cast Qfu (B := B) s coord test c
  have hBsize : ((QaC s B coord test c).size : ℝ) ≤ Real.exp (L ^ 17) :=
    hBsize0.trans (hsize B rfl c.size hcsize)
  have hBsizeone : (1 : ℝ) ≤ (QaC s B coord test c).size := by
    exact_mod_cast (QaC s B coord test c).size_pos
  have ht := hbr (QaC s B coord test c).size hBsizeone hBsize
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
theorem Qaj.Qf1
    (hBr : Qaj) (C : ℝ) (hC : 0 ≤ C) :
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
          eventIndicator (QaA s coord test (c i))
            (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage (fun r => ∑ i, coeff i *
          eventIndicator (QaA s coord test (c i)) r)| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hevent⟩ := hBr.QfX
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent, Qf0 C hC] with L hevent herror
  intro m s _ hm hmexp hcop hs ι _ n coord test c coeff hc hsize hcoeff a N hN
  have hb := QiY
    (fun i (x : Fin N) => eventIndicator (QaA s coord test (c i))
      (fun j => (a + x.val : ZMod (s j))))
    (fun i r => eventIndicator (QaA s coord test (c i)) r)
    coeff (Real.exp (-(L ^ 10)))
    (fun i => hevent m s hm hmexp hcop hs n coord test (c i) (hc i) (hsize i) a N hN)
  exact hb.trans ((mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans herror)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem Qaj.Qfy (hBr : Qaj) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (R n Ninput M : ℕ), (n : ℝ) ≤ Real.exp L →
      (M : ℝ) ≤ 400 * Real.log L → (R : ℝ) ≤ 4 * L →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (index : Fin R → Fin n → Fin Ninput)
        (f : (Fin R → Finset (Fin n)) → ℝ),
      (∀ b : Fin R → QaJ n M,
        |f (fun r => (b r).val)| ≤ Real.exp (L ^ 4)) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := Qbm s coord test z
        if ∀ r, (activeState (fun i => bits (index r i))).card ≤ M
        then f (fun r => activeState (fun i => bits (index r i))) else 0
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hscalar⟩ := hBr.Qf1 1 (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hcop hs R n Ninput M hn hM hR coord test index f hf a N hN
  let c := fun b : Fin R → QaJ n M =>
    Qa4 index (fun r => (b r).val)
  let coeff := fun b : Fin R → QaJ n M => f (fun r => (b r).val)
  have hb := hscalar m s hm hmexp hcop hs _ Ninput coord test c coeff
    (fun b => (Qd1 index _).trans (by norm_num))
    (fun b => Qd6 L index _ (by linarith) hn hR)
    (by simpa only [one_mul] using Qd3 L f hL hn hM hR hf)
    a N hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if ∀ r, (activeState (fun i => Qbm s coord test z (index r i))).card ≤ M
        then f (fun r => activeState (fun i => Qbm s coord test z (index r i))) else 0) =
        ∑ b : Fin R → QaJ n M, coeff b *
          eventIndicator (QaA s coord test (c b)) z :=
    Qd5 M index f (Qbm s coord test z)
  dsimp only
  simpa only [← hexpand] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qjl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] (f : (i : ι) → β i → ℝ) :
    uniformAverage (fun x : ∀ i, β i => ∏ i, f i (x i)) =
      ∏ i, uniformAverage (f i) := by
  simp only [uniformAverage, Fintype.card_pi, Nat.cast_prod]
  rw [← Fintype.prod_sum, prod_div_distrib]
lemma Qjk (p : ℕ) [NeZero p] (site : ℤ) :
    uniformAverage (fun z : ZMod p => if z + (site : ZMod p) = 0 then (5 : ℝ) else 1) =
      1 + 4 / (p : ℝ) := by
  have he (z : ZMod p) : z + (site : ZMod p) = 0 ↔ z = -(site : ZMod p) := by
    constructor <;> intro h <;> linear_combination h
  have hf (z : ZMod p) :
      (if z = -(site : ZMod p) then (5 : ℝ) else 1) =
        1 + if z = -(site : ZMod p) then (4 : ℝ) else 0 := by
    split_ifs <;> norm_num
  simp only [he, hf, uniformAverage, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ite_true, ZMod.card]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
noncomputable def Qa9 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (M : ℕ) (site : ℤ) (z : ∀ i, ZMod (s i)) : ℝ :=
  let S := activeState (fun i => decide (z i + (site : ZMod (s i)) = 0))
  if S.card ≤ M then (5 : ℝ) ^ S.card else 0
lemma Qd7 {m : ℕ} (x : BooleanCube m) :
    (5 : ℝ) ^ (activeState x).card = ∏ i, if x i then (5 : ℝ) else 1 := by
  rw [← prod_const]
  simp only [activeState, prod_filter]
lemma QhR {m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (M : ℕ) (site : ℤ) :
    uniformAverage (Qa9 s M site) ≤
      ∏ i, (1 + 4 / (s i : ℝ)) := by
  calc
    _ ≤ uniformAverage (fun z : ∀ i, ZMod (s i) =>
        (5 : ℝ) ^ (activeState (fun i => decide (z i + (site : ZMod (s i)) = 0))).card) := by
      unfold uniformAverage
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro z _
      dsimp only [Qa9]
      split_ifs
      · exact le_rfl
      · positivity
    _ = uniformAverage (fun z : ∀ i, ZMod (s i) =>
        ∏ i, if z i + (site : ZMod (s i)) = 0 then (5 : ℝ) else 1) := by
      simp only [Qd7, decide_eq_true_eq]
    _ = _ := by
      rw [Qjl
        (fun i (z : ZMod (s i)) => if z + (site : ZMod (s i)) = 0 then (5 : ℝ) else 1)]
      simp only [Qjk]
lemma Qhx (L : ℝ) (r : ℕ)
    (hL : 4800 ≤ L) (hr : (r : ℝ) ≤ 400 * Real.log L) :
    (5 : ℝ) ^ r ≤ Real.exp (L ^ 4) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : 2000 * L ≤ L ^ 4 := by
    have h1 := mul_nonneg hL0 (show 0 ≤ L - 2000 by linarith)
    have h2 := mul_nonneg (sq_nonneg L) (show 0 ≤ L ^ 2 - 1 by nlinarith)
    nlinarith
  calc
    _ ≤ (Real.exp 5) ^ r := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (5 : ℝ)]) r
    _ = Real.exp (r * 5) := by rw [Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
theorem Qaj.QfS (hBr : Qaj) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => Qa9 s
        ⌊400 * Real.log L⌋₊ site (fun i => (a + x.val : ZMod (s i)))) ≤
          (∏ i, (1 + 4 / (s i : ℝ))) + Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := hBr.Qfy
  refine ⟨A, hA, ?_⟩
  filter_upwards [hcompare, eventually_ge_atTop (4800 : ℝ)] with L hcompare hL
  intro m s _ hm hmL hcop hs site a N hN
  let M : ℕ := ⌊400 * Real.log L⌋₊
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hM : (M : ℝ) ≤ 400 * Real.log L := Nat.floor_le hlog
  let f : (Fin 1 → Finset (Fin m)) → ℝ := fun S => (5 : ℝ) ^ (S 0).card
  have hf : ∀ b : Fin 1 → QaJ m M,
      |f (fun r => (b r).val)| ≤ Real.exp (L ^ 4) := by
    intro b
    dsimp [f]
    rw [abs_of_nonneg (pow_nonneg (by norm_num) _)]
    apply Qhx L _ hL
    exact (Nat.cast_le.mpr (Qb5.mp (b 0).property)).trans hM
  have hc := hcompare m s hm (by linarith) hcop hs 1 m m M hmL hM
    (by norm_num; linarith)
    (fun i => i) (fun i z => decide (z + (site : ZMod (s i)) = 0))
    (fun _ i => i) f hf a N hN
  have he (z : ∀ i, ZMod (s i)) :
      (if ∀ r : Fin 1,
        (activeState (fun i => Qbm s (fun i => i)
          (fun i z => decide (z + (site : ZMod (s i)) = 0)) z i)).card ≤ M
        then f (fun _ => activeState (fun i => Qbm s (fun i => i)
          (fun i z => decide (z + (site : ZMod (s i)) = 0)) z i)) else 0) =
      Qa9 s M site z := by
    simp only [Qbm, f, Qa9, forall_const]
  dsimp only at hc
  simp only [he] at hc
  have hb := QhR s M site
  linarith [(le_abs_self
    (uniformAverage (fun x : Fin N => Qa9 s M site
      (fun i => (a + x.val : ZMod (s i)))) -
        uniformAverage (Qa9 s M site))).trans hc]
lemma QhQ {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    [∀ i, NeZero (e i).val] (M : ℕ) (site n : ℤ) :
    Qa9 (fun i => (e i).val) M site
      (fun i => (n : ZMod (e i).val)) =
      if Qak Q (n + site) ≤ M then Qbc Q (n + site) else 0 := by
  have hs : activeState (fun i => decide ((n : ZMod (e i).val) +
      (site : ZMod (e i).val) = 0)) = Qbx Q e (n + site) := by
    apply (Qhc Q e _ (n + site) _).symm
    intro i
    exact Int.cast_add n site
  simp only [Qa9, hs, Qha, Qbc]
lemma QhP (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (L : ℝ) (hupper : ∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) :
    (Q.card : ℝ) ≤ Real.exp L := by
  have hs : Q ⊆ Icc 1 ⌊Real.exp L⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(hQ p hp).one_lt.le,
      (Nat.le_floor_iff (Real.exp_pos L).le).mpr (hupper p hp)⟩
  have hc : Q.card ≤ ⌊Real.exp L⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hs
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos L).le)
lemma Qdo (Q : Finset ℕ) : 1 ≤ Qad Q := by
  calc
    1 = ∏ _p : Q, (1 : ℝ) := by simp
    _ ≤ Qad Q := by
      apply Finset.prod_le_prod
      · intro p _
        exact zero_le_one
      · intro p _
        exact le_add_of_nonneg_right (by positivity)
theorem Qaj.QfC (hBr : Qaj) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let T := uniformAverage (fun x : Fin N =>
        (Qaf Q (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
          if Qag Q L (((a + x.val : ℕ) : ℤ) + site) then 1 else 0)
      T ≤ Qad Q + Real.exp (-(L ^ 9)) ∧
        T ≤ 2 * Qad Q := by
  obtain ⟨A, hA, hb⟩ := hBr.QfS
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro Q hQ hupper site a N hN
  have hL0 : 0 ≤ L := by linarith
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hmain : uniformAverage (fun x : Fin N =>
      (Qaf Q (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
        if Qag Q L (((a + x.val : ℕ) : ℤ) + site) then 1 else 0) ≤
      Qad Q + Real.exp (-(L ^ 9)) := by
    by_cases hne : Q.Nonempty
    · let m := Fintype.card Q
      let e : Fin m ≃ Q := (Fintype.equivFin Q).symm
      let s := fun i : Fin m => (e i).val
      let (i : Fin m) : NeZero (s i) := ⟨(hQ _ (e i).property).ne_zero⟩
      have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨hne.choose, hne.choose_spec⟩⟩
      have hmL : (m : ℝ) ≤ Real.exp L := by
        simpa only [m, Fintype.card_coe] using QhP Q hQ L hupper
      have hcop : Pairwise (fun i j => (s i).Coprime (s j)) := by
        intro i j hij
        apply (Nat.coprime_primes (hQ _ (e i).property) (hQ _ (e j).property)).mpr
        intro he
        exact hij (e.injective (Subtype.ext he))
      have hs (i : Fin m) : (s i : ℝ) ≤ Real.exp L := hupper _ (e i).property
      have hh := hb m s hm hmL hcop hs site a N hN
      have heval (x : Fin N) : Qa9 s ⌊400 * Real.log L⌋₊ site
          (fun i => (a + x.val : ZMod (s i))) =
          (Qaf Q (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
            if Qag Q L (((a + x.val : ℕ) : ℤ) + site) then 1 else 0 := by
        have hx := QhQ Q e ⌊400 * Real.log L⌋₊ site
          ((a + x.val : ℕ) : ℤ)
        simp only [Nat.cast_add, Int.cast_add, Int.cast_natCast] at hx
        rw [hx]
        simp only [Nat.le_floor_iff hlog, Qcg,
          Qag, Nat.cast_add]
        split_ifs <;> simp
      have hnorm : (∏ i, (1 + 4 / (s i : ℝ))) = Qad Q :=
        e.prod_comp (fun p : Q => 1 + 4 / (p.val : ℝ))
      simpa only [heval, hnorm] using hh
    · have hQempty : Q = ∅ := not_nonempty_iff_eq_empty.mp hne
      subst Q
      have hNpos : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
      let : NeZero N := ⟨by omega⟩
      have hf (x : Fin N) :
          (Qaf ∅ (((a + x.val : ℕ) : ℤ) + site)) ^ 2 *
            (if Qag ∅ L (((a + x.val : ℕ) : ℤ) + site)
              then (1 : ℝ) else 0) = 1 := by
        simp only [Qcg, Qbc, Qak,
          filter_empty, card_empty, pow_zero, Qag, Nat.cast_zero,
          hlog, ite_true, mul_one]
      simp only [hf, QbM]
      have hnorm : Qad ∅ = 1 := by simp [Qad]
      rw [hnorm]
      linarith [Real.exp_pos (-(L ^ 9))]
  dsimp only
  refine ⟨hmain, ?_⟩
  have he : Real.exp (-(L ^ 9)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg hL0 _))
  have hS := Qdo Q
  linarith
theorem Qaj.QfD
    (hBr : Qaj) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ {ι : Type*} [DecidableEq ι] (offsets : Finset ι) (site : ι → ℤ)
        (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      (∑ i ∈ offsets, uniformAverage (fun x : Fin N =>
        (Qaf Q (((a + x.val : ℕ) : ℤ) + site i)) ^ 2 *
          if Qag Q L (((a + x.val : ℕ) : ℤ) + site i)
            then 1 else 0)) ≤
        2 * (offsets.card : ℝ) * Qad Q := by
  obtain ⟨A, hA, hb⟩ := hBr.QfC
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro Q hQ hupper ι _ offsets site a N hN
  calc
    _ ≤ ∑ _i ∈ offsets, 2 * Qad Q := by
      apply sum_le_sum
      intro i _
      exact (hb Q hQ hupper (site i) a N hN).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qjm (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (a l N : ℕ) (hl : 0 < l) :
    uniformAverage (fun x : Fin N => f (a + l * x.val)) ≤
      (l : ℝ) * uniformAverage (fun y : Fin (l * N) => f (a + y.val)) := by
  by_cases hN : N = 0
  · subst N
    simp [uniformAverage]
  let g : Fin N → Fin (l * N) := fun x => ⟨l * x.val, Nat.mul_lt_mul_of_pos_left x.isLt hl⟩
  have hg : Function.Injective g := by
    intro x y he
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hl (congrArg Fin.val he)
  have hsum : (∑ x : Fin N, f (a + l * x.val)) ≤
      ∑ y : Fin (l * N), f (a + y.val) := by
    calc
      _ = ∑ y ∈ univ.image g, f (a + y.val) := by
        rw [sum_image]
        exact fun x _ y _ hxy => hg hxy
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf _)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  simp only [uniformAverage, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ (∑ y : Fin (l * N), f (a + y.val)) / N := div_le_div_of_nonneg_right hsum hNr.le
    _ = _ := by field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qg5 {V : Type*} [Fintype V]
    (T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (v : EuclideanSpace ℂ V) :
    ‖inner ℂ v (T v)‖ ≤ ‖T‖ * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring
theorem FiniteLaw.Qeh {Ω V : Type*} [Fintype Ω] [Fintype V]
    (μ : FiniteLaw Ω) (T : Ω → EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (v : Ω → EuclideanSpace ℂ V) (B D Z δ : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hv : μ.average (fun x => ‖v x‖ ^ 2) ≤ Z)
    (hbad : μ.probability (fun x => B < ‖T x‖) ≤ δ)
    (hbound : ∀ x, B < ‖T x‖ → ‖inner ℂ (v x) (T x (v x))‖ ≤ D) :
    μ.average (fun x => ‖inner ℂ (v x) (T x (v x))‖) ≤ B * Z + D * δ := by
  have hp (x : Ω) : ‖inner ℂ (v x) (T x (v x))‖ ≤
      B * ‖v x‖ ^ 2 + D * (if B < ‖T x‖ then 1 else 0) := by
    by_cases hx : B < ‖T x‖
    · rw [if_pos hx, mul_one]
      exact (hbound x hx).trans (le_add_of_nonneg_left (mul_nonneg hB (sq_nonneg _)))
    · rw [if_neg hx, mul_zero, add_zero]
      exact (Qg5 (T x) (v x)).trans
        (mul_le_mul_of_nonneg_right (le_of_not_gt hx) (sq_nonneg _))
  calc
    _ ≤ μ.average (fun x => B * ‖v x‖ ^ 2 + D * (if B < ‖T x‖ then 1 else 0)) :=
      μ.average_mono hp
    _ = B * μ.average (fun x => ‖v x‖ ^ 2) +
        D * μ.probability (fun x => B < ‖T x‖) := by
      simp only [FiniteLaw.average, FiniteLaw.probability, mul_add, sum_add_distrib]
      congr 1 <;> rw [mul_sum] <;> apply sum_congr rfl <;> intro x _ <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hv hB)
      (mul_le_mul_of_nonneg_left hbad hD)
noncomputable def Qav {V : Type*} (Q : Finset ℕ) (L : ℝ)
    (site : V → ℤ) (f : ℤ → ℂ) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 (fun i => if Qag Q L (site i) then
    (Qaf Q (site i) : ℂ) * f (site i) else 0)
lemma Qhr {V : Type*} [Fintype V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖Qav Q L site f‖ ^ 2 ≤
      ∑ i, (Qaf Q (site i)) ^ 2 *
        (if Qag Q L (site i) then 1 else 0) := by
  rw [EuclideanSpace.norm_sq_eq]
  apply sum_le_sum
  intro i _
  by_cases hi : Qag Q L (site i)
  · simp only [Qav, WithLp.ofLp_toLp, if_pos hi, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Qa5 Q _), mul_one]
    apply pow_le_pow_left₀
      (mul_nonneg (Qa5 Q (site i)).le (norm_nonneg _)) _ 2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hf (site i)) (Qa5 Q (site i)).le
  · simp [Qav, hi]
theorem Qaj.QfQ
    (hBr : Qaj) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ {V : Type*} [Fintype V] (site : V → ℤ) (f : ℤ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => ‖Qav Q L
        (fun i => ((a + x.val : ℕ) : ℤ) + site i) f‖ ^ 2) ≤
        2 * Fintype.card V * Qad Q := by
  obtain ⟨A, hA, hb⟩ := hBr.QfD
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro Q hQ hupper V _ site f hf a N hN
  classical
  calc
    _ ≤ uniformAverage (fun x : Fin N => ∑ i : V,
        (Qaf Q (((a + x.val : ℕ) : ℤ) + site i)) ^ 2 *
          if Qag Q L (((a + x.val : ℕ) : ℤ) + site i) then 1 else 0) := by
      unfold uniformAverage
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun x _ => Qhr Q L _ f hf)
    _ = ∑ i : V, uniformAverage (fun x : Fin N =>
        (Qaf Q (((a + x.val : ℕ) : ℤ) + site i)) ^ 2 *
          if Qag Q L (((a + x.val : ℕ) : ℤ) + site i) then 1 else 0) := by
      unfold uniformAverage
      rw [sum_comm, sum_div]
    _ ≤ _ := by simpa only [card_univ] using hb Q hQ hupper univ site a N hN
theorem Qaj.QfR
    (hBr : Qaj) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp L) →
      ∀ {V : Type*} [Fintype V] (site : V → ℤ) (f : ℤ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ a l N : ℕ, 0 < l → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => ‖Qav Q L
        (fun i => ((a + l * x.val : ℕ) : ℤ) + site i) f‖ ^ 2) ≤
        (l : ℝ) * (2 * Fintype.card V * Qad Q) := by
  obtain ⟨A, hA, hb⟩ := hBr.QfQ
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro Q hQ hupper V _ site f hf a l N hl hN
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl : Real.exp (L ^ A / 2) ≤ (l * N : ℕ) := by
    rw [Nat.cast_mul]
    exact hN.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hp := Qjm
    (fun n => ‖Qav Q L (fun i => (n : ℤ) + site i) f‖ ^ 2)
    (fun n => sq_nonneg _) a l N hl
  exact hp.trans (mul_le_mul_of_nonneg_left
    (hb Q hQ hupper site f hf a (l * N) hNl) (Nat.cast_nonneg _))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qhq {V : Type*} (Q : Finset ℕ) (L : ℝ)
    (site : V → ℤ) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (i : V) :
    ‖Qav Q L site f i‖ ≤ Qaf Q (site i) := by
  by_cases hi : Qag Q L (site i)
  · simp only [Qav, WithLp.ofLp_toLp, if_pos hi, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Qa5 Q _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf (site i))
      (Qa5 Q _).le
  · simpa [Qav, hi] using (Qa5 Q (site i)).le
lemma Qh9 {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (f : ℤ → ℂ) (keep : V → Prop)
    (i : V) (hi : Qaz keep (Qav Q L site f) i ≠ 0) :
    keep i ∧ Qag Q L (site i) := by
  constructor
  · by_contra hk
    apply hi
    simp only [QbG, if_neg hk]
  · by_contra hq
    apply hi
    simp [QbG, Qav, hq]
lemma Qdp (Q : Finset ℕ) (L : ℝ) (n : ℤ)
    (hn : Qag Q L n) :
    Qaf Q n ^ 2 ≤ (5 : ℝ) ^ (400 * Real.log L) := by
  rw [Qcg, Qbc, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
theorem Qia {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (gate : ℕ → V → V → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hW : 0 ≤ W) (hu : ∀ q ∈ Q, 0 ≤ u q)
    (hV : ∀ j, Qac (P j) ≤ 2 * W)
    (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible (Qaf Qp) L K extra h gate
    let proj := Qaz (fun i : V =>
      (Qak (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    let v := Qav Qp L site f
    ‖inner ℂ v ((proj * (∑ d, B d) * proj) v)‖ ≤
      Fintype.card V * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L) := by
  dsimp only
  let keep := fun i : V => (Qak (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J
  let proj := Qaz keep
  let v := Qav Qp L site f
  have hcoord (i : V) : ‖proj v i‖ ≤ Qaf Qp (site i) := by
    dsimp only [proj]
    rw [QbG]
    split_ifs
    · exact Qhq Qp L site f hf i
    · simpa only [norm_zero] using (Qa5 Qp (site i)).le
  have hsupp (i : V) (hi : proj v i ≠ 0) :
      keep i ∧ Qag Qp L (site i) :=
    Qh9 Qp L site f keep i hi
  have hb := Qh1 P hprime hdisjoint site hinj Q u eligible
    (Qaf Qp) L K W extra h gate hL hK hW hu
    (Qa5 Qp) hV (proj v) hcoord (fun i hi => (hsupp i hi).1)
    ((5 : ℝ) ^ (400 * Real.log L)) (Real.rpow_nonneg (by norm_num) _)
    (fun i hi => Qdp Qp L (site i) (hsupp i hi).2)
  have he := (Qch keep).isSymmetric v
    ((∑ d, Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible (Qaf Qp) L K extra h gate d) (proj v))
  change inner ℂ (proj v) _ = inner ℂ v (proj _) at he
  exact (le_of_eq (congrArg norm he.symm)).trans hb
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma Qh8 {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finset ℕ) (L : ℝ) (site : V → ℤ) (keep : ℤ → Prop) :
    Qaz (fun i => keep (site i))
        (Qav Q L site Qap) =
      WithLp.toLp 2 (fun i => QaM (Qaf Q)
        (fun n => keep n ∧ Qag Q L n) (site i)) := by
  ext i
  by_cases hp : keep (site i) <;> by_cases hq : Qag Q L (site i) <;>
    simp [QbG, Qav, QaM, hp, hq]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qib {J : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i) :
    let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible (Qaf Qp) L K extra h gate
    let keep := fun n => (Qak (univ.biUnion P) n : ℝ) ≤ 6 * W * J
    let proj := Qaz (fun i => keep (site i))
    let v := Qav Qp L site Qap
    inner ℂ v ((proj * (∑ d, B d) * proj) v) =
      (2 * (L : ℂ)) * ∑ d : (j : Fin J) → P j, ∑ i, ∑ j,
        if gate (∏ k, (d k).val) i j then ∑ q ∈ Q,
          QaD Q u (eligible (∏ k, (d k).val)) (Qaf Qp)
            (centeredTuple (∏ k, (d k).val).primeFactors) L K (extra (∏ k, (d k).val))
            (fun n => keep n ∧ Qag Qp L n)
            h (∏ k, (d k).val) q (site i) (site j)
        else 0 := by
  dsimp only
  let keep := fun n => (Qak (univ.biUnion P) n : ℝ) ≤ 6 * W * J
  let proj := Qaz (fun i => keep (site i))
  let v := Qav Qp L site Qap
  let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
    site Q u eligible (Qaf Qp) L K extra h gate
  have hq := Qh0 P hprime hdisjoint site Q u eligible
    (Qaf Qp) L K extra (fun n => keep n ∧ Qag Qp L n)
    h gate hgate (QcG Qp)
  dsimp only at hq
  rw [← Qh8 Qp L site keep] at hq
  have he := (Qch (fun i => keep (site i))).isSymmetric
    v ((∑ d, B d) (proj v))
  exact he.symm.trans hq
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
variable {D V : Type*}
def Qb3 (gate : D → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (d : D) (n m : ℤ) : Prop := gate d n m ∧ keep n ∧ keep m
noncomputable def vertexIndicator (keep : ℤ → Prop) (n : ℤ) : ℝ :=
  if keep n then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
variable {D V : Type*}
noncomputable def QaL (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ)
    (e : D × (Q × Bool)) (x : D × ℤ) : ℝ :=
  if x.1 ≠ e.1 ∧ gate e.1 x.2 (Qao Q tuple h e x).2 then
    weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0
variable [Fintype V] [DecidableEq D]
noncomputable def Qa8 (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
    (t : SignedStep) (n : ℤ) : ℝ :=
  vertexIndicator keep n *
    Qba Q u (eligible t.tuple) g (center t.tuple) L K
      (extra t.tuple) h t n * vertexIndicator keep (n + t.displacement h)
theorem QhA (Q : Finset ℕ) (tuple : D → ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (center : ℕ → ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop)
    (h : ℕ) (gate : D → ℤ → ℤ → Prop) (keep : ℤ → Prop) :
    QaL Q tuple h gate
      (Qa8 Q u eligible g center L K extra h keep) =
      QbI Q tuple u (fun d => eligible (tuple d)) g
        (fun d => center (tuple d)) L K (fun d => extra (tuple d)) h
        (Qb3 gate keep) := by
  funext e x
  by_cases hc : x.1 ≠ e.1 <;>
    by_cases hg : gate e.1 x.2 (Qao Q tuple h e x).2 <;>
    by_cases hn : keep x.2 <;>
    by_cases hm : keep (Qao Q tuple h e x).2 <;>
    simp_all [QaL, Qa8, QbI,
      Qb3, vertexIndicator, Qao]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qb9 {R T n : ℕ} {P Q : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : Qbb R T P Q)
    (main : List SignedStep) (p : ι → ℕ) (B h s J : ℕ)
    (supply : ℕ → ℕ → Prop) (x : ι → Fin B) : Prop :=
  e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
      h s J supply ∧ d.Realizes e main ∧ Qcb p S h B main x ∧
    ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
      ∀ j, QdP p h
        ((e.decode.drop (d.1.2.1 j).val).take (d.1.2.2 j).val)
        (Qay h (main.take (d.2 j).val)) B y
lemma Qb9.congr {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : WitnessRecord n R)
    (e : Qbb R T P Q) (main : List SignedStep) (p : ι → ℕ)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop) (x z : ι → Fin B)
    (hxz : ∀ i, i ∉ S → x i = z i) :
    Qb9 S d e main p B h s J supply x ↔
      Qb9 S d e main p B h s J supply z := by
  constructor
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (QdC p S h B main x z hxz).mp hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi)
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (QdC p S h B main x z hxz).mpr hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QaT (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    Qbg h (Qaa W L) ⌊100 * Real.log L⌋₊ :=
  QcJ h (Qaa W L) ⌊100 * Real.log L⌋₊ E
    (L ^ (199 / 200 : ℝ)) W L eligible
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW) hE
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qhj {L η : ℝ} {d q : ℕ}
    (hη : 0 < η) (hηone : η ≤ 1) (he : Qar L η d q) :
    d * q ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  by_cases hz : d * q = 0
  · simp [hz]
  let j := paddingBin η 0 (Real.log (d * q : ℕ))
  have hj := (Qdf L η j hη).mp he.2
  have hx := (Qcr η 0 (Real.log (d * q : ℕ)) j hη).mp rfl
  simp only [add_zero] at hx
  have hu : Real.log (d * q : ℕ) ≤ 100 * L + 1 := by
    nlinarith [hj.2, hx.2]
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hp : (0 : ℝ) < (d * q : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr hu
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
def QbW {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ) :
    (((j : Fin J) → P j) × Fin N) → (((j : Fin J) → P j) × ℤ) :=
  fun x => (x.1, (x.2.val : ℤ))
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
def IntervalMoment : Prop := ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qar L η d q) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qab E L
      let Q := Qaw Qp ⌊100 * Real.log L⌋₊
      let data := QaT h E W L eligible hL hW hE
      let weight := Qa8 Q Qan
        (fun d q => (d, q) ∈ data.pairs) (Qaf Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => Qag Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => QaV
        (shiftMatrix (QbW (P := P) ⌈Real.exp (103 * L)⌉₊)
          (Qao Q (fun d => ∏ j, (d j).val) h)
          (QaL Q (fun d => ∏ j, (d j).val) h gate
            (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1
theorem Qae.QfA
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qar L η d q) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qab E L
      let Q := Qaw Qp ⌊100 * Real.log L⌋₊
      let data := QaT h E W L eligible hL hW hE
      let weight := Qa8 Q Qan
        (fun d q => (d, q) ∈ data.pairs) (Qaf Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => Qag Qp L) h
        (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
      let matrix := fun c : ℤ => shiftMatrix
        (QbW (P := P) ⌈Real.exp (103 * L)⌉₊)
        (Qao Q (fun d => ∏ j, (d j).val) h)
        (QaL Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + c)))
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J)) <
          Qa3 (matrix (a + l * x.val : ℕ)) then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htrace⟩ := hint
  refine ⟨A, hA, ?_⟩
  intro h l hh E hE hEl W hW
  have htrace := htrace h l hh E hE hEl W hW
  filter_upwards [htrace] with L htrace
  intro hL η hη hηone eligible he
  dsimp only
  intro gate a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hk : 0 < ⌊L⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr (by simpa using hL)
  have hsqrt : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have hbase : 1 ≤ Real.exp (4 * (Qaa W L : ℝ)) *
      (2 * Real.exp 150 * Real.sqrt W) ^ Qaa W L := by
    have hinner : 1 ≤ 2 * Real.exp 150 * Real.sqrt W := by
      have hx : 1 ≤ 2 * Real.exp 150 := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 150 by norm_num)]
      simpa only [one_mul] using mul_le_mul hx hsqrt zero_le_one (by positivity)
    simpa only [one_mul] using mul_le_mul
      (Real.one_le_exp (show 0 ≤ 4 * (Qaa W L : ℝ) by positivity))
      (one_le_pow₀ hinner) zero_le_one (Real.exp_pos _).le
  have hm := htrace hL η hη hηone eligible he gate a N hN
  rw [← FiniteLaw.uniform_average] at hm
  have ht := (FiniteLaw.uniform (Fin N)).QgX _ ⌊L⌋₊ hk _ hbase hm
  simpa only [FiniteLaw.probability, FiniteLaw.uniform_average] using ht
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qhz {D V : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (embed : V → D × ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (weight : SignedStep → ℤ → ℝ) (c : ℤ) :
    shiftMatrix embed (Qao Q tuple h)
      (QaL Q tuple h gate (fun t n => weight t (n + c))) =
    shiftMatrix (fun i => ((embed i).1, (embed i).2 + c)) (Qao Q tuple h)
      (QaL Q tuple h (fun d n m => gate d (n - c) (m - c)) weight) := by
  ext i j
  apply sum_congr rfl
  intro e _
  have he : Qao Q tuple h e ((embed i).1, (embed i).2 + c) =
      ((embed j).1, (embed j).2 + c) ↔
      Qao Q tuple h e (embed i) = embed j := by
    rw [Prod.ext_iff, Prod.ext_iff]
    change (e.1 = (embed j).1 ∧ (embed i).2 + c +
      (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h = (embed j).2 + c) ↔
      (e.1 = (embed j).1 ∧ (embed i).2 +
      (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h = (embed j).2)
    constructor <;> rintro ⟨hd, hz⟩ <;> refine ⟨hd, ?_⟩ <;> omega
  have hw : QaL Q tuple h (fun d n m => gate d (n - c) (m - c)) weight
      e ((embed i).1, (embed i).2 + c) =
      QaL Q tuple h gate (fun t n => weight t (n + c)) e (embed i) := by
    have hs : (embed i).2 + c +
        (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h - c =
        (embed i).2 + (SignedStep.mk e.2.2 (tuple e.1) e.2.1).displacement h := by omega
    have hc : ((embed i).1 ≠ e.1 ∧
        gate e.1 (((embed i).2 + c) - c)
          ((Qao Q tuple h e ((embed i).1, (embed i).2 + c)).2 - c)) ↔
        ((embed i).1 ≠ e.1 ∧
        gate e.1 (embed i).2 (Qao Q tuple h e (embed i)).2) := by
      simp only [Qao, add_sub_cancel_right, hs]
    by_cases hg : (embed i).1 ≠ e.1 ∧
        gate e.1 (embed i).2 (Qao Q tuple h e (embed i)).2
    · simp only [QaL, if_pos hg, if_pos (hc.mpr hg)]
    · simp only [QaL, if_neg hg, if_neg (mt hc.mp hg)]
  simp only [he, hw]
  by_cases hc : Qao Q tuple h e (embed i) = embed j
  · simp only [if_pos hc]
  · simp only [if_neg hc]
theorem Qhy {D V : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    (site : V → ℤ) (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
    (gate : D → ℤ → ℤ → Prop) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (keep : ℤ → Prop) (c : ℤ) :
    shiftMatrix (fun x : D × V => (x.1, site x.2)) (Qao Q tuple h)
      (QaL Q tuple h gate (fun t n =>
        Qa8 Q u eligible g center L K extra h keep t (n + c))) =
      Qbh (fun d i j =>
        if gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c) then
          QaP (fun i => site i + c) Q u (eligible (tuple d)) g (center (tuple d))
            L K (extra (tuple d)) h (tuple d) i j else 0) := by
  rw [Qhz, QhA]
  have hb := Qep (fun i => site i + c) Q tuple u
    (fun d => eligible (tuple d)) g (fun d => center (tuple d)) L K
    (fun d => extra (tuple d)) h (Qb3 (fun d n m => gate d (n - c) (m - c)) keep)
  apply hb.symm.trans
  congr 1
  funext d i j
  simp only [Qb3, add_sub_cancel_right]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QhO {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (site : V → ℤ) (Q : Finset ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (c : ℤ) :
    shiftMatrix (fun x : ((j : Fin J) → P j) × V => (x.1, site x.2))
      (Qao Q (fun d => ∏ j, (d j).val) h)
      (QaL Q (fun d => ∏ j, (d j).val) h
        (fun d n m => gate (∏ j, (d j).val) n m)
        (fun t n => Qa8 Q u eligible g
          (fun d => centeredTuple d.primeFactors) L K extra h keep t (n + c))) =
    Qbh (QbC P (fun i => site i + c)
      Q u eligible g L K extra h (fun d i j =>
        gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c))) := by
  have hs := Qhy site Q (fun d : (j : Fin J) → P j => ∏ j, (d j).val) h
    (fun d n m => gate (∏ j, (d j).val) n m) u eligible g
    (fun d => centeredTuple d.primeFactors) L K extra keep c
  apply hs.trans
  congr 1
  funext d i j
  unfold QbC
  by_cases hc : gate (∏ j, (d j).val) (site i) (site j) ∧
      keep (site i + c) ∧ keep (site j + c)
  · simp only [if_pos hc]
  · simp only [if_neg hc]
theorem Qh2 {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) (c : ℤ)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, Qac (P j) ≤ 2 * W)
    (R : ℝ) (hR : 0 ≤ R) (hsingle : 2 * K ≤ R)
    (hsquare : 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2)
    (hradius : Qa3
      (shiftMatrix (fun x : ((j : Fin J) → P j) × V => (x.1, site x.2))
        (Qao Q (fun d => ∏ j, (d j).val) h)
        (QaL Q (fun d => ∏ j, (d j).val) h
          (fun d n m => gate (∏ j, (d j).val) n m)
          (fun t n => Qa8 Q u eligible g
            (fun d => centeredTuple d.primeFactors) L K extra h keep t (n + c)))) ≤ R) :
    let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
      (fun i => site i + c) Q u eligible g L K extra h
      (fun d i j => gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c))
    let proj := Qaz (fun i : V =>
      (Qak (univ.biUnion P) (site i + c) : ℝ) ≤ 6 * W * J)
    ‖proj * (∑ d, B d) * proj‖ ≤ 3 * R := by
  rw [QhO] at hradius
  apply QhZ P hprime hdisjoint (fun i => site i + c)
    (fun i j hij => hinj (add_right_cancel hij)) Q u eligible g L K W extra h
    (fun d i j => gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c))
    ?_ hL hK hu hg hV R hR hsingle hsquare hradius
  intro d i j
  rw [hgate d (site i) (site j)]
  tauto
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qec (J : ℕ) (K W : ℝ) (hK : 0 ≤ K) (hW : 1 ≤ W) :
    let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
    0 ≤ R ∧ 2 * K ≤ R ∧ 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2 := by
  dsimp only
  let C := 2 * Real.exp 150 * Real.sqrt W
  have hs : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have he : 2 ≤ Real.exp 150 := by linarith [Real.add_one_le_exp (150 : ℝ)]
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [Real.exp_pos (150 : ℝ)]
  have hCJ : 1 ≤ C ^ J := one_le_pow₀ hC
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hbase : 8 * W ≤ C ^ 2 := by
    have hW0 : 0 ≤ W := by linarith
    have hx : 0 ≤ (4 * (Real.exp 150) ^ 2 - 8) * W :=
      mul_nonneg (by nlinarith) hW0
    have hsq := Real.sq_sqrt hW0
    dsimp [C]
    nlinarith
  have hpower : (8 * W) ^ J ≤ (C ^ J) ^ 2 := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * W) hbase J
    simpa only [← pow_mul, Nat.mul_comm 2 J] using hp
  have hlarge : 2 * K * C ^ J ≤ Real.exp 1 * (2 * (K * C ^ J)) := by
    have hp := mul_le_mul_of_nonneg_right he1 (show 0 ≤ 2 * (K * C ^ J) by positivity)
    simpa only [one_mul, mul_assoc] using hp
  refine ⟨by positivity, ?_, ?_⟩
  · exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * K) hCJ).trans hlarge
  · calc
      4 * K ^ 2 * (8 * W) ^ J ≤ (2 * K * C ^ J) ^ 2 := by
        have hp := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 4 * K ^ 2 by positivity)
        nlinarith
      _ ≤ _ := (sq_le_sq₀ (by positivity) (by positivity)).mpr hlarge
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qa2 {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (c : ℤ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  let B := Qax (fun j (p : P j) => p.val) (fun _ _ => 0)
    (fun i : Fin M => (i.val : ℤ) + c) Q u eligible g L K extra h
    (fun d i j => gate d i.val j.val ∧ keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c))
  let proj := Qaz (fun i : Fin M =>
    (Qak (univ.biUnion P) ((i.val : ℤ) + c) : ℝ) ≤ 6 * W * J)
  proj * (∑ d, B d) * proj
theorem Qae.Qfz
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qar L η d q) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qab E L
      let Q := Qaw Qp ⌊100 * Real.log L⌋₊
      let data := QaT h E W L eligible hL hW hE
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        3 * (Real.exp 1 * (2 * (Real.exp (4 * J) *
          (2 * Real.exp 150 * Real.sqrt W) ^ J))) <
        ‖Qa2 P ⌈Real.exp (103 * L)⌉₊ Q Qan
          (fun d q => (d, q) ∈ data.pairs) (Qaf Qp)
          L (Real.exp (4 * J)) W (fun _ => Qag Qp L) h gate keep
          (a + l * x.val : ℕ)‖ then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htail⟩ := hprime.QfA hBr hint
  refine ⟨A, hA, ?_⟩
  intro h l hh E hE hEl W hW
  have htail := htail h l hh E hE hEl W hW
  filter_upwards [htail, hprime.Qcj E W hW] with L htail hmass
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qab E L
  let Q := Qaw Qp ⌊100 * Real.log L⌋₊
  let data := QaT h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let M := ⌈Real.exp (103 * L)⌉₊
  have hbounds := Qec J K W (Real.exp_pos _).le hW
  have hprimeP := Qbj E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := Qbi E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, Qac (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  intro gate hgate a N hN
  have ht := htail hL η hη hηone eligible he (fun d n m => gate (∏ j, (d j).val) n m) a N hN
  apply le_trans _ ht
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases hr : R < Qa3
      (shiftMatrix (QbW (P := P) M)
        (Qao Q (fun d => ∏ j, (d j).val) h)
        (QaL Q (fun d => ∏ j, (d j).val) h
          (fun d n m => gate (∏ j, (d j).val) n m)
          (fun t n => Qa8 Q Qan
            (fun d q => (d, q) ∈ data.pairs) (Qaf Qp)
            (fun d => centeredTuple d.primeFactors) L K
            (fun _ => Qag Qp L) h keep t
            (n + (a + l * x.val : ℕ)))))
  · change (if _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [if_pos hr]
    split_ifs <;> norm_num
  · have hc := Qh2 P hprimeP hdisjoint
      (fun i : Fin M => (i.val : ℤ))
      (fun i j hij => Fin.ext (Int.ofNat_inj.mp hij)) Q Qan
      (fun d q => (d, q) ∈ data.pairs) (Qaf Qp) L K W
      (fun _ => Qag Qp L) h gate hgate keep (a + l * x.val : ℕ)
      (by linarith) (Real.exp_pos _).le (fun q _ => Qcf q)
      (Qa5 Qp) hV R hbounds.1 hbounds.2.1 hbounds.2.2
      (le_of_not_gt hr)
    change ‖Qa2 P M Q Qan
      (fun d q => (d, q) ∈ data.pairs) (Qaf Qp) L K W
      (fun _ => Qag Qp L) h gate keep (a + l * x.val : ℕ)‖ ≤ 3 * R at hc
    change (if 3 * R < _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [if_neg (not_lt.mpr hc), if_neg hr]
end TPC
end OAI
namespace OAI
namespace TPC
def Qam (h l b d : ℕ) (n m : ℤ) : Prop :=
  ∃ q : ℕ,
    (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
    (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))
lemma Qdx (h l b d : ℕ) (n m : ℤ) :
    Qam h l b d n m ↔ Qam h l b d m n := by
  simp only [Qam, or_comm]
lemma Qh5 (h l b d : ℕ) (n m k : ℤ) :
    Qam h l b d (n + l * k) (m + l * k) ↔
      Qam h l b d n m := by
  unfold Qam
  apply exists_congr
  intro q
  have he₁ : m + l * k = n + l * k + (h * q * d : ℕ) ↔
      m = n + (h * q * d : ℕ) := by omega
  have he₂ : n + l * k = m + l * k + (h * q * d : ℕ) ↔
      n = m + (h * q * d : ℕ) := by omega
  simp only [he₁, he₂, Int.add_modulus_mul_modEq_iff]
lemma Qh6 (h l b d : ℕ) (n m a : ℤ) (k : ℕ) :
    Qam h l b d (n + (a + l * k)) (m + (a + l * k)) ↔
      Qam h l b d (n + a) (m + a) := by
  simpa only [← add_assoc] using Qh5 h l b d (n + a) (m + a) k
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma Qh7 (h l b : ℕ) (a : ℤ) (k : ℕ) :
    (fun d n m => Qam h l b d (n + (a + l * k)) (m + (a + l * k))) =
      (fun d n m => Qam h l b d (n + a) (m + a)) := by
  funext d n m
  exact propext (Qh6 h l b d n m a k)
lemma QhH {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h l b : ℕ)
    (keep : ℤ → Prop) (a : ℤ) (k : ℕ) :
    Qa2 P M Q u eligible g L K W extra h
      (fun d n m => Qam h l b d (n + (a + l * k)) (m + (a + l * k)))
      keep (a + l * k) =
    Qa2 P M Q u eligible g L K W extra h
      (fun d n m => Qam h l b d (n + a) (m + a)) keep (a + l * k) := by
  rw [Qh7]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qfg {E : Type*} [Fintype E] (r : E → ℕ)
    (F : E → ℤ → ℤ → ℂ)
    (hsupport : ∀ (e : E) (n m : ℤ), m ≠ n + r e → F e n m = 0) (M t : ℕ) :
    (∑ e : E, ∑ i : Fin M, ∑ j : Fin M,
      F e ((i.val : ℤ) + (t + 2 : ℕ)) ((j.val : ℤ) + (t + 2 : ℕ))) =
      edgeBlockSum univ r (fun e n => F e n ((n : ℤ) + r e)) M t := by
  let g (i : ℕ) := ∑ e : E, if i + r e < M then
    F e ((i : ℤ) + (t + 2 : ℕ)) ((i : ℤ) + (t + 2 : ℕ) + r e) else 0
  calc
    _ = ∑ i : Fin M, ∑ e : E, ∑ j : Fin M,
        F e ((i.val : ℤ) + (t + 2 : ℕ)) ((j.val : ℤ) + (t + 2 : ℕ)) := sum_comm
    _ = ∑ i : Fin M, g i.val := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      exact Qeq M (r e) (t + 2 : ℕ) (F e) (hsupport e) i
    _ = ∑ i ∈ range M, g i := Fin.sum_univ_eq_sum_range g M
    _ = _ := by
      unfold edgeBlockSum g
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      have he : i + r e < M ↔ i + 1 + r e ≤ M := by omega
      simp only [he, Nat.cast_add, Nat.cast_ofNat]
      simp only [add_assoc, add_left_comm, add_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma sum_gated_edges {D V : Type*} [Fintype D] [Fintype V]
    (Q : Finset ℕ) (gate : D → V → V → Prop) (F : D → ℕ → V → V → ℂ) :
    (∑ d : D, ∑ i : V, ∑ j : V, if gate d i j then ∑ q ∈ Q, F d q i j else 0) =
      ∑ e : D × Q, ∑ i : V, ∑ j : V, if gate e.1 i j then F e.1 e.2.val i j else 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  calc
    _ = ∑ i : V, ∑ j : V, ∑ q : Q, if gate d i j then F d q.val i j else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hg : gate d i j
      · simp only [hg, ite_true]
        exact (sum_coe_sort Q (fun q => F d q i j)).symm
      · simp only [hg, ite_false, sum_const_zero]
    _ = ∑ i : V, ∑ q : Q, ∑ j : V, if gate d i j then F d q.val i j else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := sum_comm
noncomputable def QaB {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) : ℂ :=
  if gate (∏ j, (e.1 j).val) n m ∧ keep n ∧ keep m then
    QaD Q u (eligible (∏ j, (e.1 j).val)) (Qaf Qp)
      (centeredTuple (∏ j, (e.1 j).val).primeFactors) L K (extra (∏ j, (e.1 j).val))
      (fun z => (Qak (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        Qag Qp L z) h (∏ j, (e.1 j).val) e.2.val n m
  else 0
lemma QiJ {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ)
    (hm : m ≠ n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ)) :
    QaB P Q Qp u eligible L K W extra h gate keep e n m = 0 := by
  unfold QaB
  split_ifs
  · exact QiD _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
  · rfl
theorem QhI {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) (c : ℤ) :
    let v := Qav Qp L (fun i : Fin M => (i.val : ℤ) + c) Qap
    inner ℂ v (Qa2 P M Q u eligible (Qaf Qp)
      L K W extra h (fun d n m => gate d (n + c) (m + c)) keep c v) =
      (2 * (L : ℂ)) * ∑ e : ((j : Fin J) → P j) × Q, ∑ i : Fin M, ∑ j : Fin M,
        QaB P Q Qp u eligible L K W extra h gate keep e
          ((i.val : ℤ) + c) ((j.val : ℤ) + c) := by
  dsimp only
  have hg : ∀ d (i j : Fin M),
      (gate d ((i.val : ℤ) + c) ((j.val : ℤ) + c) ∧
        keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c)) ↔
      (gate d ((j.val : ℤ) + c) ((i.val : ℤ) + c) ∧
        keep ((j.val : ℤ) + c) ∧ keep ((i.val : ℤ) + c)) := by
    intro d i j
    rw [hgate]
    tauto
  have hi := Qib P hprime hdisjoint
    (fun i : Fin M => (i.val : ℤ) + c) Q Qp u eligible L K W extra h
    (fun d i j => gate d ((i.val : ℤ) + c) ((j.val : ℤ) + c) ∧
      keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c)) hg
  dsimp only at hi
  rw [Qa2]
  rw [hi]
  congr 1
  have hs := sum_gated_edges (D := (j : Fin J) → P j) (V := Fin M) Q
    (fun d i j => gate (∏ k, (d k).val) ((i.val : ℤ) + c) ((j.val : ℤ) + c) ∧
      keep ((i.val : ℤ) + c) ∧ keep ((j.val : ℤ) + c))
    (fun d q i j => QaD Q u (eligible (∏ k, (d k).val))
      (Qaf Qp) (centeredTuple (∏ k, (d k).val).primeFactors) L K
      (extra (∏ k, (d k).val))
      (fun n => (Qak (univ.biUnion P) n : ℝ) ≤ 6 * W * J ∧
        Qag Qp L n) h (∏ k, (d k).val) q
      ((i.val : ℤ) + c) ((j.val : ℤ) + c))
  refine hs.trans ?_
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold QaB
  split_ifs <;> rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QiC (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ) (extra keep : ℤ → Prop)
    (h d q : ℕ) (n m : ℤ) (hL : 0 < L) (hu : 0 ≤ u q) (hg : g n ≠ 0) :
    ‖QaD Q u eligible g center L K extra keep h d q n m‖ ≤
      |center n| * QaE Q u eligible g L K extra n q * ((g n) ^ 2 / L) := by
  unfold QaD
  split_ifs with he
  · have hk : eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n :=
      ⟨he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1⟩
    rw [QaE, if_pos hk]
    calc
      _ = |u q * center n| * ‖Qap n‖ * ‖Qap m‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |u q * center n| * 1 * 1 := by
        gcongr <;> exact Qc6 _
      _ = _ := by
        rw [abs_mul, abs_of_nonneg hu]
        field_simp
  · simpa only [norm_zero] using mul_nonneg
      (mul_nonneg (abs_nonneg _) (QbK Q u eligible g L K extra n q hL.le hu))
      (div_nonneg (sq_nonneg _) hL.le)
theorem QiI {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (hL : 0 < L) (hK : 0 ≤ K) (hW : 0 ≤ W) (hu : ∀ q ∈ Q, 0 ≤ u q)
    (hV : ∀ j, Qac (P j) ≤ 2 * W) (n : ℤ) :
    (∑ e : ((j : Fin J) → P j) × Q,
      ‖QaB P Q Qp u eligible L K W extra h gate keep e n
        (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))‖) ≤
      K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J := by
  let good := (Qak (univ.biUnion P) n : ℝ) ≤ 6 * W * J ∧
    Qag Qp L n
  by_cases hn : good
  · have hq (d : (j : Fin J) → P j) (q : Q) :
        ‖QaB P Q Qp u eligible L K W extra h gate keep (d, q) n
          (n + (h * q.val * ∏ j, (d j).val : ℕ))‖ ≤
        |centeredTuple (∏ j, (d j).val).primeFactors n| *
          QaE Q u (eligible (∏ j, (d j).val)) (Qaf Qp)
            L K (extra (∏ j, (d j).val)) n q.val *
          ((Qaf Qp n) ^ 2 / L) := by
      unfold QaB
      split_ifs
      · exact QiC _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL
          (hu q.val q.property) (QcG Qp n)
      · simpa only [norm_zero] using mul_nonneg
          (mul_nonneg (abs_nonneg _) (QbK _ _ _ _ _ _ _ _ _ hL.le
            (hu q.val q.property))) (div_nonneg (sq_nonneg _) hL.le)
    have hc : (∑ d : (j : Fin J) → P j,
        |centeredTuple (∏ j, (d j).val).primeFactors n|) ≤ (8 * W) ^ J := by
      have hc := QdJ P hprime hdisjoint n W hV hn.1
      simpa only [Qb1 _ (fun j p => hprime j _ p.property)
        _ (Qbo _ hdisjoint), familyTuple] using hc
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ d : (j : Fin J) → P j,
          |centeredTuple (∏ j, (d j).val).primeFactors n| * K *
            ((Qaf Qp n) ^ 2 / L) := by
        apply sum_le_sum
        intro d _
        calc
          _ ≤ ∑ q : Q, |centeredTuple (∏ j, (d j).val).primeFactors n| *
              QaE Q u (eligible (∏ j, (d j).val)) (Qaf Qp)
                L K (extra (∏ j, (d j).val)) n q.val *
              ((Qaf Qp n) ^ 2 / L) := sum_le_sum (fun q _ => hq d q)
          _ = |centeredTuple (∏ j, (d j).val).primeFactors n| *
              (∑ q ∈ Q, QaE Q u (eligible (∏ j, (d j).val)) (Qaf Qp)
                L K (extra (∏ j, (d j).val)) n q) * ((Qaf Qp n) ^ 2 / L) := by
            rw [← sum_mul, ← mul_sum, sum_coe_sort]
          _ ≤ _ := by
            gcongr
            exact QdD _ _ _ _ _ _ _ _ hL hK
      _ = K / L * (Qaf Qp n) ^ 2 *
          (∑ d : (j : Fin J) → P j, |centeredTuple (∏ j, (d j).val).primeFactors n|) := by
        simp only [← sum_mul]
        ring
      _ ≤ _ := by
        gcongr
        · exact Qdp Qp L n hn.2
  · have hz (e : ((j : Fin J) → P j) × Q) :
        QaB P Q Qp u eligible L K W extra h gate keep e n
          (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ)) = 0 := by
      unfold QaB QaD
      split_ifs with he he'
      · exact (hn he'.1).elim
      · rfl
      · rfl
    simp only [hz, norm_zero, sum_const_zero]
    positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qae.QfB
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qar L η d q) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qab E L
      let Q := Qaw Qp ⌊100 * Real.log L⌋₊
      let data := QaT h E W L eligible hL hW hE
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ gate : ℕ → ℤ → ℤ → Prop, (∀ d n m, gate d n m ↔ gate d m n) →
      ∀ f : ℤ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun x : Fin N =>
        let v := Qav Qp L (fun i : Fin M => (i.val : ℤ) + (a + l * x.val : ℕ)) f
        ‖inner ℂ v (Qa2 P M Q Qan
          (fun d q => (d, q) ∈ data.pairs) (Qaf Qp)
          L K W (fun _ => Qag Qp L) h gate keep
          (a + l * x.val : ℕ) v)‖) ≤
        (3 * R) * ((l : ℝ) * (2 * M * Qad Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨Ac, hAc, hcomp⟩ := hprime.Qfz hBr hint
  obtain ⟨Av, hAv, hnorm⟩ := hBr.QfR
  refine ⟨Ac + Av, by omega, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hcomp := hcomp h l hh E hE hEl W hW
  filter_upwards [hcomp, hnorm, hprime.Qcj E W hW]
    with L hcomp hnorm hmass
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qab E L
  let Q := Qaw Qp ⌊100 * Real.log L⌋₊
  let data := QaT h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hprimeP := Qbj E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := Qbi E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, Qac (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  intro gate hgate f hf a N hN
  have hNc : Real.exp (L ^ Ac / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_right Ac Av)) (by norm_num))).trans hN
  have hNv : Real.exp (L ^ Av / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_left Av Ac)) (by norm_num))).trans hN
  have hNpos : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let T (x : Fin N) := Qa2 P M Q Qan
    (fun d q => (d, q) ∈ data.pairs) (Qaf Qp)
    L K W (fun _ => Qag Qp L) h gate keep (a + l * x.val : ℕ)
  let v (x : Fin N) := Qav Qp L
    (fun i : Fin M => (i.val : ℤ) + (a + l * x.val : ℕ)) f
  have hb := hcomp hL η hη hηone eligible he gate hgate a N hNc
  have hv := hnorm Qp (fun p hp => Qbz hp)
    (fun p hp => Qhl E L hp) (fun i : Fin M => (i.val : ℤ)) f hf a l N hl hNv
  have hv' : uniformAverage (fun x : Fin N => ‖v x‖ ^ 2) ≤
      (l : ℝ) * (2 * M * Qad Qp) := by
    simpa only [v, add_comm ((a + l * _ : ℕ) : ℤ), Fintype.card_fin] using hv
  have htest := (FiniteLaw.uniform (Fin N)).Qeh T v
    (3 * R) ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L))
    ((l : ℝ) * (2 * M * Qad Qp)) (Real.exp (-(2 * ⌊L⌋₊ : ℕ)))
    (by positivity) (by positivity) ?_ ?_ ?_
  · simpa only [FiniteLaw.uniform_average, T, v, R, K, M, keep, data, Q, Qp, P, J] using htest
  · simpa only [FiniteLaw.uniform_average] using hv'
  · simpa only [FiniteLaw.probability, FiniteLaw.uniform_average, T, R, K, M, keep, data, Q, Qp, P, J] using hb
  · intro x _
    have ht := Qia P hprimeP hdisjoint
      (fun i : Fin M => (i.val : ℤ) + (a + l * x.val : ℕ))
      (fun i j hij => Fin.ext (Int.ofNat_inj.mp (add_right_cancel hij)))
      Q Qp Qan (fun d q => (d, q) ∈ data.pairs) L K W
      (fun _ => Qag Qp L) h
      (fun d i j => gate d i.val j.val ∧ keep ((i.val : ℤ) + (a + l * x.val : ℕ)) ∧
        keep ((j.val : ℤ) + (a + l * x.val : ℕ)))
      (by linarith) (Real.exp_pos _).le (by linarith)
      (fun q _ => Qcf q) hV f hf
    simpa only [Qa2, T, v, Fintype.card_fin] using ht
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qjo {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformAverage (fun x => uniformAverage (f x)) =
      uniformAverage (fun y => uniformAverage (fun x => f x y)) := by
  rw [← QbE, ← QbE]
  exact QbN (Equiv.prodComm α β) (fun x => f x.2 x.1)
lemma Qjn (f : ℕ → ℝ) (l N : ℕ) :
    uniformAverage (fun y : Fin (l * N) => f y.val) =
      uniformAverage (fun b : Fin l => uniformAverage (fun x : Fin N => f (b.val + l * x.val))) := by
  let e : Fin N × Fin l ≃ Fin (l * N) := finProdFinEquiv.trans (finCongr (Nat.mul_comm N l))
  calc
    _ = uniformAverage (fun x : Fin N × Fin l => f (x.2.val + l * x.1.val)) := by
      exact (QbN e (fun y : Fin (l * N) => f y.val)).symm
    _ = uniformAverage (fun x : Fin N => uniformAverage (fun b : Fin l => f (b.val + l * x.val))) :=
      QbE (fun (x : Fin N) (b : Fin l) => f (b.val + l * x.val))
    _ = _ := Qjo _
lemma Qji (f : ℕ → ℝ) (l N : ℕ) (hl : 0 < l)
    (C : ℝ) (hf : ∀ b : Fin l, uniformAverage (fun x : Fin N => f (b.val + l * x.val)) ≤ C) :
    uniformAverage (fun y : Fin (l * N) => f y.val) ≤ C := by
  rw [Qjn]
  let : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  calc
    _ ≤ uniformAverage (fun _ : Fin l => C) := by
      unfold uniformAverage
      exact div_le_div_of_nonneg_right (sum_le_sum (fun b _ => hf b)) (Nat.cast_nonneg _)
    _ = _ := QbM _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qbq {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (t : ℕ) : ℂ :=
  let c : ℤ := (t + 2 : ℕ)
  let v := Qav Qp L (fun i : Fin M => (i.val : ℤ) + c) Qap
  inner ℂ v (Qa2 P M Q u eligible (Qaf Qp)
    L K W extra h (fun d n m => gate d (n + c) (m + c)) keep c v)
lemma Qee {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h l b a k : ℕ) (keep : ℤ → Prop) :
    Qbq P M Q Qp u eligible L K W extra h
      (Qam h l b) keep (a + l * k) =
      let v := Qav Qp L
        (fun i : Fin M => (i.val : ℤ) + (a + 2 + l * k : ℕ)) Qap
      inner ℂ v (Qa2 P M Q u eligible (Qaf Qp) L K W
        extra h (fun d n m => Qam h l b d
          (n + (a + 2 : ℕ)) (m + (a + 2 : ℕ))) keep (a + 2 + l * k : ℕ) v) := by
  unfold Qbq
  dsimp only
  rw [show a + l * k + 2 = a + 2 + l * k by omega]
  have hc : ((a + 2 + l * k : ℕ) : ℤ) = (a + 2 : ℕ) + l * k := by
    push_cast
    ring
  rw [hc, QhH]
theorem Qae.QfT
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qar L η d q) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qab E L
      let Q := Qaw Qp ⌊100 * Real.log L⌋₊
      let data := QaT h E W L eligible hL hW hE
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun t : Fin (l * N) =>
        ‖Qbq P M Q Qp Qan
          (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => Qag Qp L)
          h (Qam h l b) keep t.val‖) ≤
        (3 * R) * ((l : ℝ) * (2 * M * Qad Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, hb⟩ := hprime.QfB hBr hint
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hb := hb h l hh hl E hE hEl W hW
  filter_upwards [hb] with L hb
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qab E L
  let Q := Qaw Qp ⌊100 * Real.log L⌋₊
  let data := QaT h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  intro b N hN
  apply Qji
    (fun t => ‖Qbq P M Q Qp Qan
      (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => Qag Qp L)
      h (Qam h l b) keep t‖) l N hl _
  intro a
  have ht := hb hL η hη hηone eligible he
    (fun d n m => Qam h l b d (n + (a.val + 2 : ℕ)) (m + (a.val + 2 : ℕ)))
    (fun d n m => Qdx h l b d _ _)
    Qap Qc6 (a.val + 2) N hN
  simpa only [Qee] using ht
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa0 {J : ℕ} {P : Fin J → Finset ℕ}
    {Q : Finset ℕ} (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (e : ((j : Fin J) → P j) × Q) : ℕ :=
  if eligible (∏ j, (e.1 j).val) e.2.val then h * e.2.val * ∏ j, (e.1 j).val else 0
lemma Qcz {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ)
    (he : ¬eligible (∏ j, (e.1 j).val) e.2.val) :
    QaB P Q Qp u eligible L K W extra h gate keep e n m = 0 := by
  simp [QaB, QaD, he]
lemma QiK {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ)
    (hm : m ≠ n + Qa0 eligible h e) :
    QaB P Q Qp u eligible L K W extra h gate keep e n m = 0 := by
  by_cases he : eligible (∏ j, (e.1 j).val) e.2.val
  · rw [Qa0, if_pos he] at hm
    exact QiJ P Q Qp u eligible L K W extra h gate keep e n m hm
  · exact Qcz P Q Qp u eligible L K W extra h gate keep e n m he
lemma QiL {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {L η : ℝ} {eligible : ℕ → ℕ → Prop} (h : ℕ)
    (hη : 0 < η) (hηone : η ≤ 1)
    (heligible : ∀ d q, eligible d q → Qar L η d q)
    (e : ((j : Fin J) → P j) × Q) :
    Qa0 eligible h e ≤ h * ⌊Real.exp (100 * L + 1)⌋₊ := by
  unfold Qa0
  split_ifs with he
  · calc
      _ = h * ((∏ j, (e.1 j).val) * e.2.val) := by ring
      _ ≤ _ := Nat.mul_le_mul_left h (Qhj hη hηone (heligible _ _ he))
  · exact Nat.zero_le _
lemma QdE {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n : ℤ) :
    QaB P Q Qp u eligible L K W extra h gate keep e n
      (n + Qa0 eligible h e) =
    QaB P Q Qp u eligible L K W extra h gate keep e n
      (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ)) := by
  by_cases he : eligible (∏ j, (e.1 j).val) e.2.val
  · rw [Qa0, if_pos he]
  · rw [Qcz P Q Qp u eligible L K W extra h gate keep e n _ he,
      Qcz P Q Qp u eligible L K W extra h gate keep e n _ he]
lemma Qed {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) (t : ℕ) :
    Qbq P M Q Qp u eligible L K W extra h gate keep t =
      (2 * (L : ℂ)) * edgeBlockSum univ (Qa0 eligible h)
        (fun e n => QaB P Q Qp u eligible L K W extra h gate keep e n
          ((n : ℤ) + Qa0 eligible h e)) M t := by
  unfold Qbq
  dsimp only
  rw [QhI P hprime hdisjoint M Q Qp u eligible
    L K W extra h gate hgate keep]
  rw [Qfg _ _ (QiK P Q Qp u eligible
    L K W extra h gate keep)]
lemma Qeu (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ)
    (he : (d, q) ∈ (QaT h E W L eligible hL hW hE).pairs) : eligible d q := by
  exact ((Qeb h _ _ E _ W L eligible _ _ hE d q).mp he).2.2.2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qfk {E : Type*} [Fintype E]
    (r : E → ℕ) (c : E → ℕ → ℂ) (M N : ℕ) :
    ‖((∑ t ∈ range N, edgeBlockSum univ r c M t) / (M : ℂ)) / (N : ℂ)‖ ≤
      uniformAverage (fun t : Fin N => ‖edgeBlockSum univ r c M t.val‖) / M := by
  simp only [norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((∑ t ∈ range N, ‖edgeBlockSum univ r c M t‖) / (M : ℝ)) / N := by
      gcongr
      exact norm_sum_le _ _
    _ = _ := by
      rw [uniformAverage, Fintype.card_fin, Fin.sum_univ_eq_sum_range
        (fun t => ‖edgeBlockSum univ r c M t‖) N]
      ring
theorem Qeo {E : Type*} [Fintype E]
    (r : E → ℕ) (c : E → ℕ → ℂ) (A : ℕ → ℂ)
    (M R N : ℕ) (hM : 0 < M) (hN : 0 < N) (L B D : ℝ)
    (hL : 0 < L) (hD : 0 ≤ D) (hr : ∀ e, r e ≤ R)
    (hrow : ∀ n : ℕ, 0 < n → (∑ e : E, ‖c e n‖) ≤ D)
    (hA : ∀ t, A t = (2 * (L : ℂ)) * edgeBlockSum univ r c M t)
    (havg : uniformAverage (fun t : Fin N => ‖A t.val‖) ≤ B) :
    ‖positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ)‖ ≤
      B / (2 * L * M) + (R : ℝ) / M * D + 2 * (M : ℝ) / N * D := by
  have he : uniformAverage (fun t : Fin N => ‖A t.val‖) =
      (2 * L) * uniformAverage (fun t : Fin N => ‖edgeBlockSum univ r c M t.val‖) := by
    simp only [hA, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    unfold uniformAverage
    rw [← mul_sum]
    ring
  have hb : uniformAverage (fun t : Fin N => ‖edgeBlockSum univ r c M t.val‖) ≤ B / (2 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * L)).mpr
    rw [mul_comm, ← he]
    exact havg
  have hprefix := Qfl univ r c M R N hM hN D hD
    (fun e _ => hr e) hrow
  let Z := ((∑ t ∈ range N, edgeBlockSum univ r c M t) / (M : ℂ)) / (N : ℂ)
  have hZ : ‖Z‖ ≤ B / (2 * L * M) := by
    apply (Qfk r c M N).trans
    calc
      _ ≤ (B / (2 * L)) / M := div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
      _ = _ := by ring
  have ht := norm_sub_le Z
    (Z - positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ))
  have hid : Z - (Z - positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ)) =
      positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ) := by ring
  rw [hid] at ht
  dsimp only [Z] at ht hZ
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qjh (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (l N : ℕ) (hl : 0 < l) (hN : 0 < N) :
    uniformAverage (fun t : Fin N => f t.val) ≤
      (l : ℝ) * uniformAverage (fun t : Fin (l * N) => f t.val) := by
  have hNl : N ≤ l * N := by nlinarith
  have hs : (∑ t ∈ range N, f t) ≤ ∑ t ∈ range (l * N), f t :=
    sum_le_sum_of_subset_of_nonneg (range_mono hNl) (fun t _ _ => hf t)
  have hlr : (l : ℝ) ≠ 0 := by positivity
  have hNr : (N : ℝ) ≠ 0 := by positivity
  simp only [uniformAverage, Fintype.card_fin, Fin.sum_univ_eq_sum_range f,
    Nat.cast_mul]
  calc
    _ ≤ (∑ t ∈ range (l * N), f t) / N :=
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)
    _ = _ := by field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qbf {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ e : ((j : Fin J) → P j) × Q,
    QaB P Q Qp u eligible L K W extra h gate keep e n
      ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) N / (N : ℂ)
theorem Qae.QfF
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qar L η d q) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qab E L
      let Q := Qaw Qp ⌊100 * Real.log L⌋₊
      let data := QaT h E W L eligible hL hW hE
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      let D := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖Qbf P Q Qp Qan
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => Qag Qp L)
        h (Qam h l b) keep N‖ ≤
        (l : ℝ) * ((3 * R) * ((l : ℝ) * (2 * M * Qad Qp)) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ))) / (2 * L * M) +
        ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * D +
        2 * (M : ℝ) / N * D := by
  obtain ⟨A, hA, hb⟩ := hprime.QfT hBr hint
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hb := hb h l hh hl E hE hEl W hW
  filter_upwards [hb, hprime.Qcj E W hW] with L hb hmass
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qab E L
  let Q := Qaw Qp ⌊100 * Real.log L⌋₊
  let data := QaT h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let D := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
  let active := fun d q => (d, q) ∈ data.pairs
  intro b N hN
  let F := Qbq P M Q Qp Qan active
    L K W (fun _ => Qag Qp L) h (Qam h l b) keep
  let B := (3 * R) * ((l : ℝ) * (2 * M * Qad Qp)) +
    ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
      Real.exp (-(2 * ⌊L⌋₊ : ℕ))
  have hNp : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  have hMp : 0 < M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have havg : uniformAverage (fun t : Fin N => ‖F t.val‖) ≤ (l : ℝ) * B := by
    have ht := hb hL η hη hηone eligible he b N hN
    exact (Qjh (fun t => ‖F t‖) (fun _ => norm_nonneg _) l N hl hNp).trans
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hp := Qbj E (L ^ (199 / 200 : ℝ)) W J
  have hd := Qbi E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, Qac (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  have hrow (n : ℕ) (_hn : 0 < n) :
      (∑ e : ((j : Fin J) → P j) × Q,
        ‖QaB P Q Qp Qan active L K W
          (fun _ => Qag Qp L) h (Qam h l b) keep e n
          ((n : ℤ) + Qa0 active h e)‖) ≤ D := by
    simp only [QdE]
    exact QiI P hp hd Q Qp Qan active L K W
      (fun _ => Qag Qp L) h (Qam h l b) keep
      (by linarith) (Real.exp_pos _).le (by linarith)
      (fun q _ => Qcf q) hV n
  have hstep (e : ((j : Fin J) → P j) × Q) :
      Qa0 active h e ≤ h * ⌊Real.exp (100 * L + 1)⌋₊ := by
    apply QiL h hη hηone
    intro d q hmem
    exact he d q (Qeu h E W L eligible hL hW hE d q hmem)
  have ht := Qeo (Qa0 active h)
    (fun e n => QaB P Q Qp Qan active L K W
      (fun _ => Qag Qp L) h (Qam h l b) keep e n
      ((n : ℤ) + Qa0 active h e)) F M
    (h * ⌊Real.exp (100 * L + 1)⌋₊) N hMp hNp L ((l : ℝ) * B) D
    (by linarith) (by dsimp [D, K]; positivity) hstep hrow
    (fun t => Qed P hp hd M Q Qp Qan active
      L K W (fun _ => Qag Qp L) h (Qam h l b)
      (Qdx h l b) keep t) havg
  simpa only [QdE, Qbf] using ht
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qb7 (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
      m = n + (h * q * d : ℕ) then
    (Qan q * centeredTuple d.primeFactors n : ℝ) *
      Qap n * Qap m
  else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qb8 {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) : ℂ :=
  positivePrefix (fun n => ∑ d ∈ Qat P, ∑ q ∈ R,
    Qb7 R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)
end TPC
end OAI
namespace OAI
namespace TPC
lemma QiO (L D h l M N : ℝ)
    (hL : 8 ≤ L) (hD0 : 0 ≤ D) (_hh0 : 0 ≤ h) (_hl0 : 0 ≤ l)
    (hD : D ≤ Real.exp (L / 4)) (hh : h ≤ Real.exp (L / 4))
    (hl : l ≤ Real.exp (L / 4))
    (hMlo : Real.exp (103 * L) ≤ M) (hMhi : M ≤ 2 * Real.exp (103 * L))
    (hN : Real.exp (106 * L) ≤ N) :
    l * D * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) +
        (h * Real.exp (100 * L + 1)) / M * D + 2 * M / N * D ≤
      3 * Real.exp (-L) := by
  have hMp : 0 < M := (Real.exp_pos _).trans_le hMlo
  have hNp : 0 < N := (Real.exp_pos _).trans_le hN
  have hfloor := Nat.lt_floor_add_one L
  have htail : Real.exp (-(2 * ⌊L⌋₊ : ℕ)) ≤ Real.exp (-(3 * L / 2)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hfirst : l * D * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) ≤ Real.exp (-L) := by
    calc
      _ ≤ Real.exp (L / 4) * Real.exp (L / 4) * Real.exp (-(3 * L / 2)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsecond : (h * Real.exp (100 * L + 1)) / M * D ≤ Real.exp (-L) := by
    calc
      _ ≤ (Real.exp (L / 4) * Real.exp (100 * L + 1)) /
          Real.exp (103 * L) * Real.exp (L / 4) := by gcongr
      _ = Real.exp (1 - 5 * L / 2) := by
        rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hfour : (4 : ℝ) ≤ Real.exp (L / 2) := by
    have hx := Real.add_one_le_exp (L / 2)
    linarith
  have hthird : 2 * M / N * D ≤ Real.exp (-L) := by
    calc
      _ ≤ 2 * (2 * Real.exp (103 * L)) / Real.exp (106 * L) * Real.exp (L / 4) := by gcongr
      _ = 4 * Real.exp (-11 * L / 4) := by
        rw [show 2 * (2 * Real.exp (103 * L)) = 4 * Real.exp (103 * L) by ring,
          mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
      _ ≤ Real.exp (L / 2) * Real.exp (-11 * L / 4) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le
      _ = Real.exp (-9 * L / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qer (L K T G R S M l δ : ℝ)
    (hL : L ≠ 0) (hM : M ≠ 0) :
    l * ((3 * R) * (l * (2 * M * S)) + (M * (2 * K * T) * G) * δ) /
        (2 * L * M) =
      3 * l ^ 2 * S * R / L + l * (K / L * G * T) * δ := by
  field_simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qae.QfE
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → Qar L η d q) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let Qp := Qab E L
      let Q := Qaw Qp ⌊100 * Real.log L⌋₊
      let data := QaT h E W L eligible hL hW hE
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ∀ b N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ‖Qbf P Q Qp Qan
        (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => Qag Qp L)
        h (Qam h l b) keep N‖ ≤
      3 * (l : ℝ) ^ 2 * Qad Qp * R / L + 3 * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := hprime.QfF hBr hint
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  have hb := hb h l hh hl E hE hEl W hW
  filter_upwards [hb, QfZ W hW,
    Qc1 h, Qc1 l,
    eventually_ge_atTop (212 : ℝ)] with L hb hrow hhsize hlsize hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qab E L
  let Q := Qaw Qp ⌊100 * Real.log L⌋₊
  let data := QaT h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let M := ⌈Real.exp (103 * L)⌉₊
  let D := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
  intro b N hN
  have hLp : 0 < L := by linarith
  have hMp : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
  have hMlo : Real.exp (103 * L) ≤ (M : ℝ) := Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ 2 * Real.exp (103 * L) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (103 * L) from (Real.exp_pos _).le)
    have he : 1 ≤ Real.exp (103 * L) := Real.one_le_exp (by linarith)
    dsimp only [M]
    linarith
  have hNlarge : Real.exp (106 * L) ≤ (N : ℝ) := by
    apply le_trans (Real.exp_le_exp.mpr ?_) hN
    have hp : L ^ 2 ≤ L ^ A := pow_le_pow_right₀ hL (by omega)
    nlinarith
  have herr := QiO L D h l M N (by linarith)
    (by dsimp [D, K]; positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hrow hhsize hlsize hMlo hMhi hNlarge
  have hf : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) ≤
      (h : ℝ) * Real.exp (100 * L + 1) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hboundary : ((h * ⌊Real.exp (100 * L + 1)⌋₊ : ℕ) : ℝ) / M * D ≤
      ((h : ℝ) * Real.exp (100 * L + 1)) / M * D := by
    gcongr
  have ht := hb hL η hη hηone eligible he b N hN
  have hnorm := Qer L K ((8 * W) ^ J)
    ((5 : ℝ) ^ (400 * Real.log L)) R (Qad Qp) M l
    (Real.exp (-(2 * ⌊L⌋₊ : ℕ))) hLp.ne' hMp.ne'
  change ‖Qbf P Q Qp Qan
    (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => Qag Qp L)
    h (Qam h l b) keep N‖ ≤ _
  change ‖Qbf P Q Qp Qan
    (fun d q => (d, q) ∈ data.pairs) L K W (fun _ => Qag Qp L)
    h (Qam h l b) keep N‖ ≤ _ at ht
  rw [hnorm] at ht
  change _ + _ + _ ≤ 3 * Real.exp (-L) at herr
  dsimp only [D] at herr hboundary
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QiN (bins : Finset ℤ) (C : ℤ → ℂ)
    (S V S₀ L l R ε : ℝ) (hS : 0 < S) (hV : 0 < V) (hL : 0 < L)
    (hS₀ : S * V / 2 ≤ S₀)
    (hC : ∀ j ∈ bins, ‖C j‖ ≤ 3 * l ^ 2 * S * R / L + 3 * ε) :
    ‖∑ j ∈ bins, C j‖ / S₀ ≤
      (6 * bins.card * l ^ 2 * R) / (L * V) + (6 * bins.card * ε) / (S * V) := by
  have hp : 0 < S * V / 2 := by positivity
  have hs : ‖∑ j ∈ bins, C j‖ ≤ bins.card * (3 * l ^ 2 * S * R / L + 3 * ε) := by
    calc
      _ ≤ ∑ j ∈ bins, ‖C j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ bins, (3 * l ^ 2 * S * R / L + 3 * ε) := sum_le_sum hC
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ ‖∑ j ∈ bins, C j‖ / (S * V / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hp hS₀
    _ ≤ (bins.card * (3 * l ^ 2 * S * R / L + 3 * ε)) / (S * V / 2) :=
      div_le_div_of_nonneg_right hs hp.le
    _ = _ := by field_simp; ring
lemma QiM (bins : Finset ℤ) (C : ℤ → ℂ)
    (S V S₀ L l R ε W : ℝ) (J : ℕ)
    (hS : 1 ≤ S) (hW : 1 ≤ W) (hV : W ^ J ≤ V) (hL : 0 < L)
    (hS₀ : S * V / 2 ≤ S₀) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hC : ∀ j ∈ bins, ‖C j‖ ≤ 3 * l ^ 2 * S * R / L + 3 * ε) :
    ‖∑ j ∈ bins, C j‖ / S₀ ≤
      (6 * bins.card * l ^ 2 / L) * (R / W ^ J) + 6 * bins.card * ε := by
  have hWp : 0 < W := by linarith
  have hVone : 1 ≤ V := (one_le_pow₀ hW).trans hV
  have hSV : 1 ≤ S * V := by nlinarith
  have hb := QiN bins C S V S₀ L l R ε
    (by linarith) (by linarith) hL hS₀ hC
  apply hb.trans
  have hfirst : (6 * bins.card * l ^ 2 * R) / (L * V) ≤
      (6 * bins.card * l ^ 2 / L) * (R / W ^ J) := by
    calc
      _ ≤ (6 * bins.card * l ^ 2 * R) / (L * W ^ J) := by
        gcongr
      _ = _ := by ring
  have hsecond : (6 * bins.card * ε) / (S * V) ≤ 6 * bins.card * ε :=
    div_le_self (by positivity) hSV
  exact add_le_add hfirst hsecond
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qae.QfJ
    (hprime : Qae) (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (_hL : 1 ≤ L) (η : ℝ), 0 < η →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let V := ∏ j, Qac (P j)
      W ^ J ≤ V ∧
        Qad (Qab E L) * V / 2 ≤
          QaR (Qat P) (Qab E L) L η := by
  filter_upwards [hprime.Qc0 E W hW,
    hprime.Qf2 E] with L hs hm
  intro hL η hη
  dsimp only
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := Qbj _ _ _ _
  have hd : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    Qbi _ _ _ _ (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hmass (j : Fin J) : W ≤ Qac (P j) := by
    simpa only [QbB, P, Qah] using (hs.2.2 j.val).2.1
  constructor
  · calc
      W ^ J = ∏ _j : Fin J, W := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by linarith) (fun j _ => hmass j)
  · have ht := (hm (Qat P) η hη (fun d hd =>
        QeF (Real.rpow_pos_of_pos (by linarith) _) hW
          (Qdv W L (by linarith) hL) hd)).1
    rw [QhU P hp hd] at ht
    have he : (∏ j, ∑ p ∈ P j, 1 / (p : ℝ)) = ∏ j, Qac (P j) := by
      simp only [QbB]
    rw [he] at ht
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def Qbr (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (N : ℕ) : ℂ :=
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let Qp := Qab E L
  let Q := Qaw Qp ⌊100 * Real.log L⌋₊
  let data := QaT h E W L eligible hL hW hE
  let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  Qbf P Q Qp Qan (fun d q => (d, q) ∈ data.pairs)
    L (Real.exp (4 * J)) W (fun _ => Qag Qp L)
    h (Qam h l b) keep N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QbR (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (N : ℕ) : ℂ :=
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let R := Qaw (Qab E L) ⌊100 * Real.log L⌋₊
  Qb8 P R eligible h (Qam h l b) N
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qhf (L η : ℝ) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1) :
    ((Qau L η).card : ℝ) ≤ 101 * L / η := by
  have hb := Qhe L η (by linarith) hη
  have hratio : 1 ≤ L / η := (one_le_div hη).mpr (by linarith)
  have he : 101 * L / η = 100 * L / η + L / η := by ring
  rw [he]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma bin_cutoff_ge (L η X : ℝ) (hη : 0 < η) (hX : 0 ≤ X)
    (j : ℤ) (hj : j ∈ Qau L η) :
    X ≤ X * Real.exp ((j : ℝ) * η) := by
  have hj0 : (0 : ℝ) ≤ j := by
    exact_mod_cast ((Qdf L η j hη).mp hj).1
  have he : 1 ≤ Real.exp ((j : ℝ) * η) := Real.one_le_exp (mul_nonneg hj0 hη.le)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hX
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def canonicalRawBin (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    QbR h l b E W L (Qbw L η j) ⌊T⌋₊
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qae.QfL
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
        (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
        (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E) (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
        (∀ j ∈ bins, ∀ d q, eligible j d q → Qar L η d q) →
      ∀ (b : ℕ) (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      let J := Qaa W L
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ‖∑ j ∈ bins, v j * Qbr h l b E W L (eligible j) hL hW hE (N j)‖ /
        QaR (Qat P) (Qab E L) L η ≤
        (6 * bins.card * (l : ℝ) ^ 2 / L) * (R / W ^ J) +
          6 * bins.card * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := hprime.QfE hBr hint
  refine ⟨A, hA, ?_⟩
  intro h l hh hl E hE hEl W hW
  filter_upwards [hb h l hh hl E hE hEl W hW,
    hprime.QfJ E W hW] with L hb hm
  intro hL η hη hηone bins eligible he b N v hN hv
  dsimp only
  let J := Qaa W L
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let S := Qad (Qab E L)
  let V := ∏ j, Qac (P j)
  let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hmass := hm hL η hη
  have hbound (j : ℤ) (hj : j ∈ bins) :
      ‖v j * Qbr h l b E W L (eligible j) hL hW hE (N j)‖ ≤
        3 * (l : ℝ) ^ 2 * S * R / L + 3 * Real.exp (-L) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖Qbr h l b E W L (eligible j) hL hW hE (N j)‖ :=
        mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
      _ = ‖Qbr h l b E W L (eligible j) hL hW hE (N j)‖ := one_mul _
      _ ≤ _ := hb hL η hη hηone (eligible j) (he j hj) b (N j) (hN j hj)
  exact QiM bins
    (fun j => v j * Qbr h l b E W L (eligible j) hL hW hE (N j))
    S V (QaR (Qat P) (Qab E L) L η)
    L l R (Real.exp (-L)) W J (Qdo _) hW hmass.1
    (by linarith) hmass.2 (by positivity) (Real.exp_pos _).le hbound
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
open scoped Classical
lemma QiQ (L W : ℝ) (J : ℕ) (l : ℕ) (B : ℝ)
    (hL : 0 < L) (hW : 0 < W) (_hB : 0 ≤ B)
    (hbins : B ≤ 101 * L / Real.exp (-(J : ℝ)))
    (hchoice : Real.exp 5 * ((2 * Real.exp 150) / Real.sqrt W) ≤ Real.exp (-1))
    (herr : L / Real.exp (-(J : ℝ)) * Real.exp (-L) ≤ Real.exp (-(J : ℝ))) :
    (6 * B * (l : ℝ) ^ 2 / L) *
      ((Real.exp 1 * (2 * (Real.exp (4 * J) *
        (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) +
      6 * B * Real.exp (-L) ≤
        (1212 * Real.exp 1 * (l : ℝ) ^ 2 + 606) * Real.exp (-(J : ℝ)) := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hratio : (2 * Real.exp 150 * Real.sqrt W) / W =
      (2 * Real.exp 150) / Real.sqrt W := by
    apply (div_eq_div_iff hW.ne' hs.ne').mpr
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hW.le]
  have hspec := Qid (2 * Real.exp 150) W J (by positivity) hW hchoice
  have hmain : (6 * B * (l : ℝ) ^ 2 / L) *
      ((Real.exp 1 * (2 * (Real.exp (4 * J) *
        (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) ≤
      1212 * Real.exp 1 * (l : ℝ) ^ 2 * Real.exp (-(J : ℝ)) := by
    calc
      _ ≤ (6 * (101 * L / Real.exp (-(J : ℝ))) * (l : ℝ) ^ 2 / L) *
          ((Real.exp 1 * (2 * (Real.exp (4 * J) *
            (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) := by
        gcongr
      _ = (1212 * Real.exp 1 * (l : ℝ) ^ 2) *
          (Real.exp (5 * J) * ((2 * Real.exp 150) / Real.sqrt W) ^ J) := by
        have he : Real.exp (5 * (J : ℝ)) =
            Real.exp (4 * J) * Real.exp (J : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hr : (Real.exp 1 * (2 * (Real.exp (4 * J) *
            (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J =
            2 * Real.exp 1 * Real.exp (4 * J) *
              ((2 * Real.exp 150) / Real.sqrt W) ^ J := by
          calc
            _ = (2 * Real.exp 1 * Real.exp (4 * J)) *
                ((2 * Real.exp 150 * Real.sqrt W) ^ J / W ^ J) := by ring
            _ = _ := by rw [← div_pow, hratio]
        rw [hr, he, Real.exp_neg]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hspec (by positivity)
  have herror : 6 * B * Real.exp (-L) ≤ 606 * Real.exp (-(J : ℝ)) := by
    calc
      _ ≤ 6 * (101 * L / Real.exp (-(J : ℝ))) * Real.exp (-L) := by gcongr
      _ = 606 * (L / Real.exp (-(J : ℝ)) * Real.exp (-L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left herr (by norm_num)
  nlinarith
theorem Qae.QfK
    (hprime : Qae) (hBr : Qaj) (hint : IntervalMoment) :
    ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ ∃ hW : 10 ≤ W,
      ∀ (h l : ℕ) (_hh : 0 < h) (_hl : 0 < l) (E : Finset ℕ)
        (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
        (_hEl : ∀ p, p.Prime → p ∣ l → p ∈ E),
      ∀ᶠ L : ℝ in atTop, ∀ hL : 1 ≤ L,
      let J := Qaa W L
      let η := Real.exp (-(J : ℝ))
      let bins := Qau L η
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → Qar L η d q) →
      ∀ (b : ℕ) (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      let P := Qah E (L ^ (199 / 200 : ℝ)) W J
      ‖∑ j ∈ bins, v j * Qbr h l b E W L (eligible j) hL
        (by linarith) hE (N j)‖ /
          QaR (Qat P) (Qab E L) L η ≤
        (1212 * Real.exp 1 * (l : ℝ) ^ 2 + 606) * Real.exp (-(J : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := hprime.QfL hBr hint
  obtain ⟨W, hW, hchoice⟩ := Qf4 (2 * Real.exp 150) (by positivity)
  refine ⟨A, W, hA, hW, ?_⟩
  intro h l hh hl E hE hEl
  have hWone : 1 ≤ W := by linarith
  filter_upwards [hb h l hh hl E hE hEl W hWone, QfG W hWone,
    eventually_ge_atTop (1 : ℝ)] with L hb herr hL
  intro hL'
  dsimp only
  intro eligible he b N v hN hv
  let J := Qaa W L
  let η := Real.exp (-(J : ℝ))
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (by
    dsimp only [J]
    exact neg_nonpos.mpr (Nat.cast_nonneg _))
  have hbound := hb hL' η hη hηone (Qau L η) eligible he b N v hN hv
  apply hbound.trans
  exact QiQ L W J l (Qau L η).card (by linarith)
    (by linarith) (Nat.cast_nonneg _) (Qhf L η hL hη hηone)
    hchoice herr
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma Qf6 (J : ℕ) (hJ : 1 ≤ J) :
    Real.exp (-(J : ℝ)) < Real.log 2 := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have he : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hi : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
    linarith
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    linarith
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ < (1 / 2 : ℝ) := by simpa only [Real.exp_neg] using hi
    _ ≤ _ := hl
lemma Qgi (Y T : ℝ) (hY : 2 ≤ Y) (hT : Real.exp Y ≤ T) :
    Real.exp (Y / 2) ≤ (⌊T⌋₊ : ℝ) := by
  let E := Real.exp (Y / 2)
  have hE : 2 ≤ E := by
    have he := Real.add_one_le_exp (Y / 2)
    dsimp only [E]
    linarith
  have hsq : E * E ≤ T := by
    calc
      _ = Real.exp Y := by
        dsimp only [E]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ T := hT
  have hf := Nat.lt_floor_add_one T
  change E ≤ _
  nlinarith
lemma Qgb (L X η : ℝ) (A : ℕ) (hL : 2 ≤ L)
    (hA : 1000 ≤ A) (hX : Real.exp (L ^ A) ≤ X) (hη : 0 < η)
    (j : ℤ) (hj : j ∈ Qau L η) :
    Real.exp (L ^ (1000 : ℝ)) ≤ X ∧
      Real.exp (L ^ A / 2) ≤ (⌊X * Real.exp ((j : ℝ) * η)⌋₊ : ℝ) := by
  have hLone : 1 ≤ L := by linarith
  have hAp : A ≠ 0 := by omega
  have hpow : L ^ (1000 : ℝ) ≤ L ^ A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hLone hA
  have hY : 2 ≤ L ^ A := hL.trans (le_self_pow₀ hLone hAp)
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  exact ⟨(Real.exp_le_exp.mpr hpow).trans hX,
    Qgi _ _ hY
      (hX.trans (bin_cutoff_ge L η X hη hXp.le j hj))⟩
theorem QfU (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ L ∧ 1 ≤ Qaa W L ∧
      0 < Real.exp (-(Qaa W L : ℝ)) ∧
      Real.exp (-(Qaa W L : ℝ)) < Real.log 2 ∧
      ∀ (A : ℕ), 1000 ≤ A → ∀ (X : ℝ), Real.exp (L ^ A) ≤ X →
        Real.exp (L ^ (1000 : ℝ)) ≤ X ∧
        ∀ j ∈ Qau L (Real.exp (-(Qaa W L : ℝ))),
          Real.exp (L ^ A / 2) ≤
            (⌊X * Real.exp ((j : ℝ) * Real.exp (-(Qaa W L : ℝ)))⌋₊ : ℝ) := by
  filter_upwards [Qc2 W hW, eventually_ge_atTop (2 : ℝ)]
    with L hJ hL
  refine ⟨hL, hJ, Real.exp_pos _, Qf6 _ hJ, ?_⟩
  intro A hA X hX
  have hLone : 1 ≤ L := by linarith
  have hpow : L ^ (1000 : ℝ) ≤ L ^ A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hLone hA
  refine ⟨(Real.exp_le_exp.mpr hpow).trans hX, ?_⟩
  intro j hj
  exact (Qgb L X _ A hL hA hX (Real.exp_pos _) j hj).2
end TPC
end OAI
open Finset Filter OAI.TPC
open scoped Classical
set_option maxHeartbeats 920000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro hb hp
  have hBr : Qaj := by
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
  have hz : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1.matrix_bound_exists = (fun (h l:ℕ) (E:Finset ℕ) (W L:ℝ) (eligible:ℕ→ℕ→Prop) (A:ℕ) (B:ℝ) =>
    let J := Qaa W L
    let P := Qah E (L ^ (199 / 200 : ℝ)) W J
    let Qp := Qab E L
    let Q := Qaw Qp ⌊100 * Real.log L⌋₊
    let pairs := QbA P Qp ⌊100 * Real.log L⌋₊ eligible
    let weight := Qa8 Q Qan
      (fun d q => (d, q) ∈ pairs) (Qaf Qp)
      (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
      (fun _ => Qag Qp L) h
      (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ pairs) z)
    ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
    ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
    uniformAverage (fun x : Fin N => QaV
      (shiftMatrix (QbW (P := P) ⌈Real.exp (103 * L)⌉₊)
        (Qao Q (fun d => ∏ j, (d j).val) h)
        (QaL Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤ B) := by
    funext h l E W L eligible A B
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1.matrix_bound_exists h l E W L eligible A B
      (@liouville) rfl
      (@QaF) rfl
      (@positivePrefix) rfl
      (@ModFivePrime) rfl
      (@QaY) rfl
      (@Qbt) rfl
      (@uniformAverage) rfl
      (@QaQ) rfl
      (@Qal) rfl
      (@QaH) rfl
      (@Qab) rfl
      (@Qad) rfl
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@SignedStep.divisor) rfl
      (@Qay) rfl
      (@reverseWord) rfl
      (@PositiveWord) rfl
      (@WordVertex) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@Qcd) rfl
      (@QbZ) rfl
      (@Qca) rfl
      (@ProhibitedSite) rfl
      (@Qac) rfl
      (@Qau) rfl
      (@QaR) rfl
      (@Qaa) rfl
      (@centeredTuple) rfl
      (@paddingDensity) rfl
      (@integerEdgeKeep) rfl
      (@Qai) rfl
      (@Qat) rfl
      (@Qaw) rfl
      (@QbA) rfl
      (@Qah) rfl
      (@QaV) rfl
      (@shiftMatrix) rfl
      (@Qba) rfl
      (@Qao) rfl
      (@Qak) rfl
      (@Qbc) rfl
      (@Qaf) rfl
      (@Qan) rfl
      (@Qag) rfl
      (@QbP) rfl
      (@Qbw) rfl
      (@Qap) rfl
      (@QaD) rfl
      (@vertexIndicator) rfl
      (@QaL) rfl
      (@Qa8) rfl
      (@QbW) rfl
      (@Qam) rfl
      (@QaB) rfl
      (@Qbf) rfl
      (@Qb7) rfl
      (@Qb8) rfl
      (@QbR) rfl
      (@canonicalRawBin) rfl
  have hrepr : Classical.choose OMA.R_oeis_a349229_R1_H4_R1.binData_exists = (fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
    let J := Qaa W L
    let P := Qah E (L ^ (199 / 200 : ℝ)) W J
    let Q := Qab E L
    (∑ j ∈ Qau L η, canonicalRawBin h l b E W L η X j,
     QaR (Qat P) Q L η,
     Qad Q * ∏ i, Qac (P i))) := by
    funext h l b E W L η X
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1.binData_exists h l b E W L η X
      (@liouville) rfl
      (@QaF) rfl
      (@positivePrefix) rfl
      (@ModFivePrime) rfl
      (@QaY) rfl
      (@Qbt) rfl
      (@QaQ) rfl
      (@Qal) rfl
      (@QaH) rfl
      (@Qab) rfl
      (@Qad) rfl
      (@Qac) rfl
      (@Qau) rfl
      (@QaR) rfl
      (@Qaa) rfl
      (@centeredTuple) rfl
      (@Qat) rfl
      (@Qaw) rfl
      (@Qah) rfl
      (@Qan) rfl
      (@QbP) rfl
      (@Qbw) rfl
      (@Qap) rfl
      (@Qam) rfl
      (@Qb7) rfl
      (@Qb8) rfl
      (@QbR) rfl
      (@canonicalRawBin) rfl
  have hr : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1.retained_exists = (fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
    let J := Qaa W L
    let P := Qah E (L ^ (199 / 200 : ℝ)) W J
    let Qp := Qab E L
    let Q := Qaw Qp ⌊100 * Real.log L⌋₊
    ∑ j ∈ Qau L η,
      let T := X * Real.exp ((j : ℝ) * η)
      let R := QbA P Qp ⌊100 * Real.log L⌋₊ (Qbw L η j)
      let keep := fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ R) z
      ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
        Qbf P Q Qp Qan (fun d q => (d, q) ∈ R)
          L (Real.exp (4 * J)) W (fun _ => Qag Qp L)
          h (Qam h l b) keep ⌊T⌋₊) := by
    funext h l b E W L η X
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1.retained_exists h l b E W L η X
      (@liouville) rfl
      (@QaF) rfl
      (@positivePrefix) rfl
      (@ModFivePrime) rfl
      (@QaY) rfl
      (@Qbt) rfl
      (@QaQ) rfl
      (@Qal) rfl
      (@QaH) rfl
      (@Qab) rfl
      (@Qad) rfl
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@SignedStep.divisor) rfl
      (@Qay) rfl
      (@reverseWord) rfl
      (@PositiveWord) rfl
      (@WordVertex) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@Qcd) rfl
      (@QbZ) rfl
      (@Qca) rfl
      (@ProhibitedSite) rfl
      (@Qac) rfl
      (@Qau) rfl
      (@QaR) rfl
      (@Qaa) rfl
      (@centeredTuple) rfl
      (@paddingDensity) rfl
      (@integerEdgeKeep) rfl
      (@Qat) rfl
      (@Qaw) rfl
      (@QbA) rfl
      (@Qah) rfl
      (@Qak) rfl
      (@Qbc) rfl
      (@Qaf) rfl
      (@Qan) rfl
      (@Qag) rfl
      (@QbP) rfl
      (@Qbw) rfl
      (@Qap) rfl
      (@QaD) rfl
      (@Qam) rfl
      (@QaB) rfl
      (@Qbf) rfl
      (@Qb7) rfl
      (@Qb8) rfl
      (@QbR) rfl
      (@canonicalRawBin) rfl
  try dsimp only
  rw [hz,hr,hrepr]
  intro hmatrix
  obtain ⟨A,W,hA,hW,hs⟩ := hP.QfK hBr hmatrix
  have hWone : 1 ≤ W := by linarith
  refine ⟨A,W,hA,hW,?_⟩
  intro h l _ hh
  have hl : 0 < l := NeZero.pos l
  let E := (h * l).primeFactors
  have hE : ∀ p, p.Prime → p ∣ h → p ∈ E := by
    intro p hp hph
    exact Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_left hph l, (Nat.mul_pos hh hl).ne'⟩
  have hEl : ∀ p, p.Prime → p ∣ l → p ∈ E := by
    intro p hp hpl
    exact Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_right hpl h, (Nat.mul_pos hh hl).ne'⟩
  let Cs : ℝ := 1212 * Real.exp 1 * (l : ℝ) ^ 2 + 606
  refine ⟨Cs,by unfold Cs; positivity,?_⟩
  filter_upwards [hs h l hh hl E hE hEl, QfU W (by linarith),
    eventually_ge_atTop (101 : ℝ)] with L hs hw hlarge
  intro X hX b
  have hL : 1 ≤ L := by linarith
  let J := Qaa W L
  let η := Real.exp (-(J : ℝ))
  let P := Qah E (L ^ (199 / 200 : ℝ)) W J
  let Q := Qab E L
  let S := Qad Q
  let V := ∏ i, Qac (P i)
  let M := S * V
  let S₀ := QaR (Qat P) Q L η
  let bins := Qau L η
  let eligible := Qbw L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let N := fun j : ℤ => ⌊T j⌋₊
  let v := fun j : ℤ => (N j : ℂ) / (T j : ℂ)
  let raw := ∑ j ∈ bins, v j * QbR h l b E W L (eligible j) (N j)
  let retained := ∑ j ∈ bins,
    v j * Qbr h l b E W L (eligible j) hL hWone hE (N j)
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hwindow := hw.2.2.2.2 A hA X hX
  have hN (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hwindow.2 j hj)
  have hv : ∀ j ∈ bins, ‖v j‖ ≤ 1 := by
    intro j _
    exact Qgh (T j) (mul_pos hXpos (Real.exp_pos _))
  have he : ∀ j ∈ bins, ∀ d q, eligible j d q → Qar L η d q := by
    intro j hj d q hdq
    exact Qg9 L η hη j hj d q hdq
  exact hs hL eligible he b N v (hN A le_rfl) hv
