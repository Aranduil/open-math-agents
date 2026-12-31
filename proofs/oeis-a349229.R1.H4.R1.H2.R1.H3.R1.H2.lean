import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
@[simp] lemma finThree_a : (2:Fin 3) ≠ 0 := by decide
@[simp] lemma finThree_b : (2:Fin 3) ≠ 1 := by decide
@[simp] lemma finThree_c : (1:Fin 3) ≠ 0 := by decide
@[simp] lemma finThree_d : (0:Fin 3) ≠ 1 := by decide
namespace OAI
open scoped BigOperators
namespace TPC
noncomputable def liouville (n : ℕ) : ℂ := ArithmeticFunction.liouville n
def z0 (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
@[simp] theorem z1 {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  have h : (ArithmeticFunction.liouville n) ^ 2 = (1 : ℤ) := by
    rw [ArithmeticFunction.liouville_apply hn, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  unfold liouville
  exact_mod_cast h
theorem z2 : z0 liouville := by
  intro n hn
  have hs : ‖liouville n‖ ^ 2 = 1 := by
    rw [← norm_pow, z1 hn.ne', norm_one]
  nlinarith [norm_nonneg (liouville n)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z4 (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun U => ∏ p ∈ U, p)
lemma z5 (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (fun U : Finset ℕ => ∏ p ∈ U, p) S.powerset := by
  intro U hU V hV heq
  have hU' : U ⊆ S := mem_powerset.mp hU
  have hV' : V ⊆ S := mem_powerset.mp hV
  have hprimeU : ∀ p ∈ U, Nat.Prime p := fun p hp => hS p (hU' hp)
  have hprimeV : ∀ p ∈ V, Nat.Prime p := fun p hp => hS p (hV' hp)
  have hfactors := congrArg Nat.primeFactors heq
  simpa only [Nat.primeFactors_prod hprimeU, Nat.primeFactors_prod hprimeV] using hfactors
lemma z6 (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ z4 S) : 0 < u := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  exact prod_pos (fun p hp => (hS p ((mem_powerset.mp hU) hp)).pos)
lemma z7 (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ} (hu : u ∈ z4 S) : u.primeFactors ⊆ S := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hu
  have hUS : U ⊆ S := mem_powerset.mp hU
  rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp))]
  exact hUS
theorem z8 (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℝ) :
    (∑ u ∈ z4 S, (∏ p ∈ u.primeFactors, w p) / (u : ℝ)) =
      ∏ p ∈ S, (1 + w p / (p : ℝ)) := by
  unfold z4
  rw [sum_image (z5 S hS)]
  calc
    _ = ∑ U ∈ S.powerset, ∏ p ∈ U, (w p / (p : ℝ)) := by
      apply sum_congr rfl
      intro U hU
      have hUS : U ⊆ S := mem_powerset.mp hU
      rw [Nat.primeFactors_prod (fun p hp => hS p (hUS hp)), Nat.cast_prod,
        prod_div_distrib]
    _ = _ := (prod_one_add S).symm
end TPC
end OAI
namespace OAI
namespace TPC
open scoped BigOperators
def z9 (u : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ v ∈ Finset.range Y, u (v + 1)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def z10 {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) (r : ZMod D) : ℕ :=
  ∑ j ∈ Finset.range N, if A + (j : ZMod D) = r then 1 else 0
lemma z11 {D : ℕ} [NeZero D] (A : ZMod D) (M N : ℕ) (r : ZMod D) :
    z10 A (M + N) r = z10 A M r + z10 (A + (M : ZMod D)) N r := by
  unfold z10
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]
lemma z12 {D : ℕ} [NeZero D] (A r : ZMod D) :
    z10 A D r = 1 := by
  unfold z10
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
lemma z13 {D : ℕ} [NeZero D] (A r : ZMod D) (k : ℕ) :
    z10 A (D * k) r = k := by
  induction k with
  | zero => simp [z10]
  | succ k ih =>
      rw [Nat.mul_succ, z11, ih, z12]
lemma z14 {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ)
    (hN : N ≤ D) : z10 A N r = if (r - A).val < N then 1 else 0 := by
  unfold z10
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
theorem z15 {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    z10 A N r = N / D + if (r - A).val < N % D then 1 else 0 := by
  have hsplit := z11 A (D * (N / D)) (N % D) r
  have hN : D * (N / D) + N % D = N := Nat.div_add_mod N D
  rw [hN, z13] at hsplit
  simpa only [Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    z14 A r (N % D) (Nat.le_of_lt (Nat.mod_lt N (NeZero.pos D)))] using hsplit
theorem z16 {D : ℕ} [NeZero D] (A r : ZMod D) (N : ℕ) :
    |(z10 A N r : ℝ) - (N : ℝ) / D| ≤ 1 := by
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
  rw [z15, Nat.cast_add, hquot]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> rw [abs_le] <;>
    constructor <;> linarith
noncomputable def z17 {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (r : ZMod D) : ℝ := (z10 A N r : ℝ) / N
lemma z18 {D : ℕ} [NeZero D] (A r : ZMod D)
    (N : ℕ) (hN : 0 < N) : |z17 A N r - 1 / (D : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have heq : z17 A N r - 1 / (D : ℝ) =
      ((z10 A N r : ℝ) - (N : ℝ) / D) / N := by
    unfold z17
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (z16 A r N) hN'.le
noncomputable def z19 {D : ℕ} [NeZero D] (A : ZMod D) (N : ℕ) : ℝ :=
  (∑ r : ZMod D, |z17 A N r - 1 / (D : ℝ)|) / 2
theorem z20 {D : ℕ} [NeZero D] (A : ZMod D)
    (N : ℕ) (hN : 0 < N) : z19 A N ≤ (D : ℝ) / (2 * N) := by
  unfold z19
  have hsum : (∑ r : ZMod D, |z17 A N r - 1 / (D : ℝ)|) ≤
      (D : ℝ) / N := by
    calc
      (∑ r : ZMod D, |z17 A N r - 1 / (D : ℝ)|) ≤
          ∑ _r : ZMod D, 1 / (N : ℝ) :=
        Finset.sum_le_sum (fun r _ => z18 A r N hN)
      _ = (D : ℝ) / N := by simp [ZMod.card, nsmul_eq_mul, div_eq_mul_inv]
  have := div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)
  convert! this using 1
  ring
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
noncomputable def z21 {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  (∑ x, |f x - g x|) / 2
noncomputable def z22 {α β : Type*} [Fintype α]
    (K : α → β → ℝ) (f : α → ℝ) (y : β) : ℝ :=
  ∑ x, f x * K x y
lemma z23 {α : Type*} [Fintype α]
    (f g u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    |(∑ x, f x * u x) - ∑ x, g x * u x| ≤ 2 * z21 f g := by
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
    _ = 2 * z21 f g := by unfold z21; ring
noncomputable def z24 {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : ℝ :=
  (∑ j, if F x j = y then (1 : ℝ) else 0) / Fintype.card J
instance z25 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
noncomputable def z26 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) : ℝ :=
  z17 A N ((ZMod.prodEquivPi s hcop).symm r)
noncomputable def z27 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    (_r : ∀ i, ZMod (s i)) : ℝ := 1 / (∏ i, s i : ℕ)
lemma z28 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (r : ∀ i, ZMod (s i)) :
    z26 s hcop A N r =
      (∑ j ∈ Finset.range N,
        if ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r
          then (1 : ℝ) else 0) / N := by
  unfold z26 z17 z10
  rw [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have heq : A + (j : ZMod (∏ i, s i)) = (ZMod.prodEquivPi s hcop).symm r ↔
      ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))) = r :=
    (ZMod.prodEquivPi s hcop).toEquiv.eq_symm_apply
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, heq]
lemma z29 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ)
    [∀ i, NeZero (s i)] (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) :
    z21 (z26 s hcop A N) (z27 s) =
      z19 A N := by
  unfold z21 z26 z27 z19
  congr 1
  exact (ZMod.prodEquivPi s hcop).symm.toEquiv.sum_comp
    (fun z => |z17 A N z - 1 / (∏ i, s i : ℕ)|)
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
noncomputable def z30 (μ : FiniteLaw α) (E : α → Prop) : ℝ := by
  classical
  exact μ.average (fun x => if E x then 1 else 0)
lemma z31 (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.average f := sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hf x))
lemma z32 (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
@[simp] lemma z33 (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
lemma z34 (μ : FiniteLaw α) (f : ι → α → ℝ) :
    μ.average (fun x => ∑ i, f i x) = ∑ i, μ.average (f i) := by
  simp only [average, mul_sum]
  rw [sum_comm]
lemma z35 (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.average (fun x => f x * c) = μ.average f * c := by
  simp only [average, mul_assoc, sum_mul]
lemma z36 (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 = μ.average (fun x => μ.average (fun y => f x * f y)) := by
  simp only [average, pow_two, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring
noncomputable def product (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, μ.total, ν.total]
noncomputable def z38 [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma z39 [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (z38 μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, z38, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma z40 (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.z30 E := by
  classical
  apply μ.z31
  intro x
  split_ifs <;> norm_num
lemma z41 (μ : FiniteLaw α) (E : α → Prop) : μ.z30 E ≤ 1 := by
  classical
  apply (μ.z32 (g := fun _ => 1) ?_).trans_eq (μ.z33 1)
  intro x
  split_ifs <;> norm_num
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z42 (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  have hsub : P ⊆ Ioo 1 (P.sup id + 1) := by
    intro p hp
    exact mem_Ioo.mpr ⟨by have := hP p hp; omega,
      Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  calc
    _ ≤ ∑ p ∈ Ioo 1 (P.sup id + 1), ((p : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 := by
      have hh := sum_Ioo_inv_sq_le (α := ℝ) 1 (P.sup id + 1)
      norm_num at hh
      exact hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical Topology
def z43 (one : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1
noncomputable def z44 (one : Bool) : ℝ := if one then 1 / 4 else 3 / 4
noncomputable def z45 (one : Bool) (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter (z43 one)
noncomputable def z46 (one : Bool) (p : ℕ) : ℝ :=
  if z43 one p then Real.log p else 0
noncomputable def z47 (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ Icc 0 ⌊x⌋₊, z46 one p
noncomputable def z48 (E : Finset ℕ) (one : Bool) (x : ℝ) : Finset ℕ :=
  z45 one x \ E
noncomputable def z49 (E : Finset ℕ) (one : Bool) (x : ℝ) : ℝ :=
  ∑ p ∈ z48 E one x, Real.log p
def z50 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |z47 one x - z44 one * x| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))
lemma z51 (one : Bool) (x : ℝ) :
    z47 one x = ∑ p ∈ z45 one x, Real.log p := by
  simp [z47, z45, z46, sum_filter]
lemma z52 {one : Bool} {x : ℝ} (hx : 0 ≤ x) {p : ℕ}
    (hp : p ∈ z45 one x) : (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_Icc.mp (mem_filter.mp hp).1).2
lemma z53 (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
lemma z54 (E : Finset ℕ) (one : Bool) (x : ℝ) :
    |z49 E one x - z47 one x| ≤
      ∑ p ∈ E, Real.log p := by
  rw [z51]
  have he : z49 E one x -
      (∑ p ∈ z45 one x, Real.log p) =
      -(∑ p ∈ z45 one x ∩ E, Real.log p) := by
    unfold z49 z48
    have hs := sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ))
      (inter_subset_left : z45 one x ∩ E ⊆ z45 one x)
    rw [sdiff_inter_self_left] at hs
    linarith
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg (fun p _ => z53 p))]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => z53 p)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def z55 (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n
theorem z56 (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (z55 c b - α * b) -
      f a * (z55 c a - α * a) -
      ∫ t in a..b, deriv f t * (z55 c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * z55 c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * z55 c b - f a * z55 c a -
      ∫ t in a..b, deriv f t * z55 c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (z55 c t - α * t)) =
      (∫ t in a..b, deriv f t * z55 c t) -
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
lemma z57 {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
    μ.z30 (fun x => ¬E x) = 1 - μ.z30 E := by
  have hsum : μ.z30 E + μ.z30 (fun x => ¬E x) = 1 := by
    unfold z30 average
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
noncomputable def z58 {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
@[simp] lemma z59 {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    z58 (fun _ : α => c) = c := by simp [z58]
lemma z60 {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : z58 (fun x => f (e x)) = z58 f := by
  unfold z58
  rw [e.sum_comp, Fintype.card_congr e]
lemma z61 {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    z58 (fun x : α × β => f x.1 x.2) =
      z58 (fun x => z58 (f x)) := by
  unfold z58
  rw [Fintype.sum_prod_type', Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div]
  congr 1
  ring
lemma z62 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (S : Finset ι)
    (f : (∀ i : S, β i) → ℝ) :
    z58 (fun x : ∀ i, β i => f (fun i : S => x i)) = z58 f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) β
  calc
    _ = z58 (fun x : (∀ i : S, β i) × (∀ i : {i // i ∉ S}, β i) => f x.1) :=
      z60 e (fun x => f x.1)
    _ = z58 f := by
      rw [z61 (fun (x : ∀ i : S, β i)
        (_y : ∀ i : {i // i ∉ S}, β i) => f x)]
      simp only [z59]
lemma z63 {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |z58 f| ≤ 1 := by
  unfold z58
  rw [abs_div, show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    |∑ x, f x| / (Fintype.card α : ℝ) ≤
        (∑ x, |f x|) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (∑ _x : α, (1 : ℝ)) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hf x)) (Nat.cast_nonneg _)
    _ ≤ 1 := by simp [div_self_le_one]
lemma z64 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, z26 s hcop A N r * F r) =
      z58 (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) := by
  simp_rw [z28, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold z58
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => F (ZMod.prodEquivPi s hcop (A + (j : ZMod (∏ i, s i))))) N).symm
lemma z65 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (F : (∀ i, ZMod (s i)) → ℝ) :
    (∑ r, z27 s r * F r) = z58 F := by
  unfold z27 z58
  rw [← Finset.mul_sum]
  simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  ring
theorem z66 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) (hN : 0 < N)
    (F : (∀ i, ZMod (s i)) → ℝ) (hF : ∀ r, |F r| ≤ 1) :
    |z58 (fun j : Fin N =>
        F (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))))) -
      z58 F| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  have h := z23 (z26 s hcop A N) (z27 s) F hF
  rw [z64, z65] at h
  calc
    _ ≤ 2 * z21 (z26 s hcop A N) (z27 s) := h
    _ = 2 * z19 A N := by rw [z29]
    _ ≤ 2 * ((∏ i, s i : ℕ) / (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (z20 A N hN) (by norm_num)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev z67 (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z68 (c x : ℝ) (hc : 0 < c) (hx : 1 < x) :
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
lemma z69 (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hh := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith
theorem z50.log_error (hP : z50) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |z47 one x - z44 one * x| ≤ K * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := hP
  refine ⟨24 * C / c ^ 4, by positivity, fun one x hx => ?_⟩
  apply (h one x hx).trans
  have hh := mul_le_mul_of_nonneg_left (z68 c x hc (by linarith))
    (mul_nonneg hC (by linarith : 0 ≤ x))
  convert! hh using 1
  ring
theorem z50.z70 (hP : z50) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
      |z49 E one x - z44 one * x| ≤
        K * x / Real.log x ^ 2 := by
  obtain ⟨K, hK, h⟩ := hP.log_error
  let D : ℝ := ∑ p ∈ E, Real.log p
  have hD : 0 ≤ D := sum_nonneg (fun p _ => z53 p)
  refine ⟨K + 2 * D, by positivity, fun one x hx => ?_⟩
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hd : D ≤ 2 * D * x / Real.log x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    have hh := mul_le_mul_of_nonneg_left (z69 x (by linarith)) hD
    nlinarith [hh]
  calc
    _ ≤ |z47 one x - z44 one * x| + D := by
      calc
        _ = |(z47 one x - z44 one * x) +
            (z49 E one x - z47 one x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (z54 E one x)
    _ ≤ K * x / Real.log x ^ 2 + 2 * D * x / Real.log x ^ 2 :=
      add_le_add (h one x hx) hd
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def z71 (x : ℝ) : ℝ := x⁻¹ / Real.log x
lemma z72 {x : ℝ} (hx : 1 < x) :
    HasDerivAt z71
      (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hh := (hasDerivAt_inv hx0).div (Real.hasDerivAt_log hx0) hl0
  convert! hh using 1
  · field_simp
    ring
lemma z73 (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |z71 x * E| ≤ K / Real.log x := by
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [abs_mul, abs_of_nonneg (by unfold z71; positivity)]
  calc
    _ ≤ z71 x * (K * x / Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_left hE (by unfold z71; positivity)
    _ = K / Real.log x ^ 3 := by unfold z71; field_simp
    _ ≤ K / Real.log x := by
      apply div_le_div_of_nonneg_left hK hlp
      nlinarith [sq_nonneg (Real.log x - 1)]
lemma z74 (K x E : ℝ) (hK : 0 ≤ K)
    (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hE : |E| ≤ K * x / Real.log x ^ 2) :
    |deriv z71 x * E| ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlp : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(z72 hx).deriv, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ ((Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) *
        (K * x / Real.log x ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 2 * K * (x⁻¹ / Real.log x ^ 2) := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < x * Real.log x ^ 4)).mp
      field_simp
      nlinarith [sq_nonneg (Real.log x - 1), mul_nonneg hK (sq_nonneg (Real.log x - 1))]
theorem z75 (c : ℕ → ℝ) (α K a b : ℝ) (hK : 0 ≤ K)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b)
    (hE : ∀ x ∈ Set.Icc a b,
      |z55 c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, z71 n * c n) -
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
  have hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ z71 x :=
    fun x hx => (z72 (hx1 x hx)).differentiableAt
  have hxn : ∀ x ∈ Set.Icc a b, x ≠ 0 :=
    fun x hx => (zero_lt_one.trans (hx1 x hx)).ne'
  have hln : ∀ x ∈ Set.Icc a b, Real.log x ≠ 0 :=
    fun x hx => (Real.log_pos (hx1 x hx)).ne'
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  have hdf : ContinuousOn (deriv z71) (Set.Icc a b) := by
    apply ContinuousOn.congr (f := fun x => -(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2))
    · exact (hclog.add continuousOn_const).neg.div
        ((continuousOn_id.pow 2).mul (hclog.pow 2))
        (fun x hx => mul_ne_zero (pow_ne_zero 2 (hxn x hx)) (pow_ne_zero 2 (hln x hx)))
    · intro x hx
      exact (z72 (hx1 x hx)).deriv
  have hAbel := z56 c α a b ha0.le hab z71 hf hdf
  rw [show (∫ t in a..b, z71 t) =
      Real.log (Real.log b) - Real.log (Real.log a) from
    integral_inv_div_log ha1 hb1] at hAbel
  have hg : IntervalIntegrable (fun x : ℝ => 2 * K * (x⁻¹ / Real.log x ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    exact ((continuousOn_id.inv₀ hxn).div (hclog.pow 2)
      (fun x hx => pow_ne_zero 2 (hln x hx))).const_mul (2 * K)
  have hi : |∫ x in a..b, deriv z71 x * (z55 c x - α * x)| ≤
      2 * K / Real.log a := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Real.norm_eq_abs]
        exact z74 K x _ hK (hx1 x ⟨hx.1.le, hx.2⟩)
          (hlx x ⟨hx.1.le, hx.2⟩) (hE x ⟨hx.1.le, hx.2⟩))) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq ha1 hb1] at hbound
    apply hbound.trans
    have hbnonneg : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb1).le
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * K) hbnonneg]
  have hA := z73 K a _ hK ha0 hla (hE a ⟨le_rfl, hab⟩)
  have hB := z73 K b _ hK (zero_lt_one.trans hb1)
    (hlx b ⟨hab, le_rfl⟩) (hE b ⟨hab, le_rfl⟩)
  have hBA : K / Real.log b ≤ K / Real.log a :=
    div_le_div_of_nonneg_left hK hlap (Real.log_le_log ha0 hab)
  rw [hAbel]
  calc
    _ ≤ |z71 b * (z55 c b - α * b)| +
        |z71 a * (z55 c a - α * a)| +
        |∫ t in a..b, deriv z71 t * (z55 c t - α * t)| :=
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
theorem z76 (c : ℕ → ℝ) (α K F D a b : ℝ)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hsize : ∀ x ∈ Set.Icc a b, |f x| ≤ F / x)
    (hdsize : ∀ x ∈ Set.Icc a b, |deriv f x| ≤ D / x ^ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |z55 c x - α * x| ≤ K * x / Real.log x ^ 2) :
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
      |f x * (z55 c x - α * x)| ≤ F * K / Real.log a := by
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
      |deriv f x * (z55 c x - α * x)| ≤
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
  have hi : |∫ x in a..b, deriv f x * (z55 c x - α * x)| ≤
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
  rw [z56 c α a b ha0.le hab f hf hdf]
  calc
    _ ≤ |f b * (z55 c b - α * b)| +
        |f a * (z55 c a - α * a)| +
        |∫ t in a..b, deriv f t * (z55 c t - α * t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) (le_refl _))
    _ ≤ F * K / Real.log a + F * K / Real.log a + D * K / Real.log a :=
      add_le_add (add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound a ⟨le_rfl, hab⟩)) hi
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z77 (p : ℕ) (t : ℝ) : ℝ :=
  1 - 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4))
noncomputable def z78 (Q : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ Q, z77 p t
noncomputable def z79 (Q : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / p
lemma z80 (x : ℝ) : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ 2 := by
  constructor <;> linarith [Real.cos_le_one x, Real.neg_one_le_cos x]
lemma z81 (p : ℕ) (hp : 2 ≤ p) (t : ℝ) :
    7 / 15 ≤ z77 p t ∧ z77 p t ≤ 1 := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < 5 * ((p : ℝ) + 4) := by positivity
  have hb := z80 (t * Real.log p)
  unfold z77
  constructor
  · have hh : 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4)) ≤ 8 / 15 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith
    linarith
  · have hh : 0 ≤ 8 * (1 - Real.cos (t * Real.log p)) / (5 * ((p : ℝ) + 4)) :=
      div_nonneg (mul_nonneg (by norm_num) hb.1) hd.le
    linarith
lemma z82 (p : ℕ) (hp : 2 ≤ p) (u : ℝ) (hu2 : u ≤ 2) :
    u / p - u / ((p : ℝ) + 4) ≤ 8 / (p : ℝ) ^ 2 := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (p : ℝ) ^ 2 * ((p : ℝ) + 4))).mp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hu2 hpr.le]
theorem z83 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    z78 Q t ≤ Real.exp (64 / 5) *
      Real.exp (-(8 / 5 : ℝ) * z79 Q t) := by
  have hfirst : z78 Q t ≤
      Real.exp (-(8 / 5 : ℝ) * ∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)) := by
    calc
      _ ≤ ∏ p ∈ Q, Real.exp (-(8 / 5 : ℝ) *
          ((1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4))) := by
        apply Finset.prod_le_prod
        · intro p hp
          linarith [(z81 p (hQ p hp) t).1]
        · intro p hp
          have hh := Real.add_one_le_exp (-(8 / 5 : ℝ) *
            ((1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)))
          unfold z77
          convert! hh using 1
          field_simp
          ring
      _ = _ := by rw [← Real.exp_sum]; congr 1; rw [mul_sum]
  have hdiff : z79 Q t -
      (∑ p ∈ Q, (1 - Real.cos (t * Real.log p)) / ((p : ℝ) + 4)) ≤ 8 := by
    unfold z79
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ Q, 8 / (p : ℝ) ^ 2 := sum_le_sum (fun p hp =>
        z82 p (hQ p hp) _
          (z80 _).2)
      _ = 8 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ 8 := by linarith [z42 Q hQ]
  apply hfirst.trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
theorem z84 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (L C t : ℝ) (hL : 0 ≤ L)
    (hprime : (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤ z79 Q t) :
    z78 Q t ≤ Real.exp ((8 / 5 : ℝ) * C + 64 / 5) *
      (1 + L * |t|) ^ (-6 / 5 : ℝ) := by
  apply (z83 Q hQ t).trans
  have hx : 0 < 1 + L * |t| := by positivity
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
noncomputable def z85 (t x : ℝ) : ℝ :=
  (1 - Real.cos (t * Real.log x)) * z71 x
lemma z86 {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |z71 x| ≤ 1 / x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  unfold z71
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hl0).mpr
  have hh := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hx0.le)
  simpa only [mul_one, one_div] using hh
lemma z87 {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |deriv z71 x| ≤ 2 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := zero_lt_one.trans_le hl
  rw [(z72 hx).deriv, abs_div, abs_neg,
    abs_of_pos (by positivity : 0 < Real.log x + 1),
    abs_of_pos (by positivity : 0 < x ^ 2 * Real.log x ^ 2)]
  calc
    _ ≤ (2 * Real.log x ^ 2) / (x ^ 2 * Real.log x ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Real.log x - 1)]
    _ = _ := by field_simp
lemma z88 (t x : ℝ) (hx : 1 < x) :
    HasDerivAt (z85 t)
      ((t * Real.sin (t * Real.log x) / x) * z71 x +
        (1 - Real.cos (t * Real.log x)) * deriv z71 x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hg := ((Real.hasDerivAt_cos (t * Real.log x)).comp x
    ((Real.hasDerivAt_log hx0).const_mul t)).const_sub 1
  have hh := hg.mul (z72 hx)
  convert! hh using 1
  · rw [(z72 hx).deriv]
    simp only [div_eq_mul_inv, Function.comp_def]
    ring
lemma z89 (t x : ℝ) (ht : |t| ≤ 2)
    (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    |z85 t x| ≤ 2 / x ∧
      |deriv (z85 t) x| ≤ 6 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hg : |1 - Real.cos (t * Real.log x)| ≤ 2 :=
    (abs_of_nonneg (z80 _).1).trans_le (z80 _).2
  have hs : |t * Real.sin (t * Real.log x) / x| ≤ 2 / x := by
    rw [abs_div, abs_mul, abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ hx0.le
    exact (mul_le_mul ht (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 2)
  have hrec := z86 hx hl
  have hdrec := z87 hx hl
  constructor
  · unfold z85
    rw [abs_mul]
    calc
      _ ≤ 2 * (1 / x) := mul_le_mul hg hrec (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [(z88 t x hx).deriv]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (2 / x) * (1 / x) + 2 * (2 / x ^ 2) :=
        add_le_add (mul_le_mul hs hrec (abs_nonneg _) (by positivity))
          (mul_le_mul hg hdrec (abs_nonneg _) (by norm_num))
      _ = _ := by field_simp; ring
theorem z90 (c : ℕ → ℝ) (α K a b t : ℝ)
    (hK : 0 ≤ K) (ha : Real.exp 1 ≤ a) (hab : a ≤ b) (ht : |t| ≤ 2)
    (hE : ∀ x ∈ Set.Icc a b,
      |z55 c x - α * x| ≤ K * x / Real.log x ^ 2) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, z85 t n * c n) -
      α * (∫ x in a..b, z85 t x)| ≤ 10 * K / Real.log a := by
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ha
  have hx1 (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha1.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (ha.trans hx.1)
  suffices hh : |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, z85 t n * c n) -
      α * (∫ x in a..b, z85 t x)| ≤ (2 * 2 + 6) * K / Real.log a by
    norm_num at hh
    exact hh
  apply z76 c α K 2 6 a b hK (by norm_num) (by norm_num) ha hab
  · intro x hx
    exact (z88 t x (hx1 x hx)).differentiableAt
  · intro x hx
    have hxn : x ≠ 0 := (zero_lt_one.trans (hx1 x hx)).ne'
    have hln : Real.log x ≠ 0 := (Real.log_pos (hx1 x hx)).ne'
    have hc : ContDiffAt ℝ 2 (z85 t) x := by
      unfold z85 z71
      fun_prop (disch := assumption)
    exact (hc.derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  · exact fun x hx => (z89 t x ht (hx1 x hx) (hl x hx)).1
  · exact fun x hx => (z89 t x ht (hx1 x hx) (hl x hx)).2
  · exact hE
end TPC
end OAI
namespace OAI
namespace TPC
open MeasureTheory
open scoped Classical
lemma z91 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    have hy0 : y ≠ 0 := (ha.trans_le hy'.1).ne'
    convert! (hasDerivAt_inv hy0).neg using 1
    simp
  have hc : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.Icc a b) := by
    intro y hy
    have hy0 : y ≠ 0 := (ha.trans_le hy.1).ne'
    exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hy0)).continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hab)
  linarith
lemma z92 (T a b : ℝ) (hT : 0 < T) (ha : 0 < a) (hab : a ≤ b)
    (hTa : 1 ≤ T * a) :
    |∫ y in a..b, Real.cos (T * y) / y| ≤ 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hpos (y : ℝ) (hy : y ∈ Set.Icc a b) : 0 < y := ha.trans_le hy.1
  have hu (y : ℝ) : HasDerivAt (fun y => Real.sin (T * y) / T) (Real.cos (T * y)) y := by
    have hh := ((Real.hasDerivAt_sin (T * y)).comp y ((hasDerivAt_id y).const_mul T)).div_const T
    convert! hh using 1
    · field_simp
  have hv (y : ℝ) (hy : y ∈ Set.uIcc a b) :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) y := by
    apply hasDerivAt_inv
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    exact (ha.trans_le hy'.1).ne'
  have hcos : IntervalIntegrable (fun y => Real.cos (T * y) / y) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (by fun_prop (disch := exact (hpos y hy).ne') :
      ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
  have htail : IntervalIntegrable (fun y => Real.sin (T * y) / (T * y ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    have hy0 := (hpos y hy).ne'
    exact (by fun_prop (disch := positivity) :
      ContinuousAt (fun y => Real.sin (T * y) / (T * y ^ 2)) y).continuousWithinAt
  have hvin : IntervalIntegrable (fun y : ℝ => -(y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).neg).continuousWithinAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun y (_ : y ∈ Set.uIcc a b) => hu y) hv
    ((by fun_prop : Continuous (fun y => Real.cos (T * y))).intervalIntegrable a b) hvin
  have heq : (∫ y in a..b, Real.cos (T * y) / y) -
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) =
      Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a) := by
    rw [← intervalIntegral.integral_sub hcos htail]
    convert! hparts using 1
    · apply intervalIntegral.integral_congr
      intro y _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · field_simp
  have hendpoint (y : ℝ) (hy : a ≤ y) : |Real.sin (T * y) / (T * y)| ≤ 1 := by
    have hy0 : 0 < y := ha.trans_le hy
    rw [abs_div, abs_of_pos (mul_pos hT hy0)]
    apply (div_le_one (mul_pos hT hy0)).mpr
    exact (Real.abs_sin_le_one _).trans (hTa.trans (mul_le_mul_of_nonneg_left hy hT.le))
  have hg : IntervalIntegrable (fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro y hy
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hpos y hy).ne')).const_mul _).continuousWithinAt
  have hi : |∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)| ≤ 1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun y : ℝ => Real.sin (T * y) / (T * y ^ 2))
      (g := fun y : ℝ => T⁻¹ * (y ^ 2)⁻¹) hab
      (Filter.Eventually.of_forall (fun y hy => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hT (sq_pos_of_pos (hpos y ⟨hy.1.le, hy.2⟩)))]
        calc
          _ ≤ 1 / (T * y ^ 2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
            (mul_nonneg hT.le (sq_nonneg y))
          _ = _ := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm])) hg
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, z91 a b ha hab] at hh
    have hsmall : T⁻¹ * a⁻¹ ≤ 1 := by
      rw [← mul_inv_rev]
      exact (inv_le_one₀ (mul_pos ha hT)).mpr (by nlinarith)
    have hnonneg : 0 ≤ T⁻¹ * b⁻¹ := by positivity
    nlinarith
  have htriangle := abs_sub (Real.sin (T * b) / (T * b)) (Real.sin (T * a) / (T * a))
  have htriangle' := abs_add_le
    (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a))
    (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2))
  have hformula : (∫ y in a..b, Real.cos (T * y) / y) =
      (Real.sin (T * b) / (T * b) - Real.sin (T * a) / (T * a)) +
      (∫ y in a..b, Real.sin (T * y) / (T * y ^ 2)) := by linarith
  rw [hformula]
  linarith [hendpoint a le_rfl, hendpoint b hab]
lemma z93 (t a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ y in a..b, (1 - Real.cos (t * y)) / y := by
  apply intervalIntegral.integral_nonneg hab
  intro y hy
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (ha.trans_le hy.1).le
lemma z94 (T L : ℝ) (hT : 0 < T) (hT2 : T ≤ 2)
    (hL : 1 ≤ L) :
    Real.log (1 + L * T) - 5 ≤ ∫ y in (1 : ℝ)..L, (1 - Real.cos (T * y)) / y := by
  let A := max 1 T⁻¹
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hTA : 1 ≤ T * A := by
    calc
      1 = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le
  have hAT : A * T ≤ 2 := by
    by_cases hh : 1 ≤ T⁻¹
    · simp only [A, max_eq_right hh]
      rw [inv_mul_cancel₀ hT.ne']
      norm_num
    · simpa only [A, max_eq_left (le_of_not_ge hh), one_mul] using hT2
  by_cases hLA : L < A
  · have hsmall : L * T < 1 := by
      rcases lt_max_iff.mp hLA with hh | hh
      · exact False.elim (not_lt_of_ge hL hh)
      · have hm := mul_lt_mul_of_pos_right hh hT
        simpa only [inv_mul_cancel₀ hT.ne'] using hm
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + L * T)
    have hnonneg := z93 T 1 L (by norm_num) hL
    linarith
  have hAL : A ≤ L := le_of_not_gt hLA
  have hcont (a b : ℝ) (ha : 0 < a) :
      ContinuousOn (fun y => (1 - Real.cos (T * y)) / y) (Set.Icc a b) := by
    intro y hy
    have hy0 := (ha.trans_le hy.1).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y => (1 - Real.cos (T * y)) / y) y).continuousWithinAt
  have hhead : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume 1 A :=
    (hcont 1 A (by norm_num)).intervalIntegrable_of_Icc hA1
  have htail : IntervalIntegrable (fun y => (1 - Real.cos (T * y)) / y) volume A L :=
    (hcont A L hA).intervalIntegrable_of_Icc hAL
  have hrestrict : (∫ y in A..L, (1 - Real.cos (T * y)) / y) ≤
      ∫ y in (1 : ℝ)..L, (1 - Real.cos (T * y)) / y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hhead htail]
    have hh := z93 T 1 A (by norm_num) hA1
    linarith
  have hi : (∫ y in A..L, (1 - Real.cos (T * y)) / y) =
      Real.log (L / A) - ∫ y in A..L, Real.cos (T * y) / y := by
    have hi₁ : IntervalIntegrable (fun y : ℝ => 1 / y) volume A L := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAL)
      intro y hy
      exact (continuousAt_const.div continuousAt_id (hA.trans_le hy.1).ne').continuousWithinAt
    have hi₂ : IntervalIntegrable (fun y : ℝ => Real.cos (T * y) / y) volume A L := by
      apply ContinuousOn.intervalIntegrable_of_Icc (h := hAL)
      intro y hy
      have hy0 := (hA.trans_le hy.1).ne'
      exact (by fun_prop (disch := assumption) :
        ContinuousAt (fun y => Real.cos (T * y) / y) y).continuousWithinAt
    rw [← integral_one_div_of_pos hA hLp, ← intervalIntegral.integral_sub hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hcos := (abs_le.mp (z92 T A L hT hA hAL hTA)).2
  have hratio : 1 ≤ L / A := (le_div_iff₀ hA).mpr (by simpa using hAL)
  have hsize : 1 + L * T ≤ 3 * (L / A) := by
    have hh := mul_le_mul_of_nonneg_right hAT (div_nonneg hLp.le hA.le)
    have he : (A * T) * (L / A) = L * T := by field_simp
    rw [he] at hh
    linarith
  have hlog : Real.log (1 + L * T) ≤ Real.log (L / A) + 2 := by
    have hh := Real.log_le_log (by positivity : 0 < 1 + L * T) hsize
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (div_pos hLp hA).ne'] at hh
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  rw [hi] at hrestrict
  linarith
theorem z95 (t L : ℝ) (ht : |t| ≤ 2) (hL : 1 ≤ L) :
    Real.log (1 + L * |t|) - 5 ≤ ∫ y in (1 : ℝ)..L, (1 - Real.cos (t * y)) / y := by
  by_cases ht0 : t = 0
  · subst t
    simp
  have hh := z94 |t| L (abs_pos.mpr ht0) ht hL
  have hcos (y : ℝ) : Real.cos (|t| * y) = Real.cos (t * y) := by
    rcases le_or_gt 0 t with ht' | ht'
    · rw [abs_of_nonneg ht']
    · rw [abs_of_neg ht', neg_mul, Real.cos_neg]
  simpa only [hcos] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable def z96 (f : ℕ → ℂ) (l : ℕ) [NeZero l]
    (a : ZMod l) (n : ℕ) : ℂ := if (n : ZMod l) = a then f n else 0
lemma z0.z96 {f : ℕ → ℂ} (hf : z0 f)
    (l : ℕ) [NeZero l] (a : ZMod l) : z0 (z96 f l a) := by
  intro n hn
  unfold TPC.z96
  split_ifs
  · exact hf n hn
  · simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
def z97 (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
omit [Fintype ι] in
@[simp] lemma z98 (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : S) : z97 S x y i = x i := by simp [z97, i.property]
omit [Fintype ι] in
@[simp] lemma z99 (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : {i // i ∉ S}) : z97 S x y i = y i := by simp [z97, i.property]
namespace FiniteLaw
variable [Fintype A]
lemma z100 (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (z38 μ).z30 (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).z30 (E i) := by
  classical
  unfold z30
  calc
    _ = (z38 μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (z38 μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := z39 μ (fun i x => if E i x then 1 else 0)
lemma z101 (μ : ι → FiniteLaw A) (S : Finset ι)
    (x : S → A) (y : {i // i ∉ S} → A) :
    (z38 μ).weight (z97 S x y) =
      (z38 (fun i : S => μ i)).weight x *
      (z38 (fun i : {i // i ∉ S} => μ i)).weight y := by
  change (∏ i, (μ i).weight (z97 S x y i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [z98, z99, z38]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
lemma z102 (μ : ι → FiniteLaw A) (S : Finset ι) (f : (ι → A) → ℝ) :
    (z38 μ).average f =
      (z38 (fun i : {i // i ∉ S} => μ i)).average (fun y =>
        (z38 (fun i : S => μ i)).average (fun x => f (z97 S x y))) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => A)
  calc
    _ = ∑ z : (S → A) × ({i // i ∉ S} → A),
        (z38 μ).weight (z97 S z.1 z.2) *
          f (z97 S z.1 z.2) := by
      exact (e.symm.sum_comp (fun z => (z38 μ).weight z * f z)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [z101, average, mul_sum]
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
lemma z103 (μ : FiniteLaw α) (g : α → β) (F : β → ℝ) :
    μ.average (fun x => F (g x)) = ∑ y, μ.z30 (fun x => g x = y) * F y := by
  calc
    _ = μ.average (fun x => ∑ y, if g x = y then F y else 0) := by
      congr 1
      funext x
      simp
    _ = _ := by
      rw [z34]
      apply sum_congr rfl
      intro y _
      simp [average, z30, sum_mul, mul_ite, ite_mul]
lemma z104 [DecidableEq ι] (μ : ι → FiniteLaw α)
    (ν : ι → FiniteLaw β) (g : ι → α → β)
    (hg : ∀ i y, (μ i).z30 (fun x => g i x = y) = (ν i).weight y)
    (F : (ι → β) → ℝ) :
    (z38 μ).average (fun x => F (fun i => g i (x i))) =
      (z38 ν).average F := by
  rw [z103]
  unfold average
  apply sum_congr rfl
  intro y _
  congr 1
  have he : (fun x : ι → α => (fun i => g i (x i)) = y) =
      (fun x => ∀ i, g i (x i) = y i) := by
    funext x
    exact propext funext_iff
  rw [he, z100 μ (fun i x => g i x = y i)]
  simp only [hg, z38]
noncomputable def z105 (μ : FiniteLaw α) (ν : α → FiniteLaw β) :
    FiniteLaw (α × β) where
  weight x := μ.weight x.1 * (ν x.1).weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) ((ν _).nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, total, mul_one]
end TPC.FiniteLaw
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z106 (p : ℕ) (e : Fin 3) : ℝ :=
  if e = 0 then 1 - 8 / (5 * ((p : ℝ) + 4)) else 4 / (5 * ((p : ℝ) + 4))
noncomputable def z107 (p : ℕ) (e : Fin 3) : ℝ :=
  if e = 0 then 0 else if e = 1 then Real.log p else -Real.log p
noncomputable def z108 (p : ℕ) (hp : 2 ≤ p) : FiniteLaw (Fin 3) where
  weight := z106 p
  nonneg e := by
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hd : 0 < 5 * ((p : ℝ) + 4) := by positivity
    unfold z106
    split_ifs
    · have hh : 8 / (5 * ((p : ℝ) + 4)) ≤ 1 := (div_le_one hd).mpr (by linarith)
      linarith
    · positivity
  total := by
    rw [Fin.sum_univ_three]
    norm_num [z106]
    ring
noncomputable def z109 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Fin 3) :=
  FiniteLaw.z38 (fun p : Q => z108 p (hQ p p.property))
noncomputable def z110 (Q : Finset ℕ) (x : Q → Fin 3) : ℝ :=
  ∑ p : Q, z107 p (x p)
lemma z111 (p : ℕ) (t : ℝ) :
    (∑ e : Fin 3, (z106 p e : ℂ) *
      Complex.exp (((t * z107 p e : ℝ) : ℂ) * Complex.I)) =
      (z77 p t : ℂ) := by
  rw [Fin.sum_univ_three]
  norm_num only [z106, z107, Fin.isValue,
    Fin.zero_eta, ↓reduceIte, Fin.reduceEq, finThree_a, finThree_b, finThree_c, finThree_d, if_true, if_false, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one]
  rw [show t * -Real.log p = -(t * Real.log p) by ring]
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg, Real.sin_neg]
  unfold z77
  push_cast
  ring
theorem z112 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    (∑ x : Q → Fin 3, ((z109 Q hQ).weight x : ℂ) *
      Complex.exp (((t * z110 Q x : ℝ) : ℂ) * Complex.I)) =
        (z78 Q t : ℂ) := by
  have hexp (x : Q → Fin 3) :
      Complex.exp (((t * z110 Q x : ℝ) : ℂ) * Complex.I) =
        ∏ p : Q, Complex.exp (((t * z107 p (x p) : ℝ) : ℂ) * Complex.I) := by
    unfold z110
    rw [mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp only [z109, FiniteLaw.z38, z108,
    Complex.ofReal_prod, hexp, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : Q) (e : Fin 3) =>
    (z106 p e : ℂ) *
      Complex.exp (((t * z107 p e : ℝ) : ℂ) * Complex.I))]
  simp only [z111]
  unfold z78
  rw [Complex.ofReal_prod]
  exact (prod_subtype (p := fun p : ℕ => p ∈ Q) Q (fun _ => Iff.rfl)
    (fun p => (z77 p t : ℂ))).symm
lemma z113 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (t : ℝ) :
    (z109 Q hQ).average (fun x => Real.cos (t * z110 Q x)) =
      z78 Q t := by
  have hh := congrArg Complex.re (z112 Q hQ t)
  simpa [FiniteLaw.average, Complex.mul_re, Complex.exp_re] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z114 (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw Bool where
  weight b := if b then q else 1 - q
  nonneg b := by cases b <;> simp [hq0, sub_nonneg.mpr hq1]
  total := by simp
noncomputable def z115 (p : ℕ) (hp : 2 ≤ p) : FiniteLaw Bool :=
  z114 (5 / ((p : ℝ) + 4)) (by positivity)
    (by
      apply (div_le_one (by positivity)).mpr
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith)
noncomputable def z116 (a : Bool) : FiniteLaw Bool :=
  z114 (if a then 4 / 5 else 0) (by cases a <;> norm_num)
    (by cases a <;> norm_num)
noncomputable def z117 (p : ℕ) (hp : 2 ≤ p) : FiniteLaw (Bool × (Bool × Bool)) :=
  (z115 p hp).z105
    (fun a => (z116 a).product (z116 a))
def z118 (x : Bool × (Bool × Bool)) : Fin 3 :=
  if x.2.1 = x.2.2 then 0 else if x.2.1 then 1 else 2
lemma z119 (p : ℕ) (hp : 2 ≤ p) (F : Fin 3 → ℝ) :
    (z117 p hp).average (fun x => F (z118 x)) =
      (z108 p hp).average F := by
  have hd : (p : ℝ) + 4 ≠ 0 := by positivity
  simp only [FiniteLaw.average, z117, FiniteLaw.z105,
    z115, z116, z114, FiniteLaw.product,
    Fintype.sum_prod_type, Fintype.sum_bool, z118,
    z108, z106, Fin.sum_univ_three]
  norm_num
  field_simp
  ring
lemma z120 (p : ℕ) (hp : 2 ≤ p) (e : Fin 3) :
    (z117 p hp).z30 (fun x => z118 x = e) =
      (z108 p hp).weight e := by
  have hh := z119 p hp (fun x => if x = e then 1 else 0)
  simpa [FiniteLaw.z30, FiniteLaw.average] using hh
noncomputable def z121 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Bool × (Bool × Bool)) :=
  FiniteLaw.z38 (fun p : Q => z117 p (hQ p p.property))
lemma z122 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : (Q → Fin 3) → ℝ) :
    (z121 Q hQ).average (fun x => F (fun p => z118 (x p))) =
      (z109 Q hQ).average F :=
  FiniteLaw.z104
    (fun p : Q => z117 p (hQ p p.property))
    (fun p : Q => z108 p (hQ p p.property))
    (fun _ => z118)
    (fun p => z120 p (hQ p p.property)) F
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z123 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Bool) :=
  FiniteLaw.z38 (fun p : Q => z115 p (hQ p p.property))
noncomputable def z124 (Q : Finset ℕ) (a : Q → Bool) :
    FiniteLaw (Q → Bool) := FiniteLaw.z38 (fun p => z116 (a p))
noncomputable def z125 (Q : Finset ℕ) (b : Q → Bool) : ℝ :=
  ∑ p : Q, if b p then Real.log p else 0
def z126 (Q : Finset ℕ) :
    (Q → Bool × (Bool × Bool)) ≃ ((Q → Bool) × ((Q → Bool) × (Q → Bool))) where
  toFun x := (fun p => (x p).1, fun p => (x p).2.1, fun p => (x p).2.2)
  invFun y p := (y.1 p, y.2.1 p, y.2.2 p)
  left_inv x := by funext p; rfl
  right_inv y := by rfl
lemma z127 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (a b c : Q → Bool) :
    (z121 Q hQ).weight (fun p => (a p, b p, c p)) =
      (z123 Q hQ).weight a *
        (z124 Q a).weight b * (z124 Q a).weight c := by
  simp only [z121, z117, z123, z124,
    FiniteLaw.z38, FiniteLaw.z105, FiniteLaw.product]
  rw [prod_mul_distrib, prod_mul_distrib]
  ring
lemma z128 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : (Q → Bool) → (Q → Bool) → (Q → Bool) → ℝ) :
    (z121 Q hQ).average
        (fun x => F (fun p => (x p).1) (fun p => (x p).2.1) (fun p => (x p).2.2)) =
      (z123 Q hQ).average (fun a =>
        (z124 Q a).average (fun b =>
          (z124 Q a).average (fun c => F a b c))) := by
  calc
    _ = ∑ y : (Q → Bool) × ((Q → Bool) × (Q → Bool)),
        (z121 Q hQ).weight (fun p => (y.1 p, y.2.1 p, y.2.2 p)) *
          F y.1 y.2.1 y.2.2 := by
      exact ((z126 Q).symm.sum_comp
        (fun x => (z121 Q hQ).weight x *
          F (fun p => (x p).1) (fun p => (x p).2.1) (fun p => (x p).2.2))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, z127, FiniteLaw.average, mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      ring
lemma z129 (Q : Finset ℕ) (x : Q → Bool × (Bool × Bool)) :
    z110 Q (fun p => z118 (x p)) =
      z125 Q (fun p => (x p).2.1) - z125 Q (fun p => (x p).2.2) := by
  unfold z110 z125
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  cases hb : (x p).2.1 <;> cases hc : (x p).2.2 <;>
    simp [z118, z107, hb, hc]
theorem z130 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : ℝ → ℝ) :
    (z123 Q hQ).average (fun a =>
      (z124 Q a).average (fun b =>
        (z124 Q a).average (fun c => F (z125 Q b - z125 Q c)))) =
      (z109 Q hQ).average (fun x => F (z110 Q x)) := by
  rw [← z128]
  simpa only [z129] using
    z122 Q hQ (fun x => F (z110 Q x))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z131 (E : Finset ℕ) (one : Bool) (p : ℕ) : ℝ :=
  if z43 one p ∧ p ∉ E then Real.log p else 0
lemma z132 (E : Finset ℕ) (one : Bool) (x : ℝ) :
    z55 (z131 E one) x =
      z49 E one x := by
  unfold z55 z49 z48
    z45 z131
  rw [sdiff_eq_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : z43 one p <;> by_cases he : p ∈ E <;> simp [h, he]
noncomputable def z133 (E : Finset ℕ) (one : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => z43 one p ∧ p ∉ E)
lemma z134 {E : Finset ℕ} {one : Bool} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ z133 E one a b ↔
      a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ z43 one p ∧ p ∉ E := by
  simp only [z133, mem_filter, mem_Ioc]
  rw [Nat.floor_lt ha, Nat.le_floor_iff hb]
  tauto
lemma z135 (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ z133 E one a b, 1 / (p : ℝ)) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, z71 p * z131 E one p := by
  rw [z133, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : z43 one p ∧ p ∉ E
  · have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    rw [if_pos hs]
    unfold z131
    rw [if_pos hs]
    unfold z71
    field_simp
  · simp [z131, hs]
theorem z50.z136 (hP : z50) (E : Finset ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (one : Bool) (A B : ℝ), 1 ≤ A → A ≤ B →
      |(∑ p ∈ z133 E one (Real.exp A) (Real.exp B), 1 / (p : ℝ)) -
          z44 one * (Real.log B - Real.log A)| ≤ 4 * K / A := by
  obtain ⟨K, hK, h⟩ := hP.z70 E
  refine ⟨K, hK, fun one A B hA hAB => ?_⟩
  rw [z135]
  have hh := z75 (z131 E one) (z44 one)
    K (Real.exp A) (Real.exp B) hK (Real.exp_le_exp.mpr hA)
      (Real.exp_le_exp.mpr hAB) (fun x hx => by
        rw [z132]
        apply h one x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans ((Real.exp_le_exp.mpr hA).trans hx.1))
  simpa only [Real.log_exp] using hh
theorem z50.z137 (hP : z50)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      W ≤ (∑ p ∈ z133 E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ∧
      (∑ p ∈ z133 E true (Real.exp A)
        (Real.exp (A * Real.exp (6 * W))), 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨K, hK, h⟩ := hP.z136 E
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
  norm_num [z44] at hh
  simp only [one_div]
  constructor <;> linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z138 (A W : ℝ) (i : ℕ) : ℝ :=
  A * Real.exp (6 * W * i)
noncomputable def z139 (E : Finset ℕ) (A W : ℝ) (i : ℕ) : Finset ℕ :=
  z133 E true (Real.exp (z138 A W i))
    (Real.exp (z138 A W (i + 1)))
noncomputable def z140 (E : Finset ℕ) (L : ℝ) : Finset ℕ :=
  z48 E false (Real.exp L)
lemma z141 (A W : ℝ) : z138 A W 0 = A := by
  simp [z138]
lemma z142 (A W : ℝ) (i : ℕ) :
    z138 A W (i + 1) = z138 A W i * Real.exp (6 * W) := by
  unfold z138
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  ring
lemma z143 (A W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Monotone (z138 A W) := by
  intro i j hij
  unfold z138
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
lemma z144 {E : Finset ℕ} {A W : ℝ} {i p : ℕ}
    (hp : p ∈ z139 E A W i) :
    p.Prime ∧ p % 5 = 1 ∧ p ∉ E ∧
      z138 A W i < Real.log p ∧
      Real.log p ≤ z138 A W (i + 1) := by
  obtain ⟨hlo, hhi, hs, he⟩ := (z134 (Real.exp_pos _).le
    (Real.exp_pos _).le).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hs.1.pos
  refine ⟨hs.1, hs.2, he, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlo
  · simpa only [Real.log_exp] using Real.log_le_log hp0 hhi
lemma z145 (E : Finset ℕ) (A W : ℝ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    Pairwise (fun i j => Disjoint (z139 E A W i) (z139 E A W j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := z144 hpi
  have hj := z144 hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := z143 A W hA hW (Nat.succ_le_of_lt hlt)
    linarith [hi.2.2.2.2, hj.2.2.2.1]
  · have hh := z143 A W hA hW (Nat.succ_le_of_lt hgt)
    linarith [hj.2.2.2.2, hi.2.2.2.1]
lemma z146 (E : Finset ℕ) (A W L : ℝ) (i : ℕ) :
    Disjoint (z139 E A W i) (z140 E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  have hpc := (z144 hp).2.1
  have hqc := (mem_filter.mp (mem_sdiff.mp hq).1).2.2
  exact hqc hpc
lemma z147 {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) {J i p : ℕ} (hi : i < J)
    (hL : z138 A W J ≤ L) (hp : p ∈ z139 E A W i) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  have hh := z144 hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hh.1.pos
  have hlo : A < Real.log p := by
    have hmono := z143 A W hA hW (Nat.zero_le i)
    rw [z141] at hmono
    exact hmono.trans_lt hh.2.2.2.1
  have hhi : Real.log p ≤ L := hh.2.2.2.2.trans
    ((z143 A W hA hW (Nat.succ_le_of_lt hi)).trans hL)
  constructor
  · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hlo
  · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hhi
lemma z148 (A W : ℝ) (hA : 0 < A) (hW : 1 ≤ W) (J : ℕ) :
    (∑ i ∈ range J, z138 A W (i + 1)) < 2 * z138 A W J := by
  have hratio : 2 ≤ Real.exp (6 * W) := by
    linarith [Real.add_one_le_exp (6 * W)]
  induction J with
  | zero => simp [z138, hA]
  | succ J ih =>
    have he : 0 ≤ z138 A W J := by unfold z138; positivity
    have hstep : 2 * z138 A W J ≤ z138 A W (J + 1) := by
      rw [z142]
      nlinarith [mul_le_mul_of_nonneg_right hratio he]
    rw [sum_range_succ]
    linarith
lemma z149 {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : z138 A W J ≤ L)
    (p : Fin J → ℕ) (hp : ∀ i : Fin J, p i ∈ z139 E A W i.val) :
    Real.log ((∏ i, p i : ℕ) : ℝ) < 2 * L := by
  have hlog : Real.log ((∏ i, p i : ℕ) : ℝ) = ∑ i, Real.log (p i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (z144 (hp i)).1.ne_zero
  rw [hlog]
  calc
    _ ≤ ∑ i : Fin J, z138 A W (i.val + 1) :=
      sum_le_sum (fun i _ => (z144 (hp i)).2.2.2.2)
    _ = ∑ i ∈ range J, z138 A W (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => z138 A W (i + 1)) J
    _ < 2 * z138 A W J := z148 A W hA hW J
    _ ≤ 2 * L := by linarith
theorem z50.z150 (hP : z50)
    (E : Finset ℕ) (W : ℝ) (hW : 0 < W) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ i : ℕ,
      (z139 E A W i).Nonempty ∧
      W ≤ (∑ p ∈ z139 E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ z139 E A W i, 1 / (p : ℝ)) ≤ 2 * W := by
  obtain ⟨A₀, hA₀, hmass⟩ := hP.z137 E W hW
  refine ⟨A₀, hA₀, fun A hA i => ?_⟩
  have hA0 : 0 ≤ A := (zero_le_one.trans hA₀).trans hA
  have hlower : A₀ ≤ z138 A W i := by
    calc
      A₀ ≤ A := hA
      _ = z138 A W 0 := (z141 A W).symm
      _ ≤ _ := z143 A W hA0 hW.le (Nat.zero_le _)
  have hh := hmass (z138 A W i) hlower
  rw [← z142] at hh
  change W ≤ (∑ p ∈ z139 E A W i, 1 / (p : ℝ)) ∧
      (∑ p ∈ z139 E A W i, 1 / (p : ℝ)) ≤ 2 * W at hh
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
noncomputable def z151 (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (t * x)
lemma z152 : z151 0 = 1 / 2 := by
  unfold z151
  simp only [mul_zero, Real.cos_zero, mul_one]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
  norm_num [integral_id]
lemma z153 {x : ℝ} (hx : x ≠ 0) : z151 x = (1 - Real.cos x) / x ^ 2 := by
  let F : ℝ → ℝ := fun t => (1 - t) * Real.sin (t * x) / x - Real.cos (t * x) / x ^ 2
  have hF (t : ℝ) : HasDerivAt F ((1 - t) * Real.cos (t * x)) t := by
    have hs := (Real.hasDerivAt_sin (t * x)).comp t ((hasDerivAt_id t).mul_const x)
    have hc := (Real.hasDerivAt_cos (t * x)).comp t ((hasDerivAt_id t).mul_const x)
    have hh := ((((hasDerivAt_id t).const_sub 1).mul hs).div_const x).sub (hc.div_const (x ^ 2))
    convert! hh using 1
    · simp only [Function.comp_apply, id_eq]
      field_simp
      ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) => hF t)
    ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * Real.cos (t * x))).intervalIntegrable _ _)
  change z151 x = _ at hh
  simp [F] at hh
  rw [hh]
  ring
lemma z154 (x : ℝ) : 0 ≤ z151 x := by
  by_cases hx : x = 0
  · rw [hx, z152]; norm_num
  · rw [z153 hx]
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one x)) (sq_nonneg x)
lemma z155 (x : ℝ) (hx : |x| ≤ 1) : 1 / 4 ≤ z151 x := by
  have hmono : (∫ t in (0 : ℝ)..1, (1 - t) / 2) ≤ z151 x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous (fun t : ℝ => (1 - t) / 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => (1 - t) * Real.cos (t * x))).intervalIntegrable _ _)
    intro t ht
    have htx : |t * x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      simpa using mul_le_mul ht.2 hx (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)
    have htx' := abs_le.mp htx
    have hsq : (t * x) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t * x) (by linarith : 0 ≤ 1 + t * x)]
    have hcos : 1 / 2 ≤ Real.cos (t * x) := by
      have hh := Real.one_sub_sq_div_two_le_cos (x := t * x)
      linarith
    have hh := mul_le_mul_of_nonneg_left hcos (sub_nonneg.mpr ht.2)
    nlinarith
  have hi : (∫ t in (0 : ℝ)..1, (1 - t) / 2) = 1 / 4 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id]
  rwa [hi] at hmono
lemma FiniteLaw.z156 {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (Z : Ω → ℝ) :
    μ.average (fun x => z151 (Z x)) =
      ∫ t in (0 : ℝ)..1, (1 - t) * μ.average (fun x => Real.cos (t * Z x)) := by
  unfold FiniteLaw.average z151
  calc
    _ = ∑ x, ∫ t in (0 : ℝ)..1, μ.weight x * ((1 - t) * Real.cos (t * Z x)) := by
      apply sum_congr rfl
      intro x _
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..1, ∑ x, μ.weight x * ((1 - t) * Real.cos (t * Z x)) := by
      exact (intervalIntegral.integral_finsetSum (fun x _ =>
        (by fun_prop : Continuous (fun t : ℝ => μ.weight x * ((1 - t) * Real.cos (t * Z x)))).intervalIntegrable _ _)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      change (∑ x, μ.weight x * ((1 - t) * Real.cos (t * Z x))) =
        (1 - t) * ∑ x, μ.weight x * Real.cos (t * Z x)
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
theorem FiniteLaw.z157 {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (Z : Ω → ℝ) :
    μ.z30 (fun x => |Z x| ≤ 1) ≤
      4 * (∫ t in (0 : ℝ)..1, (1 - t) * μ.average (fun x => Real.cos (t * Z x))) := by
  calc
    _ ≤ μ.average (fun x => z151 (Z x) * 4) := by
      apply μ.z32
      intro x
      by_cases hx : |Z x| ≤ 1
      · simp only [hx, ↓reduceIte]
        linarith [z155 (Z x) hx]
      · simp only [hx, ↓reduceIte]
        exact mul_nonneg (z154 _) (by norm_num)
    _ = _ := by rw [μ.z35, μ.z156]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma z158 (L : ℝ) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..1, (1 + L * t) ^ (-6 / 5 : ℝ)) ≤ 5 / L := by
  have hs := intervalIntegral.integral_comp_mul_add
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => x ^ (-6 / 5 : ℝ)) hL.ne' 1
  have he := integral_rpow (a := (1 : ℝ)) (b := L + 1) (r := (-6 / 5 : ℝ))
    (Or.inr ⟨by norm_num, by
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ L + 1)]
      simp only [Set.mem_Icc, not_and_or]
      left
      norm_num⟩)
  have he' : (∫ x in (1 : ℝ)..L + 1, x ^ (-6 / 5 : ℝ)) =
      5 * (1 - (L + 1) ^ (-1 / 5 : ℝ)) := by
    rw [he]
    norm_num
    ring
  have hi : (∫ t in (0 : ℝ)..1, (1 + L * t) ^ (-6 / 5 : ℝ)) =
      L⁻¹ * (5 * (1 - (L + 1) ^ (-1 / 5 : ℝ))) := by
    have hs' : (∫ t in (0 : ℝ)..1, (L * t + 1) ^ (-6 / 5 : ℝ)) =
        L⁻¹ * (∫ x in (1 : ℝ)..L + 1, x ^ (-6 / 5 : ℝ)) := by
      simpa only [mul_zero, zero_add, mul_one, smul_eq_mul] using hs
    rw [he'] at hs'
    simpa only [add_comm] using hs'
  have hp : 0 ≤ (L + 1) ^ (-1 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [hi]
  calc
    _ ≤ L⁻¹ * 5 := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hL.le)
    _ = _ := by ring
theorem FiniteLaw.z159 {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (Z : Ω → ℝ) (L C : ℝ) (hL : 0 < L) (hC : 0 ≤ C)
    (hchar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μ.average (fun x => Real.cos (t * Z x)) ≤ C * (1 + L * t) ^ (-6 / 5 : ℝ)) :
    μ.z30 (fun x => |Z x| ≤ 1) ≤ 20 * C / L := by
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + L * t := by
    have ht0 := ht.1
    positivity
  have hg : IntervalIntegrable (fun t : ℝ => C * (1 + L * t) ^ (-6 / 5 : ℝ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := by norm_num)
    intro t ht
    have hpt := hp t ht
    have hc : ContinuousAt (fun t : ℝ => 1 + L * t) t := by fun_prop
    exact ((hc.rpow_const (Or.inl hpt.ne')).const_mul C).continuousWithinAt
  have hf : IntervalIntegrable
      (fun t : ℝ => (1 - t) * μ.average (fun x => Real.cos (t * Z x))) volume 0 1 := by
    unfold FiniteLaw.average
    exact (by fun_prop : Continuous
      (fun t : ℝ => (1 - t) * ∑ x, μ.weight x * Real.cos (t * Z x))).intervalIntegrable _ _
  have hm : (∫ t in (0 : ℝ)..1, (1 - t) * μ.average (fun x => Real.cos (t * Z x))) ≤
      C * (5 / L) := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, C * (1 + L * t) ^ (-6 / 5 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num) hf hg
        intro t ht
        have hh := mul_le_mul_of_nonneg_left (hchar t ht) (sub_nonneg.mpr ht.2)
        have hn : 0 ≤ C * (1 + L * t) ^ (-6 / 5 : ℝ) :=
          mul_nonneg hC (Real.rpow_nonneg (hp t ht).le _)
        nlinarith [mul_nonneg ht.1 hn]
      _ = C * (∫ t in (0 : ℝ)..1, (1 + L * t) ^ (-6 / 5 : ℝ)) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (z158 L hL) hC
  apply (μ.z157 Z).trans
  calc
    _ ≤ 4 * (C * (5 / L)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ = _ := by ring
theorem z160 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (L C : ℝ) (hL : 0 < L)
    (hprime : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤ z79 Q t) :
    (z109 Q hQ).z30 (fun x => |z110 Q x| ≤ 1) ≤
      20 * Real.exp ((8 / 5 : ℝ) * C + 64 / 5) / L := by
  apply FiniteLaw.z159 _ _ L _ hL (Real.exp_pos _).le
  intro t ht
  rw [z113]
  have hh := z84 Q hQ L C t hL.le (hprime t ht)
  simpa only [abs_of_nonneg ht.1] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset MeasureTheory
open scoped Classical
lemma z161 (t L : ℝ) (hL : 1 ≤ L) :
    (∫ x in Real.exp 1..Real.exp L, z85 t x) =
      ∫ y in (1 : ℝ)..L, (1 - Real.cos (t * y)) / y := by
  have hab : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL
  have hxn (x : ℝ) (hx : x ∈ Set.uIcc (Real.exp 1) (Real.exp L)) : 0 < x := by
    have hx' : x ∈ Set.Icc (Real.exp 1) (Real.exp L) := by
      simpa only [Set.uIcc_of_le hab] using hx
    exact (Real.exp_pos 1).trans_le hx'.1
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (Real.exp 1) (Real.exp L)) :
      HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (hxn x hx).ne'
  have hdcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (Real.exp 1) (Real.exp L)) :=
    continuousOn_id.inv₀ (fun x hx => (hxn x hx).ne')
  have hg : ContinuousOn (fun y : ℝ => (1 - Real.cos (t * y)) / y)
      (Real.log '' Set.uIcc (Real.exp 1) (Real.exp L)) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.Icc (Real.exp 1) (Real.exp L) := by
      simpa only [Set.uIcc_of_le hab] using hx
    have hl : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx'.1
    have hn : Real.log x ≠ 0 := (zero_lt_one.trans_le hl).ne'
    exact (by fun_prop (disch := assumption) :
      ContinuousAt (fun y : ℝ => (1 - Real.cos (t * y)) / y) (Real.log x)).continuousWithinAt
  have hh := intervalIntegral.integral_comp_mul_deriv' hderiv hdcont hg
  rw [Real.log_exp, Real.log_exp] at hh
  rw [← hh]
  apply intervalIntegral.integral_congr
  intro x _
  unfold z85 z71
  simp only [Function.comp_def, div_eq_mul_inv]
  ring
lemma z162 (E : Finset ℕ) (one : Bool) (a b t : ℝ) :
    (∑ p ∈ z133 E one a b, (1 - Real.cos (t * Real.log p)) / p) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, z85 t p * z131 E one p := by
  rw [z133, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : z43 one p ∧ p ∉ E
  · rw [if_pos hs]
    unfold z131
    rw [if_pos hs]
    have hl : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hs.1.1.one_lt)).ne'
    unfold z85 z71
    field_simp
  · simp [z131, hs]
lemma z163 (E : Finset ℕ) (a L : ℝ) :
    z133 E false a (Real.exp L) ⊆ z140 E L := by
  intro p hp
  obtain ⟨hpi, hs, he⟩ := mem_filter.mp hp
  apply mem_sdiff.mpr
  refine ⟨?_, he⟩
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hpi).2⟩, hs⟩
theorem z50.z164 (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L t : ℝ), 1 ≤ L → |t| ≤ 2 →
      (3 / 4 : ℝ) * Real.log (1 + L * |t|) - C ≤
        z79 (z140 E L) t := by
  obtain ⟨K, hK, herror⟩ := hP.z70 E
  refine ⟨10 * K + 15 / 4, by positivity, fun L t hL ht => ?_⟩
  have hh := z90 (z131 E false)
    (z44 false) K (Real.exp 1) (Real.exp L) t hK le_rfl
      (Real.exp_le_exp.mpr hL) ht (fun x hx => by
        rw [z132]
        apply herror false x
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans hx.1)
  rw [← z162, z161 t L hL, Real.log_exp] at hh
  have hlower := (abs_le.mp hh).1
  have hmain := z95 t L ht hL
  have hsubset :
      (∑ p ∈ z133 E false (Real.exp 1) (Real.exp L),
        (1 - Real.cos (t * Real.log p)) / p) ≤ z79 (z140 E L) t := by
    apply sum_le_sum_of_subset_of_nonneg (z163 E (Real.exp 1) L)
    intro p _ _
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Nat.cast_nonneg p)
  norm_num [z44] at hlower
  linarith
lemma z165 {E : Finset ℕ} {L : ℝ} {p : ℕ}
    (hp : p ∈ z140 E L) : p.Prime :=
  (mem_filter.mp (mem_sdiff.mp hp).1).2.1
theorem z50.z166 (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      (z109 (z140 E L)
        (fun _ hp => (z165 hp).two_le)).z30
          (fun x => |z110 (z140 E L) x| ≤ 1) ≤ C / L := by
  obtain ⟨C, _, hC⟩ := hP.z164 E
  refine ⟨20 * Real.exp ((8 / 5 : ℝ) * C + 64 / 5), by positivity, fun L hL => ?_⟩
  apply z160 _ _ L C (zero_lt_one.trans_le hL)
  intro t ht
  apply hC L t hL
  rw [abs_of_nonneg ht.1]
  linarith [ht.2]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
variable {α β : Type*} [Fintype α]
lemma z167 (μ : FiniteLaw α) (s : Finset β) (F : β → α → ℝ) :
    μ.average (fun x => ∑ b ∈ s, F b x) = ∑ b ∈ s, μ.average (F b) := by
  simp only [average, mul_sum]
  exact sum_comm
lemma z168 (μ : FiniteLaw α) (bin : α → β) (B : Finset β) :
    (∑ b ∈ B, (μ.z30 (fun x => bin x = b)) ^ 2) ≤
      μ.average (fun x => μ.z30 (fun y => bin x = bin y)) := by
  calc
    _ = μ.average (fun x => μ.average (fun y =>
        ∑ b ∈ B, (if bin x = b then 1 else 0) * (if bin y = b then 1 else 0))) := by
      simp only [z167]
      apply sum_congr rfl
      intro b _
      simpa only [z30] using z36 μ (fun x => if bin x = b then 1 else 0)
    _ ≤ _ := by
      apply μ.z32
      intro x
      apply μ.z32
      intro y
      change (∑ b ∈ B, (if bin x = b then (1 : ℝ) else 0) *
        (if bin y = b then 1 else 0)) ≤ if bin x = bin y then 1 else 0
      by_cases h : bin x = bin y
      · have he (b : β) :
            (if bin x = b then (1 : ℝ) else 0) * (if bin y = b then 1 else 0) =
              (if bin x = b then 1 else 0) := by
          by_cases hx : bin x = b <;> simp [hx, ← h]
        simp_rw [he]
        rw [if_pos h]
        by_cases hx : bin x ∈ B <;> simp [hx]
      · rw [if_neg h]
        apply le_of_eq
        apply sum_eq_zero
        intro b _
        by_cases hx : bin x = b
        · have hy : bin y ≠ b := fun hy => h (hx.trans hy.symm)
          simp [hx, hy]
        · simp [hx]
end FiniteLaw
noncomputable def z169 (η c x : ℝ) : ℤ := ⌊(x + c) / η⌋
lemma z170 {η c x y : ℝ} (hη : 0 < η)
    (h : z169 η c x = z169 η c y) : |x - y| < η := by
  have hh := Int.abs_sub_lt_one_of_floor_eq_floor h
  have he : (x + c) / η - (y + c) / η = (x - y) / η := by ring
  rw [he, abs_div, abs_of_pos hη] at hh
  exact (div_lt_one hη).mp hh
noncomputable def z171 (Q : Finset ℕ) (a : Q → Bool) (η c : ℝ) (j : ℤ) : ℝ :=
  (z124 Q a).z30 (fun b => z169 η c (z125 Q b) = j)
lemma z172 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (η c : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (B : Finset ℤ) :
    (z123 Q hQ).average (fun a =>
      ∑ j ∈ B, (z171 Q a η c j) ^ 2) ≤
        (z109 Q hQ).z30
          (fun x => |z110 Q x| ≤ 1) := by
  calc
    _ ≤ (z123 Q hQ).average (fun a =>
        (z124 Q a).average (fun b =>
          (z124 Q a).z30 (fun d =>
            z169 η c (z125 Q b) = z169 η c (z125 Q d)))) := by
      apply FiniteLaw.z32
      intro a
      exact FiniteLaw.z168 _ _ _
    _ ≤ (z123 Q hQ).average (fun a =>
        (z124 Q a).average (fun b =>
          (z124 Q a).z30 (fun d => |z125 Q b - z125 Q d| ≤ 1))) := by
      apply FiniteLaw.z32
      intro a
      apply FiniteLaw.z32
      intro b
      apply FiniteLaw.z32
      intro d
      by_cases h : z169 η c (z125 Q b) = z169 η c (z125 Q d)
      · have hd := (z170 hη h).le.trans hη1
        simp [h, hd]
      · simp [h]
        split_ifs <;> norm_num
    _ = _ := z130 Q hQ (fun z => if |z| ≤ 1 then 1 else 0)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z174 (p : ℕ) (hp : 2 ≤ p) : FiniteLaw Bool :=
  z114 (1 / (p : ℝ)) (by positivity) (by
    apply (div_le_one (by exact_mod_cast (by omega : 0 < p))).mpr
    exact_mod_cast (by omega : 1 ≤ p))
noncomputable def z175 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    FiniteLaw (Q → Bool) :=
  FiniteLaw.z38 (fun p : Q => z174 p (hQ p p.property))
noncomputable def z176 (Q : Finset ℕ) (a : Q → Bool) : ℝ :=
  ∏ p : Q, if a p then 5 else 1
noncomputable def z177 (Q : Finset ℕ) : ℝ :=
  ∏ p : Q, (1 + 4 / (p : ℝ))
lemma z178 (Q : Finset ℕ) (a : Q → Bool) : 0 < z176 Q a := by
  apply prod_pos
  intro p _
  cases a p <;> norm_num
lemma z179 (Q : Finset ℕ) : 0 < z177 Q := by
  apply prod_pos
  intro p _
  positivity
lemma z180 (p : ℕ) (hp : 2 ≤ p) (a : Bool) :
    (z174 p hp).weight a * (if a then 5 else 1) =
      (z115 p hp).weight a * (1 + 4 / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp4 : (p : ℝ) + 4 ≠ 0 := by positivity
  cases a <;> simp only [z174, z115, z114,
    Bool.false_eq_true, ↓reduceIte]
  all_goals field_simp <;> ring
lemma z181 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) (a : Q → Bool) :
    (z175 Q hQ).weight a * z176 Q a =
      (z123 Q hQ).weight a * z177 Q := by
  simp only [z175, z123, FiniteLaw.z38,
    z176, z177, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  exact z180 p (hQ p p.property) (a p)
lemma z182 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p)
    (F : (Q → Bool) → ℝ) :
    (z175 Q hQ).average (fun a => z176 Q a * F a) =
      z177 Q * (z123 Q hQ).average F := by
  simp only [FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc, z181]
  ring
noncomputable def z183 (Q : Finset ℕ) (b : Q → Bool) : ℝ :=
  ∏ p : Q, if b p then 4 else 1
def z184 (Q : Finset ℕ) (a b : Q → Bool) : Prop :=
  ∀ p, b p = true → a p = true
lemma z185 (a b : Bool) :
    (z116 a).weight b * (if a then 5 else 1) =
      if b then (if a then 4 else 0) else 1 := by
  cases a <;> cases b <;> norm_num [z116, z114]
lemma z186 (Q : Finset ℕ) (a b : Q → Bool) :
    (z124 Q a).weight b * z176 Q a =
      if z184 Q a b then z183 Q b else 0 := by
  simp only [z124, FiniteLaw.z38, z176,
    ← prod_mul_distrib, z185]
  by_cases hs : z184 Q a b
  · rw [if_pos hs]
    unfold z183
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
lemma z187 (Q : Finset ℕ) (a b : Q → Bool) :
    (z124 Q a).weight b =
      if z184 Q a b then
        z183 Q b / z176 Q a else 0 := by
  have hw := z178 Q a
  have hh := z186 Q a b
  by_cases hs : z184 Q a b
  · rw [if_pos hs] at hh ⊢
    exact (eq_div_iff hw.ne').mpr hh
  · rw [if_neg hs] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_right hw.ne'
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z188 (Q : Finset ℕ) (b : Q → Bool) : Finset Q :=
  univ.filter (fun p => b p = true)
lemma z189 (Q : Finset ℕ) (a : Q → Bool) :
    z176 Q a = (5 : ℝ) ^ (z188 Q a).card := by
  rw [← prod_const]
  simp only [z188, prod_filter, z176]
lemma z190 (Q : Finset ℕ) (b : Q → Bool) :
    z183 Q b = (4 : ℝ) ^ (z188 Q b).card := by
  rw [← prod_const]
  simp only [z188, prod_filter, z183]
noncomputable def z191 (Q : Finset ℕ) (b : Q → Bool) : ℕ :=
  ∏ p ∈ z188 Q b, p.val
lemma z192 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : Real.log (z191 Q b) = z125 Q b := by
  rw [z191, Nat.cast_prod, Real.log_prod]
  · simp only [z188, sum_filter, z125]
  · intro p _
    exact_mod_cast (hQ p p.property).ne_zero
lemma z193 (Q : Finset ℕ) (a : Q → Bool)
    (η c : ℝ) (j : ℤ) :
    z171 Q a η c j = (z176 Q a)⁻¹ *
      ∑ b : Q → Bool,
        if z184 Q a b ∧ z169 η c (z125 Q b) = j
        then z183 Q b else 0 := by
  simp only [z171, FiniteLaw.z30, FiniteLaw.average,
    z187, mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases hs : z184 Q a b <;>
    by_cases hb : z169 η c (z125 Q b) = j <;>
      simp [hs, hb, div_eq_mul_inv, mul_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z194 (Q : Finset ℕ) (a : Q → Bool) : Finset ℕ :=
  (z188 Q a).image Subtype.val
lemma z195 (Q : Finset ℕ) (a : Q → Bool) :
    z194 Q a ⊆ Q := by
  intro p hp
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp
  exact u.property
lemma z196 (Q : Finset ℕ) (a : Q → Bool) (p : Q) :
    p.val ∈ z194 Q a ↔ a p = true := by
  constructor
  · intro hp
    obtain ⟨u, hu, he⟩ := mem_image.mp hp
    have hup : u = p := Subtype.ext he
    subst u
    exact (mem_filter.mp hu).2
  · intro hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩
lemma z197 (Q : Finset ℕ) (b : Q → Bool) :
    z191 Q b = ∏ p ∈ z194 Q b, p := by
  rw [z194, prod_image]
  · rfl
  · intro p _ q _ hpq
    exact Subtype.ext hpq
lemma z198 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) : (z191 Q b).primeFactors = z194 Q b := by
  rw [z197, Nat.primeFactors_prod]
  exact fun p hp => hQ p (z195 Q b hp)
lemma z199 (Q : Finset ℕ) (a : Q → Bool) :
    (z194 Q a).card = (z188 Q a).card := by
  exact card_image_iff.mpr (fun _ _ _ _ h => Subtype.ext h)
lemma z200 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (a b : Q → Bool) :
    z184 Q a b ↔
      (z191 Q b).primeFactors ⊆ z194 Q a := by
  rw [z198 Q hQ b]
  constructor
  · intro h p hp
    have hpQ := z195 Q b hp
    exact (z196 Q a ⟨p, hpQ⟩).mpr
      (h ⟨p, hpQ⟩ ((z196 Q b ⟨p, hpQ⟩).mp hp))
  · intro h p hp
    exact (z196 Q a p).mp
      (h ((z196 Q b p).mpr hp))
lemma z201 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    Function.Injective (z191 Q) := by
  intro b c hbc
  have hsets : z194 Q b = z194 Q c := by
    simpa only [z198 Q hQ] using congrArg Nat.primeFactors hbc
  funext p
  have he : (b p = true) ↔ (c p = true) := by
    rw [← z196 Q b p, ← z196 Q c p, hsets]
  cases hb : b p <;> cases hc : c p <;> simp_all
lemma z202 (Q : Finset ℕ) (b : Q → Bool) :
    z191 Q b ∈ z4 Q := by
  rw [z4, z197]
  exact mem_image.mpr ⟨z194 Q b,
    mem_powerset.mpr (z195 Q b), rfl⟩
lemma z203 (Q : Finset ℕ) (q : ℕ) (hq : q ∈ z4 Q) :
    ∃ b : Q → Bool, z191 Q b = q := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hq
  have hSQ := mem_powerset.mp hS
  let b : Q → Bool := fun p => decide (p.val ∈ S)
  have hb : z194 Q b = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
      simpa only [z188, mem_filter, mem_univ, true_and, b,
        decide_eq_true_eq] using hu
    · intro hp
      exact (z196 Q b ⟨p, hSQ hp⟩).mpr (by simp [b, hp])
  exact ⟨b, by rw [z197, hb]⟩
noncomputable def z204 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (Q → Bool) ≃ z4 Q :=
  Equiv.ofBijective (fun b => ⟨z191 Q b, z202 Q b⟩)
    ⟨fun _ _ h => z201 Q hQ (congrArg Subtype.val h), by
      intro q
      obtain ⟨b, hb⟩ := z203 Q q q.property
      exact ⟨b, Subtype.ext hb⟩⟩
noncomputable def z205 (Q : Finset ℕ) (a : Q → Bool)
    (η c : ℝ) (j : ℤ) : ℝ :=
  (5 : ℝ) ^ (-(z194 Q a).card : ℤ) *
    ∑ q ∈ z4 Q,
      if q.primeFactors ⊆ z194 Q a ∧
          z169 η c (Real.log q) = j
      then (4 : ℝ) ^ q.primeFactors.card else 0
lemma z206 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (a : Q → Bool) (η c : ℝ) (j : ℤ) :
    z171 Q a η c j = z205 Q a η c j := by
  rw [z193, z189]
  unfold z205
  rw [z199, zpow_neg, zpow_natCast]
  congr 1
  let F (q : z4 Q) : ℝ :=
    if q.val.primeFactors ⊆ z194 Q a ∧
        z169 η c (Real.log q.val) = j
    then (4 : ℝ) ^ q.val.primeFactors.card else 0
  calc
    _ = ∑ b : Q → Bool, F (z204 Q hQ b) := by
      apply sum_congr rfl
      intro b _
      change _ = if (z191 Q b).primeFactors ⊆ z194 Q a ∧
        z169 η c (Real.log (z191 Q b)) = j
        then (4 : ℝ) ^ (z191 Q b).primeFactors.card else 0
      have hs := z200 Q hQ a b
      rw [z198 Q hQ b] at hs
      simp only [← hs,
        z192 Q hQ b, z198 Q hQ b,
        z199, z190]
    _ = ∑ q : z4 Q, F q := (z204 Q hQ).sum_comp F
    _ = _ := by
      unfold F
      exact sum_coe_sort (z4 Q) (fun q : ℕ =>
        if q.primeFactors ⊆ z194 Q a ∧ z169 η c (Real.log q) = j
        then (4 : ℝ) ^ q.primeFactors.card else 0)
lemma z207 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) :
    z177 Q =
      ∑ q ∈ z4 Q, (4 : ℝ) ^ q.primeFactors.card / (q : ℝ) := by
  unfold z177
  rw [prod_coe_sort Q (fun p : ℕ => 1 + 4 / (p : ℝ))]
  simpa only [prod_const] using
    (z8 Q hQ (fun _ => (4 : ℝ))).symm
lemma z208 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (a : Q → Bool) :
    (∑ q ∈ z4 Q,
      if q.primeFactors ⊆ z194 Q a then (4 : ℝ) ^ q.primeFactors.card else 0) =
        z176 Q a := by
  let F (q : z4 Q) : ℝ :=
    if q.val.primeFactors ⊆ z194 Q a then (4 : ℝ) ^ q.val.primeFactors.card else 0
  have he (b : Q → Bool) : F (z204 Q hQ b) =
      (z124 Q a).weight b * z176 Q a := by
    rw [z186]
    change (if (z191 Q b).primeFactors ⊆ z194 Q a
      then (4 : ℝ) ^ (z191 Q b).primeFactors.card else 0) = _
    have hs := z200 Q hQ a b
    rw [z198 Q hQ b] at hs
    simp only [← hs,
      z198 Q hQ b, z199,
      z190]
  calc
    _ = ∑ q : z4 Q, F q := (sum_coe_sort _ (fun q : ℕ =>
      if q.primeFactors ⊆ z194 Q a then (4 : ℝ) ^ q.primeFactors.card else 0)).symm
    _ = ∑ b : Q → Bool, F (z204 Q hQ b) :=
      ((z204 Q hQ).sum_comp F).symm
    _ = ∑ b : Q → Bool, (z124 Q a).weight b * z176 Q a :=
      sum_congr rfl (fun b _ => he b)
    _ = z176 Q a := by
      rw [← sum_mul, (z124 Q a).total, one_mul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.z209 {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (Z : A → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    μ.z30 (fun x => a < Z x) ≤
      Real.exp (-t * a) * μ.average (fun x => Real.exp (t * Z x)) := by
  calc
    _ ≤ μ.average (fun x => Real.exp (t * Z x) * Real.exp (-t * a)) := by
      apply μ.z32
      intro x
      by_cases hx : a < Z x
      · rw [if_pos hx, ← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith
      · rw [if_neg hx]
        positivity
    _ = _ := by rw [μ.z35]; ring
noncomputable def z210 {ι : Type*} [Fintype ι] (a : ι → Bool) : ℝ :=
  ∑ i, if a i then 1 else 0
lemma z211 {ι : Type*} [Fintype ι] (a : ι → Bool) :
    z210 a = ((univ.filter (fun i => a i = true)).card : ℝ) := by
  exact sum_boole (fun i => a i = true) univ
lemma z212 (q t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (z114 q hq0 hq1).average (fun b => Real.exp (t * (if b then 1 else 0))) =
      1 + q * (Real.exp t - 1) := by
  simp [FiniteLaw.average, z114]
  ring
lemma z213 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (t : ℝ) :
    (FiniteLaw.z38 (fun i => z114 (q i) (hq0 i) (hq1 i))).average
      (fun a => Real.exp (t * z210 a)) =
        ∏ i, (1 + q i * (Real.exp t - 1)) := by
  have he (a : ι → Bool) : Real.exp (t * z210 a) =
      ∏ i, Real.exp (t * (if a i then 1 else 0)) := by
    rw [z210, mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [FiniteLaw.z39
    (fun i => z114 (q i) (hq0 i) (hq1 i))
    (fun _ b => Real.exp (t * (if b then 1 else 0)))]
  simp only [z212]
lemma z214 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (t M : ℝ) (ht : 0 ≤ t) (hM : (∑ i, q i) ≤ M) :
    (FiniteLaw.z38 (fun i => z114 (q i) (hq0 i) (hq1 i))).average
      (fun a => Real.exp (t * z210 a)) ≤ Real.exp ((Real.exp t - 1) * M) := by
  rw [z213]
  have hu : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  calc
    _ ≤ ∏ i, Real.exp (q i * (Real.exp t - 1)) := by
      apply Finset.prod_le_prod
      · intro i _
        exact add_nonneg zero_le_one (mul_nonneg (hq0 i) hu)
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (q i * (Real.exp t - 1))
    _ = Real.exp ((∑ i, q i) * (Real.exp t - 1)) := by
      rw [sum_mul, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
theorem z215 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (t M a : ℝ) (ht : 0 ≤ t) (hM : (∑ i, q i) ≤ M) :
    (FiniteLaw.z38 (fun i => z114 (q i) (hq0 i) (hq1 i))).z30
      (fun b => a < z210 b) ≤
        Real.exp ((Real.exp t - 1) * M - t * a) := by
  apply (FiniteLaw.z209 _ _ a t ht).trans
  calc
    _ ≤ Real.exp (-t * a) * Real.exp ((Real.exp t - 1) * M) :=
      mul_le_mul_of_nonneg_left (z214 q hq0 hq1 t M ht hM)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z216 (p : ℕ) : FiniteLaw Bool :=
  z114 (4 / ((p : ℝ) + 4)) (by positivity) (by
    apply (div_le_one (by positivity)).mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg p))
noncomputable def z217 (Q : Finset ℕ) : FiniteLaw (Q → Bool) :=
  FiniteLaw.z38 (fun p : Q => z216 p)
lemma z218 (p : ℕ) (hp : 0 < p) (b : Bool) :
    (z216 p).weight b * (1 + 4 / (p : ℝ)) =
      if b then 4 / (p : ℝ) else 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hp4 : (p : ℝ) + 4 ≠ 0 := by positivity
  cases b <;> simp only [z216, z114, Bool.false_eq_true, ↓reduceIte]
  all_goals field_simp <;> ring
lemma z219 (Q : Finset ℕ) (b : Q → Bool) :
    (z191 Q b : ℝ) = ∏ p : Q, if b p then (p.val : ℝ) else 1 := by
  rw [z191, Nat.cast_prod]
  simp only [z188, prod_filter]
lemma z220 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (b : Q → Bool) :
    (z217 Q).weight b * z177 Q =
      z183 Q b / (z191 Q b : ℝ) := by
  simp only [z217, FiniteLaw.z38, z177,
    ← prod_mul_distrib]
  rw [z183, z219, ← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  rw [z218 p (hQ p p.property).pos]
  cases b p <;> simp
lemma z221 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (F : ℕ → ℝ) :
    (z217 Q).average (fun b => F (z191 Q b)) =
      (z177 Q)⁻¹ *
        ∑ q ∈ z4 Q, ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * F q := by
  have hS := z179 Q
  let G (q : z4 Q) : ℝ :=
    ((4 : ℝ) ^ q.val.primeFactors.card / (q.val : ℝ)) * F q.val
  have hatom (b : Q → Bool) :
      (z217 Q).weight b * F (z191 Q b) =
        (z177 Q)⁻¹ * G (z204 Q hQ b) := by
    have hw := z220 Q hQ b
    change _ = (z177 Q)⁻¹ *
      ((4 : ℝ) ^ (z191 Q b).primeFactors.card /
        (z191 Q b : ℝ) * F (z191 Q b))
    rw [z198 Q hQ b, z199,
      ← z190]
    calc
      _ = (z177 Q)⁻¹ *
          (((z217 Q).weight b * z177 Q) *
            F (z191 Q b)) := by field_simp [hS.ne']
      _ = _ := by rw [hw]
  unfold FiniteLaw.average
  simp_rw [hatom]
  rw [← mul_sum, (z204 Q hQ).sum_comp G]
  congr 1
  exact sum_coe_sort (z4 Q)
    (fun q : ℕ => ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * F q)
lemma FiniteLaw.z222 {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (μ : ι → FiniteLaw A) (i : ι) (f : A → ℝ) :
    (FiniteLaw.z38 μ).average (fun x => f (x i)) = (μ i).average f := by
  have hh := FiniteLaw.z39 μ (fun j x => if j = i then f x else 1)
  have he (j : ι) : (μ j).average (fun x => if j = i then f x else 1) =
      if j = i then (μ i).average f else 1 := by
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  simpa only [he, prod_ite_eq', mem_univ, ite_true] using hh
lemma z223 (Q : Finset ℕ) :
    (z217 Q).average z210 = ∑ p : Q, 4 / ((p.val : ℝ) + 4) := by
  change (FiniteLaw.z38 (fun p : Q => z216 p)).average
    (fun b : Q → Bool => ∑ p : Q, if b p then 1 else 0) = _
  rw [FiniteLaw.z34]
  apply sum_congr rfl
  intro p _
  rw [FiniteLaw.z222 (fun p : Q => z216 p) p
    (fun b : Bool => if b then 1 else 0)]
  simp [z216, z114, FiniteLaw.average]
lemma z224 (Q : Finset ℕ) :
    (z217 Q).average (z125 Q) =
      ∑ p : Q, (4 / ((p.val : ℝ) + 4)) * Real.log p.val := by
  change (FiniteLaw.z38 (fun p : Q => z216 p)).average
    (fun b : Q → Bool => ∑ p : Q, if b p then Real.log p.val else 0) = _
  rw [FiniteLaw.z34]
  apply sum_congr rfl
  intro p _
  rw [FiniteLaw.z222 (fun p : Q => z216 p) p
    (fun b : Bool => if b then Real.log p.val else 0)]
  simp [z216, z114, FiniteLaw.average]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev z225 (n : ℕ) := Fin n → Bool
noncomputable def z226 {n : ℕ} (f : z225 n → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (z225 n)
lemma z227 {n : ℕ} (f g : z225 n → ℝ) :
    z226 (fun x => f x + g x) = z226 f + z226 g := by
  simp [z226, Finset.sum_add_distrib, add_div]
lemma z228 {n : ℕ} (f g : z225 n → ℝ) :
    z226 (fun x => f x - g x) = z226 f - z226 g := by
  simp [z226, Finset.sum_sub_distrib, sub_div]
lemma z229 {n : ℕ} (f : z225 n → ℝ) (c : ℝ) :
    z226 (fun x => c * f x) = c * z226 f := by
  simp only [z226, ← Finset.mul_sum, mul_div_assoc]
@[simp] lemma z230 {n : ℕ} (c : ℝ) :
    z226 (fun _ : z225 n => c) = c := by
  simp [z226, Finset.sum_const]
lemma z231 {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → z225 n → ℝ) :
    z226 (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, z226 (f i) := by
  simp only [z226, Finset.sum_div]
  rw [Finset.sum_comm]
lemma z232 {n : ℕ} {f g : z225 n → ℝ}
    (h : ∀ x, f x ≤ g x) : z226 f ≤ z226 g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
def z233 (b : Bool) : ℝ := if b then -1 else 1
@[simp] lemma z234 (b : Bool) : z233 (!b) = -z233 b := by
  cases b <;> norm_num [z233]
@[simp] lemma z235 (b : Bool) : z233 b * z233 b = 1 := by
  cases b <;> norm_num [z233]
@[simp] lemma z236 (b : Bool) : |z233 b| = 1 := by
  cases b <;> norm_num [z233]
def walsh {n : ℕ} (S : Finset (Fin n)) (x : z225 n) : ℝ :=
  ∏ i ∈ S, z233 (x i)
@[simp] lemma z237 {n : ℕ} (x : z225 n) : walsh ∅ x = 1 := by
  simp [walsh]
@[simp] lemma abs_walsh {n : ℕ} (S : Finset (Fin n)) (x : z225 n) :
    |walsh S x| = 1 := by
  simp [walsh, Finset.abs_prod]
@[simp] lemma z238 {n : ℕ} (S : Finset (Fin n)) (x : z225 n) :
    walsh S x * walsh S x = 1 := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  simp
def flipBit {n : ℕ} (i : Fin n) : z225 n ≃ z225 n where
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
lemma z239 {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : z225 n) :
    walsh S (flipBit i x) = if i ∈ S then -walsh S x else walsh S x := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hrest : (∏ j ∈ S.erase i, z233 ((flipBit i x) j)) =
        ∏ j ∈ S.erase i, z233 (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [flipBit, Function.update_of_ne (mem_erase.mp hj).1]
    unfold walsh
    rw [← Finset.prod_erase_mul _ _ hi, hrest,
      ← Finset.prod_erase_mul _ (fun j => z233 (x j)) hi]
    simp [flipBit]
  · rw [if_neg hi]
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by intro h; subst j; exact hi hj
    simp [flipBit, Function.update_of_ne hji]
lemma z240 {n : ℕ} (f : z225 n → ℝ) (i : Fin n)
    (hf : ∀ x, f (flipBit i x) = -f x) : z226 f = 0 := by
  have hsum : (∑ x, f (flipBit i x)) = ∑ x, f x :=
    (flipBit i).sum_comp f
  simp_rw [hf] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, f x) = 0 := by linarith
  simp [z226, hz]
lemma z241 {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    z226 (walsh S) = 0 := by
  obtain ⟨i, hi⟩ := hS
  apply z240 _ i
  intro x
  simp [z239, hi]
lemma z242 {n : ℕ} (S T : Finset (Fin n)) :
    z226 (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst T; simp
  · rw [if_neg hST]
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      simpa only [Finset.ext_iff, not_forall] using hST
    obtain ⟨i, hi⟩ := hex
    apply z240 _ i
    intro x
    by_cases hSi : i ∈ S
    · have hTi : i ∉ T := fun h => hi ⟨fun _ => h, fun _ => hSi⟩
      simp [z239, hSi, hTi]
    · have hTi : i ∈ T := by
        by_contra hnot
        apply hi
        simp [hSi, hnot]
      simp [z239, hSi, hTi]
def z243 (n t : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (fun S => S.Nonempty ∧ S.card ≤ t)
noncomputable def z244 {n : ℕ} (f : z225 n → ℝ)
    (S : Finset (Fin n)) : ℝ := z226 (fun x => f x * walsh S x)
noncomputable def z245 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (x : z225 n) : ℝ :=
  ∑ S ∈ z243 n t, z244 f S * walsh S x
noncomputable def z246 {n : ℕ} (f : z225 n → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ z243 n t, |z244 f S|
lemma z247 {n : ℕ} (f : z225 n → ℝ) (t : ℕ) :
    z226 (z245 f t) = 0 := by
  change z226 (fun x => ∑ S ∈ z243 n t, z244 f S * walsh S x) = 0
  rw [z231]
  apply Finset.sum_eq_zero
  intro S hS
  rw [z229, z241 (mem_filter.mp hS).2.1, mul_zero]
lemma z248 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (x : z225 n) : |z245 f t x| ≤ z246 f t := by
  unfold z245 z246
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  simp
lemma z249 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) (hS : S ∈ z243 n t) :
    z226 (fun x => z245 f t x * walsh S x) = z244 f S := by
  simp only [z245, Finset.sum_mul]
  rw [z231]
  simp_rw [mul_assoc, z229, z242]
  simp [hS]
noncomputable def z250 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (a : ℝ) (x : z225 n) : ℝ :=
  (f x - z245 f t x + a) / (1 + a)
lemma z251 {n : ℕ} (f : z225 n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a) (hmass : z246 f t ≤ a) :
    ∀ x, 0 ≤ z250 f t a x := by
  intro x
  apply div_nonneg _ (by linarith)
  have hH := (le_abs_self (z245 f t x)).trans
    ((z248 f t x).trans hmass)
  linarith [hf x]
lemma z252 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (a : ℝ) (hf : z226 f = 1) (ha : 0 ≤ a) :
    z226 (z250 f t a) = 1 := by
  have hden : 1 + a ≠ 0 := by linarith
  unfold z250
  simp only [div_eq_mul_inv]
  simp_rw [mul_comm _ (1 + a)⁻¹]
  rw [z229, z227, z228,
    hf, z247, z230]
  field_simp
  ring
lemma z253 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (a : ℝ) (S : Finset (Fin n)) (hS : S ∈ z243 n t) :
    z244 (z250 f t a) S = 0 := by
  unfold z244 z250
  have heq : (fun x => (f x - z245 f t x + a) / (1 + a) * walsh S x) =
      fun x => (1 + a)⁻¹ *
        ((f x * walsh S x - z245 f t x * walsh S x) + a * walsh S x) := by
    funext x
    ring
  rw [heq, z229, z227, z228,
    z249 f t S hS, z229,
    z241 (mem_filter.mp hS).2.1]
  change (1 + a)⁻¹ * (z244 f S - z244 f S + a * 0) = 0
  ring
theorem z254 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (a : ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : z226 f = 1)
    (ha : 0 ≤ a) (hmass : z246 f t ≤ a) :
    z226 (fun x => |z250 f t a x - f x|) / 2 ≤ 3 * a / 2 := by
  have hden : 0 < 1 + a := by linarith
  have hpoint (x : z225 n) :
      |z250 f t a x - f x| ≤ a * (2 + f x) := by
    have hdiff : z250 f t a x - f x =
        (-z245 f t x + a * (1 - f x)) / (1 + a) := by
      unfold z250
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hden]
    apply (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1 + a)).trans
    have hH := (z248 f t x).trans hmass
    have hF : |1 - f x| ≤ 1 + f x := by
      rw [abs_le]
      constructor <;> linarith [hf x]
    calc
      |-z245 f t x + a * (1 - f x)| ≤
          |z245 f t x| + a * |1 - f x| := by
        simpa [abs_mul, abs_of_nonneg ha] using
          abs_add_le (-z245 f t x) (a * (1 - f x))
      _ ≤ a + a * (1 + f x) := add_le_add hH (mul_le_mul_of_nonneg_left hF ha)
      _ = a * (2 + f x) := by ring
  have hav := z232 hpoint
  rw [z229, z227, z230, hmean] at hav
  linarith
noncomputable def z255 {n : ℕ} (S : Finset (Fin n))
    (z x : z225 n) : ℝ := if ∀ i ∈ S, x i = z i then 1 else 0
lemma z256 {n : ℕ} (S : Finset (Fin n))
    (z x : z225 n) :
    (2 : ℝ) ^ S.card * z255 S z x =
      ∑ T ∈ S.powerset, walsh T z * walsh T x := by
  have hcoord (i : Fin n) : 1 + z233 (z i) * z233 (x i) =
      if x i = z i then (2 : ℝ) else 0 := by
    cases hx : x i <;> cases hz : z i <;> norm_num [z233, hx, hz]
  have hprod : (∏ i ∈ S, (1 + z233 (z i) * z233 (x i))) =
      (2 : ℝ) ^ S.card * z255 S z x := by
    by_cases h : ∀ i ∈ S, x i = z i
    · calc
        (∏ i ∈ S, (1 + z233 (z i) * z233 (x i))) =
            ∏ _i ∈ S, (2 : ℝ) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [hcoord, if_pos (h i hi)]
        _ = (2 : ℝ) ^ S.card * z255 S z x := by
          rw [z255, if_pos h]
          simp
    · have hex : ∃ i ∈ S, x i ≠ z i := by
        push Not at h
        exact h
      obtain ⟨i, hi, hneq⟩ := hex
      have hz : (∏ i ∈ S, (1 + z233 (z i) * z233 (x i))) = 0 := by
        apply Finset.prod_eq_zero hi
        rw [hcoord, if_neg hneq]
      simp [hz, z255, h]
  rw [← hprod, Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_mul_distrib]
  rfl
lemma z257 {n : ℕ} (g : z225 n → ℝ)
    (S : Finset (Fin n)) (z : z225 n) (hmean : z226 g = 1)
    (hcoeff : ∀ T ⊆ S, T.Nonempty → z244 g T = 0) :
    z226 (fun x => g x * z255 S z x) = 1 / (2 : ℝ) ^ S.card := by
  have hsum : (∑ T ∈ S.powerset, walsh T z * z244 g T) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simpa [z244] using hmean
    · intro T hT hne
      rw [hcoeff T (mem_powerset.mp hT) (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
    · simp
  have hscale : (2 : ℝ) ^ S.card * z226 (fun x => g x * z255 S z x) = 1 := by
    calc
      (2 : ℝ) ^ S.card * z226 (fun x => g x * z255 S z x) =
          z226 (fun x => (2 : ℝ) ^ S.card * (g x * z255 S z x)) :=
        (z229 _ _).symm
      _ = z226 (fun x => ∑ T ∈ S.powerset,
          walsh T z * (g x * walsh T x)) := by
        congr 1
        funext x
        rw [mul_left_comm, z256, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = ∑ T ∈ S.powerset, walsh T z * z244 g T := by
        rw [z231]
        apply Finset.sum_congr rfl
        intro T hT
        exact z229 _ _
      _ = 1 := hsum
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mpr
  nlinarith only [hscale]
def z258 {n : ℕ} (g : z225 n → ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ z : z225 n,
    z226 (fun x => g x * z255 S z x) = 1 / (2 : ℝ) ^ S.card
lemma z259 {n : ℕ} (f : z225 n → ℝ)
    (t : ℕ) (a : ℝ) (hmean : z226 f = 1) (ha : 0 ≤ a) :
    z258 (z250 f t a) t := by
  intro S hS z
  apply z257 _ S z (z252 f t a hmean ha)
  intro T hTS hT
  apply z253
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ T,
    hT, (Finset.card_le_card hTS).trans hS⟩
theorem z260 {n : ℕ} (f : z225 n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : z226 f = 1)
    (ha : 0 ≤ a) (hmass : z246 f t ≤ a) :
    (∀ x, 0 ≤ z250 f t a x) ∧
      z226 (z250 f t a) = 1 ∧
      z258 (z250 f t a) t ∧
      z226 (fun x => |z250 f t a x - f x|) / 2 ≤ 3 * a / 2 :=
  ⟨z251 f t a hf ha hmass,
    z252 f t a hmean ha,
    z259 f t a hmean ha,
    z254 f t a hf hmean ha hmass⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
inductive z261 (n : ℕ) where
  | literal (i : Fin n) (positive : Bool)
  | andGate {k : ℕ} (children : Fin k → z261 n)
  | orGate {k : ℕ} (children : Fin k → z261 n)
namespace z261
def eval {n : ℕ} : z261 n → z225 n → Bool
  | .literal i positive, x => if positive then x i else !(x i)
  | .andGate children, x => decide (∀ i, eval (children i) x = true)
  | .orGate children, x => decide (∃ i, eval (children i) x = true)
def depth {n : ℕ} : z261 n → ℕ
  | .literal _ _ => 0
  | .andGate children => 1 + Finset.univ.sup (fun i => depth (children i))
  | .orGate children => 1 + Finset.univ.sup (fun i => depth (children i))
def size {n : ℕ} : z261 n → ℕ
  | .literal _ _ => 1
  | .andGate children => 1 + ∑ i, size (children i)
  | .orGate children => 1 + ∑ i, size (children i)
lemma size_pos {n : ℕ} (c : z261 n) : 0 < c.size := by
  cases c <;> simp [size]
noncomputable def indicator {n : ℕ} (c : z261 n) (x : z225 n) : ℝ :=
  if c.eval x then 1 else 0
lemma z262 {n : ℕ} (c : z261 n) (x : z225 n) :
    |c.indicator x - 1 / 2| = (1 / 2 : ℝ) := by
  unfold indicator
  cases c.eval x <;> norm_num
end z261
def z263 : Prop :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : z261 n), c.depth ≤ 22 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
      (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
      ∀ g : z225 n → ℝ, (∀ x, 0 ≤ g x) → z226 g = 1 →
        z258 g t →
        |z226 (fun x => g x * c.indicator x) - z226 c.indicator| ≤ ε
lemma z264 {n : ℕ} (f : z225 n → ℝ) :
    |z226 f| ≤ z226 (fun x => |f x|) := by
  unfold z226
  rw [abs_div, show |(Fintype.card (z225 n) : ℝ)| =
    (Fintype.card (z225 n) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
lemma z265 {n : ℕ} (c : z261 n)
    (f g : z225 n → ℝ) (hmass : z226 f = z226 g) :
    |z226 (fun x => f x * c.indicator x) -
      z226 (fun x => g x * c.indicator x)| ≤
        z226 (fun x => |f x - g x|) / 2 := by
  have hzero : z226 (fun x => f x - g x) = 0 := by
    rw [z228, hmass, sub_self]
  have heq : z226 (fun x => f x * c.indicator x) -
      z226 (fun x => g x * c.indicator x) =
      z226 (fun x => (f x - g x) * (c.indicator x - 1 / 2)) := by
    have hpoint : (fun x => (f x - g x) * (c.indicator x - 1 / 2)) =
        (fun x => (f x * c.indicator x - g x * c.indicator x) -
          (1 / 2 : ℝ) * (f x - g x)) := by
      funext x
      ring
    rw [hpoint, z228, z228, z229, hzero]
    ring
  rw [heq]
  apply (z264 _).trans
  have hpoint : (fun x => |(f x - g x) * (c.indicator x - 1 / 2)|) =
      (fun x => (1 / 2 : ℝ) * |f x - g x|) := by
    funext x
    rw [abs_mul, c.z262]
    ring
  rw [hpoint, z229]
  exact le_of_eq (by ring)
theorem z263.z266 (hBraverman : z263) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : z261 n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : z225 n → ℝ) (a : ℝ),
          (∀ x, 0 ≤ f x) → z226 f = 1 → 0 ≤ a → z246 f t ≤ a →
          |z226 (fun x => f x * c.indicator x) - z226 c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman
  refine ⟨K, C, hK, hC, ?_⟩
  intro n c hdepth ε hε hεmax t ht f a hf hmean ha hmass
  let g := z250 f t a
  have hcorr := z260 f t a hf hmean ha hmass
  have hBrav := hbound n c hdepth ε hε hεmax t ht g hcorr.1 hcorr.2.1 hcorr.2.2.1
  have hTV := z265 c f g (hmean.trans hcorr.2.1.symm)
  have hTVbound : z226 (fun x => |f x - g x|) / 2 ≤ 3 * a / 2 := by
    simpa only [abs_sub_comm] using hcorr.2.2.2
  calc
    |z226 (fun x => f x * c.indicator x) - z226 c.indicator| ≤
        |z226 (fun x => f x * c.indicator x) -
          z226 (fun x => g x * c.indicator x)| +
        |z226 (fun x => g x * c.indicator x) - z226 c.indicator| :=
      abs_sub_le _ _ _
    _ ≤ 3 * a / 2 + ε := add_le_add (hTV.trans hTVbound) hBrav
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem z267 {ι : Type*} [Fintype ι] [DecidableEq ι]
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
lemma z268 {p : ℕ} (r : ZMod p) (n offset : ℤ)
    (hn : (n : ZMod p) = r) :
    (p : ℤ) ∣ n + offset ↔ r = -(offset : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hn, add_eq_zero_iff_eq_neg]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure z270 (ι : Type*) where
  z305 : ℤ
  labels : Finset ι
namespace z270
variable {ι : Type*} [DecidableEq ι]
def eval (m : z270 ι) (x : ι → ℤ) : ℤ :=
  m.z305 * ∏ j ∈ m.labels, x j
end z270
variable {ι τ : Type*} [DecidableEq ι] [Fintype τ]
def z271 (m : τ → z270 ι) : Finset ι := univ.biUnion (fun t => (m t).labels)
end TPC
end OAI
namespace OAI
namespace TPC
abbrev z272 := Bool × ℕ × ℕ
abbrev z272.mk (b : Bool) (d q : ℕ) : z272 := ⟨b,d,q⟩
abbrev z272.forward (a : z272) := a.1
abbrev z272.tuple (a : z272) := a.2.1
abbrev z272.padding (a : z272) := a.2.2
namespace z272
def flip (a : z272) : z272 := ⟨!a.forward, a.tuple, a.padding⟩
@[simp] lemma flip_flip (a : z272) : a.flip.flip = a := by
  rcases a with ⟨b,d,q⟩
  cases b <;> rfl
def z273 (h : ℕ) (a : z272) : ℤ :=
  (if a.forward then 1 else -1) * (h : ℤ) * a.padding * a.tuple
def divisor (a : z272) : ℤ := (a.padding : ℤ) * a.tuple
@[simp] lemma z274 (h : ℕ) (a : z272) :
    a.flip.z273 h = -a.z273 h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, z273, forward, padding, tuple]
lemma z275 (h : ℕ) (a : z272) : a.divisor ∣ a.z273 h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, z273]
  ring
@[simp] lemma z276 (a : z272) : a.flip.divisor = a.divisor := rfl
lemma z277 (h : ℕ) (a : z272) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.z273 h := hx.add (a.z275 h)
end z272
def z278 (h : ℕ) (w : List z272) : ℤ :=
  (w.map (z272.z273 h)).sum
@[simp] lemma z279 (h : ℕ) : z278 h [] = 0 := rfl
@[simp] lemma z280 (h : ℕ) (a : z272) (w : List z272) :
    z278 h (a :: w) = a.z273 h + z278 h w := rfl
@[simp] lemma z281 (h : ℕ) (u v : List z272) :
    z278 h (u ++ v) = z278 h u + z278 h v := by
  simp [z278]
def z282 (w : List z272) : List z272 := w.reverse.map z272.flip
@[simp] lemma z283 : z282 [] = [] := rfl
@[simp] lemma z284 (a : z272) (w : List z272) :
    z282 (a :: w) = z282 w ++ [a.flip] := by simp [z282]
@[simp] lemma z285 (u v : List z272) :
    z282 (u ++ v) = z282 v ++ z282 u := by simp [z282]
@[simp] lemma z286 (w : List z272) : (z282 w).length = w.length := by
  simp [z282]
@[simp] lemma z287 (w : List z272) : z282 (z282 w) = w := by
  simp [z282, List.map_map, Function.comp_def]
@[simp] lemma z288 (h : ℕ) (w : List z272) :
    z278 h (z282 w) = -z278 h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def z289 (h : ℕ) (x : ℤ) (w : List z272) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.z273 h)) (fun _ => True) x
@[simp] lemma z290 (h : ℕ) (x : ℤ) : z289 h x [] := trivial
@[simp] lemma z291 (h : ℕ) (x : ℤ) (a : z272) (w : List z272) :
    z289 h x (a :: w) ↔ a.divisor ∣ x ∧ z289 h (x + a.z273 h) w := Iff.rfl
lemma z292 (h : ℕ) (x : ℤ) (u v : List z272) :
    z289 h x (u ++ v) ↔
      z289 h x u ∧ z289 h (x + z278 h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, z291, ih, z280]
      simp only [add_assoc, and_assoc]
lemma z289.reverse {h : ℕ} {x : ℤ} {w : List z272} (hw : z289 h x w) :
    z289 h (x + z278 h w) (z282 w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [z284, z292]
      constructor
      · simpa only [z280, add_assoc] using ih hw
      · have hav := a.z277 h x ha
        simpa [z289, z280, add_assoc] using hav
def z293 (h : ℕ) (x : ℤ) (w : List z272) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + z278 h u
lemma z293.reverse {h : ℕ} {x y : ℤ} {w : List z272}
    (hy : z293 h (x + z278 h w) (z282 w) y) :
    z293 h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = z282 v ++ z282 u := by
    simpa only [z287, z285] using congrArg z282 huv
  refine ⟨z282 v, z282 u, hsplit, ?_⟩
  have hsum := congrArg (z278 h) huv
  simp only [z288, z281] at hsum ⊢
  omega
def z294 (u w : List z272) : Prop := u <:+: w ∨ u <:+: z282 w
lemma z295 {u w : List z272} (hu : u <:+: w) :
    z282 u <:+: z282 w := hu.reverse.map z272.flip
lemma z294.trans {u v w : List z272}
    (hu : z294 u v) (hv : z294 v w) : z294 u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (z295 hv))
  · exact Or.inl (hu.trans (by simpa using z295 hv))
def z296 (P : List z272 → Prop) (w : List z272) : Prop :=
  P w ∧ ∀ u, z294 u w → u.length < w.length → ¬P u
def z297 (w : List z272) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def z298 (w : List z272) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    z297 w p i → z297 w p k → z297 w p j
def z299 (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List z272) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ z298 w ∧
  ∃ p, z297 w p 0 ∧ ¬z297 w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ z278 h (w.drop a)
def z300 (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
    (w : List z272) : Prop :=
  z289 h x w ∧ z296 (z299 h s supply) w
def z301 (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) : Prop :=
  ∃ w, z300 h s supply x w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def z302 : List z272 → Finset ℕ
  | [] => ∅
  | a :: w => a.tuple.primeFactors ∪ z302 w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure z303 (ι : Type*) where
  word : List z272
  labels : Fin word.length → Finset ι
namespace z303
variable {ι : Type*} [DecidableEq ι]
def Realizes (w : z303 ι) (value : ι → ℕ) : Prop :=
  ∀ i, ∏ j ∈ w.labels i, value j = (w.word[i.val]'i.isLt).tuple
end z303
namespace z303
variable {ι : Type*} [DecidableEq ι]
end z303
end TPC
end OAI
namespace OAI
namespace TPC
structure z304 (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ
namespace z304
variable {α : Type*}
def step (w : z304 α) (value : α → ℕ) (j : ℕ) : z272 :=
  ⟨w.forward j,value (w.label j) * w.otherColumns j,w.padding j⟩
def word (w : z304 α) (value : α → ℕ) : List z272 :=
  List.ofFn (fun j : Fin w.length => w.step value j)
end z304
end TPC
end OAI
namespace OAI
namespace TPC
open BinaryTree
variable {V : Type*}
def z307 : BinaryTree V → List V
  | .nil => []
  | .node v children siblings => v :: (z307 children ++ z307 siblings)
def z308 : BinaryTree V → List V
  | .nil => []
  | .node v _ siblings => v :: z308 siblings
def z309 : BinaryTree V → V → V → Prop
  | .nil, _, _ => False
  | .node v children siblings, x, y =>
      (x = v ∧ y ∈ z308 children) ∨ (y = v ∧ x ∈ z308 children) ∨
        z309 children x y ∨ z309 siblings x y
@[simp] lemma z310 (t : BinaryTree V) : (z307 t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [z307, hl, hr]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
universe u
lemma z311 {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (z307 t).Nodup) (hcover : ∀ v, v ∈ z307 t) :
    t.numNodes = Fintype.card V := by
  rw [← z310]
  apply le_antisymm ht.length_le_card
  have hsurj : Function.Surjective (fun i : Fin (z307 t).length => (z307 t).get i) := by
    intro v
    exact List.mem_iff_get.mp (hcover v)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
structure z312 (N segments : ℕ) where
  vertices : ℕ
  vertex_bound : vertices ≤ N
  graph : SimpleGraph (Fin vertices)
  acyclic : graph.IsAcyclic
  tree : BinaryTree (Fin vertices)
  nodup : (z307 tree).Nodup
  cover : ∀ v, v ∈ z307 tree
  adjacent : ∀ a b, z309 tree a b ↔ graph.Adj a b
  color : Fin vertices → Bool
  start : Fin segments → Fin vertices
  finish : Fin segments → Fin vertices
  walk : ∀ i, graph.Walk (start i) (finish i)
  reduced : ∀ i, List.IsChain (· ≠ ·) (walk i).edges
namespace z312
variable {N segments : ℕ}
def index (d : z312 N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(z307 d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [z310, z311 d.tree d.nodup d.cover,
      Fintype.card_fin] at hlt
    exact hlt.trans_le d.vertex_bound⟩
end z312
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace z261
end z261
lemma z313 (d : ℕ) (hd : Squarefree d) (n : ℤ) :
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z314 (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
variable {α : Type*} [Fintype α] [DecidableEq α]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def z315 (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]
@[simp] lemma z316 (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) (hx : x.val < p) :
    (z315 B p hp hpB).weight x = (p : ℝ)⁻¹ := by
  simp [z315, hx]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.z317 {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    μ.z30 E ≤ μ.z30 F := by
  apply μ.z32
  intro x
  by_cases he : E x
  · simp only [if_pos he, if_pos (h x he), le_refl]
  · simp only [if_neg he]
    split_ifs <;> norm_num
theorem z318 (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (z315 B p hp hpB).z30
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (z315 B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [z316 B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [z316 B p hp hpB x hxp, if_neg hxr,
          mul_zero, if_neg hx]
      · simp only [z315, if_neg hxp, zero_mul, if_neg hx]
  unfold FiniteLaw.z30 FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp
def z319 (w : List z272) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z321 (Q : Finset ℕ) (B : ℕ)
    (n : ℤ) (z : Q → Fin B) (p : Q) : Bool :=
  decide ((p.val : ℤ) ∣ (z p).val + n)
lemma z322 (B p : ℕ) (hp : 2 ≤ p) (hpB : p ≤ B)
    (n : ℤ) (b : Bool) :
    (z315 B p (by omega) hpB).z30
      (fun z => decide ((p : ℤ) ∣ (z.val : ℤ) + n) = b) =
        (z174 p hp).weight b := by
  have he (z : Fin B) : (p : ℤ) ∣ (z.val : ℤ) + n ↔
      (z.val : ZMod p) = -(n : ZMod p) :=
    z268 (z.val : ZMod p) z.val n (by simp)
  have hh : (z315 B p (by omega) hpB).z30
      (fun z => (p : ℤ) ∣ (z.val : ℤ) + n) = (p : ℝ)⁻¹ := by
    simpa only [he] using z318 B p (by omega) hpB (-(n : ZMod p))
  cases b
  · have hc := FiniteLaw.z57 (z315 B p (by omega) hpB)
      (fun z => (p : ℤ) ∣ (z.val : ℤ) + n)
    rw [hh] at hc
    simpa [z174, z114, one_div] using hc
  · simpa [z174, z114, one_div] using hh
lemma z323 (Q : Finset ℕ) (B : ℕ)
    (hQ : ∀ p ∈ Q, 2 ≤ p) (hQB : ∀ p ∈ Q, p ≤ B) (n : ℤ)
    (F : (Q → Bool) → ℝ) :
    (FiniteLaw.z38 (fun p : Q =>
      z315 B p.val (by have := hQ p p.property; omega) (hQB p p.property))).average
        (fun z => F (z321 Q B n z)) =
          (z175 Q hQ).average F := by
  exact FiniteLaw.z104
    (fun p : Q => z315 B p.val (by have := hQ p p.property; omega) (hQB p p.property))
    (fun p : Q => z174 p (hQ p p.property))
    (fun p (z : Fin B) => decide ((p.val : ℤ) ∣ (z.val : ℤ) + n))
    (fun p b => z322 B p (hQ p p.property) (hQB p p.property) n b) F
lemma z324 (Q : Finset ℕ) (B : ℕ)
    (hQ : ∀ p ∈ Q, 2 ≤ p) (hQB : ∀ p ∈ Q, p ≤ B) (n : ℤ)
    (F : (Q → Bool) → ℝ) :
    (FiniteLaw.z38 (fun p : Q =>
      z315 B p.val (by have := hQ p p.property; omega) (hQB p p.property))).average
        (fun z => z176 Q (z321 Q B n z) *
          F (z321 Q B n z)) /
            z177 Q = (z123 Q hQ).average F := by
  rw [z323 Q B hQ hQB n (fun a => z176 Q a * F a),
    z182 Q hQ F]
  exact mul_div_cancel_left₀ _ (z179 Q).ne'
lemma z325 (Q : Finset ℕ) (B : ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B) (n : ℤ)
    (η c : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (bins : Finset ℤ) :
    (FiniteLaw.z38 (fun p : Q =>
      z315 B p.val (hQ p p.property).pos (hQB p p.property))).average
        (fun z => z176 Q (z321 Q B n z) *
          ∑ j ∈ bins, (z205 Q (z321 Q B n z) η c j) ^ 2) /
            z177 Q ≤
      (z109 Q (fun p hp => (hQ p hp).two_le)).z30
        (fun x => |z110 Q x| ≤ 1) := by
  simp_rw [← z206 Q hQ]
  rw [z324 Q B (fun p hp => (hQ p hp).two_le) hQB n
    (fun a => ∑ j ∈ bins, (z171 Q a η c j) ^ 2)]
  exact z172 Q _ η c hη hη1 bins
theorem z50.z326 (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (B : ℕ) (n : ℤ) (bins : Finset ℤ),
      1 ≤ L → 0 < η → η ≤ 1 →
      ∀ hQB : ∀ p ∈ z140 E L, p ≤ B,
      (FiniteLaw.z38 (fun p : z140 E L =>
        z315 B p.val (z165 p.property).pos
          (hQB p p.property))).average (fun z =>
            z176 _ (z321 _ B n z) *
              ∑ j ∈ bins, (z205 _ (z321 _ B n z) η c j) ^ 2) /
                z177 (z140 E L) ≤ C / L := by
  obtain ⟨C, hC, hbound⟩ := hP.z166 E
  refine ⟨C, hC, fun L η c B n bins hL hη hη1 hQB => ?_⟩
  exact (z325 (z140 E L) B
    (fun _ hp => z165 hp) hQB n η c hη hη1 bins).trans (hbound L hL)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma z327 (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    z140 E L = z140 E 1 ∪
      z133 E false (Real.exp 1) (Real.exp L) := by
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
lemma z328 (E : Finset ℕ) (L : ℝ) :
    Disjoint (z140 E 1)
      (z133 E false (Real.exp 1) (Real.exp L)) := by
  apply disjoint_left.mpr
  intro p hp hb
  have hp1 := (mem_Icc.mp (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hp2 := (mem_Ioc.mp (mem_filter.mp hb).1).1
  omega
theorem z50.z329 (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ z140 E L, 1 / (p : ℝ)) ≤ (3 / 4 : ℝ) * Real.log L + C := by
  obtain ⟨K, hK, hband⟩ := hP.z136 E
  refine ⟨(∑ p ∈ z140 E 1, 1 / (p : ℝ)) + 4 * K,
    add_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity), fun L hL => ?_⟩
  rw [z327 E L hL, sum_union (z328 E L)]
  have hb := (abs_le.mp (hband false 1 L le_rfl hL)).2
  norm_num [z44] at hb
  simp only [one_div]
  linarith
lemma z330 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (∑ p : Q, 5 / ((p.val : ℝ) + 4)) ≤ 5 * ∑ p ∈ Q, 1 / (p : ℝ) := by
  rw [← sum_coe_sort Q (fun p : ℕ => 1 / (p : ℝ)), mul_sum]
  apply sum_le_sum
  intro p _
  have hp : (0 : ℝ) < p.val := by exact_mod_cast (by have := hQ p p.property; omega : 0 < p.val)
  calc
    5 / ((p.val : ℝ) + 4) ≤ 5 / (p.val : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hp (by linarith)
    _ = _ := by ring
theorem z50.z331 (hP : z50) (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (∑ p : z140 E L, 5 / ((p.val : ℝ) + 4)) ≤ 4 * Real.log L := by
  obtain ⟨C, hC, hmass⟩ := hP.z329 E
  filter_upwards [eventually_ge_atTop (Real.exp (20 * C)), eventually_ge_atTop (1 : ℝ)]
    with L hLC hL
  have hlog : 20 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  have hh := z330 (z140 E L)
    (fun _ hp => (z165 hp).two_le)
  nlinarith [hmass L hL]
theorem z50.z332 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (z123 (z140 E L)
        (fun _ hp => (z165 hp).two_le)).z30
          (fun a => 400 * Real.log L < z210 a) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.z331 E, eventually_ge_atTop (1 : ℝ)] with L hM hL
  let Q := z140 E L
  have hQ : ∀ p ∈ Q, 2 ≤ p := fun _ hp => (z165 hp).two_le
  have hq0 (p : Q) : 0 ≤ 5 / ((p.val : ℝ) + 4) := by positivity
  have hq1 (p : Q) : 5 / ((p.val : ℝ) + 4) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast hQ p p.property
    linarith
  have hb := z215 (fun p : Q => 5 / ((p.val : ℝ) + 4)) hq0 hq1
    1 (4 * Real.log L) (400 * Real.log L) (by norm_num) hM
  change (z123 Q hQ).z30 _ ≤ _
  calc
    _ ≤ Real.exp ((Real.exp 1 - 1) * (4 * Real.log L) - 1 * (400 * Real.log L)) := hb
    _ ≤ Real.exp (-100 * Real.log L) := by
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
      nlinarith [Real.exp_one_lt_three]
    _ = L ^ (-100 : ℝ) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]
      congr 1
      ring
theorem z50.z333 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (n : ℤ)
      (hQB : ∀ p ∈ z140 E L, p ≤ B),
      (FiniteLaw.z38 (fun p : z140 E L =>
        z315 B p.val (z165 p.property).pos
          (hQB p p.property))).average (fun z =>
            z176 _ (z321 _ B n z) *
              if 400 * Real.log L < z210 (z321 _ B n z)
              then 1 else 0) / z177 (z140 E L) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.z332 E] with L hL
  intro B n hQB
  rw [z324 (z140 E L) B
    (fun _ hp => (z165 hp).two_le) hQB n
    (fun a => if 400 * Real.log L < z210 a then 1 else 0)]
  exact hL
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter MeasureTheory
open scoped Classical
lemma z334 (E : Finset ℕ) (one : Bool) (a b : ℝ) :
    (∑ p ∈ z133 E one a b, Real.log p / p) =
      ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (p : ℝ)⁻¹ * z131 E one p := by
  rw [z133, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hs : z43 one p ∧ p ∉ E
  · simp only [if_pos hs, z131]
    ring
  · simp [z131, hs]
theorem z50.z335 (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ z140 E L, Real.log p / p) ≤ (3 / 4 : ℝ) * L + C := by
  obtain ⟨K, hK, herror⟩ := hP.z70 E
  let C₀ := ∑ p ∈ z140 E 1, Real.log p / p
  have hC₀ : 0 ≤ C₀ := sum_nonneg (fun p _ => div_nonneg (z53 p) (Nat.cast_nonneg p))
  refine ⟨C₀ + 3 * K, by positivity, fun L hL => ?_⟩
  have hab : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL
  have hxp (x : ℝ) (hx : x ∈ Set.Icc (Real.exp 1) (Real.exp L)) : 0 < x :=
    (Real.exp_pos 1).trans_le hx.1
  have hh := z76 (z131 E false) (z44 false)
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
      rw [z132]
      apply herror false x
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact he.trans hx.1)
  rw [← z334] at hh
  have hi : (∫ x in Real.exp 1..Real.exp L, x⁻¹) = L - 1 := by
    rw [integral_inv_of_pos (Real.exp_pos _) (Real.exp_pos _),
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  rw [hi, Real.log_exp] at hh
  norm_num [z44] at hh
  rw [z327 E L hL, sum_union (z328 E L)]
  have hu := (abs_le.mp hh).2
  change C₀ + _ ≤ _
  linarith
theorem z50.z336 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (∑ p : z140 E L, (4 / ((p.val : ℝ) + 4)) * Real.log p.val) ≤ 4 * L := by
  obtain ⟨C, hC, hbound⟩ := hP.z335 E
  filter_upwards [eventually_ge_atTop (4 * C), eventually_ge_atTop (1 : ℝ)] with L hLC hL
  have hh : (∑ p : z140 E L, (4 / ((p.val : ℝ) + 4)) * Real.log p.val) ≤
      4 * ∑ p ∈ z140 E L, Real.log p / p := by
    rw [← sum_coe_sort _ (fun p : ℕ => Real.log p / p), mul_sum]
    apply sum_le_sum
    intro p _
    have hp : (0 : ℝ) < p.val := by exact_mod_cast (z165 p.property).pos
    calc
      (4 / ((p.val : ℝ) + 4)) * Real.log p.val ≤ (4 / p.val) * Real.log p.val :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hp (by linarith)) (z53 p.val)
      _ = _ := by ring
  nlinarith [hbound L hL]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma FiniteLaw.z337 {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (Z : A → ℝ) (hZ : ∀ x, 0 ≤ Z x) (t : ℝ) (ht : 0 < t) :
    μ.z30 (fun x => t < Z x) ≤ μ.average Z / t := by
  calc
    _ ≤ μ.average (fun x => Z x / t) := by
      apply μ.z32
      intro x
      by_cases hx : t < Z x
      · rw [if_pos hx]
        exact (one_le_div ht).mpr hx.le
      · rw [if_neg hx]
        exact div_nonneg (hZ x) ht.le
    _ = _ := by
      simp only [div_eq_mul_inv, μ.z35]
lemma FiniteLaw.z338 {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (E F : A → Prop) :
    1 - μ.z30 (fun x => ¬ E x) - μ.z30 (fun x => ¬ F x) ≤
      μ.z30 (fun x => E x ∧ F x) := by
  have hh := μ.z32 (f := fun x =>
    1 - (if ¬ E x then 1 else 0) - (if ¬ F x then 1 else 0))
    (g := fun x => if E x ∧ F x then 1 else 0) (fun x => by
      by_cases he : E x <;> by_cases hf : F x <;> simp [he, hf])
  simpa [FiniteLaw.average, FiniteLaw.z30, mul_sub,
    sum_sub_distrib, μ.total] using hh
lemma z339 {ι : Type*} [Fintype ι] (a : ι → Bool) : 0 ≤ z210 a := by
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num
lemma z340 (Q : Finset ℕ) (b : Q → Bool) : 0 ≤ z125 Q b := by
  apply sum_nonneg
  intro p _
  split_ifs
  · exact z53 p.val
  · exact le_refl _
theorem z50.z341 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (z217 (z140 E L)).average z210 ≤ 4 * Real.log L := by
  filter_upwards [hP.z331 E] with L hL
  rw [z223]
  refine le_trans (sum_le_sum fun p _ => ?_) hL
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
theorem z50.z342 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (1 / 2 : ℝ) ≤ (z217 (z140 E L)).z30
        (fun b => z210 b ≤ 100 * Real.log L ∧
          z125 (z140 E L) b ≤ 98 * L) := by
  filter_upwards [hP.z341 E,
    hP.z336 E, eventually_ge_atTop (2 : ℝ)]
      with L hc hl hL
  let Q := z140 E L
  let μ := z217 Q
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlog : 0 < Real.log L := Real.log_pos (lt_of_lt_of_le (by norm_num) hL)
  have hcount : μ.z30 (fun b => 100 * Real.log L < z210 b) ≤ 1 / 25 := by
    apply (μ.z337 z210 z339
      (100 * Real.log L) (by positivity)).trans
    calc
      _ ≤ (4 * Real.log L) / (100 * Real.log L) :=
        div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; norm_num
  have hsize : μ.z30 (fun b => 98 * L < z125 Q b) ≤ 2 / 49 := by
    apply (μ.z337 (z125 Q) (z340 Q)
      (98 * L) (by positivity)).trans
    calc
      _ ≤ (4 * L) / (98 * L) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        change (z217 Q).average (z125 Q) ≤ 4 * L
        rw [z224]
        exact hl
      _ = _ := by field_simp; norm_num
  have hh := μ.z338 (fun b => z210 b ≤ 100 * Real.log L)
    (fun b => z125 Q b ≤ 98 * L)
  simp only [not_le] at hh
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z343 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) (n : ℤ) :
    (z191 Q b : ℤ) ∣ n ↔
      ∀ p : Q, b p = true → (p.val : ℤ) ∣ n := by
  rw [z191, Nat.cast_prod]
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
lemma z344 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℤ) (q : ℕ) (hq : q ∈ z4 Q) :
    q.primeFactors ⊆ z194 Q (fun p => decide ((p.val : ℤ) ∣ n)) ↔
      (q : ℤ) ∣ n := by
  obtain ⟨b, rfl⟩ := z203 Q q hq
  rw [← z200 Q hQ,
    z343 Q hQ b n]
  simp only [z184, decide_eq_true_eq]
lemma z345 (η c x : ℝ) (j : ℤ) (hη : 0 < η) :
    z169 η c x = j ↔ (j : ℝ) * η ≤ x + c ∧ x + c < ((j : ℝ) + 1) * η := by
  rw [z169, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
lemma z346 (Q : Finset ℕ) (n : ℤ) :
    z194 Q (fun p => decide ((p.val : ℤ) ∣ n)) =
      Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    have hpQ := z195 Q _ hp
    exact mem_filter.mpr ⟨hpQ, by
      simpa using (z196 Q _ ⟨p, hpQ⟩).mp hp⟩
  · intro hp
    exact (z196 Q _ ⟨p, (mem_filter.mp hp).1⟩).mpr
      (by simpa using (mem_filter.mp hp).2)
noncomputable def z347 (Q : Finset ℕ) (n : ℤ) (η c : ℝ) (j : ℤ) : ℝ :=
  (5 : ℝ) ^ (-((Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n)).card : ℤ)) *
    ∑ q ∈ z4 Q,
      if (q : ℤ) ∣ n ∧ (j : ℝ) * η ≤ Real.log q + c ∧
          Real.log q + c < ((j : ℝ) + 1) * η
      then (4 : ℝ) ^ q.primeFactors.card else 0
lemma z348 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (n : ℤ) (η c : ℝ) (j : ℤ) (hη : 0 < η) :
    z205 Q (fun p => decide ((p.val : ℤ) ∣ n)) η c j =
      z347 Q n η c j := by
  unfold z205 z347
  rw [z346]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [← z346 Q n]
  simp only [z344 Q hQ n q hq,
    z345 η c (Real.log q) j hη]
lemma z349 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (n : ℤ) :
    (∑ q ∈ z4 Q, if (q : ℤ) ∣ n then (4 : ℝ) ^ q.primeFactors.card else 0) =
      (5 : ℝ) ^ (Q.filter (fun (p : ℕ) => (p : ℤ) ∣ n)).card := by
  have hh := z208 Q hQ (fun p => decide ((p.val : ℤ) ∣ n))
  rw [z189, ← z199,
    z346] at hh
  convert! hh using 1
  apply sum_congr rfl
  intro q hq
  have hd := z344 Q hQ n q hq
  rw [z346] at hd
  simp only [hd]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z350 (L η : ℝ) : Finset ℤ :=
  Icc 0 ⌊100 * L / η⌋
lemma z351 (L η : ℝ) (j : ℤ) (hη : 0 < η) :
    j ∈ z350 L η ↔ 0 ≤ j ∧ (j : ℝ) * η ≤ 100 * L := by
  rw [z350, mem_Icc, Int.le_floor, le_div_iff₀ hη]
lemma z352 {L η x : ℝ} (hη : 0 < η)
    (hx : 0 ≤ x) (hxL : x ≤ 100 * L) :
    z169 η 0 x ∈ z350 L η := by
  change ⌊(x + 0) / η⌋ ∈ Icc 0 ⌊100 * L / η⌋
  rw [add_zero, mem_Icc]
  exact ⟨Int.floor_nonneg.mpr (div_nonneg hx hη.le),
    Int.floor_mono (div_le_div_of_nonneg_right hxL hη.le)⟩
lemma z353 (L η : ℝ) (hL : 0 ≤ L) (hη : 0 < η) :
    ((z350 L η).card : ℝ) ≤ 100 * L / η + 1 := by
  have hf : 0 ≤ ⌊100 * L / η⌋ := Int.floor_nonneg.mpr (by positivity)
  have hc : ((z350 L η).card : ℝ) = (⌊100 * L / η⌋ : ℝ) + 1 := by
    have hh := Int.card_Icc_of_le 0 ⌊100 * L / η⌋
      (show (0 : ℤ) ≤ ⌊100 * L / η⌋ + 1 by omega)
    simp only [sub_zero] at hh
    change ((Icc (0 : ℤ) ⌊100 * L / η⌋).card : ℝ) = _
    exact_mod_cast hh
  rw [hc]
  linarith [Int.floor_le (100 * L / η)]
def z354 (L η : ℝ) (d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    z169 η 0 (Real.log (d * q : ℕ)) ∈ z350 L η
lemma z355 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (b : Q → Bool) :
    ((z191 Q b).primeFactors.card : ℝ) = z210 b := by
  rw [z198 Q hQ b, z199,
    z211]
  rfl
lemma z356 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {L η : ℝ} (hη : 0 < η) (d : ℕ) (hd : 0 < d)
    (hdL : Real.log d ≤ 2 * L) (b : Q → Bool)
    (hb : z210 b ≤ 100 * Real.log L ∧ z125 Q b ≤ 98 * L) :
    z354 L η d (z191 Q b) := by
  refine ⟨?_, ?_⟩
  · rw [z355 Q hQ b]
    exact hb.1
  · apply z352 hη (z53 _)
    have hq : 0 < z191 Q b :=
      z6 Q hQ (z202 Q b)
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hq0 : (z191 Q b : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Nat.cast_mul, Real.log_mul hd0 hq0, z192 Q hQ b]
    linarith [hb.2]
lemma z357 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (z217 Q).z30
      (fun b => z210 b ≤ 100 * Real.log L ∧ z125 Q b ≤ 98 * L))
    (d : ℕ) (hd : 0 < d) (hdL : Real.log d ≤ 2 * L) :
    (1 / 2 : ℝ) ≤ (z217 Q).z30
      (fun b => z354 L η d (z191 Q b)) := by
  apply hhalf.trans
  apply FiniteLaw.z32
  intro b
  by_cases hb : z210 b ≤ 100 * Real.log L ∧ z125 Q b ≤ 98 * L
  · have he := z356 Q hQ hη d hd hdL b hb
    simp only [if_pos hb, if_pos he, le_refl]
  · simp only [if_neg hb]
    split_ifs <;> norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z358 (Q : Finset ℕ) (L η : ℝ) (d : ℕ) : ℝ :=
  ∑ q ∈ z4 Q,
    if z354 L η d q then
      (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0
noncomputable def z359 (D Q : Finset ℕ) (L η : ℝ) : ℝ :=
  ∑ j ∈ z350 L η, ∑ d ∈ D, ∑ q ∈ z4 Q,
    if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
        (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
    then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0
lemma z360 (L η : ℝ) (d q : ℕ) (hη : 0 < η) :
    (∑ j ∈ z350 L η,
      if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
          Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
      then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0) =
      if z354 L η d q then
        (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0 := by
  have hi (j : ℤ) :
      ((j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
        Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η) ↔
        z169 η 0 (Real.log (d * q : ℕ)) = j := by
    simpa only [add_zero] using
      (z345 η 0 (Real.log (d * q : ℕ)) j hη).symm
  simp only [hi, z354]
  by_cases hc : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L
  · simp [hc]
  · simp [hc]
lemma z361 (D Q : Finset ℕ) (L η : ℝ) (hη : 0 < η) :
    z359 D Q L η = ∑ d ∈ D, z358 Q L η d := by
  unfold z359 z358
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  exact z360 L η d q hη
lemma z362 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (L η : ℝ) (d : ℕ) :
    z358 Q L η d =
      (z177 Q / d) * (z217 Q).z30
        (fun b => z354 L η d (z191 Q b)) := by
  let T : ℝ := ∑ q ∈ z4 Q,
    ((4 : ℝ) ^ q.primeFactors.card / (q : ℝ)) *
      (if z354 L η d q then 1 else 0)
  have hP := z221 Q hQ
    (fun q => if z354 L η d q then 1 else 0)
  change (z217 Q).z30
    (fun b => z354 L η d (z191 Q b)) =
      (z177 Q)⁻¹ * T at hP
  have he : z358 Q L η d = (1 / (d : ℝ)) * T := by
    unfold z358 T
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    by_cases h : z354 L η d q
    · simp only [if_pos h, mul_one, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · simp only [if_neg h, mul_zero]
  rw [he, hP]
  have hS := z179 Q
  simp only [div_eq_mul_inv, one_mul]
  symm
  calc
    _ = (z177 Q * (z177 Q)⁻¹) *
        ((d : ℝ)⁻¹ * T) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hS.ne', one_mul]
lemma z363 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (z217 Q).z30
      (fun b => z210 b ≤ 100 * Real.log L ∧ z125 Q b ≤ 98 * L))
    (d : ℕ) (hd : 0 < d) (hdL : Real.log d ≤ 2 * L) :
    (z177 Q / d) * (1 / 2) ≤ z358 Q L η d ∧
      z358 Q L η d ≤ z177 Q / d := by
  rw [z362 Q hQ]
  have hfactor : 0 ≤ z177 Q / (d : ℝ) :=
    div_nonneg (z179 Q).le (Nat.cast_nonneg d)
  constructor
  · exact mul_le_mul_of_nonneg_left
      (z357 Q hQ hη hhalf d hd hdL) hfactor
  · exact (mul_le_mul_of_nonneg_left
      ((z217 Q).z41 _) hfactor).trans_eq (mul_one _)
theorem z364 (D Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {L η : ℝ} (hη : 0 < η)
    (hhalf : (1 / 2 : ℝ) ≤ (z217 Q).z30
      (fun b => z210 b ≤ 100 * Real.log L ∧ z125 Q b ≤ 98 * L))
    (hD : ∀ d ∈ D, 0 < d ∧ Real.log d ≤ 2 * L) :
    (1 / 2 : ℝ) * z177 Q * (∑ d ∈ D, 1 / (d : ℝ)) ≤
        z359 D Q L η ∧
      z359 D Q L η ≤
        z177 Q * (∑ d ∈ D, 1 / (d : ℝ)) := by
  rw [z361 D Q L η hη]
  have hl : (1 / 2 : ℝ) * z177 Q * (∑ d ∈ D, 1 / (d : ℝ)) =
      ∑ d ∈ D, (z177 Q / d) * (1 / 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  have hu : z177 Q * (∑ d ∈ D, 1 / (d : ℝ)) =
      ∑ d ∈ D, z177 Q / d := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [hl, hu]
  constructor
  · exact sum_le_sum fun d hd =>
      (z363 Q hQ hη hhalf d (hD d hd).1 (hD d hd).2).1
  · exact sum_le_sum fun d hd =>
      (z363 Q hQ hη hhalf d (hD d hd).1 (hD d hd).2).2
theorem z50.z365 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : Finset ℕ) (η : ℝ), 0 < η →
      (∀ d ∈ D, 0 < d ∧ Real.log d ≤ 2 * L) →
      (1 / 2 : ℝ) * z177 (z140 E L) *
          (∑ d ∈ D, 1 / (d : ℝ)) ≤ z359 D (z140 E L) L η ∧
        z359 D (z140 E L) L η ≤
          z177 (z140 E L) * (∑ d ∈ D, 1 / (d : ℝ)) := by
  filter_upwards [hP.z342 E] with L hL
  intro D η hη hD
  exact z364 D _ (fun _ hp => z165 hp) hη hL hD
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z366 (W L : ℝ) : ℕ :=
  ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊
lemma z367 (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    z138 (L ^ (199 / 200 : ℝ)) W (z366 W L) ≤ L := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (z366 W L : ℝ) ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W) :=
    Nat.floor_le (by positivity)
  have hj' := (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
  unfold z138
  calc
    _ = Real.exp (Real.log L * (199 / 200 : ℝ) + 6 * W * z366 W L) := by
      rw [Real.rpow_def_of_pos hLp, Real.exp_add]
    _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L := Real.exp_log hLp
lemma z368 (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ z366 W L := by
  filter_upwards [eventually_ge_atTop (Real.exp (1200 * W))] with L hL
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have hl : 1200 * W ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hL
  have hl0 : 0 ≤ Real.log L := le_trans (by positivity : (0 : ℝ) ≤ 1200 * W) hl
  unfold z366
  apply (Nat.le_floor_iff (by positivity : 0 ≤ ((1 / 200 : ℝ) * Real.log L) / (6 * W))).mpr
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 6 * W)).mpr
  linarith
theorem z50.z369 (hP : z50)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ z366 W L ∧
      z138 (L ^ (199 / 200 : ℝ)) W (z366 W L) ≤ L ∧
      ∀ i : ℕ, (z139 E (L ^ (199 / 200 : ℝ)) W i).Nonempty ∧
        W ≤ (∑ p ∈ z139 E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ∧
        (∑ p ∈ z139 E (L ^ (199 / 200 : ℝ)) W i, 1 / (p : ℝ)) ≤ 2 * W := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  obtain ⟨A₀, _, hmass⟩ := hP.z150 E W hWp
  have hlarge := (tendsto_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop A₀)
  filter_upwards [eventually_ge_atTop (1 : ℝ), z368 W hWp,
    hlarge] with L hL hJ hA
  exact ⟨hJ, z367 W L hWp hL,
    hmass (L ^ (199 / 200 : ℝ)) hA⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure z370 (R N : ℕ) where
  forward : Fin R → Bool
  row : Fin N → Fin R
  isPadding : Fin N → Bool
  prime : Fin N → ℕ
namespace z370
variable {R N : ℕ}
def slots (a : z370 R N) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => a.row j = i ∧ a.isPadding j = b)
def factor (a : z370 R N) (i : Fin R) (b : Bool) : ℕ :=
  ∏ j ∈ a.slots i b, a.prime j
def word (a : z370 R N) : List z272 :=
  List.ofFn (fun i => ⟨a.forward i, a.factor i false, a.factor i true⟩)
end z370
namespace z67
variable {R N : ℕ}
def z371 (c : z67 R N R) : Finset (Fin N) := univ.image c.2.1
def classAt (c : z67 R N R) (i : Fin N) : c.z371 :=
  ⟨c.2.1 i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
def primeData (c : z67 R N R) (value : c.z371 → ℕ) : z370 R N where
  forward := c.1
  row := c.2.2.1
  isPadding := c.2.2.2
  prime i := value (c.classAt i)
def z372 (c : z67 R N R) (value : c.z371 → ℕ) : List z272 :=
  (c.primeData value).word
end z67
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace z67
variable {R N : ℕ}
def z373 (c : z67 R N R) (i : Fin R) (b : Bool) : Finset (Fin N) :=
  univ.filter (fun j => c.2.2.1 j = i ∧ c.2.2.2 j = b)
def z374 (c : z67 R N R) : Prop :=
  ∀ j, c.2.2.2 (c.2.1 j) = c.2.2.2 j
def z375 (c : z67 R N R) : Prop :=
  ∀ i b, Set.InjOn c.2.1 (c.z373 i b)
def z376 (c : z67 R N R) : Finset c.z371 :=
  univ.filter (fun z => c.2.2.2 z.val = false)
end z67
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev z377 (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z378 {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : z377 J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def z379 (P : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹)
noncomputable def z380 (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) : ℝ := by
  classical
  exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2
noncomputable def z381 (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) : Prop :=
  z380 Q u eligible g n ≤ K / L ∧ extra n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : α → Type*} [∀ i, Fintype (P i)]
noncomputable def z382 (value : (i : α) → P i → ℕ) (x : (i : α) → P i) : ℕ :=
  ∏ i, value i (x i)
omit [DecidableEq α] [∀ i, Fintype (P i)] in
lemma z383 (value : (i : α) → P i → ℕ)
    (hprime : ∀ i p, (value i p).Prime) (x : (i : α) → P i)
    (hinj : Function.Injective (fun i => value i (x i))) :
    (z382 value x).primeFactors = univ.image (fun i => value i (x i)) := by
  classical
  have hprod : (∏ p ∈ univ.image (fun i => value i (x i)), p) = z382 value x := by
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
lemma z384 {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma z385 {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : z377 J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Squarefree (z378 w i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ l _ hne
    change IsRelPrime (w j i).val (w l i).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime j _ (w j i).property)
      (hprime l _ (w l i).property)).mpr
      (fun he => hne (z384 (fun j => w j i) hdisjoint he))
  · intro j _
    exact (hprime j _ (w j i).property).squarefree
theorem z386 {J : ℕ} {P : Fin J → Finset ℕ}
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
noncomputable def z387 {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)
lemma z388 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∑ d ∈ z387 P, 1 / (d : ℝ)) =
      ∏ j, ∑ p ∈ P j, 1 / (p : ℝ) := by
  rw [z387, sum_image]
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
    exact z386 hprime hdisjoint hxy
lemma z389 {E : Finset ℕ} {A W L : ℝ}
    (hA : 0 < A) (hW : 1 ≤ W) {J : ℕ} (hL : z138 A W J ≤ L)
    {d : ℕ} (hd : d ∈ z387 (fun j : Fin J => z139 E A W j)) :
    0 < d ∧ Real.log d ≤ 2 * L := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  constructor
  · exact prod_pos fun j _ => (z144 (x j).property).1.pos
  · exact (z149 hA hW hL
      (fun j => (x j).val) (fun j => (x j).property)).le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z390 {J : ℕ} (P : Fin J → Finset ℕ) : Finset ℕ :=
  univ.biUnion P
lemma z391 {J : ℕ} {P : Fin J → Finset ℕ} {p : ℕ} :
    p ∈ z390 P ↔ ∃ j, p ∈ P j := by
  simp only [z390, mem_biUnion, mem_univ, true_and]
lemma z392 {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime) {p : ℕ} (hp : p ∈ z390 P) :
    p.Prime := by
  obtain ⟨j, hj⟩ := z391.mp hp
  exact hprime j p hj
lemma z393 (S : Finset ℕ) :
    z314 S = ∑ p ∈ S, 1 / (p : ℝ) := by
  unfold z314
  simpa only [one_div] using sum_coe_sort S (fun p : ℕ => 1 / (p : ℝ))
lemma z394 {S T : Finset ℕ} (hST : S ⊆ T) :
    z314 S ≤ z314 T := by
  rw [z393, z393]
  exact sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)
lemma z395 {J : ℕ} (P : Fin J → Finset ℕ)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    z314 (z390 P) = ∑ j, z314 (P j) := by
  simp only [z393, z390]
  apply sum_biUnion
  intro j _ l _ hne
  exact hdisjoint j l (Ne.symm hne)
lemma z396 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {d : ℕ} (hd : d ∈ z387 P) :
    Squarefree d ∧ d.primeFactors.card = J ∧ d.primeFactors ⊆ z390 P := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  have hf : (∏ j, (x j).val).primeFactors = univ.image (fun j => (x j).val) :=
    z383 (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) x (z384 x hdisjoint)
  refine ⟨?_, ?_, ?_⟩
  · exact z385 (fun j (_ : Fin 1) => x j) 0 hprime hdisjoint
  · rw [hf, card_image_of_injective _ (z384 x hdisjoint),
      card_univ, Fintype.card_fin]
  · rw [hf]
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    exact z391.mpr ⟨j, (x j).property⟩
lemma z397 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    {q : ℕ} (hq : q ∈ z4 Q) : Squarefree q := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hq
  have hprime (p : ℕ) (hp : p ∈ U) := hQ p ((mem_powerset.mp hU) hp)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp r hr hne
    change IsRelPrime p r
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime p hp) (hprime r hr)).mpr hne
  · intro p hp
    exact (hprime p hp).squarefree
noncomputable def z398 (Q : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (z4 Q).filter (fun q => q.primeFactors.card ≤ M)
noncomputable def z399 {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (M : ℕ) (eligible : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  ((z387 P).product (z398 Q M)).filter
    (fun dq => eligible dq.1 dq.2)
lemma z400 {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {M : ℕ} {eligible : ℕ → ℕ → Prop} {dq : ℕ × ℕ} :
    dq ∈ z399 P Q M eligible ↔
      dq.1 ∈ z387 P ∧ dq.2 ∈ z4 Q ∧
        dq.2.primeFactors.card ≤ M ∧ eligible dq.1 dq.2 := by
  rcases dq with ⟨d, q⟩
  simp only [z399, z398, Finset.product_eq_sprod,
    mem_filter, Finset.mem_product]
  tauto
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev z401 (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : z67 R n.val R) ×
    (c.z376 → P) × ({z : c.z371 // z ∉ c.z376} → Q)
namespace z401
variable {R T : ℕ} {P Q : Finset ℕ}
def decode (e : z401 R T P Q) : List z272 :=
  e.2.1.z372 (z97 e.2.1.z376
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val))
noncomputable def weight (e : z401 R T P Q) : ℝ :=
  ∏ z : e.2.1.z371, ((z97 e.2.1.z376
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
end z401
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure z403 (h J M : ℕ) where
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
namespace z403
variable {h J M : ℕ} (F : z403 h J M)
lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp
noncomputable def z404 (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.z38 (fun p => z315 B p.val (F.prime p).pos (hB _ p.property))
end z403
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z405 (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) : Finset ℕ := z139 E A W j.val
noncomputable def z406 (E : Finset ℕ) (A W : ℝ) (J : ℕ) : Finset ℕ :=
  z390 (z405 E A W J)
lemma z407 (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (j : Fin J) (p : ℕ) (hp : p ∈ z405 E A W J j) : p.Prime :=
  (z144 hp).1
lemma z408 (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (j l : Fin J) (hne : l ≠ j) :
    Disjoint (z405 E A W J j) (z405 E A W J l) :=
  z145 E A W hA hW
    (fun he => hne (Fin.ext he.symm))
lemma z409 (E : Finset ℕ) (A W L : ℝ) (J : ℕ) :
    Disjoint (z406 E A W J) (z140 E L) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨j, hj⟩ := z391.mp hp
  exact (disjoint_left.mp (z146 E A W L j.val)) hj hq
noncomputable def z410 (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) : z403 h J M where
  P := z406 E A W J
  Q := z140 E L
  pairs := z399 (z405 E A W J) (z140 E L) M eligible
  primeP p hp := z392 (z407 E A W J) hp
  primeQ _ hp := z165 hp
  disjoint := z409 E A W L J
  excluded p hp := by
    obtain ⟨j, hj⟩ := z391.mp hp
    intro hph
    have hs := z144 hj
    exact hs.2.2.1 (hE p hs.1 hph)
  tuple_squarefree dq hdq :=
    (z396 _ (z407 E A W J)
      (z408 E A W J hA hW) (z400.mp hdq).1).1
  padding_squarefree dq hdq :=
    z397 _ (fun _ hp => z165 hp)
      (z400.mp hdq).2.1
  tuple_card dq hdq :=
    (z396 _ (z407 E A W J)
      (z408 E A W J hA hW) (z400.mp hdq).1).2.1
  padding_card dq hdq := (z400.mp hdq).2.2.1
  tuple_pool dq hdq :=
    (z396 _ (z407 E A W J)
      (z408 E A W J hA hW) (z400.mp hdq).1).2.2
  padding_pool dq hdq :=
    z7 _ (fun _ hp => z165 hp)
      (z400.mp hdq).2.1
lemma z411 (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ) :
    (d, q) ∈ (z410 h J M E A W L eligible hA hW hE).pairs ↔
      d ∈ z387 (z405 E A W J) ∧
        q ∈ z4 (z140 E L) ∧
          q.primeFactors.card ≤ M ∧ eligible d q := z400
lemma z412 (E : Finset ℕ) (A W : ℝ) (J : ℕ) (j : Fin J) :
    z405 E A W J j ⊆ z406 E A W J := by
  intro p hp
  exact z391.mpr ⟨j, hp⟩
lemma z413 (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : z138 A W J ≤ L)
    {p : ℕ} (hp : p ∈ z406 E A W J) :
    Real.exp A < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp L := by
  obtain ⟨j, hj⟩ := z391.mp hp
  exact z147 hA hW j.isLt hL hj
lemma z414 (E : Finset ℕ) (L : ℝ) {p : ℕ}
    (hp : p ∈ z140 E L) : (p : ℝ) ≤ Real.exp L :=
  z52 (Real.exp_pos _).le (Finset.mem_sdiff.mp hp).1
lemma z415 (h J M : ℕ) (E : Finset ℕ)
    (A W L : ℝ) (eligible : ℕ → ℕ → Prop) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (hL : z138 A W J ≤ L)
    {p : ℕ}
    (hp : p ∈ (z410 h J M E A W L eligible hA hW hE).P ∪
      (z410 h J M E A W L eligible hA hW hE).Q) :
    p ≤ ⌊Real.exp L⌋₊ := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  rcases mem_union.mp hp with hp | hp
  · exact (z413 E A W L J hA hW hL hp).2
  · exact z414 E L hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma z416 (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W) :
    z314 (z406 E A W J) =
      ∑ j : Fin J, z314 (z405 E A W J j) :=
  z395 _ (z408 E A W J hA hW)
lemma z417 (E : Finset ℕ) (A W : ℝ) (J : ℕ)
    (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hmass : ∀ j : Fin J,
      W ≤ z314 (z405 E A W J j) ∧
        z314 (z405 E A W J j) ≤ 2 * W) :
    (J : ℝ) * W ≤ z314 (z406 E A W J) ∧
      z314 (z406 E A W J) ≤ J * (2 * W) := by
  rw [z416 E A W J hA hW]
  constructor
  · calc
      _ = ∑ _j : Fin J, W := by simp
      _ ≤ _ := sum_le_sum (fun j _ => (hmass j).1)
  · calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => (hmass j).2)
      _ = _ := by simp
lemma z418 (W L : ℝ) (hW : 0 < W) (hL : 1 ≤ L) :
    (z366 W L : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hj : (z366 W L : ℝ) ≤
      ((1 / 200 : ℝ) * Real.log L) / (6 * W) := Nat.floor_le (by positivity)
  exact (le_div_iff₀ (by positivity : 0 < 6 * W)).mp hj
theorem z50.z419 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop,
      z314 (z140 E L) ≤ Real.log L := by
  obtain ⟨C, hC, hm⟩ := hP.z329 E
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp (4 * C))]
      with L hL hLC
  have hlog : 4 * C ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLC
  rw [z393]
  linarith [hm L hL]
theorem z50.z420 (hP : z50)
    (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop,
      let J := z366 W L
      let A := L ^ (199 / 200 : ℝ)
      1 ≤ J ∧
      (∀ j : Fin J, 1 ≤ z314 (z405 E A W J j) ∧
        z314 (z405 E A W J j) ≤ 2 * W ∧
        z314 (z405 E A W J j) ≤ L ^ (2 : ℕ)) ∧
      1 ≤ z314 (z406 E A W J) ∧
      z314 (z406 E A W J) ≤ Real.log L / 600 ∧
      z314 (z406 E A W J) ≤ L ^ (2 : ℕ) ∧
      z314 (z140 E L) ≤ L ^ (2 : ℕ) := by
  filter_upwards [hP.z369 E W hW,
    hP.z419 E, eventually_ge_atTop (1 : ℝ)] with L hs hq hL
  let J := z366 W L
  let A := L ^ (199 / 200 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := Real.rpow_nonneg hLp.le _
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hmass (j : Fin J) :
      W ≤ z314 (z405 E A W J j) ∧
        z314 (z405 E A W J j) ≤ 2 * W := by
    simpa only [z393, z405, A] using (hs.2.2 j.val).2
  have hp := z417 E A W J hA hWp.le hmass
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hs.1
  have hpoolone : 1 ≤ z314 (z406 E A W J) := by
    have hprod : 1 ≤ (J : ℝ) * W := hW.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hWp.le)
    exact hprod.trans hp.1
  have hpoollog : z314 (z406 E A W J) ≤ Real.log L / 600 := by
    have hb := z418 W L hWp hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hb
    nlinarith [hp.2]
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hLsq : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hpoolpoly : z314 (z406 E A W J) ≤ L ^ (2 : ℕ) := by
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL
    exact hpoollog.trans ((by linarith : Real.log L / 600 ≤ Real.log L).trans
      (hlog.trans hLsq))
  refine ⟨hs.1, ?_, hpoolone, hpoollog, hpoolpoly, hq.trans (hlog.trans hLsq)⟩
  intro j
  refine ⟨hW.trans (hmass j).1, (hmass j).2, ?_⟩
  exact (z394 (z412 E A W J j)).trans hpoolpoly
lemma z421 (E : Finset ℕ) (A W L : ℝ) (J : ℕ)
    (hA : 0 < A) (hW : 1 ≤ W) (hL : z138 A W J ≤ L)
    {d : ℕ} (hd : d ∈ z387 (z405 E A W J)) :
    d ≤ ⌊Real.exp (2 * L)⌋₊ := by
  have hb := z389 hA hW hL hd
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hb.1
  simpa only [Real.exp_log hdpos] using Real.exp_le_exp.mpr hb.2
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma z422 (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    (z366 W L : ℝ) ≤ Real.log L := by
  have hb := z418 W L (by linarith) hL
  have hJ : 0 ≤ (z366 W L : ℝ) := Nat.cast_nonneg _
  nlinarith [Real.log_nonneg hL]
end TPC
end OAI
namespace OAI
namespace TPC
lemma z423 (J : ℕ) : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  ring
lemma z424 (L W : ℝ) (J : ℕ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hJ : 60 * (J : ℝ) ≤ Real.log L) :
    Real.exp J * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * Real.exp (-4 * (J : ℝ)) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * L ^ (-100 : ℝ) ≤ Real.exp (-(J : ℝ)) ∧
    (2 : ℝ) ^ J * Real.exp (-2 * W * J) ≤ Real.exp (-(J : ℝ)) := by
  have hLp : 0 < L := by linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogtwo : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have htwo : (J : ℝ) * Real.log 2 ≤ J := by nlinarith
  have hWJ : (J : ℝ) ≤ W * J := by nlinarith
  rw [z423]
  simp only [Real.rpow_def_of_pos hLp]
  repeat rw [← Real.exp_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.exp_le_exp.mpr <;> nlinarith
lemma z425 (L W : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W) :
    60 * (z366 W L : ℝ) ≤ Real.log L := by
  have hj := z418 W L (by linarith) hL
  have hJ0 : (0 : ℝ) ≤ z366 W L := Nat.cast_nonneg _
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma z426 (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-L ^ (9 / 10 : ℝ)) ≤
      Real.exp (-(z366 W L : ℝ)) := by
  have hs := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs] with L hL hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < L) _), one_mul] at hs
  apply Real.exp_le_exp.mpr
  have hj := z422 W L hW hL
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z427 {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List z272) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + z278 h (w.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC
def z428 {n : ℕ} {ι : Type*}
    (main : List z272) (word : Fin n → List z272) (value : ι → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.length) ∧
    Function.Injective value ∧ (∀ j, (value j).Prime) ∧
    (∀ i, z296 (z299 h s supply) (word i)) ∧
    (∀ i t, t ∈ word i → Squarefree t.tuple) ∧
    (∀ i t, t ∈ word i → t.tuple.primeFactors.card = J) ∧
    (∀ i p j, z297 (word i) p j → ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding) ∧
    (∀ i, value (mark i) ∈ z302 (word i)) ∧
    (∀ i j, j ≠ i → value (mark i) ∉ z302 (word j)) ∧
    (∀ i v, z297 main (value (mark i)) v → v = position i) ∧
    ∃ x : ℤ, ∀ i, z289 h
      (x + z278 h (main.take (attachment i))) (word i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z401.Witnesses {R T : ℕ} {P Q : Finset ℕ}
    (e : z401 R T P Q) (n mainLength : ℕ) (start len : Fin n → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  e.2.1.z374 ∧ e.2.1.z375 ∧
    z428 (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i))
      (fun z => (e.2.2.1 z).val) h s J supply
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev z429 (n R : ℕ) :=
  Fin (R + 1) × (Fin n → Fin (R + 1)) × (Fin n → Fin (R + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
def z430 {n : ℕ} (main : List z272) (word : Fin n → List z272) :
    List z272 := main ++ (List.ofFn word).flatten
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
abbrev z431 (n R : ℕ) :=
  z429 n R × (Fin n → Fin (R + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
theorem z428.relabel {n : ℕ} {ι κ : Type*}
    {main : List z272} {word : Fin n → List z272}
    {p : ι → ℕ} {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    (he : z428 main word p h s J supply)
    (q : κ → ℕ) (hq : Function.Injective q) (hprime : ∀ j, (q j).Prime)
    (hcover : ∀ i r, r ∈ z302 (word i) → ∃ j, q j = r) :
    z428 main word q h s J supply := by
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
namespace TPC
open Finset
open scoped Classical
def z431.Realizes {R T n : ℕ} {P Q : Finset ℕ}
    (d : z431 n R) (e : z401 R T P Q) (main : List z272) : Prop :=
  e.decode.take d.1.1.val = main ∧
    e.decode = z430 main
      (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val) ∧
    e.weight = ∏ q ∈ z319 e.decode, (q : ℝ)⁻¹
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z432 {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
    (h B : ℕ) (main : List z272) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ k : Fin main.length,
    p i ∈ ((main.get k).padding * (main.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) = -((z278 h (main.take k.val) : ℤ) : ZMod (p i))
theorem z433 {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List z272)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    z432 p S h B main x ↔ z432 p S h B main y := by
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
namespace TPC.z403
open Finset
open scoped Classical
theorem z434 {h J M B : ℕ} (data : z403 h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    ∃ n : ℤ, ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  apply z267 (fun p : ↥(data.P ∪ data.Q) => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.prime p) (data.prime q)).mpr
    (fun he => hpq (Subtype.ext he))
noncomputable def z435 {h J M B : ℕ} (data : z403 h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℤ :=
  (data.z434 x).choose
lemma z436 {h J M B : ℕ} (data : z403 h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :
    (data.z435 x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.z434 x).choose_spec p
lemma z437 {h J M B : ℕ} (data : z403 h J M)
    (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) (offset : ℤ) :
    (p.val : ℤ) ∣ data.z435 x + offset ↔
      (p.val : ℤ) ∣ (x p).val + offset := by
  exact (z268 _ _ _ (data.z436 x p)).trans
    (z268 ((x p).val : ZMod p.val) ((x p).val : ℤ) offset
      (by simp)).symm
end TPC.z403
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z438 {R : ℕ} (q : Fin R → ℕ) : Finset ℕ :=
  univ.biUnion (fun i => (q i).primeFactors)
def z439 {R B : ℕ} (Q : Finset ℕ) (q : Fin R → ℕ)
    (offset : Fin R → ℤ) (y : Q → Fin B) : Prop :=
  ∀ (i : Fin R) (p : Q), p.val ∈ (q i).primeFactors →
    ((y p).val : ZMod p.val) = -((offset i : ℤ) : ZMod p.val)
theorem z440 {R : ℕ} (Q : Finset ℕ)
    (q : Fin R → ℕ) (offset : Fin R → ℤ) (B : ℕ)
    (hp : ∀ p ∈ Q, 0 < p) (hpB : ∀ p ∈ Q, p ≤ B)
    (hQ : z438 q ⊆ Q) :
    (FiniteLaw.z38 (fun p : Q =>
      z315 B p.val (hp _ p.property) (hpB _ p.property))).z30
        (z439 Q q offset) ≤
      ∏ p ∈ z438 q, (p : ℝ)⁻¹ := by
  classical
  let E (p : Q) (y : Fin B) : Prop := ∀ i : Fin R, p.val ∈ (q i).primeFactors →
    (y.val : ZMod p.val) = -((offset i : ℤ) : ZMod p.val)
  have he : z439 (B := B) Q q offset = (fun y => ∀ p, E p (y p)) := by
    funext y
    exact propext forall_comm
  rw [he, FiniteLaw.z100]
  have hprod : (∏ p : Q, if p.val ∈ z438 q then (p.val : ℝ)⁻¹ else 1) =
      ∏ p ∈ z438 q, (p : ℝ)⁻¹ := by
    rw [← prod_filter]
    apply prod_bij (fun p _ => p.val)
    · intro p hp'
      exact (mem_filter.mp hp').2
    · intro p _ r _ hpr
      exact Subtype.ext hpr
    · intro p hp'
      exact ⟨⟨p, hQ hp'⟩, mem_filter.mpr ⟨mem_univ _, hp'⟩, rfl⟩
    · intro p _
      rfl
  rw [← hprod]
  apply Finset.prod_le_prod
  · intro p _
    exact FiniteLaw.z40 _ _
  · intro p _
    by_cases hp' : p.val ∈ z438 q
    · rw [if_pos hp']
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp'
      exact ((z315 B p.val (hp _ p.property) (hpB _ p.property)).z317
        (fun y hy => hy i hi)).trans_eq
          (z318 B p.val (hp _ p.property) (hpB _ p.property)
            (-((offset i : ℤ) : ZMod p.val)))
    · rw [if_neg hp']
      exact FiniteLaw.z41 _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z441 (Qp : Finset ℕ) (q : ℕ) (hq : Squarefree q)
    (hpool : q.primeFactors ⊆ Qp) (n m : ℤ)
    (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) :
    (q : ℤ) ∣ n ↔ (q : ℤ) ∣ m := by
  rw [z313 q hq n, z313 q hq m]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    hnm p (hpool hp)]
lemma z442 (Qp Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ)
    (hsq : ∀ q ∈ Q, Squarefree q) (hpool : ∀ q ∈ Q, q.primeFactors ⊆ Qp)
    (n m : ℤ) (hnm : ∀ p ∈ Qp, (n : ZMod p) = (m : ZMod p)) (hg : g n = g m) :
    z380 Q u eligible g n = z380 Q u eligible g m := by
  unfold z380
  rw [hg]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [z441 Qp q (hsq q hq) (hpool q hq) n m hnm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z443 (Q : Finset ℕ) (n : ℤ) : ℕ :=
  (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card
noncomputable def z444 (Q : Finset ℕ) (n : ℤ) : ℝ :=
  (5 : ℝ) ^ z443 Q n
noncomputable def z445 (Q : Finset ℕ) (n : ℤ) : ℝ :=
  Real.sqrt (z444 Q n)
noncomputable def z446 (q : ℕ) : ℝ :=
  (4 : ℝ) ^ q.primeFactors.card
lemma z447 (q : ℕ) : 0 ≤ z446 q := by
  unfold z446
  positivity
lemma z448 (Q : Finset ℕ) (n : ℤ) : 1 ≤ z444 Q n :=
  one_le_pow₀ (by norm_num)
lemma z449 (Q : Finset ℕ) (n : ℤ) : 1 ≤ z445 Q n := by
  simpa only [z445, Real.sqrt_one] using
    Real.sqrt_le_sqrt (z448 Q n)
lemma z450 (Q : Finset ℕ) (n : ℤ) : 0 < z445 Q n :=
  zero_lt_one.trans_le (z449 Q n)
lemma z451 (Q : Finset ℕ) (n : ℤ) : z445 Q n ≠ 0 :=
  (z450 Q n).ne'
lemma z452 (Q : Finset ℕ) (n : ℤ) :
    z445 Q n ^ 2 = z444 Q n :=
  Real.sq_sqrt (zero_le_one.trans (z448 Q n))
lemma z453 (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    z443 Q n = z443 Q m := by
  unfold z443
  congr 1
  ext p
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]
lemma z454 (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    z444 Q n = z444 Q m := by
  unfold z444
  rw [z453 Q n m hnm]
lemma z455 (Q : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    z445 Q n = z445 Q m := by
  unfold z445
  rw [z454 Q n m hnm]
noncomputable def z456 (Q : Finset ℕ) (L : ℝ) (n : ℤ) : Prop :=
  (z443 Q n : ℝ) ≤ 400 * Real.log L
lemma z457 (Q : Finset ℕ) (L : ℝ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    z456 Q L n ↔ z456 Q L m := by
  unfold z456
  rw [z453 Q n m hnm]
lemma z458 (Q : Finset ℕ) (n : ℤ) :
    z443 Q n =
      (z194 Q (fun p => decide ((p.val : ℤ) ∣ n))).card := by
  rw [z346]
  rfl
lemma z459 (Q : Finset ℕ) (n : ℤ) :
    z444 Q n = z176 Q (fun p => decide ((p.val : ℤ) ∣ n)) := by
  rw [z189, ← z199,
    ← z458]
  rfl
lemma z460 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (n : ℤ) :
    z444 Q n = ∑ q ∈ z4 Q,
      if (q : ℤ) ∣ n then z446 q else 0 := by
  simpa only [z444, z443, z446] using
    (z349 Q hQ n).symm
def z461 (η c : ℝ) (j : ℤ) (q : ℕ) : Prop :=
  (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η
lemma z462 (Q : Finset ℕ) (n : ℤ) (η c : ℝ) (j : ℤ) :
    z380 (z4 Q) z446
      (z461 η c j) (z445 Q) n =
      z347 Q n η c j := by
  unfold z380 z347
  rw [z452]
  change (∑ q ∈ z4 Q,
      if z461 η c j q ∧ (q : ℤ) ∣ n then z446 q else 0) /
        (5 : ℝ) ^ (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card = _
  have hs : (∑ q ∈ z4 Q,
      if z461 η c j q ∧ (q : ℤ) ∣ n then z446 q else 0) =
      ∑ q ∈ z4 Q,
        if (q : ℤ) ∣ n ∧ (j : ℝ) * η ≤ Real.log q + c ∧
            Real.log q + c < ((j : ℝ) + 1) * η
        then (4 : ℝ) ^ q.primeFactors.card else 0 := by
    apply sum_congr rfl
    intro q _
    have he : z461 η c j q ∧ (q : ℤ) ∣ n ↔
        (q : ℤ) ∣ n ∧ (j : ℝ) * η ≤ Real.log q + c ∧
          Real.log q + c < ((j : ℝ) + 1) * η := by
      unfold z461
      tauto
    simp only [he, z446]
  rw [hs, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
lemma z463 (Q : Finset ℕ) (D : Finset ℕ)
    (eligible : ℕ → Prop) (n : ℤ) :
    0 ≤ z380 D z446 eligible (z445 Q) n := by
  unfold z380
  apply div_nonneg _ (sq_nonneg _)
  apply sum_nonneg
  intro q _
  split_ifs
  · exact z447 q
  · exact le_rfl
lemma z464 (Q : Finset ℕ) (D : Finset ℕ)
    (hD : D ⊆ z4 Q) (n : ℤ) (η c : ℝ) (j : ℤ) :
    z380 D z446 (z461 η c j)
      (z445 Q) n ≤ z347 Q n η c j := by
  rw [← z462 Q n η c j]
  unfold z380
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg hD
  intro q _ _
  split_ifs
  · exact z447 q
  · exact le_rfl
lemma z465 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : Finset ℕ) (hD : D ⊆ z4 Q) (eligible : ℕ → Prop)
    (n m : ℤ) (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    z380 D z446 eligible (z445 Q) n =
      z380 D z446 eligible (z445 Q) m :=
  z442 Q D z446 eligible (z445 Q)
    (fun _ hq => z397 Q hQ (hD hq))
    (fun _ hq => z7 Q hQ (hD hq)) n m hnm
    (z455 Q n m hnm)
lemma z466 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : Finset ℕ) (hD : D ⊆ z4 Q) (eligible : ℕ → Prop)
    (L K : ℝ) (n m : ℤ) (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    z381 D z446 eligible (z445 Q) L K
        (z456 Q L) n ↔
      z381 D z446 eligible (z445 Q) L K
        (z456 Q L) m := by
  unfold z381
  rw [z465 Q hQ D hD eligible n m hnm,
    z457 Q L n m hnm]
end TPC
end OAI
namespace OAI
namespace TPC
lemma z467 (T : ℝ) (hT : 0 < T) :
    ‖(⌊T⌋₊ : ℂ) / (T : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  exact (div_le_one hT).mpr (Nat.floor_le hT.le)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z468 (L η : ℝ) (j : ℤ) (d q : ℕ) : Prop :=
  0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
    z461 η (Real.log d) j q
lemma z469 (L η : ℝ) (j : ℤ) (d q : ℕ)
    (he : z468 L η j d q) : z461 η (Real.log d) j q := he.2.2.2
lemma z470 (L η : ℝ) (hη : 0 < η) (j : ℤ)
    (hj : j ∈ z350 L η) (d q : ℕ) (he : z468 L η j d q) :
    z354 L η d q := by
  refine ⟨he.2.2.1, ?_⟩
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast he.1.ne'
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast he.2.1.ne'
  have hlog : Real.log (d * q : ℕ) = Real.log q + Real.log d := by
    rw [Nat.cast_mul, Real.log_mul hd hq]
    ring
  have hb : z169 η 0 (Real.log (d * q : ℕ)) = j := by
    apply (z345 η 0 (Real.log (d * q : ℕ)) j hη).mpr
    simpa only [z461, hlog, add_zero] using he.2.2.2
  rw [hb]
  exact hj
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def z471 (q : ι → ℝ) (S : Finset ι)
    (a : ι → Bool) : ℝ :=
  ∏ i, if i ∈ S then (if a i then 1 else 0) + q i else 1
noncomputable def z472 (q : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ i, if i ∈ S then 2 * q i else 1
noncomputable def z473 (q : ι → ℝ) (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then (1 + q i) / 2 else q i
omit [Fintype ι] in
lemma z474 (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i, 0 ≤ q i) (i : ι) : 0 ≤ z473 q S i := by
  unfold z473
  split_ifs
  · exact div_nonneg (add_nonneg zero_le_one (hq i)) (by norm_num)
  · exact hq i
omit [Fintype ι] in
lemma z475 (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i, q i ≤ 1) (i : ι) : z473 q S i ≤ 1 := by
  unfold z473
  split_ifs
  · linarith [hq i]
  · exact hq i
noncomputable def z476 (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) : FiniteLaw (ι → Bool) :=
  FiniteLaw.z38 (fun i => z114 (z473 q S i)
    (z474 q S hq0 i) (z475 q S hq1 i))
lemma z477 (q : ι → ℝ) (S : Finset ι) (a : ι → Bool) :
    z471 q S a = ∏ i ∈ S, ((if a i then 1 else 0) + q i) := by
  simp only [z471, ← prod_filter, filter_mem_eq_inter, univ_inter]
lemma z478 (q : ι → ℝ) (S : Finset ι) :
    z472 q S = ∏ i ∈ S, 2 * q i := by
  simp only [z472, ← prod_filter, filter_mem_eq_inter, univ_inter]
lemma z479 (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i, 0 ≤ q i) : 0 ≤ z472 q S := by
  unfold z472
  apply prod_nonneg
  intro i _
  split_ifs
  · exact mul_nonneg (by norm_num) (hq i)
  · exact zero_le_one
lemma z480 (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (a : ι → Bool) :
    (FiniteLaw.z38 (fun i => z114 (q i) (hq0 i) (hq1 i))).weight a *
        z471 q S a =
      (z476 q S hq0 hq1).weight a * z472 q S := by
  simp only [FiniteLaw.z38, z476, z471,
    z472, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> cases a i <;>
    simp [z473, hi, z114] <;> ring
lemma z481 (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (F : (ι → Bool) → ℝ) :
    (FiniteLaw.z38 (fun i => z114 (q i) (hq0 i) (hq1 i))).average
        (fun a => z471 q S a * F a) =
      z472 q S * (z476 q S hq0 hq1).average F := by
  simp only [FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc, z480]
  ring
lemma z482 (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.z38 (fun i => z114 (q i) (hq0 i) (hq1 i))).average
        (z471 q S) = z472 q S := by
  simpa only [mul_one, FiniteLaw.z33] using
    z481 q S hq0 hq1 (fun _ => 1)
lemma z483 (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) :
    (∑ i, z473 q S i) ≤ (S.card : ℝ) + ∑ i, q i := by
  calc
    _ ≤ ∑ i, ((if i ∈ S then (1 : ℝ) else 0) + q i) := by
      apply sum_le_sum
      intro i _
      unfold z473
      by_cases hi : i ∈ S
      · simp only [hi, ite_true]
        linarith [hq0 i]
      · simp only [hi, ite_false, zero_add, le_refl]
    _ = _ := by simp only [sum_add_distrib, sum_boole, filter_mem_eq_inter,
      univ_inter]
theorem z484 (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (W : ℝ) (hW : 10 ≤ W) (hmass : (∑ i, q i) ≤ 2 * W * S.card) :
    (z476 q S hq0 hq1).z30
      (fun a => 6 * W * S.card < z210 a) ≤ Real.exp (-2 * W * S.card) := by
  have hJ : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hM : (∑ i, z473 q S i) ≤
      (S.card : ℝ) + 2 * W * S.card :=
    (z483 q S hq0).trans (add_le_add le_rfl hmass)
  have hb := z215 (z473 q S)
    (z474 q S hq0) (z475 q S hq1)
    1 ((S.card : ℝ) + 2 * W * S.card) (6 * W * S.card) (by norm_num) hM
  apply hb.trans
  apply Real.exp_le_exp.mpr
  have he : Real.exp 1 - 1 ≤ (7 / 4 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hW0 : 0 ≤ W := by linarith
  have hM0 : 0 ≤ (S.card : ℝ) + 2 * W * S.card :=
    add_nonneg hJ (mul_nonneg (mul_nonneg (by norm_num) hW0) hJ)
  have heM := mul_le_mul_of_nonneg_right he hM0
  nlinarith [mul_nonneg (sub_nonneg.mpr hW) hJ]
theorem z485 (q : ι → ℝ) (S : Finset ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (W : ℝ) (hW : 10 ≤ W) (hmass : (∑ i, q i) ≤ 2 * W * S.card) :
    (FiniteLaw.z38 (fun i => z114 (q i) (hq0 i) (hq1 i))).average
      (fun a => z471 q S a *
        if 6 * W * S.card < z210 a then 1 else 0) ≤
      z472 q S * Real.exp (-2 * W * S.card) := by
  rw [z481]
  exact mul_le_mul_of_nonneg_left (z484 q S hq0 hq1 W hW hmass)
    (z479 q S hq0)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z486 (r K L : ℝ) (hr : 0 ≤ r) (hK : 0 < K) (hL : 0 < L) :
    (if K / L < r then r else 0) ≤ (L / K) * r ^ 2 := by
  by_cases h : K / L < r
  · rw [if_pos h, div_mul_eq_mul_div]
    apply (le_div_iff₀ hK).mpr
    have hh := (div_lt_iff₀ hL).mp h
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hh.le)]
  · rw [if_neg h]
    positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma z489 (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    (fun p : Q => decide ((p.val : ℤ) ∣ n)) = z321 Q B site z := by
  funext p
  have hd : (p.val : ℤ) ∣ n ↔ (p.val : ℤ) ∣ ((z p).val : ℤ) + site := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_natCast, hn p]
  simp only [z321, hd]
lemma z490 (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    z444 Q n = z176 Q (z321 Q B site z) := by
  rw [z459, z489 Q B site z n hn]
lemma z491 (Q : Finset ℕ) (B : ℕ) (site : ℤ)
    (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) :
    (z443 Q n : ℝ) = z210 (z321 Q B site z) := by
  rw [z458, z489 Q B site z n hn,
    z199, z211]
  rfl
lemma z492 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (B : ℕ) (site : ℤ) (z : Q → Fin B) (n : ℤ)
    (hn : ∀ p : Q, (n : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val))
    (η c : ℝ) (j : ℤ) (hη : 0 < η) :
    z347 Q n η c j =
      z205 Q (z321 Q B site z) η c j := by
  rw [← z348 Q hQ n η c j hη,
    z489 Q B site z n hn]
theorem z50.z493 (hP : z50)
    (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (B : ℕ) (site : ℤ) (bins : Finset ℤ),
      1 ≤ L → 0 < η → η ≤ 1 →
      ∀ (hQB : ∀ p ∈ z140 E L, p ≤ B)
        (D : Finset ℕ), D ⊆ z4 (z140 E L) →
      ∀ N : (z140 E L → Fin B) → ℤ,
      (∀ z (p : z140 E L),
        (N z : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.z38 (fun p : z140 E L =>
        z315 B p.val (z165 p.property).pos
          (hQB p p.property))).average (fun z =>
            (z445 (z140 E L) (N z)) ^ 2 *
              ∑ j ∈ bins, (z380 D z446 (z461 η c j)
                (z445 (z140 E L)) (N z)) ^ 2) /
                  z177 (z140 E L) ≤ C / L := by
  obtain ⟨C, hC, hb⟩ := hP.z326 E
  refine ⟨C, hC, ?_⟩
  intro L η c B site bins hL hη hηone hQB D hD N hN
  let Q := z140 E L
  let μ := FiniteLaw.z38 (fun p : Q =>
    z315 B p.val (z165 p.property).pos (hQB p p.property))
  calc
    _ ≤ μ.average (fun z => z176 Q (z321 Q B site z) *
        ∑ j ∈ bins, (z205 Q (z321 Q B site z) η c j) ^ 2) /
          z177 Q := by
      apply div_le_div_of_nonneg_right _ (z179 Q).le
      apply μ.z32
      intro z
      rw [z452, z490 Q B site z (N z) (hN z)]
      apply mul_le_mul_of_nonneg_left _ (z178 Q _).le
      apply sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (z463 Q D (z461 η c j) (N z))
      exact (z464 Q D hD (N z) η c j).trans_eq
        (z492 Q (fun _ hp => z165 hp)
          B site z (N z) (hN z) η c j hη)
    _ ≤ C / L := hb L η c B site bins hL hη hηone hQB
theorem z50.z494 (hP : z50)
    (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (site : ℤ)
      (hQB : ∀ p ∈ z140 E L, p ≤ B)
      (N : (z140 E L → Fin B) → ℤ),
      (∀ z (p : z140 E L),
        (N z : ZMod p.val) = ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.z38 (fun p : z140 E L =>
        z315 B p.val (z165 p.property).pos
          (hQB p p.property))).average (fun z =>
            (z445 (z140 E L) (N z)) ^ 2 *
              if ¬z456 (z140 E L) L (N z) then 1 else 0) /
                z177 (z140 E L) ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.z333 E] with L hL
  intro B site hQB N hN
  have he (z : z140 E L → Fin B) :
      (z445 (z140 E L) (N z)) ^ 2 *
          (if ¬z456 (z140 E L) L (N z) then 1 else 0) =
        z176 _ (z321 _ B site z) *
          (if 400 * Real.log L < z210 (z321 _ B site z)
            then 1 else 0) := by
    rw [z452, z490 _ B site z (N z) (hN z)]
    simp only [z456, z491 _ B site z (N z) (hN z), not_le]
  simp_rw [he]
  exact hL B site hQB
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma z495 {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A]
    (e : ι ≃ κ) (μ : κ → FiniteLaw A) (f : (κ → A) → ℝ) :
    (z38 μ).average f =
      (z38 (fun i => μ (e i))).average (fun x => f (fun k => x (e.symm k))) := by
  let E : (ι → A) ≃ (κ → A) := Equiv.arrowCongr e (Equiv.refl A)
  calc
    _ = ∑ x : ι → A, (z38 μ).weight (E x) * f (E x) :=
      (E.sum_comp (fun x => (z38 μ).weight x * f x)).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      change (∏ k, (μ k).weight (x (e.symm k))) * f (fun k => x (e.symm k)) =
        (∏ i, (μ (e i)).weight (x i)) * f (fun k => x (e.symm k))
      congr 1
      simpa only [e.apply_symm_apply] using
        e.symm.prod_comp (fun i => (μ (e i)).weight (x i))
lemma z496 {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype A]
    (μ : ι → FiniteLaw A) (S : Finset ι) (f : (S → A) → ℝ) :
    (z38 μ).average (fun x => f (fun i : S => x i)) =
      (z38 (fun i : S => μ i)).average f := by
  rw [z102 μ S]
  simp only [z98, z33]
lemma z497 {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype A]
    (e : κ → ι) (he : Function.Injective e) (μ : ι → FiniteLaw A)
    (f : (κ → A) → ℝ) :
    (z38 μ).average (fun x => f (fun k => x (e k))) =
      (z38 (fun k => μ (e k))).average f := by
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
    _ = (z38 (fun i : S => μ i)).average
        (fun x => f (fun k => x (E k))) :=
      z496 μ S (fun x => f (fun k => x (E k)))
    _ = _ := by
      rw [z495 E]
      simp only [E.symm_apply_apply]
      rfl
end FiniteLaw
namespace z403
variable {h J M B : ℕ} (data : z403 h J M)
def z498 (p : data.Q) : ↥(data.P ∪ data.Q) :=
  ⟨p.val, mem_union_right _ p.property⟩
def z499 (x : ↥(data.P ∪ data.Q) → Fin B) : data.Q → Fin B :=
  fun p => x (data.z498 p)
noncomputable def z500 (B : ℕ)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) : FiniteLaw (data.Q → Fin B) :=
  FiniteLaw.z38 (fun p : data.Q =>
    z315 B p.val (data.primeQ _ p.property).pos
      (hB _ (mem_union_right _ p.property)))
lemma z501 (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : (data.Q → Fin B) → ℝ) :
    (data.z404 B hB).average (fun x => f (data.z499 x)) =
      (data.z500 B hB).average f := by
  have hi : Function.Injective data.z498 := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z : ↥(data.P ∪ data.Q) => z.val) hpq
  exact FiniteLaw.z497 data.z498 hi
    (fun p => z315 B p.val (data.prime p).pos (hB _ p.property)) f
lemma z502 (x : data.Q → Fin B) :
    ∃ n : ℤ, ∀ p : data.Q, (n : ZMod p.val) = ((x p).val : ZMod p.val) := by
  let (p : data.Q) : NeZero p.val := ⟨(data.primeQ _ p.property).ne_zero⟩
  apply z267 (fun p : data.Q => p.val)
  intro p q hpq
  exact (Nat.coprime_primes (data.primeQ _ p.property) (data.primeQ _ q.property)).mpr
    (fun he => hpq (Subtype.ext he))
noncomputable def z503 (x : data.Q → Fin B) : ℤ :=
  (data.z502 x).choose
lemma z504 (x : data.Q → Fin B) (p : data.Q) :
    (data.z503 x : ZMod p.val) = ((x p).val : ZMod p.val) :=
  (data.z502 x).choose_spec p
lemma z505 (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (site : ℤ) (f : ℤ → ℝ)
    (hf : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → f n = f m) :
    (data.z404 B hB).average (fun x => f (data.z435 x + site)) =
      (data.z500 B hB).average (fun x =>
        f (data.z503 x + site)) := by
  calc
    _ = (data.z404 B hB).average (fun x =>
        f (data.z503 (data.z499 x) + site)) := by
      apply congrArg (data.z404 B hB).average
      funext x
      apply hf
      intro q hq
      let p : data.Q := ⟨q, hq⟩
      rw [Int.cast_add, Int.cast_add]
      exact congrArg (fun z : ZMod q => z + (site : ZMod q))
        ((data.z436 x (data.z498 p)).trans
          (data.z504 (data.z499 x) p).symm)
    _ = _ := data.z501 hB
      (fun x => f (data.z503 x + site))
end z403
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z506 (P S : Finset ℕ) (hSP : S ⊆ P) : Finset P :=
  S.attach.image (fun p => (⟨p.val, hSP p.property⟩ : P))
lemma z507 (P S : Finset ℕ) (hSP : S ⊆ P) :
    (z506 P S hSP).card = S.card := by
  have hi : Function.Injective (fun p : S => (⟨p.val, hSP p.property⟩ : P)) := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun r : P => r.val) hpq)
  simp only [z506, card_image_of_injective _ hi, card_attach]
noncomputable def z508 (S : Finset ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ S, ((if (p : ℤ) ∣ n then 1 else 0) + 1 / (p : ℝ))
noncomputable def z509 (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, 2 / (p : ℝ)
lemma z510 (S : Finset ℕ) (n : ℤ) :
    0 ≤ z508 S n := by
  apply prod_nonneg
  intro p _
  split_ifs <;> positivity
lemma z511 (S : Finset ℕ) (n : ℤ) :
    |z379 S n| ≤ z508 S n := by
  rw [z379, abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro p _
  have hi : 0 ≤ (if (p : ℤ) ∣ n then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hp : 0 ≤ (p : ℝ)⁻¹ := by positivity
  simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hi, abs_of_nonneg hp, one_div] using
    abs_sub_le (if (p : ℤ) ∣ n then (1 : ℝ) else 0) 0 (p : ℝ)⁻¹
lemma z512 (P S : Finset ℕ) (hSP : S ⊆ P) (n : ℤ) :
    z508 S n =
      z471 (fun p : P => 1 / (p.val : ℝ)) (z506 P S hSP)
        (fun p => decide ((p.val : ℤ) ∣ n)) := by
  rw [z477]
  unfold z506
  rw [prod_image]
  · simp only [z508, decide_eq_true_eq]
    exact (prod_attach S (fun p : ℕ =>
      (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ))).symm
  · intro p _ q _ hpq
    exact Subtype.ext (congrArg (fun r : P => r.val) hpq)
lemma z513 (P S : Finset ℕ) (hSP : S ⊆ P) :
    z509 S =
      z472 (fun p : P => 1 / (p.val : ℝ)) (z506 P S hSP) := by
  rw [z478]
  unfold z506
  rw [prod_image]
  · simp only [z509, mul_one_div]
    exact (prod_attach S (fun p : ℕ => (2 : ℝ) / p)).symm
  · intro p _ q _ hpq
    exact Subtype.ext (congrArg (fun r : P => r.val) hpq)
lemma z514 (d : ℕ) (hd : Squarefree d) :
    z509 d.primeFactors = (2 : ℝ) ^ d.primeFactors.card / d := by
  unfold z509
  rw [prod_div_distrib, prod_const]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
lemma z515 (P : Finset ℕ) (n : ℤ) :
    (z443 P n : ℝ) =
      z210 (fun p : P => decide ((p.val : ℤ) ∣ n)) := by
  rw [z458, z199, z211]
  rfl
namespace z403
variable {h J M B : ℕ} (data : z403 h J M)
lemma z516
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ)
    (F : (data.P → Bool) → ℝ) :
    (data.z404 B hB).average (fun x =>
      F (fun p : data.P => decide ((p.val : ℤ) ∣ data.z435 x + site))) =
      (z175 data.P (fun p hp => (data.primeP p hp).two_le)).average F := by
  let e : data.P → ↥(data.P ∪ data.Q) := fun p => ⟨p.val, mem_union_left _ p.property⟩
  have he : Function.Injective e := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun r : ↥(data.P ∪ data.Q) => r.val) hpq)
  calc
    _ = (data.z404 B hB).average (fun x =>
        F (z321 data.P B site (fun p => x (e p)))) := by
      apply congrArg (data.z404 B hB).average
      funext x
      apply congrArg F
      funext p
      change decide ((p.val : ℤ) ∣ data.z435 x + site) =
        decide ((p.val : ℤ) ∣ (x (e p)).val + site)
      have hdiv : (p.val : ℤ) ∣ data.z435 x + site ↔
          (p.val : ℤ) ∣ (x (e p)).val + site := data.z437 x (e p) site
      simp only [hdiv]
    _ = (FiniteLaw.z38 (fun p : data.P => z315 B p.val
        (data.primeP p p.property).pos (hB p (mem_union_left _ p.property)))).average
          (fun z => F (z321 data.P B site z)) :=
      FiniteLaw.z497 e he
        (fun p => z315 B p.val (data.prime p).pos (hB p p.property))
        (fun z => F (z321 data.P B site z))
    _ = _ := z323 data.P B (fun p hp => (data.primeP p hp).two_le)
      (fun p hp => hB p (mem_union_left _ hp)) site F
theorem z517 (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card) (site : ℤ) :
    (data.z404 B hB).average (fun x =>
      z508 S (data.z435 x + site) *
        if 6 * W * S.card < (z443 data.P (data.z435 x + site) : ℝ)
          then 1 else 0) ≤
      z509 S * Real.exp (-2 * W * S.card) := by
  let q := fun p : data.P => 1 / (p.val : ℝ)
  let T := z506 data.P S hSP
  have hq0 (p : data.P) : 0 ≤ q p := by dsimp [q]; positivity
  have hq1 (p : data.P) : q p ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (data.primeP p p.property).pos)).mpr
    exact_mod_cast (data.primeP p p.property).one_lt.le
  have hm : (∑ p : data.P, q p) ≤ 2 * W * T.card := by
    rw [z507]
    change (∑ p : data.P, 1 / (p.val : ℝ)) ≤ 2 * W * S.card
    rw [sum_coe_sort data.P (fun p : ℕ => 1 / (p : ℝ))]
    exact hmass
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      z508 S (data.z435 x + site) *
        (if 6 * W * S.card < (z443 data.P (data.z435 x + site) : ℝ)
          then (1 : ℝ) else 0) =
      z471 q T (fun p : data.P =>
        decide ((p.val : ℤ) ∣ data.z435 x + site)) *
        (if 6 * W * T.card < z210 (fun p : data.P =>
          decide ((p.val : ℤ) ∣ data.z435 x + site)) then 1 else 0) := by
    rw [z512 data.P S hSP,
      z515, z507]
  simp_rw [he]
  rw [data.z516 hB site (fun a =>
    z471 q T a * if 6 * W * T.card < z210 a then 1 else 0)]
  have ht := z485 q T hq0 hq1 W hW hm
  rw [z507, ← z513] at ht
  simpa only [z175, z174, T, q, z507] using ht
end z403
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma z518 {ι κ A : Type*}
    [Fintype ι] [Fintype κ] [Fintype A] [DecidableEq ι] [DecidableEq κ]
    (μ : ι → FiniteLaw A) (ν : κ → FiniteLaw A)
    (f : (ι → A) → ℝ) (g : (κ → A) → ℝ) :
    (z38 (Sum.elim μ ν)).average
      (fun x => f (fun i => x (Sum.inl i)) * g (fun k => x (Sum.inr k))) =
      (z38 μ).average f * (z38 ν).average g := by
  let e := Equiv.sumArrowEquivProdArrow ι κ A
  calc
    _ = ∑ xy : (ι → A) × (κ → A),
        (z38 (Sum.elim μ ν)).weight (Sum.elim xy.1 xy.2) * (f xy.1 * g xy.2) :=
      (e.symm.sum_comp (fun x => (z38 (Sum.elim μ ν)).weight x *
        (f (fun i => x (Sum.inl i)) * g (fun k => x (Sum.inr k))))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, z38, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr, average]
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
end FiniteLaw
namespace z403
variable {h J M B : ℕ} (data : z403 h J M)
def z519 (x : ↥(data.P ∪ data.Q) → Fin B) : data.P → Fin B :=
  fun p => x ⟨p.val, mem_union_left _ p.property⟩
noncomputable def z520 (B : ℕ)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) : FiniteLaw (data.P → Fin B) :=
  FiniteLaw.z38 (fun p : data.P =>
    z315 B p.val (data.primeP _ p.property).pos
      (hB _ (mem_union_left _ p.property)))
lemma z521
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : (data.P → Fin B) → ℝ) (g : (data.Q → Fin B) → ℝ) :
    (data.z404 B hB).average (fun x =>
      f (data.z519 x) * g (data.z499 x)) =
      (data.z520 B hB).average f *
        (data.z500 B hB).average g := by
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
    z315 B p.val (data.prime p).pos (hB _ p.property)
  have hμ : (fun i => μ (e i)) = Sum.elim
      (fun p : data.P => z315 B p.val (data.primeP _ p.property).pos
        (hB _ (mem_union_left _ p.property)))
      (fun p : data.Q => z315 B p.val (data.primeQ _ p.property).pos
        (hB _ (mem_union_right _ p.property))) := by
    funext i
    cases i <;> rfl
  have ht := FiniteLaw.z497 e he μ
    (fun x => f (fun p => x (Sum.inl p)) * g (fun p => x (Sum.inr p)))
  rw [hμ, FiniteLaw.z518] at ht
  exact ht
lemma z522
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ)
    (F : (data.P → Bool) → ℝ) (g : ℤ → ℝ)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.z404 B hB).average (fun x =>
      F (fun p : data.P => decide ((p.val : ℤ) ∣ data.z435 x + site)) *
        g (data.z435 x + site)) =
      (z175 data.P (fun p hp => (data.primeP p hp).two_le)).average F *
        (data.z500 B hB).average (fun z =>
          g (data.z503 z + site)) := by
  calc
    _ = (data.z404 B hB).average (fun x =>
        F (z321 data.P B site (data.z519 x)) *
          g (data.z503 (data.z499 x) + site)) := by
      apply congrArg (data.z404 B hB).average
      funext x
      apply congrArg₂ (fun a b : ℝ => a * b)
      · apply congrArg F
        funext p
        change decide ((p.val : ℤ) ∣ data.z435 x + site) =
          decide ((p.val : ℤ) ∣ (x ⟨p.val, mem_union_left _ p.property⟩).val + site)
        have hdiv : (p.val : ℤ) ∣ data.z435 x + site ↔
            (p.val : ℤ) ∣ (x ⟨p.val, mem_union_left _ p.property⟩).val + site :=
          data.z437 x ⟨p.val, mem_union_left _ p.property⟩ site
        simp only [hdiv]
      · apply hg
        intro q hq
        let p : data.Q := ⟨q, hq⟩
        rw [Int.cast_add, Int.cast_add]
        exact congrArg (fun a : ZMod q => a + (site : ZMod q))
          ((data.z436 x (data.z498 p)).trans
            (data.z504 (data.z499 x) p).symm)
    _ = (data.z520 B hB).average
        (fun z => F (z321 data.P B site z)) *
          (data.z500 B hB).average
            (fun z => g (data.z503 z + site)) :=
      data.z521 hB
        (fun z : data.P → Fin B => F (z321 data.P B site z))
        (fun z : data.Q → Fin B => g (data.z503 z + site))
    _ = _ := by
      congr 1
      exact z323 data.P B (fun p hp => (data.primeP p hp).two_le)
        (fun p hp => hB p (mem_union_left _ hp)) site F
lemma z523
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (site : ℤ) (g : ℤ → ℝ)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.z404 B hB).average (fun x =>
      z508 S (data.z435 x + site) * g (data.z435 x + site)) =
      z509 S * (data.z500 B hB).average
        (fun z => g (data.z503 z + site)) := by
  let q := fun p : data.P => 1 / (p.val : ℝ)
  let T := z506 data.P S hSP
  have hq0 (p : data.P) : 0 ≤ q p := by dsimp [q]; positivity
  have hq1 (p : data.P) : q p ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (data.primeP p p.property).pos)).mpr
    exact_mod_cast (data.primeP p p.property).one_lt.le
  simp_rw [z512 data.P S hSP]
  rw [data.z522 hB site (z471 q T) g hg]
  have hm : (z175 data.P (fun p hp => (data.primeP p hp).two_le)).average
      (z471 q T) = z509 S := by
    simpa only [z175, z174, q, T] using
      (z482 q T hq0 hq1).trans
        (z513 data.P S hSP).symm
  rw [hm]
theorem z524
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card)
    (site : ℤ) (g : ℤ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.z404 B hB).average (fun x =>
      (z508 S (data.z435 x + site) *
        if 6 * W * S.card < (z443 data.P (data.z435 x + site) : ℝ)
          then 1 else 0) * g (data.z435 x + site)) ≤
      (z509 S * Real.exp (-2 * W * S.card)) *
        (data.z500 B hB).average (fun z =>
          g (data.z503 z + site)) := by
  let q := fun p : data.P => 1 / (p.val : ℝ)
  let T := z506 data.P S hSP
  let F := fun a : data.P → Bool => z471 q T a *
    if 6 * W * T.card < z210 a then (1 : ℝ) else 0
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      (z508 S (data.z435 x + site) *
        if 6 * W * S.card < (z443 data.P (data.z435 x + site) : ℝ)
          then (1 : ℝ) else 0) =
      F (fun p : data.P => decide ((p.val : ℤ) ∣ data.z435 x + site)) := by
    dsimp [F]
    rw [z512 data.P S hSP,
      z515, z507]
  have htail : (z175 data.P (fun p hp => (data.primeP p hp).two_le)).average F ≤
      z509 S * Real.exp (-2 * W * S.card) := by
    rw [← data.z516 hB site F]
    simp_rw [← he]
    exact data.z517 hB S hSP W hW hmass site
  simp_rw [he]
  rw [data.z522 hB site F g hg]
  exact mul_le_mul_of_nonneg_right htail
    ((data.z500 B hB).z31 (fun z => hg0 _))
end z403
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma z525 {α : Type*} [Fintype α] (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.average (fun x => f x + g x) = μ.average f + μ.average g := by
  simp only [average, mul_add, sum_add_distrib]
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def z526 (n : ℤ) : ℂ := liouville n.toNat
lemma z527 (n : ℕ) : ‖liouville n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [liouville]
  · exact z2 n (Nat.pos_of_ne_zero hn)
lemma z528 (n : ℤ) : ‖z526 n‖ ≤ 1 :=
  z527 _
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def z529 (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
    (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ) : ℂ :=
  if keep n ∧ keep m ∧ q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧
    eligible q ∧ (q : ℤ) ∣ n ∧ z381 Q u eligible g L K extra n ∧
    z381 Q u eligible g L K extra m then
      (u q * center n : ℝ) * z526 n * z526 m else 0
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
def z530 (s Q : ℕ) : Fin s × Fin Q ≃ Fin Q × Fin s :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm s Q)).trans finProdFinEquiv.symm)
def z531 {s Q : ℕ} (r : Fin s) (j : Fin Q) : Fin Q :=
  (z530 s Q (r, j)).1
lemma z532 {s Q : ℕ} (r : Fin s) (j : Fin Q) :
    (z531 r j).val = (j.val + Q * r.val) / s := rfl
def z533 {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) : Fin s :=
  ⟨s * k.val / Q, (Nat.div_lt_iff_lt_mul hQ).mpr
    (Nat.mul_lt_mul_of_pos_left k.isLt hs)⟩
lemma z534 {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q)
    (r : Fin s) (j : Fin Q) (hj : s ≤ j.val) :
    z533 hs hQ (z531 r j) = r := by
  apply Fin.ext
  change s * (z531 r j).val / Q = r.val
  rw [z532]
  have hmod := Nat.mod_lt (j.val + Q * r.val) hs
  have hsplit := Nat.mod_add_div (j.val + Q * r.val) s
  have hmod0 := Nat.zero_le ((j.val + Q * r.val) % s)
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · have hjQ := j.isLt
    nlinarith
theorem z535 {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (r : Fin s) :
    (∑ j : Fin Q, if z533 hs hQ (z531 r j) ≠ r then (1 : ℝ) else 0) /
        (Q : ℝ) ≤ (s : ℝ) / Q := by
  let E : Finset (Fin Q) := Finset.univ.filter
    (fun j => z533 hs hQ (z531 r j) ≠ r)
  have hsmall (j : E) : j.val.val < s := by
    have he := (Finset.mem_filter.mp j.property).2
    by_contra h
    exact he (z534 hs hQ r j.val (Nat.le_of_not_gt h))
  let emb : E → Fin s := fun j => ⟨j.val.val, hsmall j⟩
  have hinj : Function.Injective emb := by
    intro j k h
    apply Subtype.ext
    apply Fin.ext
    simpa only [emb] using congrArg (fun z : Fin s => z.val) h
  have hcard : E.card ≤ s := by
    simpa using Fintype.card_le_of_injective emb hinj
  have hsum : (∑ j : Fin Q,
      if z533 hs hQ (z531 r j) ≠ r then (1 : ℝ) else 0) = (E.card : ℝ) := by
    exact Finset.sum_boole _ _
  rw [hsum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
  exact_mod_cast hcard
noncomputable def z536 (B : ℕ) : Fin (2 ^ B) ≃ z225 B :=
  Fintype.equivOfCardEq (by simp [z225])
noncomputable def z537 {s B : ℕ} (r : Fin s) (j : Fin (2 ^ B)) : z225 B :=
  z536 B (z531 r j)
noncomputable def z538 {s B : ℕ} (hs : 0 < s) (x : z225 B) : Fin s :=
  z533 hs (by positivity) ((z536 B).symm x)
@[simp] lemma z539 {s B : ℕ} (hs : 0 < s) (r : Fin s) (j : Fin (2 ^ B)) :
    z538 hs (z537 r j) = z533 hs (by positivity) (z531 r j) := by
  simp [z538, z537]
end TPC
end OAI
namespace OAI
namespace TPC.z261
open Finset
def z540 {n m : ℕ} (σ : Fin n → Bool → z261 m) : z261 n → z261 m
  | .literal i positive => σ i positive
  | .andGate children => .andGate (fun i => z540 σ (children i))
  | .orGate children => .orGate (fun i => z540 σ (children i))
lemma z541 {n m : ℕ} (σ : Fin n → Bool → z261 m)
    (F : z225 m → z225 n)
    (hσ : ∀ i positive x, (σ i positive).eval x = if positive then F x i else !(F x i))
    (c : z261 n) (x : z225 m) : (z540 σ c).eval x = c.eval (F x) := by
  induction c with
  | literal i positive => exact hσ i positive x
  | andGate children ih => simp only [z540, eval, ih]
  | orGate children ih => simp only [z540, eval, ih]
lemma z542 {n m d : ℕ} (σ : Fin n → Bool → z261 m)
    (hσ : ∀ i positive, (σ i positive).depth ≤ d) (c : z261 n) :
    (z540 σ c).depth ≤ c.depth + d := by
  induction c with
  | literal i positive => simpa [z540, depth] using hσ i positive
  | andGate children ih =>
      simp only [z540, depth]
      have hs : (Finset.univ.sup fun i => (z540 σ (children i)).depth) ≤
          (Finset.univ.sup fun i => (children i).depth) + d := by
        apply Finset.sup_le
        intro i hi
        exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun i => (children i).depth) hi) d)
      omega
  | orGate children ih =>
      simp only [z540, depth]
      have hs : (Finset.univ.sup fun i => (z540 σ (children i)).depth) ≤
          (Finset.univ.sup fun i => (children i).depth) + d := by
        apply Finset.sup_le
        intro i hi
        exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun i => (children i).depth) hi) d)
      omega
lemma z543 {n m K : ℕ} (σ : Fin n → Bool → z261 m)
    (hK : 1 ≤ K) (hσ : ∀ i positive, (σ i positive).size ≤ K) (c : z261 n) :
    (z540 σ c).size ≤ K * c.size := by
  induction c with
  | literal i positive => simpa [z540, size] using hσ i positive
  | andGate children ih =>
      simp only [z540, size]
      calc
        1 + ∑ i, (z540 σ (children i)).size ≤ K + ∑ i, K * (children i).size :=
          Nat.add_le_add hK (Finset.sum_le_sum (fun i _ => ih i))
        _ = K * (1 + ∑ i, (children i).size) := by rw [← Finset.mul_sum]; ring
  | orGate children ih =>
      simp only [z540, size]
      calc
        1 + ∑ i, (z540 σ (children i)).size ≤ K + ∑ i, K * (children i).size :=
          Nat.add_le_add hK (Finset.sum_le_sum (fun i _ => ih i))
        _ = K * (1 + ∑ i, (children i).size) := by rw [← Finset.mul_sum]; ring
def z544 {n B : ℕ} (v : Fin B → Fin n) (z : z225 B) : z261 n :=
  .andGate (fun i => .literal (v i) (z i))
def z545 (n : ℕ) : z261 n := .orGate (fun i : Fin 0 => Fin.elim0 i)
lemma z546 {n : ℕ} (i : Fin n) (positive : Bool) (x : z225 n) :
    (.literal i positive : z261 n).eval x = true ↔ x i = positive := by
  cases h : x i <;> cases positive <;> simp [eval, h]
lemma z547 {n B : ℕ} (v : Fin B → Fin n)
    (z : z225 B) (x : z225 n) :
    (z544 v z).eval x = true ↔ (fun i => x (v i)) = z := by
  change (decide (∀ i : Fin B, (.literal (v i) (z i) : z261 n).eval x = true) = true) ↔ _
  constructor
  · intro h
    funext i
    exact (z546 (v i) (z i) x).mp ((of_decide_eq_true h) i)
  · intro h
    apply decide_eq_true
    intro i
    exact (z546 (v i) (z i) x).mpr (congrFun h i)
@[simp] lemma z548 (n : ℕ) (x : z225 n) :
    (z545 n).eval x = false := by simp [z545, eval]
noncomputable def z549 {n B : ℕ} (v : Fin B → Fin n)
    (F : z225 B → Bool) : z261 n :=
  .orGate (fun k : Fin (2 ^ B) =>
    if F (z536 B k) then z544 v (z536 B k)
    else z545 n)
lemma z550 {n B : ℕ} (v : Fin B → Fin n) (F : z225 B → Bool)
    (x : z225 n) : (z549 v F).eval x = F (fun i => x (v i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [z549, eval, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    split_ifs at hk with hF
    · have heq := (z547 v (z536 B k) x).mp hk
      rwa [heq]
    · simp only [z548, Bool.false_eq_true] at hk
  · intro hF
    refine ⟨(z536 B).symm (fun i => x (v i)), ?_⟩
    simp only [Equiv.apply_symm_apply, hF, ite_true]
    exact (z547 v _ x).mpr rfl
lemma z551 {n B : ℕ} (v : Fin B → Fin n) (z : z225 B) :
    (z544 v z).depth = 1 := by simp [z544, depth]
lemma z552 {n B : ℕ} (v : Fin B → Fin n) (z : z225 B) :
    (z544 v z).size = 1 + B := by simp [z544, size]
lemma z553 {n B : ℕ} (v : Fin B → Fin n) (F : z225 B → Bool) :
    (z549 v F).depth ≤ 2 := by
  change 1 + (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (z536 B k) then z544 v (z536 B k)
      else z545 n).depth) ≤ 2
  have hs : (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (z536 B k) then z544 v (z536 B k)
      else z545 n).depth) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    split_ifs <;> simp [z551, z545, depth]
  omega
lemma z554 {n B : ℕ} (v : Fin B → Fin n) (F : z225 B → Bool) :
    (z549 v F).size ≤ 1 + 2 ^ B * (1 + B) := by
  change 1 + (∑ k : Fin (2 ^ B),
    (if F (z536 B k) then z544 v (z536 B k)
      else z545 n).size) ≤ _
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _k : Fin (2 ^ B), (1 + B) := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> simp [z552, z545, size]
    _ = 2 ^ B * (1 + B) := by simp
noncomputable def z555 {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → z225 B → Bool) (c : z261 n) : z261 m :=
  z540 (fun i positive => z549 (v i)
    (fun z => if positive then F i z else !(F i z))) c
lemma z556 {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → z225 B → Bool) (c : z261 n) (x : z225 m) :
    (z555 v F c).eval x = c.eval (fun i => F i (fun j => x (v i j))) := by
  apply z541
  intro i positive y
  exact z550 _ _ y
lemma z557 {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → z225 B → Bool) (c : z261 n) :
    (z555 v F c).depth ≤ c.depth + 2 :=
  z542 _ (fun _ _ => z553 _ _) c
lemma z558 {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → z225 B → Bool) (c : z261 n) :
    (z555 v F c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  z543 _ (by omega) (fun _ _ => z554 _ _) c
end TPC.z261
end OAI
namespace OAI
namespace TPC
open Finset
def z559 {ι : Type*} (α β : ι → Type*) :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
def z560 {ι : Type*} (s : ι → ℕ) (Q : ℕ) :
    ((∀ i, Fin (s i)) × (ι → Fin Q)) ≃ ((ι → Fin Q) × (∀ i, Fin (s i))) :=
  (z559 (fun i => Fin (s i)) (fun _ => Fin Q)).symm.trans
    ((Equiv.piCongrRight (fun i => z530 (s i) Q)).trans
      (z559 (fun _ => Fin Q) (fun i => Fin (s i))))
def z561 {ι : Type*} {s : ι → ℕ} {Q : ℕ}
    (r : ∀ i, Fin (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  fun i => z531 (r i) (j i)
lemma z562 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) (Q : ℕ) (F : (ι → Fin Q) → ℝ) :
    (∑ r : ∀ i, Fin (s i), ∑ j : ι → Fin Q, F (z561 r j)) =
      (∏ i, s i : ℕ) * ∑ k : ι → Fin Q, F k := by
  rw [← Fintype.sum_prod_type']
  change (∑ x : (∀ i, Fin (s i)) × (ι → Fin Q),
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1) (z560 s Q x)) = _
  rw [(z560 s Q).sum_comp
    (fun y : (ι → Fin Q) × (∀ i, Fin (s i)) => F y.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
lemma z563 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    (∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
      z24 (@z561 ι s Q) r k) =
        1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hJ : (Fintype.card (ι → Fin Q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD : ((∏ i, s i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (∏ i, s i)
  unfold z24
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [z562 s Q (fun z => if z = k then (1 : ℝ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
noncomputable def z564 {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ}
    (r : ∀ i, ZMod (s i)) (j : ι → Fin Q) : ι → Fin Q :=
  z561 (fun i => (ZMod.finEquiv (s i)).symm (r i)) j
lemma z565 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] {Q : ℕ} (hQ : 0 < Q) (k : ι → Fin Q) :
    z22 (z24 (@z564 ι s _ Q)) (z27 s) k =
      1 / (Fintype.card (ι → Fin Q) : ℝ) := by
  let e : (∀ i, Fin (s i)) ≃ (∀ i, ZMod (s i)) :=
    Equiv.piCongrRight (fun i => (ZMod.finEquiv (s i)).toEquiv)
  calc
    _ = ∑ r : ∀ i, Fin (s i), (1 / (∏ i, s i : ℕ)) *
        z24 (@z561 ι s Q) r k := by
      unfold z22 z27
      rw [← e.sum_comp]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      unfold z24 z564
      simp [e]
    _ = _ := z563 s hQ k
noncomputable def z566 (ι : Type*) (B : ℕ) :
    (ι → Fin (2 ^ B)) ≃ (ι → z225 B) :=
  Equiv.piCongrRight (fun _ => z536 B)
noncomputable def z567 {ι : Type*} (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (r : ∀ i, ZMod (s i)) (j : ι → Fin (2 ^ B)) : ι → z225 B :=
  z566 ι B (z564 s r j)
lemma z568 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ) (x : ι → z225 B) :
    z22 (z24 (z567 s B)) (z27 s) x =
      1 / (Fintype.card (ι → z225 B) : ℝ) := by
  have heq (r : ∀ i, ZMod (s i)) :
      z24 (z567 s B) r x =
        z24 (@z564 ι s _ (2 ^ B)) r ((z566 ι B).symm x) := by
    unfold z24
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have heq : z567 s B r j = x ↔
        z564 s r j = (z566 ι B).symm x := by
      change z566 ι B (z564 s r j) = x ↔ _
      exact (z566 ι B).eq_symm_apply.symm
    simp only [heq]
  unfold z22
  simp_rw [heq]
  change z22 (z24 (@z564 ι s _ (2 ^ B)))
    (z27 s) ((z566 ι B).symm x) = _
  rw [z565 s (by positivity)]
  rw [Fintype.card_congr (z566 ι B)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def z569 {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → z225 n) (x : z225 n) : ℝ :=
  (Fintype.card (z225 n) : ℝ) / Fintype.card α *
    ∑ a, if sample a = x then 1 else 0
lemma z570 {α : Type*} [Fintype α] {n : ℕ}
    (sample : α → z225 n) (x : z225 n) : 0 ≤ z569 sample x := by
  unfold z569
  positivity
lemma z571 {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → z225 n) (F : z225 n → ℝ) :
    z226 (fun x => z569 sample x * F x) =
      z58 (fun a => F (sample a)) := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcube : (Fintype.card (z225 n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ x : z225 n,
      (∑ a, if sample a = x then (1 : ℝ) else 0) * F x) = ∑ a, F (sample a) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp
  unfold z226 z569 z58
  calc
    _ = ((Fintype.card (z225 n) : ℝ) / Fintype.card α *
        (∑ x : z225 n, (∑ a, if sample a = x then (1 : ℝ) else 0) * F x)) /
          Fintype.card (z225 n) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [hsum]; field_simp
lemma z572 {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → z225 n) : z226 (z569 sample) = 1 := by
  simpa using z571 sample (fun _ => 1)
lemma z573 {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    (sample : α → z225 n) (S : Finset (Fin n)) :
    z244 (z569 sample) S = z58 (fun a => walsh S (sample a)) :=
  z571 sample (walsh S)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma z574 {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (z243 n t).card ≤ (t + 1) * n ^ t := by
  have hsub : z243 n t ⊆ (Finset.range (t + 1)).biUnion
      (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    intro S hS
    have ht := (Finset.mem_filter.mp hS).2.2
    apply Finset.mem_biUnion.mpr
    refine ⟨S.card, Finset.mem_range.mpr (by omega), ?_⟩
    simp
  calc
    (z243 n t).card ≤ ((Finset.range (t + 1)).biUnion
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
lemma z575 {n : ℕ} (hn : 0 < n)
    (f : z225 n → ℝ) (t : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hf : ∀ S ∈ z243 n t, |z244 f S| ≤ δ) :
    z246 f t ≤ δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t := by
  unfold z246
  calc
    (∑ S ∈ z243 n t, |z244 f S|) ≤ ∑ _S ∈ z243 n t, δ :=
      Finset.sum_le_sum hf
    _ = δ * ((z243 n t).card : ℝ) := by simp [mul_comm]
    _ ≤ δ * (((t + 1) * n ^ t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast z574 hn t) hδ
    _ = _ := by push_cast; ring
theorem z263.z576 (hBraverman : z263) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (c : z261 n), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (f : z225 n → ℝ) (δ a : ℝ),
          (∀ x, 0 ≤ f x) → z226 f = 1 → 0 ≤ δ →
          (∀ S ∈ z243 n t, |z244 f S| ≤ δ) →
          δ * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤ a →
          |z226 (fun x => f x * c.indicator x) - z226 c.indicator| ≤
            3 * a / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.z266
  refine ⟨K, C, hK, hC, ?_⟩
  intro n hn c hc ε hε hεmax t ht f δ a hf hmean hδ hcoeff ha
  have hmass := z575 hn f t δ hδ hcoeff
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  exact hbound n c hc ε hε hεmax t ht f a hf hmean ha0 (hmass.trans ha)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma z577 {α β J : Type*} [Fintype β] [DecidableEq β]
    [Fintype J] (F : α → J → β) (u : β → ℝ) (x : α) :
    (∑ y, z24 F x y * u y) = z58 (fun j => u (F x j)) := by
  unfold z24 z58
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp
lemma z578 {α β : Type*} [Fintype α] [Fintype β]
    (K : α → β → ℝ) (p : α → ℝ) (u : β → ℝ) :
    (∑ y, z22 K p y * u y) = ∑ x, p x * ∑ y, K x y * u y := by
  unfold z22
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
lemma z579 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] (B : ℕ)
    (u : (ι → z225 B) → ℝ) :
    z58 (fun r : ∀ i, ZMod (s i) =>
      z58 (fun j : ι → Fin (2 ^ B) => u (z567 s B r j))) =
        z58 u := by
  rw [← z65 s]
  simp_rw [← z577 (z567 s B) u]
  rw [← z578]
  simp_rw [z568]
  unfold z58
  rw [← Finset.mul_sum]
  ring
def z580 (m B : ℕ) : (Fin m → z225 B) ≃ z225 (m * B) :=
  (Equiv.curry (Fin m) (Fin B) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
@[simp] lemma z581 {m B : ℕ} (z : Fin m → z225 B)
    (k : Fin (m * B)) : z580 m B z k = z k.divNat k.modNat := rfl
def z582 {m B : ℕ} (S : Finset (Fin (m * B))) : Finset (Fin m) :=
  S.image (fun k => k.divNat)
lemma z583 {m B : ℕ} (S : Finset (Fin (m * B))) :
    (z582 S).card ≤ S.card := Finset.card_image_le
lemma z584 {m B : ℕ} (S : Finset (Fin (m * B))) {k : Fin (m * B)} (hk : k ∈ S) :
    k.divNat ∈ z582 S := Finset.mem_image_of_mem _ hk
def z585 {m B : ℕ} (C : Finset (Fin m)) (z : C → z225 B) : Fin m → z225 B :=
  fun i => if h : i ∈ C then z ⟨i, h⟩ else fun _ => false
noncomputable def z586 {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : z582 S → z225 B) : ℝ :=
  walsh S (z580 m B (z585 (z582 S) z))
lemma z587 {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : Fin m → z225 B) :
    z586 S (fun i : z582 S => z i) = walsh S (z580 m B z) := by
  unfold z586 walsh
  apply Finset.prod_congr rfl
  intro k hk
  simp only [z581, z585, dif_pos (z584 S hk)]
lemma z588 {m B : ℕ} (S : Finset (Fin (m * B)))
    (z : z582 S → z225 B) : |z586 S z| = 1 := abs_walsh _ _
noncomputable def z589 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a : ℕ) {N : ℕ} (x : Fin N × (Fin m → Fin (2 ^ B))) : z225 (m * B) :=
  z580 m B (z567 s B (fun i => (a + x.1.val : ZMod (s i))) x.2)
noncomputable def z590 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) : z225 (m * B) → ℝ :=
  z569 (@z589 m s _ B a N)
lemma z591 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (x : z225 (m * B)) : 0 ≤ z590 s B a N x :=
  z570 _ x
lemma z592 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B a N : ℕ) (hN : 0 < N) : z226 (z590 s B a N) = 1 := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  exact z572 _
noncomputable def z593 {m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (S : Finset (Fin (m * B)))
    (r : ∀ i : z582 S, ZMod (s i)) : ℝ :=
  z58 (fun j : z582 S → Fin (2 ^ B) =>
    z586 S (z567 (fun i : z582 S => s i) B r j))
lemma z594 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i : z582 S, ZMod (s i)) :
    |z593 s S r| ≤ 1 := by
  apply z63
  intro j
  exact (z588 _ _).le
lemma z595 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (C : Finset (Fin m)) (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) :
    (fun i : C => z567 s B r j i) =
      z567 (fun i : C => s i) B (fun i : C => r i) (fun i : C => j i) := rfl
lemma z596 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (r : ∀ i, ZMod (s i)) :
    z593 s S (fun i : z582 S => r i) =
      z58 (fun j : Fin m → Fin (2 ^ B) =>
        walsh S (z580 m B (z567 s B r j))) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [z593, ← z62 (fun _ : Fin m => Fin (2 ^ B)) (z582 S)]
  apply congrArg z58
  funext j
  rw [← z595, z587]
lemma z597 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (S : Finset (Fin (m * B))) (hS : S.Nonempty) : z58 (z593 s S) = 0 := by
  rw [← z62 (fun i : Fin m => ZMod (s i)) (z582 S)]
  simp_rw [z596]
  rw [z579 s B (fun z => walsh S (z580 m B z))]
  have heq := z60 (z580 m B) (walsh S)
  rw [heq]
  exact z241 hS
lemma z598 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) :
    z244 (z590 s B a N) S =
      z58 (fun j : Fin N =>
        z593 s S (fun i : z582 S => (a + j.val : ZMod (s i)))) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  rw [z590, z573,
    z61 (fun (j : Fin N) (noise : Fin m → Fin (2 ^ B)) =>
      walsh S (z589 s B a (j, noise)))]
  apply congrArg z58
  funext j
  change z58 (fun noise : Fin m → Fin (2 ^ B) =>
      walsh S (z580 m B
        (z567 s B (fun i => (a + j.val : ZMod (s i))) noise))) = _
  exact (z596 s S (fun i => (a + j.val : ZMod (s i)))).symm
theorem z599 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (S : Finset (Fin (m * B))) (hS : S.Nonempty) :
    |z244 (z590 s B a N) S| ≤
      (∏ i : z582 S, s i : ℕ) / (N : ℝ) := by
  have hcopS : Pairwise (fun i j : z582 S => (s i).Coprime (s j)) := by
    intro i j hij
    exact hcop (fun h => hij (Subtype.ext h))
  have h := z66 (fun i : z582 S => s i) hcopS
    (a : ZMod (∏ i : z582 S, s i)) N hN (z593 s S)
    (z594 s S)
  have hvec (j : Fin N) :
      ZMod.prodEquivPi (fun i : z582 S => s i) hcopS
          ((a : ZMod (∏ i : z582 S, s i)) + (j.val : ZMod (∏ i : z582 S, s i))) =
        (fun i : z582 S => (a + j.val : ZMod (s i))) := by
    funext i
    simp only [ZMod.prodEquivPi_apply, map_add, map_natCast]
  simp_rw [hvec, z597 s S hS, sub_zero] at h
  rw [z598 s a N hN S]
  exact h
lemma z600 {m B : ℕ} (s : Fin m → ℕ)
    (S : Finset (Fin (m * B))) (M : ℝ) (hM : 1 ≤ M)
    (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) (ht : S.card ≤ t) :
    ((∏ i : z582 S, s i : ℕ) : ℝ) ≤ M ^ t := by
  calc
    ((∏ i : z582 S, s i : ℕ) : ℝ) = ∏ i : z582 S, (s i : ℝ) := by push_cast; rfl
    _ ≤ ∏ _i : z582 S, M :=
      Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hs i)
    _ = M ^ (z582 S).card := by simp
    _ ≤ M ^ t := pow_le_pow_right₀ hM ((z583 S).trans ht)
lemma z601 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (a N : ℕ) (hN : 0 < N) (M : ℝ) (hM : 1 ≤ M) (hs : ∀ i, (s i : ℝ) ≤ M) (t : ℕ) :
    ∀ S ∈ z243 (m * B) t,
      |z244 (z590 s B a N) S| ≤ M ^ t / (N : ℝ) := by
  intro S hS
  have hdata := (Finset.mem_filter.mp hS).2
  exact (z599 s hcop a N hN S hdata.1).trans
    (div_le_div_of_nonneg_right (z600 s S M hM hs t hdata.2)
      (Nat.cast_nonneg N))
theorem z263.z602 (hBraverman : z263) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (c : z261 (m * B)), c.depth ≤ 22 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |z58 (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
              c.indicator (z589 s B a x)) - z226 c.indicator| ≤
            3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hbound⟩ := hBraverman.z576
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := hbound (m * B) hn c hc ε hε hεmax t ht (z590 s B a N)
    (M ^ t / (N : ℝ)) A (z591 s B a N)
    (z592 s B a N hN) (by positivity)
    (z601 s hcop a N hN M hM hs t) hA
  simpa only [z590, z571] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma z603 {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : z58 f ≤ z58 g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
lemma z604 {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    z58 (fun x => ∑ i, f i x) = ∑ i, z58 (f i) := by
  unfold z58
  rw [Finset.sum_comm, Finset.sum_div]
lemma z605 {α : Type*} [Fintype α] (f g h : α → ℝ)
    (hfg : ∀ x, |f x - g x| ≤ h x) :
    |z58 f - z58 g| ≤ z58 h := by
  unfold z58
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    show |(Fintype.card α : ℝ)| = (Fintype.card α : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => hfg x))
lemma z606 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι)
    (f : β i → ℝ) :
    z58 (fun x : ∀ j, β j => f (x i)) = z58 f := by
  let e := Equiv.piSplitAt i β
  calc
    _ = z58 (fun x : β i × (∀ j : {j // j ≠ i}, β j) => f x.1) :=
      z60 e (fun x => f x.1)
    _ = _ := by
      rw [z61 (fun (x : β i) (_y : ∀ j : {j // j ≠ i}, β j) => f x)]
      simp only [z59]
noncomputable def z607 {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (B : ℕ) (x : Fin m → z225 B) : ∀ i, ZMod (s i) :=
  fun i => ZMod.finEquiv (s i) (z538 (NeZero.pos (s i)) (x i))
lemma z608 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (j : Fin m → Fin (2 ^ B)) (i : Fin m) :
    z607 s B (z567 s B r j) i =
      ZMod.finEquiv (s i) (z533 (NeZero.pos (s i)) (by positivity)
        (z531 ((ZMod.finEquiv (s i)).symm (r i)) (j i))) := by
  change ZMod.finEquiv (s i) (z538 (NeZero.pos (s i))
    (z537 ((ZMod.finEquiv (s i)).symm (r i)) (j i))) = _
  rw [z539]
lemma z609 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (r : ∀ i, ZMod (s i)) (i : Fin m) :
    z58 (fun j : Fin m → Fin (2 ^ B) =>
      if z607 s B (z567 s B r j) i ≠ r i then (1 : ℝ) else 0) ≤
        (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  simp_rw [z608]
  rw [z606 (fun _ : Fin m => Fin (2 ^ B)) i
    (fun j => if ZMod.finEquiv (s i) (z533 (NeZero.pos (s i)) (by positivity)
      (z531 ((ZMod.finEquiv (s i)).symm (r i)) j)) ≠ r i then (1 : ℝ) else 0)]
  have heq (j : Fin (2 ^ B)) :
      (ZMod.finEquiv (s i) (z533 (NeZero.pos (s i)) (by positivity)
        (z531 ((ZMod.finEquiv (s i)).symm (r i)) j)) ≠ r i) ↔
      z533 (NeZero.pos (s i)) (by positivity)
        (z531 ((ZMod.finEquiv (s i)).symm (r i)) j) ≠
          (ZMod.finEquiv (s i)).symm (r i) := by
    exact not_congr (ZMod.finEquiv (s i)).toEquiv.eq_symm_apply.symm
  simp_rw [heq]
  simpa only [z58, Fintype.card_fin] using
    z535 (NeZero.pos (s i)) (by positivity) ((ZMod.finEquiv (s i)).symm (r i))
noncomputable def z610 {α : Type*} (E : α → Bool) (x : α) : ℝ := if E x then 1 else 0
lemma z611 {m : ℕ} (s : Fin m → ℕ)
    (E : (∀ i, ZMod (s i)) → Bool) (r d : ∀ i, ZMod (s i)) :
    |z610 E r - z610 E d| ≤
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
    have hdiff : |z610 E r - z610 E d| ≤ 1 := by
      cases hr : E r <;> cases hd : E d <;> norm_num [z610, hr, hd]
    exact hdiff.trans hsum
theorem z612 {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : ∀ i, ZMod (s i)) :
    |z610 E r - z58 (fun j : Fin m → Fin (2 ^ B) =>
      z610 E (z607 s B (z567 s B r j)))| ≤
        ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  let : Nonempty (Fin (2 ^ B)) := ⟨⟨0, by positivity⟩⟩
  have h := z605
    (fun _j : Fin m → Fin (2 ^ B) => z610 E r)
    (fun j => z610 E (z607 s B (z567 s B r j)))
    (fun j => ∑ i : Fin m,
      if z607 s B (z567 s B r j) i ≠ r i then (1 : ℝ) else 0)
    (fun _ => z611 s E r _)
  rw [z59, z604] at h
  exact h.trans (Finset.sum_le_sum (fun i _ => z609 s r i))
theorem z613 {α : Type*} [Fintype α] [Nonempty α]
    {m B : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (E : (∀ i, ZMod (s i)) → Bool) (r : α → ∀ i, ZMod (s i)) :
    |z58 (fun x => z610 E (r x)) -
      z58 (fun x => z58 (fun j : Fin m → Fin (2 ^ B) =>
        z610 E (z607 s B (z567 s B (r x) j))))| ≤
      ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ) := by
  have h := z605
    (fun x => z610 E (r x))
    (fun x => z58 (fun j : Fin m → Fin (2 ^ B) =>
      z610 E (z607 s B (z567 s B (r x) j))))
    (fun _x : α => ∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ))
    (fun x => z612 s E (r x))
  simpa only [z59] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma z614 {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    z58 (fun x => c * f x) = c * z58 f := by
  unfold z58
  rw [← Finset.mul_sum]
  ring
theorem z615 {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c error : ι → ℝ)
    (h : ∀ i, |z58 (f i) - z58 (g i)| ≤ error i) :
    |z58 (fun x => ∑ i, c i * f i x) -
      z58 (fun y => ∑ i, c i * g i y)| ≤ ∑ i, |c i| * error i := by
  simp_rw [z604, z614]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i * z58 (f i) - c i * z58 (g i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |z58 (f i) - z58 (g i)| := by
      simp_rw [← mul_sub, abs_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
theorem z616 {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (f : ι → α → ℝ) (g : ι → β → ℝ) (c : ι → ℝ) (error : ℝ)
    (h : ∀ i, |z58 (f i) - z58 (g i)| ≤ error) :
    |z58 (fun x => ∑ i, c i * f i x) -
      z58 (fun y => ∑ i, c i * g i y)| ≤ (∑ i, |c i|) * error := by
  simpa only [Finset.sum_mul] using z615 f g c (fun _ => error) h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z617 {n : ℕ} (x : z225 n) : Finset (Fin n) :=
  univ.filter (fun i => x i = true)
def z618 (n M : ℕ) : Finset (Finset (Fin n)) :=
  univ.powerset.filter (fun S => S.card ≤ M)
lemma z619 {n M : ℕ} {S : Finset (Fin n)} :
    S ∈ z618 n M ↔ S.card ≤ M := by
  simp only [z618, mem_filter, mem_powerset, subset_univ, true_and]
lemma z620 (n M : ℕ) :
    (z618 n M).card ≤ (M + 1) * (n + 1) ^ M := by
  have he : z618 n M =
      (range (M + 1)).biUnion (fun r => univ.powersetCard r) := by
    ext S
    simp only [z619, mem_biUnion, mem_range, mem_powersetCard,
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
def z621 {n : ℕ} (S : Finset (Fin n)) : z261 n :=
  .andGate (fun i : Fin n => .literal i (decide (i ∈ S)))
lemma z622 {n : ℕ} (S : Finset (Fin n)) (x : z225 n) :
    (z621 S).eval x = true ↔ z617 x = S := by
  simp only [z621, z261.eval, decide_eq_true_eq]
  constructor
  · intro h
    ext i
    have hi := h i
    by_cases hs : i ∈ S <;> cases hx : x i <;>
      simp_all [z617]
  · intro h i
    have hi : x i = true ↔ i ∈ S := by
      rw [← h]
      simp only [z617, mem_filter, mem_univ, true_and]
    by_cases hs : i ∈ S <;> cases hx : x i <;>
      simp_all [z617]
lemma z623 {n : ℕ} (S : Finset (Fin n)) :
    (z621 S).depth ≤ 1 := by
  simp [z621, z261.depth]
lemma z624 {n : ℕ} (S : Finset (Fin n)) :
    (z621 S).size = 1 + n := by
  simp [z621, z261.size]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z625 {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q)
    (n : ℤ) : Finset (Fin m) :=
  z617 (fun i => decide (((e i).val : ℤ) ∣ n))
lemma z626 {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (z625 Q e n).image (fun i => (e i).val) =
      Q.filter (fun p : ℕ => (p : ℤ) ∣ n) := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨(e i).property, by simpa [z625, z617] using hi⟩
  · intro hp
    obtain ⟨hpQ, hd⟩ := mem_filter.mp hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hpQ⟩
    apply mem_image.mpr
    refine ⟨i, ?_, congrArg Subtype.val hi⟩
    simp only [z625, z617, mem_filter, mem_univ, true_and,
      decide_eq_true_eq]
    simpa only [hi] using hd
lemma z627 {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (z625 Q e n).card = z443 Q n := by
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hh := congrArg Finset.card (z626 Q e n)
  rw [card_image_of_injective _ hi] at hh
  exact hh
lemma z628 {m : ℕ} (Q : Finset ℕ) (e : Fin m ≃ Q) (n : ℤ) :
    (z445 Q n) ^ 2 = (5 : ℝ) ^ (z625 Q e n).card := by
  rw [z452, z444, z627]
lemma z629 {m : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (e : Fin m ≃ Q) (q : ℕ)
    (hq : q ∈ z4 Q) (n : ℤ) :
    (q : ℤ) ∣ n ↔ q.primeFactors ⊆
      (z625 Q e n).image (fun i => (e i).val) := by
  rw [z626, ← z346]
  exact (z344 Q hQ n q hq).symm
end TPC
end OAI
namespace OAI
namespace TPC
lemma z630 (L : ℝ) (n M R : ℕ)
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
def z631 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : z261 m :=
  .andGate (fun r => .andGate (fun i => .literal (index r i) (decide (i ∈ S r))))
lemma z632 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) (x : z225 m) :
    (z631 index S).eval x = true ↔
      ∀ r, z617 (fun i => x (index r i)) = S r := by
  change (decide (∀ r, (z621 (S r)).eval (fun i => x (index r i)) = true) = true) ↔ _
  simp only [decide_eq_true_eq, z622]
lemma z633 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) : (z631 index S).depth ≤ 2 := by
  change 1 + (univ.sup fun r : Fin R => (z621 (S r)).depth) ≤ 2
  have hh : (univ.sup fun r : Fin R => (z621 (S r)).depth) ≤ 1 :=
    Finset.sup_le (fun r _ => z623 (S r))
  omega
lemma z634 {R n m : ℕ} (index : Fin R → Fin n → Fin m)
    (S : Fin R → Finset (Fin n)) :
    (z631 index S).size = 1 + R * (1 + n) := by
  simp [z631, z261.size]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma z635 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))
def z636 {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (r : ∀ j, ZMod (s j)) : z225 n :=
  fun i => test i (r (coord i))
def z637 {n m : ℕ} (s : Fin m → ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n)
    (r : ∀ j, ZMod (s j)) : Bool := c.eval (z636 s coord test r)
noncomputable def z638 {n m : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (B : ℕ) (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n) : z261 (m * B) :=
  z261.z555 (fun i j => finProdFinEquiv (coord i, j))
    (fun i z => test i (ZMod.finEquiv (s (coord i))
      (z538 (NeZero.pos (s (coord i))) z))) c
lemma z639 {m B : ℕ} (z : Fin m → z225 B) (i : Fin m) :
    (fun j => z580 m B z (finProdFinEquiv (i, j))) = z i := by
  funext j
  exact congrArg (fun p : Fin m × Fin B => z p.1 p.2)
    (finProdFinEquiv.symm_apply_apply (i, j))
lemma z640 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n)
    (z : Fin m → z225 B) :
    (z638 s B coord test c).eval (z580 m B z) =
      z637 s coord test c (z607 s B z) := by
  unfold z638
  rw [z261.z556]
  simp only [z639]
  rfl
lemma z641 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n)
    (z : Fin m → z225 B) :
    (z638 s B coord test c).indicator (z580 m B z) =
      z610 (z637 s coord test c) (z607 s B z) := by
  simp only [z261.indicator, z610, z640]
lemma z642 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n) :
    (z638 s B coord test c).depth ≤ c.depth + 2 :=
  z261.z557 _ _ c
lemma z643 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n) :
    (z638 s B coord test c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  z261.z558 _ _ c
lemma z644 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n) (a N : ℕ) :
    z58 (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
      (z638 s B coord test c).indicator (z589 s B a x)) =
    z58 (fun x : Fin N => z58 (fun j : Fin m → Fin (2 ^ B) =>
      z610 (z637 s coord test c)
        (z607 s B (z567 s B (fun i => (a + x.val : ZMod (s i))) j)))) := by
  change z58 (fun x : Fin N × (Fin m → Fin (2 ^ B)) =>
    (z638 s B coord test c).indicator
      (z580 m B (z567 s B (fun i => (a + x.1.val : ZMod (s i))) x.2))) = _
  simp_rw [z641]
  exact z61 (fun (x : Fin N) (j : Fin m → Fin (2 ^ B)) =>
    z610 (z637 s coord test c)
      (z607 s B (z567 s B (fun i => (a + x.val : ZMod (s i))) j)))
lemma z645 {n m B : ℕ} (s : Fin m → ℕ)
    [∀ i, NeZero (s i)] (coord : Fin n → Fin m)
    (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n) :
    z226 (z638 s B coord test c).indicator =
    z58 (fun r : ∀ i, ZMod (s i) =>
      z58 (fun j : Fin m → Fin (2 ^ B) =>
        z610 (z637 s coord test c)
          (z607 s B (z567 s B r j)))) := by
  calc
    _ = z58 (fun z : Fin m → z225 B =>
        (z638 s B coord test c).indicator (z580 m B z)) :=
      (z60 (z580 m B)
        (z638 s B coord test c).indicator).symm
    _ = z58 (fun r : ∀ i, ZMod (s i) =>
        z58 (fun j : Fin m → Fin (2 ^ B) =>
          (z638 s B coord test c).indicator
            (z580 m B (z567 s B r j)))) :=
      (z579 s B _).symm
    _ = _ := by simp_rw [z641]
theorem z263.z646 (hBraverman : z263) :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (m B : ℕ), 0 < m * B →
      ∀ (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      Pairwise (fun i j => (s i).Coprime (s j)) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n), c.depth ≤ 20 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log
          (((z638 s B coord test c).size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∀ (a N : ℕ), 0 < N → ∀ M A : ℝ, 1 ≤ M → (∀ i, (s i : ℝ) ≤ M) →
          (M ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * ((m * B : ℕ) : ℝ) ^ t ≤ A →
          |z58 (fun x : Fin N =>
              z610 (z637 s coord test c)
                (fun i => (a + x.val : ZMod (s i)))) -
            z58 (z610 (z637 s coord test c))| ≤
              2 * (∑ i : Fin m, (s i : ℝ) / (2 ^ B : ℕ)) + 3 * A / 2 + ε := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBraverman.z602
  refine ⟨K, C, hK, hC, ?_⟩
  intro m B hn s _hpos hcop n coord test c hc ε hε hεmax t ht a N hN M A hM hs hA
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hdepth : (z638 s B coord test c).depth ≤ 22 :=
    (z642 (B := B) s coord test c).trans (by omega)
  have hmiddle := hcompare m B hn s hcop (z638 s B coord test c)
    hdepth ε hε hεmax t ht a N hN M A hM hs hA
  rw [z644, z645] at hmiddle
  have hleft := z613 (B := B) s (z637 s coord test c)
    (fun x : Fin N => fun i => (a + x.val : ZMod (s i)))
  have hright := z613 (B := B) s (z637 s coord test c)
    (fun r : ∀ i, ZMod (s i) => r)
  let I := z58 (fun x : Fin N =>
    z610 (z637 s coord test c) (fun i => (a + x.val : ZMod (s i))))
  let J := z58 (fun x : Fin N => z58 (fun j : Fin m → Fin (2 ^ B) =>
    z610 (z637 s coord test c)
      (z607 s B (z567 s B (fun i => (a + x.val : ZMod (s i))) j))))
  let U := z58 (fun r : ∀ i, ZMod (s i) =>
    z58 (fun j : Fin m → Fin (2 ^ B) =>
      z610 (z637 s coord test c)
        (z607 s B (z567 s B r j))))
  let V := z58 (z610 (z637 s coord test c))
  change |I - J| ≤ _ at hleft
  change |J - U| ≤ _ at hmiddle
  change |V - U| ≤ _ at hright
  change |I - V| ≤ _
  have htriangle : |I - V| ≤ |I - J| + |J - U| + |U - V| := by
    calc
      _ = |(I - J) + (J - U) + (U - V)| := by congr 1; ring
      _ ≤ _ := z635 (I - J) (J - U) (U - V)
  rw [abs_sub_comm] at hright
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter Finset
lemma z647 (p q : ℕ) (hpq : p < q) (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, c * L ^ p ≤ L ^ q := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop c] with L hL hc
  calc
    c * L ^ p ≤ L * L ^ p := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) _)
    _ = L ^ (p + 1) := by rw [pow_succ]; ring
    _ ≤ L ^ q := pow_le_pow_right₀ hL hpq
lemma z648 {L : ℝ} (hL : 1 ≤ L) (k : ℕ) :
    L ^ k ≤ (⌈L ^ k⌉₊ : ℝ) ∧ (⌈L ^ k⌉₊ : ℝ) ≤ 2 * L ^ k := by
  have hp : 1 ≤ L ^ k := one_le_pow₀ hL
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ k)).le.trans (by linarith)⟩
lemma z649 :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ →
      ∀ S : ℝ, S ≤ Real.exp (L ^ 6) →
      (1 + (2 : ℝ) ^ B * (1 + B)) * S ≤ Real.exp (L ^ 17) := by
  filter_upwards [eventually_ge_atTop 1,
    z647 15 17 (by norm_num) 7] with L hL hpow B hB S hS
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hBbound : (B : ℝ) ≤ 2 * L ^ 15 := by simpa only [hB] using (z648 hL 15).2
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
lemma z650 :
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
  have hB' : (B : ℝ) ≤ 2 * L ^ 15 := by simpa only [hB] using (z648 hL 15).2
  calc
    ((m * B : ℕ) : ℝ) = (m : ℝ) * (B : ℝ) := by push_cast; rfl
    _ ≤ (2 * Real.exp L) * (2 * L ^ 15) := mul_le_mul hm' hB' (by positivity) (by positivity)
    _ = Real.exp L * (4 * L ^ 15) := by ring
    _ ≤ Real.exp L * Real.exp L := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
lemma z651 (K C : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ S : ℝ, 1 ≤ S → S ≤ Real.exp (L ^ 17) →
      (K : ℝ) * (Real.log (S / Real.exp (-(L ^ 11)))) ^ C ≤
        (⌈L ^ (17 * C + 1)⌉₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    z647 (17 * C) (17 * C + 1) (by omega) ((K : ℝ) * 2 ^ C)]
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
lemma z652 (T A : ℕ) (hT : 10 ≤ T) (hA : T + 1 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ t n N : ℕ, t = ⌈L ^ T⌉₊ →
      (n : ℝ) ≤ Real.exp (2 * L) → Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      ((Real.exp L) ^ t / (N : ℝ)) * ((t + 1 : ℕ) : ℝ) * (n : ℝ) ^ t ≤
        Real.exp (-(L ^ 11)) := by
  filter_upwards [eventually_ge_atTop 1,
    z647 (T + 1) A hA 20] with L hL hpower t n N ht hn hN
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have htbound : (t : ℝ) ≤ 2 * L ^ T := by simpa only [ht] using (z648 hL T).2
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
lemma z653 :
    ∀ᶠ L : ℝ in atTop, ∀ B : ℕ, B = ⌈L ^ 15⌉₊ → ∀ D : ℝ,
      D ≤ Real.exp (3 * L) →
      2 * D / (2 : ℝ) ^ B + 3 * Real.exp (-(L ^ 11)) / 2 +
        Real.exp (-(L ^ 11)) ≤ Real.exp (-(L ^ 10)) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 4,
    z647 11 15 (by norm_num) (6 / Real.log (2 : ℝ))]
    with L hL4 hpower B hB D hD
  have hL : 1 ≤ L := by linarith
  have hLp : 0 ≤ L := le_trans zero_le_one hL
  have hBbound : L ^ 15 ≤ (B : ℝ) := by simpa only [hB] using (z648 hL 15).1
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
lemma z654 (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 5) * Real.exp (-(L ^ 10)) ≤ Real.exp (-(L ^ 9)) := by
  filter_upwards [eventually_ge_atTop 1,
    z647 9 10 (by norm_num) (C + 1)] with L hL hpower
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
theorem z263.z655 (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (c : z261 n),
      c.depth ≤ 20 → (c.size : ℝ) ≤ Real.exp (L ^ 6) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |z58 (fun x : Fin N =>
          z610 (z637 s coord test c)
            (fun i => (a + x.val : ZMod (s i)))) -
        z58 (z610 (z637 s coord test c))| ≤
          Real.exp (-(L ^ 10)) := by
  obtain ⟨K, C, hK, hC, hcompare⟩ := hBr.z646
  let T := 17 * C + 1
  let A := T + 1002
  refine ⟨A, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), z649,
    z650, z651 K C,
    z652 T A (by omega) (by omega),
    z653] with L hL hsize hbits hbr hfourier herr
  intro m s _ hm hmexp hcop hs n coord test c hc hcsize a N hN
  let B := ⌈L ^ 15⌉₊
  let t := ⌈L ^ T⌉₊
  have hLone : 1 ≤ L := by linarith
  have hLp : 0 ≤ L := by linarith
  have hBone : 0 < B := by
    have hBbound := (z648 hLone 15).1
    have hone : (1 : ℝ) ≤ L ^ 15 := one_le_pow₀ hLone
    have hBp : (0 : ℝ) < B := by dsimp only [B]; linarith
    exact_mod_cast hBp
  have hBsize0 : ((z638 s B coord test c).size : ℝ) ≤
      (1 + (2 : ℝ) ^ B * (1 + B)) * c.size := by
    exact_mod_cast z643 (B := B) s coord test c
  have hBsize : ((z638 s B coord test c).size : ℝ) ≤ Real.exp (L ^ 17) :=
    hBsize0.trans (hsize B rfl c.size hcsize)
  have hBsizeone : (1 : ℝ) ≤ (z638 s B coord test c).size := by
    exact_mod_cast (z638 s B coord test c).size_pos
  have ht := hbr (z638 s B coord test c).size hBsizeone hBsize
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
theorem z263.z656
    (hBr : z263) (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (ι : Type) [Fintype ι] (n : ℕ) (coord : Fin n → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool)
        (c : ι → z261 n) (coeff : ι → ℝ),
      (∀ i, (c i).depth ≤ 20) → (∀ i, ((c i).size : ℝ) ≤ Real.exp (L ^ 6)) →
      (∑ i, |coeff i|) ≤ Real.exp (C * L ^ 5) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |z58 (fun x : Fin N => ∑ i, coeff i *
          z610 (z637 s coord test (c i))
            (fun j => (a + x.val : ZMod (s j)))) -
        z58 (fun r => ∑ i, coeff i *
          z610 (z637 s coord test (c i)) r)| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hevent⟩ := hBr.z655
  refine ⟨A, hA, ?_⟩
  filter_upwards [hevent, z654 C hC] with L hevent herror
  intro m s _ hm hmexp hcop hs ι _ n coord test c coeff hc hsize hcoeff a N hN
  have hb := z616
    (fun i (x : Fin N) => z610 (z637 s coord test (c i))
      (fun j => (a + x.val : ZMod (s j))))
    (fun i r => z610 (z637 s coord test (c i)) r)
    coeff (Real.exp (-(L ^ 10)))
    (fun i => hevent m s hm hmexp hcop hs n coord test (c i) (hc i) (hsize i) a N hN)
  exact hb.trans ((mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le).trans herror)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem z657 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (F : (∀ i, ZMod (p i)) → ℝ) :
    (FiniteLaw.z38 (fun i => z315 B (p i) (hp i) (hpB i))).average
      (fun x => F (fun i => (x i).val)) = z58 F := by
  let μ := FiniteLaw.z38 (fun i => z315 B (p i) (hp i) (hpB i))
  rw [μ.z103 (fun x i => ((x i).val : ZMod (p i))) F]
  have hprob (y : ∀ i, ZMod (p i)) :
      μ.z30 (fun x => (fun i => ((x i).val : ZMod (p i))) = y) =
        ∏ i, (p i : ℝ)⁻¹ := by
    have he : (fun x : ι → Fin B => (fun i => ((x i).val : ZMod (p i))) = y) =
        (fun x => ∀ i, ((x i).val : ZMod (p i)) = y i) := by
      funext x
      exact propext funext_iff
    rw [he]
    dsimp only [μ]
    rw [FiniteLaw.z100
      (fun i => z315 B (p i) (hp i) (hpB i))
      (fun i (x : Fin B) => (x.val : ZMod (p i)) = y i)]
    apply prod_congr rfl
    intro i _
    exact z318 B (p i) (hp i) (hpB i) (y i)
  simp only [hprob, z58, Fintype.card_pi, ZMod.card, Nat.cast_prod,
    div_eq_mul_inv, ← prod_inv_distrib, ← mul_sum]
  ring
local instance z658 {h J M : ℕ} (data : z403 h J M)
    (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma z659 (Q : Finset ℕ) : 1 ≤ z177 Q := by
  calc
    1 = ∏ _p : Q, (1 : ℝ) := by simp
    _ ≤ z177 Q := by
      apply Finset.prod_le_prod
      · intro p _
        exact zero_le_one
      · intro p _
        exact le_add_of_nonneg_right (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC.z261
open Finset
def relabel {n m : ℕ} (f : Fin n → Fin m) (c : z261 n) : z261 m :=
  z540 (fun i b => .literal (f i) b) c
lemma z660 {n m : ℕ} (f : Fin n → Fin m) (c : z261 n) (x : z225 m) :
    (relabel f c).eval x = c.eval (fun i => x (f i)) :=
  z541 _ (fun x i => x (f i)) (fun _ _ _ => rfl) c x
lemma z661 {n m : ℕ} (f : Fin n → Fin m) (c : z261 n) :
    (relabel f c).depth ≤ c.depth := by
  simpa only [relabel, Nat.add_zero] using z542 (fun i b => literal (f i) b)
    (d := 0) (fun _ _ => Nat.le_refl 0) c
lemma z662 {n m : ℕ} (f : Fin n → Fin m) (c : z261 n) :
    (relabel f c).size ≤ c.size := by
  simpa only [relabel, Nat.one_mul] using z543 (fun i b => literal (f i) b)
    (K := 1) (by omega) (fun _ _ => Nat.le_refl 1) c
noncomputable def z663 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → z261 n) : z261 n :=
  .andGate (fun i : Fin (Fintype.card ι) => c ((Fintype.equivFin ι).symm i))
lemma z664 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → z261 n) (x : z225 n) :
    (z663 c).eval x = true ↔ ∀ i, (c i).eval x = true := by
  simp only [z663, eval, decide_eq_true_eq]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h ((Fintype.equivFin ι) i)
  · intro h i
    exact h _
lemma z665 {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → z261 n) (hc : ∀ i, (c i).depth ≤ d) :
    (z663 c).depth ≤ d + 1 := by
  simp only [z663, depth]
  have hh : (univ.sup fun i : Fin (Fintype.card ι) =>
      (c ((Fintype.equivFin ι).symm i)).depth) ≤ d :=
    Finset.sup_le (fun i _ => hc _)
  omega
lemma z666 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → z261 n) : (z663 c).size = 1 + ∑ i, (c i).size := by
  simp only [z663, size]
  congr 1
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => (c i).size)
end TPC.z261
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z667 (P : Finset ℕ) : Fin (Fintype.card P) → ℕ :=
  fun i => ((Fintype.equivFin P).symm i).val
noncomputable def z668 (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) : Fin n → Fin (Fintype.card P) :=
  fun i => (Fintype.equivFin P) (literal i).1
noncomputable def z669 (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n)
    (z : ZMod (z667 P (z668 P literal i))) : Bool :=
  decide (z = -((literal i).2 : ZMod (z667 P (z668 P literal i))))
lemma z670 (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (i : Fin n) :
    z667 P (z668 P literal i) = (literal i).1.val := by
  simp [z667, z668]
lemma z671 (P : Finset ℕ) {n : ℕ}
    (literal : Fin n → P × ℤ) (a : ℤ) (i : Fin n) :
    z636 (z667 P) (z668 P literal)
      (z669 P literal) (fun j => (a : ZMod (z667 P j))) i =
      decide (((literal i).1.val : ℤ) ∣ a + (literal i).2) := by
  change decide ((a : ZMod (z667 P (z668 P literal i))) =
    -((literal i).2 : ZMod (z667 P (z668 P literal i)))) = _
  apply Bool.decide_congr
  exact (z268
    (a : ZMod (z667 P (z668 P literal i)))
    a (literal i).2 rfl).symm.trans (by rw [z670])
lemma z672 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i : Fin (Fintype.card P)) : (z667 P i).Prime :=
  hP _ ((Fintype.equivFin P).symm i).property
lemma z673 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Pairwise (fun i j => (z667 P i).Coprime (z667 P j)) := by
  intro i j hij
  apply (Nat.coprime_primes (z672 P hP i)
    (z672 P hP j)).mpr
  intro he
  apply hij
  apply (Fintype.equivFin P).symm.injective
  exact Subtype.ext he
lemma z674 (P : Finset ℕ) (B : ℝ)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ B) (i : Fin (Fintype.card P)) :
    (z667 P i : ℝ) ≤ B := hP _ ((Fintype.equivFin P).symm i).property
lemma z675 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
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
noncomputable def z676 {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : z225 t) (c : z261 m) :
    z261 m :=
  z261.z663 (fun i : Fin 3 =>
    ![z631 qindex S, z261.z544 pindex bits, c] i)
lemma z677 {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : z225 t) (c : z261 m)
    (x : z225 m) :
    (z676 qindex pindex S bits c).eval x = true ↔
      (∀ r, z617 (fun i => x (qindex r i)) = S r) ∧
      (fun i => x (pindex i)) = bits ∧ c.eval x = true := by
  simp only [z676, z261.z664, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    z632, z261.z547]
  simp
lemma z678 {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : z225 t) (c : z261 m)
    (hc : c.depth ≤ 19) :
    (z676 qindex pindex S bits c).depth ≤ 20 := by
  apply z261.z665 (d := 19)
  intro i
  fin_cases i
  · exact (z633 qindex S).trans (by norm_num)
  · simp [z261.z551]
  · exact hc
lemma z679 {R n t m : ℕ}
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : z225 t) (c : z261 m) :
    (z676 qindex pindex S bits c).size =
      3 + R * (1 + n) + t + c.size := by
  simp [z676, z261.z666, Fin.sum_univ_succ,
    z634, z261.z552]
  omega
theorem z680 {R n t m : ℕ} (M : ℕ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (f : (Fin R → Finset (Fin n)) → z225 t → ℝ)
    (c : z261 m) (x : z225 m) :
    (if (∀ r, (z617 (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
      then f (fun r => z617 (fun i => x (qindex r i))) (fun i => x (pindex i))
      else 0) =
    ∑ b : (Fin R → z618 n M) × z225 t,
      f (fun r => (b.1 r).val) b.2 *
        (z676 qindex pindex (fun r => (b.1 r).val) b.2 c).indicator x := by
  by_cases hx : (∀ r, (z617 (fun i => x (qindex r i))).card ≤ M) ∧ c.eval x = true
  · let b₀ : (Fin R → z618 n M) × z225 t :=
      (fun r => ⟨z617 (fun i => x (qindex r i)), z619.mpr (hx.1 r)⟩,
        fun i => x (pindex i))
    rw [if_pos hx, sum_eq_single b₀]
    · have he := (z677 qindex pindex
        (fun r => (b₀.1 r).val) b₀.2 c x).mpr ⟨fun _ => rfl, rfl, hx.2⟩
      simp only [z261.indicator, he, ite_true, mul_one]
      rfl
    · intro b _ hb
      have he : (z676 qindex pindex
          (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
        intro he
        obtain ⟨hS, hp, _⟩ := (z677 qindex pindex _ _ c x).mp he
        apply hb
        apply Prod.ext
        · funext r
          exact Subtype.ext (hS r).symm
        · exact hp.symm
      simp [z261.indicator, he]
    · simp
  · rw [if_neg hx]
    symm
    apply sum_eq_zero
    intro b _
    have he : (z676 qindex pindex
        (fun r => (b.1 r).val) b.2 c).eval x ≠ true := by
      intro he
      obtain ⟨hS, _, hc⟩ := (z677 qindex pindex _ _ c x).mp he
      apply hx
      refine ⟨?_, hc⟩
      intro r
      rw [hS r]
      exact z619.mp (b.1 r).property
    simp [z261.indicator, he]
lemma z681 {R n t M : ℕ}
    (f : (Fin R → Finset (Fin n)) → z225 t → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ b : (Fin R → z618 n M) × z225 t,
      |f (fun r => (b.1 r).val) b.2| ≤ C) :
    (∑ b : (Fin R → z618 n M) × z225 t,
      |f (fun r => (b.1 r).val) b.2|) ≤
        (((M + 1) * (n + 1) ^ M : ℕ) : ℝ) ^ R * (2 : ℝ) ^ t * C := by
  calc
    _ ≤ ∑ _b : (Fin R → z618 n M) × z225 t, C :=
      sum_le_sum (fun b _ => hf b)
    _ = ((z618 n M).card : ℝ) ^ R * (2 : ℝ) ^ t * C := by
      simp [z225, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast z620 n M) R)
        (by positivity)) hC
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z682 {m : ℕ} (Qp Q : Finset ℕ) (e : Fin m ≃ Qp)
    (eligible : ℕ → Prop) (S : Finset (Fin m)) : ℝ :=
  (∑ q ∈ Q, if eligible q ∧ q.primeFactors ⊆ S.image (fun i => (e i).val)
    then z446 q else 0) / (5 : ℝ) ^ S.card
lemma z683 {m : ℕ} (Qp Q : Finset ℕ)
    (hQp : ∀ p ∈ Qp, p.Prime) (hQ : Q ⊆ z4 Qp)
    (e : Fin m ≃ Qp) (eligible : ℕ → Prop) (n : ℤ) :
    z380 Q z446 eligible (z445 Qp) n =
      z682 Qp Q e eligible (z625 Qp e n) := by
  unfold z380 z682
  rw [z628 Qp e n]
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [z629 Qp hQp e q (hQ hq) n]
end TPC
end OAI
namespace OAI
namespace TPC
lemma z684 {R n t M : ℕ} (L : ℝ)
    (f : (Fin R → Finset (Fin n)) → z225 t → ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2)
    (hf : ∀ b : (Fin R → z618 n M) × z225 t,
      |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) :
    (∑ b : (Fin R → z618 n M) × z225 t,
      |f (fun r => (b.1 r).val) b.2|) ≤ Real.exp (L ^ 5) := by
  have hLp : 0 ≤ L := by linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ht' : (2 : ℝ) ^ t ≤ Real.exp (L ^ 2) := by
    calc
      _ ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) htwo t
      _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr ht
  apply (z681 f (Real.exp (L ^ 4)) (Real.exp_pos _).le hf).trans
  calc
    _ ≤ Real.exp (L ^ 4) * Real.exp (L ^ 2) * Real.exp (L ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (z630 L n M R hL hn hM hR) ht'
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
lemma z685 {R n t m : ℕ} (L : ℝ)
    (qindex : Fin R → Fin n → Fin m) (pindex : Fin t → Fin m)
    (S : Fin R → Finset (Fin n)) (bits : z225 t) (c : z261 m)
    (hL : 8 ≤ L) (hn : (n : ℝ) ≤ Real.exp L) (hR : (R : ℝ) ≤ 4 * L)
    (ht : (t : ℝ) ≤ L ^ 2) (hc : (c.size : ℝ) ≤ Real.exp (L ^ 3)) :
    ((z676 qindex pindex S bits c).size : ℝ) ≤ Real.exp (L ^ 6) := by
  rw [z679]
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
theorem z263.z686
    (hBr : z263) :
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
        (f : (Fin R → Finset (Fin n)) → z225 t → ℝ) (c : z261 Ninput),
      (∀ b : (Fin R → z618 n M) × z225 t,
        |f (fun r => (b.1 r).val) b.2| ≤ Real.exp (L ^ 4)) →
      c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := z636 s coord test z
        if (∀ r, (z617 (fun i => bits (qindex r i))).card ≤ M) ∧ c.eval bits = true
        then f (fun r => z617 (fun i => bits (qindex r i))) (fun i => bits (pindex i))
        else 0
      |z58 (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        z58 F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hscalar⟩ := hBr.z656 1 (by norm_num)
  refine ⟨A, hA, ?_⟩
  filter_upwards [hscalar, eventually_ge_atTop (4800 : ℝ)] with L hscalar hL
  intro m s _ hm hmexp hcop hs R n t Ninput M hn hM hR ht coord test qindex pindex f c hf hc hsize a N hN
  let circuits := fun b : (Fin R → z618 n M) × z225 t =>
    z676 qindex pindex (fun r => (b.1 r).val) b.2 c
  let coeff := fun b : (Fin R → z618 n M) × z225 t =>
    f (fun r => (b.1 r).val) b.2
  have hb := hscalar m s hm hmexp hcop hs _ Ninput coord test circuits coeff
    (fun b => z678 qindex pindex _ _ c hc)
    (fun b => z685 L qindex pindex _ _ c (by linarith) hn hR ht hsize)
    (by simpa only [one_mul] using z684 L f hL hn hM hR ht hf)
    a N hN
  have hexpand (z : ∀ j, ZMod (s j)) :
      (if (∀ r, (z617 (fun i => z636 s coord test z (qindex r i))).card ≤ M) ∧
          c.eval (z636 s coord test z) = true
        then f (fun r => z617 (fun i => z636 s coord test z (qindex r i)))
          (fun i => z636 s coord test z (pindex i)) else 0) =
      ∑ b : (Fin R → z618 n M) × z225 t, coeff b *
        z610 (z637 s coord test (circuits b)) z :=
    z680 M qindex pindex f c (z636 s coord test z)
  dsimp only
  simpa only [← hexpand] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
local instance z687 {h J M : ℕ} (data : z403 h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (z667 (data.P ∪ data.Q) i) :=
  ⟨(z672 _ (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
lemma z403.z688 {h J M B : ℕ}
    (data : z403 h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (F : (∀ i, ZMod (z667 (data.P ∪ data.Q) i)) → ℝ) :
    (data.z404 B hB).average
      (fun x => F (fun i => (x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val)) =
      z58 F := by
  unfold z403.z404
  rw [FiniteLaw.z495 (Fintype.equivFin ↥(data.P ∪ data.Q)).symm]
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  exact z657 B (z667 (data.P ∪ data.Q))
    (fun i => (data.prime _).pos) (fun i => hB _ ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i).property) F
lemma z403.z689 {h J M B : ℕ}
    (data : z403 h J M) (x : ↥(data.P ∪ data.Q) → Fin B) :
    (fun i => (data.z435 x : ZMod (z667 (data.P ∪ data.Q) i))) =
      (fun i => ((x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val :
        ZMod (z667 (data.P ∪ data.Q) i))) := by
  funext i
  exact data.z436 x ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z690 (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) : Fin B :=
  ⟨((x.val : ZMod p) + (c : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩
lemma z691 (B p : ℕ) [NeZero p] (hpB : p ≤ B)
    (c : ℤ) (x : Fin B) :
    ((z690 B p hpB c x).val : ZMod p) = (x.val : ZMod p) + (c : ZMod p) := by
  exact ZMod.natCast_zmod_val _
theorem z692 (B p : ℕ) [NeZero p] (hp : 0 < p) (hpB : p ≤ B)
    (c : ℤ) (y : Fin B) :
    (z315 B p hp hpB).z30
      (fun x => z690 B p hpB c x = y) =
      (z315 B p hp hpB).weight y := by
  by_cases hy : y.val < p
  · have he (x : Fin B) : z690 B p hpB c x = y ↔
        (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p) := by
      rw [eq_sub_iff_add_eq]
      constructor
      · intro hxy
        rw [← z691 B p hpB c x, hxy]
      · intro hxy
        apply Fin.ext
        have hv := congrArg ZMod.val hxy
        simpa only [z690, ZMod.val_natCast_of_lt hy] using hv
    have heq : (fun x => z690 B p hpB c x = y) =
        (fun x : Fin B => (x.val : ZMod p) = (y.val : ZMod p) - (c : ZMod p)) :=
      funext (fun x => propext (he x))
    rw [heq, z318, z316 B p hp hpB y hy]
  · have hn (x : Fin B) : z690 B p hpB c x ≠ y := by
      intro hxy
      have hx : (z690 B p hpB c x).val < p := ZMod.val_lt _
      exact hy (hxy ▸ hx)
    simp [FiniteLaw.z30, FiniteLaw.average, hn, z315, hy]
theorem z693 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) [∀ i, NeZero (p i)]
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B) (c : ℤ)
    (f : (ι → Fin B) → ℝ) :
    (FiniteLaw.z38 (fun i => z315 B (p i) (hp i) (hpB i))).average
      (fun x => f (fun i => z690 B (p i) (hpB i) c (x i))) =
    (FiniteLaw.z38 (fun i => z315 B (p i) (hp i) (hpB i))).average f := by
  exact FiniteLaw.z104 _ _ _
    (fun i y => z692 B (p i) (hp i) (hpB i) c y) f
theorem z403.z694 {h J M B : ℕ}
    (data : z403 h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : ℤ → ℝ)
    (hf : ∀ n m, (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
      f n = f m) (c : ℤ) :
    (data.z404 B hB).average (fun x => f (data.z435 x + c)) =
      (data.z404 B hB).average (fun x => f (data.z435 x)) := by
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  let translate (x : ↥(data.P ∪ data.Q) → Fin B) (p : ↥(data.P ∪ data.Q)) :=
    z690 B p.val (hB _ p.property) c (x p)
  calc
    _ = (data.z404 B hB).average (fun x => f (data.z435 (translate x))) := by
      apply congrArg (data.z404 B hB).average
      funext x
      apply hf
      intro p
      rw [Int.cast_add, data.z436, data.z436]
      exact (z691 B p.val (hB _ p.property) c (x p)).symm
    _ = _ := z693 B (fun p : ↥(data.P ∪ data.Q) => p.val)
      (fun p => (data.prime p).pos) (fun p => hB _ p.property) c
      (fun x => f (data.z435 x))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def z695 {R T n : ℕ} {P Q : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : z431 n R) (e : z401 R T P Q)
    (main : List z272) (p : ι → ℕ) (B h s J : ℕ)
    (supply : ℕ → ℕ → Prop) (x : ι → Fin B) : Prop :=
  e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
      h s J supply ∧ d.Realizes e main ∧ z432 p S h B main x ∧
    ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
      ∀ j, z427 p h
        ((e.decode.drop (d.1.2.1 j).val).take (d.1.2.2 j).val)
        (z278 h (main.take (d.2 j).val)) B y
lemma z695.congr {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : z431 n R)
    (e : z401 R T P Q) (main : List z272) (p : ι → ℕ)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop) (x z : ι → Fin B)
    (hxz : ∀ i, i ∉ S → x i = z i) :
    z695 S d e main p B h s J supply x ↔
      z695 S d e main p B h s J supply z := by
  constructor
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (z433 p S h B main x z hxz).mp hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi)
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (z433 p S h B main x z hxz).mpr hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi).symm
end TPC
end OAI
namespace OAI
namespace TPC
lemma z696 (W L : ℝ) (hW : 1 ≤ W) (hL : 1 ≤ L) :
    ((z366 W L + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ 101 * Real.log L ∧
      (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hcount := z418 W L (by linarith) hL
  have hprod : (z366 W L : ℝ) ≤ z366 W L * (6 * W) := by
    have hb := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ z366 W L by positivity)
    nlinarith
  have hj : (z366 W L : ℝ) ≤ Real.log L := by
    nlinarith
  have hm : (⌊100 * Real.log L⌋₊ : ℝ) ≤ 100 * Real.log L := Nat.floor_le (by positivity)
  refine ⟨?_, hm⟩
  push_cast
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z697 (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    z403 h (z366 W L) ⌊100 * Real.log L⌋₊ :=
  z410 h (z366 W L) ⌊100 * Real.log L⌋₊ E
    (L ^ (199 / 200 : ℝ)) W L eligible
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW) hE
lemma z698 (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) :
    ∀ p ∈ (z697 h E W L eligible hL hW hE).P ∪
      (z697 h E W L eligible hL hW hE).Q, p ≤ ⌊Real.exp L⌋₊ :=
  fun _ hp => z415 h _ _ E _ W L eligible _ _ hE
    (z367 W L (zero_lt_one.trans_le hW) hL) hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z699 {J : ℕ} (P : Fin J → Finset ℕ)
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
    apply z386 hprime hdisjoint
    have he := congrArg Fin.val hab
    have ha := hp a
    have hb := hp b
    change (∏ j, (a j).val) - 1 = (∏ j, (b j).val) - 1 at he
    change (∏ j, (a j).val) = (∏ j, (b j).val)
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z700 (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L)
    (q : ℕ) (hq : q ∈ z398 (z140 E L) ⌊100 * Real.log L⌋₊) :
    (q : ℝ) ≤ Real.exp (100 * L ^ 2) := by
  have hr := (mem_filter.mp hq).1
  have hsq := z397 (z140 E L)
    (fun _ hp => z165 hp) hr
  have hpool := z7 (z140 E L)
    (fun _ hp => z165 hp) hr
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
        (fun p hp => z414 E L (hpool hp))
    _ = Real.exp ((q.primeFactors.card : ℝ) * L) := by
      rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
lemma z701 (E : Finset ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ((z398 (z140 E L) ⌊100 * Real.log L⌋₊).card : ℝ) ≤
      Real.exp (100 * L ^ 2) := by
  let Q := z398 (z140 E L) ⌊100 * Real.log L⌋₊
  let N := ⌊Real.exp (100 * L ^ 2)⌋₊
  have hp (q : Q) : 0 < q.val := z6 (z140 E L)
    (fun _ hp => z165 hp) (mem_filter.mp q.property).1
  have hq (q : Q) : q.val ≤ N :=
    (Nat.le_floor_iff (Real.exp_pos _).le).mpr (z700 E L hL _ q.property)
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
end TPC
end OAI
namespace OAI
namespace TPC
def z703 (h l b d : ℕ) (n m : ℤ) : Prop :=
  ∃ q : ℕ,
    (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
    (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z704 {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) : ℂ :=
  if gate (∏ j, (e.1 j).val) n m ∧ keep n ∧ keep m then
    z529 Q u (eligible (∏ j, (e.1 j).val)) (z445 Qp)
      (z379 (∏ j, (e.1 j).val).primeFactors) L K (extra (∏ j, (e.1 j).val))
      (fun z => (z443 (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        z456 Qp L z) h (∏ j, (e.1 j).val) e.2.val n m
  else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z705 {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) : ℂ :=
  z9 (fun n => ∑ e : ((j : Fin J) → P j) × Q,
    z704 P Q Qp u eligible L K W extra h gate keep e n
      ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) N / (N : ℂ)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z706 {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ keep n ∧ keep m then
    z529 Q u (eligible d) (z445 Qp)
      (z379 d.primeFactors) L K (extra d)
      (fun z => (z443 (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
        z456 Qp L z) h d q n m
  else 0
lemma z707 {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) :
    z704 P Q Qp u eligible L K W extra h gate keep e n m =
      z706 P Q Qp u eligible L K W extra h gate keep
        (∏ j, (e.1 j).val) e.2.val n m := rfl
lemma z708 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (n : ℤ) :
    (∑ e : ((j : Fin J) → P j) × Q,
      z704 P Q Qp u eligible L K W extra h gate keep e n
        (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) =
      ∑ d ∈ z387 P, ∑ q ∈ Q,
        z706 P Q Qp u eligible L K W extra h gate keep d q n
          (n + (h * q * d : ℕ)) := by
  rw [Fintype.sum_prod_type, z387, sum_image]
  · apply sum_congr rfl
    intro d _
    simp only [z707]
    exact sum_coe_sort Q (fun q => z706 P Q Qp u eligible
      L K W extra h gate keep (∏ j, (d j).val) q n
      (n + (h * q * ∏ j, (d j).val : ℕ)))
  · intro d _ e _ hde
    exact z386 hprime hdisjoint hde
theorem z709 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) :
    z705 P Q Qp u eligible L K W extra h gate keep N =
      z9 (fun n => ∑ d ∈ z387 P, ∑ q ∈ Q,
        z706 P Q Qp u eligible L K W extra h gate keep d q n
          ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ) := by
  unfold z705
  simp_rw [z708 P hprime hdisjoint]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
namespace z403
variable {h J M B : ℕ} (data : z403 h J M)
lemma z710
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (D : Finset ℕ)
    (hD : D ⊆ z4 data.Q) (site : ℤ)
    (η c : ℝ) (bins : Finset ℤ) :
    (data.z404 B hB).average (fun x =>
      (z445 data.Q (data.z435 x + site)) ^ 2 *
        ∑ j ∈ bins, (z380 D z446 (z461 η c j)
          (z445 data.Q) (data.z435 x + site)) ^ 2) =
    (data.z500 B hB).average (fun x =>
      (z445 data.Q (data.z503 x + site)) ^ 2 *
        ∑ j ∈ bins, (z380 D z446 (z461 η c j)
          (z445 data.Q) (data.z503 x + site)) ^ 2) := by
  apply data.z505 hB site (fun n =>
    (z445 data.Q n) ^ 2 * ∑ j ∈ bins,
      (z380 D z446 (z461 η c j)
        (z445 data.Q) n) ^ 2)
  intro n m hnm
  rw [z455 data.Q n m hnm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [z465 data.Q data.primeQ D hD _ n m hnm]
lemma z711
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (L : ℝ) :
    (data.z404 B hB).average (fun x =>
      (z445 data.Q (data.z435 x + site)) ^ 2 *
        if ¬z456 data.Q L (data.z435 x + site) then 1 else 0) =
    (data.z500 B hB).average (fun x =>
      (z445 data.Q (data.z503 x + site)) ^ 2 *
        if ¬z456 data.Q L (data.z503 x + site) then 1 else 0) := by
  apply data.z505 hB site (fun n =>
    (z445 data.Q n) ^ 2 *
      if ¬z456 data.Q L n then 1 else 0)
  intro n m hnm
  rw [z455 data.Q n m hnm,
    z457 data.Q L n m hnm]
end z403
theorem z50.z712 (hP : z50)
    (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c : ℝ) (h J M B : ℕ)
      (data : z403 h J M), data.Q = z140 E L →
      ∀ (site : ℤ) (bins : Finset ℤ), 1 ≤ L → 0 < η → η ≤ 1 →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ z4 data.Q →
      (data.z404 B hB).average (fun x =>
        (z445 data.Q (data.z435 x + site)) ^ 2 *
          ∑ j ∈ bins, (z380 D z446 (z461 η c j)
            (z445 data.Q) (data.z435 x + site)) ^ 2) /
              z177 data.Q ≤ C / L := by
  obtain ⟨C, hC, hb⟩ := hP.z493 E
  refine ⟨C, hC, ?_⟩
  intro L η c h J M B data hQ site bins hL hη hηone hB D hD
  rw [data.z710 hB D hD site η c bins]
  have hbQ : ∀ (Q : Finset ℕ), Q = z140 E L →
      ∀ (hprime : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B)
        (N : (Q → Fin B) → ℤ),
      (∀ z (p : Q), (N z : ZMod p.val) =
        ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      D ⊆ z4 Q →
      (FiniteLaw.z38 (fun p : Q => z315 B p.val
        (hprime p p.property).pos (hQB p p.property))).average (fun z =>
          (z445 Q (N z)) ^ 2 * ∑ j ∈ bins,
            (z380 D z446 (z461 η c j)
              (z445 Q) (N z)) ^ 2) / z177 Q ≤ C / L := by
    intro Q hQ hprime hQB N hN hD
    subst Q
    exact hb L η c B site bins hL hη hηone hQB D hD N hN
  apply hbQ data.Q hQ data.primeQ (fun p hp => hB p (mem_union_right _ hp))
    (fun z => data.z503 z + site) _ hD
  intro z p
  rw [Int.cast_add, data.z504 z p]
theorem z50.z713
    (hP : z50) (E : Finset ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M B : ℕ) (data : z403 h J M),
      data.Q = z140 E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ),
      (data.z404 B hB).average (fun x =>
        (z445 data.Q (data.z435 x + site)) ^ 2 *
          if ¬z456 data.Q L (data.z435 x + site) then 1 else 0) /
            z177 data.Q ≤ L ^ (-100 : ℝ) := by
  filter_upwards [hP.z494 E] with L hb
  intro h J M B data hQ hB site
  rw [data.z711 hB site L]
  have hbQ : ∀ (Q : Finset ℕ), Q = z140 E L →
      ∀ (hprime : ∀ p ∈ Q, p.Prime) (hQB : ∀ p ∈ Q, p ≤ B)
        (N : (Q → Fin B) → ℤ),
      (∀ z (p : Q), (N z : ZMod p.val) =
        ((z p).val : ZMod p.val) + (site : ZMod p.val)) →
      (FiniteLaw.z38 (fun p : Q => z315 B p.val
        (hprime p p.property).pos (hQB p p.property))).average (fun z =>
          (z445 Q (N z)) ^ 2 *
            if ¬z456 Q L (N z) then 1 else 0) /
              z177 Q ≤ L ^ (-100 : ℝ) := by
    intro Q hQ hprime hQB N hN
    subst Q
    exact hb B site hQB N hN
  apply hbQ data.Q hQ data.primeQ (fun p hp => hB p (mem_union_right _ hp))
    (fun z => data.z503 z + site)
  intro z p
  rw [Int.cast_add, data.z504 z p]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma FiniteLaw.z714 {A I : Type*} [Fintype A]
    (μ : FiniteLaw A) (bins : Finset I) (weight : A → ℝ)
    (hw : ∀ a, 0 ≤ weight a) (ρ : A → I → ℝ)
    (hρ : ∀ a j, 0 ≤ ρ a j) (K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    μ.average (fun a => weight a *
      ∑ j ∈ bins, if K / L < ρ a j then ρ a j else 0) ≤
      (L / K) * μ.average (fun a => weight a * ∑ j ∈ bins, (ρ a j) ^ 2) := by
  calc
    _ ≤ μ.average (fun a => weight a *
        ∑ j ∈ bins, (L / K) * (ρ a j) ^ 2) := by
      apply μ.z32
      intro a
      apply mul_le_mul_of_nonneg_left _ (hw a)
      exact sum_le_sum (fun j _ => z486 (ρ a j) K L (hρ a j) hK hL)
    _ = _ := by
      simp only [← mul_sum, FiniteLaw.average]
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
theorem z50.z715 (hP : z50)
    (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L η c K : ℝ) (h J M B : ℕ)
      (data : z403 h J M), data.Q = z140 E L →
      ∀ (site : ℤ) (bins : Finset ℤ), 1 ≤ L → 0 < η → η ≤ 1 → 0 < K →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ z4 data.Q →
      (data.z404 B hB).average (fun x =>
        (z445 data.Q (data.z435 x + site)) ^ 2 *
          ∑ j ∈ bins, if K / L < z380 D z446
            (z461 η c j) (z445 data.Q) (data.z435 x + site)
            then z380 D z446 (z461 η c j)
              (z445 data.Q) (data.z435 x + site) else 0) /
                z177 data.Q ≤ C / K := by
  obtain ⟨C, hC, hb⟩ := hP.z712 E
  refine ⟨C, hC, ?_⟩
  intro L η c K h J M B data hQ site bins hL hη hηone hK hB D hD
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let μ := data.z404 B hB
  let ρ := fun (x : ↥(data.P ∪ data.Q) → Fin B) j => z380 D z446 (z461 η c j)
    (z445 data.Q) (data.z435 x + site)
  let w := fun (x : ↥(data.P ∪ data.Q) → Fin B) => (z445 data.Q (data.z435 x + site)) ^ 2
  have hs := μ.z714 bins w (fun x => sq_nonneg _) ρ
    (fun x j => z463 data.Q D _ _) K L hK hLp
  calc
    _ ≤ ((L / K) * μ.average (fun x => w x * ∑ j ∈ bins, (ρ x j) ^ 2)) /
        z177 data.Q :=
      div_le_div_of_nonneg_right hs (z179 data.Q).le
    _ = (L / K) * (μ.average (fun x => w x * ∑ j ∈ bins, (ρ x j) ^ 2) /
        z177 data.Q) := by ring
    _ ≤ (L / K) * (C / L) := mul_le_mul_of_nonneg_left
      (hb L η c h J M B data hQ site bins hL hη hηone hB D hD)
      (div_nonneg hLp.le hK.le)
    _ = C / K := by field_simp
lemma z716 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : Finset ℕ)
    (hD : D ⊆ z4 Q) (n : ℤ)
    (η c : ℝ) (hη : 0 < η) (bins : Finset ℤ) :
    (∑ j ∈ bins, z380 D z446 (z461 η c j)
      (z445 Q) n) ≤ 1 := by
  unfold z380
  rw [← sum_div, sum_comm, z452]
  apply (div_le_one (zero_lt_one.trans_le (z448 Q n))).mpr
  calc
    _ ≤ ∑ q ∈ D, if (q : ℤ) ∣ n then z446 q else 0 := by
      apply sum_le_sum
      intro q _
      have he (j : ℤ) : z461 η c j q ↔ z169 η c (Real.log q) = j :=
        (z345 η c (Real.log q) j hη).symm
      simp only [he]
      by_cases hd : (q : ℤ) ∣ n
      · simp only [hd, and_true]
        simp only [sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact z447 q
      · simp only [hd, and_false, ite_false, sum_const_zero, le_refl]
    _ ≤ ∑ q ∈ z4 Q,
        if (q : ℤ) ∣ n then z446 q else 0 := by
      apply sum_le_sum_of_subset_of_nonneg hD
      intro q _ _
      split_ifs
      · exact z447 q
      · exact le_rfl
    _ = _ := (z460 Q hQ n).symm
lemma z717 (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : Finset ℕ) (hD : D ⊆ z4 Q) (n : ℤ)
    (L K η c : ℝ) (hη : 0 < η) (bins : Finset ℤ) :
    (∑ j ∈ bins, if ¬z381 D z446 (z461 η c j)
      (z445 Q) L K (z456 Q L) n then
        z380 D z446 (z461 η c j)
          (z445 Q) n else 0) ≤
      (∑ j ∈ bins, if K / L < z380 D z446
        (z461 η c j) (z445 Q) n then
          z380 D z446 (z461 η c j)
            (z445 Q) n else 0) +
        if ¬z456 Q L n then 1 else 0 := by
  by_cases hc : z456 Q L n
  · simp only [z381, hc, and_true, not_le, not_true_eq_false,
      ite_false, add_zero, le_refl]
  · have hs := z716 Q hQ D hD n η c hη bins
    have hp : 0 ≤ ∑ j ∈ bins, if K / L < z380 D z446
        (z461 η c j) (z445 Q) n then
          z380 D z446 (z461 η c j)
            (z445 Q) n else 0 := by
      apply sum_nonneg
      intro j _
      split_ifs
      · exact z463 Q D _ n
      · exact le_rfl
    simp only [z381, hc, and_false, not_false_eq_true, ite_true]
    linarith
theorem z50.z718
    (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : z403 h J M),
      data.Q = z140 E L →
      ∀ (site : ℤ) (bins : Finset ℤ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
        (D : Finset ℕ), D ⊆ z4 data.Q →
      (data.z404 B hB).average (fun x =>
        (z445 data.Q (data.z435 x + site)) ^ 2 *
          ∑ j ∈ bins, if ¬z381 D z446
            (z461 η c j) (z445 data.Q) L K
            (z456 data.Q L) (data.z435 x + site) then
              z380 D z446 (z461 η c j)
                (z445 data.Q) (data.z435 x + site) else 0) /
                  z177 data.Q ≤ C / K + L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := hP.z715 E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hP.z713 E,
    eventually_ge_atTop (1 : ℝ)] with L ht hL
  intro η c K h J M B data hQ site bins hη hηone hK hB D hD
  let μ := data.z404 B hB
  let ρ := fun (x : ↥(data.P ∪ data.Q) → Fin B) j => z380 D z446 (z461 η c j)
    (z445 data.Q) (data.z435 x + site)
  let w := fun (x : ↥(data.P ∪ data.Q) → Fin B) => (z445 data.Q (data.z435 x + site)) ^ 2
  let bad := fun (x : ↥(data.P ∪ data.Q) → Fin B) => if ¬z456 data.Q L
    (data.z435 x + site) then (1 : ℝ) else 0
  have hp := fun (x : ↥(data.P ∪ data.Q) → Fin B) => z717 data.Q data.primeQ D hD
    (data.z435 x + site) L K η c hη bins
  calc
    _ ≤ (μ.average (fun x => w x *
          ∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) +
        μ.average (fun x => w x * bad x)) / z177 data.Q := by
      apply div_le_div_of_nonneg_right _ (z179 data.Q).le
      calc
        _ ≤ μ.average (fun x => w x *
            ((∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) + bad x)) := by
          apply μ.z32
          intro x
          exact mul_le_mul_of_nonneg_left (hp x) (sq_nonneg _)
        _ = _ := by simp only [FiniteLaw.average, mul_add, sum_add_distrib]
    _ = μ.average (fun x => w x *
          ∑ j ∈ bins, if K / L < ρ x j then ρ x j else 0) / z177 data.Q +
        μ.average (fun x => w x * bad x) / z177 data.Q := add_div _ _ _
    _ ≤ C / K + L ^ (-100 : ℝ) := add_le_add
      (hb L η c K h J M B data hQ site bins hL hη hηone hK hB D hD)
      (ht h J M B data hQ hB site)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z719 (Q D : Finset ℕ) (bins : Finset ℤ)
    (η c L K : ℝ) (n : ℤ) : ℝ :=
  (z445 Q n) ^ 2 *
    ∑ j ∈ bins, if ¬z381 D z446 (z461 η c j)
      (z445 Q) L K (z456 Q L) n then
        z380 D z446 (z461 η c j)
          (z445 Q) n else 0
lemma z720 (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : Finset ℕ) (hD : D ⊆ z4 Q)
    (bins : Finset ℤ) (η c L K : ℝ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    z719 Q D bins η c L K n = z719 Q D bins η c L K m := by
  unfold z719
  rw [z455 Q n m hnm]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [z466 Q hQ D hD (z461 η c j) L K n m hnm,
    z465 Q hQ D hD (z461 η c j) n m hnm]
namespace z403
variable {h J M B : ℕ} (data : z403 h J M)
lemma z721 (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (site : ℤ) (g : ℤ → ℝ)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.z404 B hB).average (fun x =>
      z508 S (data.z435 x + site) * g (data.z435 x + site)) =
      z509 S *
        (data.z404 B hB).average (fun x => g (data.z435 x + site)) := by
  rw [data.z523 hB S hSP site g hg,
    data.z505 hB site g hg]
end z403
theorem z50.z722
    (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : z403 h J M),
      data.Q = z140 E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (bins : Finset ℤ),
      0 < η → η ≤ 1 → 0 < K →
      ∀ (D : Finset ℕ), D ⊆ z4 data.Q →
      ∀ (S : Finset ℕ), S ⊆ data.P →
      (data.z404 B hB).average (fun x =>
        z508 S (data.z435 x + site) *
          z719 data.Q D bins η c L K (data.z435 x + site)) /
            z177 data.Q ≤
              z509 S * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hP.z718 E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro η c K h J M B data hQ hB site bins hη hηone hK D hD S hSP
  have hg := z720 data.Q data.primeQ D hD bins η c L K
  have he := data.z721 hB S hSP site
    (z719 data.Q D bins η c L K) hg
  rw [he]
  calc
    _ = z509 S *
        ((data.z404 B hB).average (fun x =>
          z719 data.Q D bins η c L K (data.z435 x + site)) /
            z177 data.Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hb η c K h J M B data hQ site bins hη hηone hK hB D hD)
      (by unfold z509; positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z723 (Q S D : Finset ℕ) (eligible : ℕ → Prop)
    (L K : ℝ) (q : ℕ) (n : ℤ) : ℝ :=
  if eligible q then
    z446 q * z508 S n *
      if (q : ℤ) ∣ n ∧ ¬z381 D z446 eligible
        (z445 Q) L K (z456 Q L) n then 1 else 0
  else 0
lemma z724 (Q S D : Finset ℕ) (eligible : ℕ → Prop)
    (L K : ℝ) (n : ℤ) :
    z508 S n * (z445 Q n) ^ 2 *
      (if ¬z381 D z446 eligible
        (z445 Q) L K (z456 Q L) n then
          z380 D z446 eligible (z445 Q) n else 0) =
      ∑ q ∈ D, z723 Q S D eligible L K q n := by
  by_cases hk : z381 D z446 eligible
      (z445 Q) L K (z456 Q L) n
  · simp only [z723, hk, not_true_eq_false, and_false, ite_false,
      mul_zero, ite_self, sum_const_zero]
  · simp only [z723, hk, not_false_eq_true, and_true, ite_true]
    calc
      _ = z508 S n *
          ∑ q ∈ D, if eligible q ∧ (q : ℤ) ∣ n then z446 q else 0 := by
        unfold z380
        field_simp [z451 Q n]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        by_cases he : eligible q <;> by_cases hd : (q : ℤ) ∣ n <;>
          simp only [he, hd, and_true, and_false, ite_true, ite_false,
            mul_zero, mul_one]
        ring
lemma z725 (Q D : Finset ℕ) (eligible : ℕ → Prop)
    (L K : ℝ) (q : ℕ) (n : ℤ) :
    (if (q : ℤ) ∣ n ∧ ¬z381 D z446 eligible
      (z445 Q) L K (z456 Q L) n then (1 : ℝ) else 0) =
    (if (q : ℤ) ∣ n ∧ 400 * Real.log L < (z443 Q n : ℝ) then 1 else 0) +
    (if (q : ℤ) ∣ n ∧ z456 Q L n ∧
      K / L < z380 D z446 eligible (z445 Q) n
      then 1 else 0) := by
  by_cases hd : (q : ℤ) ∣ n
  · by_cases hdegree : z456 Q L n
    · by_cases hdensity : z380 D z446 eligible
          (z445 Q) n ≤ K / L
      · simp only [z381, hd, hdensity, hdegree, true_and, not_true_eq_false,
          ite_false, add_zero, not_lt.mpr hdensity]
        have hn : ¬400 * Real.log L < (z443 Q n : ℝ) :=
          not_lt.mpr hdegree
        simp only [hn, ite_false]
      · have hgt := lt_of_not_ge hdensity
        have hn : ¬400 * Real.log L < (z443 Q n : ℝ) :=
          not_lt.mpr hdegree
        simp only [z381, hd, hdensity, hdegree, false_and, and_false,
          true_and, not_false_eq_true, ite_true, hgt, hn, ite_false, zero_add]
    · have hgt : 400 * Real.log L < (z443 Q n : ℝ) :=
        lt_of_not_ge hdegree
      simp only [z381, hd, hdegree, and_false, false_and, true_and,
        not_false_eq_true, ite_true, hgt, ite_false, add_zero]
  · simp only [hd, false_and, ite_false, add_zero]
lemma z726 (Q S D : Finset ℕ) (bins : Finset ℤ)
    (η c L K : ℝ) (n : ℤ) :
    z508 S n * z719 Q D bins η c L K n =
      ∑ j ∈ bins, ∑ q ∈ D, z723 Q S D (z461 η c j) L K q n := by
  unfold z719
  rw [← mul_assoc, mul_sum]
  apply sum_congr rfl
  intro j _
  exact z724 Q S D (z461 η c j) L K n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace z261
noncomputable def z727 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → z261 n) : z261 n :=
  .orGate (fun i : Fin (Fintype.card ι) => c ((Fintype.equivFin ι).symm i))
lemma z728 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → z261 n) (x : z225 n) :
    (z727 c).eval x = true ↔ ∃ i, (c i).eval x = true := by
  simp only [z727, eval, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(Fintype.equivFin ι) i, by simpa only [Equiv.symm_apply_apply] using hi⟩
lemma z729 {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → z261 n) (hc : ∀ i, (c i).depth ≤ d) :
    (z727 c).depth ≤ d + 1 := by
  simp only [z727, depth]
  have hh : (univ.sup fun i : Fin (Fintype.card ι) =>
      (c ((Fintype.equivFin ι).symm i)).depth) ≤ d :=
    Finset.sup_le (fun i _ => hc _)
  omega
lemma z730 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → z261 n) : (z727 c).size = 1 + ∑ i, (c i).size := by
  simp only [z727, size]
  congr 1
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => (c i).size)
end z261
noncomputable def z731 {n : ℕ} (S : Finset (Fin n)) : z261 n :=
  z261.z663 (fun i : S => .literal i.val true)
lemma z732 {n : ℕ} (S : Finset (Fin n)) (x : z225 n) :
    (z731 S).eval x = true ↔ S ⊆ z617 x := by
  rw [z731, z261.z664]
  simp only [z261.eval, ite_true]
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ i, h ⟨i, hi⟩⟩
  · intro h i
    exact (mem_filter.mp (h i.property)).2
lemma z733 {n : ℕ} (S : Finset (Fin n)) :
    (z731 S).depth ≤ 1 :=
  z261.z665 _ (fun _ => Nat.le_refl 0)
lemma z734 {n : ℕ} (S : Finset (Fin n)) :
    (z731 S).size = 1 + S.card := by
  simp [z731, z261.z666, z261.size]
noncomputable def z735 (n r : ℕ) : z261 n :=
  z261.z727 (fun S : (univ : Finset (Fin n)).powersetCard r =>
    z731 S.val)
lemma z736 (n r : ℕ) (x : z225 n) :
    (z735 n r).eval x = true ↔ r ≤ (z617 x).card := by
  rw [z735, z261.z728]
  constructor
  · rintro ⟨S, hS⟩
    have hsub := (z732 S.val x).mp hS
    have hcard := (mem_powersetCard.mp S.property).2
    exact hcard ▸ card_le_card hsub
  · intro hr
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hr
    refine ⟨⟨S, mem_powersetCard.mpr ⟨subset_univ S, hcard⟩⟩, ?_⟩
    exact (z732 S x).mpr hsub
lemma z737 (n r : ℕ) :
    (z735 n r).depth ≤ 2 :=
  z261.z729 _ (fun S => z733 S.val)
lemma z738 (n r : ℕ) :
    (z735 n r).size = 1 + n.choose r * (r + 1) := by
  rw [z735, z261.z730]
  have hs (S : (univ : Finset (Fin n)).powersetCard r) :
      (z731 S.val).size = r + 1 := by
    rw [z734, (mem_powersetCard.mp S.property).2]
    omega
  simp only [hs, sum_const, card_univ, Fintype.card_coe, card_powersetCard,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
lemma z739 (n r : ℕ) :
    (z735 n r).size ≤ 1 + (r + 1) * (n + 1) ^ r := by
  rw [z738]
  have hb : n.choose r ≤ (n + 1) ^ r :=
    (Nat.choose_le_pow n r).trans (Nat.pow_le_pow_left (Nat.le_succ n) r)
  simpa only [Nat.mul_comm] using Nat.add_le_add_left
    (Nat.mul_le_mul_right (r + 1) hb) 1
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z740 (U S : Finset ℕ) (hS : S ⊆ U) :
    Fin (Fintype.card S) → Fin (Fintype.card U) :=
  fun i => (Fintype.equivFin U)
    ⟨((Fintype.equivFin S).symm i).val, hS ((Fintype.equivFin S).symm i).property⟩
lemma z741 (U S : Finset ℕ) (hS : S ⊆ U)
    (i : Fin (Fintype.card S)) :
    ((Fintype.equivFin U).symm (z740 U S hS i)).val =
      ((Fintype.equivFin S).symm i).val := by
  simp only [z740, Equiv.symm_apply_apply]
noncomputable def z742 (U : Finset ℕ) (n : ℤ) :
    z225 (Fintype.card U) :=
  fun i => decide ((((Fintype.equivFin U).symm i).val : ℤ) ∣ n)
lemma z743 (U S : Finset ℕ) (hS : S ⊆ U) (n : ℤ) :
    (fun i => z742 U n (z740 U S hS i)) = z742 S n := by
  funext i
  simp only [z742, z741]
lemma z744 (U : Finset ℕ) (n : ℤ) :
    (z617 (z742 U n)).card = z443 U n :=
  z627 U (Fintype.equivFin U).symm n
noncomputable def z745 {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) : z261 m :=
  z261.z663 (fun b : Bool => if b then
    z261.relabel pindex (z735 n r) else
    z261.relabel qindex (z731 univ))
lemma z746 {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ)
    (x : z225 m) :
    (z745 pindex qindex r).eval x = true ↔
      (∀ i, x (qindex i) = true) ∧ r ≤ (z617 (fun i => x (pindex i))).card := by
  rw [z745, z261.z664]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true,
    z261.z660, z736, z732]
  have he : (univ : Finset (Fin t)) ⊆ z617 (fun i => x (qindex i)) ↔
      ∀ i, x (qindex i) = true := by
    simp only [subset_iff, mem_univ, z617, mem_filter, true_and, forall_const]
  rw [he]
lemma z747 {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) :
    (z745 pindex qindex r).depth ≤ 3 := by
  apply z261.z665
  intro b
  cases b
  · exact (z261.z661 _ _).trans ((z733 _).trans (by omega))
  · exact (z261.z661 _ _).trans (z737 _ _)
lemma z748 {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) :
    (z745 pindex qindex r).size ≤
      3 + t + (r + 1) * (n + 1) ^ r := by
  rw [z745, z261.z666]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  have hq := z261.z662 qindex (z731 (univ : Finset (Fin t)))
  have hp := z261.z662 pindex (z735 n r)
  have hd := z739 n r
  simp only [z734, card_univ, Fintype.card_fin] at hq
  omega
lemma z749 {m n t : ℕ}
    (pindex : Fin n → Fin m) (qindex : Fin t → Fin m) (r : ℕ) (L : ℝ)
    (hL : 4800 ≤ L) (hn : (n : ℝ) ≤ Real.exp L)
    (ht : (t : ℝ) ≤ 100 * Real.log L) (hr : (r : ℝ) ≤ 400 * Real.log L + 1) :
    ((z745 pindex qindex r).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hrL : (r : ℝ) ≤ 401 * L := by nlinarith
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hn' : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
    nlinarith
  have hprod : ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r ≤
      Real.exp (1203 * L ^ 2) := by
    calc
      _ ≤ Real.exp (r : ℝ) * (Real.exp (2 * L)) ^ r :=
        mul_le_mul (Real.add_one_le_exp (r : ℝ))
          (pow_le_pow_left₀ (by positivity) hn' r) (by positivity) (by positivity)
      _ = Real.exp ((r : ℝ) * (1 + 2 * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_right hrL (show 0 ≤ 1 + 2 * L by positivity)
        have hs := mul_nonneg hL0 (show 0 ≤ L - 1 by linarith)
        nlinarith)
  have hsmall : 3 + (t : ℝ) ≤ Real.exp (1203 * L ^ 2) := by
    have he := Real.add_one_le_exp (1203 * L ^ 2)
    nlinarith [sq_nonneg (L - 1)]
  have hc : ((z745 pindex qindex r).size : ℝ) ≤
      3 + t + ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ r := by
    exact_mod_cast z748 pindex qindex r
  calc
    _ ≤ 2 * Real.exp (1203 * L ^ 2) := by linarith
    _ ≤ Real.exp (1 + 1203 * L ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have hh := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1204 by linarith)
      nlinarith)
lemma z750 (U Q : Finset ℕ) (hQU : Q ⊆ U)
    (hQ : ∀ p ∈ Q, p.Prime) (q : ℕ) (hq : q ∈ z4 Q) (n : ℤ) :
    (∀ i : Fin (Fintype.card q.primeFactors),
      z742 U n (z740 U q.primeFactors
        ((z7 Q hQ hq).trans hQU) i) = true) ↔
      (q : ℤ) ∣ n := by
  rw [← z344 Q hQ n q hq, z346]
  constructor
  · intro hb p hp
    let i := (Fintype.equivFin q.primeFactors) ⟨p, hp⟩
    have hi := hb i
    simp only [z742, z741, i, Equiv.symm_apply_apply,
      decide_eq_true_eq] at hi
    exact mem_filter.mpr ⟨z7 Q hQ hq hp, hi⟩
  · intro hb i
    have hh := hb ((Fintype.equivFin q.primeFactors).symm i).property
    simpa only [z742, z741, decide_eq_true_eq] using (mem_filter.mp hh).2
lemma z751 (U P Q : Finset ℕ) (hPU : P ⊆ U)
    (hQU : Q ⊆ U) (hQ : ∀ p ∈ Q, p.Prime) (q : ℕ)
    (hq : q ∈ z4 Q) (T : ℝ) (hT : 0 ≤ T) (n : ℤ) :
    (z745 (z740 U P hPU)
      (z740 U q.primeFactors ((z7 Q hQ hq).trans hQU))
      (⌊T⌋₊ + 1)).eval (z742 U n) = true ↔
        (q : ℤ) ∣ n ∧ T < (z443 P n : ℝ) := by
  rw [z746, z750 U Q hQU hQ q hq n,
    z743, z744, ← Nat.lt_iff_add_one_le, Nat.floor_lt hT]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z752 {t : ℕ} (p : Fin t → ℕ) (r : ℕ)
    (bits : z225 t) : ℝ :=
  (4 : ℝ) ^ r * ∏ i, ((if bits i then 1 else 0) + 1 / (p i : ℝ))
lemma z753 {t : ℕ} (p : Fin t → ℕ) (r : ℕ)
    (bits : z225 t) : 0 ≤ z752 p r bits := by
  apply mul_nonneg (pow_nonneg (by norm_num) _)
  apply prod_nonneg
  intro i _
  split_ifs <;> positivity
lemma z754 {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, 1 ≤ p i) (r : ℕ) (bits : z225 t) :
    z752 p r bits ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ t := by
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
lemma z755 {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, 1 ≤ p i) (r : ℕ) (L : ℝ)
    (hL : 4800 ≤ L) (ht : (t : ℝ) ≤ L ^ 2)
    (hr : (r : ℝ) ≤ 100 * Real.log L) (bits : z225 t) :
    |z752 p r bits| ≤ Real.exp (L ^ 4) := by
  rw [abs_of_nonneg (z753 p r bits)]
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ t := z754 p hp r bits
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
lemma z756 {t : ℕ} (S : Finset ℕ) (e : Fin t ≃ S)
    (r : ℕ) (n : ℤ) :
    z752 (fun i => (e i).val) r (fun i => decide (((e i).val : ℤ) ∣ n)) =
      (4 : ℝ) ^ r * z508 S n := by
  unfold z752 z508
  simp only [decide_eq_true_eq]
  congr 1
  rw [← prod_coe_sort S (fun p : ℕ => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ))]
  exact e.prod_comp (fun p : S =>
    (if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p.val : ℝ))
theorem z263.z757
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (t r Ninput : ℕ) (p : Fin t → ℕ),
      (∀ i, 1 ≤ p i) → (t : ℝ) ≤ L ^ 2 → (r : ℝ) ≤ 100 * Real.log L →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (pindex : Fin t → Fin Ninput)
        (c : z261 Ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := z636 s coord test z
        z752 p r (fun i => bits (pindex i)) * c.indicator bits
      |z58 (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        z58 F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z686
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro m s _ hm hmexp hcop hs t r Ninput p hp ht hr coord test pindex c hc hsize a N hN
  let qindex : Fin 0 → Fin 0 → Fin Ninput := fun i => Fin.elim0 i
  let f : (Fin 0 → Finset (Fin 0)) → z225 t → ℝ :=
    fun _ bits => z752 p r bits
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hh := hb m s hm hmexp hcop hs 0 0 t Ninput 0
    (by simpa only [Nat.cast_zero] using (Real.exp_pos L).le)
    (by simpa only [Nat.cast_zero] using hlog)
    (by simp only [Nat.cast_zero]; linarith) ht coord test qindex pindex f c
    (fun b => z755 p hp r L hL ht hr b.2) hc hsize a N hN
  have he (z : ∀ j, ZMod (s j)) :
      (if (∀ i : Fin 0, (z617 (fun j => z636 s coord test z
          (qindex i j))).card ≤ 0) ∧ c.eval (z636 s coord test z) = true
        then f (fun i => z617 (fun j => z636 s coord test z (qindex i j)))
          (fun i => z636 s coord test z (pindex i)) else 0) =
      z752 p r (fun i => z636 s coord test z (pindex i)) *
        c.indicator (z636 s coord test z) := by
    simp only [Fin.forall_fin_zero, true_and, f, z261.indicator]
    split_ifs <;> simp
  dsimp only at hh ⊢
  simpa only [he] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z263.z758
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (r ninput : ℕ), (r : ℝ) ≤ 100 * Real.log L →
      ∀ (literal : Fin ninput → ↥(data.P ∪ data.Q) × ℤ)
        (index : Fin (Fintype.card S) → Fin ninput) (site : ℤ),
      (∀ i, (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site) →
      ∀ (c : z261 ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ (bad : ℤ → Prop),
      (∀ n, c.eval (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) = true ↔
        bad n) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => (4 : ℝ) ^ r * z508 S (n + site) *
        if bad n then 1 else 0
      |z58 (fun x : Fin N => F (a + x.val)) -
        (data.z404 B hB).average (fun x => F (data.z435 x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z757
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL S hS hSL r ninput hr literal index site hindex
    c hc hsize bad hbad a N hN
  let primes := data.P ∪ data.Q
  let modulus := z667 primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨(z672 primes (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let p : Fin (Fintype.card S) → ℕ := fun i => (e i).val
  let F := fun z : ∀ i, ZMod (modulus i) =>
    let bits := z636 modulus (z668 primes literal)
      (z669 primes literal) z
    z752 p r (fun i => bits (index i)) * c.indicator bits
  let cost := fun n : ℤ => (4 : ℝ) ^ r * z508 S (n + site) *
    if bad n then 1 else 0
  have hp (i : Fin (Fintype.card S)) : 1 ≤ p i :=
    (data.prime ⟨p i, hS (e i).property⟩).one_lt.le
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hh := z675 primes (fun p hp => data.prime ⟨p, hp⟩) B hB
    have hh' : (primes.card : ℝ) ≤ B := by exact_mod_cast hh
    simpa only [Fintype.card_coe] using hh'.trans hBL
  have hm : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod (i : Fin (Fintype.card primes)) : (modulus i : ℝ) ≤ Real.exp L :=
    z674 primes (Real.exp L)
      (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL) i
  have hh := hb (Fintype.card primes) modulus hm (by linarith)
    (z673 primes (fun p hp => data.prime ⟨p, hp⟩)) hmod
    (Fintype.card S) r ninput p hp (by simpa only [Fintype.card_coe] using hSL) hr
    (z668 primes literal) (z669 primes literal) index c
    hc hsize a N hN
  change |z58 (fun x : Fin N => F (fun i => (a + x.val : ZMod (modulus i)))) -
    z58 F| ≤ Real.exp (-(L ^ 9)) at hh
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) = cost n := by
    let bits := z636 modulus (z668 primes literal)
      (z669 primes literal) (fun i => (n : ZMod (modulus i)))
    have hall : bits = fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2) := by
      funext i
      exact z671 primes literal n i
    have hbits (i : Fin (Fintype.card S)) : bits (index i) =
        decide ((p i : ℤ) ∣ n + site) := by
      rw [hall]
      simp only [(hindex i).1, (hindex i).2, p, e]
    have hgate : c.indicator bits = if bad n then 1 else 0 := by
      have heval : c.eval bits = true ↔ bad n := by
        simpa only [hall] using hbad n
      simp only [z261.indicator, heval]
    change z752 p r (fun i => bits (index i)) * c.indicator bits = cost n
    simp only [hbits, hgate]
    rw [z756 S e r (n + site)]
  have hmodel : (data.z404 B hB).average (fun x => cost (data.z435 x)) =
      z58 F := by
    rw [← data.z688 hB F]
    apply congrArg (data.z404 B hB).average
    funext x
    rw [← hF, data.z689]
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
open Finset Filter
open scoped Classical
theorem z263.z759
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S V : Finset ℕ), S ⊆ data.P ∪ data.Q → V ⊆ data.P ∪ data.Q →
      (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ z4 data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (T : ℝ), 0 ≤ T → T ≤ 400 * Real.log L →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => z446 q * z508 S (n + site) *
        if (q : ℤ) ∣ n + site ∧ T < (z443 V (n + site) : ℝ) then 1 else 0
      |z58 (fun x : Fin N => F (a + x.val)) -
        (data.z404 B hB).average (fun x => F (data.z435 x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z758
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro h J M B data hB hpool hBL S V hS hV hSL q hq hqdegree T hT hTL site a N hN
  let U := data.P ∪ data.Q
  let hQU : data.Q ⊆ U := subset_union_right
  let literal : Fin (Fintype.card U) → U × ℤ :=
    fun i => ((Fintype.equivFin U).symm i, site)
  let index := z740 U S hS
  let pindex := z740 U V hV
  let qindex := z740 U q.primeFactors
    ((z7 data.Q data.primeQ hq).trans hQU)
  let c := z745 pindex qindex (⌊T⌋₊ + 1)
  let bad := fun n : ℤ => (q : ℤ) ∣ n + site ∧
    T < (z443 V (n + site) : ℝ)
  have hindex (i : Fin (Fintype.card S)) :
      (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site :=
    ⟨z741 U S hS i, rfl⟩
  have hVcard : (Fintype.card V : ℝ) ≤ Real.exp L := by
    have hbound : V.card ≤ B := (card_le_card hV).trans
      (z675 U (fun p hp => data.prime ⟨p, hp⟩) B hB)
    have hbound' : (V.card : ℝ) ≤ B := by exact_mod_cast hbound
    simpa only [Fintype.card_coe] using hbound'.trans hBL
  have hqcard : (Fintype.card q.primeFactors : ℝ) ≤ 100 * Real.log L := by
    simpa only [Fintype.card_coe] using hqdegree
  have hfloor : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ 400 * Real.log L + 1 := by
    push_cast
    linarith [Nat.floor_le hT]
  have hsize : (c.size : ℝ) ≤ Real.exp (L ^ 3) :=
    z749 pindex qindex (⌊T⌋₊ + 1) L hL hVcard hqcard hfloor
  have hc : c.depth ≤ 19 := (z747 pindex qindex _).trans (by norm_num)
  have hbad (n : ℤ) : c.eval
      (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) = true ↔ bad n :=
    z751 U V data.Q hV hQU data.primeQ q hq T hT (n + site)
  have hh := hb h J M B data hB hpool hBL S hS hSL q.primeFactors.card
    (Fintype.card U) hqdegree literal index site hindex c hc hsize bad hbad a N hN
  simpa [z446, bad] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
namespace z403
variable {h J M B : ℕ} (data : z403 h J M)
lemma z760 (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (q : ℕ) (hq : q ∈ z4 data.Q) (site : ℤ) :
    (data.z500 B hB).average (fun z =>
      if (q : ℤ) ∣ data.z503 z + site then (1 : ℝ) else 0) ≤
        1 / (q : ℝ) := by
  have hsupport := z7 data.Q data.primeQ hq
  have hsq := z397 data.Q data.primeQ hq
  have he (z : data.Q → Fin B) :
      (q : ℤ) ∣ data.z503 z + site ↔
        z439 data.Q (fun _ : Fin 1 => q) (fun _ => site) z := by
    rw [← z344 data.Q data.primeQ
      (data.z503 z + site) q hq, z346]
    constructor
    · intro hz i p hp
      have hdiv := (mem_filter.mp (hz hp)).2
      exact (z268
        ((z p).val : ZMod p.val) (data.z503 z) site
        (data.z504 z p)).mp hdiv
    · intro hz p hp
      refine mem_filter.mpr ⟨hsupport hp, ?_⟩
      let p' : data.Q := ⟨p, hsupport hp⟩
      exact (z268 ((z p').val : ZMod p)
        (data.z503 z) site (data.z504 z p')).mpr
          (hz 0 p' hp)
  have hs : z438 (fun _ : Fin 1 => q) = q.primeFactors := by
    ext p
    simp only [z438, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨0, hp⟩⟩
  have hsup : z438 (fun _ : Fin 1 => q) ⊆ data.Q := by
    simpa only [hs] using hsupport
  have hh := z440 data.Q (fun _ : Fin 1 => q)
    (fun _ => site) B (fun p hp => (data.primeQ p hp).pos)
    (fun p hp => hB p (mem_union_right _ hp)) hsup
  have hprod : (∏ p ∈ z438 (fun _ : Fin 1 => q), (p : ℝ)⁻¹) =
      1 / (q : ℝ) := by
    rw [hs]
    rw [prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq, one_div]
  rw [hprod] at hh
  simpa [FiniteLaw.z30, he, z403.z500] using hh
theorem z761 (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (q : ℕ) (hq : q ∈ z4 data.Q)
    (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card) (site : ℤ) :
    (data.z404 B hB).average (fun x =>
      z446 q * z508 S (data.z435 x + site) *
        if (q : ℤ) ∣ data.z435 x + site ∧
          6 * W * S.card < (z443 data.P (data.z435 x + site) : ℝ)
          then 1 else 0) ≤
      z446 q / q * z509 S *
        Real.exp (-2 * W * S.card) := by
  let g := fun n : ℤ => if (q : ℤ) ∣ n then (1 : ℝ) else 0
  have hg0 (n) : 0 ≤ g n := by dsimp [g]; split_ifs <;> norm_num
  have hg (n m : ℤ) (he : ∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) : g n = g m := by
    have hd := z441 data.Q q
      (z397 data.Q data.primeQ hq)
      (z7 data.Q data.primeQ hq) n m he
    simp only [g, hd]
  have hh := data.z524 hB S hSP W hW hmass site g hg0 hg
  have hprob := data.z760 hB q hq site
  have hconstant : 0 ≤ z509 S * Real.exp (-2 * W * S.card) := by
    unfold z509
    positivity
  have hbound := hh.trans (mul_le_mul_of_nonneg_left hprob hconstant)
  have hm := mul_le_mul_of_nonneg_left hbound (z447 q)
  calc
    _ = z446 q * (data.z404 B hB).average (fun x =>
        (z508 S (data.z435 x + site) *
          if 6 * W * S.card < (z443 data.P (data.z435 x + site) : ℝ)
            then 1 else 0) * g (data.z435 x + site)) := by
      rw [mul_comm (z446 q) _, ← FiniteLaw.z35]
      apply congrArg (data.z404 B hB).average
      funext x
      dsimp [g]
      split_ifs <;> simp_all
      all_goals ring
    _ ≤ _ := by convert! hm using 1; ring
end z403
theorem z263.z762
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (W : ℝ), 10 ≤ W → 6 * W * S.card ≤ 400 * Real.log L →
      (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card →
      ∀ (q : ℕ), q ∈ z4 data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      z58 (fun x : Fin N =>
        z446 q * z508 S ((a + x.val : ℤ) + site) *
          if (q : ℤ) ∣ (a + x.val : ℤ) + site ∧
            6 * W * S.card < (z443 data.P ((a + x.val : ℤ) + site) : ℝ)
            then 1 else 0) ≤
        z446 q / q * z509 S *
          Real.exp (-2 * W * S.card) + Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z759
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL S hSP hSL W hW hTL hmass q hq hqdegree site a N hN
  have hc := hb h J M B data hB hpool hBL S data.P
    (hSP.trans subset_union_left) subset_union_left hSL q hq hqdegree
    (6 * W * S.card) (by positivity) hTL site a N hN
  have hm := data.z761 hB S hSP q hq W hW hmass site
  dsimp only at hc
  have hu := le_trans (le_abs_self _) hc
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z763 (P S : Finset ℕ) (W : ℝ) (q : ℕ) (n : ℤ) : ℝ :=
  z446 q * z508 S n *
    if (q : ℤ) ∣ n ∧ 6 * W * S.card < (z443 P n : ℝ) then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z764 (bins : Finset ℤ) (η c : ℝ) (hη : 0 < η)
    (q : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    (∑ j ∈ bins, if z461 η c j q then w else 0) ≤ w := by
  have he (j : ℤ) : z461 η c j q ↔ z169 η c (Real.log q) = j :=
    (z345 η c (Real.log q) j hη).symm
  simp only [he]
  by_cases hm : z169 η c (Real.log q) ∈ bins
  · simp [hm]
  · simpa [hm] using hw
lemma z765 (w : ℝ) (hw : 0 ≤ w) (divisor A B C : Prop) :
    w * (if divisor ∧ (A ∨ B ∨ C) then 1 else 0) ≤
      w * (if divisor ∧ A then 1 else 0) +
      w * (if divisor ∧ B then 1 else 0) +
      w * (if divisor ∧ C then 1 else 0) := by
  by_cases hd : divisor <;> by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;>
    simp [hd, ha, hb, hc] <;> linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z766 (n M : ℕ) (E : Finset (Fin n) → Prop) :
    z261 n :=
  z261.z727 (fun S : (z618 n M).filter E =>
    z621 S.val)
lemma z767 (n M : ℕ) (E : Finset (Fin n) → Prop)
    (x : z225 n) :
    (z766 n M E).eval x = true ↔
      (z617 x).card ≤ M ∧ E (z617 x) := by
  rw [z766, z261.z728]
  constructor
  · rintro ⟨S, hS⟩
    have he := (z622 S.val x).mp hS
    have hm := mem_filter.mp S.property
    simpa only [he] using (And.intro (z619.mp hm.1) hm.2)
  · intro hx
    refine ⟨⟨z617 x, mem_filter.mpr ⟨z619.mpr hx.1, hx.2⟩⟩, ?_⟩
    exact (z622 _ _).mpr rfl
lemma z768 (n M : ℕ) (E : Finset (Fin n) → Prop) :
    (z766 n M E).depth ≤ 2 :=
  z261.z729 _ (fun S => z623 S.val)
lemma z769 (n M : ℕ) (E : Finset (Fin n) → Prop) :
    (z766 n M E).size ≤ 1 + (M + 1) * (n + 1) ^ (M + 1) := by
  rw [z766, z261.z730]
  simp only [z624, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard := (card_filter_le (z618 n M) E).trans (z620 n M)
  calc
    _ ≤ 1 + ((M + 1) * (n + 1) ^ M) * (1 + n) := by
      gcongr
      exact_mod_cast hcard
    _ = _ := by rw [pow_succ]; ring
noncomputable def z770 {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) : z261 m :=
  z261.z663 (fun b : Bool => if b then
    z261.relabel qindex (z766 n M E) else
    z261.relabel dindex (z731 univ))
lemma z771 {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) (x : z225 m) :
    (z770 qindex dindex M E).eval x = true ↔
      (∀ i, x (dindex i) = true) ∧
        (z617 (fun i => x (qindex i))).card ≤ M ∧
          E (z617 (fun i => x (qindex i))) := by
  rw [z770, z261.z664]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true,
    z261.z660, z767, z732]
  have he : (univ : Finset (Fin t)) ⊆ z617 (fun i => x (dindex i)) ↔
      ∀ i, x (dindex i) = true := by
    simp only [subset_iff, mem_univ, z617, mem_filter, true_and, forall_const]
  rw [he]
lemma z772 {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) :
    (z770 qindex dindex M E).depth ≤ 3 := by
  apply z261.z665
  intro b
  cases b
  · exact (z261.z661 _ _).trans ((z733 _).trans (by omega))
  · exact (z261.z661 _ _).trans (z768 _ _ _)
lemma z773 {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) :
    (z770 qindex dindex M E).size ≤
      3 + t + (M + 1) * (n + 1) ^ (M + 1) := by
  rw [z770, z261.z666]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  have hq := z261.z662 qindex (z766 n M E)
  have hd := z261.z662 dindex (z731 (univ : Finset (Fin t)))
  have hs := z769 n M E
  simp only [z734, card_univ, Fintype.card_fin] at hd
  omega
lemma z774 {m n t : ℕ}
    (qindex : Fin n → Fin m) (dindex : Fin t → Fin m) (M : ℕ)
    (E : Finset (Fin n) → Prop) (L : ℝ) (hL : 4800 ≤ L)
    (hn : (n : ℝ) ≤ Real.exp L) (ht : (t : ℝ) ≤ 100 * Real.log L)
    (hM : (M : ℝ) ≤ 400 * Real.log L) :
    ((z770 qindex dindex M E).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hML : (M : ℝ) + 1 ≤ 401 * L := by nlinarith
  have htwo : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hn' : (n : ℝ) + 1 ≤ Real.exp (2 * L) := by
    rw [show 2 * L = L + L by ring, Real.exp_add]
    nlinarith
  have hprod : ((M : ℝ) + 1) * ((n : ℝ) + 1) ^ (M + 1) ≤
      Real.exp (1203 * L ^ 2) := by
    have heM : (M : ℝ) + 1 ≤ Real.exp ((M : ℝ) + 1) := by
      linarith [Real.add_one_le_exp ((M : ℝ) + 1)]
    calc
      _ ≤ Real.exp ((M : ℝ) + 1) * (Real.exp (2 * L)) ^ (M + 1) :=
        mul_le_mul heM
          (pow_le_pow_left₀ (by positivity) hn' _) (by positivity) (by positivity)
      _ = Real.exp (((M : ℝ) + 1) * (1 + 2 * L)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_right hML (show 0 ≤ 1 + 2 * L by positivity)
        have hs := mul_nonneg hL0 (show 0 ≤ L - 1 by linarith)
        nlinarith)
  have hsmall : 3 + (t : ℝ) ≤ Real.exp (1203 * L ^ 2) := by
    have he := Real.add_one_le_exp (1203 * L ^ 2)
    nlinarith [sq_nonneg (L - 1)]
  have hc : ((z770 qindex dindex M E).size : ℝ) ≤
      3 + t + ((M : ℝ) + 1) * ((n : ℝ) + 1) ^ (M + 1) := by
    exact_mod_cast z773 qindex dindex M E
  calc
    _ ≤ 2 * Real.exp (1203 * L ^ 2) := by linarith
    _ ≤ Real.exp (1 + 1203 * L ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have hh := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1204 by linarith)
      nlinarith)
lemma z775 (U Q : Finset ℕ) (hQU : Q ⊆ U)
    (hQ : ∀ p ∈ Q, p.Prime) (q : ℕ) (hq : q ∈ z4 Q)
    (M : ℕ) (E : Finset (Fin (Fintype.card Q)) → Prop) (n : ℤ) :
    (z770 (z740 U Q hQU)
      (z740 U q.primeFactors ((z7 Q hQ hq).trans hQU))
      M E).eval (z742 U n) = true ↔
        (q : ℤ) ∣ n ∧ z443 Q n ≤ M ∧
          E (z625 Q (Fintype.equivFin Q).symm n) := by
  rw [z771, z750 U Q hQU hQ q hq n,
    z743, z744]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z263.z776
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ z4 data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (D : ℕ), (D : ℝ) ≤ 400 * Real.log L →
      ∀ (E : Finset (Fin (Fintype.card data.Q)) → Prop) (site : ℤ) (a N : ℕ),
      Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => z446 q * z508 S (n + site) *
        if (q : ℤ) ∣ n + site ∧ z443 data.Q (n + site) ≤ D ∧
          E (z625 data.Q (Fintype.equivFin data.Q).symm (n + site))
          then 1 else 0
      |z58 (fun x : Fin N => F (a + x.val)) -
        (data.z404 B hB).average (fun x => F (data.z435 x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z758
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD E site a N hN
  let U := data.P ∪ data.Q
  let hQU : data.Q ⊆ U := subset_union_right
  let literal : Fin (Fintype.card U) → U × ℤ :=
    fun i => ((Fintype.equivFin U).symm i, site)
  let index := z740 U S hS
  let qindex := z740 U data.Q hQU
  let dindex := z740 U q.primeFactors
    ((z7 data.Q data.primeQ hq).trans hQU)
  let c := z770 qindex dindex D E
  let bad := fun n : ℤ => (q : ℤ) ∣ n + site ∧ z443 data.Q (n + site) ≤ D ∧
    E (z625 data.Q (Fintype.equivFin data.Q).symm (n + site))
  have hindex (i : Fin (Fintype.card S)) :
      (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site :=
    ⟨z741 U S hS i, rfl⟩
  have hQcard : (Fintype.card data.Q : ℝ) ≤ Real.exp L := by
    have hbound : data.Q.card ≤ B := (card_le_card hQU).trans
      (z675 U (fun p hp => data.prime ⟨p, hp⟩) B hB)
    have hbound' : (data.Q.card : ℝ) ≤ B := by exact_mod_cast hbound
    simpa only [Fintype.card_coe] using hbound'.trans hBL
  have hqcard : (Fintype.card q.primeFactors : ℝ) ≤ 100 * Real.log L := by
    simpa only [Fintype.card_coe] using hqdegree
  have hsize : (c.size : ℝ) ≤ Real.exp (L ^ 3) :=
    z774 qindex dindex D E L hL hQcard hqcard hD
  have hc : c.depth ≤ 19 := (z772 qindex dindex D E).trans (by norm_num)
  have hbad (n : ℤ) : c.eval
      (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) = true ↔ bad n :=
    z775 U data.Q hQU data.primeQ q hq D E (n + site)
  have hh := hb h J M B data hB hpool hBL S hS hSL q.primeFactors.card
    (Fintype.card U) hqdegree literal index site hindex c hc hsize bad hbad a N hN
  simpa [z446, bad] using hh
theorem z263.z777
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ z4 data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ z4 data.Q →
      ∀ (eligible : ℕ → Prop) (K : ℝ) (site : ℤ) (a N : ℕ),
      Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => z446 q * z508 S (n + site) *
        if (q : ℤ) ∣ n + site ∧ z456 data.Q L (n + site) ∧
          K / L < z380 D z446 eligible
            (z445 data.Q) (n + site) then 1 else 0
      |z58 (fun x : Fin N => F (a + x.val)) -
        (data.z404 B hB).average (fun x => F (data.z435 x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z776
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD eligible K site a N hN
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg hL)
  let E := fun T : Finset (Fin (Fintype.card data.Q)) =>
    K / L < z682 data.Q D (Fintype.equivFin data.Q).symm eligible T
  have hh := hb h J M B data hB hpool hBL S hS hSL q hq hqdegree
    ⌊400 * Real.log L⌋₊ (Nat.floor_le hlog) E site a N hN
  have he (n : ℤ) : (z443 data.Q n ≤ ⌊400 * Real.log L⌋₊ ∧
      E (z625 data.Q (Fintype.equivFin data.Q).symm n)) ↔
      (z456 data.Q L n ∧
        K / L < z380 D z446 eligible (z445 data.Q) n) := by
    rw [Nat.le_floor_iff hlog, z683 data.Q D data.primeQ hD
      (Fintype.equivFin data.Q).symm eligible n]
    rfl
  simpa only [he] using hh
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z263.z778
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ z4 data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ z4 data.Q →
      ∀ (eligible : ℕ → Prop) (K : ℝ) (site : ℤ) (a N : ℕ),
      Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |z58 (fun x : Fin N =>
          z723 data.Q S D eligible L K q ((a + x.val : ℤ) + site)) -
        (data.z404 B hB).average (fun x =>
          z723 data.Q S D eligible L K q (data.z435 x + site))| ≤
            2 * Real.exp (-(L ^ 9)) := by
  obtain ⟨A₁, hA₁, hd⟩ := hBr.z759
  obtain ⟨A₂, hA₂, hs⟩ := hBr.z777
  refine ⟨A₁ + A₂, by omega, ?_⟩
  filter_upwards [hd, hs, eventually_ge_atTop (1 : ℝ)] with L hd hs hL
  intro h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD eligible K site a N hN
  have hN₁ : Real.exp (L ^ A₁ / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_right A₁ A₂)) (by norm_num))).trans hN
  have hN₂ : Real.exp (L ^ A₂ / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_left A₂ A₁)) (by norm_num))).trans hN
  by_cases he : eligible q
  · let H := fun n : ℤ => z446 q * z508 S n *
        if (q : ℤ) ∣ n ∧ 400 * Real.log L < (z443 data.Q n : ℝ) then 1 else 0
    let G := fun n : ℤ => z446 q * z508 S n *
        if (q : ℤ) ∣ n ∧ z456 data.Q L n ∧
          K / L < z380 D z446 eligible (z445 data.Q) n
          then 1 else 0
    have hlog : 0 ≤ 400 * Real.log L := mul_nonneg (by norm_num) (Real.log_nonneg hL)
    have hH := hd h J M B data hB hpool hBL S data.Q hS subset_union_right hSL
      q hq hqdegree (400 * Real.log L) hlog le_rfl site a N hN₁
    have hG := hs h J M B data hB hpool hBL S hS hSL q hq hqdegree D hD eligible K site a N hN₂
    have hsplit (n : ℤ) : z723 data.Q S D eligible L K q n = H n + G n := by
      simp only [z723, he, ite_true, z725, mul_add, H, G]
    simp_rw [hsplit]
    have hu : z58 (fun x : Fin N => H ((a + x.val : ℤ) + site) +
        G ((a + x.val : ℤ) + site)) =
        z58 (fun x : Fin N => H ((a + x.val : ℤ) + site)) +
        z58 (fun x : Fin N => G ((a + x.val : ℤ) + site)) := by
      simp only [z58, sum_add_distrib, add_div]
    rw [hu, (data.z404 B hB).z525]
    calc
      _ = |(z58 (fun x : Fin N => H ((a + x.val : ℤ) + site)) -
          (data.z404 B hB).average (fun x => H (data.z435 x + site))) +
          (z58 (fun x : Fin N => G ((a + x.val : ℤ) + site)) -
          (data.z404 B hB).average (fun x => G (data.z435 x + site)))| := by
            congr 1
            ring
      _ ≤ _ := (abs_add_le _ _).trans (show _ ≤ 2 * Real.exp (-(L ^ 9)) by linarith [hH, hG])
  · simp only [z723, he, ite_false, z58, sum_const_zero,
      zero_div, (data.z404 B hB).z33, sub_self, abs_zero]
    positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma z779 {ι β : Type*} [Fintype β]
    (I : Finset ι) (μ : FiniteLaw β) (a N : ι → ℕ)
    (f : ι → ℤ → ℝ) (g : ι → β → ℝ) (ε : ι → ℝ)
    (h : ∀ i ∈ I, |z58 (fun x : Fin (N i) => f i (a i + x.val)) -
      μ.average (g i)| ≤ ε i) :
    |(∑ i ∈ I, z58 (fun x : Fin (N i) => f i (a i + x.val))) -
      μ.average (fun x => ∑ i ∈ I, g i x)| ≤ ∑ i ∈ I, ε i := by
  rw [μ.z167, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z780 {α ι : Type*} [Fintype α]
    (S : Finset ι) (f : ι → α → ℝ) :
    z58 (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, z58 (f i) := by
  unfold z58
  rw [sum_comm, sum_div]
noncomputable def z781 (P Q R : Finset ℕ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ) (eligible : ℤ → ℕ → ℕ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (d q : ℕ) (n : ℤ) : ℝ :=
  if eligible j d q then
    z446 q * z508 d.primeFactors n *
      if (q : ℤ) ∣ n ∧
        (¬z381 R z446 (z461 η (c d) j)
          (z445 Q) L K (z456 Q L) n ∨
        6 * W * d.primeFactors.card < (z443 P n : ℝ) ∨ bad j n)
        then 1 else 0
  else 0
lemma z782 (P Q R : Finset ℕ) (η : ℝ) (c : ℕ → ℝ)
    (L K W : ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d q : ℕ) (n : ℤ)
    (he : eligible j d q → z461 η (c d) j q) :
    z781 P Q R η c L K W eligible bad j d q n ≤
      z723 Q d.primeFactors R (z461 η (c d) j) L K q n +
      (if z461 η (c d) j q then z763 P d.primeFactors W q n else 0) +
      (if eligible j d q then z446 q * z508 d.primeFactors n *
        (if (q : ℤ) ∣ n ∧ bad j n then 1 else 0) else 0) := by
  have hw := mul_nonneg (z447 q) (z510 d.primeFactors n)
  by_cases h : eligible j d q
  · have hb := he h
    simp only [z781, h, hb, z723, z763, ite_true]
    simpa using z765 _ hw ((q : ℤ) ∣ n)
      (¬z381 R z446 (z461 η (c d) j)
        (z445 Q) L K (z456 Q L) n)
      (6 * W * d.primeFactors.card < (z443 P n : ℝ)) (bad j n)
  · simp only [z781, h, ite_false, add_zero]
    unfold z723 z763
    split_ifs <;> positivity
lemma z783 (P Q D R : Finset ℕ) (bins : Finset ℤ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (he : ∀ j ∈ bins, ∀ d ∈ D, ∀ q ∈ R,
      eligible j d q → z461 η (c d) j q)
    (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ) :
    (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, z58 (fun x : Fin (N j) =>
      z781 P Q R η c L K W eligible bad j d q ((a j + x.val : ℤ) + site j d q))) ≤
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, z58 (fun x : Fin (N j) =>
        z723 Q d.primeFactors R (z461 η (c d) j) L K q
          ((a j + x.val : ℤ) + site j d q))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (z461 η (c d) j),
        z58 (fun x : Fin (N j) =>
          z763 P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
        z58 (fun x : Fin (N j) =>
          z446 q * z508 d.primeFactors ((a j + x.val : ℤ) + site j d q) *
            if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧ bad j ((a j + x.val : ℤ) + site j d q)
              then 1 else 0)) := by
  have hi (j : ℤ) (pred : Prop) (f : Fin (N j) → ℝ) :
      z58 (fun x => if pred then f x else 0) =
        if pred then z58 f else 0 := by
    by_cases hp : pred <;> simp only [hp, ite_true, ite_false]
    simp only [z58, sum_const_zero, zero_div]
  have hs (j : ℤ) (hj : j ∈ bins) (d : ℕ) (hd : d ∈ D) (q : ℕ) (hq : q ∈ R) :=
    z603 (fun x : Fin (N j) =>
      z782 P Q R η c L K W eligible bad j d q
        ((a j + x.val : ℤ) + site j d q) (he j hj d hd q hq))
  have hadd (j : ℤ) (f g k : Fin (N j) → ℝ) :
      z58 (fun x => f x + g x + k x) =
        z58 f + z58 g + z58 k := by
    simp only [z58, sum_add_distrib, add_div]
  simp only [hadd, hi] at hs
  have hs' := sum_le_sum (fun j hj => sum_le_sum (fun d hd =>
    sum_le_sum (fun q hq => hs j hj d hd q hq)))
  simp only [sum_add_distrib] at hs'
  simpa only [sum_filter] using hs'
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z784 (d : ℕ) (n c : ℤ) :
    z508 d.primeFactors (n + (d : ℤ) * c) =
      z508 d.primeFactors n := by
  unfold z508
  apply prod_congr rfl
  intro p hp
  have hpd : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have hc : (p : ℤ) ∣ (d : ℤ) * c := dvd_mul_of_dvd_left hpd c
  have he : (p : ℤ) ∣ n + (d : ℤ) * c ↔ (p : ℤ) ∣ n := by
    constructor
    · intro hn
      simpa only [add_sub_cancel_right] using dvd_sub hn hc
    · intro hn
      exact dvd_add hn hc
  simp only [he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z785 (R : Finset ℕ) (u : ℕ → ℝ)
    (small large : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop)
    (hu : ∀ q ∈ R, 0 ≤ u q) (hsub : ∀ q ∈ R, small q → large q) (n : ℤ)
    (hk : z381 R u large g L K extra n) :
    z381 R u small g L K extra n := by
  refine ⟨?_, hk.2⟩
  apply le_trans _ hk.1
  unfold z380
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  intro q hq
  by_cases hs : small q ∧ (q : ℤ) ∣ n
  · have hl : large q ∧ (q : ℤ) ∣ n := ⟨hsub q hq hs.1, hs.2⟩
    rw [if_pos hs, if_pos hl]
  · simp only [hs, ite_false]
    split_ifs <;> first | exact hu q hq | exact le_rfl
lemma z786 (d q : ℕ) (n m : ℤ) :
    ‖(z446 q * z379 d.primeFactors n : ℝ) *
      z526 n * z526 m‖ ≤
      z446 q * z508 d.primeFactors n := by
  calc
    _ = |z446 q * z379 d.primeFactors n| *
        ‖z526 n‖ * ‖z526 m‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |z446 q * z379 d.primeFactors n| * 1 * 1 := by
      gcongr <;> exact z528 _
    _ ≤ _ := by
      rw [mul_one, mul_one, abs_mul, abs_of_nonneg (z447 q)]
      exact mul_le_mul_of_nonneg_left (z511 _ _)
        (z447 q)
noncomputable def z787 (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) : ℂ :=
  if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
      m = n + (h * q * d : ℕ) then
    (z446 q * z379 d.primeFactors n : ℝ) *
      z526 n * z526 m
  else 0
lemma z788 (z retained : ℂ) (B : ℝ) (gn gm : Prop)
    (hB : ‖z‖ ≤ B) (hret : retained = z ∨ retained = 0)
    (hgood : gn → gm → retained = z) :
    ‖z - retained‖ ≤ (if gn then 0 else B) + (if gm then 0 else B) := by
  have hB0 := (norm_nonneg z).trans hB
  by_cases hn : gn <;> by_cases hm : gm
  · simp only [hn, hm, ite_true, hgood hn hm, sub_self, norm_zero, add_zero, le_refl]
  all_goals
    rcases hret with rfl | rfl <;> simp only [hn, hm, ite_true, ite_false,
      sub_self, sub_zero, norm_zero, zero_add, add_zero] <;> linarith
lemma z789 {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (eligible : ℕ → ℕ → Prop) (L K W : ℝ) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (bad : ℤ → Prop) (d q : ℕ) (n m : ℤ) :
    z706 P R Q z446 eligible L K W
      (fun _ => z456 Q L) h gate (fun z => ¬bad z) d q n m =
        z787 R eligible h gate d q n m ∨
    z706 P R Q z446 eligible L K W
      (fun _ => z456 Q L) h gate (fun z => ¬bad z) d q n m = 0 := by
  unfold z706 z529 z787
  split_ifs <;> simp_all
lemma z790 {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → Prop) (j : ℤ) (d q : ℕ) (n m : ℤ)
    (hsub : ∀ r ∈ R, eligible d r → z461 η (c d) j r)
    (hn : z381 R z446 (z461 η (c d) j)
        (z445 Q) L K (z456 Q L) n ∧
      (z443 (z390 P) n : ℝ) ≤ 6 * W * J ∧ ¬bad n)
    (hm : z381 R z446 (z461 η (c d) j)
        (z445 Q) L K (z456 Q L) m ∧
      (z443 (z390 P) m : ℝ) ≤ 6 * W * J ∧ ¬bad m) :
    z706 P R Q z446 eligible L K W
      (fun _ => z456 Q L) h gate (fun z => ¬bad z) d q n m =
        z787 R eligible h gate d q n m := by
  have hkn := z785 R z446
    (eligible d) (z461 η (c d) j) (z445 Q) L K
    (z456 Q L) (fun r _ => z447 r) hsub n hn.1
  have hkm := z785 R z446
    (eligible d) (z461 η (c d) j) (z445 Q) L K
    (z456 Q L) (fun r _ => z447 r) hsub m hm.1
  have hdn : (z443 (univ.biUnion P) n : ℝ) ≤ 6 * W * J := hn.2.1
  have hdm : (z443 (univ.biUnion P) m : ℝ) ≤ 6 * W * J := hm.2.1
  by_cases hg : gate d n m
  · simp only [z706, z529, z787,
      hn.2.2, hm.2.2, hkn, hkm, hdn, hdm, hn.1.2, hm.1.2, hg,
      and_true, true_and, not_false_eq_true, ite_true]
    congr 1
    apply propext
    tauto
  · simp only [z706, z787, hg, false_and, ite_false]
lemma z791 {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d q : ℕ) (n : ℤ) (he : eligible j d q) (hq : (q : ℤ) ∣ n)
    (hd : d.primeFactors.card = J) :
    z781 (z390 P) Q R η c L K W eligible bad j d q n =
      if z381 R z446 (z461 η (c d) j)
          (z445 Q) L K (z456 Q L) n ∧
        (z443 (z390 P) n : ℝ) ≤ 6 * W * J ∧ ¬bad j n
      then 0 else z446 q * z508 d.primeFactors n := by
  have hf : (¬z381 R z446 (z461 η (c d) j)
      (z445 Q) L K (z456 Q L) n ∨
      6 * W * J < (z443 (z390 P) n : ℝ) ∨ bad j n) ↔
      ¬(z381 R z446 (z461 η (c d) j)
        (z445 Q) L K (z456 Q L) n ∧
        (z443 (z390 P) n : ℝ) ≤ 6 * W * J ∧ ¬bad j n) := by
    simp only [not_and_or, not_le, not_not]
  simp only [z781, he, hq, hd, ite_true, true_and, hf]
  split_ifs <;> simp_all
lemma z792 (P Q R : Finset ℕ) (η : ℝ) (c : ℕ → ℝ)
    (L K W : ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d q : ℕ) (n : ℤ) :
    0 ≤ z781 P Q R η c L K W eligible bad j d q n := by
  unfold z781
  split_ifs <;> first
    | exact le_rfl
    | exact mul_nonneg (mul_nonneg (z447 q)
        (z510 _ _)) (by norm_num)
theorem z793 {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (d q : ℕ) (n : ℤ)
    (hsub : ∀ r ∈ R, eligible j d r → z461 η (c d) j r)
    (hd : d.primeFactors.card = J) :
    ‖z787 R (eligible j) h gate d q n (n + (h * q * d : ℕ)) -
      z706 P R Q z446 (eligible j) L K W
        (fun _ => z456 Q L) h gate (fun z => ¬bad j z)
        d q n (n + (h * q * d : ℕ))‖ ≤
      z781 (z390 P) Q R η c L K W eligible bad j d q n +
      z781 (z390 P) Q R η c L K W eligible bad j d q
        (n + (h * q * d : ℕ)) := by
  let m := n + (h * q * d : ℕ)
  let z := z787 R (eligible j) h gate d q n m
  let r := z706 P R Q z446 (eligible j) L K W
    (fun _ => z456 Q L) h gate (fun z => ¬bad j z) d q n m
  have hop : r = z ∨ r = 0 := z789 P R Q (eligible j)
    L K W h gate (bad j) d q n m
  by_cases ha : gate d n m ∧ q ∈ R ∧ eligible j d q ∧ (q : ℤ) ∣ n
  · have hmdiv : (q : ℤ) ∣ m := by
      dsimp [m]
      apply dvd_add ha.2.2.2
      exact_mod_cast (show q ∣ h * q * d from dvd_mul_of_dvd_left (dvd_mul_left q h) d)
    have hw : z508 d.primeFactors m = z508 d.primeFactors n := by
      have he : (h * q * d : ℕ) = (d : ℤ) * ((h * q : ℕ) : ℤ) := by push_cast; ring
      change z508 d.primeFactors (n + (h * q * d : ℕ)) = _
      rw [he, z784]
    let good := fun t : ℤ =>
      z381 R z446 (z461 η (c d) j)
        (z445 Q) L K (z456 Q L) t ∧
      (z443 (z390 P) t : ℝ) ≤ 6 * W * J ∧ ¬bad j t
    have hz : ‖z‖ ≤ z446 q * z508 d.primeFactors n := by
      dsimp [z, z787]
      rw [if_pos ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, rfl⟩]
      exact z786 d q n m
    have hg : good n → good m → r = z :=
      fun hn hm => z790 P R Q η c L K W
        (eligible j) h gate (bad j) j d q n m hsub hn hm
    have hb := z788 z r
      (z446 q * z508 d.primeFactors n)
      (good n) (good m) hz hop hg
    have hcn := z791 P R Q η c L K W eligible bad j d q n
      ha.2.2.1 ha.2.2.2 hd
    have hcm := z791 P R Q η c L K W eligible bad j d q m
      ha.2.2.1 hmdiv hd
    change ‖z - r‖ ≤ _
    rw [hcn, hcm, hw]
    by_cases hn : good n <;> by_cases hm : good m
    all_goals
      dsimp only [good] at hn hm hb
      simpa only [hn, hm, ite_true, ite_false] using hb
  · have hz : z = 0 := by
      dsimp [z, z787]
      exact if_neg (fun hcond => ha ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1⟩)
    have hr : r = 0 := hop.elim (fun he => he.trans hz) id
    change ‖z - r‖ ≤ _
    rw [hz, hr, sub_self, norm_zero]
    exact add_nonneg
      (z792 (z390 P) Q R η c L K W eligible bad j d q n)
      (z792 (z390 P) Q R η c L K W eligible bad j d q m)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z794 (F G : ℕ → ℂ) (cost : ℕ → ℝ) (N : ℕ)
    (hb : ∀ n, ‖F n - G n‖ ≤ cost n) :
    ‖z9 F N / (N : ℂ) - z9 G N / (N : ℂ)‖ ≤
      z58 (fun x : Fin N => cost (x.val + 1)) := by
  rw [← sub_div]
  have he : z9 F N - z9 G N = z9 (fun n => F n - G n) N := by
    simp only [z9, sum_sub_distrib]
  rw [he, norm_div, Complex.norm_natCast]
  unfold z9 z58
  rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun x => cost (x + 1)) N]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum (fun n _ => hb (n + 1)))
noncomputable def z795 {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) : ℂ :=
  z9 (fun n => ∑ d ∈ z387 P, ∑ q ∈ R,
    z787 R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)
theorem z796 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (N : ℕ)
    (hsub : ∀ d ∈ z387 P, ∀ q ∈ R,
      eligible j d q → z461 η (c d) j q) :
    ‖z795 P R (eligible j) h gate N -
      z705 P R Q z446 (eligible j) L K W
        (fun _ => z456 Q L) h gate (fun z => ¬bad j z) N‖ ≤
      (∑ d ∈ z387 P, ∑ q ∈ R,
        z58 (fun x : Fin N => z781 (z390 P) Q R
          η c L K W eligible bad j d q ((x.val + 1 : ℕ) : ℤ))) +
      (∑ d ∈ z387 P, ∑ q ∈ R,
        z58 (fun x : Fin N => z781 (z390 P) Q R
          η c L K W eligible bad j d q (((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  rw [z709 P hprime hdisjoint]
  unfold z795
  have hb (n : ℕ) :
      ‖(∑ d ∈ z387 P, ∑ q ∈ R,
        z787 R (eligible j) h gate d q n ((n : ℤ) + (h * q * d : ℕ))) -
        (∑ d ∈ z387 P, ∑ q ∈ R,
        z706 P R Q z446 (eligible j) L K W
          (fun _ => z456 Q L) h gate (fun z => ¬bad j z)
          d q n ((n : ℤ) + (h * q * d : ℕ)))‖ ≤
      ∑ d ∈ z387 P, ∑ q ∈ R,
        (z781 (z390 P) Q R η c L K W eligible bad j d q n +
        z781 (z390 P) Q R η c L K W eligible bad j d q
          ((n : ℤ) + (h * q * d : ℕ))) := by
    simp only [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d hd
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q _
    exact z793 P R Q η c L K W eligible h gate bad j d q n
      (hsub d hd) (z396 P hprime hdisjoint hd).2.1
  have hp := z794 _ _ _ N hb
  apply hp.trans_eq
  have hadd (f g : Fin N → ℝ) : z58 (fun x => f x + g x) =
      z58 f + z58 g := by
    simp only [z58, sum_add_distrib, add_div]
  simp only [z780, hadd, sum_add_distrib]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z797 (h : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (d q : ℕ)
    (hd : d ∈ z387
      (z405 E (L ^ (199 / 200 : ℝ)) W (z366 W L)))
    (hq : q ∈ z398 (z140 E L) ⌊100 * Real.log L⌋₊) :
    (d, q) ∈ (z697 h E W L eligible hL hW hE).pairs ↔ eligible d q := by
  rw [z697, z411]
  simp only [hd, (mem_filter.mp hq).1, (mem_filter.mp hq).2, true_and]
lemma z798 (R : Finset ℕ) (u : ℕ → ℝ)
    (e f : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop)
    (hef : ∀ q ∈ R, e q ↔ f q) (n : ℤ) :
    z381 R u e g L K extra n ↔ z381 R u f g L K extra n := by
  have he : z380 R u e g n = z380 R u f g n := by
    unfold z380
    congr 1
    apply sum_congr rfl
    intro q hq
    simp only [hef q hq]
  simp only [z381, he]
lemma z799 {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (u : ℕ → ℝ) (e f : ℕ → ℕ → Prop) (L K W : ℝ)
    (extra : ℕ → ℤ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (keep : ℤ → Prop) (d q : ℕ) (n m : ℤ) (hq : q ∈ R)
    (hef : ∀ r ∈ R, e d r ↔ f d r) :
    z706 P R Q u e L K W extra h gate keep d q n m =
      z706 P R Q u f L K W extra h gate keep d q n m := by
  have hk := z798 R u (e d) (f d)
    (z445 Q) L K (extra d) hef
  simp only [z706, z529, hef q hq, hk]
  split_ifs <;> rfl
lemma z800 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (u : ℕ → ℝ) (e f : ℕ → ℕ → Prop) (L K W : ℝ)
    (extra : ℕ → ℤ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (keep : ℤ → Prop) (N : ℕ)
    (hef : ∀ d ∈ z387 P, ∀ q ∈ R, e d q ↔ f d q) :
    z705 P R Q u e L K W extra h gate keep N =
      z705 P R Q u f L K W extra h gate keep N := by
  rw [z709 P hprime hdisjoint,
    z709 P hprime hdisjoint]
  congr 2
  funext n
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro q hq
  exact z799 P R Q u e f L K W extra h gate keep
    d q n ((n : ℤ) + (h * q * d : ℕ)) hq (hef d hd)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z50.z801
    (hprime : z50) (E : Finset ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (_hL : 1 ≤ L) (η : ℝ), 0 < η →
      let J := z366 W L
      let P := z405 E (L ^ (199 / 200 : ℝ)) W J
      let V := ∏ j, z314 (P j)
      W ^ J ≤ V ∧
        z177 (z140 E L) * V / 2 ≤
          z359 (z387 P) (z140 E L) L η := by
  filter_upwards [hprime.z369 E W hW,
    hprime.z365 E] with L hs hm
  intro hL η hη
  dsimp only
  let J := z366 W L
  let P := z405 E (L ^ (199 / 200 : ℝ)) W J
  have hp : ∀ j, ∀ p ∈ P j, p.Prime := z407 _ _ _ _
  have hd : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    z408 _ _ _ _ (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hmass (j : Fin J) : W ≤ z314 (P j) := by
    simpa only [z393, P, z405] using (hs.2.2 j.val).2.1
  constructor
  · calc
      W ^ J = ∏ _j : Fin J, W := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by linarith) (fun j _ => hmass j)
  · have ht := (hm (z387 P) η hη (fun d hd =>
        z389 (Real.rpow_pos_of_pos (by linarith) _) hW
          (z367 W L (by linarith) hL) hd)).1
    rw [z388 P hp hd] at ht
    have he : (∏ j, ∑ p ∈ P j, 1 / (p : ℝ)) = ∏ j, z314 (P j) := by
      simp only [z393]
    rw [he] at ht
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z802 (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (N : ℕ) : ℂ :=
  let J := z366 W L
  let P := z405 E (L ^ (199 / 200 : ℝ)) W J
  let Qp := z140 E L
  let Q := z398 Qp ⌊100 * Real.log L⌋₊
  let data := z697 h E W L eligible hL hW hE
  let keep := fun z => ¬z301 h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  z705 P Q Qp z446 (fun d q => (d, q) ∈ data.pairs)
    L (Real.exp (4 * J)) W (fun _ => z456 Qp L)
    h (z703 h l b) keep N
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z803 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∑ d ∈ z387 P, z509 d.primeFactors) =
      (2 : ℝ) ^ J * ∏ j, z314 (P j) := by
  calc
    _ = ∑ d ∈ z387 P, (2 : ℝ) ^ J / d := by
      apply sum_congr rfl
      intro d hd
      have ha := z396 P hprime hdisjoint hd
      rw [z514 d ha.1, ha.2.1]
    _ = (2 : ℝ) ^ J * ∑ d ∈ z387 P, 1 / (d : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [z388 P hprime hdisjoint]; simp only [z393]
lemma z804 (Q D : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (hD : D ⊆ z4 Q) :
    (∑ q ∈ D, z446 q / (q : ℝ)) ≤ z177 Q := by
  rw [z207 Q hQ]
  apply sum_le_sum_of_subset_of_nonneg hD
  intro q _ _
  unfold z446
  positivity
lemma z805 {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (D : Finset ℕ) (hD : D ⊆ z387 P) :
    (∑ d ∈ D, z509 d.primeFactors) ≤
      (2 : ℝ) ^ J * ∏ j, z314 (P j) := by
  rw [← z803 P hprime hdisjoint]
  exact sum_le_sum_of_subset_of_nonneg hD (fun d _ _ => by
    unfold z509
    positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z50.z806
    (hP : z50) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M),
      data.Q = z140 E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (P : Fin J → Finset ℕ), z390 P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      ∀ (D : Finset ℕ), D ⊆ z387 P →
      ∀ (Q : Finset ℕ), Q ⊆ z4 data.Q →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K → ∀ site : ℤ,
      (data.z404 B hB).average (fun x => ∑ d ∈ D,
        z508 d.primeFactors (data.z435 x + site) *
          z719 data.Q Q bins η (c d) L K (data.z435 x + site)) /
            z177 data.Q ≤
      (2 : ℝ) ^ J * (∏ j, z314 (P j)) * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hP.z722 E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h J M B data hQ hB P hPeq hprime hdisjoint D hD Q hQsub bins η K c hη hηone hK site
  have heach (d : ℕ) (hmem : d ∈ D) :
      (data.z404 B hB).average (fun x =>
        z508 d.primeFactors (data.z435 x + site) *
          z719 data.Q Q bins η (c d) L K (data.z435 x + site)) /
            z177 data.Q ≤
      z509 d.primeFactors * (C / K + L ^ (-100 : ℝ)) := by
    have hd := z396 P hprime hdisjoint (hD hmem)
    exact hb η (c d) K h J M B data hQ hB site bins hη hηone hK Q hQsub
      d.primeFactors (hd.2.2.trans_eq hPeq)
  rw [(data.z404 B hB).z167, sum_div]
  calc
    _ ≤ ∑ d ∈ D, z509 d.primeFactors * (C / K + L ^ (-100 : ℝ)) :=
      sum_le_sum heach
    _ = (∑ d ∈ D, z509 d.primeFactors) * (C / K + L ^ (-100 : ℝ)) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (z805 P hprime hdisjoint D hD)
      (add_nonneg (div_nonneg hC.le hK.le) (Real.rpow_nonneg (by linarith) _))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma z807 (S : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ S, (n : ZMod p) = (m : ZMod p)) :
    z508 S n = z508 S m := by
  unfold z508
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
lemma z403.z808 {h J M : ℕ}
    (data : z403 h J M) (S R : Finset ℕ)
    (hS : S ⊆ data.P ∪ data.Q) (hR : R ⊆ z4 data.Q)
    (eligible : ℕ → Prop) (L K : ℝ) (q : ℕ) (hq : q ∈ z4 data.Q)
    (n m : ℤ)
    (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    z723 data.Q S R eligible L K q n =
      z723 data.Q S R eligible L K q m := by
  have hw := z807 S n m (fun p hp => hnm ⟨p, hS hp⟩)
  have hd := z441 data.Q q
    (z397 data.Q data.primeQ hq)
    (z7 data.Q data.primeQ hq) n m
    (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
  have hk := z466 data.Q data.primeQ R hR eligible L K n m
    (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
  simp only [z723, hw, hd, hk]
lemma z403.z809 {h J M B : ℕ}
    (data : z403 h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S R : Finset ℕ) (hS : S ⊆ data.P ∪ data.Q) (hR : R ⊆ z4 data.Q)
    (eligible : ℕ → Prop) (L K : ℝ) (q : ℕ) (hq : q ∈ z4 data.Q)
    (site : ℤ) :
    (data.z404 B hB).average (fun x =>
      z723 data.Q S R eligible L K q (data.z435 x + site)) =
    (data.z404 B hB).average (fun x =>
      z723 data.Q S R eligible L K q (data.z435 x)) :=
  data.z694 hB _
    (fun n m hnm => data.z808 S R hS hR eligible L K q hq n m hnm) site
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z263.z810
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (D : Finset ℕ),
      (∀ d ∈ D, d.primeFactors ⊆ data.P ∪ data.Q) →
      (∀ d ∈ D, (d.primeFactors.card : ℝ) ≤ L ^ 2) →
      ∀ (Q : Finset ℕ), Q ⊆ z4 data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ) (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      |(∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q, z58 (fun x : Fin (N j) =>
          z723 data.Q d.primeFactors Q (z461 η (c d) j) L K q
            ((a j + x.val : ℤ) + site j d q))) -
        (data.z404 B hB).average (fun x => ∑ d ∈ D,
          z508 d.primeFactors (data.z435 x) *
            z719 data.Q Q bins η (c d) L K (data.z435 x))| ≤
        2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z778
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL D hD hcard Q hQ hqdegree bins η K c site a N hN
  let I := bins ×ˢ (D ×ˢ Q)
  let f := fun (i : ℤ × (ℕ × ℕ)) (n : ℤ) =>
    z723 data.Q i.2.1.primeFactors Q (z461 η (c i.2.1) i.1)
      L K i.2.2 (n + site i.1 i.2.1 i.2.2)
  let g := fun (i : ℤ × (ℕ × ℕ)) (x : ↥(data.P ∪ data.Q) → Fin B) =>
    z723 data.Q i.2.1.primeFactors Q (z461 η (c i.2.1) i.1)
      L K i.2.2 (data.z435 x)
  have hs := z779 I (data.z404 B hB)
    (fun i => a i.1) (fun i => N i.1) f g (fun _ => 2 * Real.exp (-(L ^ 9))) (by
      intro i hi
      obtain ⟨hj, hdq⟩ := mem_product.mp hi
      obtain ⟨hd, hq⟩ := mem_product.mp hdq
      have hx := hb h J M B data hB hpool hBL i.2.1.primeFactors (hD _ hd) (hcard _ hd)
        i.2.2 (hQ hq) (hqdegree _ hq) Q hQ (z461 η (c i.2.1) i.1)
        K (site i.1 i.2.1 i.2.2) (a i.1) (N i.1) (hN _ hj)
      rw [data.z809 hB i.2.1.primeFactors Q (hD _ hd)
        hQ (z461 η (c i.2.1) i.1) L K i.2.2 (hQ hq)
          (site i.1 i.2.1 i.2.2)] at hx
      exact hx)
  have he : (∑ _i ∈ I, 2 * Real.exp (-(L ^ 9))) =
      2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
    simp only [sum_const, nsmul_eq_mul, I, card_product, Nat.cast_mul]
    ring
  rw [he] at hs
  simp only [I, sum_product, f, g] at hs
  have hmodel (x : ↥(data.P ∪ data.Q) → Fin B) :
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q,
        z723 data.Q d.primeFactors Q (z461 η (c d) j) L K q
          (data.z435 x)) =
      ∑ d ∈ D, z508 d.primeFactors (data.z435 x) *
        z719 data.Q Q bins η (c d) L K (data.z435 x) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    exact (z726 data.Q d.primeFactors Q bins η (c d) L K _).symm
  simpa only [hmodel] using hs
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z263.z811
    (hBr : z263) (hP : z50) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ E : Finset ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M),
      data.Q = z140 E L →
      ∀ (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), z390 P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) → (J : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ z387 P →
      ∀ (Q : Finset ℕ), Q ⊆ z4 data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η K : ℝ) (c : ℕ → ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q, z58 (fun x : Fin (N j) =>
        z723 data.Q d.primeFactors Q (z461 η (c d) j) L K q
          ((a j + x.val : ℤ) + site j d q))) / z177 data.Q ≤
        (2 : ℝ) ^ J * (∏ j, z314 (P j)) * (C / K + L ^ (-100 : ℝ)) +
          (2 * bins.card * D.card * Q.card * Real.exp (-(L ^ 9))) /
            z177 data.Q := by
  obtain ⟨A, hA, hc⟩ := hBr.z810
  refine ⟨A, hA, ?_⟩
  intro E
  obtain ⟨C, hC, hm⟩ := hP.z806 E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, hm] with L hc hm
  intro h J M B data hQ hB hpool hBL P hPeq hprime hdisjoint hJ D hD Q hQsub hqdegree
    bins η K c hη hηone hK site a N hN
  have hd (d : ℕ) (hd : d ∈ D) := z396 P hprime hdisjoint (hD hd)
  have he := hc h J M B data hB hpool hBL D
    (fun d hmem => ((hd d hmem).2.2.trans_eq hPeq).trans subset_union_left)
    (fun d hmem => by simpa only [(hd d hmem).2.1] using hJ)
    Q hQsub hqdegree bins η K c site a N hN
  have he' := (abs_le.mp he).2
  have hm' := hm h J M B data hQ hB P hPeq hprime hdisjoint D hD Q hQsub
    bins η K c hη hηone hK 0
  simp only [add_zero] at hm'
  have hS := z179 data.Q
  have hx := (div_le_div_iff_of_pos_right hS).mpr he'
  rw [sub_div] at hx
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma z813 (Q R : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (hR : R ⊆ z4 Q) (bins : Finset ℤ) (η c : ℝ) (hη : 0 < η) :
    (∑ j ∈ bins, ∑ q ∈ R.filter (z461 η c j),
      z446 q / (q : ℝ)) ≤ z177 Q := by
  simp only [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ R, z446 q / (q : ℝ) := by
      apply sum_le_sum
      intro q _
      exact z764 bins η c hη q _
        (div_nonneg (z447 q) (Nat.cast_nonneg q))
    _ ≤ _ := z804 Q R hQ hR
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem z263.z814
    (hBr : z263) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : z403 h J M)
        (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), z390 P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      ∀ W : ℝ, 10 ≤ W → (∀ j, z314 (P j) ≤ 2 * W) →
      (J : ℝ) ≤ L ^ 2 → 6 * W * J ≤ 400 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ z387 P →
      ∀ (Q : Finset ℕ), Q ⊆ z4 data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η : ℝ) (c : ℕ → ℝ), 0 < η →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q.filter (z461 η (c d) j),
        z58 (fun x : Fin (N j) =>
          z763 data.P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) ≤
      (2 : ℝ) ^ J * (∏ j, z314 (P j)) * z177 data.Q *
        Real.exp (-2 * W * J) +
          bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.z762
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL P hP hprime hdisjoint W hW hV hJ hTL D hD Q hQ
    hqdegree bins η c hη site a N hN
  have hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * J := by
    rw [← z393, ← hP, z395 P hdisjoint]
    calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => hV j)
      _ = _ := by simp; ring
  have ht (d : ℕ) (hd : d ∈ D) :
      (∑ j ∈ bins, ∑ q ∈ Q.filter (z461 η (c d) j),
        z58 (fun x : Fin (N j) =>
          z763 data.P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) ≤
      z509 d.primeFactors * Real.exp (-2 * W * J) * z177 data.Q +
        bins.card * Q.card * Real.exp (-(L ^ 9)) := by
    have ha := z396 P hprime hdisjoint (hD hd)
    have heach (j : ℤ) (hj : j ∈ bins) :
        (∑ q ∈ Q.filter (z461 η (c d) j),
          z58 (fun x : Fin (N j) =>
            z763 data.P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) ≤
        z509 d.primeFactors * Real.exp (-2 * W * J) *
          (∑ q ∈ Q.filter (z461 η (c d) j), z446 q / q) +
            Q.card * Real.exp (-(L ^ 9)) := by
      have hpoint (q : ℕ) (hq : q ∈ Q.filter (z461 η (c d) j)) :
          z58 (fun x : Fin (N j) =>
            z763 data.P d.primeFactors W q
              ((a j + x.val : ℤ) + site j d q)) ≤
            z446 q / q * z509 d.primeFactors *
              Real.exp (-2 * W * J) + Real.exp (-(L ^ 9)) := by
        have hx := hb h J M B data hB hpool hBL d.primeFactors (ha.2.2.trans_eq hP)
          (by simpa only [ha.2.1] using hJ) W hW (by simpa only [ha.2.1] using hTL)
          (by simpa only [ha.2.1] using hmass) q (hQ (mem_filter.mp hq).1)
          (hqdegree q (mem_filter.mp hq).1) (site j d q) (a j) (N j) (hN j hj)
        simpa only [z763, ha.2.1] using hx
      have hcard : ((Q.filter (z461 η (c d) j)).card : ℝ) ≤ Q.card := by
        exact_mod_cast card_filter_le Q (z461 η (c d) j)
      calc
        _ ≤ ∑ q ∈ Q.filter (z461 η (c d) j),
            (z446 q / q * z509 d.primeFactors *
              Real.exp (-2 * W * J) + Real.exp (-(L ^ 9))) := sum_le_sum hpoint
        _ = z509 d.primeFactors * Real.exp (-2 * W * J) *
              (∑ q ∈ Q.filter (z461 η (c d) j), z446 q / q) +
              (Q.filter (z461 η (c d) j)).card * Real.exp (-(L ^ 9)) := by
          simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          have he := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(L ^ 9))).le
          linarith
    calc
      _ ≤ ∑ j ∈ bins, (z509 d.primeFactors * Real.exp (-2 * W * J) *
            (∑ q ∈ Q.filter (z461 η (c d) j), z446 q / q) +
              Q.card * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = z509 d.primeFactors * Real.exp (-2 * W * J) *
            (∑ j ∈ bins, ∑ q ∈ Q.filter (z461 η (c d) j), z446 q / q) +
              bins.card * Q.card * Real.exp (-(L ^ 9)) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left
          (z813 data.Q Q data.primeQ hQ bins η (c d) hη)
          (show 0 ≤ z509 d.primeFactors * Real.exp (-2 * W * J) by
            unfold z509; positivity)
        linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ D, (z509 d.primeFactors * Real.exp (-2 * W * J) *
          z177 data.Q + bins.card * Q.card * Real.exp (-(L ^ 9))) := sum_le_sum ht
    _ = (∑ d ∈ D, z509 d.primeFactors) * Real.exp (-2 * W * J) *
          z177 data.Q + bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (z805 P hprime hdisjoint D hD)
          (Real.exp_pos (-2 * W * J)).le) (z179 data.Q).le
      nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z815 {h J M : ℕ} (data : z403 h J M)
    (s : ℕ) (D : Finset ℕ) (padding : ℕ → Finset ℕ) (site : ℕ → ℕ → ℤ) (n : ℤ) : ℝ :=
  ∑ d ∈ D, ∑ q ∈ padding d, z446 q *
    z508 d.primeFactors (n + site d q) *
      if (q : ℤ) ∣ n + site d q ∧
        z301 h s (fun d q => (d, q) ∈ data.pairs) (n + site d q) then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z816 (Q : Finset ℕ) (M : ℕ)
    (eligible : ℕ → ℕ → Prop) (d : ℕ) : Finset ℕ :=
  (z398 Q M).filter (eligible d)
end TPC
end OAI
namespace OAI
namespace TPC
lemma z817
    (F pad deg rare S V T α β δ ep ed er : ℝ)
    (hS : 1 ≤ S) (hV : 1 ≤ V) (hδ : 0 ≤ δ)
    (hF : F ≤ pad + deg + rare)
    (hpad : pad ≤ S * V * T * α + ep)
    (hdeg : deg ≤ S * V * T * β + ed)
    (hrare : rare ≤ δ + er) :
    F / (S * V) ≤ T * (α + β) + δ + (ep + ed + er) / (S * V) := by
  have hSV : 1 ≤ S * V := by nlinarith
  have hSVpos : 0 < S * V := by linarith
  have hrare' : δ ≤ S * V * δ := by nlinarith
  have hb : F ≤ S * V * (T * (α + β) + δ) + (ep + ed + er) := by nlinarith
  calc
    _ ≤ (S * V * (T * (α + β) + δ) + (ep + ed + er)) / (S * V) :=
      div_le_div_of_nonneg_right hb hSVpos.le
    _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hSVpos.ne']
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma z818 (L C b d q S V : ℝ)
    (hL : 4800 ≤ L) (hC : 0 ≤ C) (hCL : C + 104 ≤ L)
    (hb0 : 0 ≤ b) (hd0 : 0 ≤ d) (hq0 : 0 ≤ q)
    (hb : b ≤ Real.exp (C * Real.log L)) (hd : d ≤ Real.exp (2 * L))
    (hq : q ≤ Real.exp (100 * L ^ 2)) (hS : 1 ≤ S) (hV : 1 ≤ V) :
    ((3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9))) /
      (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcLog := mul_le_mul_of_nonneg_left hlog hC
  have hcL := mul_le_mul_of_nonneg_right hCL hL0
  have h101 := mul_le_mul_of_nonneg_right (show (101 : ℝ) ≤ L by linarith) (sq_nonneg L)
  have hp1 : C * Real.log L + 2 * L + 100 * L ^ 2 ≤ L ^ 3 := by nlinarith
  have hp2 : C * Real.log L + 101 * L ≤ L ^ 3 := by nlinarith
  have hprod : b * d * q ≤ Real.exp (L ^ 3) := by
    calc
      _ ≤ Real.exp (C * Real.log L) * Real.exp (2 * L) * Real.exp (100 * L ^ 2) :=
        mul_le_mul (mul_le_mul hb hd hd0 (Real.exp_pos _).le) hq hq0
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (C * Real.log L + 2 * L + 100 * L ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hp1
  have hother : b * Real.exp (101 * L) ≤ Real.exp (L ^ 3) := by
    calc
      _ ≤ Real.exp (C * Real.log L) * Real.exp (101 * L) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = Real.exp (C * Real.log L + 101 * L) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hp2
  have h34 : L ^ 3 + 3 ≤ L ^ 4 := by
    have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith) (pow_nonneg hL0 3)
    have hp : 3 ≤ L ^ 3 := (show (3 : ℝ) ≤ L by linarith).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hL1 (show 1 ≤ 3 by norm_num))
    nlinarith
  have hcoefficient : 3 * b * d * q + b * Real.exp (101 * L) ≤ Real.exp (L ^ 4) := by
    calc
      _ ≤ 4 * Real.exp (L ^ 3) := by nlinarith
      _ ≤ Real.exp 3 * Real.exp (L ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (3 : ℝ)]) (Real.exp_pos _).le
      _ = Real.exp (L ^ 3 + 3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr h34
  have hpower : L ^ 4 + L ≤ L ^ 9 := by
    have h45 : 2 * L ^ 4 ≤ L ^ 5 := by
      have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L by linarith) (pow_nonneg hL0 4)
      nlinarith
    have h59 : L ^ 5 ≤ L ^ 9 := pow_le_pow_right₀ hL1 (by norm_num)
    have h14 : L ≤ L ^ 4 := by
      have hh : L ^ 1 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      simpa only [pow_one] using hh
    linarith
  have hsmall : L ^ (9 / 10 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
      (show (9 / 10 : ℝ) ≤ 1 by norm_num)
  have hSV : 1 ≤ S * V := by nlinarith
  have hnonneg : 0 ≤ (3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9)) := by
    positivity
  calc
    _ ≤ (3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9)) :=
      div_le_self hnonneg hSV
    _ ≤ Real.exp (L ^ 4) * Real.exp (-(L ^ 9)) :=
      mul_le_mul_of_nonneg_right hcoefficient (Real.exp_pos _).le
    _ = Real.exp (L ^ 4 - L ^ 9) := by rw [← Real.exp_add]; congr 1
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
theorem z819 (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ b d q S V : ℝ,
      0 ≤ b → 0 ≤ d → 0 ≤ q →
      b ≤ Real.exp (C * Real.log L) → d ≤ Real.exp (2 * L) →
      q ≤ Real.exp (100 * L ^ 2) → 1 ≤ S → 1 ≤ V →
      ((3 * b * d * q + b * Real.exp (101 * L)) * Real.exp (-(L ^ 9))) /
        (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (max 4800 (C + 104))] with L hL
  intro b d q S V hb0 hd0 hq0 hb hd hq hS hV
  exact z818 L C b d q S V
    ((le_max_left _ _).trans hL) hC ((le_max_right _ _).trans hL)
    hb0 hd0 hq0 hb hd hq hS hV
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z820 (h : ℕ) (E : Finset ℕ) (W L η K : ℝ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop)
    (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ) : ℝ :=
  let J := z366 W L
  let P := z405 E (L ^ (199 / 200 : ℝ)) W J
  let Q := z140 E L
  let R := z398 Q ⌊100 * Real.log L⌋₊
  let bad := fun j n => z301 h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (z697 h E W L (eligible j) hL hW hE).pairs) n
  ∑ j ∈ bins, ∑ d ∈ z387 P, ∑ q ∈ R,
    z58 (fun x : Fin (N j) => z781 (z390 P) Q R
      η c L K W eligible bad j d q ((a j + x.val : ℤ) + site j d q))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def z821 (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (N : ℕ) : ℂ :=
  let J := z366 W L
  let P := z405 E (L ^ (199 / 200 : ℝ)) W J
  let R := z398 (z140 E L) ⌊100 * Real.log L⌋₊
  z795 P R eligible h (z703 h l b) N
lemma z822 (h l b : ℕ) (E : Finset ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (j : ℤ) (N : ℕ)
    (hbin : ∀ d q, eligible j d q → z461 η (c d) j q) :
    let J := z366 W L
    let P := z405 E (L ^ (199 / 200 : ℝ)) W J
    let Q := z140 E L
    let R := z398 Q ⌊100 * Real.log L⌋₊
    let bad := fun k n => z301 h ⌊L ^ (1 / 10 : ℝ)⌋₊
      (fun d q => (d, q) ∈ (z697 h E W L (eligible k) hL hW hE).pairs) n
    ‖z821 h l b E W L (eligible j) N -
      z802 h l b E W L (eligible j) hL hW hE N‖ ≤
      (∑ d ∈ z387 P, ∑ q ∈ R,
        z58 (fun x : Fin N => z781 (z390 P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q ((x.val + 1 : ℕ) : ℤ))) +
      (∑ d ∈ z387 P, ∑ q ∈ R,
        z58 (fun x : Fin N => z781 (z390 P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q
            (((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  dsimp only
  let J := z366 W L
  let P := z405 E (L ^ (199 / 200 : ℝ)) W J
  let Q := z140 E L
  let R := z398 Q ⌊100 * Real.log L⌋₊
  let bad := fun k n => z301 h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (z697 h E W L (eligible k) hL hW hE).pairs) n
  let active := fun d q => (d, q) ∈ (z697 h E W L (eligible j) hL hW hE).pairs
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := z407 _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := z408 _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)
  have hcongr := z800 P hp hd R Q z446
    active (eligible j) L (Real.exp (4 * J)) W (fun _ => z456 Q L)
    h (z703 h l b) (fun z => ¬bad j z) N
    (fun d hd q hq => z797 h E W L (eligible j) hL hW hE d q hd hq)
  change ‖z795 P R (eligible j) h (z703 h l b) N -
    z705 P R Q z446 active L (Real.exp (4 * J)) W
      (fun _ => z456 Q L) h (z703 h l b)
      (fun z => ¬bad j z) N‖ ≤ _
  rw [hcongr]
  exact z796 P hp hd R Q η c L (Real.exp (4 * J)) W
    eligible h (z703 h l b) bad j N (fun d _ q _ => hbin d q)
lemma z823 (n : ℕ) : (1 : ℤ) + n = ((n + 1 : ℕ) : ℤ) := by
  push_cast
  ring
lemma z824 (h l b : ℕ) (E : Finset ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (bins : Finset ℤ)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (hbin : ∀ j ∈ bins, ∀ d q, eligible j d q → z461 η (c d) j q)
    (hv : ∀ j ∈ bins, ‖v j‖ ≤ 1) :
    ‖(∑ j ∈ bins, v j * z821 h l b E W L (eligible j) (N j)) -
      (∑ j ∈ bins, v j * z802 h l b E W L (eligible j) hL hW hE (N j))‖ ≤
      z820 h E W L η (Real.exp (4 * z366 W L))
        hL hW hE bins c eligible (fun _ _ _ => 0) (fun _ => 1) N +
      z820 h E W L η (Real.exp (4 * z366 W L))
        hL hW hE bins c eligible (fun _ d q => (h * q * d : ℕ)) (fun _ => 1) N := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ bins, ‖z821 h l b E W L (eligible j) (N j) -
        z802 h l b E W L (eligible j) hL hW hE (N j)‖ := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
    _ ≤ ∑ j ∈ bins, _ := sum_le_sum (fun j hj =>
      z822 h l b E W L η hL hW hE c eligible j (N j) (hbin j hj))
    _ = _ := by
      simp only [z820, Nat.cast_one, z823,
        sum_add_distrib, add_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma z825 (L η : ℝ) (hL : 1 ≤ L)
    (hη : 0 < η) (hηone : η ≤ 1) :
    ((z350 L η).card : ℝ) ≤ 101 * L / η := by
  have hb := z353 L η (by linarith) hη
  have hratio : 1 ≤ L / η := (one_le_div hη).mpr (by linarith)
  have he : 101 * L / η = 100 * L / η + L / η := by ring
  rw [he]
  linarith
lemma z826 (L W : ℝ) (hL : 101 ≤ L) (hW : 1 ≤ W) :
    ((z350 L (Real.exp (-(z366 W L : ℝ)))).card : ℝ) ≤
      Real.exp (3 * Real.log L) := by
  have hLp : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hJ := z422 W L hW hLone
  have he : Real.exp (z366 W L) ≤ L := by
    simpa only [Real.exp_log hLp] using Real.exp_le_exp.mpr hJ
  have hη : Real.exp (-(z366 W L : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hb := z825 L (Real.exp (-(z366 W L : ℝ)))
    hLone (Real.exp_pos _) hη
  calc
    _ ≤ 101 * L / Real.exp (-(z366 W L : ℝ)) := hb
    _ = 101 * L * Real.exp (z366 W L) := by rw [Real.exp_neg]; field_simp
    _ ≤ 101 * L * L := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ L ^ 3 := by
      have hx := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
      nlinarith
    _ = _ := by
      rw [show 3 * Real.log L = (3 : ℕ) * Real.log L by norm_num,
        Real.exp_nat_mul, Real.exp_log hLp]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma z827 (L η X : ℝ) (hη : 0 < η) (hX : 0 ≤ X)
    (j : ℤ) (hj : j ∈ z350 L η) :
    X ≤ X * Real.exp ((j : ℝ) * η) := by
  have hj0 : (0 : ℝ) ≤ j := by
    exact_mod_cast ((z351 L η j hη).mp hj).1
  have he : 1 ≤ Real.exp ((j : ℝ) * η) := Real.one_le_exp (mul_nonneg hj0 hη.le)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hX
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def z828 (h l b : ℕ) [NeZero l] (X : ℝ) : ℂ :=
  z9 (fun n => z96 liouville l (b : ZMod l) n * liouville (n + h))
    ⌊X⌋₊ / (X : ℂ)
noncomputable def z829 (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    z821 h l b E W L (z468 L η j) ⌊T⌋₊
end TPC
end OAI
namespace OAI
namespace TPC
lemma z830 (L W C : ℝ) (J : ℕ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hC : 0 ≤ C)
    (hJ : 60 * (J : ℝ) ≤ Real.log L)
    (hr : Real.exp (-L ^ (9 / 10 : ℝ)) ≤ Real.exp (-(J : ℝ))) :
    (2 : ℝ) ^ J * (C / Real.exp (4 * J) + L ^ (-100 : ℝ) +
      Real.exp (-2 * W * J)) + 2 * Real.exp (-L ^ (9 / 10 : ℝ)) ≤
        (C + 4) * Real.exp (-(J : ℝ)) := by
  obtain ⟨_, hk, hl, hw⟩ := z424 L W J hL hW hJ
  have hc := mul_le_mul_of_nonneg_left hk hC
  have he : (2 : ℝ) ^ J * (C / Real.exp (4 * J)) =
      C * ((2 : ℝ) ^ J * Real.exp (-4 * (J : ℝ))) := by
    rw [show (4 : ℝ) * J = -(-4 * (J : ℝ)) by ring, Real.exp_neg]
    simp only [div_eq_mul_inv, inv_inv]
    ring
  rw [← he] at hc
  nlinarith
lemma z831 (L W X : ℝ) (A : ℕ)
    (hL : 1 ≤ L) (hW : 1 ≤ W) (hA : A ≠ 0)
    (hX : Real.exp (L ^ A) ≤ X) :
    1 / X ≤ Real.exp (-(z366 W L : ℝ)) := by
  have hXp : 0 < X := (Real.exp_pos _).trans_le hX
  have hJ := z422 W L hW hL
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpow : L ≤ L ^ A := le_self_pow₀ hL hA
  calc
    1 / X ≤ 1 / Real.exp (L ^ A) := one_div_le_one_div_of_le (Real.exp_pos _) hX
    _ = Real.exp (-(L ^ A)) := by rw [Real.exp_neg, one_div]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma z832 (J : ℕ) (hJ : 1 ≤ J) :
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
lemma z833 (Y T : ℝ) (hY : 2 ≤ Y) (hT : Real.exp Y ≤ T) :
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
lemma z834 (L X η : ℝ) (A : ℕ) (hL : 2 ≤ L)
    (hA : 1000 ≤ A) (hX : Real.exp (L ^ A) ≤ X) (hη : 0 < η)
    (j : ℤ) (hj : j ∈ z350 L η) :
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
    z833 _ _ hY
      (hX.trans (z827 L η X hη hXp.le j hj))⟩
theorem z835 (W : ℝ) (hW : 0 < W) :
    ∀ᶠ L : ℝ in atTop,
      2 ≤ L ∧ 1 ≤ z366 W L ∧
      0 < Real.exp (-(z366 W L : ℝ)) ∧
      Real.exp (-(z366 W L : ℝ)) < Real.log 2 ∧
      ∀ (A : ℕ), 1000 ≤ A → ∀ (X : ℝ), Real.exp (L ^ A) ≤ X →
        Real.exp (L ^ (1000 : ℝ)) ≤ X ∧
        ∀ j ∈ z350 L (Real.exp (-(z366 W L : ℝ))),
          Real.exp (L ^ A / 2) ≤
            (⌊X * Real.exp ((j : ℝ) * Real.exp (-(z366 W L : ℝ)))⌋₊ : ℝ) := by
  filter_upwards [z368 W hW, eventually_ge_atTop (2 : ℝ)]
    with L hJ hL
  refine ⟨hL, hJ, Real.exp_pos _, z832 _ hJ, ?_⟩
  intro A hA X hX
  have hLone : 1 ≤ L := by linarith
  have hpow : L ^ (1000 : ℝ) ≤ L ^ A := by
    rw [Real.rpow_ofNat]
    exact pow_le_pow_right₀ hLone hA
  refine ⟨(Real.exp_le_exp.mpr hpow).trans hX, ?_⟩
  intro j hj
  exact (z834 L X _ A hL hA hX (Real.exp_pos _) j hj).2
end TPC
end OAI
namespace OAI.TPC
open Finset Filter
open scoped Classical
theorem z263.deletion_of_rare
    (hBr : z263) (hP : z50) (hr0 : ∃A : ℕ, 1000 ≤ A ∧ ∀ (h : ℕ) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ (W C : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → z354 L η d q) →
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      let J := z366 W L
      let P := z405 E (L ^ (199 / 200 : ℝ)) W J
      let Q := z140 E L
      let M := ⌊100 * Real.log L⌋₊
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, z58 (fun x : Fin (N j) =>
        z815 (z697 h E W L (eligible j) hL (by linarith) hE)
          ⌊L ^ (1 / 10 : ℝ)⌋₊ (z387 P) (z816 Q M (eligible j))
            (site j) (a j + x.val))) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9))) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (h : ℕ) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ (W Cbins : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ Cbins),
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop),
      (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → z354 L η d q) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → z461 η (c d) j q) →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let J := z366 W L
      let P := z405 E (L ^ (199 / 200 : ℝ)) W J
      z820 h E W L η K hL (by linarith) hE bins c eligible site a N /
        (z177 (z140 E L) * ∏ j, z314 (P j)) ≤
        (2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
          2 * Real.exp (-L ^ (9 / 10 : ℝ)) := by
  obtain ⟨Ap, hAp, hp⟩ := hBr.z811 hP
  obtain ⟨Ad, hAd, hd⟩ := hBr.z814
  obtain ⟨Ar, hAr, hr⟩ := hr0
  let A := Ap + Ad + Ar
  refine ⟨A, by dsimp [A]; omega, ?_⟩
  intro h E hE W Cbins hW hC
  obtain ⟨Cp, hCp, hp⟩ := hp E
  have hr := hr h E hE W Cbins hW hC
  refine ⟨Cp, hCp, ?_⟩
  filter_upwards [hp, hd, hr, hP.z420 E W (by linarith),
    z819 Cbins hC, eventually_ge_atTop (4800 : ℝ)]
      with L hp hd hr hm herr hlarge
  intro hL η K hη hηone hK bins c eligible hbins helig hbin site a N hN
  dsimp only
  let J := z366 W L
  let P := z405 E (L ^ (199 / 200 : ℝ)) W J
  let Q := z140 E L
  let R := z398 Q ⌊100 * Real.log L⌋₊
  let D := z387 P
  let data := z697 h E W L (fun _ _ => False) hL (by linarith) hE
  let hB := z698 h E W L (fun _ _ => False) hL (by linarith) hE
  let bad := fun j n => z301 h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (z697 h E W L (eligible j) hL (by linarith) hE).pairs) n
  let S := z177 Q
  let V := ∏ j, z314 (P j)
  let pad := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, z58 (fun x : Fin (N j) =>
    z723 Q d.primeFactors R (z461 η (c d) j) L K q
      ((a j + x.val : ℤ) + site j d q))
  let deg := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (z461 η (c d) j),
    z58 (fun x : Fin (N j) =>
      z763 (z390 P) d.primeFactors W q ((a j + x.val : ℤ) + site j d q))
  let rare := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
    z58 (fun x : Fin (N j) => z446 q *
      z508 d.primeFactors ((a j + x.val : ℤ) + site j d q) *
        if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧ bad j ((a j + x.val : ℤ) + site j d q)
          then 1 else 0)
  have hN' (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hN j hj)
  have hprime : ∀ j, ∀ p ∈ P j, p.Prime := z407 _ _ _ _
  have hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    z408 _ _ _ _ (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hx := hm.2.2.1
    change 1 ≤ z314 data.P at hx
    rw [hempty] at hx
    norm_num [z314] at hx
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have ht := (z696 W L (by linarith) hL).1
    have hj : (J : ℝ) ≤ ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right J ⌊100 * Real.log L⌋₊
    have hl : Real.log L ≤ L :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact hj.trans (ht.trans (by nlinarith))
  have hR : R ⊆ z4 data.Q := filter_subset _ _
  have hdegree : ∀ q ∈ R, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    intro q hq
    have hx : (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) := by
      exact_mod_cast (mem_filter.mp hq).2
    exact hx.trans (z696 W L (by linarith) hL).2
  have hpad := hp h J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data rfl hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint hJ D subset_rfl R hR hdegree
      bins η K c hη hηone hK site a N (hN' Ap (by dsimp [A]; omega))
  have hdeg := hd h J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint W hW
      (fun j => (hm.2.1 j).2.1) hJ
      (by have ht := z418 W L (by linarith) hL; nlinarith [Real.log_nonneg hL])
      D subset_rfl R hR hdegree bins η c hη site a N (hN' Ad (by dsimp [A]; omega))
  have hrare := hr hL η hη hηone bins eligible helig hbins site a N
    (hN' Ar (by dsimp [A]; omega))
  have hrare' : rare ≤ Real.exp (-L ^ (9 / 10 : ℝ)) +
      bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
    simpa only [z815, z780, z816] using hrare
  have hS : 1 ≤ S := z659 Q
  have hV : 1 ≤ V := by
    apply one_le_prod
    intro j _
    exact (hm.2.1 j).1
  have hDcard : (D.card : ℝ) ≤ Real.exp (2 * L) := by
    have hc : D.card ≤ Fintype.card ((j : Fin J) → P j) := by
      exact (card_image_le).trans_eq card_univ
    have ht := z699 P hprime hdisjoint ⌊Real.exp (2 * L)⌋₊ (fun d =>
      z421 E _ W L J
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _) (by linarith)
        (z367 W L (by linarith) hL) (mem_image.mpr ⟨d, mem_univ _, rfl⟩))
    exact (show (D.card : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hc.trans ht).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have herror := herr bins.card D.card R.card S V (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hbins hDcard (z701 E L hL) hS hV
  have hsplit := z783 (z390 P) Q D R bins η c L K W
    eligible bad (fun j hj d _ q _ => hbin j hj d q) site a N
  have hpad' : pad ≤ S * V * (2 : ℝ) ^ J * (Cp / K + L ^ (-100 : ℝ)) +
      2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change pad / S ≤ (2 : ℝ) ^ J * V * (Cp / K + L ^ (-100 : ℝ)) +
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9))) / S at hpad
    have hx := (div_le_iff₀ (show 0 < S from z179 Q)).mp hpad
    rw [add_mul, div_mul_cancel₀ _ (show 0 < S from z179 Q).ne'] at hx
    nlinarith
  have hdeg' : deg ≤ S * V * (2 : ℝ) ^ J * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change deg ≤ ((2 : ℝ) ^ J * V) * S * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) at hdeg
    convert! hdeg using 1; ring
  have hn := z817
    (z820 h E W L η K hL (by linarith) hE bins c eligible site a N)
    pad deg rare S V ((2 : ℝ) ^ J) (Cp / K + L ^ (-100 : ℝ))
      (Real.exp (-2 * W * J)) (Real.exp (-L ^ (9 / 10 : ℝ)))
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)))
    hS hV (Real.exp_pos _).le hsplit hpad' hdeg' hrare'
  have heq :
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9))) /
        (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
    convert! herror using 1; ring
  change _ / (S * V) ≤ _
  linarith
end OAI.TPC
open Finset Filter OAI.TPC
open scoped Classical
set_option maxHeartbeats 920000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro hb hp
  have hBr : z263 := by
    obtain ⟨K,C,hK,hC,hmain⟩ := hb
    refine ⟨K,C,hK,hC,?_⟩
    intro n c
    apply hmain n c.eval c.depth c.size
    intro P h0 h1
    induction c with
    | literal i b => exact h0 i b
    | andGate v ih => exact (h1 _ (fun i => (v i).eval) (fun i => (v i).depth) (fun i => (v i).size) ih).1
    | orGate v ih => exact (h1 _ (fun i => (v i).eval) (fun i => (v i).depth) (fun i => (v i).size) ih).2
  have hP : z50 := hp
  have hz : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1.shifted_exists = (fun (h:ℕ) (E:Finset ℕ) (W L:ℝ) (u:ℕ→ℕ→Prop) (site:ℕ→ℕ→ℤ) (n:ℤ) =>
    let J := z366 W L
    let P := z405 E (L ^ (199 / 200 : ℝ)) W J
    let Q := z140 E L
    let M := ⌊100 * Real.log L⌋₊
    let S := z399 P Q M u
    ∑ d ∈ z387 P, ∑ q ∈ z816 Q M u d, z446 q *
      z508 d.primeFactors (n + site d q) *
        if (q : ℤ) ∣ n + site d q ∧
          z301 h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ S) (n + site d q) then 1 else 0) := by
    funext h E W L u site n
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1.shifted_exists h E W L u site n
      (@z4) rfl
      (@z43) rfl
      (@z45) rfl
      (@z48) rfl
      (@z133) rfl
      (@z138) rfl
      (@z139) rfl
      (@z140) rfl
      (@z272.flip) rfl
      (@z272.z273) rfl
      (@z272.divisor) rfl
      (@z278) rfl
      (@z282) rfl
      (@z289) rfl
      (@z293) rfl
      (@z294) rfl
      (@z296) rfl
      (@z297) rfl
      (@z298) rfl
      (@z299) rfl
      (@z300) rfl
      (@z301) rfl
      (@z366) rfl
      (@z387) rfl
      (@z398) rfl
      (@z399) rfl
      (@z405) rfl
      (@z446) rfl
      (@z508) rfl
      (@z816) rfl
  have hrepr : Classical.choose OMA.R_oeis_a349229_R1_H4_R1.binData_exists = (fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
    let J := z366 W L
    let P := z405 E (L ^ (199 / 200 : ℝ)) W J
    let Q := z140 E L
    (∑ j ∈ z350 L η, z829 h l b E W L η X j,
     z359 (z387 P) Q L η,
     z177 Q * ∏ i, z314 (P i))) := by
    funext h l b E W L η X
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1.binData_exists h l b E W L η X
      (@liouville) rfl
      (@z4) rfl
      (@z9) rfl
      (@z43) rfl
      (@z45) rfl
      (@z48) rfl
      (@z133) rfl
      (@z138) rfl
      (@z139) rfl
      (@z140) rfl
      (@z177) rfl
      (@z314) rfl
      (@z350) rfl
      (@z359) rfl
      (@z366) rfl
      (@z379) rfl
      (@z387) rfl
      (@z398) rfl
      (@z405) rfl
      (@z446) rfl
      (@z461) rfl
      (@z468) rfl
      (@z526) rfl
      (@z703) rfl
      (@z787) rfl
      (@z795) rfl
      (@z821) rfl
      (@z829) rfl
  have hr : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1.retained_exists = (fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
    let J := z366 W L
    let P := z405 E (L ^ (199 / 200 : ℝ)) W J
    let Qp := z140 E L
    let Q := z398 Qp ⌊100 * Real.log L⌋₊
    ∑ j ∈ z350 L η,
      let T := X * Real.exp ((j : ℝ) * η)
      let R := z399 P Qp ⌊100 * Real.log L⌋₊ (z468 L η j)
      let keep := fun z => ¬z301 h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ R) z
      ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
        z705 P Q Qp z446 (fun d q => (d, q) ∈ R)
          L (Real.exp (4 * J)) W (fun _ => z456 Qp L)
          h (z703 h l b) keep ⌊T⌋₊) := by
    funext h l b E W L η X
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1.retained_exists h l b E W L η X
      (@liouville) rfl
      (@z4) rfl
      (@z9) rfl
      (@z43) rfl
      (@z45) rfl
      (@z48) rfl
      (@z133) rfl
      (@z138) rfl
      (@z139) rfl
      (@z140) rfl
      (@z177) rfl
      (@z272.flip) rfl
      (@z272.z273) rfl
      (@z272.divisor) rfl
      (@z278) rfl
      (@z282) rfl
      (@z289) rfl
      (@z293) rfl
      (@z294) rfl
      (@z296) rfl
      (@z297) rfl
      (@z298) rfl
      (@z299) rfl
      (@z300) rfl
      (@z301) rfl
      (@z314) rfl
      (@z350) rfl
      (@z359) rfl
      (@z366) rfl
      (@z379) rfl
      (@z380) rfl
      (@z381) rfl
      (@z387) rfl
      (@z398) rfl
      (@z399) rfl
      (@z405) rfl
      (@z443) rfl
      (@z444) rfl
      (@z445) rfl
      (@z446) rfl
      (@z456) rfl
      (@z461) rfl
      (@z468) rfl
      (@z526) rfl
      (@z529) rfl
      (@z703) rfl
      (@z704) rfl
      (@z705) rfl
      (@z787) rfl
      (@z795) rfl
      (@z821) rfl
      (@z829) rfl
  try dsimp only
  rw [hz,hr,hrepr]
  intro hrare
  obtain ⟨A, hA, hd⟩ := z263.deletion_of_rare hBr hP hrare
  refine ⟨A,hA,?_⟩
  intro W hW
  have hWone : 1 ≤ W := by linarith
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
  obtain ⟨Cd, hCd, hd⟩ := hd h E hE W 3 hW (by norm_num)
  refine ⟨4*(Cd+4),by positivity,?_⟩
  filter_upwards [hd,
    hP.z801 E W hWone,
    z835 W (by linarith),
    z426 W hWone,
    eventually_ge_atTop (101 : ℝ)] with L hd hm hw hr hlarge
  intro X hX b
  have hL : 1 ≤ L := by linarith
  let J := z366 W L
  let η := Real.exp (-(J : ℝ))
  let P := z405 E (L ^ (199 / 200 : ℝ)) W J
  let Q := z140 E L
  let S := z177 Q
  let V := ∏ i, z314 (P i)
  let M := S * V
  let S₀ := z359 (z387 P) Q L η
  let bins := z350 L η
  let eligible := z468 L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let N := fun j : ℤ => ⌊T j⌋₊
  let v := fun j : ℤ => (N j : ℂ) / (T j : ℂ)
  let raw := ∑ j ∈ bins, v j * z821 h l b E W L (eligible j) (N j)
  let retained := ∑ j ∈ bins,
    v j * z802 h l b E W L (eligible j) hL hWone hE (N j)
  let cost := fun site => z820 h E W L η (Real.exp (4 * J))
    hL hWone hE bins (fun d => Real.log d) eligible site (fun _ => 1) N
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
    exact z467 (T j) (mul_pos hXpos (Real.exp_pos _))
  have he : ∀ j ∈ bins, ∀ d q, eligible j d q → z354 L η d q := by
    intro j hj d q hdq
    exact z470 L η hη j hj d q hdq
  have hb : ∀ j ∈ bins, ∀ d q, eligible j d q →
      z461 η (Real.log d) j q := by
    intro j _ d q hdq
    exact z469 L η j d q hdq
  have hbins : (bins.card : ℝ) ≤ Real.exp (3 * Real.log L) :=
    z826 L W hlarge hWone
  have hm' := hm hL η hη
  have hV : 1 ≤ V := (one_le_pow₀ hWone).trans hm'.1
  have hM : 0 < M := mul_pos (z179 Q) (by linarith)
  have hmass : M / 2 ≤ S₀ := hm'.2
  have hS₀ : 0 < S₀ := (half_pos hM).trans_le hmass
  have hdelete : ‖raw - retained‖ ≤ cost (fun _ _ _ => 0) +
      cost (fun _ d q => (h * q * d : ℕ)) :=
    z824 h l b E W L η hL hWone hE bins
      (fun d => Real.log d) eligible N v hb hv
  have hd' (site : ℤ → ℕ → ℕ → ℤ) : cost site / M ≤ (Cd + 4) * η := by
    have hx := hd hL η (Real.exp (4 * J)) hη hηone (Real.exp_pos _) bins
      (fun d => Real.log d) eligible hbins he hb site (fun _ => 1) N
      (hN A le_rfl)
    exact hx.trans (z830 L W Cd J hL hWone hCd.le
      (z425 L W hL hWone) hr)
  have hdel : ‖raw - retained‖ ≤ 2 * M * ((Cd + 4) * η) := by
    have h₁ := (div_le_iff₀ hM).mp (hd' (fun _ _ _ => 0))
    have h₂ := (div_le_iff₀ hM).mp (hd' (fun _ d q => (h * q * d : ℕ)))
    exact hdelete.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  refine ⟨hS₀,hM.le,hmass,?_⟩
  change ‖raw - retained‖ / S₀ ≤ 4 * (Cd+4) * η
  apply (div_le_iff₀ hS₀).mpr
  refine hdel.trans ?_
  calc
    _ = (M / 2) * (4 * (Cd + 4) * η) := by ring
    _ ≤ S₀ * (4 * (Cd + 4) * η) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := mul_comm _ _
