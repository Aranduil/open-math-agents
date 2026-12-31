import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1
import Mathlib
lemma Finset.sum_le_sum_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (i : α → β) (hi : Set.InjOn i s) (hs : s.image i ⊆ t)
    (h : ∀ x ∈ s, f x ≤ g (i x)) (hn : ∀ y ∈ t, y ∉ s.image i → 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs hn
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
namespace OAI
open Finset
namespace TPC
noncomputable def QaO {α β J : Type*} [DecidableEq β] [Fintype J]
    (F : α → J → β) (x : α) (y : β) : ℝ :=
  (∑ j, if F x j = y then (1 : ℝ) else 0) / Fintype.card J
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
lemma Qbt (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.average (fun x => f x * c) = μ.average f * c := by
  simp only [average, mul_assoc, sum_mul]
lemma average_comm (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → β → ℝ) :
    μ.average (fun x => ν.average (f x)) = ν.average (fun y => μ.average (fun x => f x y)) := by
  simp only [average, mul_sum]
  rw [sum_comm]
  congr 1
  funext y
  apply sum_congr rfl
  intro x _
  ring
lemma Qea (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 ≤ μ.average (fun x => f x ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := μ.weight) (g := fun x => μ.weight x * f x ^ 2)
    (r := fun x => μ.weight x * f x)
    (fun x _ => μ.nonneg x)
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  simpa only [average, μ.total, one_mul] using h
lemma Qd9 (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 = μ.average (fun x => μ.average (fun y => f x * f y)) := by
  simp only [average, pow_two, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring
theorem QeF (μ : FiniteLaw α) (ν : FiniteLaw β)
    (E : α → β → Prop) (D : α → β → β → Prop)
    (hD : ∀ c y z, E c y → E c z → D c y z) :
    (μ.average (fun c => ν.probability (E c))) ^ 2 ≤
      μ.average (fun c => ν.average (fun y => ν.probability (D c y))) := by
  classical
  apply (μ.Qea _).trans
  apply μ.average_mono
  intro c
  rw [probability, ν.Qd9]
  apply ν.average_mono
  intro y
  apply ν.average_mono
  intro z
  by_cases hy : E c y <;> by_cases hz : E c z
  · simp [hy, hz, hD c y z hy hz]
  · simp [hy, hz]; split_ifs <;> norm_num
  · simp [hy, hz]; split_ifs <;> norm_num
  · simp [hy, hz]; split_ifs <;> norm_num
noncomputable def product (μ : FiniteLaw α) (ν : FiniteLaw β) : FiniteLaw (α × β) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, μ.total, ν.total]
lemma average_product (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α × β → ℝ) :
    (μ.product ν).average f = μ.average (fun x => ν.average (fun y => f (x, y))) := by
  simp only [average, product, Fintype.sum_prod_type, mul_sum, mul_assoc]
noncomputable def independent [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma QaW [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qbk (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num
lemma Qbj (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
  classical
  apply (μ.average_mono (g := fun _ => 1) ?_).trans_eq (μ.average_const 1)
  intro x
  split_ifs <;> norm_num
lemma QeD (μ : FiniteLaw α) (E : α → Prop) (a : ℝ)
    (ha : 0 ≤ a) (hatom : ∀ x, μ.weight x ≤ a)
    (hunique : ∀ x y, E x → E y → x = y) : μ.probability E ≤ a := by
  classical
  by_cases he : ∃ x, E x
  · obtain ⟨x, hx⟩ := he
    have hE (y : α) : E y ↔ y = x := ⟨fun hy => hunique y x hy hx, fun hy => hy ▸ hx⟩
    simpa [probability, average, hE] using hatom x
  · have hE (x : α) : ¬ E x := fun hx => he ⟨x, hx⟩
    simpa [probability, average, hE] using ha
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace FiniteLaw
lemma QbX {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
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
open scoped Classical
theorem FiniteLaw.Qa0 {A I : Type*} [Fintype A] [Fintype I]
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
def joinCoordinates (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
omit [Fintype ι] in
@[simp] lemma QbR (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : S) : joinCoordinates S x y i = x i := by simp [joinCoordinates, i.property]
omit [Fintype ι] in
@[simp] lemma Qdx (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : {i // i ∉ S}) : joinCoordinates S x y i = y i := by simp [joinCoordinates, i.property]
namespace FiniteLaw
variable [Fintype A]
lemma Qbf (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (independent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold probability
  calc
    _ = (independent μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (independent μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := QaW μ (fun i x => if E i x then 1 else 0)
lemma Qds (μ : ι → FiniteLaw A) (S : Finset ι)
    (x : S → A) (y : {i // i ∉ S} → A) :
    (independent μ).weight (joinCoordinates S x y) =
      (independent (fun i : S => μ i)).weight x *
      (independent (fun i : {i // i ∉ S} => μ i)).weight y := by
  change (∏ i, (μ i).weight (joinCoordinates S x y i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [QbR, Qdx, independent]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
lemma Qdk (μ : ι → FiniteLaw A) (S : Finset ι) (f : (ι → A) → ℝ) :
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
      simp only [Qds, average, mul_sum]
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
lemma QbO [DecidableEq ι] (μ : ι → FiniteLaw α)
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
  rw [he, Qbf μ (fun i x => g i x = y i)]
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def booleanCount {ι : Type*} [Fintype ι] (a : ι → Bool) : ℝ :=
  ∑ i, if a i then 1 else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QbN {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] (μ : ι → FiniteLaw A) (i : ι) (f : A → ℝ) :
    (FiniteLaw.independent μ).average (fun x => f (x i)) = (μ i).average f := by
  have hh := FiniteLaw.QaW μ (fun j x => if j = i then f x else 1)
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
lemma Qai {n : ℕ} (f : BooleanCube n → ℝ) (c : ℝ) :
    cubeAverage (fun x => c * f x) = c * cubeAverage f := by
  simp only [cubeAverage, ← Finset.mul_sum, mul_div_assoc]
@[simp] lemma QaJ {n : ℕ} (c : ℝ) :
    cubeAverage (fun _ : BooleanCube n => c) = c := by
  simp [cubeAverage, Finset.sum_const]
lemma cubeAverage_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BooleanCube n → ℝ) :
    cubeAverage (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cubeAverage (f i) := by
  simp only [cubeAverage, Finset.sum_div]
  rw [Finset.sum_comm]
lemma Qao {n : ℕ} {f g : BooleanCube n → ℝ}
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
lemma QbB {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n)
    (hf : ∀ x, f (flipBit i x) = -f x) : cubeAverage f = 0 := by
  have hsum : (∑ x, f (flipBit i x)) = ∑ x, f x :=
    (flipBit i).sum_comp f
  simp_rw [hf] at hsum
  rw [Finset.sum_neg_distrib] at hsum
  have hz : (∑ x, f x) = 0 := by linarith
  simp [cubeAverage, hz]
lemma Qbb {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    cubeAverage (walsh S) = 0 := by
  obtain ⟨i, hi⟩ := hS
  apply QbB _ i
  intro x
  simp [walsh_flipBit, hi]
lemma QaR {n : ℕ} (S T : Finset (Fin n)) :
    cubeAverage (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  classical
  by_cases hST : S = T
  · subst T; simp
  · rw [if_neg hST]
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      simpa only [Finset.ext_iff, not_forall] using hST
    obtain ⟨i, hi⟩ := hex
    apply QbB _ i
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
noncomputable def Qac {n : ℕ} (f : BooleanCube n → ℝ)
    (S : Finset (Fin n)) : ℝ := cubeAverage (fun x => f x * walsh S x)
noncomputable def Qax {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : ℝ :=
  ∑ S ∈ lowWalshSets n t, Qac f S * walsh S x
noncomputable def lowWalshMass {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) : ℝ :=
  ∑ S ∈ lowWalshSets n t, |Qac f S|
lemma QcK {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (Qax f t) = 0 := by
  change cubeAverage (fun x => ∑ S ∈ lowWalshSets n t, Qac f S * walsh S x) = 0
  rw [cubeAverage_sum]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Qai, Qbb (mem_filter.mp hS).2.1, mul_zero]
lemma QbV {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (x : BooleanCube n) : |Qax f t x| ≤ lowWalshMass f t := by
  unfold Qax lowWalshMass
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  simp
lemma QdB {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    cubeAverage (fun x => Qax f t x * walsh S x) = Qac f S := by
  simp only [Qax, Finset.sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, Qai, QaR]
  simp [hS]
noncomputable def Qau {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (x : BooleanCube n) : ℝ :=
  (f x - Qax f t x + a) / (1 + a)
lemma QcH {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    ∀ x, 0 ≤ Qau f t a x := by
  intro x
  apply div_nonneg _ (by linarith)
  have hH := (le_abs_self (Qax f t x)).trans
    ((QbV f t x).trans hmass)
  linarith [hf x]
lemma QbA {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : cubeAverage f = 1) (ha : 0 ≤ a) :
    cubeAverage (Qau f t a) = 1 := by
  have hden : 1 + a ≠ 0 := by linarith
  unfold Qau
  simp only [div_eq_mul_inv]
  simp_rw [mul_comm _ (1 + a)⁻¹]
  rw [Qai, cubeAverage_add, cubeAverage_sub,
    hf, QcK, QaJ]
  field_simp
  ring
lemma QcG {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (S : Finset (Fin n)) (hS : S ∈ lowWalshSets n t) :
    Qac (Qau f t a) S = 0 := by
  unfold Qac Qau
  have heq : (fun x => (f x - Qax f t x + a) / (1 + a) * walsh S x) =
      fun x => (1 + a)⁻¹ *
        ((f x * walsh S x - Qax f t x * walsh S x) + a * walsh S x) := by
    funext x
    ring
  rw [heq, Qai, cubeAverage_add, cubeAverage_sub,
    QdB f t S hS, Qai,
    Qbb (mem_filter.mp hS).2.1]
  change (1 + a)⁻¹ * (Qac f S - Qac f S + a * 0) = 0
  ring
theorem QcJ {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    cubeAverage (fun x => |Qau f t a x - f x|) / 2 ≤ 3 * a / 2 := by
  have hden : 0 < 1 + a := by linarith
  have hpoint (x : BooleanCube n) :
      |Qau f t a x - f x| ≤ a * (2 + f x) := by
    have hdiff : Qau f t a x - f x =
        (-Qax f t x + a * (1 - f x)) / (1 + a) := by
      unfold Qau
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hden]
    apply (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1 + a)).trans
    have hH := (QbV f t x).trans hmass
    have hF : |1 - f x| ≤ 1 + f x := by
      rw [abs_le]
      constructor <;> linarith [hf x]
    calc
      |-Qax f t x + a * (1 - f x)| ≤
          |Qax f t x| + a * |1 - f x| := by
        simpa [abs_mul, abs_of_nonneg ha] using
          abs_add_le (-Qax f t x) (a * (1 - f x))
      _ ≤ a + a * (1 + f x) := add_le_add hH (mul_le_mul_of_nonneg_left hF ha)
      _ = a * (2 + f x) := by ring
  have hav := Qao hpoint
  rw [Qai, cubeAverage_add, QaJ, hmean] at hav
  linarith
noncomputable def cubePattern {n : ℕ} (S : Finset (Fin n))
    (z x : BooleanCube n) : ℝ := if ∀ i ∈ S, x i = z i then 1 else 0
lemma QcO {n : ℕ} (S : Finset (Fin n))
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
lemma QbC {n : ℕ} (g : BooleanCube n → ℝ)
    (S : Finset (Fin n)) (z : BooleanCube n) (hmean : cubeAverage g = 1)
    (hcoeff : ∀ T ⊆ S, T.Nonempty → Qac g T = 0) :
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card := by
  have hsum : (∑ T ∈ S.powerset, walsh T z * Qac g T) = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simpa [Qac] using hmean
    · intro T hT hne
      rw [hcoeff T (mem_powerset.mp hT) (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
    · simp
  have hscale : (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) = 1 := by
    calc
      (2 : ℝ) ^ S.card * cubeAverage (fun x => g x * cubePattern S z x) =
          cubeAverage (fun x => (2 : ℝ) ^ S.card * (g x * cubePattern S z x)) :=
        (Qai _ _).symm
      _ = cubeAverage (fun x => ∑ T ∈ S.powerset,
          walsh T z * (g x * walsh T x)) := by
        congr 1
        funext x
        rw [mul_left_comm, QcO, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = ∑ T ∈ S.powerset, walsh T z * Qac g T := by
        rw [cubeAverage_sum]
        apply Finset.sum_congr rfl
        intro T hT
        exact Qai _ _
      _ = 1 := hsum
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))).mpr
  nlinarith only [hscale]
def Qag {n : ℕ} (g : BooleanCube n → ℝ) (t : ℕ) : Prop :=
  ∀ (S : Finset (Fin n)), S.card ≤ t → ∀ z : BooleanCube n,
    cubeAverage (fun x => g x * cubePattern S z x) = 1 / (2 : ℝ) ^ S.card
lemma QcI {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (a : ℝ) (hmean : cubeAverage f = 1) (ha : 0 ≤ a) :
    Qag (Qau f t a) t := by
  intro S hS z
  apply QbC _ S z (QbA f t a hmean ha)
  intro T hTS hT
  apply QcG
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ T,
    hT, (Finset.card_le_card hTS).trans hS⟩
theorem Qc7 {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : cubeAverage f = 1)
    (ha : 0 ≤ a) (hmass : lowWalshMass f t ≤ a) :
    (∀ x, 0 ≤ Qau f t a x) ∧
      cubeAverage (Qau f t a) = 1 ∧
      Qag (Qau f t a) t ∧
      cubeAverage (fun x => |Qau f t a x - f x|) / 2 ≤ 3 * a / 2 :=
  ⟨QcH f t a hf ha hmass,
    QbA f t a hmean ha,
    QcI f t a hmean ha,
    QcJ f t a hf hmean ha hmass⟩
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
lemma Qb5 {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    |c.indicator x - 1 / 2| = (1 / 2 : ℝ) := by
  unfold indicator
  cases c.eval x <;> norm_num
end AC0Circuit
def Qa3 : Prop :=
  ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ (n : ℕ) (c : AC0Circuit n), c.depth ≤ 22 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
      (K : ℝ) * (Real.log ((c.size : ℝ) / ε)) ^ C ≤ (t : ℝ) →
      ∀ g : BooleanCube n → ℝ, (∀ x, 0 ≤ g x) → cubeAverage g = 1 →
        Qag g t →
        |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤ ε
lemma Qb6 {n : ℕ} (f : BooleanCube n → ℝ) :
    |cubeAverage f| ≤ cubeAverage (fun x => |f x|) := by
  unfold cubeAverage
  rw [abs_div, show |(Fintype.card (BooleanCube n) : ℝ)| =
    (Fintype.card (BooleanCube n) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
lemma QcD {n : ℕ} (c : AC0Circuit n)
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
    rw [hpoint, cubeAverage_sub, cubeAverage_sub, Qai, hzero]
    ring
  rw [heq]
  apply (Qb6 _).trans
  have hpoint : (fun x => |(f x - g x) * (c.indicator x - 1 / 2)|) =
      (fun x => (1 / 2 : ℝ) * |f x - g x|) := by
    funext x
    rw [abs_mul, c.Qb5]
    ring
  rw [hpoint, Qai]
  exact le_of_eq (by ring)
theorem Qa3.Qez (hBraverman : Qa3) :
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
  let g := Qau f t a
  have hcorr := Qc7 f t a hf hmean ha hmass
  have hBrav := hbound n c hdepth ε hε hεmax t ht g hcorr.1 hcorr.2.1 hcorr.2.2.1
  have hTV := QcD c f g (hmean.trans hcorr.2.1.symm)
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
open scoped Classical
namespace FiniteLaw
lemma Qdj {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype A]
    (μ : ι → FiniteLaw A) (S : Finset ι) (f : (S → A) → ℝ) :
    (independent μ).average (fun x => f (fun i : S => x i)) =
      (independent (fun i : S => μ i)).average f := by
  rw [Qdk μ S]
  simp only [QbR, average_const]
end FiniteLaw
namespace ProhibitedPrimeFamily
end ProhibitedPrimeFamily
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
lemma Qdi {ι α : Type*} [Fintype ι] [DecidableEq ι]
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
    _ = ∏ k, (μ k).average (F k) := QaW μ F
    _ = _ := by simp only [hm, prod_mul_distrib]; simp
end FiniteLaw
lemma QaT (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (booleanLaw q hq0 hq1).average (fun b => if b then (1 : ℝ) else 0) = q := by
  simp [booleanLaw, FiniteLaw.average]
lemma Qdl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      booleanCount = ∑ i, q i := by
  rw [show booleanCount = (fun a : ι → Bool => ∑ i, if a i then (1 : ℝ) else 0) from rfl,
    FiniteLaw.average_sum]
  apply sum_congr rfl
  intro i _
  rw [FiniteLaw.QbN
    (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
    (fun b => if b then (1 : ℝ) else 0), QaT]
lemma Qdm {ι : Type*} [Fintype ι] [DecidableEq ι]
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
      rw [FiniteLaw.QbN
        (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
        (fun b => if b then (1 : ℝ) else 0), QaT]
      nlinarith [sq_nonneg (q i)]
    · simp only [hij, ite_false, add_zero]
      exact le_of_eq ((FiniteLaw.Qdi
        (fun i => booleanLaw (q i) (hq0 i) (hq1 i)) i j hij
        (fun b => if b then (1 : ℝ) else 0) (fun b => if b then (1 : ℝ) else 0)).trans
          (by rw [QaT, QaT]))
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
end TPC
end OAI
namespace OAI
open Finset
namespace TPC
def Qbg (s Q : ℕ) : Fin s × Fin Q ≃ Fin Q × Fin s :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm s Q)).trans finProdFinEquiv.symm)
def jitterCode {s Q : ℕ} (r : Fin s) (j : Fin Q) : Fin Q :=
  (Qbg s Q (r, j)).1
lemma jitterCode_val {s Q : ℕ} (r : Fin s) (j : Fin Q) :
    (jitterCode r j).val = (j.val + Q * r.val) / s := rfl
lemma jitterCode_sum (s Q : ℕ) (F : Fin Q → ℝ) :
    (∑ r : Fin s, ∑ j : Fin Q, F (jitterCode r j)) =
      (s : ℝ) * ∑ k : Fin Q, F k := by
  rw [← Fintype.sum_prod_type']
  change (∑ x : Fin s × Fin Q,
    (fun y : Fin Q × Fin s => F y.1) (Qbg s Q x)) = _
  rw [(Qbg s Q).sum_comp (fun y : Fin Q × Fin s => F y.1),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
lemma Qdv {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) :
    (∑ r : Fin s, (1 / (s : ℝ)) * QaO (@jitterCode s Q) r k) =
      1 / (Q : ℝ) := by
  let : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold QaO
  rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [jitterCode_sum s Q (fun z => if z = k then (1 : ℝ) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.card_fin]
  field_simp
def jitterDecode {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (k : Fin Q) : Fin s :=
  ⟨s * k.val / Q, (Nat.div_lt_iff_lt_mul hQ).mpr
    (Nat.mul_lt_mul_of_pos_left k.isLt hs)⟩
lemma Qdw {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q)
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
theorem QeC {s Q : ℕ} (hs : 0 < s) (hQ : 0 < Q) (r : Fin s) :
    (∑ j : Fin Q, if jitterDecode hs hQ (jitterCode r j) ≠ r then (1 : ℝ) else 0) /
        (Q : ℝ) ≤ (s : ℝ) / Q := by
  let E : Finset (Fin Q) := Finset.univ.filter
    (fun j => jitterDecode hs hQ (jitterCode r j) ≠ r)
  have hsmall (j : E) : j.val.val < s := by
    have he := (Finset.mem_filter.mp j.property).2
    by_contra h
    exact he (Qdw hs hQ r j.val (Nat.le_of_not_gt h))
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
@[simp] lemma Qeu {s B : ℕ} (hs : 0 < s) (r : Fin s) (j : Fin (2 ^ B)) :
    decodeBits hs (jitterBits r j) = jitterDecode hs (by positivity) (jitterCode r j) := by
  simp [decodeBits, jitterBits]
lemma QeB {s B : ℕ} (hs : 0 < s) (x : BooleanCube B) :
    (∑ r : Fin s, (1 / (s : ℝ)) * QaO (@jitterBits s B) r x) =
      1 / (2 ^ B : ℕ) := by
  have heq (r : Fin s) : QaO (@jitterBits s B) r x =
      QaO (@jitterCode s (2 ^ B)) r ((binaryCellEquiv B).symm x) := by
    unfold QaO
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have heq : jitterBits r j = x ↔ jitterCode r j = (binaryCellEquiv B).symm x := by
      change binaryCellEquiv B (jitterCode r j) = x ↔ _
      exact (binaryCellEquiv B).eq_symm_apply.symm
    simp only [heq]
  simp_rw [heq]
  exact Qdv hs (by positivity) _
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
lemma Qb3 {n m d : ℕ} (σ : Fin n → Bool → AC0Circuit m)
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
lemma QbT {n : ℕ} (i : Fin n) (positive : Bool) (x : BooleanCube n) :
    (.literal i positive : AC0Circuit n).eval x = true ↔ x i = positive := by
  cases h : x i <;> cases positive <;> simp [eval, h]
lemma Qbs {n B : ℕ} (v : Fin B → Fin n)
    (z : BooleanCube B) (x : BooleanCube n) :
    (assignmentTerm v z).eval x = true ↔ (fun i => x (v i)) = z := by
  change (decide (∀ i : Fin B, (.literal (v i) (z i) : AC0Circuit n).eval x = true) = true) ↔ _
  constructor
  · intro h
    funext i
    exact (QbT (v i) (z i) x).mp ((of_decide_eq_true h) i)
  · intro h
    apply decide_eq_true
    intro i
    exact (QbT (v i) (z i) x).mpr (congrFun h i)
@[simp] lemma QbI (n : ℕ) (x : BooleanCube n) :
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
    · have heq := (Qbs v (binaryCellEquiv B k) x).mp hk
      rwa [heq]
    · simp only [QbI, Bool.false_eq_true] at hk
  · intro hF
    refine ⟨(binaryCellEquiv B).symm (fun i => x (v i)), ?_⟩
    simp only [Equiv.apply_symm_apply, hF, ite_true]
    exact (Qbs v _ x).mpr rfl
lemma Qcb {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).depth = 1 := by simp [assignmentTerm, depth]
lemma Qcc {n B : ℕ} (v : Fin B → Fin n) (z : BooleanCube B) :
    (assignmentTerm v z).size = 1 + B := by simp [assignmentTerm, size]
lemma Qec {n B : ℕ} (v : Fin B → Fin n) (F : BooleanCube B → Bool) :
    (truthTable v F).depth ≤ 2 := by
  change 1 + (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 2
  have hs : (Finset.univ.sup fun k : Fin (2 ^ B) =>
    (if F (binaryCellEquiv B k) then assignmentTerm v (binaryCellEquiv B k)
      else falseCircuit n).depth) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    split_ifs <;> simp [Qcb, falseCircuit, depth]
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
      split_ifs <;> simp [Qcc, falseCircuit, size]
    _ = 2 ^ B * (1 + B) := by simp
noncomputable def encodeInputs {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) : AC0Circuit m :=
  substitute (fun i positive => truthTable (v i)
    (fun z => if positive then F i z else !(F i z))) c
lemma Qex {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) (x : BooleanCube m) :
    (encodeInputs v F c).eval x = c.eval (fun i => F i (fun j => x (v i j))) := by
  apply substitute_eval
  intro i positive y
  exact truthTable_eval _ _ y
lemma Qew {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).depth ≤ c.depth + 2 :=
  Qb3 _ (fun _ _ => Qec _ _) c
lemma Qey {n m B : ℕ} (v : Fin n → Fin B → Fin m)
    (F : Fin n → BooleanCube B → Bool) (c : AC0Circuit n) :
    (encodeInputs v F c).size ≤ (1 + 2 ^ B * (1 + B)) * c.size :=
  substitute_size _ (by omega) (fun _ _ => truthTable_size _ _) c
end TPC.AC0Circuit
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
  simpa only [relabel, Nat.add_zero] using Qb3 (fun i b => literal (f i) b)
    (d := 0) (fun _ _ => Nat.le_refl 0) c
lemma relabel_size {n m : ℕ} (f : Fin n → Fin m) (c : AC0Circuit n) :
    (relabel f c).size ≤ c.size := by
  simpa only [relabel, Nat.one_mul] using substitute_size (fun i b => literal (f i) b)
    (K := 1) (by omega) (fun _ _ => Nat.le_refl 1) c
noncomputable def conjunction {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : AC0Circuit n :=
  .andGate (fun i : Fin (Fintype.card ι) => c ((Fintype.equivFin ι).symm i))
lemma Qa9 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) (x : BooleanCube n) :
    (conjunction c).eval x = true ↔ ∀ i, (c i).eval x = true := by
  simp only [conjunction, eval, decide_eq_true_eq]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h ((Fintype.equivFin ι) i)
  · intro h i
    exact h _
lemma Qa8 {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → AC0Circuit n) (hc : ∀ i, (c i).depth ≤ d) :
    (conjunction c).depth ≤ d + 1 := by
  simp only [conjunction, depth]
  have hh : (univ.sup fun i : Fin (Fintype.card ι) =>
      (c ((Fintype.equivFin ι).symm i)).depth) ≤ d :=
    Finset.sup_le (fun i _ => hc _)
  omega
lemma Qba {ι : Type*} [Fintype ι] {n : ℕ}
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
variable {n : ℕ}
lemma QaU (S : Finset (Fin n)) (z : BooleanCube n) :
    cubeAverage (cubePattern S z) = 1 / (2 : ℝ) ^ S.card := by
  have hm : cubeAverage (fun _ : BooleanCube n => (1 : ℝ)) = 1 := QaJ 1
  have hc : ∀ T ⊆ S, T.Nonempty → Qac (fun _ => (1 : ℝ)) T = 0 := by
    intro T _ hT
    simpa only [Qac, one_mul] using Qbb hT
  simpa only [one_mul] using QbC (fun _ => 1) S z hm hc
lemma QcN (S : Finset (Fin n)) (z x : BooleanCube n) :
    0 ≤ cubePattern S z x := by
  unfold cubePattern
  split_ifs <;> norm_num
lemma QcL {S T : Finset (Fin n)} (hTS : T ⊆ S)
    (z x : BooleanCube n) : cubePattern S z x ≤ cubePattern T z x := by
  unfold cubePattern
  by_cases hS : ∀ i ∈ S, x i = z i
  · have hT : ∀ i ∈ T, x i = z i := fun i hi => hS i (hTS hi)
    rw [if_pos hS, if_pos hT]
  · rw [if_neg hS]
    split_ifs <;> norm_num
lemma Qag.large_pattern_bound {n t : ℕ} {g : BooleanCube n → ℝ}
    (hg : Qag g t) (hn : ∀ x, 0 ≤ g x)
    (S : Finset (Fin n)) (ht : t ≤ S.card) (z : BooleanCube n) :
    0 ≤ cubeAverage (fun x => g x * cubePattern S z x) ∧
      cubeAverage (fun x => g x * cubePattern S z x) ≤ 1 / (2 : ℝ) ^ t := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq ht
  refine ⟨?_, ?_⟩
  · have hh := Qao (fun x => mul_nonneg (hn x) (QcN S z x))
    simpa only [QaJ] using hh
  · calc
      cubeAverage (fun x => g x * cubePattern S z x) ≤
          cubeAverage (fun x => g x * cubePattern T z x) :=
        Qao (fun x => mul_le_mul_of_nonneg_left
          (QcL hTS z x) (hn x))
      _ = 1 / (2 : ℝ) ^ t := by rw [hg T (by omega) z, hT]
theorem Qag.clause_error {n t : ℕ} {g : BooleanCube n → ℝ}
    (hg : Qag g t) (hn : ∀ x, 0 ≤ g x)
    (hm : cubeAverage g = 1) (S : Finset (Fin n)) (z : BooleanCube n) :
    |cubeAverage (fun x => g x * (1 - cubePattern S z x)) -
      cubeAverage (fun x => 1 - cubePattern S z x)| ≤ 1 / (2 : ℝ) ^ t := by
  have heq : cubeAverage (fun x => g x * (1 - cubePattern S z x)) -
      cubeAverage (fun x => 1 - cubePattern S z x) =
      cubeAverage (cubePattern S z) - cubeAverage (fun x => g x * cubePattern S z x) := by
    simp_rw [mul_sub, mul_one]
    rw [cubeAverage_sub, cubeAverage_sub, hm, QaJ]
    ring
  rw [heq]
  by_cases hS : S.card ≤ t
  · rw [hg S hS z, QaU, sub_self, abs_zero]
    positivity
  · have hlarge := hg.large_pattern_bound hn S (by omega) z
    have hsmall : 0 ≤ cubeAverage (cubePattern S z) := by
      rw [QaU]
      positivity
    have hbound : cubeAverage (cubePattern S z) ≤ 1 / (2 : ℝ) ^ t := by
      rw [QaU]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact abs_le.mpr ⟨by linarith [hlarge.2], by linarith [hlarge.1]⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {n : ℕ}
def cubeRestrict (S : Finset (Fin n)) (x : BooleanCube n) : S → Bool := fun i => x i
noncomputable def cubeExtend (S : Finset (Fin n)) (z : S → Bool) : BooleanCube n :=
  fun i => if hi : i ∈ S then z ⟨i, hi⟩ else false
lemma QcM (S : Finset (Fin n)) (z : S → Bool) (x : BooleanCube n) :
    cubePattern S (cubeExtend S z) x = if cubeRestrict S x = z then 1 else 0 := by
  have heq : (∀ i ∈ S, x i = cubeExtend S z i) ↔ cubeRestrict S x = z := by
    constructor
    · intro h
      funext i
      simpa only [cubeRestrict, cubeExtend, dif_pos i.property] using h i i.property
    · intro h i hi
      have hh := congrFun h ⟨i, hi⟩
      simpa only [cubeRestrict, cubeExtend, dif_pos hi] using hh
  simp only [cubePattern, heq]
lemma QcP (S : Finset (Fin n)) (φ : (S → Bool) → ℝ)
    (x : BooleanCube n) :
    φ (cubeRestrict S x) = ∑ z : S → Bool, φ z * cubePattern S (cubeExtend S z) x := by
  simp only [QcM]
  simp
lemma Qag.restricted_mean {t : ℕ} {g : BooleanCube n → ℝ}
    (hg : Qag g t) (S : Finset (Fin n)) (hS : S.card ≤ t)
    (φ : (S → Bool) → ℝ) :
    cubeAverage (fun x => g x * φ (cubeRestrict S x)) =
      (∑ z : S → Bool, φ z) / (2 : ℝ) ^ S.card := by
  have heq : (fun x => g x * φ (cubeRestrict S x)) =
      fun x => ∑ z : S → Bool, φ z * (g x * cubePattern S (cubeExtend S z) x) := by
    funext x
    rw [QcP S φ x, mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  rw [heq, cubeAverage_sum]
  simp_rw [Qai, hg S hS]
  simp only [div_eq_mul_inv, sum_mul, one_mul]
lemma Qee (t : ℕ) :
    Qag (fun _ : BooleanCube n => (1 : ℝ)) t := by
  intro S _ z
  simpa only [one_mul] using QaU S z
lemma Qag.restricted_expectation {t : ℕ} {g : BooleanCube n → ℝ}
    (hg : Qag g t) (S : Finset (Fin n)) (hS : S.card ≤ t)
    (φ : (S → Bool) → ℝ) :
    cubeAverage (fun x => g x * φ (cubeRestrict S x)) =
      cubeAverage (fun x => φ (cubeRestrict S x)) := by
  rw [hg.restricted_mean S hS φ]
  simpa only [one_mul] using ((Qee t).restricted_mean S hS φ).symm
lemma Qag.walsh_expectation {t : ℕ} {g : BooleanCube n → ℝ}
    (hg : Qag g t) (S : Finset (Fin n)) (hS : S.card ≤ t) :
    cubeAverage (fun x => g x * walsh S x) = cubeAverage (walsh S) := by
  have heq (x : BooleanCube n) :
      walsh S x = ∏ i : S, booleanSign (cubeRestrict S x i) := by
    simp only [walsh, cubeRestrict]
    exact (Finset.prod_attach S (fun i => booleanSign (x i))).symm
  have hfun : walsh S = fun x => ∏ i : S, booleanSign (cubeRestrict S x i) := funext heq
  rw [hfun]
  exact hg.restricted_expectation S hS (fun z => ∏ i : S, booleanSign (z i))
def WalshDegreeLE (F : BooleanCube n → ℝ) (t : ℕ) : Prop :=
  ∃ a : Finset (Fin n) → ℝ, ∀ x,
    F x = ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ t),
      a S * walsh S x
lemma Qag.polynomial_expectation {t : ℕ} {g F : BooleanCube n → ℝ}
    (hg : Qag g t) (hF : WalshDegreeLE F t) :
    cubeAverage (fun x => g x * F x) = cubeAverage F := by
  obtain ⟨a, ha⟩ := hF
  have hfun : F = fun x => ∑ S ∈ (univ : Finset (Finset (Fin n))).filter
      (fun S => S.card ≤ t), a S * walsh S x := funext ha
  rw [hfun]
  simp_rw [mul_sum]
  rw [cubeAverage_sum, cubeAverage_sum]
  apply sum_congr rfl
  intro S hS
  have hs : S.card ≤ t := (mem_filter.mp hS).2
  have heq : (fun x => g x * (a S * walsh S x)) =
      fun x => a S * (g x * walsh S x) := by funext x; ring
  rw [heq, Qai, Qai, hg.walsh_expectation S hs]
theorem Qag.sandwich_error {t : ℕ} {g F P Q : BooleanCube n → ℝ}
    (hg : Qag g t) (hn : ∀ x, 0 ≤ g x)
    (hP : WalshDegreeLE P t) (hQ : WalshDegreeLE Q t)
    (hPF : ∀ x, P x ≤ F x) (hFQ : ∀ x, F x ≤ Q x)
    {ε : ℝ} (hgap : cubeAverage (fun x => Q x - P x) ≤ ε) :
    |cubeAverage (fun x => g x * F x) - cubeAverage F| ≤ ε := by
  have hp := Qao (fun x => mul_le_mul_of_nonneg_left (hPF x) (hn x))
  have hq := Qao (fun x => mul_le_mul_of_nonneg_left (hFQ x) (hn x))
  rw [hg.polynomial_expectation hP] at hp
  rw [hg.polynomial_expectation hQ] at hq
  have hp' := Qao hPF
  have hq' := Qao hFQ
  rw [cubeAverage_sub] at hgap
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical symmDiff
variable {n : ℕ}
lemma walsh_mul (S T : Finset (Fin n)) (x : BooleanCube n) :
    walsh S x * walsh T x = walsh (S ∆ T) x := by
  have hd : Disjoint (S ∆ T) (S ∩ T) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_symmDiff, mem_inter] at hi hi'
    tauto
  have hu : (S ∆ T) ∪ (S ∩ T) = S ∪ T := by
    ext i
    simp only [mem_union, mem_symmDiff, mem_inter]
    tauto
  have he : walsh (S ∪ T) x * walsh (S ∩ T) x = walsh S x * walsh T x :=
    prod_union_inter
  have hh : walsh (S ∪ T) x = walsh (S ∆ T) x * walsh (S ∩ T) x := by
    simpa only [walsh, hu] using
      (prod_union hd : (∏ i ∈ (S ∆ T) ∪ (S ∩ T), booleanSign (x i)) = _)
  rw [hh, mul_assoc, walsh_mul_self, mul_one] at he
  exact he.symm
lemma WalshDegreeLE.of_walsh (S : Finset (Fin n)) {t : ℕ} (hS : S.card ≤ t) :
    WalshDegreeLE (walsh S) t := by
  refine ⟨fun T => if T = S then 1 else 0, ?_⟩
  intro x
  simp [hS]
lemma WalshDegreeLE.const (c : ℝ) (t : ℕ) :
    WalshDegreeLE (fun _ : BooleanCube n => c) t := by
  refine ⟨fun S => if S = ∅ then c else 0, ?_⟩
  intro x
  simp
lemma WalshDegreeLE.smul {F : BooleanCube n → ℝ} {t : ℕ}
    (hF : WalshDegreeLE F t) (c : ℝ) : WalshDegreeLE (fun x => c * F x) t := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun S => c * a S, ?_⟩
  intro x
  dsimp only
  rw [ha, mul_sum]
  apply sum_congr rfl
  intro S _
  ring
lemma WalshDegreeLE.sub {F G : BooleanCube n → ℝ} {t : ℕ}
    (hF : WalshDegreeLE F t) (hG : WalshDegreeLE G t) :
    WalshDegreeLE (fun x => F x - G x) t := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  refine ⟨fun S => a S - b S, ?_⟩
  intro x
  dsimp only
  rw [ha, hb, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  ring
lemma WalshDegreeLE.sum {ι : Type*} (I : Finset ι) (F : ι → BooleanCube n → ℝ)
    {t : ℕ} (hF : ∀ i ∈ I, WalshDegreeLE (F i) t) :
    WalshDegreeLE (fun x => ∑ i ∈ I, F i x) t := by
  choose a ha using fun i : I => hF i i.property
  refine ⟨fun S => ∑ i : I, a i S, ?_⟩
  intro x
  dsimp only
  rw [← sum_coe_sort I]
  simp_rw [ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  exact (sum_mul _ _ _).symm
lemma WalshDegreeLE.mul {F G : BooleanCube n → ℝ} {p q : ℕ}
    (hF : WalshDegreeLE F p) (hG : WalshDegreeLE G q) :
    WalshDegreeLE (fun x => F x * G x) (p + q) := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  let A := (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ p)
  let B := (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ q)
  have heq : (fun x => F x * G x) = fun x =>
      ∑ S ∈ A, ∑ T ∈ B, (a S * b T) * walsh (S ∆ T) x := by
    funext x
    rw [ha, hb, sum_mul]
    apply sum_congr rfl
    intro S _
    rw [mul_sum]
    apply sum_congr rfl
    intro T _
    rw [← walsh_mul]
    ring
  rw [heq]
  apply WalshDegreeLE.sum A
  intro S hS
  apply WalshDegreeLE.sum B
  intro T hT
  apply WalshDegreeLE.smul
  apply WalshDegreeLE.of_walsh
  calc
    (S ∆ T).card ≤ (S ∪ T).card := card_le_card symmDiff_subset_union
    _ ≤ S.card + T.card := card_union_le S T
    _ ≤ p + q := add_le_add (mem_filter.mp hS).2 (mem_filter.mp hT).2
end TPC
end OAI
namespace OAI
namespace TPC
variable {n : ℕ}
noncomputable def QaF (P : BooleanCube n → ℝ) (x : BooleanCube n) : ℝ :=
  1 - (1 - P x) ^ 2
lemma Qd5 {F P : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (hzero : ∀ x, F x = 0 → P x = 0) :
    ∀ x, QaF P x ≤ F x := by
  intro x
  rcases hF x with hx | hx
  · simp [QaF, hzero x hx, hx]
  · rw [hx]
    unfold QaF
    nlinarith [sq_nonneg (1 - P x)]
lemma Qd4 {F P : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (hzero : ∀ x, F x = 0 → P x = 0) :
    ∀ x, F x - QaF P x = (F x - P x) ^ 2 := by
  intro x
  rcases hF x with hx | hx
  · simp [QaF, hzero x hx, hx]
  · simp only [QaF, hx]
    ring
lemma WalshDegreeLE.minorant {P : BooleanCube n → ℝ} {d : ℕ}
    (hP : WalshDegreeLE P d) : WalshDegreeLE (QaF P) (d + d) := by
  have hp := (WalshDegreeLE.const (n := n) 1 d).sub hP
  have hs := hp.mul hp
  have hq := (WalshDegreeLE.const (n := n) 1 (d + d)).sub hs
  change WalshDegreeLE (fun x => 1 - (1 - P x) ^ 2) (d + d)
  simpa only [pow_two] using hq
theorem Qag.semiExact_lower {t : ℕ}
    {g F F₀ P : BooleanCube n → ℝ}
    (hg : Qag g t) (hn : ∀ x, 0 ≤ g x)
    (hF₀ : ∀ x, F₀ x = 0 ∨ F₀ x = 1)
    (hzero : ∀ x, F₀ x = 0 → P x = 0)
    (hdeg : WalshDegreeLE (QaF P) t)
    {δu δg ε : ℝ}
    (hu : cubeAverage (fun x => |F x - F₀ x|) ≤ δu)
    (hmu : cubeAverage (fun x => g x * |F x - F₀ x|) ≤ δg)
    (herr : cubeAverage (fun x => (F₀ x - P x) ^ 2) ≤ ε) :
    cubeAverage F - (δu + δg + ε) ≤ cubeAverage (fun x => g x * F x) := by
  have hu' : cubeAverage F ≤ cubeAverage F₀ + δu := by
    have hb : ∀ x, F x ≤ F₀ x + |F x - F₀ x| := by
      intro x
      linarith [le_abs_self (F x - F₀ x)]
    have h := Qao hb
    rw [cubeAverage_add] at h
    linarith
  have hgap : cubeAverage F₀ - cubeAverage (QaF P) ≤ ε := by
    rw [← cubeAverage_sub]
    simpa only [Qd4 hF₀ hzero] using herr
  have hlow : cubeAverage (QaF P) ≤
      cubeAverage (fun x => g x * F₀ x) := by
    have h := Qao (fun x => mul_le_mul_of_nonneg_left
      (Qd5 hF₀ hzero x) (hn x))
    rw [hg.polynomial_expectation hdeg] at h
    exact h
  have hmu' : cubeAverage (fun x => g x * F₀ x) ≤
      cubeAverage (fun x => g x * F x) + δg := by
    have hb : ∀ x, g x * F₀ x ≤ g x * F x + g x * |F x - F₀ x| := by
      intro x
      have h : F₀ x ≤ F x + |F x - F₀ x| := by
        have ha := le_abs_self (F₀ x - F x)
        rw [abs_sub_comm] at ha
        linarith
      have h' := mul_le_mul_of_nonneg_left h (hn x)
      nlinarith only [h']
    have h := Qao hb
    rw [cubeAverage_add] at h
    linarith
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qam (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteLaw (BooleanCube n) :=
  FiniteLaw.independent (fun _ : Fin n => booleanLaw p hp hp1)
lemma Qce (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (z : BooleanCube n) :
    (Qam n p hp hp1).average (cubePattern S z) =
      ∏ i ∈ S, (if z i then p else 1 - p) := by
  let F := fun i : Fin n => fun b : Bool =>
    if i ∈ S then (if b = z i then (1 : ℝ) else 0) else 1
  have heq (x : BooleanCube n) : cubePattern S z x = ∏ i, F i (x i) := by
    dsimp only [F]
    rw [Fintype.prod_ite_mem, prod_boole]
    unfold cubePattern
    split_ifs <;> rfl
  have hlocal (i : Fin n) : (booleanLaw p hp hp1).average (F i) =
      if i ∈ S then (if z i then p else 1 - p) else 1 := by
    by_cases hi : i ∈ S
    · cases hz : z i <;> simp [FiniteLaw.average, booleanLaw, F, hi, hz]
    · simp [F, hi]
  have hfun : cubePattern S z = fun x => ∏ i, F i (x i) := funext heq
  rw [hfun]
  change (FiniteLaw.independent (fun _ : Fin n => booleanLaw p hp hp1)).average
    (fun x => ∏ i, F i (x i)) = _
  rw [FiniteLaw.QaW]
  simp_rw [hlocal]
  exact Fintype.prod_ite_mem S _
def Qav {n : ℕ} (i : Fin n) : BooleanCube n := fun j => decide (j = i)
noncomputable def singleHitScore {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) : ℝ :=
  ∑ i ∈ S, cubePattern S (Qav i) x
lemma Qcf (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    (Qam n p hp hp1).average (singleHitScore S) =
      (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) := by
  have hterm (i : Fin n) (hi : i ∈ S) :
      (Qam n p hp hp1).average (cubePattern S (Qav i)) =
        p * (1 - p) ^ (S.card - 1) := by
    rw [Qce, ← prod_erase_mul _ _ hi]
    have hprod : (∏ j ∈ S.erase i, if Qav i j then p else 1 - p) =
        (1 - p) ^ (S.card - 1) := by
      have heq : (∏ j ∈ S.erase i, if Qav i j then p else 1 - p) =
          ∏ _j ∈ S.erase i, (1 - p) := by
        apply prod_congr rfl
        intro j hj
        simp [Qav, (mem_erase.mp hj).1]
      rw [heq, prod_const, card_erase_of_mem hi]
    rw [hprod]
    simp [Qav, mul_comm]
  have heq : (Qam n p hp hp1).average (singleHitScore S) =
      ∑ i ∈ S, (Qam n p hp hp1).average (cubePattern S (Qav i)) := by
    unfold singleHitScore FiniteLaw.average
    simp only [mul_sum]
    rw [sum_comm]
  rw [heq, sum_congr rfl (fun i hi => hterm i hi)]
  simp [mul_assoc]
lemma Qd8 (k : ℕ) (hk : 0 < k) (p : ℝ)
    (hp : 0 ≤ p) (hsmall : (k : ℝ) * p ≤ 1 / 2)
    (hlarge : 1 / 4 ≤ (k : ℝ) * p) :
    1 / 8 ≤ (k : ℝ) * p * (1 - p) ^ (k - 1) := by
  have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpone : p ≤ 1 := by nlinarith
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (k - 1)
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hpow : (1 / 2 : ℝ) ≤ (1 - p) ^ (k - 1) := by
    rw [hkcast] at hbern
    have heq : 1 + -p = 1 - p := by ring
    rw [heq] at hbern
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg k) hp)
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qc4 (k z : ℕ) (hz : 0 < z) (hzk : z ≤ k) :
    ∃ a : ℕ, a ≤ Nat.log 2 k + 2 ∧
      1 / 8 ≤ (z : ℝ) * (1 / (2 : ℝ) ^ a) *
        (1 - 1 / (2 : ℝ) ^ a) ^ (z - 1) := by
  let l := Nat.log 2 z
  have hlog := Nat.log_mono_right (b := 2) hzk
  refine ⟨l + 2, by dsimp only [l]; omega, ?_⟩
  have hlow : (2 : ℝ) ^ l ≤ z := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hz)
  have hhigh : (z : ℝ) < (2 : ℝ) ^ (l + 1) := by
    exact_mod_cast (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2)
      (Nat.ne_of_gt hz)).mp (Nat.lt_succ_self l)
  have hpow : (2 : ℝ) ^ (l + 2) = 4 * (2 : ℝ) ^ l := by
    rw [pow_add]
    norm_num
    ring
  have hpow' : (2 : ℝ) ^ (l + 2) = 2 * (2 : ℝ) ^ (l + 1) := by
    rw [show l + 2 = (l + 1) + 1 by omega, pow_add]
    ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (l + 2) := by positivity
  apply Qd8 z hz _ (by positivity)
  · rw [mul_one_div, div_le_iff₀ hpos, hpow']
    linarith
  · rw [mul_one_div, le_div_iff₀ hpos, hpow]
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.exists_average_le {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (f : α → ℝ) {a : ℝ} (ha : μ.average f ≤ a) :
    ∃ x, f x ≤ a := by
  by_contra hn
  have hf : ∀ x, a < f x := by simpa only [not_exists, not_le] using hn
  have hpos : ∃ x, 0 < μ.weight x := by
    have ht : 0 < ∑ x, μ.weight x := by rw [μ.total]; norm_num
    simpa only [sum_pos_iff_of_nonneg (fun x _ => μ.nonneg x), mem_univ, true_and] using ht
  obtain ⟨x, hx⟩ := hpos
  have hlt : (∑ y, μ.weight y * a) < ∑ y, μ.weight y * f y := by
    apply sum_lt_sum
    · intro y _
      exact mul_le_mul_of_nonneg_left (hf y).le (μ.nonneg y)
    · exact ⟨x, mem_univ _, mul_lt_mul_of_pos_left (hf x) hx⟩
  change μ.average (fun _ => a) < μ.average f at hlt
  rw [μ.average_const] at hlt
  exact (not_lt_of_ge ha) hlt
theorem QbG {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (E : α → β → Prop) {ε : ℝ}
    (hE : ∀ x, μ.probability (fun a => E a x) ≤ ε) :
    ∃ a, ν.probability (E a) ≤ ε := by
  apply μ.exists_average_le
  unfold FiniteLaw.probability
  rw [μ.average_comm ν]
  exact (ν.average_mono hE).trans_eq (ν.average_const ε)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def isolatesOne {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) : Prop :=
  ∃ i ∈ S, ∀ j ∈ S, x j = Qav i j
lemma Qd7 {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    singleHitScore S x = if isolatesOne S x then 1 else 0 := by
  by_cases hx : isolatesOne S x
  · rw [if_pos hx]
    obtain ⟨i, hi, hxi⟩ := hx
    unfold singleHitScore
    rw [sum_eq_single i]
    · exact if_pos hxi
    · intro j hj hji
      unfold cubePattern
      apply if_neg
      intro hxj
      have hh := (hxi i hi).symm.trans (hxj i hi)
      simp [Qav, Ne.symm hji] at hh
    · exact fun h => (h hi).elim
  · rw [if_neg hx]
    unfold singleHitScore
    apply sum_eq_zero
    intro i hi
    unfold cubePattern
    exact if_neg (fun h => hx ⟨i, hi, h⟩)
theorem Qcd (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) :
    (Qam n p hp hp1).probability (isolatesOne S) =
      (S.card : ℝ) * p * (1 - p) ^ (S.card - 1) := by
  unfold FiniteLaw.probability
  have heq : (fun x => if isolatesOne S x then (1 : ℝ) else 0) = singleHitScore S :=
    funext (fun x => (Qd7 S x).symm)
  rw [heq]
  exact Qcf n p hp hp1 S
theorem FiniteLaw.Qdq {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (E : α → Prop) (s : ℕ) :
    (FiniteLaw.independent (fun _ : Fin s => μ)).probability
      (fun x => ∀ i, ¬E (x i)) = (1 - μ.probability E) ^ s := by
  calc
    _ = ∏ _i : Fin s, μ.probability (fun x => ¬E x) :=
      FiniteLaw.Qbf (fun _ : Fin s => μ) (fun _ x => ¬E x)
    _ = _ := by
      simp only [μ.QbX, prod_const, card_univ, Fintype.card_fin]
theorem FiniteLaw.Qdr {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (E : α → Prop) (s : ℕ)
    (hE : (1 / 8 : ℝ) ≤ μ.probability E) :
    (FiniteLaw.independent (fun _ : Fin s => μ)).probability
      (fun x => ∀ i, ¬E (x i)) ≤ (7 / 8 : ℝ) ^ s := by
  rw [μ.Qdq]
  apply pow_le_pow_left₀
  · linarith [μ.Qbj E]
  · linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {n : ℕ}
lemma WalshDegreeLE.prod {ι : Type*} (I : Finset ι) (F : ι → BooleanCube n → ℝ)
    (d : ℕ) (hF : ∀ i ∈ I, WalshDegreeLE (F i) d) :
    WalshDegreeLE (fun x => ∏ i ∈ I, F i x) (d * I.card) := by
  induction I using Finset.induction_on with
  | empty => simpa using WalshDegreeLE.const (n := n) 1 0
  | @insert i I hi ih =>
    have hFi := hF i (mem_insert_self i I)
    have hI := ih (fun j hj => hF j (mem_insert_of_mem hj))
    have hh := hFi.mul hI
    have heq : (fun x => ∏ j ∈ insert i I, F j x) =
        fun x => F i x * ∏ j ∈ I, F j x := by
      funext x
      exact prod_insert hi
    rw [heq]
    convert! hh using 1
    simp only [card_insert_of_notMem hi]
    ring
noncomputable def andGateFactor {k : ℕ} (S : Finset (Fin k)) (u : Fin k → ℝ) : ℝ :=
  1 - ∑ i ∈ S, (1 - u i)
noncomputable def QaM {k r : ℕ}
    (S : Fin r → Finset (Fin k)) (u : Fin k → ℝ) : ℝ :=
  ∏ j, andGateFactor (S j) u
lemma WalshDegreeLE.andGateFactor {k : ℕ} (S : Finset (Fin k))
    (P : Fin k → BooleanCube n → ℝ) (d : ℕ)
    (hP : ∀ i ∈ S, WalshDegreeLE (P i) d) :
    WalshDegreeLE (fun x => TPC.andGateFactor S (fun i => P i x)) d := by
  have hsum := WalshDegreeLE.sum S (fun i x => 1 - P i x)
    (fun i hi => (WalshDegreeLE.const (n := n) 1 d).sub (hP i hi))
  exact (WalshDegreeLE.const (n := n) 1 d).sub hsum
lemma WalshDegreeLE.QaM {k r : ℕ} (S : Fin r → Finset (Fin k))
    (P : Fin k → BooleanCube n → ℝ) (d : ℕ)
    (hP : ∀ i, WalshDegreeLE (P i) d) :
    WalshDegreeLE (fun x => TPC.QaM S (fun i => P i x))
      (d * r) := by
  have hh := WalshDegreeLE.prod univ
    (fun j x => TPC.andGateFactor (S j) (fun i => P i x)) d
      (fun j _ => WalshDegreeLE.andGateFactor (S j) P d (fun i _ => hP i))
  change WalshDegreeLE (fun x => ∏ j : Fin r,
    TPC.andGateFactor (S j) (fun i => P i x)) (d * r)
  simpa only [card_univ, Fintype.card_fin] using hh
lemma Qbq {k : ℕ} (S : Finset (Fin k))
    (b : Fin k → Bool) (hb : ∀ i ∈ S, b i = true) :
    andGateFactor S (fun i => if b i then 1 else 0) = 1 := by
  unfold andGateFactor
  have hz : (∑ i ∈ S, (1 - (if b i then (1 : ℝ) else 0))) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [hb i hi]
  rw [hz, sub_zero]
lemma Qbr {k : ℕ} (S : Finset (Fin k))
    (b : Fin k → Bool) (hb : (S.filter (fun i => b i = false)).card = 1) :
    andGateFactor S (fun i => if b i then 1 else 0) = 0 := by
  unfold andGateFactor
  have heq : (∑ i ∈ S, (1 - (if b i then (1 : ℝ) else 0))) =
      ((S.filter (fun i => b i = false)).card : ℝ) := by
    calc
      _ = ∑ i ∈ S, (if b i = false then (1 : ℝ) else 0) := by
        apply sum_congr rfl
        intro i _
        cases b i <;> norm_num
      _ = _ := by simp
  rw [heq, hb]
  norm_num
lemma Qer {k r : ℕ} (S : Fin r → Finset (Fin k))
    (b : Fin k → Bool) (hb : ∀ i, b i = true) :
    QaM S (fun i => if b i then 1 else 0) = 1 := by
  unfold QaM
  have hf : ∀ j, andGateFactor (S j) (fun i => if b i then 1 else 0) = 1 :=
    fun j => Qbq (S j) b (fun i _ => hb i)
  simp only [hf, prod_const_one]
lemma Qes {k r : ℕ} (S : Fin r → Finset (Fin k))
    (b : Fin k → Bool) (hb : ∃ j, ((S j).filter (fun i => b i = false)).card = 1) :
    QaM S (fun i => if b i then 1 else 0) = 0 := by
  obtain ⟨j, hj⟩ := hb
  unfold QaM
  exact prod_eq_zero (mem_univ j) (Qbr (S j) b hj)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def dyadicCubeLaw (n a : ℕ) : FiniteLaw (BooleanCube n) :=
  Qam n (1 / (2 : ℝ) ^ a) (by positivity)
    (by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
      simpa only [div_one] using
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpow)
abbrev Qak (n k s : ℕ) := Fin (Nat.log 2 k + 3) → Fin s → BooleanCube n
noncomputable def gateSamplingLaw (n k s : ℕ) : FiniteLaw (Qak n k s) :=
  FiniteLaw.independent (fun a : Fin (Nat.log 2 k + 3) =>
    FiniteLaw.independent (fun _ : Fin s => dyadicCubeLaw n a.val))
theorem QbK (n k s : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (hSk : S.card ≤ k) :
    (gateSamplingLaw n k s).probability
      (fun x => ∀ a i, ¬isolatesOne S (x a i)) ≤ (7 / 8 : ℝ) ^ s := by
  obtain ⟨a, ha, hhit⟩ := Qc4 k S.card hS.card_pos hSk
  let a₀ : Fin (Nat.log 2 k + 3) := ⟨a, by omega⟩
  have hsingle : (1 / 8 : ℝ) ≤ (dyadicCubeLaw n a).probability (isolatesOne S) := by
    simpa only [dyadicCubeLaw, Qcd] using hhit
  calc
    _ = ∏ b : Fin (Nat.log 2 k + 3),
      (FiniteLaw.independent (fun _ : Fin s => dyadicCubeLaw n b.val)).probability
        (fun x => ∀ i, ¬isolatesOne S (x i)) :=
      FiniteLaw.Qbf _ _
    (∏ b : Fin (Nat.log 2 k + 3),
      (FiniteLaw.independent (fun _ : Fin s => dyadicCubeLaw n b.val)).probability
        (fun x => ∀ i, ¬isolatesOne S (x i))) ≤
        ∏ b : Fin (Nat.log 2 k + 3), if b = a₀ then (7 / 8 : ℝ) ^ s else 1 := by
      apply prod_le_prod
      · intro b _
        exact FiniteLaw.Qbk _ _
      · intro b _
        by_cases hb : b = a₀
        · subst b
          rw [if_pos rfl]
          exact (dyadicCubeLaw n a).Qdr (isolatesOne S) s hsingle
        · rw [if_neg hb]
          exact FiniteLaw.Qbj _ _
    _ = (7 / 8 : ℝ) ^ s := by simp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qae {k : ℕ} (x : BooleanCube k) : Finset (Fin k) :=
  univ.filter (fun i => x i = true)
def Qap {k : ℕ} (b : Fin k → Bool) : Finset (Fin k) :=
  univ.filter (fun i => b i = false)
noncomputable def Qaj {k s : ℕ}
    (x : Qak k k s) (u : Fin k → ℝ) : ℝ :=
  ∏ a, ∏ i, andGateFactor (Qae (x a i)) u
noncomputable def boolAndValue {k : ℕ} (b : Fin k → Bool) : ℝ :=
  if ∀ i, b i = true then 1 else 0
lemma Qbn {n k s : ℕ} (x : Qak k k s)
    (P : Fin k → BooleanCube n → ℝ) (d : ℕ) (hP : ∀ i, WalshDegreeLE (P i) d) :
    WalshDegreeLE (fun y => Qaj x (fun i => P i y))
      (d * s * (Nat.log 2 k + 3)) := by
  have hinner (a : Fin (Nat.log 2 k + 3)) :
      WalshDegreeLE (fun y => ∏ i : Fin s,
        andGateFactor (Qae (x a i)) (fun j => P j y)) (d * s) := by
    have hh := WalshDegreeLE.prod univ
      (fun i y => andGateFactor (Qae (x a i)) (fun j => P j y)) d
        (fun i _ => WalshDegreeLE.andGateFactor _ P d (fun j _ => hP j))
    simpa only [card_univ, Fintype.card_fin] using hh
  have hh := WalshDegreeLE.prod univ
    (fun a y => ∏ i : Fin s,
      andGateFactor (Qae (x a i)) (fun j => P j y)) (d * s)
      (fun a _ => hinner a)
  change WalshDegreeLE (fun y => ∏ a, ∏ i : Fin s,
    andGateFactor (Qae (x a i)) (fun j => P j y)) _
  simpa only [card_univ, Fintype.card_fin] using hh
lemma Qdt {k : ℕ} {S : Finset (Fin k)} {x : BooleanCube k}
    (h : isolatesOne S x) : (S.filter (fun i => x i = true)).card = 1 := by
  obtain ⟨i, hi, hx⟩ := h
  have heq : S.filter (fun j => x j = true) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hj, htrue⟩
      have hh := hx j hj
      rw [htrue] at hh
      simpa [Qav] using hh.symm
    · intro hj
      subst j
      exact ⟨hi, by simpa [Qav] using hx i hi⟩
  rw [heq, card_singleton]
lemma Qd2 {k : ℕ} (b : Fin k → Bool) (x : BooleanCube k)
    (h : isolatesOne (Qap b) x) :
    ((Qae x).filter (fun i => b i = false)).card = 1 := by
  have heq : (Qae x).filter (fun i => b i = false) =
      (Qap b).filter (fun i => x i = true) := by
    ext i
    simp only [Qae, Qap, mem_filter, mem_univ, true_and]
    tauto
  rw [heq]
  exact Qdt h
lemma Qbm {k s : ℕ} (x : Qak k k s)
    (b : Fin k → Bool) (hb : ∀ i, b i = true) :
    Qaj x (fun i => if b i then 1 else 0) = 1 := by
  unfold Qaj
  have hh (a : Fin (Nat.log 2 k + 3)) (i : Fin s) :
      andGateFactor (Qae (x a i)) (fun j => if b j then 1 else 0) = 1 :=
    Qbq _ b (fun j _ => hb j)
  simp only [hh, prod_const_one]
lemma Qd1 {k s : ℕ} (x : Qak k k s)
    (b : Fin k → Bool) (h : ∃ a i, isolatesOne (Qap b) (x a i)) :
    Qaj x (fun i => if b i then 1 else 0) = 0 := by
  obtain ⟨a, i, hi⟩ := h
  unfold Qaj
  apply prod_eq_zero (mem_univ a)
  apply prod_eq_zero (mem_univ i)
  exact Qbr _ b (Qd2 b (x a i) hi)
lemma QbZ {k s : ℕ} (x : Qak k k s)
    (b : Fin k → Bool)
    (h : Qaj x (fun i => if b i then 1 else 0) ≠ boolAndValue b) :
    ∀ a i, ¬isolatesOne (Qap b) (x a i) := by
  have hn : ¬∀ i, b i = true := by
    intro hb
    apply h
    rw [Qbm x b hb]
    exact (if_pos hb).symm
  intro a i hi
  apply h
  rw [Qd1 x b ⟨a, i, hi⟩]
  exact (if_neg hn).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QaC {α : Type*} [Fintype α]
    (μ : FiniteLaw α) {E F : α → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  unfold FiniteLaw.probability
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp [he, h x he]
  · simp [he]
    split_ifs <;> norm_num
theorem Qdd (k s : ℕ) (b : Fin k → Bool) :
    (gateSamplingLaw k k s).probability (fun x =>
      Qaj x (fun i => if b i then 1 else 0) ≠ boolAndValue b) ≤
        (7 / 8 : ℝ) ^ s := by
  by_cases hb : ∀ i, b i = true
  · have he (x : Qak k k s) :
        Qaj x (fun i => if b i then 1 else 0) = boolAndValue b := by
      rw [Qbm x b hb]
      unfold boolAndValue
      rw [if_pos hb]
    have hz : (gateSamplingLaw k k s).probability (fun x =>
        Qaj x (fun i => if b i then 1 else 0) ≠ boolAndValue b) = 0 := by
      unfold FiniteLaw.probability
      simp only [he, ne_eq, not_true_eq_false, ite_false]
      exact FiniteLaw.average_const _ 0
    rw [hz]
    positivity
  · have hnonempty : (Qap b).Nonempty := by
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨i, ?_⟩
      simp only [Qap, mem_filter, mem_univ, true_and]
      cases hbi : b i <;> simp_all
    have hcard : (Qap b).card ≤ k := by
      exact (card_le_card (filter_subset _ _)).trans_eq (card_fin k)
    exact ((gateSamplingLaw k k s).QaC
      (fun x hx => QbZ x b hx)).trans
        (QbK k k s (Qap b) hnonempty hcard)
theorem Qc1 {α : Type*} [Fintype α]
    (ν : FiniteLaw α) (k s : ℕ) (b : α → Fin k → Bool) :
    ∃ x : Qak k k s,
      ν.probability (fun y =>
        Qaj x (fun i => if b y i then 1 else 0) ≠ boolAndValue (b y)) ≤
          (7 / 8 : ℝ) ^ s := by
  exact QbG (gateSamplingLaw k k s) ν _
    (fun y => Qdd k s (b y))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace AC0Circuit
noncomputable def QaG {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : AC0Circuit n :=
  (conjunction (fun i => (c i).negate)).negate
lemma Qa5 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) (x : BooleanCube n) :
    (QaG c).eval x = true ↔ ∃ i, (c i).eval x = true := by
  rw [QaG, negate_eval]
  simp only [ne_eq, Qa9, negate_eval, not_forall, not_not]
lemma Qa4 {ι : Type*} [Fintype ι] {n d : ℕ}
    (c : ι → AC0Circuit n) (hc : ∀ i, (c i).depth ≤ d) :
    (QaG c).depth ≤ d + 1 := by
  simp only [QaG, negate_depth]
  exact Qa8 _ (fun i => by simpa only [negate_depth] using hc i)
lemma Qa6 {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → AC0Circuit n) : (QaG c).size = 1 + ∑ i, (c i).size := by
  simp only [QaG, negate_size, Qba]
noncomputable def uniqueFalseTerm {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (i : S) : AC0Circuit n :=
  conjunction (fun j : S => if j = i then (c j).negate else c j)
lemma Qek {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (i : S) (x : BooleanCube n) :
    (uniqueFalseTerm c S i).eval x = true ↔
      (c i).eval x = false ∧ ∀ j : S, j ≠ i → (c j).eval x = true := by
  rw [uniqueFalseTerm, Qa9]
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · have hi := h i
      apply Bool.eq_false_iff.mpr
      simpa only [ite_true, negate_eval] using hi
    · simpa only [if_neg hj] using h j
  · rintro ⟨hi, h⟩ j
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl, negate_eval, hi]
      decide
    · simpa only [if_neg hj] using h j hj
noncomputable def QaL {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) : AC0Circuit n :=
  QaG (fun i : S => uniqueFalseTerm c S i)
lemma Qeg {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (x : BooleanCube n) :
    (QaL c S).eval x = true ↔
      ∃ i : S, (c i).eval x = false ∧ ∀ j : S, j ≠ i → (c j).eval x = true := by
  simp only [QaL, Qa5, Qek]
lemma Qej {n k d : ℕ} (c : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) (S : Finset (Fin k)) (i : S) :
    (uniqueFalseTerm c S i).depth ≤ d + 1 := by
  apply Qa8
  intro j
  split_ifs <;> simpa only [negate_depth] using hc j
lemma Qef {n k d : ℕ} (c : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) (S : Finset (Fin k)) :
    (QaL c S).depth ≤ d + 2 := by
  exact Qa4 _ (Qej c hc S)
lemma Qel {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) (i : S) :
    (uniqueFalseTerm c S i).size = 1 + ∑ j : S, (c j).size := by
  rw [uniqueFalseTerm, Qba]
  congr 1
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp only [negate_size]
lemma Qeh {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) :
    (QaL c S).size = 1 + S.card * (1 + ∑ j : S, (c j).size) := by
  simp only [QaL, Qa6, Qel, sum_const,
    card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
lemma Qei {n k : ℕ} (c : Fin k → AC0Circuit n)
    (S : Finset (Fin k)) :
    (QaL c S).size ≤ 1 + k * (1 + ∑ j, (c j).size) := by
  rw [Qeh]
  have hcard : S.card ≤ k := (card_le_card (subset_univ S)).trans_eq (card_fin k)
  have hsum : ∑ j : S, (c j).size ≤ ∑ j, (c j).size := by
    calc
      _ = ∑ j ∈ S, (c j).size := sum_coe_sort S (fun j => (c j).size)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
  exact Nat.add_le_add_left (Nat.mul_le_mul hcard (Nat.add_le_add_left hsum 1)) 1
end AC0Circuit
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdu {k : ℕ} (b mask : BooleanCube k) :
    isolatesOne (Qap b) mask ↔
      ∃ i : Qae mask, b i = false ∧
        ∀ j : Qae mask, j ≠ i → b j = true := by
  constructor
  · rintro ⟨i, hi, hm⟩
    have hbi : b i = false := (mem_filter.mp hi).2
    have hmi : mask i = true := by simpa [Qav] using hm i hi
    let v : Qae mask := ⟨i, by simp [Qae, hmi]⟩
    refine ⟨v, hbi, ?_⟩
    intro j hji
    have hval : j.val ≠ i := fun h => hji (Subtype.ext h)
    have hmj : mask j = true := (mem_filter.mp j.property).2
    cases hb : b j
    · have hj : j.val ∈ Qap b := by simp [Qap, hb]
      have ht := hm j hj
      simp [Qav, hval, hmj] at ht
    · rfl
  · rintro ⟨i, hbi, hj⟩
    refine ⟨i, by simp [Qap, hbi], ?_⟩
    intro j hjfalse
    have hbj : b j = false := (mem_filter.mp hjfalse).2
    by_cases hji : j = i.val
    · subst j
      have hmi : mask i = true := (mem_filter.mp i.property).2
      simpa [Qav] using hmi
    · have hmj : mask j = false := by
        cases hmask : mask j
        · rfl
        · let v : Qae mask := ⟨j, by simp [Qae, hmask]⟩
          have hne : v ≠ i := fun h => hji (congrArg Subtype.val h)
          have htrue := hj v hne
          rw [show b v = false from hbj] at htrue
          contradiction
      simp [Qav, hji, hmj]
namespace AC0Circuit
noncomputable def Qas {n k s : ℕ}
    (sample : Qak k k s) (c : Fin k → AC0Circuit n) : AC0Circuit n :=
  conjunction (fun flag : Bool => if flag then
    (QaG (fun j : Fin (Nat.log 2 k + 3) × Fin s =>
      QaL c (Qae (sample j.1 j.2)))).negate
    else (andGate c).negate)
lemma Qbd {n k s : ℕ}
    (sample : Qak k k s) (c : Fin k → AC0Circuit n)
    (x : BooleanCube n) :
    (Qas sample c).eval x = true ↔
      (¬∀ i, (c i).eval x = true) ∧
        ∀ a j, ¬isolatesOne (Qap (fun i => (c i).eval x)) (sample a j) := by
  simp only [Qas, Qa9, Bool.forall_bool, Bool.false_eq_true,
    ite_false, ite_true, negate_eval, ne_eq, Qa5, Qeg,
    eval, decide_eq_true_eq, not_exists, Prod.forall, Qdu]
lemma Qdb {n k s d : ℕ}
    (sample : Qak k k s) (c : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) :
    (Qas sample c).depth ≤ d + 4 := by
  apply Qa8
  intro flag
  cases flag
  · simp only [Bool.false_eq_true, ite_false, negate_depth, depth]
    have h := Finset.sup_le (fun i (_ : i ∈ univ) => hc i)
    omega
  · simp only [ite_true, negate_depth]
    apply Qa4
    intro j
    exact Qef c hc _
lemma QbJ {n k s : ℕ}
    (sample : Qak k k s) (c : Fin k → AC0Circuit n) :
    (Qas sample c).size ≤
      3 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) := by
  rw [Qas, Qba]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, negate_size,
    Qa6, size]
  have hsum : (∑ j : Fin (Nat.log 2 k + 3) × Fin s,
      (QaL c (Qae (sample j.1 j.2))).size) ≤
        s * (Nat.log 2 k + 3) * (1 + k * (1 + ∑ i, (c i).size)) := by
    calc
      _ ≤ ∑ _j : Fin (Nat.log 2 k + 3) × Fin s,
          (1 + k * (1 + ∑ i, (c i).size)) :=
        sum_le_sum (fun j _ => Qei c _)
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]; ring
  omega
end AC0Circuit
lemma Qd0 {n k s : ℕ}
    (sample : Qak k k s) (c : Fin k → AC0Circuit n)
    (x : BooleanCube n)
    (h : Qaj sample (fun i => (c i).indicator x) ≠
      (AC0Circuit.andGate c).indicator x) :
    (AC0Circuit.Qas sample c).eval x = true := by
  rw [AC0Circuit.Qbd]
  have hb : Qaj sample (fun i => if (c i).eval x then 1 else 0) ≠
      boolAndValue (fun i => (c i).eval x) := by
    simpa only [AC0Circuit.indicator, AC0Circuit.eval, decide_eq_true_eq, boolAndValue] using h
  refine ⟨?_, QbZ sample _ hb⟩
  intro hall
  apply hb
  rw [Qbm sample _ hall]
  exact (if_pos hall).symm
lemma Qdc {n k : ℕ} (s : ℕ)
    (c : Fin k → AC0Circuit n) (x : BooleanCube n) :
    (gateSamplingLaw k k s).probability
      (fun sample => (AC0Circuit.Qas sample c).eval x = true) ≤
        (7 / 8 : ℝ) ^ s := by
  by_cases hall : ∀ i, (c i).eval x = true
  · have hz : (gateSamplingLaw k k s).probability
        (fun sample => (AC0Circuit.Qas sample c).eval x = true) = 0 := by
      have he (sample : Qak k k s) :
          ¬(AC0Circuit.Qas sample c).eval x = true := by
        intro h
        exact ((AC0Circuit.Qbd sample c x).mp h).1 hall
      unfold FiniteLaw.probability
      simp only [if_neg (he _)]
      exact FiniteLaw.average_const (gateSamplingLaw k k s) 0
    rw [hz]
    positivity
  · have hnonempty : (Qap (fun i => (c i).eval x)).Nonempty := by
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine ⟨i, ?_⟩
      cases hb : (c i).eval x <;> simp_all [Qap]
    have hcard : (Qap (fun i => (c i).eval x)).card ≤ k := by
      exact (card_le_card (filter_subset _ _)).trans_eq (card_fin k)
    apply le_trans ((gateSamplingLaw k k s).QaC ?_)
      (QbK k k s _ hnonempty hcard)
    intro sample hsample
    exact (AC0Circuit.Qbd sample c x).mp hsample |>.2
theorem Qc5 {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : Fin k → AC0Circuit n) :
    ∃ sample : Qak k k s,
      ν.probability (fun x => (AC0Circuit.Qas sample c).eval x = true) ≤
        (7 / 8 : ℝ) ^ s := by
  exact QbG (gateSamplingLaw k k s) ν _
    (Qdc s c)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace AC0Circuit
noncomputable def Qaz {n k s : ℕ}
    (sample : Qak k k s) (c E : Fin k → AC0Circuit n) : AC0Circuit n :=
  QaG (fun i : Option (Fin k) => match i with
    | none => Qas sample c
    | some i => E i)
lemma Qa7 {n k s : ℕ}
    (sample : Qak k k s) (c E : Fin k → AC0Circuit n)
    (x : BooleanCube n) :
    (Qaz sample c E).eval x = true ↔
      (Qas sample c).eval x = true ∨ ∃ i, (E i).eval x = true := by
  simp only [Qaz, Qa5, Option.exists]
lemma Qby {n k s : ℕ}
    (sample : Qak k k s) (c E : Fin k → AC0Circuit n) :
    (Qaz sample c E).size =
      1 + (Qas sample c).size + ∑ i, (E i).size := by
  simp only [Qaz, Qa6, Fintype.sum_option]
  omega
lemma Qbx {n k s d D : ℕ}
    (sample : Qak k k s) (c E : Fin k → AC0Circuit n)
    (hc : ∀ i, (c i).depth ≤ d) (hE : ∀ i, (E i).depth ≤ D)
    (hd : d + 4 ≤ D) :
    (Qaz sample c E).depth ≤ D + 1 := by
  apply Qa4
  intro i
  cases i with
  | none => exact (Qdb sample c hc).trans hd
  | some i => exact hE i
end AC0Circuit
theorem QbF {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c E : Fin k → AC0Circuit n)
    (P : Fin k → BooleanCube n → ℝ) (δ : Fin k → ℝ)
    (hδ : ∀ i, ν.probability (fun x => (E i).eval x = true) ≤ δ i)
    (hcorrect : ∀ i x, (E i).eval x ≠ true → P i x = (c i).indicator x) :
    ∃ sample : Qak k k s,
      ν.probability (fun x => (AC0Circuit.Qaz sample c E).eval x = true) ≤
        (7 / 8 : ℝ) ^ s + ∑ i, δ i ∧
      ∀ x, (AC0Circuit.Qaz sample c E).eval x ≠ true →
        Qaj sample (fun i => P i x) = (AC0Circuit.andGate c).indicator x := by
  obtain ⟨sample, hs⟩ := Qc5 ν s c
  refine ⟨sample, ?_, ?_⟩
  · let events : Option (Fin k) → BooleanCube n → Prop
      | none => fun x => (AC0Circuit.Qas sample c).eval x = true
      | some i => fun x => (E i).eval x = true
    have hcover : ∀ x,
        (AC0Circuit.Qaz sample c E).eval x = true → ∃ i, events i x := by
      intro x hx
      rcases (AC0Circuit.Qa7 sample c E x).mp hx with h | ⟨i, hi⟩
      · exact ⟨none, h⟩
      · exact ⟨some i, hi⟩
    calc
      _ ≤ ν.probability (fun x => ∃ i, events i x) := ν.QaC hcover
      _ ≤ ∑ i, ν.probability (events i) := ν.Qa0 events
      _ = ν.probability (events none) + ∑ i : Fin k, ν.probability (events (some i)) := by
        simp only [Fintype.sum_option]
      _ ≤ _ := add_le_add hs (sum_le_sum (fun i _ => hδ i))
  · intro x hx
    have hc : ∀ i, P i x = (c i).indicator x := by
      intro i
      apply hcorrect i x
      intro hi
      exact hx ((AC0Circuit.Qa7 sample c E x).mpr (Or.inr ⟨i, hi⟩))
    have hp : (fun i => P i x) = fun i => (c i).indicator x := funext hc
    rw [hp]
    by_contra h
    have hlocal := Qd0 sample c x h
    exact hx ((AC0Circuit.Qa7 sample c E x).mpr (Or.inl hlocal))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb7 {k : ℕ} (S : Finset (Fin k)) (u : Fin k → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) :
    |andGateFactor S u| ≤ 1 + (k : ℝ) * (1 + B) := by
  have hcard : (S.card : ℝ) ≤ k := by
    exact_mod_cast (card_le_card (subset_univ S)).trans_eq (card_fin k)
  calc
    _ ≤ |(1 : ℝ)| + |∑ i ∈ S, (1 - u i)| := abs_sub _ _
    _ ≤ 1 + ∑ i ∈ S, |1 - u i| := by
      simpa only [abs_one] using add_le_add (le_refl (1 : ℝ))
        (abs_sum_le_sum_abs (fun i => 1 - u i) S)
    _ ≤ 1 + ∑ _i ∈ S, (1 + B) := by
      apply add_le_add (le_refl (1 : ℝ))
      apply sum_le_sum
      intro i _
      exact (abs_sub _ _).trans
        (by simpa only [abs_one] using (add_le_add (le_refl (1 : ℝ)) (hu i)))
    _ = 1 + (S.card : ℝ) * (1 + B) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (le_refl (1 : ℝ))
      (mul_le_mul_of_nonneg_right hcard (by positivity))
lemma QbY {k s : ℕ} (sample : Qak k k s)
    (u : Fin k → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, |u i| ≤ B) :
    |Qaj sample u| ≤
      (1 + (k : ℝ) * (1 + B)) ^ (s * (Nat.log 2 k + 3)) := by
  calc
    _ = ∏ a : Fin (Nat.log 2 k + 3), ∏ j : Fin s,
        |andGateFactor (Qae (sample a j)) u| := by
      simp only [Qaj, abs_prod]
    _ ≤ ∏ _a : Fin (Nat.log 2 k + 3), ∏ _j : Fin s,
        (1 + (k : ℝ) * (1 + B)) := by
      apply prod_le_prod
      · intro a _
        exact prod_nonneg (fun _ _ => abs_nonneg _)
      · intro a _
        exact prod_le_prod (fun _ _ => abs_nonneg _)
          (fun j _ => Qb7 _ u hB hu)
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QbH {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (k s d : ℕ)
    (b : Fin k → BooleanCube n → Bool) (P : Fin k → BooleanCube n → ℝ)
    (hP : ∀ i, WalshDegreeLE (P i) d) (δ : Fin k → ℝ)
    (hδ : ∀ i, ν.probability (fun y => P i y ≠ if b i y then 1 else 0) ≤ δ i) :
    ∃ Q : BooleanCube n → ℝ,
      WalshDegreeLE Q (d * s * (Nat.log 2 k + 3)) ∧
      ν.probability (fun y => Q y ≠ boolAndValue (fun i => b i y)) ≤
        (7 / 8 : ℝ) ^ s + ∑ i, δ i := by
  obtain ⟨x, hx⟩ := Qc1 ν k s (fun y i => b i y)
  let Q := fun y => Qaj x (fun i => P i y)
  refine ⟨Q, Qbn x P d hP, ?_⟩
  let E : Option (Fin k) → BooleanCube n → Prop
    | none => fun y => Qaj x (fun i => if b i y then 1 else 0) ≠
        boolAndValue (fun i => b i y)
    | some i => fun y => P i y ≠ if b i y then 1 else 0
  have hcover : ∀ y, Q y ≠ boolAndValue (fun i => b i y) → ∃ i, E i y := by
    intro y hy
    by_cases hc : ∃ i, P i y ≠ if b i y then 1 else 0
    · obtain ⟨i, hi⟩ := hc
      exact ⟨some i, hi⟩
    · have heq : (fun i => P i y) = fun i => if b i y then 1 else 0 := by
        funext i
        by_contra hi
        exact hc ⟨i, hi⟩
      refine ⟨none, ?_⟩
      change Qaj x (fun i => if b i y then 1 else 0) ≠ _
      simpa only [Q, heq] using hy
  calc
    ν.probability (fun y => Q y ≠ boolAndValue (fun i => b i y)) ≤
        ν.probability (fun y => ∃ i, E i y) := ν.QaC hcover
    _ ≤ ∑ i : Option (Fin k), ν.probability (E i) := ν.Qa0 E
    _ = ν.probability (E none) + ∑ i : Fin k, ν.probability (E (some i)) := by
      simp only [Fintype.sum_option]
    _ ≤ (7 / 8 : ℝ) ^ s + ∑ i, δ i :=
      add_le_add hx (sum_le_sum (fun i _ => hδ i))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma WalshDegreeLE.mono {n p q : ℕ} {F : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F p) (hpq : p ≤ q) : WalshDegreeLE F q := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun S => if S.card ≤ p then a S else 0, ?_⟩
  intro x
  rw [ha]
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases hS : S.card ≤ p
  · simp [hS, hS.trans hpq]
  · simp [hS]
lemma QaX {n : ℕ} (i : Fin n) (b : Bool) :
    WalshDegreeLE (AC0Circuit.literal i b).indicator 1 := by
  have hw : WalshDegreeLE (walsh {i}) 1 := WalshDegreeLE.of_walsh {i} (by simp)
  have hp := (WalshDegreeLE.const (n := n) (1 / 2) 1).sub (hw.smul (1 / 2))
  have hn := (WalshDegreeLE.const (n := n) 1 1).sub hp
  cases b
  · convert! hn using 1
    funext x
    simp only [AC0Circuit.indicator, AC0Circuit.eval, Bool.false_eq_true, ite_false,
      walsh, prod_singleton]
    cases x i <;> norm_num [booleanSign]
  · convert! hp using 1
    funext x
    simp only [AC0Circuit.indicator, AC0Circuit.eval, ite_true, walsh, prod_singleton]
    cases x i <;> norm_num [booleanSign]
namespace AC0Circuit
def Qat {n : ℕ} (s : ℕ) : AC0Circuit n → ℕ
  | .literal _ _ => 1
  | .andGate (k := k) children =>
    (univ.sup fun i => Qat s (children i)) * s * (Nat.log 2 k + 3)
  | .orGate (k := k) children =>
    (univ.sup fun i => Qat s (children i)) * s * (Nat.log 2 k + 3)
end AC0Circuit
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace AC0Circuit
noncomputable def sampleNormBound {n : ℕ} (s : ℕ) : AC0Circuit n → ℝ
  | .literal _ _ => 1
  | .andGate (k := k) c =>
    1 + (1 + (k : ℝ) * (2 + ∑ i, sampleNormBound s (c i))) ^ (s * (Nat.log 2 k + 3))
  | .orGate (k := k) c =>
    1 + (1 + (k : ℝ) * (2 + ∑ i, sampleNormBound s (c i))) ^ (s * (Nat.log 2 k + 3))
def QaA {n : ℕ} (s : ℕ) : AC0Circuit n → ℕ
  | .literal _ _ => 1
  | .andGate (k := k) c =>
    4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
      (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, QaA s (c i)
  | .orGate (k := k) c =>
    4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
      (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, QaA s (c i)
lemma QaS {n : ℕ} (s : ℕ) (c : AC0Circuit n) :
    0 ≤ c.sampleNormBound s := by
  induction c with
  | literal i b => exact zero_le_one
  | andGate c ih | orGate c ih =>
    have hh : 0 ≤ ∑ i, (c i).sampleNormBound s := sum_nonneg (fun i _ => ih i)
    simp only [sampleNormBound]
    positivity
lemma QaZ {n : ℕ} (c : AC0Circuit n) (x : BooleanCube n) :
    c.negate.indicator x = 1 - c.indicator x := by
  have he : c.negate.eval x = !(c.eval x) := by
    apply Bool.eq_iff_iff.mpr
    rw [negate_eval]
    simp
  simp only [indicator, he]
  cases c.eval x <;> norm_num
end AC0Circuit
structure Qay {n : ℕ} (ν : FiniteLaw (BooleanCube n))
    (s : ℕ) (c : AC0Circuit n) where
  polynomial : BooleanCube n → ℝ
  error : AC0Circuit n
  degree_bound : WalshDegreeLE polynomial (c.Qat s)
  error_depth : error.depth ≤ 4 * c.depth + 1
  error_size : error.size ≤ c.QaA s
  error_probability : ν.probability (fun x => error.eval x = true) ≤
    (c.size : ℝ) * (7 / 8 : ℝ) ^ s
  exact_off_error : ∀ x, error.eval x ≠ true → polynomial x = c.indicator x
  norm_bound : ∀ x, |polynomial x| ≤ c.sampleNormBound s
noncomputable def Qay.literal {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (i : Fin n) (b : Bool) :
    Qay ν s (.literal i b) where
  polynomial := (AC0Circuit.literal i b).indicator
  error := AC0Circuit.falseCircuit n
  degree_bound := QaX i b
  error_depth := by simp [AC0Circuit.falseCircuit, AC0Circuit.depth]
  error_size := by simp [AC0Circuit.falseCircuit, AC0Circuit.size, AC0Circuit.QaA]
  error_probability := by
    simp only [AC0Circuit.QbI, Bool.false_eq_true, FiniteLaw.probability,
      ite_false, FiniteLaw.average_const]
    positivity
  exact_off_error := fun _ _ => rfl
  norm_bound := by
    intro x
    unfold AC0Circuit.indicator
    split_ifs <;> norm_num [AC0Circuit.sampleNormBound]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qay.andGate {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : Fin k → AC0Circuit n)
    (H : ∀ i, Qay ν s (c i)) :
    Qay ν s (.andGate c) := by
  let P := fun i => (H i).polynomial
  let E := fun i => (H i).error
  let hs := QbF ν s c E P
    (fun i => ((c i).size : ℝ) * (7 / 8 : ℝ) ^ s)
    (fun i => (H i).error_probability) (fun i => (H i).exact_off_error)
  let sample := Classical.choose hs
  have hprob := (Classical.choose_spec hs).1
  have hexact := (Classical.choose_spec hs).2
  refine
    { polynomial := fun x => Qaj sample (fun i => P i x)
      error := AC0Circuit.Qaz sample c E
      degree_bound := ?_
      error_depth := ?_
      error_size := ?_
      error_probability := ?_
      exact_off_error := hexact
      norm_bound := ?_ }
  · exact Qbn sample P _ (fun i =>
      ((H i).degree_bound).mono
        (le_sup (f := fun j => (c j).Qat s) (mem_univ i)))
  · let D := univ.sup (fun i => (c i).depth)
    have hc (i : Fin k) : (c i).depth ≤ D :=
      le_sup (f := fun j => (c j).depth) (mem_univ i)
    have hE (i : Fin k) : (E i).depth ≤ 4 * D + 4 := by
      have hh := (H i).error_depth
      have hd := hc i
      dsimp only [E]
      omega
    have hh := AC0Circuit.Qbx sample c E hc hE (by omega)
    change (AC0Circuit.Qaz sample c E).depth ≤ 4 * (1 + D) + 1
    omega
  · rw [AC0Circuit.Qby]
    have hs := AC0Circuit.QbJ sample c
    have he : ∑ i, (E i).size ≤ ∑ i, (c i).QaA s :=
      sum_le_sum (fun i _ => (H i).error_size)
    change 1 + (AC0Circuit.Qas sample c).size + ∑ i, (E i).size ≤
      4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, (c i).QaA s
    omega
  · convert! hprob using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]
  · intro x
    let B := ∑ i, (c i).sampleNormBound s
    have hB : 0 ≤ B := sum_nonneg (fun i _ => AC0Circuit.QaS s (c i))
    have hP (i : Fin k) : |P i x| ≤ B :=
      ((H i).norm_bound x).trans
        (single_le_sum (fun j _ => AC0Circuit.QaS s (c j)) (mem_univ i))
    have hb := QbY sample (fun i => P i x) hB hP
    have hp : (1 + (k : ℝ) * (1 + B)) ^ (s * (Nat.log 2 k + 3)) ≤
        (1 + (k : ℝ) * (2 + B)) ^ (s * (Nat.log 2 k + 3)) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    change |Qaj sample (fun i => P i x)| ≤
      1 + (1 + (k : ℝ) * (2 + B)) ^ (s * (Nat.log 2 k + 3))
    linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qay.orGate {n k : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : Fin k → AC0Circuit n)
    (H : ∀ i, Qay ν s (c i)) :
    Qay ν s (.orGate c) := by
  let P := fun i x => 1 - (H i).polynomial x
  let E := fun i => (H i).error
  let c' := fun i => (c i).negate
  have hcorrect (i : Fin k) (x : BooleanCube n) (hx : (E i).eval x ≠ true) :
      P i x = (c' i).indicator x := by
    change 1 - (H i).polynomial x = (c i).negate.indicator x
    rw [(H i).exact_off_error x hx, AC0Circuit.QaZ]
  let hs := QbF ν s c' E P
    (fun i => ((c i).size : ℝ) * (7 / 8 : ℝ) ^ s)
    (fun i => (H i).error_probability) hcorrect
  let sample := Classical.choose hs
  have hprob := (Classical.choose_spec hs).1
  have hexact := (Classical.choose_spec hs).2
  refine
    { polynomial := fun x => 1 - Qaj sample (fun i => P i x)
      error := AC0Circuit.Qaz sample c' E
      degree_bound := ?_
      error_depth := ?_
      error_size := ?_
      error_probability := ?_
      exact_off_error := ?_
      norm_bound := ?_ }
  · let d := univ.sup (fun i => (c i).Qat s)
    have hP (i : Fin k) : WalshDegreeLE (P i) d :=
      (WalshDegreeLE.const 1 d).sub ((H i).degree_bound.mono
        (le_sup (f := fun j => (c j).Qat s) (mem_univ i)))
    exact (WalshDegreeLE.const 1 _).sub (Qbn sample P d hP)
  · let D := univ.sup (fun i => (c i).depth)
    have hc (i : Fin k) : (c' i).depth ≤ D := by
      simpa only [c', AC0Circuit.negate_depth] using
        (le_sup (f := fun j => (c j).depth) (mem_univ i))
    have hE (i : Fin k) : (E i).depth ≤ 4 * D + 4 := by
      have hh := (H i).error_depth
      have hd := le_sup (f := fun j => (c j).depth) (mem_univ i)
      change (H i).error.depth ≤ 4 * D + 4
      omega
    have hh := AC0Circuit.Qbx sample c' E hc hE (by omega)
    change (AC0Circuit.Qaz sample c' E).depth ≤ 4 * (1 + D) + 1
    omega
  · rw [AC0Circuit.Qby]
    have hs := AC0Circuit.QbJ sample c'
    simp only [c', AC0Circuit.negate_size] at hs
    have he : ∑ i, (E i).size ≤ ∑ i, (c i).QaA s :=
      sum_le_sum (fun i _ => (H i).error_size)
    change 1 + (AC0Circuit.Qas sample c').size + ∑ i, (E i).size ≤
      4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, (c i).QaA s
    dsimp only [c']
    omega
  · convert! hprob using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]
  · intro x hx
    have hh := hexact x hx
    change 1 - Qaj sample (fun i => P i x) = _
    rw [hh]
    have he := AC0Circuit.QaZ (.orGate c) x
    change (AC0Circuit.andGate c').indicator x = 1 - (AC0Circuit.orGate c).indicator x at he
    rw [he]
    ring
  · intro x
    let B := ∑ i, (c i).sampleNormBound s
    have hB : 0 ≤ B := sum_nonneg (fun i _ => AC0Circuit.QaS s (c i))
    have hP (i : Fin k) : |P i x| ≤ 1 + B := by
      have hi : |(H i).polynomial x| ≤ B :=
        ((H i).norm_bound x).trans
          (single_le_sum (fun j _ => AC0Circuit.QaS s (c j)) (mem_univ i))
      exact (abs_sub _ _).trans (by simpa only [abs_one] using add_le_add (le_refl (1 : ℝ)) hi)
    have hb := QbY sample (fun i => P i x) (by positivity : 0 ≤ 1 + B) hP
    have hbase : 1 + (k : ℝ) * (1 + (1 + B)) = 1 + (k : ℝ) * (2 + B) := by ring
    rw [hbase] at hb
    change |1 - Qaj sample (fun i => P i x)| ≤
      1 + (1 + (k : ℝ) * (2 + B)) ^ (s * (Nat.log 2 k + 3))
    exact (abs_sub _ _).trans (by simpa only [abs_one] using add_le_add (le_refl (1 : ℝ)) hb)
noncomputable def AC0Circuit.certificate {n : ℕ} (ν : FiniteLaw (BooleanCube n))
    (s : ℕ) (c : AC0Circuit n) : Qay ν s c := by
  induction c with
  | literal i b => exact Qay.literal ν s i b
  | andGate c ih => exact Qay.andGate ν s c ih
  | orGate c ih => exact Qay.orGate ν s c ih
end TPC
end OAI
namespace OAI
namespace TPC.AC0Circuit
open Finset
open scoped Classical
def QaE (m s : ℕ) : ℕ :=
  5 + m + s * (Nat.log 2 m + 3) * (1 + m * (1 + m))
theorem QcZ {n : ℕ} (s : ℕ) (c : AC0Circuit n)
    (m : ℕ) (hm : c.size ≤ m) :
    c.QaA s ≤ QaE m s * c.size := by
  induction c generalizing m with
  | literal i b =>
    simp only [QaA, size, mul_one, QaE]
    omega
  | @andGate k c ih | @orGate k c ih =>
    have hm' : 1 + ∑ i, (c i).size ≤ m := hm
    have hsize (i : Fin k) : (c i).size ≤ m := by
      have hh := single_le_sum (fun j _ => Nat.zero_le (c j).size) (mem_univ i)
      omega
    have hcount : k ≤ ∑ i, (c i).size := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ ≤ _ := sum_le_sum (fun i _ => (c i).size_pos)
    have hk : k ≤ m := by omega
    have hsum : ∑ i, (c i).QaA s ≤
        QaE m s * ∑ i, (c i).size := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => ih i m (hsize i))
    have hlocal : 4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) ≤ QaE m s := by
      unfold QaE
      have hsumsize : ∑ i, (c i).size ≤ m := by omega
      have hlog := Nat.log_mono_right (b := 2) hk
      gcongr
      norm_num
    change 4 + (∑ i, (c i).size) + s * (Nat.log 2 k + 3) *
        (1 + k * (1 + ∑ i, (c i).size)) + ∑ i, (c i).QaA s ≤
      QaE m s * (1 + ∑ i, (c i).size)
    calc
      _ ≤ QaE m s +
          QaE m s * ∑ i, (c i).size := Nat.add_le_add hlocal hsum
      _ = _ := by ring
end TPC.AC0Circuit
end OAI
namespace OAI
namespace TPC.AC0Circuit
open Finset
open scoped Classical
theorem QdZ {n : ℕ} (s : ℕ) (c : AC0Circuit n)
    (m : ℕ) (hm : c.size ≤ m) :
    c.sampleNormBound s ≤ (2 * ((m : ℝ) + 1) ^ 2) ^
      ((2 * (s * (Nat.log 2 m + 3)) + 2) ^ c.depth) := by
  induction c generalizing m with
  | literal i b =>
    simp only [sampleNormBound, depth, pow_zero, pow_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  | @andGate k c ih | @orGate k c ih =>
    have hm' : 1 + ∑ i, (c i).size ≤ m := hm
    have hsize (i : Fin k) : (c i).size ≤ m := by
      have hh := single_le_sum (fun j _ => Nat.zero_le (c j).size) (mem_univ i)
      omega
    have hcount : k ≤ ∑ i, (c i).size := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ ≤ _ := sum_le_sum (fun i _ => (c i).size_pos)
    have hk : k ≤ m := by omega
    have hkreal : (k : ℝ) ≤ m := by exact_mod_cast hk
    let A : ℝ := 2 * ((m : ℝ) + 1) ^ 2
    let R := s * (Nat.log 2 m + 3)
    let D := univ.sup (fun i => (c i).depth)
    let E := (2 * R + 2) ^ D
    let V := A ^ E
    have hA : 2 ≤ A := by dsimp [A]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hA1 : 1 ≤ A := by linarith
    have hV : 1 ≤ V := one_le_pow₀ hA1
    have hE : 1 ≤ E := by dsimp [E]; exact Nat.one_le_pow D (2 * R + 2) (by omega)
    have hchildren (i : Fin k) : (c i).sampleNormBound s ≤ V := by
      have hdepth := le_sup (f := fun j => (c j).depth) (mem_univ i)
      exact (ih i m (hsize i)).trans (pow_le_pow_right₀ hA1
        (Nat.pow_le_pow_right (by omega : 0 < 2 * R + 2) hdepth))
    have hsum : ∑ i, (c i).sampleNormBound s ≤ (m : ℝ) * V := by
      calc
        _ ≤ ∑ _i : Fin k, V := sum_le_sum (fun i _ => hchildren i)
        _ = (k : ℝ) * V := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hkreal (by linarith)
    have hS0 : 0 ≤ ∑ i, (c i).sampleNormBound s :=
      sum_nonneg (fun i _ => QaS s (c i))
    have hbase : 1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s) ≤ A * V := by
      have hh := mul_le_mul hkreal (add_le_add (le_refl (2 : ℝ)) hsum)
        (by linarith : (0 : ℝ) ≤ 2 + ∑ i, (c i).sampleNormBound s) (Nat.cast_nonneg m)
      have hpoly := mul_le_mul_of_nonneg_left hV
        (show 0 ≤ (m : ℝ) ^ 2 + 4 * m + 2 by positivity)
      dsimp [A]
      nlinarith
    have hnonneg : 0 ≤ 1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s) := by
      positivity
    have hR : s * (Nat.log 2 k + 3) ≤ R :=
      Nat.mul_le_mul_left s (Nat.add_le_add_right (Nat.log_mono_right hk) 3)
    have hpow : (1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s)) ^
        (s * (Nat.log 2 k + 3)) ≤ (A * V) ^ R :=
      (pow_le_pow_left₀ hnonneg hbase _).trans
        (pow_le_pow_right₀ (by nlinarith) hR)
    have heq : (A * V) ^ R = A ^ ((E + 1) * R) := by
      dsimp only [V]
      rw [← pow_succ', ← pow_mul]
    have hplus : 1 + A ^ ((E + 1) * R) ≤ A ^ ((E + 1) * R + 1) := by
      have hz : 1 ≤ A ^ ((E + 1) * R) := one_le_pow₀ hA1
      rw [pow_succ]
      nlinarith
    have hexponent : (E + 1) * R + 1 ≤ (2 * R + 2) ^ (D + 1) := by
      have hRE : R ≤ R * E := by simpa using Nat.mul_le_mul_left R hE
      rw [pow_succ]
      change (E + 1) * R + 1 ≤ E * (2 * R + 2)
      nlinarith
    change 1 + (1 + (k : ℝ) * (2 + ∑ i, (c i).sampleNormBound s)) ^
      (s * (Nat.log 2 k + 3)) ≤ A ^ ((2 * R + 2) ^ (1 + D))
    calc
      _ ≤ 1 + (A * V) ^ R := add_le_add (le_refl (1 : ℝ)) hpow
      _ = 1 + A ^ ((E + 1) * R) := by rw [heq]
      _ ≤ A ^ ((E + 1) * R + 1) := hplus
      _ ≤ _ := pow_le_pow_right₀ hA1 (by simpa [Nat.add_comm] using hexponent)
end TPC.AC0Circuit
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def boolOrValue {k : ℕ} (b : Fin k → Bool) : ℝ :=
  if ∃ i, b i = true then 1 else 0
lemma Qci {k : ℕ} (b : Fin k → Bool) :
    boolAndValue (fun i => !(b i)) = 1 - boolOrValue b := by
  have he : (∀ i, Bool.not (b i) = true) ↔ ¬∃ i, b i = true := by simp
  simp only [boolAndValue, boolOrValue, he]
  split_ifs <;> norm_num
theorem Qc3 {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (k s d : ℕ)
    (b : Fin k → BooleanCube n → Bool) (P : Fin k → BooleanCube n → ℝ)
    (hP : ∀ i, WalshDegreeLE (P i) d) (δ : Fin k → ℝ)
    (hδ : ∀ i, ν.probability (fun y => P i y ≠ if b i y then 1 else 0) ≤ δ i) :
    ∃ Q : BooleanCube n → ℝ,
      WalshDegreeLE Q (d * s * (Nat.log 2 k + 3)) ∧
      ν.probability (fun y => Q y ≠ boolOrValue (fun i => b i y)) ≤
        (7 / 8 : ℝ) ^ s + ∑ i, δ i := by
  let R := fun i y => 1 - P i y
  have hR (i : Fin k) : WalshDegreeLE (R i) d :=
    (WalshDegreeLE.const 1 d).sub (hP i)
  have hδ' (i : Fin k) :
      ν.probability (fun y => R i y ≠ if !(b i y) then 1 else 0) ≤ δ i := by
    apply le_trans (ν.QaC ?_) (hδ i)
    intro y hy heq
    apply hy
    dsimp only [R]
    rw [heq]
    cases b i y <;> norm_num
  obtain ⟨Q, hQ, he⟩ := QbH ν k s d
    (fun i y => !(b i y)) R hR δ hδ'
  refine ⟨fun y => 1 - Q y, (WalshDegreeLE.const 1 _).sub hQ, ?_⟩
  apply le_trans (ν.QaC ?_) he
  intro y hy heq
  apply hy
  change 1 - Q y = _
  rw [heq, Qci]
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem AC0Circuit.exists_polynomial_approximation {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (c : AC0Circuit n) :
    ∃ P : BooleanCube n → ℝ, WalshDegreeLE P (c.Qat s) ∧
      ν.probability (fun x => P x ≠ c.indicator x) ≤
        (c.size : ℝ) * (7 / 8 : ℝ) ^ s := by
  induction c with
  | literal i b =>
    refine ⟨(AC0Circuit.literal i b).indicator, QaX i b, ?_⟩
    simp only [ne_eq, not_true_eq_false, FiniteLaw.probability, FiniteLaw.average,
      ite_false, mul_zero, sum_const_zero]
    positivity
  | @andGate k children ih =>
    choose P hP he using ih
    let d := univ.sup (fun i => (children i).Qat s)
    have hdeg i : WalshDegreeLE (P i) d :=
      (hP i).mono (le_sup (f := fun i => (children i).Qat s) (mem_univ i))
    obtain ⟨Q, hQ, herror⟩ := QbH ν k s d
      (fun i => (children i).eval) P hdeg
      (fun i => ((children i).size : ℝ) * (7 / 8 : ℝ) ^ s) he
    refine ⟨Q, hQ, ?_⟩
    have hid (x : BooleanCube n) : (AC0Circuit.andGate children).indicator x =
        boolAndValue (fun i => (children i).eval x) := by
      simp only [AC0Circuit.indicator, AC0Circuit.eval, boolAndValue, decide_eq_true_eq]
    simp only [hid]
    convert! herror using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]
  | @orGate k children ih =>
    choose P hP he using ih
    let d := univ.sup (fun i => (children i).Qat s)
    have hdeg i : WalshDegreeLE (P i) d :=
      (hP i).mono (le_sup (f := fun i => (children i).Qat s) (mem_univ i))
    obtain ⟨Q, hQ, herror⟩ := Qc3 ν k s d
      (fun i => (children i).eval) P hdeg
      (fun i => ((children i).size : ℝ) * (7 / 8 : ℝ) ^ s) he
    refine ⟨Q, hQ, ?_⟩
    have hid (x : BooleanCube n) : (AC0Circuit.orGate children).indicator x =
        boolOrValue (fun i => (children i).eval x) := by
      simp only [AC0Circuit.indicator, AC0Circuit.eval, boolOrValue, decide_eq_true_eq]
    simp only [hid]
    convert! herror using 1
    simp only [AC0Circuit.size, Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul,
      one_mul, sum_mul]
end TPC
end OAI
namespace OAI
namespace TPC.AC0Circuit
open Finset
open scoped Classical
theorem Qb9 {n : ℕ} (s : ℕ) (hs : 1 ≤ s)
    (c : AC0Circuit n) (m : ℕ) (hm : c.size ≤ m) :
    c.Qat s ≤ (s * (Nat.log 2 m + 3)) ^ c.depth := by
  induction c generalizing m with
  | literal i b => simp [Qat, depth]
  | @andGate k children ih | @orGate k children ih =>
    have hm' : 1 + ∑ i, (children i).size ≤ m := hm
    have hsize (i : Fin k) : (children i).size ≤ m := by
      have hh := single_le_sum (fun j _ => Nat.zero_le (children j).size) (mem_univ i)
      omega
    have hcount : k ≤ ∑ i, (children i).size := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ ≤ _ := sum_le_sum (fun i _ => (children i).size_pos)
    have hk : k ≤ m := by omega
    let B := s * (Nat.log 2 m + 3)
    let D := univ.sup (fun i => (children i).depth)
    have hB : 0 < B := by dsimp [B]; positivity
    have hsup : (univ.sup fun i => (children i).Qat s) ≤ B ^ D := by
      apply Finset.sup_le
      intro i _
      exact (ih i m (hsize i)).trans
        (Nat.pow_le_pow_right hB (le_sup (f := fun i => (children i).depth) (mem_univ i)))
    have hlog : s * (Nat.log 2 k + 3) ≤ B :=
      Nat.mul_le_mul_left s (Nat.add_le_add_right (Nat.log_mono_right hk) 3)
    change (univ.sup fun i => (children i).Qat s) * s *
      (Nat.log 2 k + 3) ≤ B ^ (1 + D)
    calc
      _ ≤ B ^ D * s * (Nat.log 2 k + 3) := by gcongr
      _ = B ^ D * (s * (Nat.log 2 k + 3)) := by ring
      _ ≤ B ^ D * B := Nat.mul_le_mul_left _ hlog
      _ = B ^ (1 + D) := by rw [Nat.add_comm 1 D, pow_succ]
end TPC.AC0Circuit
end OAI
namespace OAI
namespace TPC
theorem AC0Circuit.polynomial_error_approximation {n : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (s : ℕ) (hs : 1 ≤ s) (c : AC0Circuit n) :
    ∃ (P : BooleanCube n → ℝ) (E : AC0Circuit n),
      WalshDegreeLE P ((s * (Nat.log 2 c.size + 3)) ^ c.depth) ∧
      E.depth ≤ 4 * c.depth + 1 ∧
      E.size ≤ QaE c.size s * c.size ∧
      ν.probability (fun x => E.eval x = true) ≤ (c.size : ℝ) * (7 / 8 : ℝ) ^ s ∧
      (∀ x, E.eval x ≠ true → P x = c.indicator x) ∧
      ∀ x, |P x| ≤ (2 * ((c.size : ℝ) + 1) ^ 2) ^
        ((2 * (s * (Nat.log 2 c.size + 3)) + 2) ^ c.depth) := by
  let H := c.certificate ν s
  refine ⟨H.polynomial, H.error, ?_, H.error_depth, ?_, H.error_probability,
    H.exact_off_error, ?_⟩
  · exact H.degree_bound.mono (AC0Circuit.Qb9 s hs c c.size le_rfl)
  · exact H.error_size.trans (AC0Circuit.QcZ s c c.size le_rfl)
  · intro x
    exact (H.norm_bound x).trans (AC0Circuit.QdZ s c c.size le_rfl)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma walsh_kernel {n : ℕ} (x y : BooleanCube n) :
    (∑ S : Finset (Fin n), walsh S x * walsh S y) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have heq : (∑ S : Finset (Fin n), walsh S x * walsh S y) =
      ∏ i : Fin n, (1 + booleanSign (x i) * booleanSign (y i)) := by
    simp only [walsh, ← prod_mul_distrib]
    simpa using (prod_one_add (f := fun i : Fin n =>
      booleanSign (x i) * booleanSign (y i)) univ).symm
  rw [heq]
  by_cases hxy : x = y
  · subst y
    norm_num
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      simpa only [funext_iff, not_forall] using hxy
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [booleanSign]
theorem walsh_inversion {n : ℕ} (f : BooleanCube n → ℝ) (x : BooleanCube n) :
    (∑ S : Finset (Fin n), Qac f S * walsh S x) = f x := by
  have heq : (∑ S : Finset (Fin n), Qac f S * walsh S x) =
      cubeAverage (fun y => f y * ∑ S : Finset (Fin n), walsh S y * walsh S x) := by
    simp only [mul_sum, cubeAverage_sum]
    apply sum_congr rfl
    intro S _
    unfold Qac
    have hp : (fun y => f y * (walsh S y * walsh S x)) =
        fun y => walsh S x * (f y * walsh S y) := by funext y; ring
    rw [hp, Qai, mul_comm]
  rw [heq]
  simp only [walsh_kernel, cubeAverage, mul_ite, mul_zero]
  simp [Fintype.card_bool, eq_comm]
theorem walsh_parseval {n : ℕ} (f : BooleanCube n → ℝ) :
    cubeAverage (fun x => (f x) ^ 2) =
      ∑ S : Finset (Fin n), (Qac f S) ^ 2 := by
  have heq : (fun x => (f x) ^ 2) = fun x =>
      ∑ S : Finset (Fin n), Qac f S * (f x * walsh S x) := by
    funext x
    calc
      _ = f x * (∑ S : Finset (Fin n), Qac f S * walsh S x) := by
        rw [walsh_inversion]
        ring
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro S _
        ring
  rw [heq, cubeAverage_sum]
  apply sum_congr rfl
  intro S _
  rw [Qai]
  change Qac f S * Qac f S = _
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def walshTruncation {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ)
    (x : BooleanCube n) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ t),
    Qac f S * walsh S x
lemma Qeo {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    WalshDegreeLE (walshTruncation f t) t := ⟨Qac f, fun _ => rfl⟩
lemma Qen {n : ℕ} (f : BooleanCube n → ℝ)
    (t : ℕ) (S : Finset (Fin n)) :
    Qac (walshTruncation f t) S =
      if S.card ≤ t then Qac f S else 0 := by
  unfold Qac walshTruncation
  simp only [sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, Qai, QaR]
  simp [Qac]
lemma Qem {n : ℕ} (f g : BooleanCube n → ℝ)
    (S : Finset (Fin n)) :
    Qac (fun x => f x - g x) S =
      Qac f S - Qac g S := by
  unfold Qac
  simp only [sub_mul, cubeAverage_sub]
theorem Qa2 {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => t < S.card),
        (Qac f S) ^ 2 := by
  rw [walsh_parseval, sum_filter]
  apply sum_congr rfl
  intro S _
  rw [Qem, Qen]
  by_cases hS : S.card ≤ t
  · simp [hS, Nat.not_lt.mpr hS]
  · simp [hS, Nat.lt_of_not_ge hS]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def restrictCube {n : ℕ} (L : Finset (Fin n))
    (y x : BooleanCube n) : BooleanCube n := fun i => if i ∈ L then x i else y i
lemma Qb4 {n : ℕ} (L S : Finset (Fin n)) (y x : BooleanCube n) :
    walsh S (restrictCube L y x) = walsh (S \ L) y * walsh (S ∩ L) x := by
  have hu : S \ L ∪ S ∩ L = S := sdiff_union_inter S L
  calc
    _ = walsh (S \ L) (restrictCube L y x) *
        walsh (S ∩ L) (restrictCube L y x) := by
      simp only [walsh, ← prod_union (disjoint_sdiff_inter S L), hu]
    _ = _ := by
      congr 1
      · apply prod_congr rfl
        intro i hi
        simp only [restrictCube, if_neg (mem_sdiff.mp hi).2]
      · apply prod_congr rfl
        intro i hi
        simp only [restrictCube, if_pos (mem_inter.mp hi).2]
lemma WalshDegreeLE.restrict {n t : ℕ} {F : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F t) (L : Finset (Fin n)) (y : BooleanCube n) :
    WalshDegreeLE (fun x => F (restrictCube L y x)) t := by
  obtain ⟨a, ha⟩ := hF
  have heq : (fun x => F (restrictCube L y x)) = fun x =>
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ t),
        (a S * walsh (S \ L) y) * walsh (S ∩ L) x := by
    funext x
    rw [ha]
    apply sum_congr rfl
    intro S _
    rw [Qb4]
    ring
  rw [heq]
  apply WalshDegreeLE.sum
  intro S hS
  apply WalshDegreeLE.smul
  apply WalshDegreeLE.of_walsh
  exact (card_le_card inter_subset_left).trans (mem_filter.mp hS).2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qaa (n : ℕ) := Fin n → Option Bool
namespace Qaa
def apply {n : ℕ} (ρ : Qaa n) (x : BooleanCube n) : BooleanCube n :=
  fun i => (ρ i).getD (x i)
def Extends {n : ℕ} (ρ τ : Qaa n) : Prop :=
  ∀ i b, ρ i = some b → τ i = some b
def assign {n : ℕ} (ρ : Qaa n) (S : Finset (Fin n))
    (x : BooleanCube n) : Qaa n := fun i => if i ∈ S then some (x i) else ρ i
def free {n : ℕ} (ρ : Qaa n) : Finset (Fin n) :=
  univ.filter (fun i => ρ i = none)
@[simp] lemma assign_empty {n : ℕ} (ρ : Qaa n) (x : BooleanCube n) :
    ρ.assign ∅ x = ρ := by funext i; simp [assign]
lemma assign_insert {n : ℕ} (ρ : Qaa n) (S : Finset (Fin n))
    (x : BooleanCube n) (i : Fin n) :
    ρ.assign (insert i S) x = assign (Function.update ρ i (some (x i))) S x := by
  funext j
  by_cases hji : j = i <;> by_cases hj : j ∈ S <;> simp [assign, hji, hj]
lemma Qb8 {n : ℕ} (ρ : Qaa n) (S : Finset (Fin n))
    (hS : S ⊆ ρ.free) (x : BooleanCube n) :
    (ρ.assign S x).apply x = ρ.apply x := by
  funext i
  by_cases hi : i ∈ S
  · have hρ : ρ i = none := (mem_filter.mp (hS hi)).2
    simp [assign, apply, hi, hρ]
  · simp [assign, apply, hi]
lemma assign_extends {n : ℕ} (ρ : Qaa n) (S : Finset (Fin n))
    (hS : S ⊆ ρ.free) (x : BooleanCube n) : ρ.Extends (ρ.assign S x) := by
  intro i b hb
  have hi : i ∉ S := by
    intro hi
    have hn := (mem_filter.mp (hS hi)).2
    rw [hb] at hn
    cases hn
  simp [assign, hi, hb]
lemma extends_trans {n : ℕ} {ρ σ τ : Qaa n}
    (hρσ : ρ.Extends σ) (hστ : σ.Extends τ) : ρ.Extends τ :=
  fun i b hb => hστ i b (hρσ i b hb)
end Qaa
structure CubeTerm (n : ℕ) where
  support : Finset (Fin n)
  value : BooleanCube n
namespace CubeTerm
def eval {n : ℕ} (C : CubeTerm n) (x : BooleanCube n) : Bool :=
  decide (∀ i ∈ C.support, x i = C.value i)
def Compatible {n : ℕ} (C : CubeTerm n) (ρ : Qaa n) : Prop :=
  ∀ i ∈ C.support, ρ i = none ∨ ρ i = some (C.value i)
def Satisfied {n : ℕ} (C : CubeTerm n) (ρ : Qaa n) : Prop :=
  ∀ i ∈ C.support, ρ i = some (C.value i)
def live {n : ℕ} (C : CubeTerm n) (ρ : Qaa n) : Finset (Fin n) :=
  C.support.filter (fun i => ρ i = none)
lemma QaY {n : ℕ} (C : CubeTerm n) (ρ : Qaa n) :
    C.live ρ ⊆ ρ.free := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
lemma QbM {n : ℕ} (C : CubeTerm n) {ρ τ : Qaa n}
    (hρ : ¬ C.Compatible ρ) (h : ρ.Extends τ) : ¬ C.Compatible τ := by
  intro hτ
  apply hρ
  intro i hi
  cases hri : ρ i with
  | none => exact Or.inl rfl
  | some b =>
    have hti := h i b hri
    rcases hτ i hi with hn | hv
    · rw [hti] at hn
      cases hn
    · have hb : b = C.value i := Option.some.inj (hti.symm.trans hv)
      exact Or.inr (congrArg some hb)
lemma QcY {n : ℕ} (C : CubeTerm n)
    (ρ : Qaa n) (hρ : ¬ C.Compatible ρ) (x : BooleanCube n) :
    C.eval (ρ.apply x) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  apply hρ
  have he : ∀ i ∈ C.support, ρ.apply x i = C.value i := of_decide_eq_true he
  intro i hi
  cases hr : ρ i with
  | none => exact Or.inl rfl
  | some b =>
    right
    have hb := he i hi
    simpa [Qaa.apply, hr] using hb
lemma Qb0 {n : ℕ} (C : CubeTerm n)
    (ρ : Qaa n) (hρ : C.Compatible ρ) (x : BooleanCube n) :
    C.Satisfied (ρ.assign (C.live ρ) x) ↔ C.eval (ρ.apply x) = true := by
  simp only [Satisfied, eval, decide_eq_true_eq]
  constructor
  · intro hs i hi
    by_cases hl : i ∈ C.live ρ
    · have hn := (mem_filter.mp hl).2
      have hb := hs i hi
      simpa [Qaa.assign, Qaa.apply, hl, hn] using hb
    · have hn : ρ i ≠ none := fun hn => hl (mem_filter.mpr ⟨hi, hn⟩)
      have hv := (hρ i hi).resolve_left hn
      simp [Qaa.apply, hv]
  · intro hx i hi
    by_cases hn : ρ i = none
    · have hl : i ∈ C.live ρ := mem_filter.mpr ⟨hi, hn⟩
      have hv := hx i hi
      simpa [Qaa.assign, Qaa.apply, hl, hn] using hv
    · have hl : i ∉ C.live ρ := fun hl => hn (mem_filter.mp hl).2
      simp [Qaa.assign, hl, (hρ i hi).resolve_left hn]
lemma Qd3 {n : ℕ} (C : CubeTerm n)
    (ρ : Qaa n) (hρ : C.Compatible ρ) :
    C.Satisfied (ρ.assign (C.live ρ) C.value) := by
  rw [C.Qb0 ρ hρ]
  apply decide_eq_true
  intro i hi
  rcases hρ i hi with hn | hv
  · simp [Qaa.apply, hn]
  · simp [Qaa.apply, hv]
end CubeTerm
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma WalshDegreeLE.add {n d : ℕ} {F G : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F d) (hG : WalshDegreeLE G d) :
    WalshDegreeLE (fun x => F x + G x) d := by
  have h := hF.sub (hG.smul (-1))
  convert! h using 1
  funext x
  ring
inductive Qab (n : ℕ) where
  | leaf (value : Bool)
  | query (i : Fin n) (low high : Qab n)
namespace Qab
def eval {n : ℕ} : Qab n → BooleanCube n → Bool
  | .leaf b, _ => b
  | .query i low high, x => if x i then high.eval x else low.eval x
def depth {n : ℕ} : Qab n → ℕ
  | .leaf _ => 0
  | .query _ low high => max low.depth high.depth + 1
noncomputable def indicator {n : ℕ} (c : Qab n) (x : BooleanCube n) : ℝ :=
  if c.eval x then 1 else 0
theorem QbQ {n : ℕ} (c : Qab n) :
    WalshDegreeLE c.indicator c.depth := by
  induction c with
  | leaf b =>
    cases b <;> exact WalshDegreeLE.const _ _
  | query i low high hl hh =>
    let d := max low.depth high.depth
    have hlow : WalshDegreeLE low.indicator d := hl.mono (Nat.le_max_left _ _)
    have hhigh : WalshDegreeLE high.indicator d := hh.mono (Nat.le_max_right _ _)
    have hbit := QaX i true
    have hnot := QaX i false
    have h := (hnot.mul hlow).add (hbit.mul hhigh)
    have heq : (fun x => (AC0Circuit.literal i false).indicator x * low.indicator x +
        (AC0Circuit.literal i true).indicator x * high.indicator x) =
        (query i low high).indicator := by
      funext x
      cases hx : x i <;>
        simp [indicator, eval, AC0Circuit.indicator, AC0Circuit.eval, hx]
    rw [heq] at h
    simpa only [depth, d, Nat.add_comm 1] using h
end Qab
lemma WalshDegreeLE.high_coefficient_zero {n d : ℕ} {F : BooleanCube n → ℝ}
    (hF : WalshDegreeLE F d) (S : Finset (Fin n)) (hS : d < S.card) :
    Qac F S = 0 := by
  obtain ⟨a, ha⟩ := hF
  unfold Qac
  simp_rw [ha, Finset.sum_mul]
  rw [cubeAverage_sum]
  simp_rw [mul_assoc, Qai, QaR]
  simp [Nat.not_le.mpr hS]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace Qab
def queryVariables {n : ℕ} : List (Fin n) →
    (Qaa n → Qab n) → Qaa n → Qab n
  | [], k, ρ => k ρ
  | i :: is, k, ρ => .query i
      (queryVariables is k (Function.update ρ i (some false)))
      (queryVariables is k (Function.update ρ i (some true)))
lemma QdJ {n : ℕ} (is : List (Fin n))
    (k : Qaa n → Qab n) (ρ : Qaa n)
    (x : BooleanCube n) :
    (queryVariables is k ρ).eval x = (k (ρ.assign is.toFinset x)).eval x := by
  induction is generalizing ρ with
  | nil => simp [queryVariables]
  | cons i is ih =>
    simp only [queryVariables, eval]
    cases hx : x i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [ih]
      have ha := Qaa.assign_insert ρ is.toFinset x i
      rw [hx] at ha
      simp only [List.toFinset_cons, ha]
    · rw [ih]
      have ha := Qaa.assign_insert ρ is.toFinset x i
      rw [hx] at ha
      simp only [List.toFinset_cons, ha]
lemma QeE {n d : ℕ} (is : List (Fin n))
    (k : Qaa n → Qab n)
    (hk : ∀ ρ, (k ρ).depth ≤ d) (ρ : Qaa n) :
    (queryVariables is k ρ).depth ≤ is.length + d := by
  induction is generalizing ρ with
  | nil => simpa only [queryVariables, List.length_nil, Nat.zero_add] using hk ρ
  | cons i is ih =>
    change max _ _ + 1 ≤ _
    have hl := ih (Function.update ρ i (some false))
    have hh := ih (Function.update ρ i (some true))
    have hm := max_le hl hh
    simpa only [List.length_cons, Nat.add_right_comm] using Nat.add_le_add_right hm 1
end Qab
def dnfEval {n : ℕ} (F : List (CubeTerm n)) (x : BooleanCube n) : Bool :=
  F.any (fun C => C.eval x)
noncomputable def Qaq {n : ℕ} :
    List (CubeTerm n) → Qaa n → Qab n
  | [], _ => .leaf false
  | C :: F, ρ =>
      if C.Compatible ρ then
        Qab.queryVariables ((C.live ρ).sort (· ≤ ·))
          (fun τ => if C.Satisfied τ then .leaf true else Qaq F τ) ρ
      else Qaq F ρ
theorem QcA {n : ℕ} (F : List (CubeTerm n))
    (ρ : Qaa n) (x : BooleanCube n) :
    (Qaq F ρ).eval x = dnfEval F (ρ.apply x) := by
  induction F generalizing ρ with
  | nil => simp [Qaq, dnfEval, Qab.eval]
  | cons C F ih =>
    by_cases hC : C.Compatible ρ
    · rw [Qaq, if_pos hC, Qab.QdJ]
      simp only [Finset.sort_toFinset]
      have happly := ρ.Qb8 (C.live ρ) (C.QaY ρ) x
      have hs := C.Qb0 ρ hC x
      by_cases hsat : C.Satisfied (ρ.assign (C.live ρ) x)
      · have he := hs.mp hsat
        simp [hsat, Qab.eval, dnfEval, he]
      · have he : C.eval (ρ.apply x) = false := Bool.eq_false_iff.mpr (mt hs.mpr hsat)
        simp only [hsat, ite_false, ih, happly, dnfEval, List.any_cons, he,
          Bool.false_or]
    · have he := C.QcY ρ hC x
      simp only [Qaq, hC, ite_false, ih, dnfEval, List.any_cons, he,
        Bool.false_or]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace Qab
def negate {n : ℕ} : Qab n → Qab n
  | .leaf b => .leaf (!b)
  | .query i low high => .query i low.negate high.negate
@[simp] lemma negate_eval {n : ℕ} (T : Qab n) (x : BooleanCube n) :
    T.negate.eval x = !(T.eval x) := by
  induction T with
  | leaf b => rfl
  | query i low high hl hh =>
    cases hx : x i <;> simp [negate, eval, hx, hl, hh]
@[simp] lemma negate_depth {n : ℕ} (T : Qab n) : T.negate.depth = T.depth := by
  induction T with
  | leaf b => rfl
  | query i low high hl hh => simp [negate, depth, hl, hh]
end Qab
def CubeTerm.withLiteral {n : ℕ} (C : CubeTerm n) (i : Fin n) (b : Bool) : CubeTerm n :=
  ⟨insert i C.support, Function.update C.value i b⟩
lemma CubeTerm.withLiteral_eval {n : ℕ} (C : CubeTerm n) (i : Fin n) (b : Bool)
    (hc : i ∉ C.support ∨ C.value i = b) (x : BooleanCube n) :
    (C.withLiteral i b).eval x = true ↔ x i = b ∧ C.eval x = true := by
  simp only [eval, decide_eq_true_eq]
  constructor
  · intro h
    have hi := h i (mem_insert_self _ _)
    have hx : x i = b := by simpa [withLiteral] using hi
    refine ⟨hx, ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      exact hx.trans ((hc.resolve_left (not_not.mpr hj)).symm)
    · have hh := h j (mem_insert_of_mem hj)
      simpa [withLiteral, hji] using hh
  · rintro ⟨hi, h⟩ j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa [withLiteral] using hi
    · by_cases hji : j = i
      · subst j
        simpa [withLiteral] using hi
      · simpa [withLiteral, hji] using h j hj
def addDNFLiteral {n : ℕ} (F : List (CubeTerm n)) (i : Fin n) (b : Bool) :
    List (CubeTerm n) :=
  F.flatMap (fun C => if i ∉ C.support ∨ C.value i = b then [C.withLiteral i b] else [])
lemma dnfEval_eq_true {n : ℕ} (F : List (CubeTerm n)) (x : BooleanCube n) :
    dnfEval F x = true ↔ ∃ C ∈ F, C.eval x = true := by
  simp [dnfEval]
lemma Qbo {n : ℕ} (F : List (CubeTerm n)) (i : Fin n) (b : Bool)
    (x : BooleanCube n) :
    dnfEval (addDNFLiteral F i b) x = true ↔ x i = b ∧ dnfEval F x = true := by
  simp only [dnfEval_eq_true, addDNFLiteral, List.mem_flatMap]
  constructor
  · rintro ⟨D, ⟨C, hC, hD⟩, he⟩
    split_ifs at hD with hc
    · have hDC : D = C.withLiteral i b := by simpa using hD
      subst D
      have hh := (C.withLiteral_eval i b hc x).mp he
      exact ⟨hh.1, C, hC, hh.2⟩
    · simp at hD
  · rintro ⟨hxi, C, hC, he⟩
    have hc : i ∉ C.support ∨ C.value i = b := by
      by_cases hi : i ∈ C.support
      · right
        have hh := (of_decide_eq_true he) i hi
        exact hh.symm.trans hxi
      · exact Or.inl hi
    refine ⟨C.withLiteral i b, ⟨C, hC, ?_⟩, (C.withLiteral_eval i b hc x).mpr ⟨hxi, he⟩⟩
    simp [hc]
lemma Qbp {n r : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ r) (i : Fin n) (b : Bool) :
    ∀ C ∈ addDNFLiteral F i b, C.support.card ≤ r + 1 := by
  intro D hD
  obtain ⟨C, hC, hD⟩ := List.mem_flatMap.mp hD
  split_ifs at hD with hc
  · have hDC : D = C.withLiteral i b := by simpa using hD
    subst D
    exact (card_insert_le i C.support).trans (Nat.add_le_add_right (hF C hC) 1)
  · simp at hD
namespace Qab
def toDNF {n : ℕ} : Qab n → List (CubeTerm n)
  | .leaf false => []
  | .leaf true => [⟨∅, fun _ => false⟩]
  | .query i low high => addDNFLiteral low.toDNF i false ++ addDNFLiteral high.toDNF i true
theorem toDNF_eval {n : ℕ} (T : Qab n) (x : BooleanCube n) :
    dnfEval T.toDNF x = T.eval x := by
  apply Bool.eq_iff_iff.mpr
  induction T with
  | leaf b => cases b <;> simp [toDNF, dnfEval, eval, CubeTerm.eval]
  | query i low high hl hh =>
    simp only [toDNF, dnfEval, List.any_append, Bool.or_eq_true]
    change (dnfEval (addDNFLiteral low.toDNF i false) x = true ∨
      dnfEval (addDNFLiteral high.toDNF i true) x = true) ↔ _
    rw [Qbo, Qbo, hl, hh]
    cases hx : x i <;> simp [eval, hx]
theorem toDNF_width {n : ℕ} (T : Qab n) :
    ∀ C ∈ T.toDNF, C.support.card ≤ T.depth := by
  induction T with
  | leaf b => cases b <;> simp [toDNF, depth]
  | query i low high hl hh =>
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact (Qbp low.toDNF hl i false C hC).trans
        (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
    · exact (Qbp high.toDNF hh i true C hC).trans
        (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
end Qab
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
namespace Qab
def restrict {n : ℕ} (ρ : Qaa n) :
    Qab n → Qab n
  | .leaf b => .leaf b
  | .query i low high =>
    match ρ i with
    | none => .query i (low.restrict ρ) (high.restrict ρ)
    | some false => low.restrict ρ
    | some true => high.restrict ρ
@[simp] theorem restrict_eval {n : ℕ} (T : Qab n)
    (ρ : Qaa n) (x : BooleanCube n) :
    (T.restrict ρ).eval x = T.eval (ρ.apply x) := by
  induction T with
  | leaf b => rfl
  | query i low high hl hh =>
    cases hρ : ρ i with
    | none =>
      cases hx : x i <;> simp [restrict, eval, Qaa.apply, hρ, hx, hl, hh]
    | some b =>
      cases b <;> simp [restrict, eval, Qaa.apply, hρ, hl, hh]
theorem QdM {n : ℕ} (T : Qab n)
    (ρ : Qaa n) : (T.restrict ρ).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | query i low high hl hh =>
    cases hρ : ρ i with
    | none => simpa [restrict, hρ, depth] using Nat.add_le_add_right (max_le_max hl hh) 1
    | some b =>
      cases b
      · simpa only [restrict, hρ, depth] using
          hl.trans ((Nat.le_max_left _ _).trans (Nat.le_succ _))
      · simpa only [restrict, hρ, depth] using
          hh.trans ((Nat.le_max_right _ _).trans (Nat.le_succ _))
end Qab
def Qah {n : ℕ} (f : BooleanCube n → Bool) (r : ℕ) : Prop :=
  ∃ T : Qab n, T.depth ≤ r ∧ ∀ x, T.eval x = f x
theorem Qah.restrict {n r : ℕ} {f : BooleanCube n → Bool}
    (h : Qah f r) (ρ : Qaa n) :
    Qah (fun x => f (ρ.apply x)) r := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T.restrict ρ, (T.QdM ρ).trans hT, fun x => by simp [he]⟩
theorem Qah.negate {n r : ℕ} {f : BooleanCube n → Bool}
    (h : Qah f r) : Qah (fun x => !(f x)) r := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T.negate, by simpa using hT, fun x => by simp [he]⟩
@[simp] theorem QeA {n r : ℕ} {f : BooleanCube n → Bool} :
    Qah (fun x => !(f x)) r ↔ Qah f r := by
  constructor
  · intro h
    simpa only [Bool.not_not] using h.negate
  · exact Qah.negate
theorem QbU {n r : ℕ} (i : Fin n) (b : Bool)
    (hr : 1 ≤ r) (ρ : Qaa n) :
    Qah (fun x => (AC0Circuit.literal i b).eval (ρ.apply x)) r := by
  have h : Qah (AC0Circuit.literal i b).eval r := by
    refine ⟨.query i (.leaf (!b)) (.leaf b), ?_, ?_⟩
    · simpa [Qab.depth] using hr
    · intro x
      cases b <;> cases hx : x i <;>
        simp [Qab.eval, AC0Circuit.eval, hx]
  exact h.restrict ρ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace Qaa
lemma free_assign {n : ℕ} (ρ : Qaa n) (S : Finset (Fin n))
    (x : BooleanCube n) : (ρ.assign S x).free = ρ.free \ S := by
  ext i
  simp only [free, mem_filter, mem_univ, true_and, mem_sdiff]
  by_cases hi : i ∈ S <;> simp [assign, hi]
lemma assign_comm {n : ℕ} (ρ : Qaa n) (S T : Finset (Fin n))
    (hST : Disjoint S T) (x y : BooleanCube n) :
    (ρ.assign S x).assign T y = (ρ.assign T y).assign S x := by
  funext i
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
  · exact False.elim (Finset.disjoint_left.mp hST hiS hiT)
  all_goals simp [assign, hiS, hiT]
lemma Qca {n : ℕ} (ρ τ : Qaa n)
    (S : Finset (Fin n)) (hρ : S ⊆ ρ.free) (hτ : S ⊆ τ.free)
    (x y : BooleanCube n) (h : ρ.assign S x = τ.assign S y) : ρ = τ := by
  funext i
  by_cases hi : i ∈ S
  · exact (mem_filter.mp (hρ hi)).2.trans (mem_filter.mp (hτ hi)).2.symm
  · have he := congrFun h i
    simpa [assign, hi] using he
lemma assign_congr_on {n : ℕ} (ρ : Qaa n) (S : Finset (Fin n))
    (x y : BooleanCube n) (h : ∀ i ∈ S, x i = y i) : ρ.assign S x = ρ.assign S y := by
  funext i
  by_cases hi : i ∈ S <;> simp [assign, hi, h i]
end Qaa
namespace CubeTerm
lemma QdA {n : ℕ} (C : CubeTerm n) (ρ : Qaa n)
    (x : BooleanCube n) : Disjoint C.support (ρ.assign (C.live ρ) x).free := by
  apply Finset.disjoint_left.mpr
  intro i hi hf
  rw [Qaa.free_assign] at hf
  have hn := (mem_filter.mp (mem_sdiff.mp hf).1).2
  exact (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨hi, hn⟩)
lemma Qet {n : ℕ} (C : CubeTerm n)
    (ρ : Qaa n) (S : Finset (Fin n)) (hS : Disjoint C.support S)
    (x : BooleanCube n) (hC : C.Compatible ρ) : C.Compatible (ρ.assign S x) := by
  intro i hi
  have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hS hi hs
  simpa [Qaa.assign, hn] using hC i hi
lemma satisfied_mono {n : ℕ} (C : CubeTerm n) {ρ τ : Qaa n}
    (hC : C.Satisfied ρ) (h : ρ.Extends τ) : C.Satisfied τ :=
  fun i hi => h i (C.value i) (hC i hi)
end CubeTerm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure DNFQueryBlock (n : ℕ) where
  term : CubeTerm n
  queried : Finset (Fin n)
  answer : BooleanCube n
namespace DNFQueryBlock
def support {n : ℕ} : List (DNFQueryBlock n) → Finset (Fin n)
  | [] => ∅
  | b :: bs => b.queried ∪ support bs
def length {n : ℕ} : List (DNFQueryBlock n) → ℕ
  | [] => 0
  | b :: bs => b.queried.card + length bs
def image {n : ℕ} : Qaa n → List (DNFQueryBlock n) → Qaa n
  | ρ, [] => ρ
  | ρ, b :: bs => image (ρ.assign b.queried b.term.value) bs
end DNFQueryBlock
inductive Qaf {n : ℕ} :
    List (CubeTerm n) → Qaa n → List (DNFQueryBlock n) → Prop
  | nil (F ρ) : Qaf F ρ []
  | skip {C F ρ bs} (hC : ¬ C.Compatible ρ) (h : Qaf F ρ bs) :
      Qaf (C :: F) ρ bs
  | step {C F ρ bs} (x : BooleanCube n) (hC : C.Compatible ρ)
      (hne : (C.live ρ).Nonempty) (h : Qaf F (ρ.assign (C.live ρ) x) bs) :
      Qaf (C :: F) ρ (⟨C, C.live ρ, x⟩ :: bs)
namespace Qaf
lemma Qa1 {n : ℕ} {F : List (CubeTerm n)} {ρ : Qaa n}
    {bs : List (DNFQueryBlock n)} (h : Qaf F ρ bs) :
    DNFQueryBlock.support bs ⊆ ρ.free := by
  induction h with
  | nil => simp [DNFQueryBlock.support]
  | skip _ _ ih => exact ih
  | @step C F ρ bs x _ _ _ ih =>
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact C.QaY ρ hi
    · have hh := ih hi
      rw [Qaa.free_assign] at hh
      exact (mem_sdiff.mp hh).1
lemma QbL {n : ℕ} {C : CubeTerm n} {F : List (CubeTerm n)}
    {ρ : Qaa n} {bs : List (DNFQueryBlock n)} (x : BooleanCube n)
    (h : Qaf F (ρ.assign (C.live ρ) x) bs) :
    Disjoint (C.live ρ) (DNFQueryBlock.support bs) := by
  apply Finset.disjoint_left.mpr
  intro i hi htail
  have hh := h.Qa1 htail
  rw [Qaa.free_assign] at hh
  exact (mem_sdiff.mp hh).2 hi
lemma QbS {n : ℕ} {F : List (CubeTerm n)}
    {ρ : Qaa n} {bs : List (DNFQueryBlock n)}
    (h : Qaf F ρ bs) :
    DNFQueryBlock.length bs = (DNFQueryBlock.support bs).card := by
  induction h with
  | nil => simp [DNFQueryBlock.length, DNFQueryBlock.support]
  | skip _ _ ih => exact ih
  | @step C F ρ bs x _ _ h ih =>
    simp only [DNFQueryBlock.length, DNFQueryBlock.support]
    rw [card_union_of_disjoint (QbL x h), ih]
lemma Qdy {n : ℕ} {F : List (CubeTerm n)}
    {ρ : Qaa n} {bs : List (DNFQueryBlock n)}
    (h : Qaf F ρ bs) : DNFQueryBlock.length bs ≤ n := by
  rw [h.QbS]
  exact (card_le_card (subset_univ _)).trans_eq (by simp)
end Qaf
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def CubeTerm.slot {n : ℕ} (C : CubeTerm n) (i : Fin n) : ℕ :=
  if hi : i ∈ C.support then (C.support.equivFin ⟨i, hi⟩).val
  else C.support.card
lemma CubeTerm.slot_le {n : ℕ} (C : CubeTerm n) (i : Fin n) :
    C.slot i ≤ C.support.card := by
  unfold slot
  split_ifs with hi
  · exact Nat.le_of_lt (Fin.isLt _)
  · exact le_rfl
lemma CubeTerm.slot_injective {n : ℕ} (C : CubeTerm n) {i j : Fin n}
    (hi : i ∈ C.support) (hj : j ∈ C.support) (h : C.slot i = C.slot j) : i = j := by
  have he : C.support.equivFin ⟨i, hi⟩ = C.support.equivFin ⟨j, hj⟩ := by
    apply Fin.ext
    simpa only [slot, dif_pos hi, dif_pos hj] using h
  exact congrArg Subtype.val (C.support.equivFin.injective he)
namespace DNFQueryBlock
noncomputable def literalCode {n : ℕ} (b : DNFQueryBlock n) : List (ℕ × Bool) :=
  (b.queried.sort (· ≤ ·)).map (fun i => (b.term.slot i, b.answer i))
noncomputable def code {n : ℕ} (b : DNFQueryBlock n) : List (Option (ℕ × Bool)) :=
  b.literalCode.map some ++ [none]
noncomputable def codes {n : ℕ} (bs : List (DNFQueryBlock n)) : List (Option (ℕ × Bool)) :=
  bs.flatMap code
lemma code_length {n : ℕ} (b : DNFQueryBlock n) : b.code.length = b.queried.card + 1 := by
  simp [code, literalCode, Finset.length_sort]
lemma Qdz {n : ℕ} (C : CubeTerm n) (S T : Finset (Fin n))
    (hS : S ⊆ C.support) (hT : T ⊆ C.support) (x y : BooleanCube n)
    (h : literalCode ⟨C, S, x⟩ = literalCode ⟨C, T, y⟩) :
    S = T ∧ ∀ i ∈ S, x i = y i := by
  have hmem (i : Fin n) (hi : i ∈ S) : i ∈ T ∧ x i = y i := by
    have hc : (C.slot i, x i) ∈ literalCode ⟨C, S, x⟩ := by
      apply List.mem_map.mpr
      exact ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩
    rw [h] at hc
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hc
    have hjT : j ∈ T := (Finset.mem_sort _).mp hj
    have hji : j = i := C.slot_injective (hT hjT) (hS hi) (congrArg Prod.fst he)
    subst j
    exact ⟨hjT, (congrArg Prod.snd he).symm⟩
  refine ⟨?_, fun i hi => (hmem i hi).2⟩
  apply Finset.Subset.antisymm (fun i hi => (hmem i hi).1)
  intro i hi
  have hc : (C.slot i, y i) ∈ literalCode ⟨C, T, y⟩ := by
    apply List.mem_map.mpr
    exact ⟨i, (Finset.mem_sort _).mpr hi, rfl⟩
  rw [← h] at hc
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hc
  have hjS : j ∈ S := (Finset.mem_sort _).mp hj
  have hji : j = i := C.slot_injective (hS hjS) (hT hi) (congrArg Prod.fst he)
  exact hji ▸ hjS
end DNFQueryBlock
lemma Qd6 {α : Type*} (xs ys : List α)
    (u v : List (Option α))
    (h : xs.map some ++ none :: u = ys.map some ++ none :: v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, List.cons.inj h |>.2⟩
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hp := List.cons.inj h
      have hxy : x = y := Option.some.inj hp.1
      obtain ⟨hxs, huv⟩ := ih ys hp.2
      exact ⟨by rw [hxy, hxs], huv⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qal (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteLaw (Option Bool) where
  weight b := match b with | none => p | some _ => (1 - p) / 2
  nonneg b := by cases b <;> dsimp <;> positivity
  total := by simp [Fintype.sum_option]; ring
noncomputable def restrictionLaw (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteLaw (Qaa n) :=
  FiniteLaw.independent (fun _ : Fin n => Qal p hp hp1)
theorem QdR {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (ρ : Qaa n) (S : Finset (Fin n)) (hS : S ⊆ ρ.free)
    (x : BooleanCube n) :
    (restrictionLaw n p hp hp1.le).weight ρ =
      (2 * p / (1 - p)) ^ S.card *
        (restrictionLaw n p hp hp1.le).weight (ρ.assign S x) := by
  have hn : 1 - p ≠ 0 := by linarith
  have hpoint (i : Fin n) :
      (Qal p hp hp1.le).weight (ρ i) =
        (if i ∈ S then 2 * p / (1 - p) else 1) *
          (Qal p hp hp1.le).weight (ρ.assign S x i) := by
    by_cases hi : i ∈ S
    · have hρ := (mem_filter.mp (hS hi)).2
      simp only [Qal, Qaa.assign, hi, hρ, ite_true]
      field_simp
    · simp [Qaa.assign, hi]
  change (∏ i, (Qal p hp hp1.le).weight (ρ i)) = _
  simp_rw [hpoint]
  rw [prod_mul_distrib, Fintype.prod_ite_mem, prod_const]
  rfl
theorem FiniteLaw.QdF {α β : Type*}
    [Fintype α] [Fintype β] (μ : FiniteLaw α) (E : α → Prop)
    (encode : α → α × β) (r : ℝ) (hr : 0 ≤ r)
    (hinj : ∀ x, E x → ∀ y, E y → encode x = encode y → x = y)
    (hweight : ∀ x, E x → μ.weight x ≤ r * μ.weight (encode x).1) :
    μ.probability E ≤ Fintype.card β * r := by
  calc
    μ.probability E = ∑ x ∈ (univ : Finset α).filter E, μ.weight x := by
      simp [FiniteLaw.probability, FiniteLaw.average, sum_filter, mul_ite]
    _ ≤ ∑ y : α × β, r * μ.weight y.1 := by
      apply sum_le_sum_of_injOn encode
      · intro x hx y hy h
        exact hinj x (mem_filter.mp hx).2 y (mem_filter.mp hy).2 h
      · exact fun _ _ => mem_univ _
      · exact fun x hx => hweight x (mem_filter.mp hx).2
      · exact fun y _ _ => mul_nonneg hr (μ.nonneg y.1)
    _ = Fintype.card β * r := by
      simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, μ.total]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace DNFQueryBlock
lemma Qbe {n : ℕ} (ρ : Qaa n) (bs : List (DNFQueryBlock n))
    (i : Fin n) (hi : i ∉ support bs) : image ρ bs i = ρ i := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons b bs ih =>
    have hb : i ∉ b.queried := fun hb => hi (mem_union_left _ hb)
    have ht : i ∉ support bs := fun ht => hi (mem_union_right _ ht)
    rw [image, ih _ ht]
    simp [Qaa.assign, hb]
lemma image_extends {n : ℕ} (ρ : Qaa n) (bs : List (DNFQueryBlock n))
    (h : support bs ⊆ ρ.free) : ρ.Extends (image ρ bs) := by
  intro i b hb
  have hi : i ∉ support bs := by
    intro hi
    have hn := (mem_filter.mp (h hi)).2
    rw [hb] at hn
    cases hn
  rw [Qbe ρ bs i hi, hb]
lemma image_free {n : ℕ} (ρ : Qaa n) (bs : List (DNFQueryBlock n)) :
    (image ρ bs).free = ρ.free \ support bs := by
  induction bs generalizing ρ with
  | nil => simp [image, support]
  | cons b bs ih =>
    rw [image, ih, Qaa.free_assign, support]
    ext i
    simp only [mem_sdiff, mem_union]
    tauto
lemma Qdf {n : ℕ} (ρ : Qaa n) (bs : List (DNFQueryBlock n))
    (S : Finset (Fin n)) (hS : Disjoint S (support bs)) (x : BooleanCube n) :
    image (ρ.assign S x) bs = (image ρ bs).assign S x := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons b bs ih =>
    have hh := disjoint_union_right.mp hS
    rw [image, Qaa.assign_comm ρ S b.queried hh.1, ih _ hh.2]
    rfl
lemma image_eq_assign {n : ℕ} (ρ : Qaa n) (bs : List (DNFQueryBlock n)) :
    image ρ bs = ρ.assign (support bs) (fun i => (image ρ bs i).getD false) := by
  funext i
  by_cases hi : i ∈ support bs
  · have hn : image ρ bs i ≠ none := by
      intro hn
      have hf : i ∈ (image ρ bs).free := mem_filter.mpr ⟨mem_univ _, hn⟩
      rw [image_free] at hf
      exact (mem_sdiff.mp hf).2 hi
    cases hb : image ρ bs i with
    | none => exact False.elim (hn hb)
    | some b => simp [Qaa.assign, hi, hb]
  · simp [Qaa.assign, hi, Qbe ρ bs i hi]
lemma Qdh {n : ℕ} (C : CubeTerm n) (ρ : Qaa n)
    (bs : List (DNFQueryBlock n)) (hS : Disjoint C.support (support bs))
    (hC : C.Compatible ρ) : C.Compatible (image ρ bs) := by
  intro i hi
  have hn : i ∉ support bs := fun hs => Finset.disjoint_left.mp hS hi hs
  rw [Qbe ρ bs i hn]
  exact hC i hi
end DNFQueryBlock
namespace Qaf
lemma image_extends {n : ℕ} {F : List (CubeTerm n)} {ρ : Qaa n}
    {bs : List (DNFQueryBlock n)} (h : Qaf F ρ bs) :
    ρ.Extends (DNFQueryBlock.image ρ bs) :=
  DNFQueryBlock.image_extends ρ bs h.Qa1
lemma Qb1 {n : ℕ} {C : CubeTerm n} {F : List (CubeTerm n)}
    {ρ : Qaa n} {bs : List (DNFQueryBlock n)}
    (x : BooleanCube n) (hC : C.Compatible ρ)
    (h : Qaf F (ρ.assign (C.live ρ) x) bs) :
    C.Compatible (DNFQueryBlock.image ρ (⟨C, C.live ρ, x⟩ :: bs)) := by
  have hd : Disjoint C.support (DNFQueryBlock.support bs) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact Finset.disjoint_left.mp (C.QdA ρ x) hi
      (h.Qa1 ht)
  apply DNFQueryBlock.Qdh C _ bs hd
  intro i hi
  exact Or.inr (C.Qd3 ρ hC i hi)
lemma Qb2 {n : ℕ} {C : CubeTerm n} {F : List (CubeTerm n)}
    {ρ : Qaa n} {bs : List (DNFQueryBlock n)}
    (x : BooleanCube n) (h : Qaf F (ρ.assign (C.live ρ) x) bs) :
    (DNFQueryBlock.image ρ (⟨C, C.live ρ, x⟩ :: bs)).assign (C.live ρ) x =
      DNFQueryBlock.image (ρ.assign (C.live ρ) x) bs := by
  change (DNFQueryBlock.image (ρ.assign (C.live ρ) C.value) bs).assign (C.live ρ) x = _
  rw [← DNFQueryBlock.Qdf _ bs _ (QbL x h)]
  congr 1
  funext i
  by_cases hi : i ∈ C.live ρ <;> simp [Qaa.assign, hi]
theorem image_weight {n : ℕ} {F : List (CubeTerm n)} {ρ : Qaa n}
    {bs : List (DNFQueryBlock n)} (h : Qaf F ρ bs)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) :
    (restrictionLaw n p hp hp1.le).weight ρ =
      (2 * p / (1 - p)) ^ DNFQueryBlock.length bs *
        (restrictionLaw n p hp hp1.le).weight (DNFQueryBlock.image ρ bs) := by
  have hw := QdR p hp hp1 ρ (DNFQueryBlock.support bs)
    h.Qa1 (fun i => (DNFQueryBlock.image ρ bs i).getD false)
  rw [← DNFQueryBlock.image_eq_assign, ← h.QbS] at hw
  exact hw
end Qaf
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace DNFQueryBlock
lemma codes_cons {n : ℕ} (b : DNFQueryBlock n) (bs : List (DNFQueryBlock n)) :
    codes (b :: bs) = b.literalCode.map some ++ none :: codes bs := by
  simp [codes, code, List.append_assoc]
lemma Qbw {n : ℕ} (bs : List (DNFQueryBlock n)) : codes bs = [] ↔ bs = [] := by
  cases bs with
  | nil => simp [codes]
  | cons b bs => simp [codes_cons]
end DNFQueryBlock
namespace Qaf
lemma codes_length_le {n : ℕ} {F : List (CubeTerm n)} {ρ : Qaa n}
    {bs : List (DNFQueryBlock n)} (h : Qaf F ρ bs) :
    (DNFQueryBlock.codes bs).length ≤ 2 * DNFQueryBlock.length bs := by
  induction h with
  | nil => simp [DNFQueryBlock.codes, DNFQueryBlock.length]
  | skip _ _ ih => exact ih
  | @step C F ρ bs x _ hne _ ih =>
    have hc : 1 ≤ (C.live ρ).card := card_pos.mpr hne
    simp only [DNFQueryBlock.codes_cons, List.length_append, List.length_map,
      List.length_cons, DNFQueryBlock.literalCode, Finset.length_sort,
      DNFQueryBlock.length]
    omega
lemma QcE {n w : ℕ} {F : List (CubeTerm n)} {ρ : Qaa n}
    {bs : List (DNFQueryBlock n)} (h : Qaf F ρ bs)
    (hF : ∀ C ∈ F, C.support.card ≤ w) :
    ∀ z ∈ DNFQueryBlock.codes bs, ∀ a b, z = some (a, b) → a ≤ w := by
  induction h with
  | nil => simp [DNFQueryBlock.codes]
  | @skip C F ρ bs _ _ ih =>
    exact ih (fun D hD => hF D (List.mem_cons_of_mem C hD))
  | @step C F ρ bs x _ _ _ ih =>
    intro z hz a b hza
    rw [DNFQueryBlock.codes_cons] at hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hz
      obtain ⟨i, hi, hiq⟩ := List.mem_map.mp hq
      have hp : (C.slot i, x i) = (a, b) := Option.some.inj
        ((congrArg some hiq).trans (hqz.trans hza))
      have hslot : C.slot i = a := congrArg Prod.fst hp
      rw [← hslot]
      exact (C.slot_le i).trans (hF C (by simp))
    · rcases List.mem_cons.mp hz with hz | hz
      · rw [hz] at hza
        cases hza
      · exact ih (fun D hD => hF D (List.mem_cons_of_mem C hD)) z hz a b hza
theorem Qdg {n : ℕ} {F : List (CubeTerm n)}
    {ρ τ : Qaa n} {bs cs : List (DNFQueryBlock n)}
    (hρ : Qaf F ρ bs) (hτ : Qaf F τ cs)
    (hi : DNFQueryBlock.image ρ bs = DNFQueryBlock.image τ cs)
    (hc : DNFQueryBlock.codes bs = DNFQueryBlock.codes cs) : ρ = τ := by
  induction F generalizing ρ τ bs cs with
  | nil =>
    cases hρ
    cases hτ
    exact hi
  | cons C F ih =>
    by_cases hb : bs = []
    · subst bs
      have hc' : cs = [] := (DNFQueryBlock.Qbw cs).mp hc.symm
      subst cs
      exact hi
    by_cases hd : cs = []
    · subst cs
      have hb' : bs = [] := (DNFQueryBlock.Qbw bs).mp hc
      exact False.elim (hb hb')
    cases hρ with
    | nil => exact False.elim (hb rfl)
    | skip hC hρ =>
      cases hτ with
      | nil => exact False.elim (hd rfl)
      | skip hD hτ => exact ih hρ hτ hi hc
      | step y hD hne hτ =>
        have hbad := C.QbM hC hρ.image_extends
        apply False.elim
        apply hbad
        rw [hi]
        exact Qb1 y hD hτ
    | @step _ _ _ bs x hC hne hρ =>
      cases hτ with
      | nil => exact False.elim (hd rfl)
      | skip hD hτ =>
        have hbad := C.QbM hD hτ.image_extends
        apply False.elim
        apply hbad
        rw [← hi]
        exact Qb1 x hC hρ
      | @step _ _ _ cs y hD hne' hτ =>
        rw [DNFQueryBlock.codes_cons, DNFQueryBlock.codes_cons] at hc
        obtain ⟨hlit, hrest⟩ := Qd6 _ _ _ _ hc
        obtain ⟨hS, hxy⟩ := DNFQueryBlock.Qdz C (C.live ρ) (C.live τ)
          (filter_subset _ _) (filter_subset _ _) x y hlit
        have hr := congrArg (fun σ : Qaa n => σ.assign (C.live ρ) x) hi
        rw [Qb2 x hρ] at hr
        have hright :
            (DNFQueryBlock.image τ (⟨C, C.live τ, y⟩ :: cs)).assign (C.live ρ) x =
              DNFQueryBlock.image (τ.assign (C.live τ) y) cs := by
          rw [Qaa.assign_congr_on _ _ x y hxy, hS]
          exact Qb2 y hτ
        rw [hright] at hr
        have hnext := ih hρ hτ hr hrest
        apply Qaa.Qca ρ τ (C.live ρ)
          (C.QaY ρ) (by rw [hS]; exact C.QaY τ) x y
        simpa only [hS] using hnext
end Qaf
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev QaI (w k : ℕ) :=
  Σ l : Fin (k + 1), Fin l.val → Option (Fin (w + 1) × Bool)
def Qbl {w k : ℕ} (c : QaI w k) :
    List (Option (ℕ × Bool)) :=
  List.ofFn (fun i => (c.2 i).map (fun z => (z.1.val, z.2)))
noncomputable def QbW (w : ℕ) (z : Option (ℕ × Bool))
    (hz : ∀ a b, z = some (a, b) → a ≤ w) : Option (Fin (w + 1) × Bool) :=
  match z with
  | none => none
  | some (a, b) => some (⟨a, Nat.lt_succ_of_le (hz a b rfl)⟩, b)
lemma QdL (w : ℕ) (z : Option (ℕ × Bool))
    (hz : ∀ a b, z = some (a, b) → a ≤ w) :
    (QbW w z hz).map (fun v => (v.1.val, v.2)) = z := by
  cases z with
  | none => rfl
  | some z => cases z; rfl
noncomputable def Qbi (w k : ℕ) (l : List (Option (ℕ × Bool)))
    (hl : l.length ≤ k)
    (hw : ∀ z ∈ l, ∀ a b, z = some (a, b) → a ≤ w) : QaI w k :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => QbW w (l.get i)
    (hw (l.get i) (List.get_mem l i))⟩
lemma QdK (w k : ℕ) (l : List (Option (ℕ × Bool)))
    (hl : l.length ≤ k)
    (hw : ∀ z ∈ l, ∀ a b, z = some (a, b) → a ≤ w) :
    Qbl (Qbi w k l hl hw) = l := by
  unfold Qbl Qbi
  simp only [QdL]
  exact List.ofFn_get l
lemma Qck (w k : ℕ) :
    Fintype.card (QaI w k) ≤ (k + 1) * (2 * w + 3) ^ k := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ l : Fin (k + 1), (2 * w + 3) ^ l.val := by
      apply sum_congr rfl
      intro l _
      simp [Nat.add_mul, Nat.mul_comm, Nat.add_assoc]
    _ ≤ ∑ _l : Fin (k + 1), (2 * w + 3) ^ k := by
      apply sum_le_sum
      intro l _
      exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ l.isLt)
    _ = _ := by simp
lemma Qed (h : ℕ) : 2 * h + 1 ≤ 3 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hp : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by omega)
    rw [pow_succ]
    omega
lemma Qcl (w h : ℕ) :
    Fintype.card (QaI w (2 * h)) ≤
      (3 * (2 * w + 3) ^ 2) ^ h := by
  apply (Qck w (2 * h)).trans
  calc
    (2 * h + 1) * (2 * w + 3) ^ (2 * h) ≤ 3 ^ h * (2 * w + 3) ^ (2 * h) :=
      Nat.mul_le_mul_right _ (Qed h)
    _ = _ := by rw [mul_pow, ← pow_mul]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QcC {n w h : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ w)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) :
    (restrictionLaw n p hp hp1.le).probability
        (fun ρ => ∃ bs, Qaf F ρ bs ∧ DNFQueryBlock.length bs = h) ≤
      ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) ^ h * (2 * p / (1 - p)) ^ h := by
  let E := fun ρ : Qaa n =>
    ∃ bs, Qaf F ρ bs ∧ DNFQueryBlock.length bs = h
  let pick (ρ : Qaa n) (he : E ρ) := Classical.choose he
  have hpick (ρ : Qaa n) (he : E ρ) :
      Qaf F ρ (pick ρ he) ∧ DNFQueryBlock.length (pick ρ he) = h :=
    Classical.choose_spec he
  let code (ρ : Qaa n) (he : E ρ) : QaI w (2 * h) :=
    Qbi w (2 * h) (DNFQueryBlock.codes (pick ρ he))
      (by rw [← (hpick ρ he).2]; exact (hpick ρ he).1.codes_length_le)
      ((hpick ρ he).1.QcE hF)
  let empty : QaI w (2 * h) :=
    ⟨⟨0, Nat.succ_pos _⟩, Fin.elim0⟩
  let encode (ρ : Qaa n) : Qaa n × QaI w (2 * h) :=
    if he : E ρ then (DNFQueryBlock.image ρ (pick ρ he), code ρ he) else (ρ, empty)
  have hinj : ∀ ρ, E ρ → ∀ τ, E τ → encode ρ = encode τ → ρ = τ := by
    intro ρ hρ τ hτ heq
    have heq' : (DNFQueryBlock.image ρ (pick ρ hρ), code ρ hρ) =
        (DNFQueryBlock.image τ (pick τ hτ), code τ hτ) := by
      simpa only [encode, dif_pos hρ, dif_pos hτ] using heq
    have hc := congrArg (fun z : Qaa n × QaI w (2 * h) =>
      Qbl z.2) heq'
    simp only [code, QdK] at hc
    exact (hpick ρ hρ).1.Qdg (hpick τ hτ).1 (congrArg Prod.fst heq') hc
  have hr : 0 ≤ (2 * p / (1 - p)) ^ h := by positivity
  have hw : ∀ ρ, E ρ → (restrictionLaw n p hp hp1.le).weight ρ ≤
      (2 * p / (1 - p)) ^ h * (restrictionLaw n p hp hp1.le).weight (encode ρ).1 := by
    intro ρ he
    have heq := (hpick ρ he).1.image_weight p hp hp1
    rw [(hpick ρ he).2] at heq
    simpa only [encode, dif_pos he] using heq.le
  have hprob := (restrictionLaw n p hp hp1.le).QdF E encode
    ((2 * p / (1 - p)) ^ h) hr hinj hw
  apply hprob.trans
  apply mul_le_mul_of_nonneg_right _ hr
  exact_mod_cast Qcl w h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace Qab
lemma QdH {n : ℕ} (is : List (Fin n))
    (k : Qaa n → Qab n) (ρ : Qaa n) :
    ∃ τ : Qaa n,
      (queryVariables is k ρ).depth = is.length + (k τ).depth ∧
      (∀ j ∉ is.toFinset, τ j = ρ j) ∧
      (∀ j ∈ is.toFinset, ∃ b, τ j = some b) := by
  induction is generalizing ρ with
  | nil => exact ⟨ρ, by simp [queryVariables], fun _ _ => rfl, by simp⟩
  | cons i is ih =>
    obtain ⟨b, hb⟩ : ∃ b : Bool,
        max (queryVariables is k (Function.update ρ i (some false))).depth
            (queryVariables is k (Function.update ρ i (some true))).depth =
          (queryVariables is k (Function.update ρ i (some b))).depth := by
      by_cases h : (queryVariables is k (Function.update ρ i (some false))).depth ≤
          (queryVariables is k (Function.update ρ i (some true))).depth
      · exact ⟨true, max_eq_right h⟩
      · exact ⟨false, max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))⟩
    obtain ⟨τ, ht, hout, hin⟩ := ih (Function.update ρ i (some b))
    refine ⟨τ, ?_, ?_, ?_⟩
    · simp only [queryVariables, depth, hb, ht, List.length_cons]
      omega
    · intro j hj
      have hj' : j ∉ is.toFinset := fun h => hj (by simp [h])
      have hji : j ≠ i := fun h => hj (by simp [h])
      rw [hout j hj']
      simp [hji]
    · intro j hj
      by_cases hj' : j ∈ is.toFinset
      · exact hin j hj'
      · have hji : j = i := by simpa [hj'] using hj
        subst j
        exact ⟨b, by simpa using hout i hj'⟩
lemma QdI {n : ℕ} (is : List (Fin n))
    (k : Qaa n → Qab n) (ρ : Qaa n) :
    ∃ x : BooleanCube n, (queryVariables is k ρ).depth =
      is.length + (k (ρ.assign is.toFinset x)).depth := by
  obtain ⟨τ, ht, hout, hin⟩ := QdH is k ρ
  let x : BooleanCube n := fun i => (τ i).getD false
  have he : τ = ρ.assign is.toFinset x := by
    funext i
    by_cases hi : i ∈ is.toFinset
    · obtain ⟨b, hb⟩ := hin i hi
      simp [Qaa.assign, hi, x, hb]
    · simp [Qaa.assign, hi, hout i hi]
  exact ⟨x, by simpa only [he] using ht⟩
end Qab
lemma CubeTerm.satisfied_of_live_empty {n : ℕ} (C : CubeTerm n)
    (ρ : Qaa n) (hC : C.Compatible ρ) (h : C.live ρ = ∅) :
    C.Satisfied ρ := by
  intro i hi
  rcases hC i hi with hn | hv
  · have hm : i ∈ C.live ρ := mem_filter.mpr ⟨hi, hn⟩
    rw [h] at hm
    exact False.elim (notMem_empty i hm)
  · exact hv
theorem Qcz {n : ℕ} (F : List (CubeTerm n))
    (ρ : Qaa n) : ∃ bs : List (DNFQueryBlock n),
      Qaf F ρ bs ∧ (Qaq F ρ).depth ≤ DNFQueryBlock.length bs := by
  induction F generalizing ρ with
  | nil => exact ⟨[], .nil _ _, le_refl _⟩
  | cons C F ih =>
    by_cases hC : C.Compatible ρ
    · by_cases he : C.live ρ = ∅
      · refine ⟨[], .nil _ _, ?_⟩
        have hs := C.satisfied_of_live_empty ρ hC he
        simp [Qaq, hC, he, Qab.queryVariables, hs,
          Qab.depth, DNFQueryBlock.length]
      · have hne := Finset.nonempty_iff_ne_empty.mpr he
        let k := fun τ => if C.Satisfied τ then Qab.leaf true
          else Qaq F τ
        obtain ⟨x, hx⟩ := Qab.QdI
          ((C.live ρ).sort (· ≤ ·)) k ρ
        simp only [Finset.sort_toFinset, Finset.length_sort] at hx
        have hdepth : (Qaq (C :: F) ρ).depth =
            (C.live ρ).card + (k (ρ.assign (C.live ρ) x)).depth := by
          simpa only [Qaq, hC, ite_true] using hx
        by_cases hs : C.Satisfied (ρ.assign (C.live ρ) x)
        · refine ⟨[⟨C, C.live ρ, x⟩], .step x hC hne (.nil _ _), ?_⟩
          simp [hdepth, k, hs, Qab.depth, DNFQueryBlock.length]
        · obtain ⟨bs, hbs, hb⟩ := ih (ρ.assign (C.live ρ) x)
          refine ⟨⟨C, C.live ρ, x⟩ :: bs, .step x hC hne hbs, ?_⟩
          simpa only [hdepth, k, hs, ite_false, DNFQueryBlock.length] using
            Nat.add_le_add_left hb (C.live ρ).card
    · obtain ⟨bs, hbs, hb⟩ := ih ρ
      refine ⟨bs, .skip hC hbs, ?_⟩
      simpa only [Qaq, hC, ite_false] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qc6 (n s : ℕ) (q : ℝ) (hq : 0 ≤ q) (hqhalf : q ≤ 1 / 2) :
    (∑ i : Fin (n + 1), if s ≤ i.val then q ^ i.val else 0) ≤ 2 * q ^ s := by
  let I := (univ : Finset (Fin (n + 1))).filter (fun i => s ≤ i.val)
  have hs : (∑ i : Fin (n + 1), if s ≤ i.val then q ^ i.val else 0) =
      ∑ i ∈ I, q ^ i.val := (sum_filter _ _).symm
  rw [hs]
  calc
    _ ≤ ∑ j ∈ range (n + 1), q ^ s * (1 / 2 : ℝ) ^ j := by
      apply sum_le_sum_of_injOn (fun i : Fin (n + 1) => i.val - s)
      · intro i hi j hj hij
        apply Fin.ext
        have his := (mem_filter.mp hi).2
        have hjs := (mem_filter.mp hj).2
        change i.val - s = j.val - s at hij
        omega
      · intro _ hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
      · intro i hi
        have his := (mem_filter.mp hi).2
        calc
          q ^ i.val = q ^ s * q ^ (i.val - s) := by rw [← pow_add, Nat.add_sub_of_le his]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqhalf _) (pow_nonneg hq _)
      · intro j _ _
        positivity
    _ = q ^ s * ∑ j ∈ range (n + 1), (1 / 2 : ℝ) ^ j := by rw [mul_sum]
    _ ≤ q ^ s * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (pow_nonneg hq _)
    _ = _ := mul_comm _ _
theorem QcB {n w : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ w)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (s : ℕ) :
    (restrictionLaw n p hp hp1.le).probability
      (fun ρ => s ≤ (Qaq F ρ).depth) ≤
      2 * (((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ s := by
  let μ := restrictionLaw n p hp hp1.le
  let q := ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))
  let E := fun i : Fin (n + 1) => fun ρ : Qaa n =>
    s ≤ i.val ∧ ∃ bs, Qaf F ρ bs ∧ DNFQueryBlock.length bs = i.val
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hcover : μ.probability (fun ρ => s ≤ (Qaq F ρ).depth) ≤
      μ.probability (fun ρ => ∃ i : Fin (n + 1), E i ρ) := by
    apply μ.QaC
    intro ρ hρ
    obtain ⟨bs, hb, hdepth⟩ := Qcz F ρ
    let i : Fin (n + 1) := ⟨DNFQueryBlock.length bs, Nat.lt_succ_of_le hb.Qdy⟩
    exact ⟨i, hρ.trans hdepth, bs, hb, rfl⟩
  have heach (i : Fin (n + 1)) : μ.probability (E i) ≤
      if s ≤ i.val then q ^ i.val else 0 := by
    by_cases his : s ≤ i.val
    · rw [if_pos his]
      apply (μ.QaC (fun ρ hρ => hρ.2)).trans
      have hb := QcC F hF p hp hp1 (h := i.val)
      simpa only [q, mul_pow] using hb
    · rw [if_neg his]
      have he : μ.probability (E i) = 0 := by
        unfold FiniteLaw.probability
        calc
          _ = μ.average (fun _ => 0) := by
            apply congrArg μ.average
            funext ρ
            simp [E, his]
          _ = 0 := μ.average_const 0
      exact he.le
  exact hcover.trans ((μ.Qa0 E).trans
    ((sum_le_sum (fun i _ => heach i)).trans (Qc6 n s q hq0 hq)))
theorem QcS {n w : ℕ} (F : List (CubeTerm n))
    (hF : ∀ C ∈ F, C.support.card ≤ w)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (t : ℕ) :
    (restrictionLaw n p hp hp1.le).probability
      (fun ρ => ¬ ∃ T : Qab n, T.depth ≤ t ∧
        ∀ x, T.eval x = dnfEval F (ρ.apply x)) ≤
      2 * (((3 * (2 * w + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (t + 1) := by
  apply (FiniteLaw.QaC _ ?_).trans
    (QcB F hF p hp hp1 hq (t + 1))
  intro ρ hρ
  have hn : ¬ (Qaq F ρ).depth ≤ t := by
    intro ht
    exact hρ ⟨Qaq F ρ, ht, QcA F ρ⟩
  omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaV {n k : ℕ} (T : Fin k → Qab n) :
    List (CubeTerm n) :=
  (univ : Finset (Fin k)).toList.flatMap (fun i => (T i).toDNF)
theorem QcQ {n k : ℕ} (T : Fin k → Qab n)
    (x : BooleanCube n) :
    dnfEval (QaV T) x = decide (∃ i, (T i).eval x = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [dnfEval_eq_true, QaV, List.mem_flatMap,
    Finset.mem_toList, mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨C, ⟨i, hC⟩, he⟩
    exact ⟨i, (T i).toDNF_eval x ▸ (dnfEval_eq_true _ _).mpr ⟨C, hC, he⟩⟩
  · rintro ⟨i, hi⟩
    have hh : dnfEval (T i).toDNF x = true := by rwa [(T i).toDNF_eval]
    obtain ⟨C, hC, he⟩ := (dnfEval_eq_true _ _).mp hh
    exact ⟨C, ⟨i, hC⟩, he⟩
theorem QcR {n k r : ℕ} (T : Fin k → Qab n)
    (hT : ∀ i, (T i).depth ≤ r) :
    ∀ C ∈ QaV T, C.support.card ≤ r := by
  intro C hC
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hC
  exact ((T i).toDNF_width C hi).trans (hT i)
theorem QbD {n k r : ℕ} (f : Fin k → BooleanCube n → Bool)
    (hf : ∀ i, Qah (f i) r)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2) :
    (restrictionLaw n p hp hp1.le).probability (fun ρ =>
      ¬ Qah (fun x => decide (∃ i, f i (ρ.apply x) = true)) r) ≤
      2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1) := by
  choose T hT he using hf
  have hF := QcR T hT
  have hh := QcS (QaV T) hF p hp hp1 hq r
  apply (FiniteLaw.QaC _ ?_).trans hh
  intro ρ hρ hgood
  apply hρ
  obtain ⟨S, hS, hs⟩ := hgood
  refine ⟨S, hS, ?_⟩
  intro x
  rw [hs, QcQ]
  simp only [he]
theorem QcF {n k r : ℕ} (f : Fin k → BooleanCube n → Bool)
    (hf : ∀ i, Qah (f i) r)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2) :
    (restrictionLaw n p hp hp1.le).probability (fun ρ =>
      ¬ Qah (fun x => decide (∀ i, f i (ρ.apply x) = true)) r) ≤
      2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1) := by
  have hh := QbD (fun i x => Bool.not (f i x))
    (fun i => (hf i).negate) p hp hp1 hq
  apply (FiniteLaw.QaC _ ?_).trans hh
  intro ρ hρ hgood
  apply hρ
  have heq : (fun x => Bool.not (decide (∃ i, Bool.not (f i (ρ.apply x)) = true))) =
      (fun x => decide (∀ i, f i (ρ.apply x) = true)) := by
    funext x
    by_cases hall : ∀ i, f i (ρ.apply x) = true
    · simp [hall]
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have hn : ∃ i, Bool.not (f i (ρ.apply x)) = true := by
        refine ⟨i, ?_⟩
        cases h : f i (ρ.apply x) <;> simp_all
      simp only [hn, decide_true, Bool.not_true, hall, decide_false]
  have hneg := hgood.negate
  exact Eq.mp (congrArg (fun f => Qah f r) heq) hneg
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QbP {n : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] (μ : Fin n → FiniteLaw α) (ν : Fin n → FiniteLaw β)
    (f : (Fin n → α) → (Fin n → β) → ℝ) :
    (independent (fun i => (μ i).product (ν i))).average
      (fun z => f (fun i => (z i).1) (fun i => (z i).2)) =
      (independent μ).average (fun x => (independent ν).average (f x)) := by
  let e : (Fin n → α × β) ≃ ((Fin n → α) × (Fin n → β)) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ z : (Fin n → α) × (Fin n → β),
        (independent (fun i => (μ i).product (ν i))).weight (fun i => (z.1 i, z.2 i)) *
          f z.1 z.2 := by
      exact (e.symm.sum_comp (fun z =>
        (independent (fun i => (μ i).product (ν i))).weight z *
          f (fun i => (z i).1) (fun i => (z i).2))).symm
    _ = _ := by
      simp only [average, independent, product, prod_mul_distrib, Fintype.sum_prod_type,
        mul_sum, mul_assoc]
lemma Qcg {n : ℕ} (f : BooleanCube n → ℝ) :
    (Qam n (1 / 2) (by norm_num) (by norm_num)).average f = cubeAverage f := by
  have hw (x : BooleanCube n) :
      (Qam n (1 / 2) (by norm_num) (by norm_num)).weight x =
        (1 / 2 : ℝ) ^ n := by
    norm_num [Qam, FiniteLaw.independent, booleanLaw, one_div]
    simp only [one_div, inv_pow]
  simp only [FiniteLaw.average, hw, ← mul_sum]
  simp [cubeAverage, BooleanCube, div_eq_mul_inv, mul_comm]
def QaP {n : ℕ} (mask y : BooleanCube n) : Qaa n :=
  fun i => if mask i then none else some (y i)
lemma QdE {n : ℕ} (mask y x : BooleanCube n) :
    (QaP mask y).apply x = restrictCube (Qae mask) y x := by
  funext i
  cases hi : mask i <;> simp [QaP, Qaa.apply,
    restrictCube, Qae, hi]
lemma QdW (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : Option Bool) :
    ((booleanLaw p hp hp1).product (booleanLaw (1 / 2) (by norm_num) (by norm_num))).probability
      (fun b => (if b.1 then none else some b.2) = z) =
        (Qal p hp hp1).weight z := by
  cases z with
  | none => simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
      booleanLaw, Qal, Fintype.sum_prod_type]; ring
  | some b => cases b <;>
      simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
        booleanLaw, Qal, Fintype.sum_prod_type] <;> ring
theorem QdS {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Qaa n → ℝ) :
    (restrictionLaw n p hp hp1).average f =
      (Qam n p hp hp1).average (fun mask =>
        cubeAverage (fun y => f (QaP mask y))) := by
  have hm := FiniteLaw.QbO
    (fun _ : Fin n => (booleanLaw p hp hp1).product
      (booleanLaw (1 / 2) (by norm_num) (by norm_num)))
    (fun _ : Fin n => Qal p hp hp1)
    (fun _ b => if b.1 then none else some b.2)
    (fun _ z => QdW p hp hp1 z) f
  unfold restrictionLaw
  rw [← hm]
  change (FiniteLaw.independent (fun _ : Fin n => (booleanLaw p hp hp1).product
    (booleanLaw (1 / 2) (by norm_num) (by norm_num)))).average
      (fun z => f (QaP (fun i => (z i).1) (fun i => (z i).2))) = _
  refine (FiniteLaw.QbP (fun _ : Fin n => booleanLaw p hp hp1)
    (fun _ : Fin n => booleanLaw (1 / 2) (by norm_num) (by norm_num))
    (fun mask y => f (QaP mask y))).trans ?_
  apply congrArg (Qam n p hp hp1).average
  funext mask
  exact Qcg _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaN (r s : Option Bool) : Option Bool :=
  match r with | none => s | some b => some b
def QaQ {n : ℕ} (ρ τ : Qaa n) : Qaa n :=
  fun i => QaN (ρ i) (τ i)
lemma Qbz {n : ℕ} (ρ τ : Qaa n) (x : BooleanCube n) :
    (QaQ ρ τ).apply x = ρ.apply (τ.apply x) := by
  funext i
  cases hρ : ρ i <;> simp [QaQ, QaN, Qaa.apply, hρ]
lemma QdU (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (z : Option Bool) :
    ((Qal p hp hp1).product (Qal q hq hq1)).probability
      (fun b => QaN b.1 b.2 = z) =
      (Qal (p * q) (mul_nonneg hp hq) (by nlinarith)).weight z := by
  cases z with
  | none =>
    simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
      Qal, Fintype.sum_prod_type, Fintype.sum_option, QaN]
  | some b =>
    cases b <;>
      simp [FiniteLaw.probability, FiniteLaw.average, FiniteLaw.product,
        Qal, Fintype.sum_prod_type, Fintype.sum_option, QaN] <;>
      ring
theorem QdT {n : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (f : Qaa n → ℝ) :
    (restrictionLaw n p hp hp1).average (fun ρ =>
      (restrictionLaw n q hq hq1).average (fun τ => f (QaQ ρ τ))) =
        (restrictionLaw n (p * q) (mul_nonneg hp hq) (by nlinarith)).average f := by
  have hm := FiniteLaw.QbO
    (fun _ : Fin n => (Qal p hp hp1).product (Qal q hq hq1))
    (fun _ : Fin n => Qal (p * q) (mul_nonneg hp hq) (by nlinarith))
    (fun _ b => QaN b.1 b.2)
    (fun _ z => QdU p q hp hp1 hq hq1 z) f
  have hpair := FiniteLaw.QbP
    (fun _ : Fin n => Qal p hp hp1)
    (fun _ : Fin n => Qal q hq hq1)
    (fun ρ τ => f (QaQ ρ τ))
  exact hpair.symm.trans hm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem FiniteLaw.Qbu {α β ι : Type*}
    [Fintype α] [Fintype β] [Fintype ι]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (E : α → β → Prop)
    (bad : ι → α → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood : ∀ x, (∀ i, ¬ bad i x) → ν.probability (E x) ≤ δ) :
    μ.average (fun x => ν.probability (E x)) ≤
      (∑ i, μ.probability (bad i)) + δ := by
  calc
    _ ≤ μ.average (fun x => (if ∃ i, bad i x then 1 else 0) + δ) := by
      apply μ.average_mono
      intro x
      by_cases hx : ∃ i, bad i x
      · simpa only [if_pos hx] using
          (ν.Qbj (E x)).trans (by linarith)
      · simpa only [if_neg hx, zero_add] using
          hgood x (fun i hi => hx ⟨i, hi⟩)
    _ = μ.probability (fun x => ∃ i, bad i x) + δ := by
      simp only [FiniteLaw.probability, FiniteLaw.average, mul_add,
        sum_add_distrib, ← sum_mul, μ.total, one_mul]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hx : ∃ i, bad i x <;> simp [hx]
    _ ≤ _ := add_le_add (μ.Qa0 bad) le_rfl
namespace AC0Circuit
theorem QdX {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (r : ℕ) (hr : 1 ≤ r)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (d : ℕ) (c : AC0Circuit n) (hc : c.depth ≤ d) :
    (restrictionLaw n (p ^ d) (pow_nonneg hp _) (pow_le_one₀ hp hp1.le)).probability
      (fun ρ => ¬ Qah (fun x => c.eval (ρ.apply x)) r) ≤
      (c.size : ℝ) *
        (2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1)) := by
  let δ := 2 * (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  induction d generalizing c with
  | zero =>
    cases c with
    | literal i b =>
      have he (ρ : Qaa n) :
          ¬ (¬ Qah (fun x => (literal i b).eval (ρ.apply x)) r) :=
        not_not.mpr (QbU i b hr ρ)
      simpa only [FiniteLaw.probability, he, ite_false, FiniteLaw.average_const,
        size, Nat.cast_one, one_mul] using hδ
    | andGate children => simp [depth] at hc
    | orGate children => simp [depth] at hc
  | succ d ih =>
    let μ := restrictionLaw n (p ^ d) (pow_nonneg hp _) (pow_le_one₀ hp hp1.le)
    let ν := restrictionLaw n p hp hp1.le
    have hcompose (E : Qaa n → Prop) :
        (restrictionLaw n (p ^ (d + 1)) (pow_nonneg hp _)
          (pow_le_one₀ hp hp1.le)).probability E =
        μ.average (fun ρ => ν.probability (fun τ => E (QaQ ρ τ))) := by
      unfold FiniteLaw.probability
      exact (QdT (p ^ d) p (pow_nonneg hp _)
        (pow_le_one₀ hp hp1.le) hp hp1.le (fun ρ => if E ρ then 1 else 0)).symm
    cases c with
    | literal i b =>
      have he (ρ : Qaa n) :
          ¬ (¬ Qah (fun x => (literal i b).eval (ρ.apply x)) r) :=
        not_not.mpr (QbU i b hr ρ)
      simpa only [FiniteLaw.probability, he, ite_false, FiniteLaw.average_const,
        size, Nat.cast_one, one_mul] using hδ
    | andGate children =>
      have hchild (i) : (children i).depth ≤ d := by
        have hi := Finset.le_sup (f := fun i => (children i).depth) (mem_univ i)
        simp only [depth] at hc
        omega
      rw [hcompose]
      apply (FiniteLaw.Qbu μ ν _
        (fun i ρ => ¬ Qah (fun x => (children i).eval (ρ.apply x)) r)
        δ hδ ?_).trans
      · calc
          _ ≤ (∑ i, ((children i).size : ℝ) * δ) + δ := by
            exact add_le_add (sum_le_sum (fun i _ => ih (children i) (hchild i))) le_rfl
          _ = _ := by simp only [size, Nat.cast_add, Nat.cast_one, Nat.cast_sum]; rw [← sum_mul]; ring
      · intro ρ hρ
        have hh := QcF
          (fun i x => (children i).eval (ρ.apply x)) (fun i => not_not.mp (hρ i))
          p hp hp1 hq
        simpa only [eval, Qbz] using hh
    | orGate children =>
      have hchild (i) : (children i).depth ≤ d := by
        have hi := Finset.le_sup (f := fun i => (children i).depth) (mem_univ i)
        simp only [depth] at hc
        omega
      rw [hcompose]
      apply (FiniteLaw.Qbu μ ν _
        (fun i ρ => ¬ Qah (fun x => (children i).eval (ρ.apply x)) r)
        δ hδ ?_).trans
      · calc
          _ ≤ (∑ i, ((children i).size : ℝ) * δ) + δ := by
            exact add_le_add (sum_le_sum (fun i _ => ih (children i) (hchild i))) le_rfl
          _ = _ := by simp only [size, Nat.cast_add, Nat.cast_one, Nat.cast_sum]; rw [← sum_mul]; ring
      · intro ρ hρ
        have hh := QbD
          (fun i x => (children i).eval (ρ.apply x)) (fun i => not_not.mp (hρ i))
          p hp hp1 hq
        simpa only [eval, Qbz] using hh
end AC0Circuit
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdP {n : ℕ} (f : BooleanCube n → ℝ)
    (L T : Finset (Fin n)) (y : BooleanCube n) :
    Qac (fun x => f (restrictCube L y x)) T =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S ∩ L = T),
        Qac f S * walsh (S \ L) y := by
  have hf : (fun x => f (restrictCube L y x)) = fun x =>
      ∑ S : Finset (Fin n),
        (Qac f S * walsh (S \ L) y) * walsh (S ∩ L) x := by
    funext x
    rw [← walsh_inversion f (restrictCube L y x)]
    apply sum_congr rfl
    intro S _
    rw [Qb4]
    ring
  rw [hf]
  change cubeAverage (fun x => (∑ S : Finset (Fin n),
      (Qac f S * walsh (S \ L) y) * walsh (S ∩ L) x) * walsh T x) = _
  simp only [sum_mul]
  rw [cubeAverage_sum, sum_filter]
  apply sum_congr rfl
  intro S _
  simp only [mul_assoc, Qai, QaR]
  split_ifs <;> simp
lemma QdY {n : ℕ} (L T S U : Finset (Fin n))
    (hS : S ∩ L = T) (hU : U ∩ L = T) (h : S \ L = U \ L) : S = U := by
  calc
    S = S \ L ∪ S ∩ L := (sdiff_union_inter S L).symm
    _ = U \ L ∪ U ∩ L := by rw [h, hS, hU]
    _ = U := sdiff_union_inter U L
theorem QdQ {n : ℕ} (f : BooleanCube n → ℝ)
    (L T : Finset (Fin n)) :
    cubeAverage (fun y => (Qac (fun x => f (restrictCube L y x)) T) ^ 2) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S ∩ L = T),
        (Qac f S) ^ 2 := by
  let I := (univ : Finset (Finset (Fin n))).filter (fun S => S ∩ L = T)
  have heq : (fun y => (Qac (fun x => f (restrictCube L y x)) T) ^ 2) =
      fun y => ∑ S ∈ I, ∑ U ∈ I,
        (Qac f S * Qac f U) *
          (walsh (S \ L) y * walsh (U \ L) y) := by
    funext y
    rw [QdP, pow_two, sum_mul]
    apply sum_congr rfl
    intro S _
    rw [mul_sum]
    apply sum_congr rfl
    intro U _
    ring
  rw [heq, cubeAverage_sum]
  apply sum_congr rfl
  intro S hS
  rw [cubeAverage_sum]
  simp_rw [Qai, QaR]
  rw [sum_eq_single S]
  · simp [pow_two]
  · intro U hU hUS
    have hd : S \ L ≠ U \ L := by
      intro hd
      apply hUS
      exact (QdY L T S U
        (mem_filter.mp hS).2 (mem_filter.mp hU).2 hd).symm
    simp [hd]
  · exact fun h => (h hS).elim
theorem QdO {n : ℕ} (f : BooleanCube n → ℝ)
    (L : Finset (Fin n)) (t : ℕ) :
    cubeAverage (fun y => cubeAverage (fun x =>
      (f (restrictCube L y x) - walshTruncation (fun z => f (restrictCube L y z)) t x) ^ 2)) =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => t < (S ∩ L).card),
        (Qac f S) ^ 2 := by
  simp_rw [Qa2]
  rw [cubeAverage_sum]
  simp_rw [QdQ, sum_filter]
  have hsum (T : Finset (Fin n)) :
      (if t < T.card then ∑ S : Finset (Fin n),
        if S ∩ L = T then (Qac f S) ^ 2 else 0 else 0) =
      ∑ S : Finset (Fin n), if t < T.card then
        (if S ∩ L = T then (Qac f S) ^ 2 else 0) else 0 := by
    by_cases h : t < T.card <;> simp [h]
  simp_rw [hsum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single (S ∩ L)]
  · simp
  · intro T _ hT
    by_cases ht : t < T.card <;> simp [ht, Ne.symm hT]
  · intro h
    exact (h (mem_univ _)).elim
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QdG {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (E : α → Prop) (f : α → ℝ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hE : ∀ x, E x → a ≤ f x) :
    a * μ.probability E ≤ μ.average f := by
  calc
    _ = μ.average (fun x => if E x then a else 0) := by
      unfold FiniteLaw.probability FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : E x <;> simp [hx]
      ring
    _ ≤ _ := μ.average_mono (fun x => by by_cases hx : E x <;> simp [hx, hf x, hE x])
lemma Qdp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun b => (booleanCount b - ∑ i, q i) ^ 2) ≤ ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have hm : μ.average booleanCount = V := Qdl q hq0 hq1
  have hs : μ.average (fun b => (booleanCount b) ^ 2) ≤ V ^ 2 + V :=
    Qdm q hq0 hq1
  have he (b : ι → Bool) : (booleanCount b - V) ^ 2 =
      (booleanCount b) ^ 2 + booleanCount b * (-2 * V) + V ^ 2 := by ring
  change μ.average (fun b => (booleanCount b - V) ^ 2) ≤ V
  simp_rw [he]
  rw [μ.average_add, μ.average_add, μ.Qbt, μ.average_const, hm]
  nlinarith
theorem Qdn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (a : ℝ) (ha : 2 * a ≤ ∑ i, q i) (hlarge : 8 ≤ ∑ i, q i) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).probability
      (fun b => booleanCount b ≤ a) ≤ 1 / 2 := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have hV : 0 < V := by dsimp [V]; linarith
  have hp : ∀ b : ι → Bool, booleanCount b ≤ a →
      2 * V ≤ (booleanCount b - V) ^ 2 := by
    intro b hb
    have h1 : 0 ≤ V / 2 - booleanCount b := by dsimp [V]; linarith
    have h2 : 0 ≤ 3 * V / 2 - booleanCount b := by dsimp [V]; linarith
    have hh := mul_nonneg h1 h2
    have hv := mul_nonneg hV.le (show 0 ≤ V - 8 by dsimp [V]; linarith)
    nlinarith
  have hm := μ.QdG (fun b => booleanCount b ≤ a)
    (fun b => (booleanCount b - V) ^ 2) (2 * V) (fun _ => sq_nonneg _) hp
  have hv := Qdp q hq0 hq1
  change μ.average (fun b => (booleanCount b - V) ^ 2) ≤ V at hv
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * V by positivity)).mp
  calc
    2 * V * μ.probability (fun b => booleanCount b ≤ a) ≤ V := hm.trans hv
    _ = 2 * V * (1 / 2) := by ring
theorem Qdo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (a : ℝ) (ha : 2 * a ≤ ∑ i, q i) (hlarge : 8 ≤ ∑ i, q i) :
    1 / 2 ≤ (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).probability
      (fun b => a < booleanCount b) := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  have h := Qdn q hq0 hq1 a ha hlarge
  have hc : μ.probability (fun b => a < booleanCount b) =
      1 - μ.probability (fun b => booleanCount b ≤ a) := by
    simpa only [not_le] using μ.QbX (fun b => booleanCount b ≤ a)
  rw [hc]
  linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcj {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    booleanCount (fun i : S => x i) = ((S ∩ Qae x).card : ℝ) := by
  unfold booleanCount
  rw [sum_coe_sort S (fun i => if x i then (1 : ℝ) else 0)]
  have hset : S ∩ Qae x = S.filter (fun i => x i = true) := by
    ext i
    simp [Qae]
  rw [hset]
  exact sum_boole (fun i => x i = true) S
theorem Qch {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (t : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * S.card) (hlarge : 8 ≤ p * S.card) :
    1 / 2 ≤ (Qam n p hp hp1).probability
      (fun x => t < (S ∩ Qae x).card) := by
  have h := Qdo (fun _ : S => p) (fun _ => hp) (fun _ => hp1)
    (t : ℝ) (by simpa [mul_comm] using ht) (by simpa [mul_comm] using hlarge)
  have heq : (Qam n p hp hp1).probability
      (fun x => t < (S ∩ Qae x).card) =
      (FiniteLaw.independent (fun _ : S => booleanLaw p hp hp1)).probability
        (fun x => (t : ℝ) < booleanCount x) := by
    unfold FiniteLaw.probability
    refine Eq.trans ?_ (FiniteLaw.Qdj
      (fun _ : Fin n => booleanLaw p hp hp1) S
      (fun x => if (t : ℝ) < booleanCount x then (1 : ℝ) else 0))
    apply congrArg (Qam n p hp hp1).average
    funext x
    simp only [Qcj, Nat.cast_lt]
    by_cases hx : t < (S ∩ Qae x).card <;> simp [hx]
  rw [heq]
  exact h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QdV {n : ℕ} (f : BooleanCube n → ℝ)
    (μ : FiniteLaw (BooleanCube n)) (t : ℕ) :
    μ.average (fun mask => cubeAverage (fun y => cubeAverage (fun x =>
      (f (restrictCube (Qae mask) y x) -
        walshTruncation (fun z => f (restrictCube (Qae mask) y z)) t x) ^ 2))) =
      ∑ S : Finset (Fin n), (Qac f S) ^ 2 *
        μ.probability (fun mask => t < (S ∩ Qae mask).card) := by
  simp_rw [QdO, sum_filter]
  rw [μ.average_sum]
  apply sum_congr rfl
  intro S _
  have heq : (fun mask : BooleanCube n =>
      if t < (S ∩ Qae mask).card then (Qac f S) ^ 2 else 0) =
      fun mask => (if t < (S ∩ Qae mask).card then (1 : ℝ) else 0) *
        (Qac f S) ^ 2 := by
    funext mask
    split_ifs <;> simp
  rw [heq, μ.Qbt]
  rw [mul_comm]
  congr 1
  unfold FiniteLaw.probability
  apply congrArg μ.average
  funext mask
  by_cases h : t < (S ∩ Qae mask).card <;> simp [h]
theorem Qc9 {n : ℕ} (f : BooleanCube n → ℝ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t d : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * (d + 1)) (hd : 8 ≤ p * (d + 1)) :
    cubeAverage (fun x => (f x - walshTruncation f d x) ^ 2) ≤
      2 * (Qam n p hp hp1).average (fun mask =>
        cubeAverage (fun y => cubeAverage (fun x =>
          (f (restrictCube (Qae mask) y x) -
            walshTruncation (fun z => f (restrictCube (Qae mask) y z)) t x) ^ 2))) := by
  rw [Qa2, QdV, sum_filter, mul_sum]
  apply sum_le_sum
  intro S _
  by_cases hS : d < S.card
  · rw [if_pos hS]
    have hcard : (d : ℝ) + 1 ≤ S.card := by exact_mod_cast hS
    have hmul := mul_le_mul_of_nonneg_left hcard hp
    have hsurv := Qch p hp hp1 S t (ht.trans hmul) (hd.trans hmul)
    have h := mul_le_mul_of_nonneg_left hsurv (sq_nonneg (Qac f S))
    nlinarith
  · rw [if_neg hS]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      ((Qam n p hp hp1).Qbk _))
lemma Qeq {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) ≤
      cubeAverage (fun x => (f x) ^ 2) := by
  rw [Qa2, walsh_parseval]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun S _ _ => sq_nonneg (Qac f S))
lemma Qep {n t : ℕ} {f : BooleanCube n → ℝ}
    (hf : WalshDegreeLE f t) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) = 0 := by
  rw [Qa2]
  apply sum_eq_zero
  intro S hS
  rw [hf.high_coefficient_zero S (mem_filter.mp hS).2]
  simp
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma QdN {n t : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (L : Finset (Fin n)) (y : BooleanCube n) :
    cubeAverage (fun x => (f (restrictCube L y x) -
      walshTruncation (fun z => f (restrictCube L y z)) t x) ^ 2) ≤
      if WalshDegreeLE (fun x => f (restrictCube L y x)) t then (0 : ℝ) else 1 := by
  split_ifs with h
  · rw [Qep h]
  · apply (Qeq _ _).trans
    calc
      cubeAverage (fun x => (f (restrictCube L y x)) ^ 2) ≤
          cubeAverage (fun _ : BooleanCube n => (1 : ℝ)) := by
        apply Qao
        intro x
        rcases hf (restrictCube L y x) with hx | hx <;> simp [hx]
      _ = 1 := QaJ 1
theorem Qc8 {n : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t d : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * (d + 1)) (hd : 8 ≤ p * (d + 1)) :
    cubeAverage (fun x => (f x - walshTruncation f d x) ^ 2) ≤
      2 * (Qam n p hp hp1).average (fun mask => cubeAverage (fun y =>
        if WalshDegreeLE (fun x => f (restrictCube (Qae mask) y x)) t
          then (0 : ℝ) else 1)) := by
  apply (Qc9 f p hp hp1 t d ht hd).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply FiniteLaw.average_mono
  intro mask
  apply Qao
  intro y
  exact QdN f hf _ y
lemma Qev {n t : ℕ} (f : BooleanCube n → ℝ) :
    (if WalshDegreeLE f t then (0 : ℝ) else 1) ≤
      if ∃ c : Qab n, c.depth ≤ t ∧ c.indicator = f then 0 else 1 := by
  by_cases h : ∃ c : Qab n, c.depth ≤ t ∧ c.indicator = f
  · obtain ⟨c, hc, rfl⟩ := h
    have hd := c.QbQ.mono hc
    simp only [hd, ite_true]
    split_ifs <;> norm_num
  · simp only [h, ite_false]
    split_ifs <;> norm_num
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
theorem Qda {n : ℕ} (f : BooleanCube n → Bool)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (r D : ℕ)
    (hr : 2 * (r : ℝ) ≤ p * (D + 1)) (hD : 8 ≤ p * (D + 1)) :
    cubeAverage (fun x => ((if f x then (1 : ℝ) else 0) -
      walshTruncation (fun y => if f y then 1 else 0) D x) ^ 2) ≤
      2 * (restrictionLaw n p hp hp1).probability
        (fun ρ => ¬ Qah (fun x => f (ρ.apply x)) r) := by
  have hf (x) : (if f x then (1 : ℝ) else 0) = 0 ∨
      (if f x then (1 : ℝ) else 0) = 1 := by cases f x <;> simp
  apply (Qc8 _ hf p hp hp1 r D hr hD).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [FiniteLaw.probability, QdS]
  apply FiniteLaw.average_mono
  intro mask
  apply Qao
  intro y
  by_cases h : Qah
      (fun x => f ((QaP mask y).apply x)) r
  · obtain ⟨T, hT, he⟩ := h
    have hd : WalshDegreeLE
        (fun x => if f (restrictCube (Qae mask) y x) then (1 : ℝ) else 0) r := by
      have hi : (fun x => if f (restrictCube (Qae mask) y x)
          then (1 : ℝ) else 0) = T.indicator := by
        funext x
        simp only [Qab.indicator, he, QdE]
      rw [hi]
      exact T.QbQ.mono hT
    simp only [hd, ite_true]
    split_ifs <;> norm_num
  · simp only [h, not_false_eq_true, ite_true]
    split_ifs <;> norm_num
theorem AC0Circuit.fourier_tail_switching {n : ℕ} (c : AC0Circuit n)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (r : ℕ) (hr : 1 ≤ r)
    (hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2)
    (d D : ℕ) (hc : c.depth ≤ d)
    (hDr : 2 * (r : ℝ) ≤ p ^ d * (D + 1)) (hD : 8 ≤ p ^ d * (D + 1)) :
    cubeAverage (fun x => (c.indicator x - walshTruncation c.indicator D x) ^ 2) ≤
      4 * (c.size : ℝ) *
        (((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p))) ^ (r + 1) := by
  have hf := Qda c.eval (p ^ d) (pow_nonneg hp _)
    (pow_le_one₀ hp hp1.le) r D hDr hD
  apply hf.trans
  have hh := c.QdX p hp hp1 r hr hq d hc
  have hmul := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
  convert! hmul using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
def QaH (r : ℕ) : ℕ := 24 * (2 * r + 3) ^ 2
def switchingDegree (d r : ℕ) : ℕ := 8 * (r + 1) * QaH r ^ d
lemma Qeb (r : ℕ) : 0 < QaH r := by
  unfold QaH
  positivity
theorem AC0Circuit.fourier_tail_polynomial_degree {n : ℕ} (c : AC0Circuit n)
    (d r : ℕ) (hc : c.depth ≤ d) (hr : 1 ≤ r) :
    cubeAverage (fun x => (c.indicator x -
      walshTruncation c.indicator (switchingDegree d r) x) ^ 2) ≤
      4 * (c.size : ℝ) * (1 / 2 : ℝ) ^ (r + 1) := by
  let R : ℝ := QaH r
  let p : ℝ := 1 / R
  have hR : 0 < R := by
    dsimp [R]
    exact_mod_cast Qeb r
  have hR2 : 2 ≤ R := by
    dsimp [R, QaH]
    push_cast
    nlinarith [sq_nonneg (2 * (r : ℝ) + 2), show (0 : ℝ) ≤ r from Nat.cast_nonneg r]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hphalf : p ≤ 1 / 2 := by
    dsimp [p]
    exact (div_le_div_iff₀ hR (by norm_num)).mpr (by linarith)
  have hp1 : p < 1 := lt_of_le_of_lt hphalf (by norm_num)
  have hRp : R * p = 1 := by dsimp [p]; field_simp
  have hA : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * 8 = R := by
    dsimp [R, QaH]
    push_cast
    ring
  have hq : ((3 * (2 * r + 3) ^ 2 : ℕ) : ℝ) * (2 * p / (1 - p)) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1 - p by linarith)).mpr
    rw [← hA] at hRp
    nlinarith [hRp]
  have hmain : p ^ d * (switchingDegree d r : ℝ) = 8 * (r + 1 : ℝ) := by
    dsimp [switchingDegree, p, R]
    push_cast
    field_simp [ne_of_gt (show (0 : ℝ) < QaH r from hR)]
    rw [← mul_pow]
    simp [ne_of_gt (show (0 : ℝ) < QaH r from hR)]
  have hprod : 8 * (r + 1 : ℝ) ≤ p ^ d * ((switchingDegree d r : ℝ) + 1) := by
    calc
      _ = p ^ d * (switchingDegree d r : ℝ) := hmain.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp _)
  have hh := c.fourier_tail_switching p hp hp1 r hr hq d (switchingDegree d r) hc
    (by nlinarith [show (0 : ℝ) ≤ r by positivity]) (by linarith)
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _)
    (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
def Qan (j : ℕ) : ℕ := 40 * (j + 1)
def bravermanBase (j : ℕ) : ℕ := Qan j * (j + 3)
def QaD (j : ℕ) : ℕ :=
  (2 * j + 3) * (2 * bravermanBase j + 2) ^ 22
def QaB (j : ℕ) : ℕ := 20 * (j + 3)
def Qaw (j : ℕ) : ℕ :=
  2 * QaD j + QaB j + j + 10
def bravermanDegree (j : ℕ) : ℕ :=
  2 * (bravermanBase j ^ 22 + switchingDegree 89 (Qaw j))
lemma Qbv (j : ℕ) : 1 ≤ Qan j := by
  unfold Qan
  omega
lemma Qcm (j : ℕ) : 1 ≤ bravermanBase j := by
  unfold bravermanBase
  have := Qbv j
  nlinarith
lemma Qcr (j : ℕ) : 1 ≤ Qaw j := by
  unfold Qaw
  omega
lemma Qbh {m j : ℕ} (hm : m ≤ 2 ^ j) : Nat.log 2 m ≤ j := by
  simpa only [Nat.log_pow (by norm_num : 1 < 2)] using Nat.log_mono_right (b := 2) hm
lemma Qct {m j : ℕ} (hm : m ≤ 2 ^ j) :
    AC0Circuit.QaE m (Qan j) * m ≤
      2 ^ QaB j := by
  have hj : j + 1 ≤ 2 ^ j := Nat.succ_le_of_lt j.lt_two_pow_self
  have hs : Qan j ≤ 2 ^ (j + 6) := by
    unfold Qan
    calc
      40 * (j + 1) ≤ 64 * 2 ^ j := Nat.mul_le_mul (by norm_num) hj
      _ = 2 ^ (j + 6) := by rw [pow_add]; ring
  have hl : Nat.log 2 m + 3 ≤ 2 ^ (j + 2) := by
    have hh := Qbh hm
    rw [pow_add]
    norm_num
    omega
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have hbracket : 1 + m * (1 + m) ≤ 2 ^ (2 * j + 2) := by
    calc
      1 + m * (1 + m) ≤ 4 * (2 ^ j) ^ 2 := by nlinarith [hm]
      _ = 2 ^ (2 * j + 2) := by
        rw [pow_add, show 2 * j = j * 2 by omega, pow_mul]
        ring
  have hadd : 5 + m ≤ 2 ^ (4 * j + 10) := by
    calc
      5 + m ≤ 8 * 2 ^ j := by omega
      _ = 2 ^ (j + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : Qan j * (Nat.log 2 m + 3) * (1 + m * (1 + m)) ≤
      2 ^ (4 * j + 10) := by
    calc
      _ ≤ 2 ^ (j + 6) * 2 ^ (j + 2) * 2 ^ (2 * j + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hs hl) hbracket
      _ = _ := by simp only [← pow_add]; congr 1; omega
  calc
    _ ≤ (2 ^ (4 * j + 10) + 2 ^ (4 * j + 10)) * 2 ^ j :=
      Nat.mul_le_mul (Nat.add_le_add hadd hprod) hm
    _ = 2 ^ (5 * j + 11) := by simp only [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold QaB; omega)
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma Qcs {m j d : ℕ} (hm : m ≤ 2 ^ j) (hd : d ≤ 22) :
    (Qan j * (Nat.log 2 m + 3)) ^ d ≤ bravermanBase j ^ 22 := by
  have hbase : Qan j * (Nat.log 2 m + 3) ≤ bravermanBase j :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Qbh hm) 3)
  exact (Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (Qcm j) hd)
lemma Qcw {m j d : ℕ} (hm : m ≤ 2 ^ j) (hd : d ≤ 22) :
    (2 * (Qan j * (Nat.log 2 m + 3)) + 2) ^ d ≤
      (2 * bravermanBase j + 2) ^ 22 := by
  have hbase : Qan j * (Nat.log 2 m + 3) ≤ bravermanBase j :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Qbh hm) 3)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbase) 2) _).trans
    (Nat.pow_le_pow_right (by omega) hd)
lemma Qcv {m j : ℕ} (hm : m ≤ 2 ^ j) :
    2 * ((m : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * j + 3) := by
  have hmreal : (m : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hm
  have htwo : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hsum : (m : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ j := by linarith only [hmreal, htwo]
  calc
    _ ≤ 2 * (2 * (2 : ℝ) ^ j) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg m) zero_le_one) hsum 2) (by norm_num)
    _ = _ := by
      rw [pow_add, show 2 * j = j * 2 by omega, pow_mul]
      ring
theorem AC0Circuit.dyadic_approximation {n j : ℕ}
    (ν : FiniteLaw (BooleanCube n)) (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) :
    ∃ (P : BooleanCube n → ℝ) (E : AC0Circuit n),
      WalshDegreeLE P (bravermanBase j ^ 22) ∧
      E.depth ≤ 89 ∧ E.size ≤ 2 ^ QaB j ∧
      ν.probability (fun x => E.eval x = true) ≤
        (2 : ℝ) ^ j * (7 / 8 : ℝ) ^ Qan j ∧
      (∀ x, E.eval x ≠ true → P x = c.indicator x) ∧
      ∀ x, |P x| ≤ (2 : ℝ) ^ QaD j := by
  obtain ⟨P, E, hP, hd, hsize, hprob, he, hnorm⟩ :=
    c.polynomial_error_approximation ν (Qan j) (Qbv j)
  have hmreal : (c.size : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hm
  have h89 : E.depth ≤ 89 := hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hc) 1)
  refine ⟨P, E, hP.mono (Qcs hm hc), h89,
    hsize.trans (Qct hm), ?_, he, ?_⟩
  · exact hprob.trans (mul_le_mul_of_nonneg_right hmreal (by positivity))
  · intro x
    calc
      |P x| ≤ _ := hnorm x
      _ ≤ ((2 : ℝ) ^ (2 * j + 3)) ^
          ((2 * (Qan j * (Nat.log 2 c.size + 3)) + 2) ^ c.depth) :=
        pow_le_pow_left₀ (by positivity) (Qcv hm) _
      _ ≤ ((2 : ℝ) ^ (2 * j + 3)) ^ ((2 * bravermanBase j + 2) ^ 22) :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Qcw hm hc)
      _ = _ := by rw [← pow_mul]; rfl
end TPC
end OAI
namespace OAI
namespace TPC
lemma dyadic_cancel (a b : ℕ) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) = (1 / 2 : ℝ) ^ b := by
  rw [pow_add]
  calc
    _ = (2 * (1 / 2) : ℝ) ^ a * (1 / 2 : ℝ) ^ b := by rw [mul_pow]; ring
    _ = _ := by norm_num
lemma Qcu (j : ℕ) :
    8 * ((2 : ℝ) ^ j * (7 / 8 : ℝ) ^ Qan j) ≤
      (1 / 2 : ℝ) ^ (j + 1) := by
  have hsmall : (7 / 8 : ℝ) ^ Qan j ≤ (1 / 2 : ℝ) ^ (2 * j + 4) := by
    calc
      _ = ((7 / 8 : ℝ) ^ 40) ^ (j + 1) := by rw [← pow_mul]; rfl
      _ ≤ ((1 / 2 : ℝ) ^ 5) ^ (j + 1) :=
        pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = (1 / 2 : ℝ) ^ (5 * (j + 1)) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ 8 * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j + 4)) := by gcongr
    _ = (2 : ℝ) ^ (j + 3) * (1 / 2 : ℝ) ^ ((j + 3) + (j + 1)) := by
      have hcoef : 8 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 3) := by rw [pow_add]; ring
      rw [← mul_assoc, hcoef]
      congr 2
      omega
    _ = _ := dyadic_cancel _ _
lemma Qcx (j : ℕ) :
    2 * ((2 : ℝ) ^ QaD j) ^ 2 *
      (4 * (2 : ℝ) ^ QaB j *
        (1 / 2 : ℝ) ^ (Qaw j + 1)) ≤
      (1 / 2 : ℝ) ^ (j + 1) := by
  let a := 2 * QaD j + QaB j + 3
  have he : Qaw j + 1 = a + (j + 8) := by
    dsimp [Qaw, a]
    omega
  have hcoef : 2 * ((2 : ℝ) ^ QaD j) ^ 2 *
      (4 * (2 : ℝ) ^ QaB j) = (2 : ℝ) ^ a := by
    dsimp [a]
    rw [pow_add, pow_add, show 2 * QaD j =
      QaD j * 2 by omega, pow_mul]
    ring
  calc
    _ = (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + (j + 8)) := by
      rw [he]
      rw [← mul_assoc, hcoef]
    _ = (1 / 2 : ℝ) ^ (j + 8) := dyadic_cancel _ _
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
lemma Qcy (j : ℕ) :
    8 * ((2 : ℝ) ^ j * (7 / 8 : ℝ) ^ Qan j) +
      2 * ((2 : ℝ) ^ QaD j) ^ 2 *
        (4 * (2 : ℝ) ^ QaB j *
          (1 / 2 : ℝ) ^ (Qaw j + 1)) ≤ (1 / 2 : ℝ) ^ j := by
  have h₁ := Qcu j
  have h₂ := Qcx j
  have he : (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (j + 1) =
      (1 / 2 : ℝ) ^ j := by rw [pow_succ]; ring
  exact (add_le_add h₁ h₂).trans_eq he
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
noncomputable def Qar {n : ℕ} (F : BooleanCube n → ℝ)
    (E : BooleanCube n → Bool) (x : BooleanCube n) : ℝ :=
  if E x then 1 else F x
noncomputable def QaK {n : ℕ} (P T : BooleanCube n → ℝ)
    (x : BooleanCube n) : ℝ := P x * (1 - T x)
lemma Qc0 {n : ℕ} {F : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (E : BooleanCube n → Bool) (x : BooleanCube n) :
    Qar F E x = 0 ∨ Qar F E x = 1 := by
  unfold Qar
  split_ifs
  · exact Or.inr rfl
  · exact hF x
lemma QcX {n : ℕ} {F P T : BooleanCube n → ℝ}
    {E : BooleanCube n → Bool} (he : ∀ x, E x = false → P x = F x)
    (x : BooleanCube n) (hx : Qar F E x = 0) :
    QaK P T x = 0 := by
  have hE : E x = false := by
    cases h : E x <;> simp_all [Qar]
  have hF : F x = 0 := by simpa [Qar, hE] using hx
  simp [QaK, he x hE, hF]
lemma QcU {n p q : ℕ} {P T : BooleanCube n → ℝ}
    (hP : WalshDegreeLE P p) (hT : WalshDegreeLE T q) :
    WalshDegreeLE (QaK P T) (p + q) :=
  hP.mul ((WalshDegreeLE.const 1 q).sub hT)
lemma QcW {n : ℕ} {F P T : BooleanCube n → ℝ}
    {E : BooleanCube n → Bool} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (he : ∀ x, E x = false → P x = F x) {B : ℝ} (hB : 1 ≤ B)
    (hP : ∀ x, |P x| ≤ B) (x : BooleanCube n) :
    (Qar F E x - QaK P T x) ^ 2 ≤
      2 * (if E x then (1 : ℝ) else 0) +
        2 * B ^ 2 * ((if E x then (1 : ℝ) else 0) - T x) ^ 2 := by
  have hp : (P x) ^ 2 ≤ B ^ 2 := by
    have ha := abs_le.mp (hP x)
    nlinarith
  have hBsq : 1 ≤ B ^ 2 := by nlinarith
  cases hE : E x
  · have heq := he x hE
    rcases hF x with hf | hf
    · simp [Qar, QaK, hE, heq, hf]
      positivity
    · simp only [Qar, QaK, hE,
        Bool.false_eq_true, ite_false, heq, hf, one_mul, mul_zero, zero_add]
      have hh := mul_le_mul_of_nonneg_right hBsq (sq_nonneg (T x))
      nlinarith only [hh, sq_nonneg (T x)]
  · simp only [Qar, QaK, hE, ite_true]
    have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg (1 - T x))
    nlinarith only [hh, sq_nonneg (1 + P x * (1 - T x))]
theorem QcV {n : ℕ} {F P T : BooleanCube n → ℝ}
    {E : BooleanCube n → Bool} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (he : ∀ x, E x = false → P x = F x) {B δ ε : ℝ} (hB : 1 ≤ B)
    (hP : ∀ x, |P x| ≤ B)
    (hE : cubeAverage (fun x => if E x then (1 : ℝ) else 0) ≤ δ)
    (hT : cubeAverage (fun x => ((if E x then (1 : ℝ) else 0) - T x) ^ 2) ≤ ε) :
    cubeAverage (fun x =>
      (Qar F E x - QaK P T x) ^ 2) ≤
        2 * δ + 2 * B ^ 2 * ε := by
  have hh := Qao (QcW (T := T) hF he hB hP)
  rw [cubeAverage_add, Qai, Qai] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
    (mul_le_mul_of_nonneg_left hT (by positivity)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def cubeDensityLaw {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) : FiniteLaw (BooleanCube n) where
  weight x := g x / Fintype.card (BooleanCube n)
  nonneg x := div_nonneg (hg x) (Nat.cast_nonneg _)
  total := by simpa only [← sum_div, cubeAverage] using hmean
lemma Qbc {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) (f : BooleanCube n → ℝ) :
    (cubeDensityLaw g hg hmean).average f = cubeAverage (fun x => g x * f x) := by
  unfold FiniteLaw.average cubeDensityLaw cubeAverage
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  ring
lemma Qde {n : ℕ} (g : BooleanCube n → ℝ)
    (hmean : cubeAverage g = 1) :
    cubeAverage (fun x => (g x + 1) / 2) = 1 := by
  have heq : (fun x => (g x + 1) / 2) = fun x => (1 / 2 : ℝ) * (g x + 1) := by
    funext x
    ring
  rw [heq, Qai, cubeAverage_add, hmean, QaJ]
  norm_num
noncomputable def mixedCubeLaw {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) : FiniteLaw (BooleanCube n) :=
  cubeDensityLaw (fun x => (g x + 1) / 2) (fun x => by have hx := hg x; positivity)
    (Qde g hmean)
lemma QdD {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) (E : BooleanCube n → Prop) :
    (mixedCubeLaw g hg hmean).probability E =
      ((cubeDensityLaw g hg hmean).probability E +
        cubeAverage (fun x => if E x then (1 : ℝ) else 0)) / 2 := by
  unfold mixedCubeLaw FiniteLaw.probability
  rw [Qbc, Qbc]
  have heq : (fun x => (g x + 1) / 2 * (if E x then (1 : ℝ) else 0)) =
      fun x => (1 / 2 : ℝ) *
        (g x * (if E x then (1 : ℝ) else 0) + (if E x then (1 : ℝ) else 0)) := by
    funext x
    ring
  rw [heq, Qai, cubeAverage_add]
  ring
theorem QdC {n : ℕ} (g : BooleanCube n → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1) (E : BooleanCube n → Prop)
    {δ : ℝ} (hE : (mixedCubeLaw g hg hmean).probability E ≤ δ) :
    (cubeDensityLaw g hg hmean).probability E ≤ 2 * δ ∧
      cubeAverage (fun x => if E x then (1 : ℝ) else 0) ≤ 2 * δ := by
  rw [QdD] at hE
  have hμ := (cubeDensityLaw g hg hmean).Qbk E
  have hU : 0 ≤ cubeAverage (fun x => if E x then (1 : ℝ) else 0) := by
    calc
      0 = cubeAverage (fun _ : BooleanCube n => (0 : ℝ)) := by simp
      _ ≤ _ := Qao (fun x => by split_ifs <;> norm_num)
  constructor <;> linarith
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma QbE {n : ℕ} {F : BooleanCube n → ℝ}
    (hF : ∀ x, F x = 0 ∨ F x = 1) (E : BooleanCube n → Bool) (x : BooleanCube n) :
    |F x - Qar F E x| ≤ if E x then (1 : ℝ) else 0 := by
  cases hE : E x
  · simp [Qar, hE]
  · rcases hF x with h | h <;> simp [Qar, hE, h]
theorem Qag.approximation_lower {n p q t : ℕ}
    {g F P T : BooleanCube n → ℝ} {E : BooleanCube n → Bool}
    (hwise : Qag g t) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hP : WalshDegreeLE P p) (hT : WalshDegreeLE T q) (ht : (p + q) + (p + q) ≤ t)
    (houtside : ∀ x, E x = false → P x = F x)
    {B δ ε : ℝ} (hB : 1 ≤ B) (hbound : ∀ x, |P x| ≤ B)
    (hE : (mixedCubeLaw g hg hmean).probability (fun x => E x = true) ≤ δ)
    (herror : cubeAverage (fun x => ((if E x then (1 : ℝ) else 0) - T x) ^ 2) ≤ ε) :
    cubeAverage F - (8 * δ + 2 * B ^ 2 * ε) ≤ cubeAverage (fun x => g x * F x) := by
  have hmix := QdC g hg hmean (fun x => E x = true) hE
  have hU : cubeAverage (fun x => if E x then (1 : ℝ) else 0) ≤ 2 * δ := by
    convert! hmix.2 using 1
    congr 1
    funext x
    by_cases h : E x = true <;> simp [h]
  have hG : cubeAverage (fun x => g x * (if E x then (1 : ℝ) else 0)) ≤ 2 * δ := by
    have hm := hmix.1
    rw [FiniteLaw.probability, Qbc] at hm
    convert! hm using 1
    congr 1
    funext x
    by_cases h : E x = true <;> simp [h]
  have hu : cubeAverage (fun x => |F x - Qar F E x|) ≤ 2 * δ :=
    (Qao (QbE hF E)).trans hU
  have hm : cubeAverage (fun x => g x * |F x - Qar F E x|) ≤ 2 * δ :=
    (Qao (fun x => mul_le_mul_of_nonneg_left
      (QbE hF E x) (hg x))).trans hG
  have hs := QcV hF houtside hB hbound hU herror
  have hdeg := ((QcU hP hT).minorant).mono ht
  have hh := hwise.semiExact_lower hg (Qc0 hF E)
    (QcX houtside) hdeg hu hm hs
  convert! hh using 1
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
theorem AC0Circuit.dyadic_comparison_lower {n j t : ℕ} (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) (ht : bravermanDegree j ≤ t)
    (g : BooleanCube n → ℝ) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hwise : Qag g t) :
    cubeAverage c.indicator - (1 / 2 : ℝ) ^ j ≤
      cubeAverage (fun x => g x * c.indicator x) := by
  obtain ⟨P, E, hP, hdepth, hsize, hprob, hexact, hnorm⟩ :=
    c.dyadic_approximation (mixedCubeLaw g hg hmean) hc hm
  let D := switchingDegree 89 (Qaw j)
  have herror : cubeAverage (fun x => (E.indicator x - walshTruncation E.indicator D x) ^ 2) ≤
      4 * (2 : ℝ) ^ QaB j *
        (1 / 2 : ℝ) ^ (Qaw j + 1) := by
    apply (E.fourier_tail_polynomial_degree 89 (Qaw j) hdepth
      (Qcr j)).trans
    have hreal : (E.size : ℝ) ≤ (2 : ℝ) ^ QaB j := by
      exact_mod_cast hsize
    gcongr
  have hF (x) : c.indicator x = 0 ∨ c.indicator x = 1 := by
    cases he : c.eval x <;> simp [AC0Circuit.indicator, he]
  have hbound : 1 ≤ (2 : ℝ) ^ QaD j := one_le_pow₀ (by norm_num)
  have hdegree : (bravermanBase j ^ 22 + D) + (bravermanBase j ^ 22 + D) ≤ t := by
    dsimp [bravermanDegree] at ht
    dsimp [D]
    omega
  have hh := hwise.approximation_lower hg hmean hF hP
    (Qeo E.indicator D) hdegree
    (fun x hx => hexact x (by simp [hx])) hbound hnorm hprob herror
  have hloss := Qcy j
  linarith
theorem AC0Circuit.dyadic_comparison {n j t : ℕ} (c : AC0Circuit n)
    (hc : c.depth ≤ 22) (hm : c.size ≤ 2 ^ j) (ht : bravermanDegree j ≤ t)
    (g : BooleanCube n → ℝ) (hg : ∀ x, 0 ≤ g x) (hmean : cubeAverage g = 1)
    (hwise : Qag g t) :
    |cubeAverage (fun x => g x * c.indicator x) - cubeAverage c.indicator| ≤
      (1 / 2 : ℝ) ^ j := by
  have hlo := c.dyadic_comparison_lower hc hm ht g hg hmean hwise
  have hhi := c.negate.dyadic_comparison_lower (by simpa [AC0Circuit.negate_depth] using hc)
    (by simpa [AC0Circuit.negate_size] using hm) ht g hg hmean hwise
  have hu : cubeAverage c.negate.indicator = 1 - cubeAverage c.indicator := by
    change cubeAverage (fun x => c.negate.indicator x) = _
    simp_rw [AC0Circuit.QaZ]
    rw [cubeAverage_sub, QaJ]
  have hgneg : cubeAverage (fun x => g x * c.negate.indicator x) =
      1 - cubeAverage (fun x => g x * c.indicator x) := by
    simp_rw [AC0Circuit.QaZ, mul_sub, mul_one]
    rw [cubeAverage_sub, hmean]
  rw [hu, hgneg] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end TPC
end OAI
namespace OAI
namespace TPC
def Qad (f : ℕ → ℕ) : Prop :=
  ∃ K C : ℕ, ∀ j, f j ≤ K * (j + 1) ^ C
namespace Qad
theorem const (a : ℕ) : Qad (fun _ => a) :=
  ⟨a, 0, fun _ => by simp⟩
theorem id : Qad (fun j => j) :=
  ⟨1, 1, fun _ => by simp⟩
theorem add {f g : ℕ → ℕ} (hf : Qad f) (hg : Qad g) :
    Qad (fun j => f j + g j) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K + L, C + D, fun j => ?_⟩
  calc
    _ ≤ K * (j + 1) ^ C + L * (j + 1) ^ D := Nat.add_le_add (hK j) (hL j)
    _ ≤ K * (j + 1) ^ (C + D) + L * (j + 1) ^ (C + D) := by
      gcongr <;> omega
    _ = _ := by ring
theorem mul {f g : ℕ → ℕ} (hf : Qad f) (hg : Qad g) :
    Qad (fun j => f j * g j) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K * L, C + D, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) * (L * (j + 1) ^ D) := Nat.mul_le_mul (hK j) (hL j)
    _ = _ := by rw [pow_add]; ring
theorem pow {f : ℕ → ℕ} (hf : Qad f) (k : ℕ) :
    Qad (fun j => f j ^ k) := by
  obtain ⟨K, C, hK⟩ := hf
  refine ⟨K ^ k, C * k, fun j => ?_⟩
  calc
    _ ≤ (K * (j + 1) ^ C) ^ k := Nat.pow_le_pow_left (hK j) k
    _ = _ := by rw [mul_pow, pow_mul]
end Qad
theorem Qco : Qad bravermanDegree := by
  have hid := Qad.id
  have hbase : Qad bravermanBase :=
    ((Qad.const 40).mul (hid.add (Qad.const 1))).mul
      (hid.add (Qad.const 3))
  have hnorm : Qad QaD :=
    ((Qad.const 2).mul hid |>.add (Qad.const 3)).mul
      (((Qad.const 2).mul hbase |>.add (Qad.const 2)).pow 22)
  have herror : Qad QaB :=
    (Qad.const 20).mul (hid.add (Qad.const 3))
  have hr : Qad Qaw :=
    ((((Qad.const 2).mul hnorm).add herror).add hid).add
      (Qad.const 10)
  have hden : Qad (fun j => QaH (Qaw j)) :=
    (Qad.const 24).mul
      ((((Qad.const 2).mul hr).add (Qad.const 3)).pow 2)
  have hD : Qad (fun j => switchingDegree 89 (Qaw j)) :=
    (((Qad.const 8).mul (hr.add (Qad.const 1))).mul
      (hden.pow 89))
  exact (Qad.const 2).mul ((hbase.pow 22).add hD)
theorem Qcp :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ j, bravermanDegree j ≤ K * (j + 1) ^ C := by
  obtain ⟨K, C, h⟩ := Qco
  refine ⟨K + 1, C + 1, by omega, by omega, fun j => (h j).trans ?_⟩
  exact Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_right (by omega) (Nat.le_succ C))
end TPC
end OAI
namespace OAI
namespace TPC
lemma QcT (m : ℕ) (hm : 1 ≤ m) (ε : ℝ)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ j : ℕ, m ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j ≤ ε ∧
      (j : ℝ) + 1 ≤ 6 * Real.log ((m : ℝ) / ε) := by
  let L := Real.log ((m : ℝ) / ε)
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hratio : (2 : ℝ) ≤ (m : ℝ) / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hL : 1 / 2 ≤ L := hlogtwo.trans (Real.log_le_log (by norm_num) hratio)
  let j := ⌈2 * L⌉₊
  have hjlo : 2 * L ≤ (j : ℝ) := Nat.le_ceil _
  have hjhi : (j : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlogbound : L ≤ (j : ℝ) * Real.log 2 := by
    nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
  have hx : (m : ℝ) / ε ≤ (2 : ℝ) ^ j := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simpa only [Real.log_pow] using hlogbound
  have hmul : (m : ℝ) ≤ (2 : ℝ) ^ j * ε := (div_le_iff₀ hε).mp hx
  have hmle : (m : ℝ) ≤ (2 : ℝ) ^ j := by nlinarith [show (0 : ℝ) < 2 ^ j by positivity]
  have heps : (1 / 2 : ℝ) ^ j ≤ ε := by
    have hh : (1 : ℝ) / (2 : ℝ) ^ j ≤ ε :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    simpa only [div_pow, one_pow] using hh
  exact ⟨j, by exact_mod_cast hmle, heps, by linarith⟩
theorem Qcn :
    ∃ K C : ℕ, 0 < K ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℕ,
        (K : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C ≤ (t : ℝ) →
        ∃ j : ℕ, m ≤ 2 ^ j ∧ (1 / 2 : ℝ) ^ j ≤ ε ∧ bravermanDegree j ≤ t := by
  obtain ⟨K, C, hK, hC, hbound⟩ := Qcp
  refine ⟨K * 6 ^ C, C, by positivity, hC, ?_⟩
  intro m hm ε hε hεhalf t ht
  obtain ⟨j, hmj, hjε, hjlog⟩ := QcT m hm ε hε hεhalf
  refine ⟨j, hmj, hjε, ?_⟩
  have hj : (bravermanDegree j : ℝ) ≤ (K : ℝ) * ((j : ℝ) + 1) ^ C := by
    exact_mod_cast hbound j
  have hdeg : (bravermanDegree j : ℝ) ≤ (t : ℝ) := by
    calc
      _ ≤ _ := hj
      _ ≤ (K : ℝ) * (6 * Real.log ((m : ℝ) / ε)) ^ C := by gcongr
      _ = ((K * 6 ^ C : ℕ) : ℝ) * (Real.log ((m : ℝ) / ε)) ^ C := by
        push_cast
        rw [mul_pow]
        ring
      _ ≤ _ := ht
  exact_mod_cast hdeg
end TPC
end OAI
namespace OAI
namespace TPC
theorem Qcq : Qa3 := by
  obtain ⟨K, C, hK, hC, hbudget⟩ := Qcn
  refine ⟨K, C, hK, hC, ?_⟩
  intro n c hc ε hε hεhalf t ht g hg hmean hwise
  obtain ⟨j, hmj, hεj, htj⟩ := hbudget c.size c.size_pos ε hε hεhalf t ht
  exact (c.dyadic_comparison hc hmj htj g hg hmean hwise).trans hεj
end TPC
end OAI
open Finset OAI.TPC
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1.H1 := by
  obtain ⟨K,C,hK,hC,hm⟩ := Qcq
  refine ⟨K,C,hK,hC,?_⟩
  intro n
  dsimp only
  intro f d s hf hd
  let P (u : BooleanCube n → Bool) (a b:ℕ) := ∃ c : AC0Circuit n, c.eval = u ∧ c.depth = a ∧ c.size = b
  have h0 : ∀ (i:Fin n) (b:Bool), P (fun x => if b then x i else !(x i)) 0 1 :=
    fun i b => ⟨.literal i b, rfl, rfl, rfl⟩
  obtain ⟨c,rfl,rfl,rfl⟩ := hf P h0 (by
    intro k u a b h
    unfold P at h
    choose v hv ha hb using h
    rw [← funext hv, ← funext ha, ← funext hb]
    exact ⟨⟨.andGate v,rfl,rfl,rfl⟩, ⟨.orGate v,rfl,rfl,rfl⟩⟩)
  exact hm n c hd
