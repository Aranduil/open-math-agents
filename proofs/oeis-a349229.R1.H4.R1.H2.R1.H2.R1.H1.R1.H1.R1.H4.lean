import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
lemma QbV (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.average (fun x => f x * c) = μ.average f * c := by
  simp only [average, mul_assoc, sum_mul]
noncomputable def independent [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
lemma QcN [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma Qdh (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num
lemma Qdg (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
  classical
  apply (μ.average_mono (g := fun _ => 1) ?_).trans_eq (μ.average_const 1)
  intro x
  split_ifs <;> norm_num
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [DecidableEq α] {N : ℕ}
def QaA (label : Fin N → α) (perfect : Finset (Fin N))
    (i : Fin N) : Finset (Fin N) :=
  let p := perfect.filter (fun j => label j = label i)
  if p.Nonempty then p else univ.filter (fun j => label j = label i)
lemma Qca (label : Fin N → α)
    (perfect : Finset (Fin N)) (i : Fin N) :
    (QaA label perfect i).Nonempty := by
  dsimp only [QaA]
  split_ifs with h
  · exact h
  · exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
def QaK (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) : Fin N :=
  (QaA label perfect i).min'
    (Qca label perfect i)
lemma Qcc (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    QaK label perfect i ∈ QaA label perfect i :=
  min'_mem _ _
theorem QaY (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    label (QaK label perfect i) = label i := by
  have hm := Qcc label perfect i
  dsimp only [QaA] at hm
  split_ifs at hm <;> exact (mem_filter.mp hm).2
theorem Qcb (label : Fin N → α) (perfect : Finset (Fin N))
    (i j : Fin N) : QaK label perfect i = QaK label perfect j ↔
      label i = label j := by
  constructor
  · intro h
    exact (QaY label perfect i).symm.trans
      ((congrArg label h).trans (QaY label perfect j))
  · intro h
    have hc : QaA label perfect i =
        QaA label perfect j := by
      simp only [QaA, h]
    unfold QaK
    simp only [hc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev CrudeWordCode (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)
theorem QbX (R N D : ℕ) :
    Fintype.card (CrudeWordCode R N D) = 2 ^ R * (N ^ N * (D ^ N * 2 ^ N)) := by
  simp only [CrudeWordCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
lemma QbY (R N D : ℕ) :
    (Fintype.card (CrudeWordCode R N D) : ℝ) ≤
      Real.exp (R * Real.log 2 + N * Real.log (N + 1) +
        N * Real.log (D + 1) + N * Real.log 2) := by
  have hp (n k : ℕ) : (n : ℝ) ^ k ≤ Real.exp ((k : ℝ) * Real.log (n + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < n + 1)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k
  have htwo (k : ℕ) : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [QbX]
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
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
def joinCoordinates (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
omit [Fintype ι] in
@[simp] lemma QaL (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : S) : joinCoordinates S x y i = x i := by simp [joinCoordinates, i.property]
omit [Fintype ι] in
@[simp] lemma Qa2 (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : {i // i ∉ S}) : joinCoordinates S x y i = y i := by simp [joinCoordinates, i.property]
namespace FiniteLaw
variable [Fintype A]
lemma QcO (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (independent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold probability
  calc
    _ = (independent μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (independent μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := QcN μ (fun i x => if E i x then 1 else 0)
lemma QcP (μ : ι → FiniteLaw A) (S : Finset ι)
    (x : S → A) (y : {i // i ∉ S} → A) :
    (independent μ).weight (joinCoordinates S x y) =
      (independent (fun i : S => μ i)).weight x *
      (independent (fun i : {i // i ∉ S} => μ i)).weight y := by
  change (∏ i, (μ i).weight (joinCoordinates S x y i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [QaL, Qa2, independent]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
lemma QaZ (μ : ι → FiniteLaw A) (S : Finset ι) (f : (ι → A) → ℝ) :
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
      simp only [QcP, average, mul_sum]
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
namespace TPC
open Finset
lemma Qdp {p : ℕ} (r : ZMod p) (n offset : ℤ)
    (hn : (n : ZMod p) = r) :
    (p : ℤ) ∣ n + offset ↔ r = -(offset : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hn, add_eq_zero_iff_eq_neg]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Submodule
variable {K κ V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype κ] [DecidableEq κ]
def pairFamily (v : κ → Fin 2 → V) (S : Finset κ) : S × Fin 2 → V :=
  fun z => v z.1 z.2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Submodule
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι]
def EqualLabelPairs (label : ι → α) :=
  {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1}
instance Qd9 (label : ι → α) : Fintype (EqualLabelPairs label) :=
  inferInstanceAs (Fintype {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})
instance Qd8 (label : ι → α) : DecidableEq (EqualLabelPairs label) :=
  inferInstanceAs (DecidableEq {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})
noncomputable def QcQ (label : ι → α) (offset : ι → α → K)
    (p : EqualLabelPairs label) : Fin 2 → (α → K) :=
  ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun K α p.val.1]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {K α V : Type*} [Field K] [Fintype α]
  [AddCommGroup V] [Module K V]
noncomputable def formalDeparture (label : ℕ → α) (coefficient : ℕ → K) (n : ℕ) : α → K :=
  ∑ i ∈ range n, coefficient i • Pi.basisFun K α (label i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
def Qai (S : Finset ι) (a x : ι → A) : ι → A := S.piecewise a x
omit [Fintype ι] [Fintype A] [DecidableEq A] in
@[simp] lemma Qbm (S : Finset ι) (a x : ι → A) (i : ι) :
    Qai S a x i = if i ∈ S then a i else x i := rfl
noncomputable def mixedDifference (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (Qai S a x)
namespace FiniteLaw
omit [DecidableEq A] in
lemma QaT (μ : FiniteLaw A) (c : ℝ) (f : A → ℝ) :
    μ.average (fun x => c * f x) = c * μ.average f := by
  simp only [average, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  ring
omit [DecidableEq A] in
lemma abs_average_le (μ : FiniteLaw A) (f : A → ℝ) :
    |μ.average f| ≤ μ.average (fun x => |f x|) := by
  unfold average
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl
  intro x _
  rw [abs_mul, abs_of_nonneg (μ.nonneg x)]
lemma QbW (μ : FiniteLaw A) (a : A) (F : A → ℝ) :
    μ.average (fun x => (if x = a then (1 : ℝ) else 0) * F x) = μ.weight a * F a := by
  simp [average]
lemma QcM (μ : ι → FiniteLaw A) (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x => (∏ i, if x i = a i then (1 : ℝ) else 0) * F x) =
      (∏ i, (μ i).weight (a i)) * F a := by
  have hpin (x : ι → A) : (∏ i, if x i = a i then (1 : ℝ) else 0) =
      if x = a then (1 : ℝ) else 0 := by
    by_cases hx : x = a
    · simp [hx]
    · have hn : ¬∀ i, x i = a i := fun h => hx (funext h)
      simp [Fintype.prod_boole, hx, hn]
  simp only [hpin]
  exact QbW (independent μ) a F
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma force_join (S : Finset ι) (a : ι → A)
    (x : S → A) (y : {i // i ∉ S} → A) :
    Qai S a (joinCoordinates S x y) =
      joinCoordinates S (fun i : S => a i) y := by
  funext i
  by_cases hi : i ∈ S <;> simp [Qai, piecewise, joinCoordinates, hi]
theorem Qbp (μ : ι → FiniteLaw A) (S : Finset ι)
    (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ S, if x i = a i then (1 : ℝ) else 0) * F x) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (fun x => F (Qai S a x)) := by
  rw [QaZ μ S]
  have hin (y : {i // i ∉ S} → A) :
      (independent (fun i : S => μ i)).average (fun x =>
        (∏ i ∈ S, if joinCoordinates S x y i = a i then (1 : ℝ) else 0) *
          F (joinCoordinates S x y)) =
        (∏ i ∈ S, (μ i).weight (a i)) * F (joinCoordinates S (fun i : S => a i) y) := by
    have hpin := QcM (fun i : S => μ i) (fun i : S => a i)
      (fun x => F (joinCoordinates S x y))
    have hp (x : S → A) :
        (∏ i ∈ S, if joinCoordinates S x y i = a i then (1 : ℝ) else 0) =
          ∏ i : S, if x i = a i then (1 : ℝ) else 0 := by
      rw [← Finset.prod_coe_sort S]
      simp only [QaL]
    simp_rw [hp]
    rw [← Finset.prod_coe_sort S]
    exact hpin
  simp_rw [hin]
  rw [QaT, QaZ μ S (fun x => F (Qai S a x))]
  congr 1
  apply congrArg (independent (fun i : {i // i ∉ S} => μ i)).average
  funext y
  simp only [force_join, average_const]
theorem QcD (μ : ι → FiniteLaw A) (a : ι → A)
    (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x) =
      (∏ i, (μ i).weight (a i)) * (independent μ).average (mixedDifference a F) := by
  have hexp (x : ι → A) :
      (∏ i, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) =
      ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i)) *
        ∏ i ∈ S, if x i = a i then (1 : ℝ) else 0 := by
    simp only [sub_eq_add_neg, Fintype.prod_add, prod_neg]
    apply sum_congr rfl
    intro S _
    ring
  have hm : (independent μ).average (mixedDifference a F) =
      ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card *
        (independent μ).average (fun x => F (Qai S a x)) := by
    unfold mixedDifference
    rw [average_sum]
    simp_rw [QaT]
  simp_rw [hexp, sum_mul]
  rw [average_sum, hm, mul_sum]
  apply sum_congr rfl
  intro S _
  have hc : (∏ i ∈ Sᶜ, (μ i).weight (a i)) *
      (∏ i ∈ S, (μ i).weight (a i)) = ∏ i, (μ i).weight (a i) := by
    rw [mul_comm, prod_mul_prod_compl]
  calc
    _ = ((-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i))) *
        (independent μ).average (fun x =>
          (∏ i ∈ S, if x i = a i then (1 : ℝ) else 0) * F x) := by
      rw [← QaT]
      congr 1
      funext x
      ring
    _ = ((-1 : ℝ) ^ Sᶜ.card * (∏ i ∈ Sᶜ, (μ i).weight (a i))) *
        ((∏ i ∈ S, (μ i).weight (a i)) *
          (independent μ).average (fun x => F (Qai S a x))) := by
      rw [Qbp]
    _ = (-1 : ℝ) ^ Sᶜ.card *
        ((∏ i ∈ Sᶜ, (μ i).weight (a i)) * (∏ i ∈ S, (μ i).weight (a i))) *
          (independent μ).average (fun x => F (Qai S a x)) := by ring
    _ = _ := by rw [hc]; ring
end FiniteLaw
omit [Fintype A] [DecidableEq A] in
theorem QbD (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |mixedDifference a F x| ≤ 2 ^ Fintype.card ι := by
  unfold mixedDifference
  calc
    _ ≤ ∑ S : Finset ι, |(-1 : ℝ) ^ Sᶜ.card * F (Qai S a x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset ι, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        hF (Qai S a x)
    _ = _ := by simp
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
@[simp] lemma Qd7 (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement, forward, padding, tuple]
lemma Qct (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring
@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl
lemma Qcs (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.Qct h)
end SignedStep
def Qah (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum
@[simp] lemma Qec (h : ℕ) : Qah h [] = 0 := rfl
@[simp] lemma Qa9 (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qah h (a :: w) = a.displacement h + Qah h w := rfl
@[simp] lemma Qd4 (h : ℕ) (u v : List SignedStep) :
    Qah h (u ++ v) = Qah h u + Qah h v := by
  simp [Qah]
def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip
@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl
@[simp] lemma Qds (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]
@[simp] lemma Qdr (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]
@[simp] lemma Qeb (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]
@[simp] lemma Qdt (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]
@[simp] lemma Qd5 (h : ℕ) (w : List SignedStep) :
    Qah h (reverseWord w) = -Qah h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def PositiveWord (h : ℕ) (x : ℤ) (w : List SignedStep) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.displacement h)) (fun _ => True) x
@[simp] lemma Qea (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial
@[simp] lemma Qdb (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl
lemma Qda (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + Qah h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, Qdb, ih, Qa9]
      simp only [add_assoc, and_assoc]
lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + Qah h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [Qds, Qda]
      constructor
      · simpa only [Qa9, add_assoc] using ih hw
      · have hav := a.Qcs h x ha
        simpa [PositiveWord, Qa9, add_assoc] using hav
def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + Qah h u
lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + Qah h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [Qdt, Qdr] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (Qah h) huv
  simp only [Qd5, Qd4] at hsum ⊢
  omega
def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w
lemma Qbv {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip
lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (Qbv hv))
  · exact Or.inl (hu.trans (by simpa using Qbv hv))
def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u
def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def QaR (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j
def QaI (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ QaR w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ Qah h (w.drop a)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι W A : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
noncomputable def QaH (I : W → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ∏ w : W, (1 - if I w x then 1 else 0)
lemma QcZ (a : ι → A) (c : ℝ) (F : (ι → A) → ℝ) (x : ι → A) :
    mixedDifference a (fun y => c * F y) x = c * mixedDifference a F x := by
  unfold mixedDifference
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qba : List SignedStep → Finset ℕ
  | [] => ∅
  | a :: w => a.tuple.primeFactors ∪ Qba w
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
structure QaQ (ι : Type*) where
  word : List SignedStep
  labels : Fin word.length → Finset ι
namespace QaQ
variable {ι : Type*} [DecidableEq ι]
def Realizes (w : QaQ ι) (value : ι → ℕ) : Prop :=
  ∀ i, ∏ j ∈ w.labels i, value j = (w.word[i.val]'i.isLt).tuple
end QaQ
namespace QaQ
variable {ι : Type*} [DecidableEq ι]
end QaQ
end TPC
end OAI
namespace OAI
namespace TPC
structure QaC (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ
namespace QaC
variable {α : Type*}
def step (w : QaC α) (value : α → ℕ) (j : ℕ) : SignedStep :=
  ⟨w.forward j,value (w.label j) * w.otherColumns j,w.padding j⟩
def word (w : QaC α) (value : α → ℕ) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)
def coefficient (w : QaC α) (h j : ℕ) : ℤ :=
  (if w.forward j then 1 else -1) * (h : ℤ) * w.padding j * w.otherColumns j
end QaC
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
@[simp] lemma Qbn (t : BinaryTree V) : (forestNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [forestNodes, hl, hr]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
universe u
lemma Qbo {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) :
    t.numNodes = Fintype.card V := by
  rw [← Qbn]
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
@[simp] lemma QcJ (f : V → W) (t : BinaryTree V) :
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
    rw [QcJ, Qbo d.tree d.nodup d.cover]
    simpa only [Fintype.card_fin] using d.vertex_bound⟩
def index (d : ForestPathData N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(forestNodes d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [Qbn, Qbo d.tree d.nodup d.cover,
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
variable {α : Type*} {n : ℕ}
def columnNatLabel (label : Fin n → α) (hn : 0 < n) (t : ℕ) : α :=
  if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace AC0Circuit
end AC0Circuit
abbrev StepAlphabet (pairs : Finset (ℕ × ℕ)) := Bool × pairs
def decodeStep {pairs : Finset (ℕ × ℕ)} (a : StepAlphabet pairs) : SignedStep :=
  ⟨a.1, a.2.val.1, a.2.val.2⟩
abbrev Qbb (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : Qbb pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))
abbrev QbB (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : Qbb pairs s //
    MinimalWord (QaI h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
noncomputable def Qal (S : Finset ι) (a : ι → A)
    (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  mixedDifference (fun i : S => a i)
    (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i)
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma Qdw (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (x : S → A) (y : {i // i ∉ S} → A) :
    Qal S a F (joinCoordinates S x y) =
      mixedDifference (fun i : S => a i) (fun z => F (joinCoordinates S z y)) x := by
  simp only [Qal, QaL, Qa2]
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma Qdu (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |Qal S a F x| ≤ 2 ^ S.card := by
  simpa only [Qal, Fintype.card_coe] using
    QbD (fun i : S => a i)
      (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
      (fun z => hF _) (fun i : S => x i)
namespace FiniteLaw
theorem QcE (μ : ι → FiniteLaw A) (S : Finset ι)
    (a : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (Qal S a F) := by
  rw [QaZ μ S]
  have hinner (y : {i // i ∉ S} → A) :
      (independent (fun i : S => μ i)).average (fun x : S → A =>
        (∏ i ∈ S, ((if joinCoordinates S x y i = a i then (1 : ℝ) else 0) -
          (μ i).weight (a i))) * F (joinCoordinates S x y)) =
      (∏ i ∈ S, (μ i).weight (a i)) *
        (independent (fun i : S => μ i)).average
          (mixedDifference (fun i : S => a i) (fun x => F (joinCoordinates S x y))) := by
    have hh := QcD (fun i : S => μ i) (fun i : S => a i)
      (fun x => F (joinCoordinates S x y))
    have hp (x : S → A) :
        (∏ i ∈ S, ((if joinCoordinates S x y i = a i then (1 : ℝ) else 0) -
          (μ i).weight (a i))) =
        ∏ i : S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i)) := by
      rw [← prod_coe_sort S]
      simp only [QaL]
    simp_rw [hp]
    rw [← prod_coe_sort S]
    exact hh
  simp_rw [hinner]
  rw [QaT, QaZ μ S (Qal S a F)]
  simp only [Qdw]
theorem QcF (μ : ι → FiniteLaw A) (S T : Finset ι)
    (hST : Disjoint S T) (a b : ι → A) (F : (ι → A) → ℝ) :
    (independent μ).average (fun x =>
      (∏ i ∈ T, if x i = b i then (1 : ℝ) else 0) *
      ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x)) =
      (∏ i ∈ T, (μ i).weight (b i)) * (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average
          (Qal S a (fun x => F (Qai T b x))) := by
  rw [Qbp μ T b]
  have hp (x : ι → A) :
      (∏ i ∈ S, ((if Qai T b x i = a i then (1 : ℝ) else 0) -
        (μ i).weight (a i))) =
      ∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i)) := by
    apply prod_congr rfl
    intro i hi
    have hiT : i ∉ T := fun hiT => (disjoint_left.mp hST hi hiT)
    simp only [Qbm, hiT, ite_false]
  simp_rw [hp]
  rw [QcE μ S a]
  ring
theorem Qdy (μ : ι → FiniteLaw A) (S T : Finset ι)
    (hST : Disjoint S T) (a b : ι → A) (F : (ι → A) → ℝ) :
    |(independent μ).average (fun x =>
      (∏ i ∈ T, if x i = b i then (1 : ℝ) else 0) *
      ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x))| ≤
      (∏ i ∈ T, (μ i).weight (b i)) * (∏ i ∈ S, (μ i).weight (a i)) *
        (independent μ).average (fun x =>
          |Qal S a (fun x => F (Qai T b x)) x|) := by
  rw [QcF μ S T hST a b F, abs_mul,
    abs_of_nonneg (mul_nonneg (prod_nonneg (fun i _ => (μ i).nonneg _))
      (prod_nonneg (fun i _ => (μ i).nonneg _)))]
  exact mul_le_mul_of_nonneg_left (abs_average_le _ _)
    (mul_nonneg (prod_nonneg (fun i _ => (μ i).nonneg _))
      (prod_nonneg (fun i _ => (μ i).nonneg _)))
end FiniteLaw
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
noncomputable def Qaw (q : ℕ) : ℝ := 4 ^ q.primeFactors.card
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qci (q : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (hq : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    Qaw q ≤ Real.exp (200 * Real.log L) := by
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
  unfold Qaw
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hp
lemma Qch (R : ℕ) (q : Fin R → ℕ) (L : ℝ)
    (hL : 1 ≤ L) (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    (∏ i, L * Qaw (q i)) ≤ Real.exp (201 * R * Real.log L) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hi (i : Fin R) : L * Qaw (q i) ≤
      Real.exp (201 * Real.log L) := by
    calc
      _ ≤ L * Real.exp (200 * Real.log L) :=
        mul_le_mul_of_nonneg_left (Qci (q i) L hL (hq i)) hLp.le
      _ = Real.exp (201 * Real.log L) := by
        conv_lhs => lhs; rw [← Real.exp_log hLp]
        rw [← Real.exp_add]
        congr 1
        ring
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (201 * Real.log L) :=
      Finset.prod_le_prod (fun _ _ => by unfold Qaw; positivity) (fun i _ => hi i)
    _ = Real.exp (201 * R * Real.log L) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1
      ring
noncomputable def Qar (R S : ℕ) (q : Fin R → ℕ) (L external : ℝ) : ℝ :=
  external * 2 ^ S * ∏ i, L * Qaw (q i)
lemma Qbi (R S : ℕ) (q : Fin R → ℕ) (L external : ℝ)
    (hL : 0 ≤ L) (hexternal : 0 ≤ external) :
    0 ≤ Qar R S q L external := by
  unfold Qar Qaw
  positivity
theorem Qcj (R S : ℕ) (q : Fin R → ℕ)
    (L external Cexternal Csingle : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hR : (R : ℝ) ≤ 2 * L) (hS : (S : ℝ) ≤ Csingle * L * Real.log L)
    (hCexternal : 0 ≤ Cexternal)
    (hext : external ≤ Real.exp (Cexternal * L))
    (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    Qar R S q L external ≤
      Real.exp ((Cexternal + Csingle + 402) * L * (Real.log L) ^ 2) := by
  have hpad := Qch R q L hL hq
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
  have hpad' : (∏ i, L * Qaw (q i)) ≤
      Real.exp (402 * L * (Real.log L) ^ 2) := by
    apply hpad.trans
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hR (show 0 ≤ 201 * Real.log L by linarith)
    have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 402 * L * Real.log L by positivity)
    nlinarith
  unfold Qar
  calc
    _ ≤ Real.exp (Cexternal * L * (Real.log L) ^ 2) *
        Real.exp (Csingle * L * (Real.log L) ^ 2) *
        Real.exp (402 * L * (Real.log L) ^ 2) := by
      apply mul_le_mul _ hpad' (by unfold Qaw; positivity) (by positivity)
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
def QaN (lit unlit : ℕ) : ℕ :=
  unlit + if lit = 0 then 0 else 1
def Qat (lit unlit : ℕ) : ℕ :=
  QaN lit unlit - 1
lemma QcS (lit unlit : ℕ) (hm : 2 ≤ lit + unlit) :
    1 ≤ QaN lit unlit := by
  unfold QaN
  split_ifs <;> omega
lemma QdZ (lit unlit : ℕ) (hm : 2 ≤ lit + unlit) :
    unlit ≤ 2 * Qat lit unlit := by
  unfold Qat QaN
  split_ifs <;> omega
lemma QdG {ι : Type*} [Fintype ι]
    (lit unlit : ι → ℕ) (hm : ∀ i, 2 ≤ lit i + unlit i) :
    ∑ i, unlit i ≤ 2 * ∑ i, Qat (lit i) (unlit i) := by
  rw [mul_sum]
  exact sum_le_sum (fun i _ => QdZ _ _ (hm i))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def Qag (label : τ → ι) (i : ι) : Finset τ :=
  univ.filter (fun t => label t = i)
def litOccurrences (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qag label i).filter (fun t => lit t = true)
def Qan (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qag label i).filter (fun t => lit t = false)
omit [Fintype ι] in
lemma lit_unlit_count (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (litOccurrences label lit i).card + (Qan label lit i).card =
      (Qag label i).card := by
  have he : Qan label lit i =
      (Qag label i).filter (fun t => ¬lit t = true) := by
    ext t
    simp [Qan]
  rw [litOccurrences, he]
  exact card_filter_add_card_filter_not (s := Qag label i) (fun t => lit t = true)
def singletonLabels (label : τ → ι) : Finset ι :=
  univ.filter (fun i => (Qag label i).card = 1)
def Qaj (label : τ → ι) : Finset ι :=
  univ.filter (fun i => 2 ≤ (Qag label i).card)
lemma QbS (label : τ → ι) (lit : τ → Bool) :
    (∑ i : Qaj label, (Qan label lit i.val).card) ≤
      2 * ∑ i : Qaj label,
        Qat (litOccurrences label lit i.val).card
          (Qan label lit i.val).card := by
  apply QdG
  intro i
  rw [lit_unlit_count]
  exact (mem_filter.mp i.property).2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ A : Type*} [DecidableEq ι] [DecidableEq A]
def LitConsistent (L : Finset τ) (label : τ → ι) (target : τ → A) : Prop :=
  ∀ t ∈ L, ∀ u ∈ L, label t = label u → target t = target u
noncomputable def litForcedTarget (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (i : ι) : A := by
  classical
  exact if hi : ∃ t ∈ L, label t = i then target (Classical.choose hi) else base i
omit [DecidableEq A] in
lemma Qa3 (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (hL : LitConsistent L label target) (t : τ) (ht : t ∈ L) :
    litForcedTarget L label target base (label t) = target t := by
  classical
  have hex : ∃ u ∈ L, label u = label t := ⟨t, ht, rfl⟩
  simp only [litForcedTarget, dif_pos hex]
  exact hL _ (Classical.choose_spec hex).1 t ht (Classical.choose_spec hex).2
lemma QcT (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (hL : LitConsistent L label target) (x : ι → A) :
    (∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) =
      ∏ i ∈ L.image label, if x i = litForcedTarget L label target base i then (1 : ℝ) else 0 := by
  classical
  have hall : (∀ t ∈ L, x (label t) = target t) ↔
      ∀ i ∈ L.image label, x i = litForcedTarget L label target base i := by
    constructor
    · intro hx i hi
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
      rw [Qa3 L label target base hL t ht]
      exact hx t ht
    · intro hx t ht
      have hi := hx (label t) (mem_image.mpr ⟨t, ht, rfl⟩)
      rwa [Qa3 L label target base hL t ht] at hi
  simp only [Finset.prod_boole, hall]
omit [DecidableEq ι] in
lemma QcU (L : Finset τ) (label : τ → ι) (target : τ → A)
    (hL : ¬LitConsistent L label target) (x : ι → A) :
    (∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) = 0 := by
  classical
  have hno : ¬∀ t ∈ L, x (label t) = target t := by
    intro hx
    apply hL
    intro t ht u hu htu
    exact (hx t ht).symm.trans (htu ▸ hx u hu)
  rw [Finset.prod_boole, if_neg hno]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
omit [Fintype ι] [DecidableEq ι] [Fintype A] in
lemma QbZ [DecidableEq τ] (S : Finset τ)
    (label : τ → ι) (target : τ → A) (θ : ι → ℝ) (x : ι → A) :
    (∏ t ∈ S, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      ∑ U ∈ S.powerset, ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t)) *
        ∏ t ∈ S \ U, if x (label t) = target t then (1 : ℝ) else 0 := by
  rw [Finset.prod_sub]
  apply sum_congr rfl
  intro U _
  ring
lemma Qcn (μ : ι → FiniteLaw A) (S : Finset ι) (L : Finset τ)
    (label : τ → ι) (target : τ → A) (a : ι → A) (c : ℝ) (F : (ι → A) → ℝ)
    (hL : ¬LitConsistent L label target) :
    (FiniteLaw.independent μ).average (fun x => c *
      ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
        ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x))) = 0 := by
  simp only [QcU L label target hL, zero_mul, mul_zero]
  exact FiniteLaw.average_const _ 0
theorem Qcm (μ : ι → FiniteLaw A) (S : Finset ι) (L : Finset τ)
    (label : τ → ι) (target : τ → A) (a base : ι → A) (c : ℝ) (F : (ι → A) → ℝ)
    (hL : LitConsistent L label target) (hSL : Disjoint S (L.image label)) :
    |(FiniteLaw.independent μ).average (fun x => c *
      ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
        ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) * F x)))| ≤
      |c| * (∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) *
        (∏ i ∈ S, (μ i).weight (a i)) *
          (FiniteLaw.independent μ).average (fun x =>
            |Qal S a
              (fun x => F (Qai (L.image label) (litForcedTarget L label target base) x)) x|) := by
  simp_rw [QcT L label target base hL]
  rw [FiniteLaw.QaT, abs_mul]
  calc
    _ ≤ |c| * ((∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) *
        (∏ i ∈ S, (μ i).weight (a i)) *
          (FiniteLaw.independent μ).average (fun x =>
            |Qal S a
              (fun x => F (Qai (L.image label) (litForcedTarget L label target base) x)) x|)) :=
      mul_le_mul_of_nonneg_left (FiniteLaw.Qdy μ S (L.image label) hSL a
        (litForcedTarget L label target base) F) (abs_nonneg c)
    _ = _ := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qaf (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]
@[simp] lemma QaP (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) (hx : x.val < p) :
    (Qaf B p hp hpB).weight x = (p : ℝ)⁻¹ := by
  simp [Qaf, hx]
lemma QdS (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) :
    (Qaf B p hp hpB).weight x ≠ 0 ↔ x.val < p := by
  simp [Qaf, ne_of_gt hp]
lemma QdQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (x : ι → Fin B) :
    (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).weight x ≠ 0 ↔
      ∀ i, (x i).val < p i := by
  simp only [FiniteLaw.independent, prod_ne_zero_iff, mem_univ, true_implies,
    QdS]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.Qbr {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp only [if_pos he, if_pos (h x he), le_refl]
  · simp only [if_neg he]
    split_ifs <;> norm_num
theorem QdR (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (Qaf B p hp hpB).probability
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (Qaf B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [QaP B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [QaP B p hp hpB x hxp, if_neg hxr,
          mul_zero, if_neg hx]
      · simp only [Qaf, if_neg hxp, zero_mul, if_neg hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp
def Qad (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
lemma QcY (w : List SignedStep) (p : ℕ) :
    p ∈ Qad w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [Qad, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev Qbd (n N : ℕ) (ι : Type*) :=
  ι × ι × Fin n × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)
structure QaJ (n N : ℕ) (ι : Type*) where
  mode : Fin 4
  chosen : Finset (Fin n)
  slot : chosen → Qbd n N ι
noncomputable def Qa0 {n N : ℕ} {ι : Type*} (d : QaJ n N ι) :
    Fin 4 × (Fin n → Option (Qbd n N ι)) := by
  classical
  exact (d.mode, fun i => if hi : i ∈ d.chosen then some (d.slot ⟨i, hi⟩) else none)
lemma Qd3 (n N : ℕ) (ι : Type*) :
    Function.Injective (@Qa0 n N ι) := by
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
        simp [Qa0, h, h'] at hi
    · by_cases h' : i ∈ chosen'
      · exfalso
        simp [Qa0, h, h'] at hi
      · exact iff_of_false h h'
  subst mode'
  subst chosen'
  congr 1
  funext i
  have hi := congrFun hfun i.val
  simpa [Qa0, i.property] using hi
instance (n N : ℕ) (ι : Type*) [Finite ι] : Finite (QaJ n N ι) :=
  Finite.of_injective _ (Qd3 n N ι)
noncomputable instance (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype (QaJ n N ι) := Fintype.ofFinite _
end TPC
end OAI
namespace OAI
namespace TPC
namespace QaJ
variable {n N : ℕ} {ι : Type*} [DecidableEq ι]
abbrev left (d : QaJ n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.1
end QaJ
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
  (a.forward, QaK a.prime ∅, a.row, a.isPadding)
lemma Qbf (a : PrimeSlotData R N) (i j : Fin N) :
    a.code.2.1 i = a.code.2.1 j ↔ a.prime i = a.prime j :=
  Qcb a.prime ∅ i j
lemma QaX (a : PrimeSlotData R N) (i : Fin N) :
    a.prime (a.code.2.1 i) = a.prime i :=
  QaY a.prime ∅ i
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
lemma Qdc (a : PrimeSlotData R N) :
    a.code.primeData (fun c => a.prime c.val) = a := by
  cases a with
  | mk forward row isPadding prime =>
      unfold primeData PrimeSlotData.code
      congr 1
      funext i
      exact QaY prime ∅ i
lemma Qc3 (a : PrimeSlotData R N) :
    a.code.numericalWord (fun c => a.prime c.val) = a.word := by
  exact congrArg PrimeSlotData.word (Qdc a)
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
lemma Qbx {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :
    (∑ x : ι → P, ∏ i, ((x i).val : ℝ)⁻¹) = Qac P ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, Qac] using
    (Fintype.prod_sum (fun (_ : ι) (p : P) => (p.val : ℝ)⁻¹)).symm
lemma Qdn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : S → ℕ) (b : {i // i ∉ S} → ℕ) :
    (∏ i, ((joinCoordinates S a b i : ℕ) : ℝ)⁻¹) =
      (∏ i : S, (a i : ℝ)⁻¹) * ∏ i : {i // i ∉ S}, (b i : ℝ)⁻¹ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [QaL, Qa2]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qaa (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
private def cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩
def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val
def columnTupleWord {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    List SignedStep := List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)
noncomputable def QaG {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : QaC (P j) where
  length := R
  label t := w j (cyclicIndex R hR t)
  forward t := forward (cyclicIndex R hR t)
  padding t := padding (cyclicIndex R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def paddingDensity (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) : ℝ := by
  classical
  exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2
noncomputable def integerEdgeKeep (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) : Prop :=
  paddingDensity Q u eligible g n ≤ K / L ∧ extra n
noncomputable def Qa6 (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) : ℝ := by
  classical
  exact if eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
    then L * u q / (g n) ^ 2 else 0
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
lemma QcG (value : (i : α) → P i → ℕ)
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
lemma Qdx {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma Qcf {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors = univ.image (fun j => (w j i).val) := by
  exact QcG (fun _ p => p.val)
    (fun j p => hprime j _ p.property) (fun j => w j i)
    (Qdx (fun j => w j i) hdisjoint)
theorem Qdd {J : ℕ} {P : Fin J → Finset ℕ}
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
theorem QbJ (w : Fin R → SignedStep) (J M : ℕ)
    (hJ : ∀ i, (w i).tuple.primeFactors.card ≤ J)
    (hM : ∀ i, (w i).padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot w) ≤ R * (J + M) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ i : Fin R, ((w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
    _ ≤ ∑ _i : Fin R, (J + M) := sum_le_sum (fun i _ => Nat.add_le_add (hJ i) (hM i))
    _ = _ := by simp
noncomputable def Qav (w : Fin R → SignedStep) :
    ActualPrimeSlot w ≃ Fin (Fintype.card (ActualPrimeSlot w)) :=
  Fintype.equivFin (ActualPrimeSlot w)
noncomputable def Qam (w : Fin R → SignedStep) :
    PrimeSlotData R (Fintype.card (ActualPrimeSlot w)) where
  forward i := (w i).forward
  row j := ((Qav w).symm j).1
  isPadding j := actualSlotKind w ((Qav w).symm j)
  prime j := actualSlotPrime w ((Qav w).symm j)
lemma QbO (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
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
lemma Qbe (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (Qam w).factor i b = if b then (w i).padding else (w i).tuple := by
  have he := (Qav w).symm.prod_comp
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
      dsimp only [Qam]
      congr 1
    _ = _ := QbO w i b ht hq
theorem QbI (w : Fin R → SignedStep)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding) :
    (Qam w).word = List.ofFn w := by
  unfold PrimeSlotData.word
  congr 1
  funext i
  rw [Qbe w i false (ht i) (hq i),
    Qbe w i true (ht i) (hq i)]
  cases he : w i
  simp [Qam, he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace PrimeSlotData
variable {R N : ℕ}
lemma Qbg (a : PrimeSlotData R N) :
    Function.Injective (fun z : a.code.usedClasses => a.prime z.val) := by
  intro z t h
  obtain ⟨i, _, hi⟩ := mem_image.mp z.property
  obtain ⟨j, _, hj⟩ := mem_image.mp t.property
  apply Subtype.ext
  rw [← hi, ← hj]
  apply (a.Qbf i j).mpr
  have he : a.prime (a.code.2.1 i) = a.prime (a.code.2.1 j) := by
    simpa only [hi, hj] using h
  exact (a.QaX i).symm.trans (he.trans
    (a.QaX j))
lemma Qb7 (a : PrimeSlotData R N) :
    (univ.image (fun z : a.code.usedClasses => a.prime z.val)) = univ.image a.prime := by
  ext p
  constructor
  · rintro hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨z.val, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a.code.classAt i, mem_univ _, a.QaX i⟩
lemma Qb5 (a : PrimeSlotData R N)
    (hk : ∀ i j, a.prime i = a.prime j → a.isPadding i = a.isPadding j) :
    a.code.KindConsistent := by
  intro j
  exact hk _ _ (a.QaX j)
lemma Qb6 (a : PrimeSlotData R N)
    (hi : ∀ i j, a.row i = a.row j → a.isPadding i = a.isPadding j →
      a.prime i = a.prime j → i = j) : a.code.RowInjective := by
  intro r b i hi' j hj' he
  have hir := (mem_filter.mp hi').2
  have hjr := (mem_filter.mp hj').2
  exact hi i j (hir.1.trans hjr.1.symm) (hir.2.trans hjr.2.symm)
    ((a.Qbf i j).mp he)
end PrimeSlotData
variable {R : ℕ}
lemma QbN (w : Fin R → SignedStep) (s t : ActualPrimeSlot w)
    (hr : s.1 = t.1) (hk : actualSlotKind w s = actualSlotKind w t)
    (hp : actualSlotPrime w s = actualSlotPrime w t) : s = t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩ <;> cases hr
  · congr 2
    exact Subtype.ext hp
  · cases hk
  · cases hk
  · congr 2
    exact Subtype.ext hp
lemma QbP (w : Fin R → SignedStep)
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
theorem QbF (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (Qam w).code.KindConsistent := by
  apply PrimeSlotData.Qb5
  intro i j hp
  exact QbP w hd _ _ hp
theorem QbG (w : Fin R → SignedStep) :
    (Qam w).code.RowInjective := by
  apply PrimeSlotData.Qb6
  intro i j hr hk hp
  apply (Qav w).symm.injective
  exact QbN w _ _ hr hk hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {R : ℕ}
lemma QbM (w : Fin R → SignedStep) (P : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = false) : actualSlotPrime w s ∈ P := by
  rcases s with ⟨i, p | p⟩
  · exact hP i p.property
  · cases hs
lemma QbL (w : Fin R → SignedStep) (Q : Finset ℕ)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = true) : actualSlotPrime w s ∈ Q := by
  rcases s with ⟨i, p | p⟩
  · cases hs
  · exact hQ i p.property
lemma QbH (w : Fin R → SignedStep) :
    univ.image (Qam w).prime = univ.image (actualSlotPrime w) := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(Qav w).symm i, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨Qav w s, mem_univ _, ?_⟩
    change actualSlotPrime w ((Qav w).symm (Qav w s)) = _
    rw [Equiv.symm_apply_apply]
lemma QbK (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    Qad (List.ofFn w) = univ.image (actualSlotPrime w) := by
  ext p
  simp only [Qad, mem_biUnion, List.mem_toFinset, List.mem_ofFn]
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
theorem QbR (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    (∏ z : (Qam w).code.usedClasses,
      ((Qam w).prime z.val : ℝ)⁻¹) =
      ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹ := by
  rw [QbK w ht hq, ← QbH]
  rw [← PrimeSlotData.Qb7, prod_image]
  exact fun z _ t _ h => (Qam w).Qbg h
theorem QbQ (w : Fin R → SignedStep) (P Q : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) :
    ∃ a : (Qam w).code.tupleClasses → P,
      ∃ b : {z : (Qam w).code.usedClasses //
        z ∉ (Qam w).code.tupleClasses} → Q,
      joinCoordinates (Qam w).code.tupleClasses
        (fun z => (a z).val) (fun z => (b z).val) =
          fun z => (Qam w).prime z.val := by
  let c := (Qam w).code
  have htuple (z : c.tupleClasses) : (Qam w).prime z.val.val ∈ P := by
    apply QbM w P hP
      ((Qav w).symm z.val.val)
    exact (mem_filter.mp z.property).2
  have hpadding (z : {z : c.usedClasses // z ∉ c.tupleClasses}) :
      (Qam w).prime z.val.val ∈ Q := by
    apply QbL w Q hQ
      ((Qav w).symm z.val.val)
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
      e.weight = ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹ := by
  obtain ⟨a, b, hab⟩ := QbQ w P Q hP hQ
  let c := (Qam w).code
  let e : Qap R T P Q :=
    ⟨⟨Fintype.card (ActualPrimeSlot w), by omega⟩, c, a, b⟩
  refine ⟨e, ?_, QbF w hd,
    QbG w, ?_, ?_⟩
  · change c.numericalWord (joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val)) = _
    rw [hab, CrudeWordCode.Qc3]
    exact QbI w ht hq
  · have ha (z : c.tupleClasses) : (a z).val = (Qam w).prime z.val.val := by
      have hz := congrFun hab z.val
      simpa only [QaL] using hz
    intro u v huv
    apply Subtype.ext
    apply (Qam w).Qbg
    change (Qam w).prime u.val.val = (Qam w).prime v.val.val
    exact (ha u).symm.trans (huv.trans (ha v))
  · change (∏ z : c.usedClasses, ((joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val) z : ℕ) : ℝ)⁻¹) = _
    rw [hab]
    exact QbR w (fun i => (ht i).ne_zero) (fun i => (hq i).ne_zero)
end Qap
theorem QcH {W C : Type*} [DecidableEq W] [Fintype C]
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
open Filter
lemma Qcv (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (203 / 200 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (s := (3 / 200 : ℝ)) (by norm_num)).bound
      (show 0 < (1 / 8 : ℝ) / (C + 1) by positivity)
  filter_upwards [eventually_ge_atTop 1, h] with L hL hh
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hh
  have hscaled : C * (Real.log L) ^ 2 ≤ (1 / 8 : ℝ) * L ^ (3 / 200 : ℝ) := by
    calc
      _ ≤ (C + 1) * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (C + 1) * (((1 / 8 : ℝ) / (C + 1)) * L ^ (3 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp [(show C + 1 ≠ 0 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hscaled hLp.le
  have hp : L ^ (203 / 200 : ℝ) = L ^ (3 / 200 : ℝ) * L := by
    calc
      _ = L ^ ((3 / 200 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hLp, Real.rpow_one]
  rw [hp]
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
lemma QdM (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} =
        Fintype.card c.usedClasses := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le (fun z => z ∈ c.tupleClasses))
lemma Qb4 (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ N := by
  rw [c.QdM]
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
    _ ≤ A ^ N := pow_le_pow_right₀ hA c.Qb4
end CrudeWordCode
lemma QdA (s : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hlog : 1 ≤ Real.log L) : Real.log L ≤ s * (Real.log L) ^ 2 := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (sq_nonneg (Real.log L))]
lemma QdB (s k : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hL : 0 < L) (hlog : 1 ≤ Real.log L) :
    L ^ k ≤ Real.exp ((k : ℝ) * s * (Real.log L) ^ 2) := by
  calc
    _ = Real.exp ((k : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (QdA s L hs hlog)
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      nlinarith
lemma Qdz (R N s : ℕ) (L C : ℝ)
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
  apply (QbY R N R).trans
  apply Real.exp_le_exp.mpr
  nlinarith
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure Qae (h J M : ℕ) where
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
namespace Qae
variable {h J M : ℕ} (F : Qae h J M)
lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp
noncomputable def residueLaw (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.independent (fun p => Qaf B p.val (F.prime p).pos (hB _ p.property))
end Qae
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
def QaD {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : ℕ :=
  ∑ j, (singletonLabels (w j)).card
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qa5 (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) {m:ℕ} : ℕ → ℤ → (Fin m → Q) → ℝ :=
  Nat.rec (motive := fun r => ℕ → ℤ → (Fin r → Q) → ℝ) (fun _ _ _ => 1)
    (fun _ prev i n q => weight i n (q 0).val * prev (i+1) (next i n (q 0).val) (Fin.tail q)) m
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QaF {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
    (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (n : ℤ) (w : Qaa J (2 * k) P) (q : Fin (2 * k) → Q) : ℝ :=
  Qa5 Q
    (fun i n q => Qa6 Q u (eligible w i) g L K (extra w i) n q)
    (next w) 0 n q
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qay {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + Qah h (w.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC
def QbA {n : ℕ} {ι : Type*}
    (main : List SignedStep) (word : Fin n → List SignedStep) (value : ι → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  ∃ (mark : Fin n → ι) (attachment position : Fin n → ℕ),
    Monotone attachment ∧ (∀ i, attachment i ≤ main.length) ∧
    Function.Injective value ∧ (∀ j, (value j).Prime) ∧
    (∀ i, MinimalWord (QaI h s supply) (word i)) ∧
    (∀ i t, t ∈ word i → Squarefree t.tuple) ∧
    (∀ i t, t ∈ word i → t.tuple.primeFactors.card = J) ∧
    (∀ i p j, TuplePrimeAt (word i) p j → ¬p ∣ h ∧ ∀ t ∈ word i, ¬p ∣ t.padding) ∧
    (∀ i, value (mark i) ∈ Qba (word i)) ∧
    (∀ i j, j ≠ i → value (mark i) ∉ Qba (word j)) ∧
    (∀ i v, TuplePrimeAt main (value (mark i)) v → v = position i) ∧
    ∃ x : ℤ, ∀ i, PositiveWord h
      (x + Qah h (main.take (attachment i))) (word i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qap.Witnesses {R T : ℕ} {P Q : Finset ℕ}
    (e : Qap R T P Q) (n mainLength : ℕ) (start len : Fin n → ℕ)
    (h s J : ℕ) (supply : ℕ → ℕ → Prop) : Prop :=
  e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
    QbA (e.decode.take mainLength)
      (fun i => (e.decode.drop (start i)).take (len i))
      (fun z => (e.2.2.1 z).val) h s J supply
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (P Q : Finset ℕ) :
    (∑ a : S → P, ∑ b : {i // i ∉ S} → Q,
      ∏ i, ((joinCoordinates S (fun z => (a z).val) (fun z => (b z).val) i : ℕ) : ℝ)⁻¹) =
      Qac P ^ Fintype.card S *
        Qac Q ^ Fintype.card {i // i ∉ S} := by
  simp only [Qdn]
  calc
    _ = (∑ a : S → P, ∏ i, ((a i).val : ℝ)⁻¹) *
        (∑ b : {i // i ∉ S} → Q, ∏ i, ((b i).val : ℝ)⁻¹) := by
      exact (sum_mul_sum _ _ _ _).symm
    _ = _ := by rw [Qbx, Qbx]
lemma Qdf (R T : ℕ) (P Q : Finset ℕ) :
    (∑ e : Qap R T P Q, e.weight) =
      ∑ n : Fin (T + 1), ∑ c : CrudeWordCode R n.val R,
        Qac P ^ Fintype.card c.tupleClasses *
          Qac Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro n _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  change (∑ a : c.tupleClasses → P, ∑ b : {z : c.usedClasses // z ∉ c.tupleClasses} → Q,
    ∏ z : c.usedClasses,
      ((joinCoordinates c.tupleClasses (fun z => (a z).val) (fun z => (b z).val) z : ℕ) : ℝ)⁻¹) = _
  exact QdF c.tupleClasses P Q
theorem Qde (R T : ℕ) (P Q : Finset ℕ) (U : ℝ)
    (hU : 1 ≤ U) (hP : Qac P ≤ U) (hQ : Qac Q ≤ U) :
    (∑ e : Qap R T P Q, e.weight) ≤
      (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  rw [Qdf, sum_mul]
  apply sum_le_sum
  intro n _
  calc
    _ ≤ ∑ _c : CrudeWordCode R n.val R, U ^ T := by
      apply sum_le_sum
      intro c _
      exact (c.class_mass_le (by unfold Qac; positivity)
        (by unfold Qac; positivity) hP hQ hU).trans
        (pow_le_pow_right₀ hU (by omega))
    _ = _ := by simp
theorem Qc8 (R T : ℕ) (P Q : Finset ℕ)
    (F : Finset (Fin R → SignedStep)) (weight : List SignedStep → ℝ) (W U : ℝ)
    (hW : 0 ≤ W) (hU : 1 ≤ U)
    (hP : Qac P ≤ U) (hQ : Qac Q ≤ U)
    (hweight : ∀ w ∈ F, weight (List.ofFn w) ≤ W)
    (hT : ∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ w ∈ F, ∀ i, Squarefree (w i).tuple)
    (hq : ∀ w ∈ F, ∀ i, Squarefree (w i).padding)
    (htP : ∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hqQ : ∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (∑ w ∈ F, weight (List.ofFn w) *
      ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹) ≤
      W * (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  let mass (w : List SignedStep) := ∏ p ∈ Qad w, (p : ℝ)⁻¹
  have hcover : ∀ w ∈ F.image List.ofFn, ∃ e : Qap R T P Q,
      e.decode = w ∧ weight w * mass w ≤ W * e.weight := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨e, he, _, _, _, hmass⟩ := Qap.covers w (hT w hw)
      (ht w hw) (hq w hw) (htP w hw) (hqQ w hw) (hd w hw)
    refine ⟨e, he, ?_⟩
    rw [hmass]
    exact mul_le_mul_of_nonneg_right (hweight w hw) (by dsimp [mass]; positivity)
  calc
    _ = ∑ w ∈ F.image List.ofFn, weight w * mass w := by
      rw [sum_image (fun _ _ _ _ he => List.ofFn_injective he)]
    _ ≤ ∑ e : Qap R T P Q, W * e.weight :=
      QcH (F.image List.ofFn) Qap.decode
        (fun w => weight w * mass w) (fun e => W * e.weight)
        (fun e => mul_nonneg hW e.weight_nonneg) hcover
    _ = W * ∑ e : Qap R T P Q, e.weight := (mul_sum _ _ _).symm
    _ ≤ W * ((∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T) :=
      mul_le_mul_of_nonneg_left (Qde R T P Q U hU hP hQ) hW
    _ = _ := by ring
theorem Qck (R T b : ℕ)
    (L C U : ℝ) (hR : 1 ≤ R) (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hU : 1 ≤ U) (hUP : U ≤ L ^ b) :
    (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T ≤
      Real.exp ((3 + 5 * C + b * C) * R * (Real.log L) ^ 2) := by
  have hcode (n : Fin (T + 1)) :
      (Fintype.card (CrudeWordCode R n.val R) : ℝ) ≤
        Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
    have hn : n.val ≤ T := by omega
    have hnr : (n.val : ℝ) ≤ T := by exact_mod_cast hn
    exact Qdz R n.val R L C hlog le_rfl
      (hnr.trans hslots) (by linarith) hRpoly
  have hcount : (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) ≤
      Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ ((T : ℝ) + 1) * Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          (sum_le_sum (s := (univ : Finset (Fin (T + 1)))) (fun n _ => hcode n))
      _ ≤ Real.exp (2 * R * (Real.log L) ^ 2) *
          Real.exp ((1 + 5 * C) * R * (Real.log L) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact hT.trans (by
          simpa using QdB R 2 L hR hL hlog)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmass : U ^ T ≤ Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ b) ^ T := pow_le_pow_left₀ (by linarith) hUP _
      _ = Real.exp ((T : ℝ) * b * Real.log L) := by
        rw [← pow_mul, ← Real.exp_log hL, ← Real.exp_nat_mul, Real.log_exp]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have ht := mul_le_mul_of_nonneg_right hslots
          (show 0 ≤ (b : ℝ) * Real.log L by positivity)
        nlinarith
  calc
    _ ≤ Real.exp ((3 + 5 * C) * R * (Real.log L) ^ 2) *
        Real.exp ((b : ℝ) * C * R * (Real.log L) ^ 2) :=
      mul_le_mul hcount hmass (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev QbC (n R : ℕ) :=
  Fin (R + 1) × (Fin n → Fin (R + 1)) × (Fin n → Fin (R + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
def Qax {n : ℕ} (main : List SignedStep) (word : Fin n → List SignedStep) :
    List SignedStep := main ++ (List.ofFn word).flatten
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
abbrev WitnessRecord (n R : ℕ) :=
  QbC n R × (Fin n → Fin (R + 1))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) : Finset ι :=
  univ.filter (fun i => i ∉ S ∧ ∃ j, p i ∈ Qad (word j))
def Qbc {ι : Type*} {n : ℕ} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ (j : Fin n) (k : Fin (word j).length),
    p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment j + Qah h ((word j).take k.val) : ℤ) : ZMod (p i))
theorem Qdq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ) :
    (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).probability
      (Qbc p S h B word attachment) ≤
      ∏ i ∈ QaU p S word, (p i : ℝ)⁻¹ := by
  let E (i : ι) (v : Fin B) : Prop := i ∉ S →
    ∀ (j : Fin n) (k : Fin (word j).length),
      p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
        (v.val : ZMod (p i)) =
          -((attachment j + Qah h ((word j).take k.val) : ℤ) : ZMod (p i))
  change (FiniteLaw.independent _).probability (fun x => ∀ i, E i (x i)) ≤ _
  rw [FiniteLaw.QcO]
  unfold QaU
  rw [prod_filter]
  apply Finset.prod_le_prod
  · intro i _
    exact FiniteLaw.Qdh _ _
  · intro i _
    by_cases hi : i ∉ S ∧ ∃ j, p i ∈ Qad (word j)
    · rw [if_pos hi]
      obtain ⟨j, hj⟩ := hi.2
      obtain ⟨k, hk⟩ := (QcY (word j) (p i)).mp hj
      exact ((Qaf B (p i) (hp i) (hpB i)).Qbr
        (fun v hv => hv hi.1 j k hk)).trans_eq (QdR B (p i) (hp i) (hpB i) _)
    · rw [if_neg hi]
      exact FiniteLaw.Qdg _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdo {ι : Type*} [DecidableEq ι] (M W : Finset ι) (weight : ι → ℝ) :
    (∏ i ∈ M, weight i) * (∏ i ∈ W \ M, weight i) = ∏ i ∈ M ∪ W, weight i := by
  have hd : Disjoint M (W \ M) := by
    apply disjoint_left.mpr
    intro i hi hwi
    exact (mem_sdiff.mp hwi).2 hi
  rw [← prod_union hd]
  congr 1
  ext i
  simp only [mem_union, mem_sdiff]
  tauto
lemma QcK {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    QaU p S word =
      (univ.filter (fun i => ∃ j, p i ∈ Qad (word j))) \ S := by
  ext i
  simp only [QaU, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto
theorem QcW {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
        (∏ i ∈ QaU p S word, (p i : ℝ)⁻¹) =
      ∏ i ∈ S ∪ univ.filter (fun i => ∃ j, p i ∈ Qad (word j)),
        (p i : ℝ)⁻¹ := by
  rw [QcK]
  exact Qdo _ _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qd6 (v w : List SignedStep) :
    Qad (v ++ w) =
      Qad v ∪ Qad w := by
  simp only [Qad, List.toFinset_append, union_biUnion]
lemma Qbt {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    Qad (Qax main word) =
      Qad main ∪ univ.biUnion (fun j => Qad (word j)) := by
  rw [Qax, Qd6]
  congr 1
  ext p
  simp only [Qad, mem_biUnion, List.mem_toFinset,
    List.mem_flatten, List.mem_ofFn, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨_, ⟨i, rfl⟩, ha⟩, hp⟩
    exact ⟨i, a, ha, hp⟩
  · rintro ⟨i, a, ha, hp⟩
    exact ⟨a, ⟨word i, ⟨i, rfl⟩, ha⟩, hp⟩
lemma Qcg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hinj : Function.Injective p) (Q : Finset ℕ)
    (hcover : ∀ q ∈ Q, ∃ i, p i = q) :
    (∏ i ∈ univ.filter (fun i => p i ∈ Q), (p i : ℝ)⁻¹) =
      ∏ q ∈ Q, (q : ℝ)⁻¹ := by
  have he : (univ.filter (fun i => p i ∈ Q)).image p = Q := by
    ext q
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hq
      obtain ⟨i, rfl⟩ := hcover q hq
      exact ⟨i, hq, rfl⟩
  conv_rhs => rw [← he, prod_image (fun i _ j _ hij => hinj hij)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def WitnessRecord.Realizes {R T n : ℕ} {P Q : Finset ℕ}
    (d : WitnessRecord n R) (e : Qap R T P Q) (main : List SignedStep) : Prop :=
  e.decode.take d.1.1.val = main ∧
    e.decode = Qax main
      (fun i => (e.decode.drop (d.1.2.1 i).val).take (d.1.2.2 i).val) ∧
    e.weight = ∏ q ∈ Qad e.decode, (q : ℝ)⁻¹
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qaq {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
    (h B : ℕ) (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ k : Fin main.length,
    p i ∈ ((main.get k).padding * (main.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) = -((Qah h (main.take k.val) : ℤ) : ZMod (p i))
theorem Qbu {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep)
    (x y : ι → Fin B) (hxy : ∀ i, i ∉ S → x i = y i) :
    Qaq p S h B main x ↔ Qaq p S h B main y := by
  constructor
  · intro hx i hi k hk
    rw [← hxy i hi]
    exact hx i hi k hk
  · intro hy i hi k hk
    rw [hxy i hi]
    exact hy i hi k hk
theorem QdN {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ)
    (hS : ∀ i ∈ S, p i ∈ Qad main)
    (hcover : ∀ q ∈ Qad (Qax main word), ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).probability
        (fun x => Qaq p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, Qay p h (word j) (attachment j) B y) ≤
      ∏ q ∈ Qad (Qax main word), (q : ℝ)⁻¹ := by
  let words : Fin (n + 1) → List SignedStep := Fin.cases main word
  let atts : Fin (n + 1) → ℤ := Fin.cases 0 attachment
  have hmono :
      (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).probability
        (fun x => Qaq p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, Qay p h (word j) (attachment j) B y) ≤
      (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).probability
        (Qbc p S h B words atts) := by
    apply FiniteLaw.Qbr
    rintro x ⟨hm, y, hy, hw⟩ i hi j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [words, atts, Fin.cases_zero, zero_add] using hm i hi
    · intro k hk
      rw [← hy i hi]
      exact hw j k i hk
  have hb := hmono.trans (Qdq (n + 1) B h p hp hpB S words atts)
  apply (mul_le_mul_of_nonneg_left hb (prod_nonneg (fun _ _ => by positivity))).trans_eq
  rw [QcW]
  have hw (q : ℕ) : (∃ j, q ∈ Qad (words j)) ↔
      q ∈ Qad (Qax main word) := by
    rw [Qbt, mem_union, mem_biUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ (fun i => ?_) j hj
      · exact fun hj => Or.inl hj
      · exact fun hj => Or.inr ⟨i, mem_univ _, hj⟩
    · rintro (hm | ⟨j, _, hj⟩)
      · exact ⟨0, hm⟩
      · exact ⟨j.succ, hj⟩
  have he : S ∪ univ.filter (fun i => ∃ j, p i ∈ Qad (words j)) =
      univ.filter (fun i => p i ∈ Qad (Qax main word)) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, hw]
    constructor
    · rintro (hi | hi)
      · rw [Qbt]
        exact mem_union_left _ (hS i hi)
      · exact hi
    · intro hi
      exact Or.inr hi
  rw [he]
  exact Qcg p hinj _ hcover
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdv {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S M : Finset ι) (hSM : S ⊆ M) (a x : ι → A)
    (R F : (ι → A) → ℝ)
    (hR : ∀ y z, (∀ i, i ∉ M → y i = z i) → R y = R z) :
    Qal S a (fun y => R y * F y) x =
      R x * Qal S a F x := by
  have hsame (z : S → A) :
      R (joinCoordinates S z (fun i : {i // i ∉ S} => x i)) = R x := by
    apply hR
    intro i hi
    have hiS : i ∉ S := fun his => hi (hSM his)
    simp only [joinCoordinates, hiS, dite_false]
  unfold Qal
  simp_rw [hsame]
  exact QcZ _ _ _ _
lemma Qd2 {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) : |QaH I x| ≤ 1 := by
  unfold QaH
  rw [abs_prod]
  calc
    _ ≤ ∏ _w : W, (1 : ℝ) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro w _
      cases hi : I w x <;> norm_num [hi]
    _ = _ := prod_const_one
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaS {h J M : ℕ}
    (F : Qae h J M) (s B D : ℕ) (main : List SignedStep)
    (x : ↥(F.P ∪ F.Q) → Fin B) : ℝ :=
  QaH
    (fun a : Fin (D + 1) × QbB F.pairs h s => fun z => decide
      (Qay (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (Qah h (main.take (min a.1.val main.length))) B z)) x
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma Qbw (label : τ → ι) :
    (univ.filter (fun t : τ => label t ∈ singletonLabels label)).card =
      (singletonLabels label).card := by
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset τ) (singletonLabels label) label
  have hs : (∑ i ∈ singletonLabels label, (Qag label i).card) =
      (singletonLabels label).card := by
    calc
      _ = ∑ _i ∈ singletonLabels label, 1 := by
        apply sum_congr rfl
        intro i hi
        exact (mem_filter.mp hi).2
      _ = _ := by simp
  exact hf.symm.trans hs
omit [Fintype ι] in
lemma Qd0 (label : τ → ι) (lit : τ → Bool) (S : Finset ι) :
    (univ.filter (fun t : τ => label t ∈ S ∧ lit t = false)).card =
      ∑ i ∈ S, (Qan label lit i).card := by
  have hf := sum_card_fiberwise_eq_card_filter
    (univ.filter (fun t : τ => lit t = false)) S label
  have he (i : ι) :
      ((univ.filter (fun t : τ => lit t = false)).filter (fun t => label t = i)) =
        Qan label lit i := by
    ext t
    simp [Qan, Qag, and_comm]
  simp only [he] at hf
  rw [hf]
  congr 1
  ext t
  simp [and_comm]
variable {n J : ℕ}
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
lemma Qdi (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ S, θ (label t)) = ∏ i, θ i ^ (S.filter (fun t => label t = i)).card := by
  rw [← prod_fiberwise' S label θ]
  simp only [prod_const]
omit [Fintype ι] in
lemma QcX (S : Finset τ) (label : τ → ι) (i : ι) :
    i ∈ S.image label ↔ 0 < (S.filter (fun t => label t = i)).card := by
  rw [card_pos, filter_nonempty_iff]
  exact mem_image
lemma Qbq (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ i ∈ S.image label, θ i) =
      ∏ i, θ i ^ (if (S.filter (fun t => label t = i)).card = 0 then 0 else 1) := by
  have he : (∏ i ∈ S.image label, θ i) =
      ∏ i, if i ∈ S.image label then θ i else 1 := by
    rw [← prod_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
  rw [he]
  apply prod_congr rfl
  intro i _
  have hi := QcX S label i
  by_cases hc : (S.filter (fun t => label t = i)).card = 0
  · have hn : i ∉ S.image label := by simpa [hc] using hi
    simp [hc, hn]
  · have hm : i ∈ S.image label := hi.mpr (Nat.pos_of_ne_zero hc)
    simp [hc, hm]
lemma Qco (L U : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ U, θ (label t)) * (∏ i ∈ L.image label, θ i) =
      ∏ i, θ i ^ QaN
        (L.filter (fun t => label t = i)).card (U.filter (fun t => label t = i)).card := by
  rw [Qdi, Qbq, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add]
  rfl
omit [Fintype ι] [DecidableEq ι] in
lemma QbE (U : Finset τ) (label : τ → ι) (θ : ι → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) :
    |(-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t)| = ∏ t ∈ U, θ (label t) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_nonneg (prod_nonneg (fun t _ => hθ (label t)))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def QaO (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ Qaj label ∧ lit t = true)
def QaB (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ Qaj label ∧ lit t = false)
lemma Qc0 (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (QaO label lit).filter (fun t => label t = i) =
      if i ∈ Qaj label then litOccurrences label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ Qaj label <;>
    simp [QaO, litOccurrences, Qag, ht, hi]
lemma Qc2 (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (QaB label lit).filter (fun t => label t = i) =
      if i ∈ Qaj label then Qan label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ Qaj label <;>
    simp [QaB, Qan, Qag, ht, hi]
lemma QdE (label : τ → ι) (i : ι)
    (hi : i ∈ singletonLabels label) : i ∉ Qaj label := by
  have hc := (mem_filter.mp hi).2
  simp only [Qaj, mem_filter, mem_univ, true_and, hc]
  omega
lemma Qc1 (label : τ → ι) (lit : τ → Bool) :
    (QaB label lit).card =
      ∑ i : Qaj label, (Qan label lit i.val).card := by
  rw [QaB, Qd0]
  exact (sum_coe_sort _ _).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
noncomputable def Qas (p : ι → ℕ) (S : Finset ι)
    (L U : Finset τ) (label : τ → ι) : ℝ :=
  (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
    (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹)
theorem QdU (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (L U : Finset τ) (label : τ → ι) (target : τ → Fin B)
    (a base : ι → Fin B) (R : ℝ) (G : (ι → Fin B) → ℝ)
    (hR : 0 ≤ R) (hL : LitConsistent L label target)
    (hSL : Disjoint S (L.image label))
    (ha : ∀ i ∈ S, (a i).val < p i)
    (htarget : ∀ t ∈ L, (target t).val < p (label t)) :
    |(FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun x => (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) *
        ((∏ t ∈ L, if x (label t) = target t then (1 : ℝ) else 0) *
          ((∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹)) * G x)))| ≤
      R * Qas p S L U label *
        (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
          (fun x => |Qal S a
            (fun x => G (Qai (L.image label)
              (litForcedTarget L label target base) x)) x|) := by
  let μ := fun i => Qaf B (p i) (hp i) (hpB i)
  have hs : ∀ x : ι → Fin B,
      (∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (μ i).weight (a i))) =
        ∏ i ∈ S, ((if x i = a i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹) := by
    intro x
    apply prod_congr rfl
    intro i hi
    rw [QaP B (p i) (hp i) (hpB i) (a i) (ha i hi)]
  have hsp : (∏ i ∈ S, (μ i).weight (a i)) = ∏ i ∈ S, (p i : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro i hi
    exact QaP B (p i) (hp i) (hpB i) (a i) (ha i hi)
  have hlp : (∏ i ∈ L.image label, (μ i).weight (litForcedTarget L label target base i)) =
      ∏ i ∈ L.image label, (p i : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    rw [Qa3 L label target base hL t ht]
    exact QaP B (p (label t)) (hp _) (hpB _) _ (htarget t ht)
  have hc : |R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)| =
      R * ∏ t ∈ U, (p (label t) : ℝ)⁻¹ := by
    rw [abs_mul, abs_of_nonneg hR,
      QbE U label (fun i => (p i : ℝ)⁻¹)
        (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hb := Qcm μ S L label target a base
    (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) G hL hSL
  simp only [hs, hc, hsp, hlp] at hb
  simpa only [Qas, mul_assoc] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ A : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def singletonSlots (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ singletonLabels label)
def Qab (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ Qaj label)
lemma Qa7 (label : τ → ι) (i : singletonLabels label) :
    ∃ t, label t = i.val := by
  have hc := (mem_filter.mp i.property).2
  have hn : (Qag label i.val).Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hn
  exact ⟨t, (mem_filter.mp ht).2⟩
noncomputable def Qaz (label : τ → ι) (i : singletonLabels label) : τ :=
  Classical.choose (Qa7 label i)
lemma QaV (label : τ → ι) (i : singletonLabels label) :
    label (Qaz label i) = i.val :=
  Classical.choose_spec (Qa7 label i)
lemma Qa8 (label : τ → ι) (i : singletonLabels label)
    (t : τ) (ht : label t = i.val) : t = Qaz label i := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp i.property).2
  have htmem : t ∈ Qag label i.val := mem_filter.mpr ⟨mem_univ _, ht⟩
  have hrmem : Qaz label i ∈ Qag label i.val :=
    mem_filter.mpr ⟨mem_univ _, QaV label i⟩
  rw [ha, mem_singleton] at htmem hrmem
  exact htmem.trans hrmem.symm
noncomputable def singletonTarget (label : τ → ι) (target : τ → A) (base : ι → A) : ι → A :=
  fun i => if hi : i ∈ singletonLabels label
    then target (Qaz label ⟨i, hi⟩) else base i
lemma QdC (label : τ → ι) (f : τ → ℝ) :
    (∏ t ∈ singletonSlots label, f t) =
      ∏ i : singletonLabels label, f (Qaz label i) := by
  apply prod_bij (fun t ht => (⟨label t, (mem_filter.mp ht).2⟩ : singletonLabels label))
  · intro t ht
    exact mem_univ _
  · intro t ht u hu he
    have htu : label t = label u := congrArg Subtype.val he
    exact (Qa8 label ⟨label t, (mem_filter.mp ht).2⟩ t rfl).trans
      (Qa8 label ⟨label t, (mem_filter.mp ht).2⟩ u htu.symm).symm
  · intro i _
    refine ⟨Qaz label i, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (QaV label i).symm ▸ i.property⟩
    · exact Subtype.ext (QaV label i)
  · intro t ht
    rw [← Qa8 label ⟨label t, (mem_filter.mp ht).2⟩ t rfl]
lemma Qb0 [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ) :
    (∏ t ∈ singletonSlots label,
      ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      ∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i) := by
  rw [QdC]
  rw [← Finset.prod_coe_sort (s := singletonLabels label) (f := fun i : ι =>
    ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i))]
  apply prod_congr rfl
  intro i _
  simp only [QaV, singletonTarget, dif_pos i.property]
lemma Qb3 [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ) :
    (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) =
      (∏ t ∈ Qab label,
        ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) *
      ∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i) := by
  rw [← Qb0 label target base x θ]
  have he : singletonSlots label = univ.filter (fun t => t ∉ Qab label) := by
    ext t
    have hp : 0 < (Qag label (label t)).card :=
      card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    simp only [singletonSlots, Qab, singletonLabels, Qaj,
      mem_filter, mem_univ, true_and]
    omega
  rw [he]
  have hcomp : univ.filter (fun t => t ∉ Qab label) =
      (Qab label)ᶜ := by ext t; simp
  rw [hcomp]
  exact (prod_mul_prod_compl (Qab label) (fun t : τ =>
    ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t)))).symm
lemma Qb1 [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (θ : ι → ℝ)
    (R : ℝ) (G : (ι → A) → ℝ) :
    R * (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) * G x =
      ∑ U ∈ (Qab label).powerset,
        (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t))) *
          ((∏ t ∈ Qab label \ U,
            if x (label t) = target t then (1 : ℝ) else 0) *
            ((∏ i ∈ singletonLabels label,
              ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i)) * G x)) := by
  rw [Qb3 label target base x θ,
    QbZ (Qab label) label target θ x]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro U _
  ring
theorem Qb2 [Fintype A] [DecidableEq A]
    (μ : FiniteLaw (ι → A)) (label : τ → ι) (target : τ → A)
    (base : ι → A) (θ : ι → ℝ) (R : ℝ) (G : (ι → A) → ℝ) :
    μ.average (fun x => R *
      (∏ t, ((if x (label t) = target t then (1 : ℝ) else 0) - θ (label t))) * G x) =
      ∑ U ∈ (Qab label).powerset, μ.average (fun x =>
        (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, θ (label t))) *
          ((∏ t ∈ Qab label \ U,
            if x (label t) = target t then (1 : ℝ) else 0) *
            ((∏ i ∈ singletonLabels label,
              ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - θ i)) * G x))) := by
  simp_rw [Qb1 label target base _ θ R G]
  simp only [FiniteLaw.average, mul_sum]
  rw [sum_comm]
lemma QdD (label : τ → ι) (U : Finset τ) :
    Disjoint (singletonLabels label) ((Qab label \ U).image label) := by
  apply disjoint_left.mpr
  intro i hi hiL
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hiL
  exact QdE label _ hi ((mem_filter.mp (mem_sdiff.mp ht).1).2)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma Qby (B : ℕ) (p : ι → ℕ) (label : τ → ι)
    (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t)) (i : ι)
    (hi : i ∈ singletonLabels label) :
    (singletonTarget label target base i).val < p i := by
  simp only [singletonTarget, dif_pos hi]
  simpa only [QaV] using
    htarget (Qaz label ⟨i, hi⟩)
lemma QdY (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t)) (U : Finset τ)
    (R : ℝ) (G : (ι → Fin B) → ℝ)
    (hL : ¬LitConsistent (Qab label \ U) label target) :
    (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun x => (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) *
        ((∏ t ∈ Qab label \ U,
          if x (label t) = target t then (1 : ℝ) else 0) *
          ((∏ i ∈ singletonLabels label,
            ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) -
              (p i : ℝ)⁻¹)) * G x))) = 0 := by
  have hprod (x : ι → Fin B) :
      (∏ i ∈ singletonLabels label,
        ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) -
          (Qaf B (p i) (hp i) (hpB i)).weight
            (singletonTarget label target base i))) =
        ∏ i ∈ singletonLabels label,
          ((if x i = singletonTarget label target base i then (1 : ℝ) else 0) - (p i : ℝ)⁻¹) := by
    apply prod_congr rfl
    intro i hi
    rw [QaP B (p i) (hp i) (hpB i) _
      (Qby B p label target base htarget i hi)]
  have hz := Qcn
    (fun i => Qaf B (p i) (hp i) (hpB i)) (singletonLabels label)
    (Qab label \ U) label target (singletonTarget label target base)
    (R * ((-1 : ℝ) ^ U.card * ∏ t ∈ U, (p (label t) : ℝ)⁻¹)) G hL
  simpa only [hprod] using hz
theorem QdT (B : ℕ) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R : ℝ) (hR : 0 ≤ R) (G : (ι → Fin B) → ℝ) :
    |(FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun x => R * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (Qab label).powerset,
        if LitConsistent (Qab label \ U) label target then
          R * Qas p (singletonLabels label) (Qab label \ U) U label *
            (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
              (fun x => |Qal (singletonLabels label)
                (singletonTarget label target base)
                (fun x => G (Qai ((Qab label \ U).image label)
                  (litForcedTarget (Qab label \ U) label target base) x)) x|)
        else 0 := by
  rw [Qb2 _ label target base (fun i => (p i : ℝ)⁻¹) R G]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro U _
  by_cases hL : LitConsistent (Qab label \ U) label target
  · rw [if_pos hL]
    exact QdU B p hp hpB (singletonLabels label)
      (Qab label \ U) U label target (singletonTarget label target base) base
      R G hR hL (QdD label U)
      (Qby B p label target base htarget)
      (fun t _ => htarget t)
  · rw [if_neg hL,
      QdY B p hp hpB label target base htarget U R G hL, abs_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma Qbl (S : Finset ι) (θ : ι → ℝ) (e : ι → ℕ) :
    (∏ i ∈ S, θ i ^ e i) = ∏ i, θ i ^ (if i ∈ S then e i else 0) := by
  calc
    _ = ∏ i, if i ∈ S then θ i ^ e i else 1 := by
      rw [← prod_filter]
      simp
    _ = _ := by
      apply prod_congr rfl
      intro i _
      split_ifs <;> simp
theorem Qc9 (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) :
    (∏ t ∈ QaB label lit, (p (label t))⁻¹) *
      (∏ i ∈ (QaO label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) =
        (∏ i ∈ univ.image label, (p i)⁻¹) *
          ∏ i ∈ Qaj label, (p i)⁻¹ ^
            Qat (litOccurrences label lit i).card
              (Qan label lit i).card := by
  rw [Qco (QaO label lit)
    (QaB label lit) label (fun i => (p i)⁻¹)]
  have hs : (∏ i ∈ singletonLabels label, (p i)⁻¹) =
      ∏ i, (p i)⁻¹ ^ (if i ∈ singletonLabels label then 1 else 0) := by
    simpa only [pow_one] using
      Qbl (singletonLabels label) (fun i => (p i)⁻¹) (fun _ => 1)
  rw [hs, Qbq univ label (fun i => (p i)⁻¹),
    Qbl (Qaj label) (fun i => (p i)⁻¹)
      (fun i => Qat (litOccurrences label lit i).card
        (Qan label lit i).card), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_add]
  congr 1
  rw [Qc0, Qc2]
  by_cases hn : i ∈ Qaj label
  · have hc := (mem_filter.mp hn).2
    have hm := lit_unlit_count label lit i
    have hp := QcS (litOccurrences label lit i).card
      (Qan label lit i).card (by omega)
    have hns : i ∉ singletonLabels label := by
      simp only [singletonLabels, mem_filter, mem_univ, true_and]
      omega
    simp only [if_pos hn, if_neg hns, add_zero,
      Qat]
    have hz : (univ.filter (fun t => label t = i)).card ≠ 0 := by
      change (Qag label i).card ≠ 0
      omega
    simp only [if_neg hz]
    omega
  · have hc : (Qag label i).card < 2 := by
      simpa only [Qaj, mem_filter, mem_univ, true_and, not_le] using hn
    simp only [if_neg hn, card_empty, QaN, ↓reduceIte,
      add_zero, zero_add]
    by_cases hzero : (Qag label i).card = 0
    · have hns : i ∉ singletonLabels label := by
        simp [singletonLabels, hzero]
      simp only [if_neg hns]
      change 0 = if (Qag label i).card = 0 then 0 else 1
      rw [if_pos hzero]
    · have hone : (Qag label i).card = 1 := by omega
      have hss : i ∈ singletonLabels label := by simp [singletonLabels, hone]
      simp only [if_pos hss]
      change 1 = if (Qag label i).card = 0 then 0 else 1
      rw [if_neg hzero]
noncomputable def designationLit (U : Finset τ) (t : τ) : Bool := decide (t ∉ U)
lemma Qbj (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ Qab label) :
    QaB label (designationLit U) = U := by
  ext t
  simp only [QaB, mem_filter, mem_univ, true_and, designationLit,
    decide_eq_false_iff_not, not_not]
  constructor
  · exact And.right
  · intro ht
    exact ⟨(mem_filter.mp (hU ht)).2, ht⟩
lemma Qcp (label : τ → ι) (U : Finset τ) :
    QaO label (designationLit U) = Qab label \ U := by
  ext t
  simp [QaO, Qab, designationLit, and_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QbU {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {f g : A → ℝ} (h : ∀ x, μ.weight x ≠ 0 → f x = g x) :
    μ.average f = μ.average g := by
  apply sum_congr rfl
  intro x _
  by_cases hx : μ.weight x = 0
  · simp [hx]
  · rw [h x hx]
noncomputable def forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) : Fin B :=
  letI : NeZero p := ⟨hp.ne'⟩
  ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩
lemma QcI (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) :
    (forcedResidue B p hp hpB offset).val < p := by
  let : NeZero p := ⟨hp.ne'⟩
  exact ZMod.val_lt _
lemma Qcu (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (offset : ℤ) (z : Fin B) (hz : z.val < p) :
    (p : ℤ) ∣ (z.val : ℤ) + offset ↔ z = forcedResidue B p hp hpB offset := by
  let : NeZero p := ⟨hp.ne'⟩
  have he : (p : ℤ) ∣ (z.val : ℤ) + offset ↔
      (z.val : ZMod p) = -(offset : ZMod p) :=
    Qdp (z.val : ZMod p) (z.val : ℤ) offset (by simp)
  rw [he]
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt hz, forcedResidue] using hv
  · intro h
    subst z
    exact ZMod.natCast_zmod_val _
theorem QdV {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R : ℝ) (G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun z => R * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  apply FiniteLaw.QbU
  intro z hz
  have hs := (QdQ B p hp hpB z).mp hz
  have he (t : τ) := Qcu B (p (label t)) (hp _) (hpB _)
    (offset t) (z (label t)) (hs (label t))
  simp only [he]
abbrev Qbz {J : ℕ} (P : Fin J → Finset ℕ) := Σ j, P j
def tupleSlotLabel {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (t : Fin R × Fin J) : Qbz P :=
  ⟨t.2, w t.2 t.1⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdH {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (j : Fin J) (p : P j) :
    (Qag (tupleSlotLabel w) ⟨j, p⟩).card = (Qag (w j) p).card := by
  have he : Qag (tupleSlotLabel w) ⟨j, p⟩ =
      (Qag (w j) p).image (fun i => (i, j)) := by
    ext t
    rcases t with ⟨i, l⟩
    by_cases hl : l = j
    · subst l
      simp [Qag, tupleSlotLabel]
    · have hn : tupleSlotLabel w (i, l) ≠ ⟨j, p⟩ := by
        intro h
        exact hl (congrArg Sigma.fst h)
      simp [Qag, hn, Ne.symm hl]
  rw [he, card_image_of_injective]
  exact fun a b h => congrArg Prod.fst h
lemma QdI {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) :
    (singletonLabels (tupleSlotLabel w)).card = QaD w := by
  simp only [singletonLabels, card_filter, Fintype.sum_sigma,
    QdH, QaD]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def perfectRows {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) : Finset (Fin R) :=
  ((singletonSlots label ∪ U).image Prod.fst)ᶜ
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qao {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).padding.primeFactors →
    ((x i).val : ZMod (p i)) = -((Qah h (main.take k.val) : ℤ) : ZMod (p i))
theorem QcV {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : Qao p h B main x) : Qaq p S h B main x := by
  intro i hi k hk
  rw [Nat.primeFactors_mul (hpad _ (List.get_mem main k))
    (htuple _ (List.get_mem main k)), mem_union] at hk
  rcases hk with hk | hk
  · exact hx k i hk
  · exact (hi (hcover k i hk)).elim
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def ColumnLowRank {α : Type*} [Fintype α] [DecidableEq α]
    (w : QaC α) (hn : 0 < w.length) (h : ℕ)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length) (r : ℕ) : Prop :=
  ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
    ¬LinearIndependent ℝ (pairFamily (QcQ
      (fun i : perfect.erase cut => w.label i.val.val)
      (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qce {J R : ℕ} {P : Fin J → Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun a : Qaa J R P × (Fin R → ℕ) =>
      columnTupleWord a.1 forward a.2) := by
  intro a b hab
  have hsteps := List.ofFn_injective hab
  apply Prod.ext
  · funext j i
    have htuple := congrArg SignedStep.tuple (congrFun hsteps i)
    have hvalues := Qdd hprime hdisjoint htuple
    exact congrFun hvalues j
  · funext i
    exact congrArg SignedStep.padding (congrFun hsteps i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QdW {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (htarget : ∀ t, (target t).val < p (label t))
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x)
    (hRdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → R x = R y) :
    |(FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun x => R x * (∏ t,
        ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x)| ≤
      ∑ U ∈ (Qab label).powerset,
        if LitConsistent (Qab label \ U) label target then
          Qas p (singletonLabels label) (Qab label \ U) U label *
            (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
              (fun x => R x * |Qal (singletonLabels label)
                (singletonTarget label target base)
                (fun y => G (Qai ((Qab label \ U).image label)
                  (litForcedTarget (Qab label \ U) label target base) y)) x|)
        else 0 := by
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := Qa7 label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hforce (U : Finset τ) (x : ι → Fin B) :
      R (Qai ((Qab label \ U).image label)
        (litForcedTarget (Qab label \ U) label target base) x) = R x := by
    apply hRdep
    intro i hi
    have hiT : i ∉ (Qab label \ U).image label := by
      intro hit
      obtain ⟨t, _, ht⟩ := mem_image.mp hit
      exact hi (mem_image.mpr ⟨t, mem_univ _, ht⟩)
    simp only [Qbm, hiT, ite_false]
  have hdelta (U : Finset τ) (x : ι → Fin B) :
      Qal (singletonLabels label) (singletonTarget label target base)
        (fun y => R (Qai ((Qab label \ U).image label)
          (litForcedTarget (Qab label \ U) label target base) y) *
          G (Qai ((Qab label \ U).image label)
            (litForcedTarget (Qab label \ U) label target base) y)) x =
      R x * Qal (singletonLabels label) (singletonTarget label target base)
        (fun y => G (Qai ((Qab label \ U).image label)
          (litForcedTarget (Qab label \ U) label target base) y)) x := by
    simp_rw [hforce]
    exact Qdv _ _ hS _ x R _ hRdep
  have he : (fun x => R x * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G x) =
      (fun x => (1 : ℝ) * (∏ t,
      ((if x (label t) = target t then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R x * G x)) := by
    funext x
    ring
  rw [he]
  apply (QdT B p hp hpB label target base htarget
    1 (by norm_num) (fun x => R x * G x)).trans_eq
  apply sum_congr rfl
  intro U _
  split_ifs
  · simp only [one_mul, hdelta, abs_mul, abs_of_nonneg (hR _)]
  · rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QdX {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : τ → ι) (offset : τ → ℤ) (R G : (ι → Fin B) → ℝ) :
    (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
          (p (label t) : ℝ)⁻¹)) * G z) =
    (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
      (fun z => R z * (∏ t,
        ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
          then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) := by
  have he := QdV B p hp hpB label offset 1 (fun z => R z * G z)
  have hl : (fun z : ι → Fin B => R z * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if (p (label t) : ℤ) ∣ (z (label t)).val + offset t then (1 : ℝ) else 0) -
        (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  have hr : (fun z : ι → Fin B => R z * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * G z) =
      (fun z => (1 : ℝ) * (∏ t,
      ((if z (label t) = forcedResidue B (p (label t)) (hp _) (hpB _) (offset t)
        then (1 : ℝ) else 0) - (p (label t) : ℝ)⁻¹)) * (R z * G z)) := by
    funext z
    ring
  rw [hl, hr]
  exact he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qbk {τ : Type*} (d₁ d₂ : DecidableEq τ) (S U : Finset τ) :
    @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₁) S U =
      @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₂) S U := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl
theorem QcL {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) (hU : U ⊆ Qab label)
    (p : ι → ℕ) (H : ℝ) (hH : 0 < H)
    (hp : ∀ i ∈ Qaj label, H ≤ p i) :
    Qas p (singletonLabels label) (Qab label \ U) U label ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^
        (∑ i ∈ Qaj label,
          Qat (litOccurrences label (designationLit U) i).card
            (Qan label (designationLit U) i).card) := by
  have he : Qas p (singletonLabels label) (Qab label \ U) U label =
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
        ∏ i ∈ Qaj label, (p i : ℝ)⁻¹ ^
          Qat (litOccurrences label (designationLit U) i).card
            (Qan label (designationLit U) i).card := by
    simpa only [Qbj label U hU, Qcp, Qas] using
      Qc9 label (designationLit U) (fun i => (p i : ℝ))
  rw [he, ← prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i hi
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hH (hp i hi)) _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qb9 {J : ℕ} {P : Fin J → Finset ℕ}
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun c : (j : Fin J) × P j => c.2.val) := by
  rintro ⟨j, p⟩ ⟨l, q⟩ hpq
  change p.val = q.val at hpq
  have hjl : j = l := by
    by_contra hne
    exact disjoint_left.mp (hdisjoint j l (Ne.symm hne)) p.property (hpq.symm ▸ q.property)
  subst l
  exact congrArg (Sigma.mk j) (Subtype.ext hpq)
lemma QdJ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (t u : Fin R × Fin J) :
    label t = label u ↔ tupleSlotLabel w t = tupleSlotLabel w u := by
  rw [← hinj.eq_iff, ← (Qb9 hdisjoint).eq_iff]
  change p (label t) = p (label u) ↔ (w t.2 t.1).val = (w u.2 u.1).val
  rw [show p (label t) = (w t.2 t.1).val from hlabel t.1 t.2,
    show p (label u) = (w u.2 u.1).val from hlabel u.1 u.2]
lemma QdK {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    singletonSlots label = singletonSlots (tupleSlotLabel w) := by
  have he (t : Fin R × Fin J) : Qag label (label t) =
      Qag (tupleSlotLabel w) (tupleSlotLabel w t) := by
    ext u
    simp only [Qag, mem_filter, mem_univ, true_and]
    exact QdJ w hdisjoint p hinj label hlabel u t
  ext t
  simp only [singletonSlots, singletonLabels, mem_filter, mem_univ, true_and, he]
lemma QdL {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    (singletonLabels label).card = QaD w := by
  calc
    _ = (singletonSlots label).card := (Qbw label).symm
    _ = (singletonSlots (tupleSlotLabel w)).card :=
      congrArg Finset.card (QdK w hdisjoint p hinj label hlabel)
    _ = _ := (Qbw (tupleSlotLabel w)).trans (QdI w)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaW {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (t : Fin R × Fin J) : Fin B :=
  forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
    (Qah h (word.take t.1.val))
noncomputable def Qbs {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin R × Fin J))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  Qal (singletonLabels label)
    (singletonTarget label (QaW data hB word label) base)
    (fun y => QaS data s B D word
      (Qai ((Qab label \ U).image label)
        (litForcedTarget (Qab label \ U) label
          (QaW data hB word label) base) y)) x
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qau {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) : ℝ :=
  (data.residueLaw B hB).average (fun x => weight x * (∏ t,
    ((if ((label t).val : ℤ) ∣ (x (label t)).val + Qah h (word.take t.1.val)
      then (1 : ℝ) else 0) - ((label t).val : ℝ)⁻¹)) *
        QaS data s B D word x)
noncomputable def Qak {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
  if LitConsistent (Qab label \ U) label (QaW data hB word label) then
    Qas (fun p : ↥(data.P ∪ data.Q) => p.val)
      (singletonLabels label) (Qab label \ U) U label *
        (data.residueLaw B hB).average
          (fun x => weight x * |Qbs data hB s D word label base U x|)
  else 0
lemma Qdj {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (U : Finset (Fin R × Fin J)) :
    0 ≤ Qak data hB s D word label base weight U := by
  unfold Qak
  split_ifs
  · apply mul_nonneg
    · unfold Qas
      positivity
    · exact (data.residueLaw B hB).average_nonneg (fun x => mul_nonneg (hw x) (abs_nonneg _))
  · exact le_rfl
theorem Qdk {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (hdep : ∀ x y, (∀ i, i ∉ univ.image label → x i = y i) → weight x = weight y) :
    |Qau data hB s D word label weight| ≤
      ∑ U ∈ (Qab label).powerset,
        Qak data hB s D word label base weight U := by
  have hb := QdW B
    (fun p : ↥(data.P ∪ data.Q) => p.val) (fun p => (data.prime p).pos)
    (fun p => hB _ p.property) label (QaW data hB word label) base
    (fun t => QcI B (label t).val (data.prime _).pos
      (hB _ (label t).property) (Qah h (word.take t.1.val)))
    weight (QaS data s B D word) hw hdep
  unfold Qau
  change |(FiniteLaw.independent _).average _| ≤ _
  rw [QdX B
    (fun p : ↥(data.P ∪ data.Q) => p.val) (fun p => (data.prime p).pos)
    (fun p => hB _ p.property) label
    (fun t => Qah h (word.take t.1.val)) weight
    (QaS data s B D word)]
  apply hb.trans_eq
  apply sum_congr rfl
  intro U _
  unfold Qak Qbs
  simp only [Qbk (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J))]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qae.supplied_word_support_subset {h J M : ℕ}
    (data : Qae h J M) (word : List SignedStep)
    (hpairs : ∀ a ∈ word, (a.tuple, a.padding) ∈ data.pairs) :
    Qad word ⊆ data.P ∪ data.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hpair := hpairs a (List.mem_toFinset.mp ha)
  rw [Nat.primeFactors_mul (data.padding_squarefree _ hpair).ne_zero
    (data.tuple_squarefree _ hpair).ne_zero, mem_union] at hpa
  rcases hpa with hp | hp
  · exact mem_union_right _ (data.padding_pool _ hpair hp)
  · exact mem_union_left _ (data.tuple_pool _ hpair hp)
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem Qcw (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (E : ℕ) (H : ℝ),
      L ^ (1 / 50 : ℝ) ≤ 2 * E → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      Real.exp (C * L * (Real.log L) ^ 2) * (H⁻¹) ^ E ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  have hgap := (tendsto_rpow_atTop (show 0 < (1 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop 1, Qcv C hC, hgap]
    with L hL hcost hgap
  intro E H hE hH
  have hLp : 0 < L := by linarith
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hinv : H⁻¹ ≤ Real.exp (-L ^ (199 / 200 : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hH
  have hextra := mul_le_mul_of_nonneg_right hE
    (Real.rpow_nonneg hLp.le (199 / 200 : ℝ))
  have heq : L ^ (1 / 50 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [heq] at hextra
  have hgap' := mul_le_mul_of_nonneg_left hgap
    (Real.rpow_nonneg hLp.le (101 / 100 : ℝ))
  have heq' : L ^ (101 / 100 : ℝ) * L ^ (1 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [heq'] at hgap'
  calc
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (-L ^ (199 / 200 : ℝ))) ^ E :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hHp.le) hinv E)
        (Real.exp_pos _).le
    _ = Real.exp (C * L * (Real.log L) ^ 2 - (E : ℝ) * L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.rpow_nonneg hLp.le (203 / 200 : ℝ)]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qcq {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (label : τ → ι) (U : Finset τ) (hU : U ⊆ Qab label) :
    U.card ≤ 2 * ∑ i ∈ Qaj label,
      Qat (litOccurrences label (designationLit U) i).card
        (Qan label (designationLit U) i).card := by
  have h := QbS label (designationLit U)
  rw [← Qc1, Qbj label U hU] at h
  rw [← sum_coe_sort]
  exact h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qcr {I τ : Type*} [DecidableEq I] [Fintype τ]
    (F : Finset I) (allowed : I → Finset (Finset τ)) (weight : I → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    (∑ a ∈ F.sigma allowed, weight a.1) ≤
      (2 : ℝ) ^ Fintype.card τ * ∑ i ∈ F, weight i := by
  rw [sum_sigma]
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hc : (allowed i).card ≤ 2 ^ Fintype.card τ := by
    exact (card_le_card (subset_univ _)).trans_eq (by simp)
  simp only [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw i)
theorem Qcx (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Type) [DecidableEq I] (F : Finset I)
      (E : I → ℕ) (H : ℝ) (weight : I → ℝ),
      (∀ i ∈ F, 0 ≤ weight i) →
      (∑ i ∈ F, weight i) ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      (∀ i ∈ F, L ^ (1 / 50 : ℝ) ≤ 2 * E i) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ i ∈ F, weight i * (H⁻¹) ^ E i) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [Qcw C hC] with L hdecay
  intro I _ F E H weight hw hmass hE hH
  let scale := Real.exp (C * L * (Real.log L) ^ 2)
  let target := Real.exp (-L ^ (101 / 100 : ℝ))
  have hs : 0 < scale := Real.exp_pos _
  have hi (i) (hmem : i ∈ F) : (H⁻¹) ^ E i ≤ target / scale := by
    apply (le_div_iff₀ hs).mpr
    simpa only [mul_comm] using hdecay (E i) H (hE i hmem) hH
  calc
    _ ≤ ∑ i ∈ F, weight i * (target / scale) :=
      sum_le_sum (fun i hmem => mul_le_mul_of_nonneg_left (hi i hmem) (hw i hmem))
    _ = (∑ i ∈ F, weight i) * (target / scale) := (sum_mul _ _ _).symm
    _ ≤ scale * (target / scale) := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := mul_div_cancel₀ _ hs.ne'
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qcl (R T S : ℕ) (P Q : Finset ℕ)
    (F : Finset (Fin R → SignedStep)) (L C Cexternal Csingle external : ℝ)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hRscale : (R : ℝ) ≤ 2 * L)
    (hC : 0 ≤ C) (hCe : 0 ≤ Cexternal)
    (hS : (S : ℝ) ≤ Csingle * L * Real.log L)
    (hext : external ≤ Real.exp (Cexternal * L))
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hP : Qac P ≤ L ^ (2 : ℕ)) (hQ : Qac Q ≤ L ^ (2 : ℕ))
    (hactual : ∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ w ∈ F, ∀ i, Squarefree (w i).tuple)
    (hq : ∀ w ∈ F, ∀ i, Squarefree (w i).padding)
    (htP : ∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hqQ : ∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors)
    (hpad : ∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    (∑ w ∈ F, Qar R S (fun i => (w i).padding) L external *
      ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹) ≤
      Real.exp ((Cexternal + Csingle + 408 + 14 * C) * L * (Real.log L) ^ 2) := by
  let W := Real.exp ((Cexternal + Csingle + 402) * L * (Real.log L) ^ 2)
  have hW : 0 ≤ W := (Real.exp_pos _).le
  have hweight (w) (hw : w ∈ F) :
      Qar R S (fun i => (w i).padding) L external ≤ W :=
    Qcj R S (fun i => (w i).padding) L external Cexternal Csingle
      hL hlog hRscale hS hCe hext (hpad w hw)
  have hm := Qc8 R T P Q F (fun _ => 1) 1 (L ^ (2 : ℕ))
    (by norm_num) (one_le_pow₀ hL) hP hQ (fun _ _ => le_rfl)
    hactual ht hq htP hqQ hd
  simp only [one_mul] at hm
  have hc := Qck R T 2 L C (L ^ (2 : ℕ)) hR
    (lt_of_lt_of_le zero_lt_one hL) hlog hslots hT hRpoly (one_le_pow₀ hL) le_rfl
  have hc' : (∑ w ∈ F, ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹) ≤
      Real.exp ((6 + 14 * C) * L * (Real.log L) ^ 2) := by
    apply (hm.trans hc).trans
    apply Real.exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_right hRscale
      (show 0 ≤ (3 + 7 * C) * (Real.log L) ^ 2 by positivity)
    nlinarith
  calc
    _ ≤ ∑ w ∈ F, W * ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹ := by
      apply sum_le_sum
      intro w hw
      exact mul_le_mul_of_nonneg_right (hweight w hw) (by positivity)
    _ = W * ∑ w ∈ F, ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹ :=
      (mul_sum _ _ _).symm
    _ ≤ W * Real.exp ((6 + 14 * C) * L * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_left hc' hW
    _ = _ := by dsimp [W]; rw [← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
noncomputable def QaM {R J : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (F : Finset (Fin R → SignedStep))
    (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (L : ℝ) :
    Finset (Σ _w : Fin R → SignedStep, Finset (Fin R × Fin J)) :=
  F.sigma (fun w => (Qab (label w)).powerset.filter
    (fun U => L ^ (1 / 50 : ℝ) < (U.card : ℝ)))
noncomputable def QaE {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) : ℕ :=
  ∑ a ∈ Qaj label,
    Qat (litOccurrences label (designationLit U) a).card
      (Qan label (designationLit U) a).card
lemma QdP {τ ι : Type*} [Fintype τ] [Fintype ι] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) (hU : U ⊆ Qab label) :
    U.card ≤ 2 * QaE label U :=
  Qcq label U hU
theorem Qcy (C Cexternal Csingle : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Cexternal) (hCs : 0 ≤ Csingle) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J T S : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P Q : Finset ℕ)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (external H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Csingle * L * Real.log L →
      0 ≤ external → external ≤ Real.exp (Cexternal * L) →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      Qac P ≤ L ^ (2 : ℕ) → Qac Q ≤ L ^ (2 : ℕ) →
      (∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).tuple) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).padding) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P) →
      (∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q) →
      (∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) →
      (∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∑ a ∈ QaM F label L,
        (Qar R S (fun i => (a.1 i).padding) L external *
          ∏ p ∈ Qad (List.ofFn a.1), (p : ℝ)⁻¹) *
            (H⁻¹) ^ QaE (label a.1) a.2) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  let K := Cexternal + Csingle + 408 + 14 * C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Qcx K hK] with L hL hlog hdecay
  intro R J T S ι _ _ P Q F label external H hR hRscale hS hextpos hext hslots hT hRpoly
    hP hQ hactual ht hq htP hqQ hd hpad hH
  let weight (w : Fin R → SignedStep) :=
    Qar R S (fun i => (w i).padding) L external *
      ∏ p ∈ Qad (List.ofFn w), (p : ℝ)⁻¹
  have hw (w : Fin R → SignedStep) : 0 ≤ weight w := by
    exact mul_nonneg
      (Qbi R S _ L external (by linarith) hextpos) (by positivity)
  apply hdecay _ (QaM F label L) (fun a => QaE (label a.1) a.2)
    H (fun a => weight a.1) (fun a _ => hw a.1) ?_ ?_ hH
  · apply (Qcr F _ weight hw).trans
    have hbound := Qcl R T (S + R * J) P Q F L C Cexternal Csingle
      external hR hL hlog hRscale hC hCe hS hext hslots hT hRpoly hP hQ
      hactual ht hq htP hqQ hd hpad
    convert! hbound using 1
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    dsimp [weight, Qar]
    simp only [Fintype.card_prod, Fintype.card_fin, pow_add]
    ring
  · intro a ha
    have ha' := (mem_sigma.mp ha).2
    obtain ⟨hU, hlarge⟩ := mem_filter.mp ha'
    have hsub := mem_powerset.mp hU
    have he := QdP (label a.1) a.2 hsub
    have he' : (a.2.card : ℝ) ≤ 2 * QaE (label a.1) a.2 := by exact_mod_cast he
    exact hlarge.le.trans he'
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def columnNatCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (a : Qaa J R P × (Fin R → Q)) :
    Qaa J R P × (Fin R → ℕ) :=
  (a.1, fun i => (a.2 i).val)
lemma Qb8 {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ} :
    Function.Injective (columnNatCode (P := P) (Q := Q) (R := R)) := by
  intro a b hab
  dsimp only [columnNatCode] at hab
  apply Prod.ext
  · exact congrArg (@Prod.fst (Qaa J R P) (Fin R → ℕ)) hab
  · funext i
    exact Subtype.ext (congrFun
      (congrArg (@Prod.snd (Qaa J R P) (Fin R → ℕ)) hab) i)
def columnStepCode {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : Qaa J R P × (Fin R → Q)) :
    Fin R → SignedStep :=
  fun i => ⟨forward i, columnTuple a.1 i, (a.2 i).val⟩
lemma Qbh {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (a : Qaa J R P × (Fin R → Q)) :
    List.ofFn (columnStepCode forward a) =
      columnTupleWord a.1 forward (fun i => (a.2 i).val) := rfl
lemma Qcd {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    (forward : Fin R → Bool) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (columnStepCode (P := P) (Q := Q) forward) := by
  intro a b hab
  apply Qb8
  apply Qce forward hprime hdisjoint
  exact congrArg List.ofFn hab
lemma QcR {R J : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Finset (Fin R → SignedStep))
    (label : (Fin R → SignedStep) → Fin R × Fin J → ι) (L : ℝ) (hL : 0 ≤ L)
    (term : (Fin R → SignedStep) → Finset (Fin R × Fin J) → ℝ) :
    (∑ a ∈ QaM F label L, term a.1 a.2) =
      ∑ w ∈ F, ∑ U ∈ (Qab (label w)).powerset.filter
        (fun U => ⌊L ^ (1 / 50 : ℝ)⌋₊ < U.card), term w U := by
  rw [QaM, sum_sigma]
  apply sum_congr rfl
  intro w _
  apply sum_congr
  · ext U
    simp only [mem_filter, Nat.floor_lt (Real.rpow_nonneg hL _)]
  · intro U _
    rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qa1 {R T n : ℕ} {P Q : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (d : WitnessRecord n R) (e : Qap R T P Q)
    (main : List SignedStep) (p : ι → ℕ) (B h s J : ℕ)
    (supply : ℕ → ℕ → Prop) (x : ι → Fin B) : Prop :=
  e.Witnesses n d.1.1.val (fun i => (d.1.2.1 i).val) (fun i => (d.1.2.2 i).val)
      h s J supply ∧ d.Realizes e main ∧ Qaq p S h B main x ∧
    ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
      ∀ j, Qay p h
        ((e.decode.drop (d.1.2.1 j).val).take (d.1.2.2 j).val)
        (Qah h (main.take (d.2 j).val)) B y
lemma Qa1.congr {R T n : ℕ} {P Q : Finset ℕ}
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : WitnessRecord n R)
    (e : Qap R T P Q) (main : List SignedStep) (p : ι → ℕ)
    (B h s J : ℕ) (supply : ℕ → ℕ → Prop) (x z : ι → Fin B)
    (hxz : ∀ i, i ∉ S → x i = z i) :
    Qa1 S d e main p B h s J supply x ↔
      Qa1 S d e main p B h s J supply z := by
  constructor
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (Qbu p S h B main x z hxz).mp hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi)
  · rintro ⟨hw, hr, hm, y, hy, ht⟩
    refine ⟨hw, hr, (Qbu p S h B main x z hxz).mpr hm, y, ?_, ht⟩
    intro i hi
    exact (hy i hi).trans (hxz i hi).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem FiniteLaw.QbT {A : Type*} [Fintype A]
    (μ : FiniteLaw A) (f : A → ℝ) (E : A → Prop) (C : ℝ)
    (hf : ∀ x, |f x| ≤ C) (hsupport : ∀ x, f x ≠ 0 → E x) :
    μ.average (fun x => |f x|) ≤ C * μ.probability E := by
  calc
    _ ≤ μ.average (fun x => (if E x then 1 else 0) * C) := by
      apply μ.average_mono
      intro x
      by_cases hx : E x
      · simpa only [if_pos hx, one_mul] using hf x
      · have hz : f x = 0 := by by_contra hn; exact hx (hsupport x hn)
        simp only [hz, abs_zero, if_neg hx, zero_mul, le_refl]
    _ = C * μ.probability E := by rw [μ.QbV]; exact mul_comm _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma ofFn_step_get {R : ℕ} (step : Fin R → SignedStep) (k : Fin (List.ofFn step).length) :
    (List.ofFn step).get k = step ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩ := by
  change (List.ofFn step)[k.val] = _
  simp only [List.getElem_ofFn]
lemma Qc4 {h J M R : ℕ} (data : Qae h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ k : Fin (List.ofFn step).length, ∀ p : ↥(data.P ∪ data.Q),
      p.val ∈ ((List.ofFn step).get k).tuple.primeFactors → p ∈ univ.image label := by
  intro k p hp
  rw [ofFn_step_get, hlabel] at hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(_, j), mem_univ _, Subtype.ext hj⟩
lemma Qc5 {h J M R : ℕ} (data : Qae h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ data.P := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply data.tuple_pool _ (hpairs i)
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
lemma Qa4 {h J M R : ℕ} (data : Qae h J M)
    (step : Fin R → SignedStep)
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs) :
    ∀ a ∈ List.ofFn step, (a.tuple, a.padding) ∈ data.pairs := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hpairs i
lemma Qc6 {h J M R : ℕ} (data : Qae h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val)) :
    ∀ p ∈ univ.image label, p.val ∈ Qad (List.ofFn step) := by
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hp
  apply mem_biUnion.mpr
  refine ⟨step i, List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  rw [Nat.primeFactors_mul (data.padding_squarefree _ (hpairs i)).ne_zero
    (data.tuple_squarefree _ (hpairs i)).ne_zero]
  apply mem_union_right
  rw [hlabel]
  exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
lemma Qc7 {h J M R B : ℕ} (data : Qae h J M)
    (step : Fin R → SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hpairs : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hlabel : ∀ i, (step i).tuple.primeFactors = univ.image (fun j => (label (i, j)).val))
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : Qao Subtype.val h B (List.ofFn step) x) :
    Qaq Subtype.val (univ.image label) h B (List.ofFn step) x := by
  apply QcV Subtype.val _ h B (List.ofFn step) x
    (fun a ha => (data.padding_squarefree _ (Qa4 data step hpairs a ha)).ne_zero)
    (fun a ha => (data.tuple_squarefree _ (Qa4 data step hpairs a ha)).ne_zero)
    (Qc4 data step label hlabel) hx
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QdO {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep)
    (hS : ∀ i ∈ S, p i ∈ Qad main)
    (hcover : ∀ q ∈ Qad main, ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).probability
        (Qaq p S h B main) ≤
      ∏ q ∈ Qad main, (q : ℝ)⁻¹ := by
  have hrecord : Qax main (fun i : Fin 0 => i.elim0) = main := by
    simp [Qax]
  have hc : ∀ q ∈ Qad
      (Qax main (fun i : Fin 0 => i.elim0)), ∃ i, p i = q := by
    simpa only [hrecord] using hcover
  have hb := QdN 0 B h p hinj hp hpB S main
    (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) hS hc
  have he (x : ι → Fin B) :
      (Qaq p S h B main x ∧
        ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
          ∀ j : Fin 0, Qay p h j.elim0 j.elim0 B y) ↔
      Qaq p S h B main x := by
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx, x, (fun _ _ => rfl), (fun j => j.elim0)⟩
  simpa only [he, hrecord] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qd1 {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (main : List SignedStep) (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (U : Finset τ) (hU : U ⊆ Qab label) (H C : ℝ)
    (hH : 0 < H) (hC : 0 ≤ C) (hpH : ∀ i ∈ Qaj label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ Qad main)
    (hcover : ∀ q ∈ Qad main, ∃ i, p i = q)
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hretain : ∀ x, R x ≠ 0 → Qaq p (univ.image label) h B main x) :
    Qas p (singletonLabels label) (Qab label \ U) U label *
      (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
        (fun x => R x * |Qal (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (Qai ((Qab label \ U).image label)
            (litForcedTarget (Qab label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        H⁻¹ ^ (∑ i ∈ Qaj label,
          Qat (litOccurrences label (designationLit U) i).card
            (Qan label (designationLit U) i).card) *
        ∏ q ∈ Qad main, (q : ℝ)⁻¹ := by
  let μ := FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))
  let delta := Qal (singletonLabels label) (singletonTarget label target base)
    (fun y => G (Qai ((Qab label \ U).image label)
      (litForcedTarget (Qab label \ U) label target base) y))
  let E := ∑ i ∈ Qaj label,
    Qat (litOccurrences label (designationLit U) i).card
      (Qan label (designationLit U) i).card
  have hdelta (x : ι → Fin B) : |delta x| ≤ 2 ^ (singletonLabels label).card :=
    Qdu _ _ _ (fun _ => hG _) x
  have habs (x : ι → Fin B) : |R x * delta x| = R x * |delta x| := by
    rw [abs_mul, abs_of_nonneg (hR x)]
  have hav : μ.average (fun x => R x * |delta x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        μ.probability (Qaq p (univ.image label) h B main) := by
    have hf := μ.QbT (fun x => R x * delta x)
      (Qaq p (univ.image label) h B main) (C * 2 ^ (singletonLabels label).card)
      (fun x => by rw [habs]; exact mul_le_mul (hRC x) (hdelta x) (abs_nonneg _) hC)
      (fun x hx => hretain x (fun hr => hx (by rw [hr, zero_mul])))
    simpa only [habs] using hf
  have hc := QcL label U hU p H hH hpH
  have hprob := QdO B h p hinj hp hpB
    (univ.image label) main hS hcover
  calc
    _ ≤ ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^ E) *
        ((C * 2 ^ (singletonLabels label).card) *
          μ.probability (Qaq p (univ.image label) h B main)) := by
      apply mul_le_mul hc hav
      · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · positivity
    _ = ((C * 2 ^ (singletonLabels label).card) * H⁻¹ ^ E) *
        ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
          μ.probability (Qaq p (univ.image label) h B main)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprob (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem Qcz
    (C Cexternal Csingle : ℝ) (hC : 0 ≤ C) (hCe : 0 ≤ Cexternal) (hCs : 0 ≤ Csingle) :
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (R J T S B h : ℕ) (P Q : Finset ℕ)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ι)
      (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
      (target : (Fin R → SignedStep) → Fin R × Fin J → Fin B) (base : ι → Fin B)
      (weight G : (Fin R → SignedStep) → (ι → Fin B) → ℝ)
      (cap : (Fin R → SignedStep) → ℝ) (external H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Csingle * L * Real.log L →
      0 ≤ external → external ≤ Real.exp (Cexternal * L) →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      Qac P ≤ L ^ (2 : ℕ) → Qac Q ≤ L ^ (2 : ℕ) →
      (∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).tuple) →
      (∀ w ∈ F, ∀ i, Squarefree (w i).padding) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P) →
      (∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q) →
      (∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) →
      (∀ w ∈ F, ∀ i, ((w i).padding.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      Function.Injective p →
      (∀ w ∈ F, ∀ i ∈ Qaj (label w), H ≤ p i) →
      (∀ w ∈ F, ∀ i ∈ univ.image (label w), p i ∈ Qad (List.ofFn w)) →
      (∀ w ∈ F, ∀ q ∈ Qad (List.ofFn w), ∃ i, p i = q) →
      (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) →
      (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, ∀ x, |G w x| ≤ 1) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 →
        Qaq p (univ.image (label w)) h B (List.ofFn w) x) →
      (∀ w ∈ F, cap w * 2 ^ (singletonLabels (label w)).card ≤
        Qar R S (fun i => (w i).padding) L external) →
      (∑ a ∈ QaM F label L,
        if LitConsistent (Qab (label a.1) \ a.2) (label a.1) (target a.1) then
          Qas p (singletonLabels (label a.1))
            (Qab (label a.1) \ a.2) a.2 (label a.1) *
          (FiniteLaw.independent (fun i => Qaf B (p i) (hp i) (hpB i))).average
            (fun x => weight a.1 x * |Qal (singletonLabels (label a.1))
              (singletonTarget (label a.1) (target a.1) base)
              (fun y => G a.1 (Qai ((Qab (label a.1) \ a.2).image (label a.1))
                (litForcedTarget (Qab (label a.1) \ a.2) (label a.1) (target a.1) base) y)) x|)
        else 0) ≤ Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Qcy C Cexternal Csingle hC hCe hCs] with L hL hdecay
  intro ι _ _ R J T S B h P Q F label p hp hpB target base weight G cap external H
    hR hRscale hS hextpos hext hslots hT hRpoly hP hQ hactual ht hq htP hqQ hd hpad
    hH hinj hpH hseen hcover hcap hw hwcap hG hretain hcost
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  apply le_trans _ (hdecay R J T S ι P Q F label external H
    hR hRscale hS hextpos hext hslots hT hRpoly hP hQ hactual ht hq htP hqQ hd hpad hH)
  apply sum_le_sum
  intro a ha
  have haw : a.1 ∈ F := (mem_sigma.mp ha).1
  have hau : a.2 ⊆ Qab (label a.1) :=
    mem_powerset.mp (mem_filter.mp (mem_sigma.mp ha).2).1
  split_ifs
  · have hb := Qd1 B h p hinj hp hpB (List.ofFn a.1)
      (label a.1) (target a.1) base a.2 hau H (cap a.1) hHp (hcap a.1 haw)
      (hpH a.1 haw) (hseen a.1 haw) (hcover a.1 haw) (weight a.1) (G a.1)
      (hw a.1 haw) (hwcap a.1 haw) (hG a.1 haw) (hretain a.1 haw)
    rw [Qbk (fun a b => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
    apply hb.trans
    change (cap a.1 * 2 ^ (singletonLabels (label a.1)).card) *
        H⁻¹ ^ QaE (label a.1) a.2 *
        (∏ q ∈ Qad (List.ofFn a.1), (q : ℝ)⁻¹) ≤ _
    calc
      _ = (cap a.1 * 2 ^ (singletonLabels (label a.1)).card) *
          ((∏ q ∈ Qad (List.ofFn a.1), (q : ℝ)⁻¹) *
            H⁻¹ ^ QaE (label a.1) a.2) := by ring
      _ ≤ Qar R S (fun i => (a.1 i).padding) L external *
          ((∏ q ∈ Qad (List.ofFn a.1), (q : ℝ)⁻¹) *
            H⁻¹ ^ QaE (label a.1) a.2) :=
        mul_le_mul_of_nonneg_right (hcost a.1 haw) (by positivity)
      _ = _ := by ring
  · have hc := Qbi R S (fun i => (a.1 i).padding) L external
      (by linarith) hextpos
    positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QcC (C Ce Cs : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J M S B h s D : ℕ)
      (data : Qae h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (F : Finset (Fin R → SignedStep))
      (label : (Fin R → SignedStep) → Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Fin R → SignedStep) → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Fin R → SignedStep) → ℝ) (external H : ℝ),
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((R * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      0 ≤ external → external ≤ Real.exp (Ce * L) →
      Qac data.P ≤ L ^ (2 : ℕ) → Qac data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ p ∈ data.P, H ≤ p) →
      (∀ w ∈ F, ∀ i, ((w i).tuple, (w i).padding) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i, (w i).tuple.primeFactors = univ.image (fun j => (label w (i, j)).val)) →
      (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) →
      (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → Qao Subtype.val h B (List.ofFn w) x) →
      (∀ w ∈ F, cap w * 2 ^ (singletonLabels (label w)).card ≤
        Qar R S (fun i => (w i).padding) L external) →
      (∑ a ∈ QaM F label L,
        Qak data hB s D (List.ofFn a.1) (label a.1) base (weight a.1) a.2) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [Qcz C Ce Cs hC hCe hCs] with L hdecay
  intro R J M S B h s D data hB F label base weight cap external H
    hR hRL hS hJM hT hRp hexternal hext hP hQ hM hH hlo hpairs hlabel hcap hw hwcap hpadding hcost
  have hslots : ((R * (J + M) : ℕ) : ℝ) ≤ C * R * Real.log L := by
    have ht := mul_le_mul_of_nonneg_left hJM (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    push_cast at ht ⊢
    nlinarith
  have hlow : ∀ w ∈ F, ∀ p ∈ Qaj (label w), H ≤ p.val := by
    intro w hw p hp
    have hn : 0 < (Qag (label w) p).card :=
      lt_of_lt_of_le (by norm_num) (mem_filter.mp hp).2
    obtain ⟨t, ht⟩ := card_pos.mp hn
    have hp' : p ∈ univ.image (label w) := mem_image.mpr ⟨t, mem_univ _, (mem_filter.mp ht).2⟩
    exact hlo p.val (Qc5 data w (label w) (hpairs w hw) (hlabel w hw) p hp')
  have hb := hdecay ↥(data.P ∪ data.Q) R J (R * (J + M)) S B h data.P data.Q F label
    Subtype.val (fun p => (data.prime p).pos) (fun p => hB _ p.property)
    (fun w => QaW data hB (List.ofFn w) (label w)) base weight
    (fun w => QaS data s B D (List.ofFn w)) cap external H
    hR hRL hS hexternal hext hslots hT hRp hP hQ
    (fun w hw => QbJ w J M
      (fun i => (data.tuple_card _ (hpairs w hw i)).le)
      (fun i => data.padding_card _ (hpairs w hw i)))
    (fun w hw i => data.tuple_squarefree _ (hpairs w hw i))
    (fun w hw i => data.padding_squarefree _ (hpairs w hw i))
    (fun w hw i => data.tuple_pool _ (hpairs w hw i))
    (fun w hw i => data.padding_pool _ (hpairs w hw i))
    (fun w hw i j => data.disjoint.mono (data.tuple_pool _ (hpairs w hw i))
      (data.padding_pool _ (hpairs w hw j)))
    (fun w hw i => (show ((w i).padding.primeFactors.card : ℝ) ≤ M by
      exact_mod_cast data.padding_card _ (hpairs w hw i)).trans hM)
    hH Subtype.val_injective hlow
    (fun w hw => Qc6 data w (label w) (hpairs w hw) (hlabel w hw))
    (fun w hw p hp => ⟨⟨p, data.supplied_word_support_subset _
      (Qa4 data w (hpairs w hw)) hp⟩, rfl⟩)
    hcap hw hwcap (fun _ _ _ => Qd2 _ _)
    (fun w hw x hx => Qc7 data w (label w) (hpairs w hw)
      (hlabel w hw) x (hpadding w hw x hx)) hcost
  exact hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QcA (C Ce Cs : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) :
    ∀ᶠ L : ℝ in atTop, ∀ (R J M S B h s D : ℕ)
      (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ) (forward : Fin R → Bool)
      (F : Finset (Qaa J R P × (Fin R → Q)))
      (label : (Qaa J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qaa J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Qaa J R P × (Fin R → Q)) → ℝ) (external H : ℝ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      1 ≤ R → (R : ℝ) ≤ 2 * L →
      ((S + R * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((R * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      0 ≤ external → external ≤ Real.exp (Ce * L) →
      Qac data.P ≤ L ^ (2 : ℕ) → Qac data.Q ≤ L ^ (2 : ℕ) →
      (M : ℝ) ≤ 100 * Real.log L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ p ∈ data.P, H ≤ p) →
      (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
      (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) →
      (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → Qao Subtype.val h B
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
      (∀ w ∈ F, cap w * 2 ^ (singletonLabels (label w)).card ≤
        Qar R S (fun i => (w.2 i).val) L external) →
      (∑ w ∈ F, ∑ U ∈ (Qab (label w)).powerset.filter
        (fun U => ⌊L ^ (1 / 50 : ℝ)⌋₊ < U.card),
        Qak data hB s D
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) base (weight w) U) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [QcC C Ce Cs hC hCe hCs,
    eventually_ge_atTop (0 : ℝ)] with L hdecay hL
  intro R J M S B h s D data hB P Q forward F label base weight cap external H
    hprime hdisjoint hR hRL hS hJM hT hRp hext hextL hPmass hQmass hM hH hlo
    hpairs hlabel hcap hweight hwcap hpadding hcost
  by_cases hF : F.Nonempty
  · have : Nonempty (Qaa J R P × (Fin R → Q)) := ⟨hF.choose⟩
    let encode := columnStepCode (P := P) (Q := Q) forward
    have hinj : Function.Injective encode := Qcd forward hprime hdisjoint
    let decode := Function.invFun encode
    have hdecode (w : Qaa J R P × (Fin R → Q)) : decode (encode w) = w :=
      Function.leftInverse_invFun hinj w
    let E := F.image encode
    have hpull (w : Fin R → SignedStep) (hw : w ∈ E) : ∃ v ∈ F, w = encode v := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact ⟨v, hv, rfl⟩
    have hb := hdecay R J M S B h s D data hB E (fun w => label (decode w)) base
      (fun w => weight (decode w)) (fun w => cap (decode w)) external H
      hR hRL hS hJM hT hRp hext hextL hPmass hQmass hM hH hlo
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; exact hpairs v hv)
      (by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := hpull w hw
        intro i
        change (columnTuple v.1 i).primeFactors = univ.image (fun j => (label (decode (encode v)) (i,j)).val)
        rw [hdecode, Qcf v.1 i hprime hdisjoint]
        congr 1
        funext j
        exact (hlabel v hv i j).symm)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hweight v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode] using hwcap v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw; simpa only [hdecode, encode, Qbh] using hpadding v hv)
      (by intro w hw; obtain ⟨v,hv,rfl⟩ := hpull w hw
          simpa only [hdecode, encode, columnStepCode] using hcost v hv)
    rw [QcR E (fun w => label (decode w)) L hL
      (fun w U => Qak data hB s D (List.ofFn w)
        (label (decode w)) base (weight (decode w)) U)] at hb
    rw [show E = F.image encode from rfl, sum_image (fun _ _ _ _ he => hinj he)] at hb
    simpa only [hdecode, encode, Qbh] using hb
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    exact (Real.exp_pos _).le
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdl {α : Type*} {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hdep : ∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) →
      weight a x = weight a y)
    (Smax Umax : ℕ) (rankBad : α → Finset (Fin R × Fin J) → Prop) :
    (∑ a ∈ F, |Qau data hB s D (word a) (label a) (weight a)|) ≤
      (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card),
        |Qau data hB s D (word a) (label a) (weight a)|) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (Qab (label a)).powerset.filter (fun U => Umax < U.card),
          Qak data hB s D (word a) (label a) base (weight a) U) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (Qab (label a)).powerset.filter
          (fun U => U.card ≤ Umax ∧ rankBad a U),
          Qak data hB s D (word a) (label a) base (weight a) U) +
      (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
        ∑ U ∈ (Qab (label a)).powerset.filter
          (fun U => U.card ≤ Umax ∧ ¬rankBad a U),
          Qak data hB s D (word a) (label a) base (weight a) U) := by
  let A (a : α) := |Qau data hB s D (word a) (label a) (weight a)|
  let T (a : α) (U : Finset (Fin R × Fin J)) :=
    Qak data hB s D (word a) (label a) base (weight a) U
  have hp (a : α) : (∑ U ∈ (Qab (label a)).powerset, T a U) =
      (∑ U ∈ (Qab (label a)).powerset.filter (fun U => Umax < U.card), T a U) +
      (∑ U ∈ (Qab (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ rankBad a U), T a U) +
      (∑ U ∈ (Qab (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ ¬rankBad a U), T a U) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    by_cases hu : Umax < U.card <;> by_cases hr : rankBad a U
    · simp [hu, Nat.not_le.mpr hu]
    · simp [hu, Nat.not_le.mpr hu]
    · simp [hu, Nat.le_of_not_gt hu, hr]
    · simp [hu, Nat.le_of_not_gt hu, hr]
  change (∑ a ∈ F, A a) ≤ _
  calc
    _ = (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card), A a) +
        (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax), A a) := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      by_cases ha : Smax < (singletonLabels (label a)).card
      · simp [ha, Nat.not_le.mpr ha]
      · simp [ha, Nat.le_of_not_gt ha]
    _ ≤ (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card), A a) +
        (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
          ∑ U ∈ (Qab (label a)).powerset, T a U) := by
      apply add_le_add_right
      apply sum_le_sum
      intro a ha
      exact Qdk data hB s D (word a) (label a) base
        (weight a) (hw a (mem_filter.mp ha).1) (hdep a (mem_filter.mp ha).1)
    _ = _ := by
      simp_rw [hp, sum_add_distrib]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdm {α : Type*} {h J M R B : ℕ}
    (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hdep : ∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) →
      weight a x = weight a y)
    (Smax Umax : ℕ) (rankBad : α → Finset (Fin R × Fin J) → Prop)
    (single unlit rank good : ℝ)
    (hsingle : (∑ a ∈ F.filter (fun a => Smax < (singletonLabels (label a)).card),
      |Qau data hB s D (word a) (label a) (weight a)|) ≤ single)
    (hunlit : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (Qab (label a)).powerset.filter
      (fun U => Umax < U.card),
      Qak data hB s D (word a) (label a) base (weight a) U) ≤ unlit)
    (hrank : (∑ a ∈ F, ∑ U ∈ (Qab (label a)).powerset.filter (rankBad a),
      Qak data hB s D (word a) (label a) base (weight a) U) ≤ rank)
    (hgood : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (Qab (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ ¬rankBad a U),
      Qak data hB s D (word a) (label a) base (weight a) U) ≤ good) :
    (∑ a ∈ F, |Qau data hB s D (word a) (label a) (weight a)|) ≤
      single + unlit + rank + good := by
  have hnonneg (a : α) (ha : a ∈ F) (U : Finset (Fin R × Fin J)) :
      0 ≤ Qak data hB s D (word a) (label a) base (weight a) U :=
    Qdj data hB s D (word a) (label a) base (weight a) (hw a ha) U
  have hr : (∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
      ∑ U ∈ (Qab (label a)).powerset.filter
        (fun U => U.card ≤ Umax ∧ rankBad a U),
      Qak data hB s D (word a) (label a) base (weight a) U) ≤ rank := by
    apply le_trans _ hrank
    calc
      _ ≤ ∑ a ∈ F.filter (fun a => (singletonLabels (label a)).card ≤ Smax),
          ∑ U ∈ (Qab (label a)).powerset.filter (rankBad a),
          Qak data hB s D (word a) (label a) base (weight a) U := by
        apply sum_le_sum
        intro a ha
        apply sum_le_sum_of_subset_of_nonneg
        · intro U hU
          exact mem_filter.mpr ⟨(mem_filter.mp hU).1, (mem_filter.mp hU).2.2⟩
        · intro U _ _
          exact hnonneg a (mem_filter.mp ha).1 U
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro a ha _
        exact sum_nonneg (fun U _ => hnonneg a ha U)
  exact (Qdl data hB s D F word label base weight hw hdep
    Smax Umax rankBad).trans (add_le_add (add_le_add (add_le_add hsingle hunlit) hr) hgood)
end TPC
end OAI
namespace OAI.TPC
open Finset Filter
open scoped Classical
theorem QcB (rankEst : ∀ (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw),
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Qmax D Y H B s N : ℕ)
      (data : Qae h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (F : Finset (Qaa J R P × (Fin R → Q)))
      (forward : Fin R → Bool) (cut : Fin R)
      (label : (Qaa J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qaa J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Qaa J R P × (Fin R → Q)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, Qac (P l) ≤ L ^ (2 : ℕ)) →
      Qac data.Q ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ Qac (P j)) →
      (∀ l, ∀ p ∈ P l, p.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
      (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        Qao Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, ∑ U ∈ (Qab (label a)).powerset.filter
        (fun U => ∃ j, ¬ColumnLowRank (QaG a.1 (by omega) forward (fun i => (a.2 i).val) j)
          (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
        Qak data hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
          (label a) base (weight a) U) ≤
        Real.exp (-L ^ (101 / 100 : ℝ))) (singleEst : ∀ (Cs Cw : ℝ)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw),
    ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
      (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (forward : Fin R → Bool)
      (F : Finset (Qaa J R P × (Fin R → Q)))
      (label : (Qaa J R P × (Fin R → Q)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qaa J R P × (Fin R → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Qaa J R P × (Fin R → Q)) → ℝ) (A : ℝ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
      (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
      (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
      (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
      (∀ w ∈ F, ∀ x, weight w x ≠ 0 → Qao Subtype.val h B
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
      (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ data.pairs) →
      (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
      R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
      (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
      0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
      L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      1 ≤ Qac data.P →
      Qac data.P ≤ L ^ (2 : ℕ) → Qac data.Q ≤ L ^ (2 : ℕ) →
      1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∑ w ∈ F, |Qau data hB s D
        (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤
        Real.exp (-L ^ (21 / 20 : ℝ))) (goodEst : ∀ (W : ℝ) (hW : 1 ≤ W),
    ∀ᶠ L : ℝ in atTop, ∀ (h J M B s D k S : ℕ)
      (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
      (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
      (label : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
        Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cut : Fin (2 * k))
      (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (K : ℝ)
      (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
      (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
      (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
      2 * k ≤ D → (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      (∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) → weight a y = weight a z) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qao Subtype.val h B
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, Qac (P j) ≤ 2 * W) →
      (∀ a ∈ F, QaD a.1 ≤ S) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤
        QaF Q u eligible g L K extra next (origin x) a.1 a.2) →
      Real.exp (108 * L) *
        (∑ a ∈ F, ∑ U ∈ (Qab (label a)).powerset.filter
          (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
            (QaG a.1 hR forward (fun i => (a.2 i).val) j)
            hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
          Qak data hB s D
            (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤
      (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k)) (h : ℕ) (C Ce Cs Cw W : ℝ)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J M B s D k n K₀ H Y Qmax Dmax : ℕ)
      (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
      (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
      (label : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
        Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
      (_base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
      (A external : ℝ) (cut : Fin (2 * k))
      (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
      (g : ℤ → ℝ) (K : ℝ)
      (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
      (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
      (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
      ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
      ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
      ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ j, P j ⊆ data.P) →
      (∀ j, 1 ≤ Qac (P j)) →
      (∀ j, Qac (P j) ≤ 2 * W) →
      (∀ j, Qac (P j) ≤ L ^ (2 : ℕ)) →
      1 ≤ Qac data.P →
      Qac data.P ≤ L ^ (2 : ℕ) → Qac data.Q ≤ L ^ (2 : ℕ) →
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
        Qar (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L external) →
      (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qao Subtype.val h B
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
        QaF Q u eligible g L K extra next (origin x) a.1 a.2) →
      Real.exp (108 * L) * (∑ a ∈ F, |Qau data hB s D
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤
        Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
          2 * Real.exp (-L ^ (101 / 100 : ℝ))) +
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [singleEst C Cw hC hCw,
    QcA C Ce Cs hC hCe hCs,
    rankEst h C C Cw hC hC hCw,
    goodEst W hW, eventually_ge_atTop (0 : ℝ)]
    with L hsingle hunlit hrank hgood hL
  intro J M B s D k n K₀ H Y Qmax Dmax data hB P Q F hR forward label base weight cap
    A external cut u eligible g K extra next origin hJ hklo hkhi hJM hS hslots hRp
    hP hVm hVM hVpoly hmass hPmass hQmass hM hprime hdisjoint hlo hhi hY hYexp hH
    hQmax hDmax hpairs hq hd hlabel hA hAexp hext hextL hcap hw hwcap hcost hcrude
    hdep hpadding hD hn hDL hnpos hnL hKn hKlo hKhi hh hs hsL hleft hright hK hu hpad
  let word (a : Qaa J (2 * k) P × (Fin (2 * k) → Q)) :=
    columnTupleWord a.1 forward (fun i => (a.2 i).val)
  let large := F.filter (fun a => ⌊L ^ (1 / 4 : ℝ)⌋₊ < (singletonLabels (label a)).card)
  let small := F.filter (fun a => (singletonLabels (label a)).card ≤ ⌊L ^ (1 / 4 : ℝ)⌋₊)
  let bad (a : Qaa J (2 * k) P × (Fin (2 * k) → Q))
      (U : Finset (Fin (2 * k) × Fin J)) := ∃ j, ¬ColumnLowRank
    (QaG a.1 hR forward (fun i => (a.2 i).val) j)
    hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊
  have hlarge : large ⊆ F := filter_subset _ _
  have hsmall : small ⊆ F := filter_subset _ _
  have hRL : ((2 * k : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
  have hJC : (J : ℝ) ≤ C * Real.log L := by
    have : (J : ℝ) ≤ (J + M : ℕ) := by exact_mod_cast Nat.le_add_right J M
    exact this.trans hJM
  have hMC : (M : ℝ) ≤ C * Real.log L := by
    have : (M : ℝ) ≤ (J + M : ℕ) := by exact_mod_cast Nat.le_add_left M J
    exact this.trans hJM
  have hRM : ((2 * k * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) := by
    apply le_trans _ hslots
    have : 2 * k * M ≤ 2 * k * (J + M) := Nat.mul_le_mul_left _ (Nat.le_add_left M J)
    exact_mod_cast Nat.add_le_add_right this 1
  have hsbound := hsingle h J M (2 * k) B s n D K₀ H Y data hB P Q forward large label base
    weight cap A hprime hdisjoint hA (fun a ha => hcap a (hlarge ha))
    (fun a ha => hw a (hlarge ha)) (fun a ha => hwcap a (hlarge ha))
    (fun a ha => hcost a (hlarge ha)) (fun a ha => hdep a (hlarge ha))
    (fun a ha => hpadding a (hlarge ha)) (fun a ha => hpairs a (hlarge ha))
    (fun a ha => hlabel a (hlarge ha)) hD (fun a ha => hn a (hlarge ha) (mem_filter.mp ha).2)
    hDL hJM hnpos hnL hKn hKlo hKhi hmass hPmass hQmass hY hYexp hlo hhi hH hAexp
  have hubound := hunlit (2 * k) J M ⌊L ^ (1 / 4 : ℝ)⌋₊ B h s D data hB P Q forward small
    label base weight cap external H hprime hdisjoint hR hRL hS hJM hslots hRp
    hext hextL hPmass hQmass hM hH (fun p hp => by exact_mod_cast hlo p hp)
    (fun a ha => hpairs a (hsmall ha)) (fun a ha => hlabel a (hsmall ha))
    (fun a ha => hcap a (hsmall ha)) (fun a ha => hw a (hsmall ha))
    (fun a ha => hwcap a (hsmall ha)) (fun a ha => hpadding a (hsmall ha))
    (fun a ha => hcrude a (hsmall ha) (mem_filter.mp ha).2)
  have hrcost (a) (ha : a ∈ F) : cap a * 2 ^ (singletonLabels (label a)).card ≤ A := by
    apply le_trans _ (hcost a ha)
    apply mul_le_mul_of_nonneg_left _ (hcap a ha)
    exact pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (by omega)
  have hrbound := hrank J (2 * k) M Qmax Dmax Y H B s D data hB P Q F forward cut label
    base weight cap A hR hRL hJC hMC hRM hRp hP hVpoly hQmass hVm hprime hdisjoint
    hlo hhi hQmax hDmax hYexp hH hpairs hq hd hlabel hA hAexp hcap hw hwcap hpadding hrcost
  let good : ℝ := ∑ a ∈ small, ∑ U ∈ (Qab (label a)).powerset.filter
    (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ¬bad a U),
    Qak data hB s D (word a) (label a) base (weight a) U
  have hgbound : Real.exp (108 * L) * good ≤
      (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
    have hb := hgood h J M B s D k ⌊L ^ (1 / 4 : ℝ)⌋₊ data hB P Q small hR forward
      label base weight cut u eligible g K extra next origin hJ hklo hkhi
      (Nat.floor_le (Real.rpow_nonneg hL _)) hprime hdisjoint
      (fun a ha => hpairs a (hsmall ha)) (by omega) (fun a ha => hlabel a (hsmall ha))
      (fun a ha => hdep a (hsmall ha)) (fun a ha => hpadding a (hsmall ha)) hh hs hsL
      (fun a ha => hleft a (hsmall ha)) (fun a ha => hright a (hsmall ha)) hK hu hVM
      (by
        intro a ha
        rw [← QdL a.1 hdisjoint Subtype.val Subtype.val_injective
          (label a) (hlabel a (hsmall ha))]
        exact (mem_filter.mp ha).2)
      (fun a ha => hw a (hsmall ha)) (fun a ha => hpad a (hsmall ha))
    convert! hb using 1
    congr 1
    apply sum_congr rfl
    intro a _
    apply sum_congr
    · ext U
      constructor
      · intro hU
        obtain ⟨hmem, hcard, hbad⟩ := mem_filter.mp hU
        apply mem_filter.mpr
        refine ⟨hmem, hcard, ?_⟩
        intro j
        by_contra hj
        exact hbad ⟨j, hj⟩
      · intro hU
        obtain ⟨hmem, hcard, hlow⟩ := mem_filter.mp hU
        apply mem_filter.mpr
        refine ⟨hmem, hcard, ?_⟩
        rintro ⟨j, hj⟩
        exact hj (hlow j)
    · intro U _
      rfl
  have hb := Qdm data hB s D F word label base weight hw hdep
    ⌊L ^ (1 / 4 : ℝ)⌋₊ ⌊L ^ (1 / 50 : ℝ)⌋₊ bad
    (Real.exp (-L ^ (21 / 20 : ℝ))) (Real.exp (-L ^ (101 / 100 : ℝ)))
    (Real.exp (-L ^ (101 / 100 : ℝ))) good hsbound hubound
    (by
      convert! hrbound using 1
      apply sum_congr rfl
      intro a _
      apply sum_congr
      · dsimp only [bad]
        exact filter_congr_decidable _ _ _
      · intro U _
        rfl)
    (by
      dsimp only [good, small]
      apply le_of_eq
      apply sum_congr
      · exact filter_congr_decidable _ _ _
      · intro a _
        apply sum_congr
        · exact filter_congr_decidable _ _ _
        · intro U _
          rfl)
  calc
    _ ≤ Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        Real.exp (-L ^ (101 / 100 : ℝ)) + Real.exp (-L ^ (101 / 100 : ℝ)) + good) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (108 * L) * (Real.exp (-L ^ (21 / 20 : ℝ)) +
        2 * Real.exp (-L ^ (101 / 100 : ℝ))) + Real.exp (108 * L) * good := by ring
    _ ≤ _ := add_le_add le_rfl hgbound
end OAI.TPC
open Finset Filter OAI.TPC
open scoped Classical
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  have egood : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.good_bound_exists = (fun (W L:ℝ) (limit:(ℝ → ℕ → ℕ → ℝ)) =>
    ∀ (h J M B s D k S : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
        (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
        (label : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
          Fin (2 * k) × Fin J → ↥(dP ∪ dQ))
        (base : ↥(dP ∪ dQ) → Fin B)
        (weight : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cut : Fin (2 * k))
        (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
        (g : ℤ → ℝ) (K : ℝ)
        (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
        (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
        (origin : (↥(dP ∪ dQ) → Fin B) → ℤ),
        1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
        (∀ j, ∀ p ∈ P j, p.Prime) →
        (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
        (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
        2 * k ≤ D → (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
        (∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) → weight a y = weight a z) →
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qao Subtype.val h B
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
          (fun a b => a.tuple ≠ b.tuple)) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
          (fun a b => a.tuple ≠ b.tuple)) →
        0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, Qac (P j) ≤ 2 * W) →
        (∀ a ∈ F, QaD a.1 ≤ S) →
        (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
        (∀ a ∈ F, ∀ x, weight a x ≤
          QaF Q u eligible g L K extra next (origin x) a.1 a.2) →
        Real.exp (108 * L) *
          (∑ a ∈ F, ∑ U ∈ (Qab (label a)).powerset.filter
            (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
              (QaG a.1 hR forward (fun i => (a.2 i).val) j)
              hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
            Qak (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qae h J M) hB s D
              (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤ limit K J k) := by
    funext W L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.good_bound_exists W L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qah) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@QaR) rfl
      (@QaI) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@Qay) rfl
      (@QaH) rfl
      (@Qao) rfl
      (@Qac) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
      (@singletonSlots) rfl
      (@Qaj) rfl
      (@Qab) rfl
      (@perfectRows) rfl
      (@pairFamily) rfl
      (@columnNatLabel) rfl
      (@LitConsistent) rfl
      (@Qas) rfl
      (@Qai) rfl
      (@joinCoordinates) rfl
      (@mixedDifference) rfl
      (@Qal) rfl
      (@litForcedTarget) rfl
      (@Qaz) rfl
      (@singletonTarget) rfl
      (@forcedResidue) rfl
      (@paddingDensity) rfl
      (@integerEdgeKeep) rfl
      (@Qa6) rfl
      (@Qa5) rfl
      (@QaF) rfl
      (@QaD) rfl
  have esingle : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.single_bound_exists = (fun (Cs Cw L:ℝ) (limit:ℝ) =>
    ∀ (h J M R B s n D K H Y : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ) (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (forward : Fin R → Bool)
        (F : Finset (Qaa J R P × (Fin R → Q)))
        (label : (Qaa J R P × (Fin R → Q)) →
          Fin R × Fin J → ↥(dP ∪ dQ))
        (_base : ↥(dP ∪ dQ) → Fin B)
        (weight : (Qaa J R P × (Fin R → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (Qaa J R P × (Fin R → Q)) → ℝ) (A : ℝ),
        (∀ j, ∀ p ∈ P j, p.Prime) →
        (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
        0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
        (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
        (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
        (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
        (∀ w ∈ F, ∀ x, weight w x ≠ 0 → Qao Subtype.val h B
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
        (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ dpairs) →
        (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
        R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
        (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
        0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
        L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
        1 ≤ Qac dP →
        Qac dP ≤ L ^ (2 : ℕ) → Qac dQ ≤ L ^ (2 : ℕ) →
        1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
        (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
        (∑ w ∈ F, |Qau (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qae h J M) hB s D
          (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤ limit) := by
    funext Cs Cw L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.single_bound_exists Cs Cw L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qah) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@QaR) rfl
      (@QaI) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@Qay) rfl
      (@QaH) rfl
      (@Qao) rfl
      (@Qac) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
  have erank : Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.rank_bound_exists = (fun (h:ℕ) (Cj Cm Cw L:ℝ) (limit:ℝ) =>
    ∀ (J R M Qmax D Y H B s N : ℕ)
        (dP dQ : Finset ℕ) (dpairs : Finset (ℕ × ℕ))
        (hprimeP : ∀ p ∈ dP, p.Prime) (hprimeQ : ∀ p ∈ dQ, p.Prime)
        (hdis : Disjoint dP dQ) (hexc : ∀ p ∈ dP, ¬p ∣ h)
        (hts : ∀ dq ∈ dpairs, Squarefree dq.1) (hps : ∀ dq ∈ dpairs, Squarefree dq.2)
        (htc : ∀ dq ∈ dpairs, dq.1.primeFactors.card = J)
        (hpc : ∀ dq ∈ dpairs, dq.2.primeFactors.card ≤ M)
        (htp : ∀ dq ∈ dpairs, dq.1.primeFactors ⊆ dP)
        (hpp : ∀ dq ∈ dpairs, dq.2.primeFactors ⊆ dQ)
        (hB : ∀ p ∈ dP ∪ dQ, p ≤ B)
        (P : Fin J → Finset ℕ) (Q : Finset ℕ)
        (F : Finset (Qaa J R P × (Fin R → Q)))
        (forward : Fin R → Bool) (cut : Fin R)
        (label : (Qaa J R P × (Fin R → Q)) →
          Fin R × Fin J → ↥(dP ∪ dQ))
        (base : ↥(dP ∪ dQ) → Fin B)
        (weight : (Qaa J R P × (Fin R → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (Qaa J R P × (Fin R → Q)) → ℝ) (W : ℝ),
        (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
        (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
        ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        (∀ l, P l ⊆ dP) →
        (∀ l, Qac (P l) ≤ L ^ (2 : ℕ)) →
        Qac dQ ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ Qac (P j)) →
        (∀ l, ∀ p ∈ P l, p.Prime) →
        (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
        (∀ p ∈ dP, H ≤ p) → (∀ p ∈ dP, p ≤ Y) →
        (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
        (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
        (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ dpairs) →
        (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
        (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
        (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
        0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
        (∀ a ∈ F, 0 ≤ cap a) →
        (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
        (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
          Qao Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
        (∑ a ∈ F, ∑ U ∈ (Qab (label a)).powerset.filter
          (fun U => ∃ j, ¬ColumnLowRank (QaG a.1 (by omega) forward (fun i => (a.2 i).val) j)
            (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
          Qak (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qae h J M) hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
            (label a) base (weight a) U) ≤ limit) := by
    funext h Cj Cm Cw L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.rank_bound_exists h Cj Cm Cw L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qah) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@QaR) rfl
      (@QaI) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@Qay) rfl
      (@QaH) rfl
      (@Qao) rfl
      (@Qac) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
      (@singletonSlots) rfl
      (@Qaj) rfl
      (@Qab) rfl
      (@perfectRows) rfl
      (@pairFamily) rfl
      (@columnNatLabel) rfl
      (@LitConsistent) rfl
      (@Qas) rfl
      (@Qai) rfl
      (@joinCoordinates) rfl
      (@mixedDifference) rfl
      (@Qal) rfl
      (@litForcedTarget) rfl
      (@Qaz) rfl
      (@singletonTarget) rfl
      (@forcedResidue) rfl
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
        (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
        (_hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
        (label : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
          Fin (2 * k) × Fin J → ↥(dP ∪ dQ))
        (_base : ↥(dP ∪ dQ) → Fin B)
        (weight : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
          (↥(dP ∪ dQ) → Fin B) → ℝ)
        (cap : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) → ℝ)
        (A external : ℝ) (cut : Fin (2 * k))
        (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
        (g : ℤ → ℝ) (K : ℝ)
        (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
        (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
        (origin : (↥(dP ∪ dQ) → Fin B) → ℤ),
        1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
        ((J + M : ℕ) : ℝ) ≤ C * Real.log L →
        ((⌊L ^ (1 / 4 : ℝ)⌋₊ + 2 * k * J : ℕ) : ℝ) ≤ Cs * L * Real.log L →
        ((2 * k * (J + M) : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        ((2 * k : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) →
        (∀ j, P j ⊆ dP) →
        (∀ j, 1 ≤ Qac (P j)) →
        (∀ j, Qac (P j) ≤ 2 * W) →
        (∀ j, Qac (P j) ≤ L ^ (2 : ℕ)) →
        1 ≤ Qac dP →
        Qac dP ≤ L ^ (2 : ℕ) → Qac dQ ≤ L ^ (2 : ℕ) →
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
          Qar (2 * k) ⌊L ^ (1 / 4 : ℝ)⌋₊ (fun i => (a.2 i).val) L external) →
        (∀ a ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label a) → x i = y i) → weight a x = weight a y) →
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qao Subtype.val h B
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
          QaF Q u eligible g L K extra next (origin x) a.1 a.2) →
        Real.exp (108 * L) * (∑ a ∈ F, |Qau (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qae h J M) hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) (weight a)|) ≤ limit K J k) := by
    funext h C Ce Cs Cw W L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1.column_bound_exists h C Ce Cs Cw W L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qah) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@QaR) rfl
      (@QaI) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@Qay) rfl
      (@QaH) rfl
      (@Qao) rfl
      (@Qac) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
      (@paddingDensity) rfl
      (@integerEdgeKeep) rfl
      (@Qa6) rfl
      (@Qa5) rfl
      (@QaF) rfl
      (@Qaw) rfl
      (@Qar) rfl
  unfold OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4
  rw [egood, esingle, erank, ecolumn]
  intro zgood zsingle zrank
  have goodEst : ∀ (W : ℝ) (hW : 1 ≤ W),
        ∀ᶠ L : ℝ in atTop, ∀ (h J M B s D k S : ℕ)
          (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
          (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
          (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
          (label : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
            Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
          (base : ↥(data.P ∪ data.Q) → Fin B)
          (weight : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
            (↥(data.P ∪ data.Q) → Fin B) → ℝ)
          (cut : Fin (2 * k))
          (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
          (g : ℤ → ℝ) (K : ℝ)
          (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
          (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
          (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ),
          1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
          (∀ j, ∀ p ∈ P j, p.Prime) →
          (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
          (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
          2 * k ≤ D → (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
          (∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) → weight a y = weight a z) →
          (∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qao Subtype.val h B
            (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
          0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
          (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
            (fun a b => a.tuple ≠ b.tuple)) →
          (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
            (fun a b => a.tuple ≠ b.tuple)) →
          0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, Qac (P j) ≤ 2 * W) →
          (∀ a ∈ F, QaD a.1 ≤ S) →
          (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
          (∀ a ∈ F, ∀ x, weight a x ≤
            QaF Q u eligible g L K extra next (origin x) a.1 a.2) →
          Real.exp (108 * L) *
            (∑ a ∈ F, ∑ U ∈ (Qab (label a)).powerset.filter
              (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
                (QaG a.1 hR forward (fun i => (a.2 i).val) j)
                hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
              Qak data hB s D
                (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤
          (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
    intro W hW
    filter_upwards [zgood W hW] with L hs h J M B s D k S data
    exact hs h J M B s D k S data.P data.Q data.pairs data.primeP data.primeQ data.disjoint data.excluded data.tuple_squarefree data.padding_squarefree data.tuple_card data.padding_card data.tuple_pool data.padding_pool
  have singleEst : ∀ (Cs Cw : ℝ)
        (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw),
        ∀ᶠ L : ℝ in atTop, ∀ (h J M R B s n D K H Y : ℕ)
          (data : Qae h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
          (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (forward : Fin R → Bool)
          (F : Finset (Qaa J R P × (Fin R → Q)))
          (label : (Qaa J R P × (Fin R → Q)) →
            Fin R × Fin J → ↥(data.P ∪ data.Q))
          (_base : ↥(data.P ∪ data.Q) → Fin B)
          (weight : (Qaa J R P × (Fin R → Q)) →
            (↥(data.P ∪ data.Q) → Fin B) → ℝ)
          (cap : (Qaa J R P × (Fin R → Q)) → ℝ) (A : ℝ),
          (∀ j, ∀ p ∈ P j, p.Prime) →
          (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
          0 ≤ A → (∀ w ∈ F, 0 ≤ cap w) →
          (∀ w ∈ F, ∀ x, 0 ≤ weight w x) → (∀ w ∈ F, ∀ x, weight w x ≤ cap w) →
          (∀ w ∈ F, cap w * 2 ^ (R * J + (singletonLabels (label w)).card) ≤ A) →
          (∀ w ∈ F, ∀ x y, (∀ i, i ∉ univ.image (label w) → x i = y i) → weight w x = weight w y) →
          (∀ w ∈ F, ∀ x, weight w x ≠ 0 → Qao Subtype.val h B
            (columnTupleWord w.1 forward (fun i => (w.2 i).val)) x) →
          (∀ w ∈ F, ∀ i, (columnTuple w.1 i, (w.2 i).val) ∈ data.pairs) →
          (∀ w ∈ F, ∀ i j, (label w (i, j)).val = (w.1 j i).val) →
          R + n * s ≤ D → (∀ w ∈ F, n * (s * J) < (singletonLabels (label w)).card) →
          (D : ℝ) ≤ 4 * L → ((J + M : ℕ) : ℝ) ≤ Cs * Real.log L →
          0 < n → (n : ℝ) ≤ 4 * L → 8 * K ≤ n →
          L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
          1 ≤ Qac data.P →
          Qac data.P ≤ L ^ (2 : ℕ) → Qac data.Q ≤ L ^ (2 : ℕ) →
          1 ≤ Y → (Y : ℝ) ≤ Real.exp L →
          (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
          Real.exp (L ^ (199 / 200 : ℝ)) ≤ H → A ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
          (∑ w ∈ F, |Qau data hB s D
            (columnTupleWord w.1 forward (fun i => (w.2 i).val)) (label w) (weight w)|) ≤
            Real.exp (-L ^ (21 / 20 : ℝ)) := by
    intro Cs Cw hCs hCw
    filter_upwards [zsingle Cs Cw hCs hCw] with L hs h J M R B s n D K H Y data
    exact hs h J M R B s n D K H Y data.P data.Q data.pairs data.primeP data.primeQ data.disjoint data.excluded data.tuple_squarefree data.padding_squarefree data.tuple_card data.padding_card data.tuple_pool data.padding_pool
  have rankEst : ∀ (h : ℕ) (Cj Cm Cw : ℝ)
        (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw),
        ∀ᶠ L : ℝ in atTop, ∀ (J R M Qmax D Y H B s N : ℕ)
          (data : Qae h J M)
          (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
          (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (F : Finset (Qaa J R P × (Fin R → Q)))
          (forward : Fin R → Bool) (cut : Fin R)
          (label : (Qaa J R P × (Fin R → Q)) →
            Fin R × Fin J → ↥(data.P ∪ data.Q))
          (base : ↥(data.P ∪ data.Q) → Fin B)
          (weight : (Qaa J R P × (Fin R → Q)) →
            (↥(data.P ∪ data.Q) → Fin B) → ℝ)
          (cap : (Qaa J R P × (Fin R → Q)) → ℝ) (W : ℝ),
          (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
          (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
          ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
          (∀ l, P l ⊆ data.P) →
          (∀ l, Qac (P l) ≤ L ^ (2 : ℕ)) →
          Qac data.Q ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ Qac (P j)) →
          (∀ l, ∀ p ∈ P l, p.Prime) →
          (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
          (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
          (Qmax : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
          (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
          (∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs) →
          (∀ a ∈ F, ∀ i, (a.2 i).val ≤ Qmax) →
          (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
          (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
          0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
          (∀ a ∈ F, 0 ≤ cap a) →
          (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
          (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
          (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
            Qao Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
          (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
          (∑ a ∈ F, ∑ U ∈ (Qab (label a)).powerset.filter
            (fun U => ∃ j, ¬ColumnLowRank (QaG a.1 (by omega) forward (fun i => (a.2 i).val) j)
              (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
            Qak data hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
              (label a) base (weight a) U) ≤
            Real.exp (-L ^ (101 / 100 : ℝ)) := by
    intro h Cj Cm Cw hCj hCm hCw
    filter_upwards [zrank h Cj Cm Cw hCj hCm hCw] with L hs J R M Qmax D Y H B s N data
    exact hs J R M Qmax D Y H B s N data.P data.Q data.pairs data.primeP data.primeQ data.disjoint data.excluded data.tuple_squarefree data.padding_squarefree data.tuple_card data.padding_card data.tuple_pool data.padding_pool
  intro h C Ce Cs Cw W hC hCe hCs hCw hW
  filter_upwards [QcB rankEst singleEst goodEst h C Ce Cs Cw W hC hCe hCs hCw hW] with L hs J M B s D k n K₀ H Y Qmax Dmax dP dQ dpairs hprimeP hprimeQ hdis hexc hts hps htc hpc htp hpp
  exact hs J M B s D k n K₀ H Y Qmax Dmax (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qae h J M)
