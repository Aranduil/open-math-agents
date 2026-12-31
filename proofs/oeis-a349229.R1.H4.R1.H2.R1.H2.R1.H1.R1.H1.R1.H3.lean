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
lemma Qbj (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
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
lemma Qeq (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 ≤ μ.average (fun x => f x ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := μ.weight) (g := fun x => μ.weight x * f x ^ 2)
    (r := fun x => μ.weight x * f x)
    (fun x _ => μ.nonneg x)
    (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  simpa only [average, μ.total, one_mul] using h
lemma Qep (μ : FiniteLaw α) (f : α → ℝ) :
    (μ.average f) ^ 2 = μ.average (fun x => μ.average (fun y => f x * f y)) := by
  simp only [average, pow_two, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring
theorem QeJ (μ : FiniteLaw α) (ν : FiniteLaw β)
    (E : α → β → Prop) (D : α → β → β → Prop)
    (hD : ∀ c y z, E c y → E c z → D c y z) :
    (μ.average (fun c => ν.probability (E c))) ^ 2 ≤
      μ.average (fun c => ν.average (fun y => ν.probability (D c y))) := by
  classical
  apply (μ.Qeq _).trans
  apply μ.average_mono
  intro c
  rw [probability, ν.Qep]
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
lemma Qc8 [DecidableEq ι] (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).average (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).average (f i) := by
  simp only [average, independent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
lemma QbC (μ : FiniteLaw α) (E : α → Prop) : 0 ≤ μ.probability E := by
  classical
  apply μ.average_nonneg
  intro x
  split_ifs <;> norm_num
lemma QdQ (μ : FiniteLaw α) (E : α → Prop) : μ.probability E ≤ 1 := by
  classical
  apply (μ.average_mono (g := fun _ => 1) ?_).trans_eq (μ.average_const 1)
  intro x
  split_ifs <;> norm_num
lemma QdO (μ : FiniteLaw α) (E : α → Prop) (a : ℝ)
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
variable {α : Type*} [DecidableEq α] {N : ℕ}
def QaH (label : Fin N → α) (perfect : Finset (Fin N))
    (i : Fin N) : Finset (Fin N) :=
  let p := perfect.filter (fun j => label j = label i)
  if p.Nonempty then p else univ.filter (fun j => label j = label i)
lemma Qco (label : Fin N → α)
    (perfect : Finset (Fin N)) (i : Fin N) :
    (QaH label perfect i).Nonempty := by
  dsimp only [QaH]
  split_ifs with h
  · exact h
  · exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
def QaL (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) : Fin N :=
  (QaH label perfect i).min'
    (Qco label perfect i)
lemma Qcp (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    QaL label perfect i ∈ QaH label perfect i :=
  min'_mem _ _
theorem QaW (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    label (QaL label perfect i) = label i := by
  have hm := Qcp label perfect i
  dsimp only [QaH] at hm
  split_ifs at hm <;> exact (mem_filter.mp hm).2
theorem Qbn (label : Fin N → α) (perfect : Finset (Fin N))
    (i j : Fin N) : QaL label perfect i = QaL label perfect j ↔
      label i = label j := by
  constructor
  · intro h
    exact (QaW label perfect i).symm.trans
      ((congrArg label h).trans (QaW label perfect j))
  · intro h
    have hc : QaH label perfect i =
        QaH label perfect j := by
      simp only [QaH, h]
    unfold QaL
    simp only [hc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev CrudeWordCode (R N D : ℕ) :=
  (Fin R → Bool) × (Fin N → Fin N) × (Fin N → Fin D) × (Fin N → Bool)
theorem Qca (R N D : ℕ) :
    Fintype.card (CrudeWordCode R N D) = 2 ^ R * (N ^ N * (D ^ N * 2 ^ N)) := by
  simp only [CrudeWordCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
lemma Qcb (R N D : ℕ) :
    (Fintype.card (CrudeWordCode R N D) : ℝ) ≤
      Real.exp (R * Real.log 2 + N * Real.log (N + 1) +
        N * Real.log (D + 1) + N * Real.log 2) := by
  have hp (n k : ℕ) : (n : ℝ) ^ k ≤ Real.exp ((k : ℝ) * Real.log (n + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < n + 1)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) k
  have htwo (k : ℕ) : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [Qca]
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
open Finset Submodule
theorem QcV {K ι κ : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : (ι → K) →ₗ[K] (κ → K)) (hT : Function.Surjective T) :
    ∃ S : Finset ι, S.card = Fintype.card κ ∧
      ∀ x y : ι → K, (∀ i ∉ S, x i = y i) → T x = T y → x = y := by
  classical
  let v : ι → κ → K := fun i => T (Pi.basisFun K ι i)
  have hv : span K (Set.range v) = ⊤ := by
    change span K (Set.range (T ∘ Pi.basisFun K ι)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun K ι).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr hT]
  obtain ⟨η, a, ha, hspan, hind⟩ := exists_linearIndependent' K v
  let : Finite η := Finite.of_injective a ha
  let : Fintype η := Fintype.ofFinite η
  let b : Module.Basis η K (κ → K) := Module.Basis.mk hind (by rw [hspan, hv])
  let S : Finset ι := univ.image a
  have hcard : S.card = Fintype.card κ := by
    rw [show S.card = Fintype.card η by simp [S, card_image_of_injective _ ha]]
    exact (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_pi _)
  refine ⟨S, hcard, ?_⟩
  have hreconstruct (z : ι → K) (hz : ∀ i ∉ S, z i = 0) :
      ∑ j, z (a j) • Pi.basisFun K ι (a j) = z := by
    ext i
    by_cases hi : i ∈ S
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      simp [Pi.basisFun_apply, Pi.single_apply, ha.eq_iff]
    · have hne (j : η) : a j ≠ i := by
        intro heq
        exact hi (mem_image.mpr ⟨j, mem_univ _, heq⟩)
      simp [Pi.basisFun_apply, hne, hz i hi]
  intro x y hxy hTx
  let z := x - y
  have hz (i : ι) (hi : i ∉ S) : z i = 0 := sub_eq_zero.mpr (hxy i hi)
  have hTz : T z = 0 := by simp [z, hTx]
  have hsum : ∑ j, z (a j) • (v ∘ a) j = 0 := by
    rw [show (∑ j, z (a j) • (v ∘ a) j) = T (∑ j, z (a j) • Pi.basisFun K ι (a j)) by
      simp only [map_sum, map_smul, Function.comp_apply, v]]
    rw [hreconstruct z hz, hTz]
  have hc := Fintype.linearIndependent_iff.mp hind (fun j => z (a j)) hsum
  have hz0 : z = 0 := by
    rw [← hreconstruct z hz]
    simp [hc]
  exact sub_eq_zero.mp hz0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
def joinCoordinates (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A) : ι → A :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩
omit [Fintype ι] in
@[simp] lemma Qa1 (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : S) : joinCoordinates S x y i = x i := by simp [joinCoordinates, i.property]
omit [Fintype ι] in
@[simp] lemma Qbz (S : Finset ι) (x : S → A) (y : {i // i ∉ S} → A)
    (i : {i // i ∉ S}) : joinCoordinates S x y i = y i := by simp [joinCoordinates, i.property]
namespace FiniteLaw
variable [Fintype A]
lemma Qbx (μ : ι → FiniteLaw A) (E : ι → A → Prop) :
    (independent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold probability
  calc
    _ = (independent μ).average (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      apply congrArg (independent μ).average
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := Qc8 μ (fun i x => if E i x then 1 else 0)
lemma Qdf (μ : ι → FiniteLaw A) (S : Finset ι)
    (x : S → A) (y : {i // i ∉ S} → A) :
    (independent μ).weight (joinCoordinates S x y) =
      (independent (fun i : S => μ i)).weight x *
      (independent (fun i : {i // i ∉ S} => μ i)).weight y := by
  change (∏ i, (μ i).weight (joinCoordinates S x y i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [Qa1, Qbz, independent]
  have hinst : Subtype.fintype (fun i : ι => i ∈ S) = (inferInstance : Fintype S) :=
    Subsingleton.elim _ _
  rw [hinst]
lemma Qc9 (μ : ι → FiniteLaw A) (S : Finset ι) (f : (ι → A) → ℝ) :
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
      simp only [Qdf, average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring
theorem QdP (μ : ι → FiniteLaw A)
    (S : Finset ι) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ i x, (μ i).weight x ≤ α)
    (E : (ι → A) → Prop)
    (hunique : ∀ x y, E x → E y → (∀ i ∉ S, x i = y i) → x = y) :
    (independent μ).probability E ≤ α ^ S.card := by
  classical
  rw [probability, Qc9 μ S]
  apply (average_mono _ (g := fun _ => α ^ S.card) ?_).trans_eq (average_const _ _)
  intro y
  apply QdO
  · exact pow_nonneg hα _
  · intro x
    change (∏ i : S, (μ i).weight (x i)) ≤ _
    simpa only [prod_const, card_univ, Fintype.card_coe] using
      Finset.prod_le_prod (s := univ) (fun (i : S) _ => (μ i.val).nonneg (x i))
        (fun (i : S) _ => hatom i.val (x i))
  · intro x x' hx hx'
    have hj := hunique (joinCoordinates S x y) (joinCoordinates S x' y) hx hx'
      (fun i hi => by simp [joinCoordinates, hi])
    funext i
    simpa only [Qa1] using congrFun hj i
theorem QdR {K κ : Type*} [Field K] [Fintype κ]
    (μ : ι → FiniteLaw A) (val : A → K) (hval : Function.Injective val)
    (T : (ι → K) →ₗ[K] (κ → K)) (hT : Function.Surjective T)
    (b : κ → K) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ i x, (μ i).weight x ≤ α) :
    (independent μ).probability (fun x => T (fun i => val (x i)) = b) ≤
      α ^ Fintype.card κ := by
  obtain ⟨S, hcard, hpivot⟩ := QcV T hT
  rw [← hcard]
  apply QdP μ S α hα hatom
  intro x y hx hy hxy
  have heq := hpivot (fun i => val (x i)) (fun i => val (y i))
    (fun i hi => congrArg val (hxy i hi)) (hx.trans hy.symm)
  funext i
  exact hval (congrFun heq i)
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
instance Qe4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
theorem QcU {ι : Type*} [Fintype ι] [DecidableEq ι]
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
lemma Qd7 {p : ℕ} (r : ZMod p) (n offset : ℤ)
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
instance Qe3 (label : ι → α) : Fintype (EqualLabelPairs label) :=
  inferInstanceAs (Fintype {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})
instance Qe2 (label : ι → α) : DecidableEq (EqualLabelPairs label) :=
  inferInstanceAs (DecidableEq {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})
noncomputable def QaR (label : ι → α) (offset : ι → α → K)
    (p : EqualLabelPairs label) : Fin 2 → (α → K) :=
  ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun K α p.val.1]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Submodule Matrix
variable {K α ρ : Type*} [Field K] [Fintype α] [DecidableEq α]
  [Fintype ρ] [DecidableEq ρ]
omit [Fintype ρ] [DecidableEq ρ] in
lemma QdA (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (fun z : ρ × Fin 2 =>
      if z.2 = 0 then w z.1 else Pi.basisFun K α (control z.1))) :
    LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i))) := by
  let f : ρ ⊕ ρ → ρ × Fin 2 := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  have hf : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [f]
  convert! hind.comp f hf using 1
  funext z
  cases z <;> simp [f]
omit [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma Qbw (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i)))) :
    Function.Injective control := by
  have hd := hind.comp Sum.inr Sum.inr_injective
  intro i j hij
  apply hd.injective
  simp only [Function.comp_apply, Sum.elim_inr, hij]
noncomputable def Qal (control : ρ → α) : Finset α := univ.image control
noncomputable def QaZ (control : ρ → α) :
    (α → K) →ₗ[K] ({j : α // j ∉ Qal control} → K) :=
  LinearMap.pi (fun i => LinearMap.proj (i : α))
lemma QcC (control : ρ → α) (hcontrol : Function.Injective control) :
    LinearMap.ker (QaZ (K := K) control) ≤
      span K (Set.range (fun i => Pi.basisFun K α (control i))) := by
  classical
  intro x hx
  have hzero : ∀ j ∉ Qal control, x j = 0 := by
    intro j hj
    change QaZ control x = 0 at hx
    exact congrFun hx ⟨j, hj⟩
  have heq : x = ∑ i, x (control i) • Pi.basisFun K α (control i) := by
    ext j
    by_cases hj : j ∈ Qal control
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      simp [Pi.basisFun_apply, hcontrol.eq_iff, Pi.single_apply]
    · have hne : ∀ i, control i ≠ j := by
        intro i hij
        exact hj (mem_image.mpr ⟨i, mem_univ _, hij⟩)
      simp [Pi.basisFun_apply, hne, hzero j hj]
  rw [heq]
  exact sum_mem (fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
theorem Qde (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i)))) :
    LinearIndependent K (fun i => QaZ control (w i)) := by
  have hsplit := linearIndependent_sum.mp hind
  have hcontrol := Qbw w control hind
  apply hsplit.1.map
  apply hsplit.2.2.mono_right
  exact QcC control hcontrol
omit [DecidableEq α] in
theorem Qdd (w : ρ → α → K) (hind : LinearIndependent K w) :
    ∃ pivot : ρ → α, Function.Injective pivot ∧
      (Matrix.of fun i j => w i (pivot j)).det ≠ 0 := by
  classical
  let M : Matrix ρ α K := w
  have hspan : span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← M.rank_eq_finrank_span_cols, hind.rank_matrix, Module.finrank_pi]
  obtain ⟨η, a, ha, hspan', hind'⟩ := exists_linearIndependent' K M.col
  let : Finite η := Finite.of_injective a ha
  let : Fintype η := Fintype.ofFinite η
  let b : Module.Basis η K (ρ → K) := Module.Basis.mk hind' (by rw [hspan', hspan])
  have hcard : Fintype.card ρ = Fintype.card η := by
    rw [← Module.finrank_pi (ι := ρ) K]
    exact Module.finrank_eq_card_basis b
  let e : ρ ≃ η := Fintype.equivOfCardEq hcard
  let pivot : ρ → α := a ∘ e
  have hpivot : Function.Injective pivot := ha.comp e.injective
  have hcols : LinearIndependent K (fun j => fun i => w i (pivot j)) := by
    exact hind'.comp e e.injective
  have hunit : IsUnit (Matrix.of fun i j => w i (pivot j)) :=
    Matrix.linearIndependent_cols_iff_isUnit.mp hcols
  refine ⟨pivot, hpivot, ?_⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
theorem Qdb (w : ρ → α → K) (control : ρ → α)
    (hind : LinearIndependent K (Sum.elim w (fun i => Pi.basisFun K α (control i)))) :
    Function.Injective control ∧ ∃ pivot : ρ → α, Function.Injective pivot ∧
      (∀ i j, pivot i ≠ control j) ∧
      (Matrix.of fun i j => w i (pivot j)).det ≠ 0 := by
  classical
  have hc := Qbw w control hind
  obtain ⟨p, hp, hdet⟩ := Qdd
    (fun i => QaZ control (w i)) (Qde w control hind)
  let pivot : ρ → α := fun i => (p i : α)
  refine ⟨hc, pivot, ?_, ?_, ?_⟩
  · intro i j hij
    exact hp (Subtype.ext hij)
  · intro i j hij
    have hn : (p i : α) ∉ Qal control := by simpa using (p i).property
    exact hn (mem_image.mpr ⟨j, mem_univ _, hij.symm⟩)
  · exact hdet
omit [Field K] in
theorem Qdi (w : ρ → α → ℤ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim (fun i z => (w i z : ℝ))
      (fun i => Pi.basisFun ℝ α (control i)))) :
    Function.Injective control ∧ ∃ pivot : ρ → α, Function.Injective pivot ∧
      (∀ i j, pivot i ≠ control j) ∧ (Matrix.of fun i j => w i (pivot j)).det ≠ 0 := by
  obtain ⟨hc, pivot, hp, hdisjoint, hdet⟩ :=
    Qdb (fun i z => (w i z : ℝ)) control hind
  refine ⟨hc, pivot, hp, hdisjoint, ?_⟩
  intro hz
  apply hdet
  change ((Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j => w i (pivot j))).det = 0
  rw [← (Int.castRingHom ℝ).map_det, hz, map_zero]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qcc (n : ℕ) (hn : n ≠ 0) :
    n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc
    2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
      pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
lemma Qcd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℤ) (hz : z ≠ 0) :
    (P.filter (fun p : ℕ => (p : ℤ) ∣ z)).card ≤ Nat.log 2 z.natAbs := by
  apply (card_le_card ?_).trans (Qcc _ (by simpa using hz))
  intro p hp
  obtain ⟨hp, hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hP p hp, Int.natCast_dvd.mp hd, by simpa using hz⟩
namespace FiniteLaw
lemma QdN (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (μ : FiniteLaw P) (α : ℝ) (hα : 0 ≤ α) (hμ : ∀ p, μ.weight p ≤ α)
    (z : ℤ) (hz : z ≠ 0) :
    μ.probability (fun p => (p.val : ℤ) ∣ z) ≤ α * (Nat.log 2 z.natAbs : ℝ) := by
  classical
  let S : Finset P := univ.filter (fun p => (p.val : ℤ) ∣ z)
  have hc : S.card ≤ Nat.log 2 z.natAbs := by
    apply (card_le_card_of_injOn (fun p : P => p.val) ?_ ?_).trans
      (Qcd P hP z hz)
    · intro p hp
      exact mem_filter.mpr ⟨p.property, (mem_filter.mp hp).2⟩
    · intro p _ q _ hpq
      exact Subtype.ext hpq
  have heq : μ.probability (fun p => (p.val : ℤ) ∣ z) = ∑ p ∈ S, μ.weight p := by
    simp [probability, average, S, sum_filter]
  rw [heq]
  calc
    ∑ p ∈ S, μ.weight p ≤ ∑ _p ∈ S, α := sum_le_sum (fun p _ => hμ p)
    _ = α * S.card := by simp [mul_comm]
    _ ≤ α * (Nat.log 2 z.natAbs : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hα
theorem Qe0 {Y ι : Type*} [Fintype Y] [Fintype ι] [DecidableEq ι]
    (μ : FiniteLaw Y) (v : Y → ι → ℤ) (α β : ℝ) (hβ : 0 ≤ β)
    (hzero : ∀ S : Finset ι,
      μ.average (fun y => ∏ i ∈ S, if v y i = 0 then (1 : ℝ) else 0) ≤ α ^ S.card) :
    μ.average (fun y => ∏ i, if v y i = 0 then (1 : ℝ) else β) ≤
      (α + β) ^ Fintype.card ι := by
  classical
  calc
    _ ≤ μ.average (fun y => ∏ i, ((if v y i = 0 then (1 : ℝ) else 0) + β)) := by
      apply μ.average_mono
      intro y
      apply Finset.prod_le_prod
      · intro i _
        split_ifs <;> positivity
      · intro i _
        split_ifs <;> linarith
    _ = ∑ S : Finset ι, μ.average (fun y =>
        (∏ i ∈ S, if v y i = 0 then (1 : ℝ) else 0) * β ^ Sᶜ.card) := by
      simp_rw [Fintype.prod_add, prod_const]
      exact μ.average_sum _
    _ ≤ ∑ S : Finset ι, α ^ S.card * β ^ Sᶜ.card := by
      apply sum_le_sum
      intro S _
      rw [μ.Qbj]
      exact mul_le_mul_of_nonneg_right (hzero S) (pow_nonneg hβ _)
    _ = (α + β) ^ Fintype.card ι := by
      simpa only [prod_const, card_univ] using
        (Fintype.prod_add (fun _ : ι => α) (fun _ : ι => β)).symm
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Matrix
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
noncomputable def rationalRows (B : Matrix ι ι ℤ) (S : Finset ι) :
    (ι → ℚ) →ₗ[ℚ] (S → ℚ) :=
  LinearMap.pi (fun i : S => (LinearMap.proj i.val).comp
    (B.map (Int.castRingHom ℚ)).mulVecLin)
lemma Qd0 (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (S : Finset ι) :
    Function.Surjective (rationalRows B S) := by
  have hdet : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0
    rw [← (Int.castRingHom ℚ).map_det]
    change (B.det : ℚ) ≠ 0
    exact_mod_cast hB
  have hu : IsUnit (B.map (Int.castRingHom ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  intro z
  let w : ι → ℚ := fun i => if hi : i ∈ S then z ⟨i, hi⟩ else 0
  obtain ⟨x, hx⟩ := hsurj w
  refine ⟨x, ?_⟩
  ext i
  change ((B.map (Int.castRingHom ℚ)) *ᵥ x) i.val = z i
  rw [hx]
  simp [w, i.property]
omit [DecidableEq ι] in
lemma QdZ (B : Matrix ι ι ℤ) (S : Finset ι) (x y : ι → ℤ) :
    rationalRows B S (fun i => (x i : ℚ)) = rationalRows B S (fun i => (y i : ℚ)) ↔
      ∀ i ∈ S, (B *ᵥ (x - y)) i = 0 := by
  have hi (i : ι) :
      (((B *ᵥ (x - y)) i : ℤ) : ℚ) =
        ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (x j : ℚ))) i -
          ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (y j : ℚ))) i := by
    simp [Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib]
  constructor
  · intro h i hiS
    have hx := congrFun h ⟨i, hiS⟩
    change ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (x j : ℚ))) i =
      ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (y j : ℚ))) i at hx
    have hz : (((B *ᵥ (x - y)) i : ℤ) : ℚ) = 0 := by rw [hi, hx, sub_self]
    exact_mod_cast hz
  · intro h
    ext i
    change ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (x j : ℚ))) i.val =
      ((B.map (Int.castRingHom ℚ)) *ᵥ (fun j => (y j : ℚ))) i.val
    apply sub_eq_zero.mp
    rw [← hi i.val, h i.val i.property]
    simp
theorem FiniteLaw.QeZ
    (μ : ι → FiniteLaw A) (value : A → ℤ) (hvalue : Function.Injective value)
    (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (S : Finset ι) (y : ι → A)
    (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ i x, (μ i).weight x ≤ α) :
    (FiniteLaw.independent μ).probability (fun x =>
      ∀ i ∈ S, (B *ᵥ ((fun j => value (x j)) - (fun j => value (y j)))) i = 0) ≤
        α ^ S.card := by
  have hv : Function.Injective (fun a => (value a : ℚ)) :=
    Int.cast_injective.comp hvalue
  have h := FiniteLaw.QdR μ (fun a => (value a : ℚ)) hv
    (rationalRows B S) (Qd0 B hB S)
    (rationalRows B S (fun j => (value (y j) : ℚ))) α hα hatom
  simpa only [QdZ, Fintype.card_coe] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def primeDifference (P : Finset ℕ) (B : Matrix ι ι ℤ)
    (y z : ι → P) : ι → ℤ :=
  B *ᵥ ((fun j => ((y j).val : ℤ)) - (fun j => ((z j).val : ℤ)))
lemma Qb8 {A C : Type*} [Fintype A] [Fintype C]
    (μ : FiniteLaw A) (ν : FiniteLaw C) (E : A → C → Prop) :
    μ.average (fun x => ν.probability (E x)) =
      ν.average (fun y => μ.probability (fun x => E x y)) := by
  simp only [FiniteLaw.probability, FiniteLaw.average, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring
theorem QdX
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (f : (ι → P) → ι → ℤ)
    (M : ℕ) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ p, μ.weight p ≤ α)
    (hsize : ∀ y z : ι → P, ∀ i, (primeDifference P B y z i).natAbs ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ι => μ)
    (ν.average (fun c => ν.probability (fun y =>
      ∀ i, ((c i).val : ℤ) ∣ (B *ᵥ (fun j => ((y j).val : ℤ)) + f c) i))) ^ 2 ≤
        (α * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ι := by
  classical
  dsimp only
  let ν := FiniteLaw.independent (fun _ : ι => μ)
  let E (c y : ι → P) : Prop :=
    ∀ i, ((c i).val : ℤ) ∣ (B *ᵥ (fun j => ((y j).val : ℤ)) + f c) i
  let D (c y z : ι → P) : Prop := ∀ i, ((c i).val : ℤ) ∣ primeDifference P B y z i
  have hd (c y z : ι → P) (hy : E c y) (hz : E c z) : D c y z := by
    intro i
    have h := dvd_sub (hy i) (hz i)
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub, primeDifference, Matrix.mulVec_sub,
      Pi.sub_apply] using h
  have hs := FiniteLaw.QeJ ν ν E D hd
  have hreorder : ν.average (fun c => ν.average (fun y => ν.probability (D c y))) =
      (ν.product ν).average (fun yz => ν.probability (fun c => D c yz.1 yz.2)) := by
    rw [FiniteLaw.average_product, ν.average_comm]
    apply congrArg (ν.average)
    funext y
    exact Qb8 ν ν (fun c z => D c y z)
  rw [hreorder] at hs
  let β := α * (Nat.log 2 M : ℝ)
  have hβ : 0 ≤ β := mul_nonneg hα (Nat.cast_nonneg _)
  have hcontrols (y z : ι → P) :
      ν.probability (fun c => D c y z) ≤
        ∏ i, if primeDifference P B y z i = 0 then (1 : ℝ) else β := by
    rw [show ν.probability (fun c => D c y z) =
        ∏ i, μ.probability (fun p => (p.val : ℤ) ∣ primeDifference P B y z i) from
          FiniteLaw.Qbx (fun _ : ι => μ)
            (fun i p => (p.val : ℤ) ∣ primeDifference P B y z i)]
    apply Finset.prod_le_prod
    · intro i _
      exact μ.QbC _
    · intro i _
      by_cases hi : primeDifference P B y z i = 0
      · simp [hi, FiniteLaw.probability]
      · rw [if_neg hi]
        apply (FiniteLaw.QdN P hP μ α hα hatom _ hi).trans
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.log_mono_right (hsize y z i)) hα
  have hzero (S : Finset ι) :
      (ν.product ν).average (fun yz =>
        ∏ i ∈ S, if primeDifference P B yz.1 yz.2 i = 0 then (1 : ℝ) else 0) ≤ α ^ S.card := by
    rw [FiniteLaw.average_product, ν.average_comm]
    apply (ν.average_mono (g := fun _ => α ^ S.card) ?_).trans_eq (ν.average_const _)
    intro z
    have heq : ν.average (fun x =>
        ∏ i ∈ S, if primeDifference P B x z i = 0 then (1 : ℝ) else 0) =
        ν.probability (fun x => ∀ i ∈ S, primeDifference P B x z i = 0) := by
      unfold FiniteLaw.probability
      apply congrArg ν.average
      funext x
      by_cases hx : ∀ i ∈ S, primeDifference P B x z i = 0 <;>
        simp [Finset.prod_boole, hx]
    rw [heq]
    have hv : Function.Injective (fun p : P => (p.val : ℤ)) := by
      intro p q hpq
      apply Subtype.ext
      exact Int.ofNat_inj.mp hpq
    exact FiniteLaw.QeZ (fun _ : ι => μ)
      (fun p : P => (p.val : ℤ)) hv
      B hB S z α hα (fun _ => hatom)
  calc
    _ ≤ (ν.product ν).average (fun yz => ν.probability (fun c => D c yz.1 yz.2)) := hs
    _ ≤ (ν.product ν).average (fun yz =>
        ∏ i, if primeDifference P B yz.1 yz.2 i = 0 then (1 : ℝ) else β) :=
      (ν.product ν).average_mono (fun yz => hcontrols yz.1 yz.2)
    _ ≤ (α + β) ^ Fintype.card ι :=
      FiniteLaw.Qe0 (ν.product ν) (fun yz => primeDifference P B yz.1 yz.2)
        α β hβ hzero
    _ = _ := by congr 1; dsimp [β]; ring
theorem QdW
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (B : Matrix ι ι ℤ) (hB : B.det ≠ 0) (f : (ι → P) → ι → ℤ)
    (M : ℕ) (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ p, μ.weight p ≤ α)
    (hsize : ∀ y z : ι → P, ∀ i, (primeDifference P B y z i).natAbs ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ι => μ)
    ν.average (fun c => ν.probability (fun y =>
      ∀ i, ((c i).val : ℤ) ∣ (B *ᵥ (fun j => ((y j).val : ℤ)) + f c) i)) ≤
        Real.sqrt ((α * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ι) := by
  exact Real.le_sqrt_of_sq_le (QdX P hP μ B hB f M α hα hatom hsize)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Matrix
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
noncomputable def QaA (control pivot : ρ → α) : Finset α :=
  (Qal control ∪ Qal pivot)ᶜ
noncomputable def splitAssignment (control pivot : ρ → α) (base : α → ℤ)
    (c y : ρ → ℤ) : α → ℤ :=
  Function.extend control c (Function.extend pivot y base)
omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma QbJ (control pivot : ρ → α) (base : α → ℤ)
    (hc : Function.Injective control) (c y : ρ → ℤ) (i : ρ) :
    splitAssignment control pivot base c y (control i) = c i := by
  exact hc.extend_apply _ _ _
omit [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ] in
lemma QbL (control pivot : ρ → α) (base : α → ℤ)
    (hp : Function.Injective pivot) (hdisjoint : ∀ i j, pivot i ≠ control j)
    (c y : ρ → ℤ) (i : ρ) :
    splitAssignment control pivot base c y (pivot i) = y i := by
  unfold splitAssignment
  rw [Function.extend_apply' _ _ _ (by simpa only [not_exists] using fun j => (hdisjoint i j).symm)]
  exact hp.extend_apply _ _ _
omit [DecidableEq ρ] in
lemma QbK (control pivot : ρ → α) (base : α → ℤ)
    (c y : ρ → ℤ) {z : α} (hz : z ∈ QaA control pivot) :
    splitAssignment control pivot base c y z = base z := by
  classical
  have hz' : z ∉ Qal control ∧ z ∉ Qal pivot := by
    simpa only [QaA, mem_compl, mem_union, not_or] using hz
  have hc : ¬ ∃ i, control i = z := by simpa [Qal] using hz'.1
  have hp : ¬ ∃ i, pivot i = z := by simpa [Qal] using hz'.2
  simp only [splitAssignment, Function.extend_apply' _ _ _ hc,
    Function.extend_apply' _ _ _ hp]
omit [DecidableEq ρ] in
lemma Qer (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (f : α → ℤ) :
    (∑ z, f z) = (∑ j, f (pivot j)) + (∑ j, f (control j)) +
      ∑ z ∈ QaA control pivot, f z := by
  classical
  have hd : Disjoint (Qal control) (Qal pivot) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, heq⟩ := mem_image.mp hz'
    exact hdisjoint j i heq
  have hs := sum_add_sum_compl (Qal control ∪ Qal pivot) f
  rw [sum_union hd] at hs
  have hcontrol : (∑ z ∈ Qal control, f z) = ∑ j, f (control j) :=
    sum_image (fun _ _ _ _ hij => hc hij)
  have hpivot : (∑ z ∈ Qal pivot, f z) = ∑ j, f (pivot j) :=
    sum_image (fun _ _ _ _ hij => hp hij)
  rw [hcontrol, hpivot] at hs
  dsimp only [QaA]
  linarith only [hs]
omit [DecidableEq ρ] in
theorem Qec (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (base : α → ℤ) (c y : ρ → ℤ) (i : ρ) :
    (∑ z, w i z * splitAssignment control pivot base c y z) =
      ((fun i j => w i (pivot j)) *ᵥ y +
        (fun i j => w i (control j)) *ᵥ c +
        (fun i => ∑ z ∈ QaA control pivot, w i z * base z)) i := by
  rw [Qer control pivot hc hp hdisjoint]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct,
    QbL control pivot base hp hdisjoint,
    QbJ control pivot base hc]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [QbK control pivot base c y hz]
theorem Qeo
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (hdet : (Matrix.of fun i j => w i (pivot j)).det ≠ 0)
    (base : α → ℤ) (M : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ y z : ρ → P, ∀ i,
      (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ M) :
    let ν := FiniteLaw.independent (fun _ : ρ => μ)
    ν.average (fun c => ν.probability (fun y => ∀ i, ((c i).val : ℤ) ∣
      ∑ z, w i z * splitAssignment control pivot base
        (fun j => ((c j).val : ℤ)) (fun j => ((y j).val : ℤ)) z)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  let f (c : ρ → P) : ρ → ℤ :=
    (fun i j => w i (control j)) *ᵥ (fun j => ((c j).val : ℤ)) +
      (fun i => ∑ z ∈ QaA control pivot, w i z * base z)
  have h := QdW P hP μ (fun i j => w i (pivot j)) hdet
    f M a ha hatom hsize
  dsimp only at h ⊢
  convert! h using 1
  congr 1
  funext c
  congr 1
  funext y
  apply propext
  simp only [Qec w control pivot hc hp hdisjoint, f, Pi.add_apply,
    add_assoc]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Matrix
namespace FiniteLaw
variable {ι κ A : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A]
lemma Qc7 (e : ι ≃ κ) (μ : FiniteLaw A)
    (f : (κ → A) → ℝ) :
    (independent (fun _ : κ => μ)).average f =
      (independent (fun _ : ι => μ)).average (fun x => f (fun k => x (e.symm k))) := by
  let E : (ι → A) ≃ (κ → A) := Equiv.arrowCongr e (Equiv.refl A)
  calc
    _ = ∑ x : ι → A, (independent (fun _ : κ => μ)).weight (E x) * f (E x) :=
      (E.sum_comp (fun x => (independent (fun _ : κ => μ)).weight x * f x)).symm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      change (∏ k, μ.weight (x (e.symm k))) * f (fun k => x (e.symm k)) =
        (∏ i, μ.weight (x i)) * f (fun k => x (e.symm k))
      exact congrArg (fun r => r * f (fun k => x (e.symm k)))
        (e.symm.prod_comp (fun i => μ.weight (x i)))
lemma Qbv (μ : FiniteLaw A) (f : (ι ⊕ κ → A) → ℝ) :
    (independent (fun _ : ι ⊕ κ => μ)).average f =
      (independent (fun _ : ι => μ)).average (fun x =>
        (independent (fun _ : κ => μ)).average (fun y => f (Sum.elim x y))) := by
  let E := Equiv.sumArrowEquivProdArrow ι κ A
  calc
    _ = ∑ xy : (ι → A) × (κ → A),
        (independent (fun _ : ι ⊕ κ => μ)).weight (Sum.elim xy.1 xy.2) *
          f (Sum.elim xy.1 xy.2) :=
      (E.symm.sum_comp (fun x => (independent (fun _ : ι ⊕ κ => μ)).weight x * f x)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, independent, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr, average, mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
end FiniteLaw
variable {α ρ A : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
abbrev OutsideIndex (control pivot : ρ → α) := {z : α // z ∈ QaA control pivot}
def coordinateIndex (control pivot : ρ → α) : ρ ⊕ (ρ ⊕ OutsideIndex control pivot) → α :=
  Sum.elim control (Sum.elim pivot Subtype.val)
omit [DecidableEq ρ] in
lemma Qcw (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) :
    Function.Bijective (coordinateIndex control pivot) := by
  classical
  have hout (z : OutsideIndex control pivot) :
      (∀ i, (z : α) ≠ control i) ∧ (∀ i, (z : α) ≠ pivot i) := by
    have hz : (z : α) ∉ Qal control ∧ (z : α) ∉ Qal pivot := by
      simpa only [QaA, mem_compl, mem_union, not_or] using z.property
    constructor
    · intro i h
      exact hz.1 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
    · intro i h
      exact hz.2 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
  constructor
  · intro x y hxy
    rcases x with i | (i | z) <;> rcases y with j | (j | z')
    · exact congrArg Sum.inl (hc hxy)
    · exact False.elim (hdisjoint j i hxy.symm)
    · exact False.elim ((hout z').1 i hxy.symm)
    · exact False.elim (hdisjoint i j hxy)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hp hxy)
    · exact False.elim ((hout z').2 i hxy.symm)
    · exact False.elim ((hout z).1 j hxy)
    · exact False.elim ((hout z).2 j hxy)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hxy)
  · intro z
    by_cases hz : z ∈ Qal control
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact ⟨Sum.inl i, rfl⟩
    · by_cases hz' : z ∈ Qal pivot
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hz'
        exact ⟨Sum.inr (Sum.inl i), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨z, by simp [QaA, hz, hz']⟩), rfl⟩
noncomputable def coordinateEquiv (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) :
    ρ ⊕ (ρ ⊕ OutsideIndex control pivot) ≃ α :=
  Equiv.ofBijective (coordinateIndex control pivot) (Qcw control pivot hc hp hdisjoint)
noncomputable def QaM (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (base : OutsideIndex control pivot → A) (c y : ρ → A) : α → A :=
  fun z => Sum.elim c (Sum.elim y base) ((coordinateEquiv control pivot hc hp hdisjoint).symm z)
omit [DecidableEq ρ] in
lemma Qbo (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (base : OutsideIndex control pivot → A) (c y : ρ → A)
    (z : ρ ⊕ (ρ ⊕ OutsideIndex control pivot)) :
    QaM control pivot hc hp hdisjoint base c y
      (coordinateIndex control pivot z) = Sum.elim c (Sum.elim y base) z := by
  exact congrArg (Sum.elim c (Sum.elim y base))
    ((coordinateEquiv control pivot hc hp hdisjoint).symm_apply_apply z)
theorem Qda [Fintype A]
    (control pivot : ρ → α) (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (μ : FiniteLaw A) (f : (α → A) → ℝ) :
    (FiniteLaw.independent (fun _ : α => μ)).average f =
      (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
        (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
          (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
            f (QaM control pivot hc hp hdisjoint base c y)))) := by
  classical
  rw [FiniteLaw.Qc7 (coordinateEquiv control pivot hc hp hdisjoint)]
  rw [FiniteLaw.Qbv]
  simp_rw [FiniteLaw.Qbv]
  change (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
    (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
      (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
        f (QaM control pivot hc hp hdisjoint base c y)))) = _
  calc
    _ = (FiniteLaw.independent (fun _ : ρ => μ)).average (fun c =>
        (FiniteLaw.independent (fun _ : OutsideIndex control pivot => μ)).average (fun base =>
          (FiniteLaw.independent (fun _ : ρ => μ)).average (fun y =>
            f (QaM control pivot hc hp hdisjoint base c y)))) := by
      apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
      funext c
      exact FiniteLaw.average_comm _ _ _
    _ = _ := FiniteLaw.average_comm _ _ _
omit [DecidableEq ρ] in
lemma Qcv (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j) (value : A → ℤ)
    (base : OutsideIndex control pivot → A) (c y : ρ → A) :
    (fun z => value (QaM control pivot hc hp hdisjoint base c y z)) =
      splitAssignment control pivot
        (fun z => if hz : z ∈ QaA control pivot then value (base ⟨z, hz⟩) else 0)
        (fun i => value (c i)) (fun i => value (y i)) := by
  classical
  funext z
  obtain ⟨j, rfl⟩ := (coordinateEquiv control pivot hc hp hdisjoint).surjective z
  change value (QaM control pivot hc hp hdisjoint base c y
    (coordinateIndex control pivot j)) = _
  rw [Qbo]
  change _ = splitAssignment control pivot _ _ _ (coordinateIndex control pivot j)
  rcases j with i | (i | z)
  · change value (c i) = splitAssignment control pivot _ _ _ (control i)
    rw [QbJ control pivot _ hc]
  · change value (y i) = splitAssignment control pivot _ _ _ (pivot i)
    rw [QbL control pivot _ hp hdisjoint]
  · change value (base z) = splitAssignment control pivot _ _ _ (z : α)
    rw [QbK control pivot _ _ _ z.property]
    simp only [dite_true, z.property]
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
def QaE (S : Finset ι) (a x : ι → A) : ι → A := S.piecewise a x
noncomputable def mixedDifference (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (QaE S a x)
namespace FiniteLaw
end FiniteLaw
omit [Fintype A] [DecidableEq A] in
theorem QbP (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |mixedDifference a F x| ≤ 2 ^ Fintype.card ι := by
  unfold mixedDifference
  calc
    _ ≤ ∑ S : Finset ι, |(-1 : ℝ) ^ Sᶜ.card * F (QaE S a x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : Finset ι, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        hF (QaE S a x)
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
@[simp] lemma Qe1 (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement, forward, padding, tuple]
lemma QcI (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring
@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl
lemma QcH (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.QcI h)
end SignedStep
def Qad (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum
@[simp] lemma Qe7 (h : ℕ) : Qad h [] = 0 := rfl
@[simp] lemma Qa5 (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qad h (a :: w) = a.displacement h + Qad h w := rfl
@[simp] lemma QeR (h : ℕ) (u v : List SignedStep) :
    Qad h (u ++ v) = Qad h u + Qad h v := by
  simp [Qad]
def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip
@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl
@[simp] lemma Qea (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]
@[simp] lemma Qd9 (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]
@[simp] lemma Qe6 (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]
@[simp] lemma Qeb (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]
@[simp] lemma QeS (h : ℕ) (w : List SignedStep) :
    Qad h (reverseWord w) = -Qad h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def PositiveWord (h : ℕ) (x : ℤ) (w : List SignedStep) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.displacement h)) (fun _ => True) x
@[simp] lemma Qe5 (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial
@[simp] lemma QdE (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl
lemma QdD (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + Qad h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, QdE, ih, Qa5]
      simp only [add_assoc, and_assoc]
lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + Qad h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [Qea, QdD]
      constructor
      · simpa only [Qa5, add_assoc] using ih hw
      · have hav := a.QcH h x ha
        simpa [PositiveWord, Qa5, add_assoc] using hav
def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + Qad h u
lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + Qad h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [Qeb, Qd9] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (Qad h) huv
  simp only [QeS, QeR] at hsum ⊢
  omega
def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w
lemma QbG {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip
lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (QbG hv))
  · exact Or.inl (hu.trans (by simpa using QbG hv))
def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u
def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def Qbf (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j
def Qbd (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ Qbf w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ Qad h (w.drop a)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def QaC (h : ℕ) (w : List SignedStep) (i : ℕ) : ℤ :=
  ((w[i]?).map (SignedStep.displacement h)).getD 0
@[simp] lemma QeX (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    QaC h (a :: w) 0 = a.displacement h := rfl
@[simp] lemma QeW (h i : ℕ) (a : SignedStep) (w : List SignedStep) :
    QaC h (a :: w) (i + 1) = QaC h w i := rfl
lemma QeT (h : ℕ) (w : List SignedStep) (n : ℕ) :
    Qad h (w.take n) = ∑ i ∈ range n, QaC h w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      cases w with
      | nil => simp [QaC]
      | cons a w =>
          rw [List.take_succ_cons, Qa5, Finset.sum_range_succ']
          simp only [QeX, QeW, ih]
          ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma QeY (h : ℕ) (w : List SignedStep) (i : ℕ) (hi : i < w.length) :
    QaC h w i = w[i].displacement h := by
  simp [QaC, List.getElem?_eq_getElem hi]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι W A : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
noncomputable def Qa3 (I : W → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ∏ w : W, (1 - if I w x then 1 else 0)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Matrix
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
noncomputable def Qaz (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) (z : α) : ℤ :=
  ∑ a ∈ range n, if label a = z then t a else 0
lemma Qdg (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) (z : α) :
    (Qaz label t n z : ℝ) =
      formalDeparture label (fun a => (t a : ℝ)) n z := by
  classical
  simp [Qaz, formalDeparture, Pi.basisFun_apply, Pi.single_apply, eq_comm]
lemma Qdh (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) (value : α → ℤ) :
    (∑ z, Qaz label t n z * value z) =
      ∑ a ∈ range n, t a * value (label a) := by
  classical
  simp only [Qaz, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul, eq_comm]
noncomputable def Qau (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) (z : α) : ℤ :=
  Qaz label t (left i) z - Qaz label t (right i) z
omit [Fintype ρ] [DecidableEq ρ] in
lemma Qcl (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) :
    (fun z => (Qau label t left right i z : ℝ)) =
      formalDeparture label (fun a => (t a : ℝ)) (left i) -
        formalDeparture label (fun a => (t a : ℝ)) (right i) := by
  funext z
  simp only [Qau, Int.cast_sub, Qdg, Pi.sub_apply]
omit [Fintype ρ] [DecidableEq ρ] in
lemma Qcm (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) (value : α → ℤ) :
    (∑ z, Qau label t left right i z * value z) =
      (∑ a ∈ range (left i), t a * value (label a)) -
        ∑ a ∈ range (right i), t a * value (label a) := by
  simp only [Qau, sub_mul, sum_sub_distrib, Qdh]
omit [Fintype ρ] [DecidableEq ρ] in
theorem Qcs (h : ℕ) (word : List SignedStep)
    (base : ℤ) (label : ℕ → α) (t : ℕ → ℤ) (value : α → ℕ)
    (hstep : ∀ a < word.length, QaC h word a = t a * (value (label a) : ℤ))
    (left right : ρ → ℕ) (control : ρ → α)
    (hleft : ∀ i, left i ≤ word.length) (hright : ∀ i, right i ≤ word.length)
    (hlit : ∀ i, (value (control i) : ℤ) ∣ base + Qad h (word.take (left i)))
    (hrit : ∀ i, (value (control i) : ℤ) ∣ base + Qad h (word.take (right i)))
    (i : ρ) :
    (value (control i) : ℤ) ∣ ∑ z, Qau label t left right i z * (value z : ℤ) := by
  have heval (n : ℕ) (hn : n ≤ word.length) : Qad h (word.take n) =
      ∑ a ∈ range n, t a * (value (label a) : ℤ) := by
    rw [QeT]
    exact sum_congr rfl (fun a ha => hstep a ((mem_range.mp ha).trans_le hn))
  have hd := dvd_sub (hlit i) (hrit i)
  rw [add_sub_add_left_eq_sub, heval _ (hleft i), heval _ (hright i)] at hd
  simpa only [Qcm] using hd
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Matrix
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
theorem Qc1
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (w : ρ → α → ℤ) (control pivot : ρ → α)
    (hc : Function.Injective control) (hp : Function.Injective pivot)
    (hdisjoint : ∀ i j, pivot i ≠ control j)
    (hdet : (Matrix.of fun i j => w i (pivot j)).det ≠ 0)
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ y z : ρ → P, ∀ i,
      (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ M) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : ℤ) ∣ ∑ z, w i z * ((x z).val : ℤ)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  classical
  rw [FiniteLaw.probability, Qda control pivot hc hp hdisjoint]
  apply (FiniteLaw.average_mono _ (g := fun _ =>
    Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ)) ?_).trans_eq
      (FiniteLaw.average_const _ _)
  intro base
  let base' : α → ℤ := fun z =>
    if hz : z ∈ QaA control pivot then ((base ⟨z, hz⟩).val : ℤ) else 0
  have h := Qeo P hP μ w control pivot hc hp hdisjoint
    hdet base' M a ha hatom hsize
  dsimp only at h
  convert! h using 1
  apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
  funext c
  unfold FiniteLaw.probability
  apply congrArg (FiniteLaw.independent (fun _ : ρ => μ)).average
  funext y
  congr 1
  apply propext
  have heq := Qcv control pivot hc hp hdisjoint
    (fun p : P => (p.val : ℤ)) base c y
  simp_rw [show ∀ i,
      (QaM control pivot hc hp hdisjoint base c y (control i)) = c i from
    fun i => Qbo control pivot hc hp hdisjoint base c y (Sum.inl i)]
  exact Iff.of_eq (congrArg (fun x : α → ℤ =>
    ∀ i, ((c i).val : ℤ) ∣ ∑ z, w i z * x z) heq)
theorem Qdc
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (w : ρ → α → ℤ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim (fun i z => (w i z : ℝ))
      (fun i => Pi.basisFun ℝ α (control i))))
    (M : ℕ) (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (hsize : ∀ pivot : ρ → α, Function.Injective pivot →
      (∀ i j, pivot i ≠ control j) → ∀ y z : ρ → P, ∀ i,
      (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ M) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : ℤ) ∣ ∑ z, w i z * ((x z).val : ℤ)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 M : ℝ))) ^ Fintype.card ρ) := by
  obtain ⟨hc, pivot, hp, hd, hdet⟩ := Qdi w control hind
  exact Qc1 P hP μ w control pivot hc hp hd hdet M a ha hatom
    (hsize pivot hp hd)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Matrix
namespace SignedStep
end SignedStep
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
lemma Qby (label : ℕ → α) (t : ℕ → ℤ) (n : ℕ) :
    (∑ z, |Qaz label t n z|) ≤ ∑ a ∈ range n, |t a| := by
  calc
    _ ≤ ∑ z, ∑ a ∈ range n, |if label a = z then t a else 0| := by
      apply sum_le_sum
      intro z _
      exact abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      simp only [apply_ite abs, abs_zero]
      simp [eq_comm]
omit [Fintype ρ] [DecidableEq ρ] in
lemma Qcj (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (i : ρ) :
    (∑ z, |Qau label t left right i z|) ≤
      (∑ a ∈ range (left i), |t a|) + ∑ a ∈ range (right i), |t a| := by
  calc
    _ ≤ ∑ z, (|Qaz label t (left i) z| +
          |Qaz label t (right i) z|) := by
      apply sum_le_sum
      intro z _
      simpa only [Qau, sub_eq_add_neg, abs_neg] using
        abs_add_le (Qaz label t (left i) z)
          (-Qaz label t (right i) z)
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add (Qby label t (left i))
      (Qby label t (right i))
omit [Fintype ρ] [DecidableEq ρ] in
lemma Qck (label : ℕ → α) (t : ℕ → ℤ)
    (left right : ρ → ℕ) (N T : ℕ)
    (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, |t a| ≤ (T : ℤ)) (i : ρ) :
    (∑ z, |Qau label t left right i z|) ≤ (2 * N * T : ℕ) := by
  have hprefix (n : ℕ) (hn : n ≤ N) : (∑ a ∈ range n, |t a|) ≤ (N * T : ℕ) := by
    calc
      _ ≤ ∑ _a ∈ range n, (T : ℤ) :=
        sum_le_sum (fun a ha => ht a ((mem_range.mp ha).trans_le hn))
      _ = (n : ℤ) * T := by simp
      _ ≤ (N : ℤ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
      _ = _ := by simp
  have h := (Qcj label t left right i).trans
    (add_le_add (hprefix _ (hl i)) (hprefix _ (hr i)))
  convert! h using 1
  push_cast
  ring
omit [DecidableEq ρ] in
lemma QbQ (P : Finset ℕ) (Q : ℕ) (hQ : ∀ p ∈ P, p ≤ Q)
    (w : ρ → α → ℤ) (pivot : ρ → α) (hp : Function.Injective pivot)
    (B : ℕ) (hrow : ∀ i, (∑ z, |w i z|) ≤ (B : ℤ))
    (y z : ρ → P) (i : ρ) :
    |primeDifference P (fun i j => w i (pivot j)) y z i| ≤ (B * Q : ℕ) := by
  have hdelta (j : ρ) : |((y j).val : ℤ) - ((z j).val : ℤ)| ≤ (Q : ℤ) := by
    have hy : ((y j).val : ℤ) ≤ Q := by exact_mod_cast hQ _ (y j).property
    have hz : ((z j).val : ℤ) ≤ Q := by exact_mod_cast hQ _ (z j).property
    have hy0 : (0 : ℤ) ≤ (y j).val := Nat.cast_nonneg _
    have hz0 : (0 : ℤ) ≤ (z j).val := Nat.cast_nonneg _
    exact abs_le.mpr (by constructor <;> omega)
  have hpivot : (∑ j, |w i (pivot j)|) ≤ (B : ℤ) := by
    calc
      _ = ∑ a ∈ univ.image pivot, |w i a| := (sum_image (fun _ _ _ _ h => hp h)).symm
      _ ≤ ∑ a, |w i a| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := hrow i
  change |∑ j, w i (pivot j) * (((y j).val : ℤ) - ((z j).val : ℤ))| ≤ _
  calc
    _ ≤ ∑ j, |w i (pivot j) * (((y j).val : ℤ) - ((z j).val : ℤ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |w i (pivot j)| * (Q : ℤ) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hdelta j) (abs_nonneg _)
    _ = (∑ j, |w i (pivot j)|) * Q := (sum_mul univ _ _).symm
    _ ≤ (B : ℤ) * Q := mul_le_mul_of_nonneg_right hpivot (Nat.cast_nonneg _)
    _ = _ := by simp
omit [DecidableEq ρ] in
lemma QdG (P : Finset ℕ) (Q : ℕ) (hQ : ∀ p ∈ P, p ≤ Q)
    (w : ρ → α → ℤ) (pivot : ρ → α) (hp : Function.Injective pivot)
    (B : ℕ) (hrow : ∀ i, (∑ z, |w i z|) ≤ (B : ℤ))
    (y z : ρ → P) (i : ρ) :
    (primeDifference P (fun i j => w i (pivot j)) y z i).natAbs ≤ B * Q := by
  have h := QbQ P Q hQ w pivot hp B hrow y z i
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
theorem Qct
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (label : ℕ → α) (t : ℕ → ℤ) (left right : ρ → ℕ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label (fun a => (t a : ℝ)) (left i) -
        formalDeparture label (fun a => (t a : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (N T Q : ℕ) (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, |t a| ≤ (T : ℤ)) (hQ : ∀ p ∈ P, p ≤ Q)
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a) :
    (FiniteLaw.independent (fun _ : α => μ)).probability (fun x =>
      ∀ i, ((x (control i)).val : ℤ) ∣
        ∑ z, Qau label t left right i z * ((x z).val : ℤ)) ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (2 * N * T * Q) : ℝ))) ^ Fintype.card ρ) := by
  have hind' : LinearIndependent ℝ (Sum.elim
      (fun i z => (Qau label t left right i z : ℝ))
      (fun i => Pi.basisFun ℝ α (control i))) := by
    have heq : (fun i z => (Qau label t left right i z : ℝ)) =
        (fun i => formalDeparture label (fun a => (t a : ℝ)) (left i) -
          formalDeparture label (fun a => (t a : ℝ)) (right i)) := by
      funext i
      exact Qcl label t left right i
    rw [heq]
    exact hind
  apply Qdc P hP μ
    (Qau label t left right) control hind' (2 * N * T * Q) a ha hatom
  intro pivot hp _ y z i
  exact QdG P Q hQ (Qau label t left right)
    pivot hp (2 * N * T) (Qck label t left right N T hl hr ht) y z i
theorem Qc3
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (label : ℕ → α) (t : ℕ → ℤ) (left right : ρ → ℕ) (control : ρ → α)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label (fun a => (t a : ℝ)) (left i) -
        formalDeparture label (fun a => (t a : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (N T Q : ℕ) (hl : ∀ i, left i ≤ N) (hr : ∀ i, right i ≤ N)
    (ht : ∀ a < N, |t a| ≤ (T : ℤ)) (hQ : ∀ p ∈ P, p ≤ Q)
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (h : ℕ) (word : (α → P) → List SignedStep) (base : (α → P) → ℤ)
    (E : (α → P) → Prop)
    (hstep : ∀ x, E x → ∀ j < (word x).length,
      QaC h (word x) j = t j * ((x (label j)).val : ℤ))
    (hleft : ∀ x, E x → ∀ i, left i ≤ (word x).length)
    (hright : ∀ x, E x → ∀ i, right i ≤ (word x).length)
    (hlit : ∀ x, E x → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + Qad h ((word x).take (left i)))
    (hrit : ∀ x, E x → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + Qad h ((word x).take (right i))) :
    (FiniteLaw.independent (fun _ : α => μ)).probability E ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (2 * N * T * Q) : ℝ))) ^ Fintype.card ρ) := by
  classical
  have hE (x : α → P) (hx : E x) : ∀ i, ((x (control i)).val : ℤ) ∣
      ∑ z, Qau label t left right i z * ((x z).val : ℤ) :=
    Qcs h (word x) (base x) label t
      (fun z => (x z).val) (hstep x hx) left right control (hleft x hx) (hright x hx)
      (hlit x hx) (hrit x hx)
  apply le_trans ?_ (Qct P hP μ label t left right control
    hind N T Q hl hr ht hQ a ha hatom)
  unfold FiniteLaw.probability
  apply FiniteLaw.average_mono
  intro x
  by_cases hx : E x
  · simp [hx, hE x hx]
  · simp only [hx, ite_false]
    split_ifs <;> norm_num
end TPC
end OAI
namespace OAI
namespace TPC
structure Qaj (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ
namespace Qaj
variable {α : Type*}
def step (w : Qaj α) (value : α → ℕ) (j : ℕ) : SignedStep :=
  ⟨w.forward j,value (w.label j) * w.otherColumns j,w.padding j⟩
def word (w : Qaj α) (value : α → ℕ) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)
def coefficient (w : Qaj α) (h j : ℕ) : ℤ :=
  (if w.forward j then 1 else -1) * (h : ℤ) * w.padding j * w.otherColumns j
@[simp] lemma word_length (w : Qaj α) (value : α → ℕ) :
    (w.word value).length = w.length := by simp [word]
lemma displacement (w : Qaj α) (h : ℕ) (value : α → ℕ)
    (j : ℕ) (hj : j < w.length) :
    QaC h (w.word value) j = w.coefficient h j * value (w.label j) := by
  rw [QeY h (w.word value) j (by simpa using hj)]
  simp only [word, List.getElem_ofFn, step, SignedStep.displacement, SignedStep.forward, SignedStep.tuple, SignedStep.padding, coefficient, Nat.cast_mul]
  ring
lemma coefficient_abs (w : Qaj α) (h j : ℕ) :
    |w.coefficient h j| = (h : ℤ) * w.padding j * w.otherColumns j := by
  cases hb : w.forward j <;> simp [coefficient, hb, abs_mul]
lemma Qci (w : Qaj α) (h Q D : ℕ)
    (hq : ∀ j < w.length, w.padding j ≤ Q)
    (hd : ∀ j < w.length, w.otherColumns j ≤ D) :
    ∀ j < w.length, |w.coefficient h j| ≤ (h * Q * D : ℕ) := by
  intro j hj
  rw [coefficient_abs]
  exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left h (hq j hj)) (hd j hj)
theorem Qc5 [Fintype α] [DecidableEq α]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (w : Qaj α) (h Q D B : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (μ : FiniteLaw P)
    (hbound : ∀ p ∈ P, p ≤ B)
    (hq : ∀ j < w.length, w.padding j ≤ Q)
    (hd : ∀ j < w.length, w.otherColumns j ≤ D)
    (left right : ρ → ℕ) (control : ρ → α)
    (hl : ∀ i, left i ≤ w.length) (hr : ∀ i, right i ≤ w.length)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (left i) -
        formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (a : ℝ) (ha : 0 ≤ a) (hatom : ∀ p, μ.weight p ≤ a)
    (base : (α → P) → ℤ) (E : (α → P) → Prop)
    (hlit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      Qad h ((w.word (fun z => (x z).val)).take (left i)))
    (hrit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      Qad h ((w.word (fun z => (x z).val)).take (right i))) :
    (FiniteLaw.independent (fun _ : α => μ)).probability E ≤
      Real.sqrt ((a * (1 + (Nat.log 2 (2 * w.length * (h * Q * D) * B) : ℝ))) ^ Fintype.card ρ) := by
  apply Qc3 P hP μ w.label (w.coefficient h) left right control
    hind w.length (h * Q * D) B hl hr (w.Qci h Q D hq hd) hbound a ha hatom
    h (fun x => w.word (fun z => (x z).val)) base E
  · intro x _ j hj
    exact w.displacement h _ j (by simpa using hj)
  · intro x _ i
    simpa using hl i
  · intro x _ i
    simpa using hr i
  · exact hlit
  · exact hrit
end Qaj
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
@[simp] lemma Qbs (t : BinaryTree V) : (forestNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [forestNodes, hl, hr]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
universe u
lemma Qbt {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) :
    t.numNodes = Fintype.card V := by
  rw [← Qbs]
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
@[simp] lemma QcZ (f : V → W) (t : BinaryTree V) :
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
    rw [QcZ, Qbt d.tree d.nodup d.cover]
    simpa only [Fintype.card_fin] using d.vertex_bound⟩
def index (d : ForestPathData N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(forestNodes d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [Qbs, Qbt d.tree d.nodup d.cover,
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
abbrev Qbc (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : Qbc pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))
abbrev QbO (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : Qbc pairs s //
    MinimalWord (Qbd h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
noncomputable def QaJ (S : Finset ι) (a : ι → A)
    (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  mixedDifference (fun i : S => a i)
    (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i)
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma Qeg (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |QaJ S a F x| ≤ 2 ^ S.card := by
  simpa only [QaJ, Fintype.card_coe] using
    QbP (fun i : S => a i)
      (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
      (fun z => hF _) (fun i : S => x i)
namespace FiniteLaw
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qab (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
noncomputable def QaT (P : Finset ℕ) (hV : 0 < Qab P) : FiniteLaw P where
  weight p := (p.val : ℝ)⁻¹ / Qab P
  nonneg p := div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hV.le
  total := by
    rw [← sum_div]
    exact div_self hV.ne'
lemma QdH (P : Finset ℕ) (hV : 0 < Qab P)
    (H : ℕ) (hH : 0 < H) (hlo : ∀ p ∈ P, H ≤ p) (p : P) :
    (QaT P hV).weight p ≤ (Qab P * H)⁻¹ := by
  have hp : (H : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hlo _ p.property
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  calc
    _ ≤ (H : ℝ)⁻¹ / Qab P :=
      div_le_div_of_nonneg_right (inv_anti₀ hH' hp) hV.le
    _ = _ := by rw [div_eq_mul_inv, mul_inv_rev]
variable {α : Type*} [Fintype α] [DecidableEq α]
lemma QdI (P : Finset ℕ) (hV : 0 < Qab P)
    (x : α → P) :
    Qab P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => QaT P hV)).weight x =
      ∏ z, ((x z).val : ℝ)⁻¹ := by
  change Qab P ^ Fintype.card α *
    (∏ z, ((x z).val : ℝ)⁻¹ / Qab P) = _
  rw [prod_div_distrib]
  simp only [prod_const, card_univ]
  exact mul_div_cancel₀ _ (pow_ne_zero _ hV.ne')
lemma QdJ (P : Finset ℕ) (hV : 0 < Qab P)
    (E : (α → P) → Prop) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) =
      Qab P ^ Fintype.card α *
        (FiniteLaw.independent (fun _ : α => QaT P hV)).probability E := by
  classical
  simp only [FiniteLaw.probability, FiniteLaw.average, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : E x
  · simp only [hx, ite_true, mul_one]
    exact (QdI P hV x).symm
  · simp only [hx, ite_false, mul_zero]
lemma QdK (P : Finset ℕ) (hV : 0 < Qab P)
    (E : (α → P) → Prop) (B : ℝ)
    (hB : (FiniteLaw.independent (fun _ : α => QaT P hV)).probability E ≤ B) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      Qab P ^ Fintype.card α * B := by
  rw [QdJ P hV E]
  exact mul_le_mul_of_nonneg_left hB (pow_nonneg hV.le _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def QaS (lit unlit : ℕ) : ℕ :=
  unlit + if lit = 0 then 0 else 1
def QaI (lit unlit : ℕ) : ℕ :=
  QaS lit unlit - 1
lemma Qdk (lit unlit : ℕ) (hm : 2 ≤ lit + unlit) :
    1 ≤ QaS lit unlit := by
  unfold QaS
  split_ifs <;> omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def Qao (label : τ → ι) (i : ι) : Finset τ :=
  univ.filter (fun t => label t = i)
def litOccurrences (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qao label i).filter (fun t => lit t = true)
def Qaw (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qao label i).filter (fun t => lit t = false)
omit [Fintype ι] in
lemma lit_unlit_count (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (litOccurrences label lit i).card + (Qaw label lit i).card =
      (Qao label i).card := by
  have he : Qaw label lit i =
      (Qao label i).filter (fun t => ¬lit t = true) := by
    ext t
    simp [Qaw]
  rw [litOccurrences, he]
  exact card_filter_add_card_filter_not (s := Qao label i) (fun t => lit t = true)
def singletonLabels (label : τ → ι) : Finset ι :=
  univ.filter (fun i => (Qao label i).card = 1)
def Qai (label : τ → ι) : Finset ι :=
  univ.filter (fun i => 2 ≤ (Qao label i).card)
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
lemma Qdj (L : Finset τ) (label : τ → ι) (target : τ → A)
    (base : ι → A) (hL : LitConsistent L label target) (t : τ) (ht : t ∈ L) :
    litForcedTarget L label target base (label t) = target t := by
  classical
  have hex : ∃ u ∈ L, label u = label t := ⟨t, ht, rfl⟩
  simp only [litForcedTarget, dif_pos hex]
  exact hL _ (Classical.choose_spec hex).1 t ht (Classical.choose_spec hex).2
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qaq (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]
@[simp] lemma QbN (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B)
    (x : Fin B) (hx : x.val < p) :
    (Qaq B p hp hpB).weight x = (p : ℝ)⁻¹ := by
  simp [Qaq, hx]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma FiniteLaw.QbB {A : Type*} [Fintype A]
    (μ : FiniteLaw A) {E F : A → Prop} (h : ∀ x, E x → F x) :
    μ.probability E ≤ μ.probability F := by
  apply μ.average_mono
  intro x
  by_cases he : E x
  · simp only [if_pos he, if_pos (h x he), le_refl]
  · simp only [if_neg he]
    split_ifs <;> norm_num
theorem QeK (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (r : ZMod p) :
    (Qaq B p hp hpB).probability
      (fun x => (x.val : ZMod p) = r) = (p : ℝ)⁻¹ := by
  classical
  let : NeZero p := ⟨hp.ne'⟩
  let : DecidableEq (ZMod p) := fun _ _ => Classical.propDecidable _
  let a : Fin B := ⟨r.val, r.val_lt.trans_le hpB⟩
  have ha : a.val < p := r.val_lt
  have har : (a.val : ZMod p) = r := ZMod.natCast_zmod_val r
  have hterm (x : Fin B) :
      (Qaq B p hp hpB).weight x *
        (if (x.val : ZMod p) = r then (1 : ℝ) else 0) =
      if x = a then (p : ℝ)⁻¹ else 0 := by
    by_cases hx : x = a
    · subst x
      simp only [QbN B p hp hpB a ha, har, ite_true, mul_one]
    · by_cases hxp : x.val < p
      · have hxr : (x.val : ZMod p) ≠ r := by
          intro he
          have hv := congrArg ZMod.val he
          rw [ZMod.val_natCast_of_lt hxp] at hv
          exact hx (Fin.ext hv)
        simp only [QbN B p hp hpB x hxp, if_neg hxr,
          mul_zero, if_neg hx]
      · simp only [Qaq, if_neg hxp, zero_mul, if_neg hx]
  unfold FiniteLaw.probability FiniteLaw.average
  dsimp only
  calc
    _ = ∑ x : Fin B, if x = a then (p : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl (fun x _ => hterm x)
    _ = _ := by simp
def Qac (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
lemma Qdp (w : List SignedStep) (p : ℕ) :
    p ∈ Qac w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [Qac, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
abbrev Qbg (n N : ℕ) (ι : Type*) :=
  ι × ι × Fin n × Fin (N + 1) × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)
structure QaG (n N : ℕ) (ι : Type*) where
  mode : Fin 4
  chosen : Finset (Fin n)
  slot : chosen → Qbg n N ι
noncomputable def Qa4 {n N : ℕ} {ι : Type*} (d : QaG n N ι) :
    Fin 4 × (Fin n → Option (Qbg n N ι)) := by
  classical
  exact (d.mode, fun i => if hi : i ∈ d.chosen then some (d.slot ⟨i, hi⟩) else none)
lemma QeQ (n N : ℕ) (ι : Type*) :
    Function.Injective (@Qa4 n N ι) := by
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
        simp [Qa4, h, h'] at hi
    · by_cases h' : i ∈ chosen'
      · exfalso
        simp [Qa4, h, h'] at hi
      · exact iff_of_false h h'
  subst mode'
  subst chosen'
  congr 1
  funext i
  have hi := congrFun hfun i.val
  simpa [Qa4, i.property] using hi
instance (n N : ℕ) (ι : Type*) [Finite ι] : Finite (QaG n N ι) :=
  Finite.of_injective _ (QeQ n N ι)
noncomputable instance (n N : ℕ) (ι : Type*) [Fintype ι] :
    Fintype (QaG n N ι) := Fintype.ofFinite _
end TPC
end OAI
namespace OAI
namespace TPC
namespace QaG
variable {n N : ℕ} {ι : Type*} [DecidableEq ι]
abbrev control (d : QaG n N ι) (i : d.chosen) : ι := (d.slot i).2.1
abbrev left (d : QaG n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.1
abbrev right (d : QaG n N ι) (i : d.chosen) : Fin (N + 1) := (d.slot i).2.2.2.2.1
end QaG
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
  (a.forward, QaL a.prime ∅, a.row, a.isPadding)
lemma Qbk (a : PrimeSlotData R N) (i j : Fin N) :
    a.code.2.1 i = a.code.2.1 j ↔ a.prime i = a.prime j :=
  Qbn a.prime ∅ i j
lemma QaV (a : PrimeSlotData R N) (i : Fin N) :
    a.prime (a.code.2.1 i) = a.prime i :=
  QaW a.prime ∅ i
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
lemma QdF (a : PrimeSlotData R N) :
    a.code.primeData (fun c => a.prime c.val) = a := by
  cases a with
  | mk forward row isPadding prime =>
      unfold primeData PrimeSlotData.code
      congr 1
      funext i
      exact QaW prime ∅ i
lemma Qdt (a : PrimeSlotData R N) :
    a.code.numericalWord (fun c => a.prime c.val) = a.word := by
  exact congrArg PrimeSlotData.word (QdF a)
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
lemma Qba {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :
    (∑ x : ι → P, ∏ i, ((x i).val : ℝ)⁻¹) = Qab P ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, Qab] using
    (Fintype.prod_sum (fun (_ : ι) (p : P) => (p.val : ℝ)⁻¹)).symm
lemma Qd2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : S → ℕ) (b : {i // i ∉ S} → ℕ) :
    (∏ i, ((joinCoordinates S a b i : ℕ) : ℝ)⁻¹) =
      (∏ i : S, (a i : ℝ)⁻¹) * ∏ i : {i // i ∉ S}, (b i : ℝ)⁻¹ := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
  simp only [Qa1, Qbz]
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
noncomputable def Qak {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : ℝ :=
  ∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹
lemma Qbm {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : 0 ≤ Qak w := by
  unfold Qak
  positivity
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
private def cyclicIndex (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩
private lemma cyclicIndex_val {R : ℕ} (hR : 0 < R) (t : Fin R) :
    cyclicIndex R hR t.val = t := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt t.isLt
def columnTuple {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R) : ℕ := ∏ j, (w j i).val
def columnTupleWord {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (forward : Fin R → Bool) (padding : Fin R → ℕ) :
    List SignedStep := List.ofFn (fun i => ⟨forward i, columnTuple w i, padding i⟩)
noncomputable def Qaf {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : Qaj (P j) where
  length := R
  label t := w j (cyclicIndex R hR t)
  forward t := forward (cyclicIndex R hR t)
  padding t := padding (cyclicIndex R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val
lemma Qbb {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (i : Fin R) :
    (Qaf w hR forward padding j).label i.val = w j i := by
  simp only [Qaf, cyclicIndex_val]
lemma Qcq {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R) (j : Fin J) :
    (w j i).val * (∏ l ∈ univ.erase j, (w l i).val) = columnTuple w i := by
  exact mul_prod_erase univ (fun l => (w l i).val) (mem_univ j)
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
lemma QcX (value : (i : α) → P i → ℕ)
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
lemma QbH {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma QaX {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors = univ.image (fun j => (w j i).val) := by
  exact QcX (fun _ p => p.val)
    (fun j p => hprime j _ p.property) (fun j => w j i)
    (QbH (fun j => w j i) hdisjoint)
lemma Qcr {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Squarefree (columnTuple w i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro j _ l _ hne
    change IsRelPrime (w j i).val (w l i).val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hprime j _ (w j i).property)
      (hprime l _ (w l i).property)).mpr
      (fun he => hne (QbH (fun j => w j i) hdisjoint he))
  · intro j _
    exact (hprime j _ (w j i).property).squarefree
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
theorem QbV (w : Fin R → SignedStep) (J M : ℕ)
    (hJ : ∀ i, (w i).tuple.primeFactors.card ≤ J)
    (hM : ∀ i, (w i).padding.primeFactors.card ≤ M) :
    Fintype.card (ActualPrimeSlot w) ≤ R * (J + M) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ i : Fin R, ((w i).tuple.primeFactors.card + (w i).padding.primeFactors.card) := by
      simp only [Fintype.card_sum, Fintype.card_coe]
    _ ≤ ∑ _i : Fin R, (J + M) := sum_le_sum (fun i _ => Nat.add_le_add (hJ i) (hM i))
    _ = _ := by simp
noncomputable def Qay (w : Fin R → SignedStep) :
    ActualPrimeSlot w ≃ Fin (Fintype.card (ActualPrimeSlot w)) :=
  Fintype.equivFin (ActualPrimeSlot w)
noncomputable def Qah (w : Fin R → SignedStep) :
    PrimeSlotData R (Fintype.card (ActualPrimeSlot w)) where
  forward i := (w i).forward
  row j := ((Qay w).symm j).1
  isPadding j := actualSlotKind w ((Qay w).symm j)
  prime j := actualSlotPrime w ((Qay w).symm j)
lemma Qb0 (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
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
lemma Qbh (w : Fin R → SignedStep) (i : Fin R) (b : Bool)
    (ht : Squarefree (w i).tuple) (hq : Squarefree (w i).padding) :
    (Qah w).factor i b = if b then (w i).padding else (w i).tuple := by
  have he := (Qay w).symm.prod_comp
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
      dsimp only [Qah]
      congr 1
    _ = _ := Qb0 w i b ht hq
theorem QbU (w : Fin R → SignedStep)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding) :
    (Qah w).word = List.ofFn w := by
  unfold PrimeSlotData.word
  congr 1
  funext i
  rw [Qbh w i false (ht i) (hq i),
    Qbh w i true (ht i) (hq i)]
  cases he : w i
  simp [Qah, he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace PrimeSlotData
variable {R N : ℕ}
lemma Qbl (a : PrimeSlotData R N) :
    Function.Injective (fun z : a.code.usedClasses => a.prime z.val) := by
  intro z t h
  obtain ⟨i, _, hi⟩ := mem_image.mp z.property
  obtain ⟨j, _, hj⟩ := mem_image.mp t.property
  apply Subtype.ext
  rw [← hi, ← hj]
  apply (a.Qbk i j).mpr
  have he : a.prime (a.code.2.1 i) = a.prime (a.code.2.1 j) := by
    simpa only [hi, hj] using h
  exact (a.QaV i).symm.trans (he.trans
    (a.QaV j))
lemma Qch (a : PrimeSlotData R N) :
    (univ.image (fun z : a.code.usedClasses => a.prime z.val)) = univ.image a.prime := by
  ext p
  constructor
  · rintro hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨z.val, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a.code.classAt i, mem_univ _, a.QaV i⟩
lemma Qcf (a : PrimeSlotData R N)
    (hk : ∀ i j, a.prime i = a.prime j → a.isPadding i = a.isPadding j) :
    a.code.KindConsistent := by
  intro j
  exact hk _ _ (a.QaV j)
lemma Qcg (a : PrimeSlotData R N)
    (hi : ∀ i j, a.row i = a.row j → a.isPadding i = a.isPadding j →
      a.prime i = a.prime j → i = j) : a.code.RowInjective := by
  intro r b i hi' j hj' he
  have hir := (mem_filter.mp hi').2
  have hjr := (mem_filter.mp hj').2
  exact hi i j (hir.1.trans hjr.1.symm) (hir.2.trans hjr.2.symm)
    ((a.Qbk i j).mp he)
end PrimeSlotData
variable {R : ℕ}
lemma QbZ (w : Fin R → SignedStep) (s t : ActualPrimeSlot w)
    (hr : s.1 = t.1) (hk : actualSlotKind w s = actualSlotKind w t)
    (hp : actualSlotPrime w s = actualSlotPrime w t) : s = t := by
  rcases s with ⟨i, p | p⟩ <;> rcases t with ⟨j, q | q⟩ <;> cases hr
  · congr 2
    exact Subtype.ext hp
  · cases hk
  · cases hk
  · congr 2
    exact Subtype.ext hp
lemma Qb1 (w : Fin R → SignedStep)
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
theorem QbR (w : Fin R → SignedStep)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (Qah w).code.KindConsistent := by
  apply PrimeSlotData.Qcf
  intro i j hp
  exact Qb1 w hd _ _ hp
theorem QbS (w : Fin R → SignedStep) :
    (Qah w).code.RowInjective := by
  apply PrimeSlotData.Qcg
  intro i j hr hk hp
  apply (Qay w).symm.injective
  exact QbZ w _ _ hr hk hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {R : ℕ}
lemma QbY (w : Fin R → SignedStep) (P : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = false) : actualSlotPrime w s ∈ P := by
  rcases s with ⟨i, p | p⟩
  · exact hP i p.property
  · cases hs
lemma QbX (w : Fin R → SignedStep) (Q : Finset ℕ)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) (s : ActualPrimeSlot w)
    (hs : actualSlotKind w s = true) : actualSlotPrime w s ∈ Q := by
  rcases s with ⟨i, p | p⟩
  · cases hs
  · exact hQ i p.property
lemma QbT (w : Fin R → SignedStep) :
    univ.image (Qah w).prime = univ.image (actualSlotPrime w) := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨(Qay w).symm i, mem_univ _, rfl⟩
  · rintro hp
    obtain ⟨s, _, rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨Qay w s, mem_univ _, ?_⟩
    change actualSlotPrime w ((Qay w).symm (Qay w s)) = _
    rw [Equiv.symm_apply_apply]
lemma QbW (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    Qac (List.ofFn w) = univ.image (actualSlotPrime w) := by
  ext p
  simp only [Qac, mem_biUnion, List.mem_toFinset, List.mem_ofFn]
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
theorem Qb3 (w : Fin R → SignedStep)
    (ht : ∀ i, (w i).tuple ≠ 0) (hq : ∀ i, (w i).padding ≠ 0) :
    (∏ z : (Qah w).code.usedClasses,
      ((Qah w).prime z.val : ℝ)⁻¹) =
      ∏ p ∈ Qac (List.ofFn w), (p : ℝ)⁻¹ := by
  rw [QbW w ht hq, ← QbT]
  rw [← PrimeSlotData.Qch, prod_image]
  exact fun z _ t _ h => (Qah w).Qbl h
theorem Qb2 (w : Fin R → SignedStep) (P Q : Finset ℕ)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q) :
    ∃ a : (Qah w).code.tupleClasses → P,
      ∃ b : {z : (Qah w).code.usedClasses //
        z ∉ (Qah w).code.tupleClasses} → Q,
      joinCoordinates (Qah w).code.tupleClasses
        (fun z => (a z).val) (fun z => (b z).val) =
          fun z => (Qah w).prime z.val := by
  let c := (Qah w).code
  have htuple (z : c.tupleClasses) : (Qah w).prime z.val.val ∈ P := by
    apply QbY w P hP
      ((Qay w).symm z.val.val)
    exact (mem_filter.mp z.property).2
  have hpadding (z : {z : c.usedClasses // z ∉ c.tupleClasses}) :
      (Qah w).prime z.val.val ∈ Q := by
    apply QbX w Q hQ
      ((Qay w).symm z.val.val)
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
abbrev Qas (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)
namespace Qas
variable {R T : ℕ} {P Q : Finset ℕ}
def decode (e : Qas R T P Q) : List SignedStep :=
  e.2.1.numericalWord (joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val))
noncomputable def weight (e : Qas R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
lemma weight_nonneg (e : Qas R T P Q) : 0 ≤ e.weight := by
  unfold weight
  exact prod_nonneg (fun _ _ => by positivity)
theorem covers (w : Fin R → SignedStep)
    (hT : Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ i, Squarefree (w i).tuple) (hq : ∀ i, Squarefree (w i).padding)
    (hP : ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hQ : ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    ∃ e : Qas R T P Q, e.decode = List.ofFn w ∧
      e.2.1.KindConsistent ∧ e.2.1.RowInjective ∧
      Function.Injective (fun z => (e.2.2.1 z).val) ∧
      e.weight = ∏ p ∈ Qac (List.ofFn w), (p : ℝ)⁻¹ := by
  obtain ⟨a, b, hab⟩ := Qb2 w P Q hP hQ
  let c := (Qah w).code
  let e : Qas R T P Q :=
    ⟨⟨Fintype.card (ActualPrimeSlot w), by omega⟩, c, a, b⟩
  refine ⟨e, ?_, QbR w hd,
    QbS w, ?_, ?_⟩
  · change c.numericalWord (joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val)) = _
    rw [hab, CrudeWordCode.Qdt]
    exact QbU w ht hq
  · have ha (z : c.tupleClasses) : (a z).val = (Qah w).prime z.val.val := by
      have hz := congrFun hab z.val
      simpa only [Qa1] using hz
    intro u v huv
    apply Subtype.ext
    apply (Qah w).Qbl
    change (Qah w).prime u.val.val = (Qah w).prime v.val.val
    exact (ha u).symm.trans (huv.trans (ha v))
  · change (∏ z : c.usedClasses, ((joinCoordinates c.tupleClasses
      (fun z => (a z).val) (fun z => (b z).val) z : ℕ) : ℝ)⁻¹) = _
    rw [hab]
    exact Qb3 w (fun i => (ht i).ne_zero) (fun i => (hq i).ne_zero)
end Qas
theorem QcY {W C : Type*} [DecidableEq W] [Fintype C]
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
namespace TPC.Qaj
open Finset
open scoped Classical
variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
theorem Qd1
    (w : Qaj α) (h Q D B H : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hV : 0 < Qab P) (hH : 0 < H)
    (hlo : ∀ p ∈ P, H ≤ p) (hbound : ∀ p ∈ P, p ≤ B)
    (hq : ∀ j < w.length, w.padding j ≤ Q)
    (hd : ∀ j < w.length, w.otherColumns j ≤ D)
    (left right : ρ → ℕ) (control : ρ → α)
    (hl : ∀ i, left i ≤ w.length) (hr : ∀ i, right i ≤ w.length)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (left i) -
        formalDeparture w.label (fun j => (w.coefficient h j : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ α (control i))))
    (base : (α → P) → ℤ) (E : (α → P) → Prop)
    (hlit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      Qad h ((w.word (fun z => (x z).val)).take (left i)))
    (hrit : ∀ x, E x → ∀ i, ((x (control i)).val : ℤ) ∣ base x +
      Qad h ((w.word (fun z => (x z).val)).take (right i))) :
    (∑ x : α → P, if E x then ∏ z, ((x z).val : ℝ)⁻¹ else 0) ≤
      Qab P ^ Fintype.card α *
        Real.sqrt (((Qab P * H)⁻¹ *
          (1 + (Nat.log 2 (2 * w.length * (h * Q * D) * B) : ℝ))) ^ Fintype.card ρ) := by
  apply QdK P hV E
  exact w.Qc5 h Q D B P hP (QaT P hV)
    hbound hq hd left right control hl hr hind (Qab P * H)⁻¹
    (by positivity) (QdH P hV H hH hlo) base E hlit hrit
end TPC.Qaj
end OAI
namespace OAI
namespace TPC
open Filter
lemma sqrt_pow_le_exp (β u : ℝ) (r : ℕ) (hβ : 0 ≤ β) (hbound : β ≤ Real.exp u) :
    Real.sqrt (β ^ r) ≤ Real.exp (u * r / 2) := by
  calc
    _ ≤ Real.sqrt ((Real.exp u) ^ r) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hβ hbound r)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_half]; congr 1; ring
lemma Qd3 (V H T D : ℝ) (M : ℕ)
    (hV : 1 ≤ V) (hH : Real.exp T ≤ H)
    (hM : 1 + (Nat.log 2 M : ℝ) ≤ Real.exp D) :
    (V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ)) ≤ Real.exp (D - T) := by
  have hHp : 0 < H := (Real.exp_pos T).trans_le hH
  have hVH : Real.exp T ≤ V * H := by
    exact hH.trans (by nlinarith)
  have hi : (V * H)⁻¹ ≤ Real.exp (-T) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos T) hVH
  calc
    _ ≤ Real.exp (-T) * Real.exp D :=
      mul_le_mul hi hM (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
lemma Qdq (M : ℕ) (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hM : (M : ℝ) ≤ Real.exp (A * L)) :
    (Nat.log 2 M : ℝ) ≤ A * L / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hzero : M = 0
  · simp only [hzero, Nat.log_zero_right, Nat.cast_zero]
    positivity
  have hMp : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hlog := Real.log_le_log hMp hM
  rw [Real.log_exp] at hlog
  apply (Real.natLog_le_logb M 2).trans
  exact div_le_div_of_nonneg_right hlog hlog2.le
lemma QcR (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, (M : ℝ) ≤ Real.exp (A * L) →
      1 + (Nat.log 2 M : ℝ) ≤ Real.exp (2 * Real.log L) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (1 + A / Real.log 2)] with L hL hlarge
  intro M hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Qdq M A L hA (by linarith) hM
  have heq : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add,
      Real.exp_log (by linarith : 0 < L)]
    ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ L by linarith)
  have hA' : 0 ≤ A / Real.log 2 := div_nonneg hA hlog2.le
  have hlog' : (Nat.log 2 M : ℝ) ≤ (A / Real.log 2) * L := by
    convert! hlog using 1; ring
  nlinarith
lemma QcK (h : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ R Q D B : ℕ,
      (R : ℝ) ≤ 2 * L → (Q : ℝ) ≤ Real.exp (100 * L + 1) →
      (D : ℝ) ≤ Real.exp (2 * L) → (B : ℝ) ≤ Real.exp L →
      ((2 * R * (h * Q * D) * B : ℕ) : ℝ) ≤ Real.exp (105 * L) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 * h * Real.exp 1)] with L hL hlarge
  intro R Q D B hR hQ hD hB
  have hconst : 4 * h * Real.exp 1 ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L]
  have hlinear : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  calc
    _ ≤ 2 * (2 * L) * ((h : ℝ) * Real.exp (100 * L + 1) * Real.exp (2 * L)) * Real.exp L := by
      push_cast
      gcongr
    _ = (4 * h * Real.exp 1) * L *
        (Real.exp (100 * L) * Real.exp (2 * L) * Real.exp L) := by
      rw [Real.exp_add]
      ring
    _ = (4 * h * Real.exp 1) * L * Real.exp (103 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp L * Real.exp L * Real.exp (103 * L) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
lemma Qbp (C : ℝ) (hC : 0 ≤ C) :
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
lemma QcQ :
    ∀ᶠ L : ℝ in atTop,
      L ^ (1 / 50 : ℝ) / 2 ≤ (⌊L ^ (1 / 50 : ℝ)⌋₊ : ℝ) ∧
        (⌊L ^ (1 / 50 : ℝ)⌋₊ : ℝ) ≤ L := by
  have hr := (tendsto_rpow_atTop (show 0 < (1 / 50 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 1, hr] with L hL hr
  have hpos : 0 ≤ L ^ (1 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hfloor := Nat.lt_floor_add_one (L ^ (1 / 50 : ℝ))
  constructor
  · linarith
  · exact (Nat.floor_le hpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 50 : ℝ) ≤ 1 by norm_num))
theorem QcL (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℕ,
      L ^ (1 / 50 : ℝ) / 2 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (C * L * (Real.log L) ^ 2) *
        Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) ≤
          Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Qbp (2 * C) (by positivity)] with L hL hlog hsmall
  intro r hrlo hrhi
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp : L ^ (1 / 50 : ℝ) * L ^ (199 / 200 : ℝ) = L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hnegative := mul_le_mul_of_nonneg_right hrlo
    (show 0 ≤ L ^ (199 / 200 : ℝ) by positivity)
  have hpositive := mul_le_mul_of_nonneg_left hrhi (show 0 ≤ C * Real.log L by positivity)
  have hlog : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hover := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C * L by positivity)
  have hpositive' : C * Real.log L * r ≤ C * L * (Real.log L) ^ 2 := by
    calc
      _ ≤ C * Real.log L * L := hpositive
      _ = C * L * Real.log L := by ring
      _ ≤ _ := hover
  calc
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        Real.exp ((C * Real.log L - L ^ (199 / 200 : ℝ)) * r / 2) :=
      mul_le_mul_of_nonneg_left (sqrt_pow_le_exp _ _ r (by positivity) le_rfl) (by positivity)
    _ = Real.exp (C * L * (Real.log L) ^ 2 +
        (C * Real.log L - L ^ (199 / 200 : ℝ)) * r / 2) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [div_mul_eq_mul_div, hp] at hnegative
      nlinarith [Real.rpow_nonneg hLp.le (203 / 200 : ℝ)]
theorem QcM (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r M : ℕ) (V H cost total : ℝ),
      L ^ (1 / 50 : ℝ) / 2 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      1 ≤ V → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      1 + (Nat.log 2 M : ℝ) ≤ Real.exp (C * Real.log L) →
      0 ≤ cost → cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * Real.sqrt (((V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ))) ^ r) →
      total ≤ Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [QcL C hC] with L hL
  intro r M V H cost total hrlo hrhi hV hH hM hcost hcost' htotal
  have hbase := Qd3 V H (L ^ (199 / 200 : ℝ))
    (C * Real.log L) M hV hH hM
  have hVp : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hs : Real.sqrt (((V * H)⁻¹ * (1 + (Nat.log 2 M : ℝ))) ^ r) ≤
      Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hbase r)
  apply htotal.trans
  calc
    _ ≤ cost * Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
      mul_le_mul_of_nonneg_left hs hcost
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        Real.sqrt ((Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r) :=
      mul_le_mul_of_nonneg_right hcost' (Real.sqrt_nonneg _)
    _ ≤ _ := hL r hrlo hrhi
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
namespace CrudeWordCode
variable {R N : ℕ}
lemma QeD (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} =
        Fintype.card c.usedClasses := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le (fun z => z ∈ c.tupleClasses))
lemma Qce (c : CrudeWordCode R N R) :
    Fintype.card c.tupleClasses +
      Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} ≤ N := by
  rw [c.QeD]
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
    _ ≤ A ^ N := pow_le_pow_right₀ hA c.Qce
end CrudeWordCode
lemma Qek (s : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hlog : 1 ≤ Real.log L) : Real.log L ≤ s * (Real.log L) ^ 2 := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (sq_nonneg (Real.log L))]
lemma Qel (s k : ℕ) (L : ℝ) (hs : 1 ≤ s)
    (hL : 0 < L) (hlog : 1 ≤ Real.log L) :
    L ^ k ≤ Real.exp ((k : ℝ) * s * (Real.log L) ^ 2) := by
  calc
    _ = Real.exp ((k : ℝ) * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log hL]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (Qek s L hs hlog)
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      nlinarith
lemma Qej (R N s : ℕ) (L C : ℝ)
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
  apply (Qcb R N R).trans
  apply Real.exp_le_exp.mpr
  nlinarith
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure Qag (h J M : ℕ) where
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
namespace Qag
variable {h J M : ℕ} (F : Qag h J M)
lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp
noncomputable def residueLaw (B : ℕ) (hB : ∀ p ∈ F.P ∪ F.Q, p ≤ B) :
    FiniteLaw (↥(F.P ∪ F.Q) → Fin B) :=
  FiniteLaw.independent (fun p => Qaq B p.val (F.prime p).pos (hB _ p.property))
end Qag
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaP {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + Qad h (w.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (P Q : Finset ℕ) :
    (∑ a : S → P, ∑ b : {i // i ∉ S} → Q,
      ∏ i, ((joinCoordinates S (fun z => (a z).val) (fun z => (b z).val) i : ℕ) : ℝ)⁻¹) =
      Qab P ^ Fintype.card S *
        Qab Q ^ Fintype.card {i // i ∉ S} := by
  simp only [Qd2]
  calc
    _ = (∑ a : S → P, ∏ i, ((a i).val : ℝ)⁻¹) *
        (∑ b : {i // i ∉ S} → Q, ∏ i, ((b i).val : ℝ)⁻¹) := by
      exact (sum_mul_sum _ _ _ _).symm
    _ = _ := by rw [Qba, Qba]
lemma QdM (R T : ℕ) (P Q : Finset ℕ) :
    (∑ e : Qas R T P Q, e.weight) =
      ∑ n : Fin (T + 1), ∑ c : CrudeWordCode R n.val R,
        Qab P ^ Fintype.card c.tupleClasses *
          Qab Q ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses} := by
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
  exact Qen c.tupleClasses P Q
theorem QdL (R T : ℕ) (P Q : Finset ℕ) (U : ℝ)
    (hU : 1 ≤ U) (hP : Qab P ≤ U) (hQ : Qab Q ≤ U) :
    (∑ e : Qas R T P Q, e.weight) ≤
      (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  rw [QdM, sum_mul]
  apply sum_le_sum
  intro n _
  calc
    _ ≤ ∑ _c : CrudeWordCode R n.val R, U ^ T := by
      apply sum_le_sum
      intro c _
      exact (c.class_mass_le (by unfold Qab; positivity)
        (by unfold Qab; positivity) hP hQ hU).trans
        (pow_le_pow_right₀ hU (by omega))
    _ = _ := by simp
theorem Qdu (R T : ℕ) (P Q : Finset ℕ)
    (F : Finset (Fin R → SignedStep)) (weight : List SignedStep → ℝ) (W U : ℝ)
    (hW : 0 ≤ W) (hU : 1 ≤ U)
    (hP : Qab P ≤ U) (hQ : Qab Q ≤ U)
    (hweight : ∀ w ∈ F, weight (List.ofFn w) ≤ W)
    (hT : ∀ w ∈ F, Fintype.card (ActualPrimeSlot w) ≤ T)
    (ht : ∀ w ∈ F, ∀ i, Squarefree (w i).tuple)
    (hq : ∀ w ∈ F, ∀ i, Squarefree (w i).padding)
    (htP : ∀ w ∈ F, ∀ i, (w i).tuple.primeFactors ⊆ P)
    (hqQ : ∀ w ∈ F, ∀ i, (w i).padding.primeFactors ⊆ Q)
    (hd : ∀ w ∈ F, ∀ i j, Disjoint (w i).tuple.primeFactors (w j).padding.primeFactors) :
    (∑ w ∈ F, weight (List.ofFn w) *
      ∏ p ∈ Qac (List.ofFn w), (p : ℝ)⁻¹) ≤
      W * (∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T := by
  let mass (w : List SignedStep) := ∏ p ∈ Qac w, (p : ℝ)⁻¹
  have hcover : ∀ w ∈ F.image List.ofFn, ∃ e : Qas R T P Q,
      e.decode = w ∧ weight w * mass w ≤ W * e.weight := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨e, he, _, _, _, hmass⟩ := Qas.covers w (hT w hw)
      (ht w hw) (hq w hw) (htP w hw) (hqQ w hw) (hd w hw)
    refine ⟨e, he, ?_⟩
    rw [hmass]
    exact mul_le_mul_of_nonneg_right (hweight w hw) (by dsimp [mass]; positivity)
  calc
    _ = ∑ w ∈ F.image List.ofFn, weight w * mass w := by
      rw [sum_image (fun _ _ _ _ he => List.ofFn_injective he)]
    _ ≤ ∑ e : Qas R T P Q, W * e.weight :=
      QcY (F.image List.ofFn) Qas.decode
        (fun w => weight w * mass w) (fun e => W * e.weight)
        (fun e => mul_nonneg hW e.weight_nonneg) hcover
    _ = W * ∑ e : Qas R T P Q, e.weight := (mul_sum _ _ _).symm
    _ ≤ W * ((∑ n : Fin (T + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ T) :=
      mul_le_mul_of_nonneg_left (QdL R T P Q U hU hP hQ) hW
    _ = _ := by ring
theorem QcB (R T b : ℕ)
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
    exact Qej R n.val R L C hlog le_rfl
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
          simpa using Qel R 2 L hR hL hlog)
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
open scoped Classical
def QaF {n : ℕ} (main : List SignedStep) (word : Fin n → List SignedStep) :
    List SignedStep := main ++ (List.ofFn word).flatten
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) : Finset ι :=
  univ.filter (fun i => i ∉ S ∧ ∃ j, p i ∈ Qac (word j))
def Qbe {ι : Type*} {n : ℕ} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ (j : Fin n) (k : Fin (word j).length),
    p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment j + Qad h ((word j).take k.val) : ℤ) : ZMod (p i))
theorem Qd8 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n B h : ℕ) (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (word : Fin n → List SignedStep) (attachment : Fin n → ℤ) :
    (FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))).probability
      (Qbe p S h B word attachment) ≤
      ∏ i ∈ QaQ p S word, (p i : ℝ)⁻¹ := by
  let E (i : ι) (v : Fin B) : Prop := i ∉ S →
    ∀ (j : Fin n) (k : Fin (word j).length),
      p i ∈ (((word j).get k).padding * ((word j).get k).tuple).primeFactors →
        (v.val : ZMod (p i)) =
          -((attachment j + Qad h ((word j).take k.val) : ℤ) : ZMod (p i))
  change (FiniteLaw.independent _).probability (fun x => ∀ i, E i (x i)) ≤ _
  rw [FiniteLaw.Qbx]
  unfold QaQ
  rw [prod_filter]
  apply Finset.prod_le_prod
  · intro i _
    exact FiniteLaw.QbC _ _
  · intro i _
    by_cases hi : i ∉ S ∧ ∃ j, p i ∈ Qac (word j)
    · rw [if_pos hi]
      obtain ⟨j, hj⟩ := hi.2
      obtain ⟨k, hk⟩ := (Qdp (word j) (p i)).mp hj
      exact ((Qaq B (p i) (hp i) (hpB i)).QbB
        (fun v hv => hv hi.1 j k hk)).trans_eq (QeK B (p i) (hp i) (hpB i) _)
    · rw [if_neg hi]
      exact FiniteLaw.QdQ _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qd4 {ι : Type*} [DecidableEq ι] (M W : Finset ι) (weight : ι → ℝ) :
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
lemma Qc0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    QaQ p S word =
      (univ.filter (fun i => ∃ j, p i ∈ Qac (word j))) \ S := by
  ext i
  simp only [QaQ, mem_filter, mem_univ, true_and, mem_sdiff]
  tauto
theorem Qdn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (p : ι → ℕ) (S : Finset ι) (word : Fin n → List SignedStep) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
        (∏ i ∈ QaQ p S word, (p i : ℝ)⁻¹) =
      ∏ i ∈ S ∪ univ.filter (fun i => ∃ j, p i ∈ Qac (word j)),
        (p i : ℝ)⁻¹ := by
  rw [Qc0]
  exact Qd4 _ _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeU (v w : List SignedStep) :
    Qac (v ++ w) =
      Qac v ∪ Qac w := by
  simp only [Qac, List.toFinset_append, union_biUnion]
lemma QbE {n : ℕ} (main : List SignedStep)
    (word : Fin n → List SignedStep) :
    Qac (QaF main word) =
      Qac main ∪ univ.biUnion (fun j => Qac (word j)) := by
  rw [QaF, QeU]
  congr 1
  ext p
  simp only [Qac, mem_biUnion, List.mem_toFinset,
    List.mem_flatten, List.mem_ofFn, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨_, ⟨i, rfl⟩, ha⟩, hp⟩
    exact ⟨i, a, ha, hp⟩
  · rintro ⟨i, a, ha, hp⟩
    exact ⟨a, ⟨word i, ⟨i, rfl⟩, ha⟩, hp⟩
lemma Qcy {ι : Type*} [Fintype ι] [DecidableEq ι]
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
def Qat {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (S : Finset ι)
    (h B : ℕ) (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ i, i ∉ S → ∀ k : Fin main.length,
    p i ∈ ((main.get k).padding * (main.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) = -((Qad h (main.take k.val) : ℤ) : ZMod (p i))
theorem QeH {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep) (word : Fin n → List SignedStep)
    (attachment : Fin n → ℤ)
    (hS : ∀ i ∈ S, p i ∈ Qac main)
    (hcover : ∀ q ∈ Qac (QaF main word), ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))).probability
        (fun x => Qat p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, QaP p h (word j) (attachment j) B y) ≤
      ∏ q ∈ Qac (QaF main word), (q : ℝ)⁻¹ := by
  let words : Fin (n + 1) → List SignedStep := Fin.cases main word
  let atts : Fin (n + 1) → ℤ := Fin.cases 0 attachment
  have hmono :
      (FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))).probability
        (fun x => Qat p S h B main x ∧
          ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
            ∀ j, QaP p h (word j) (attachment j) B y) ≤
      (FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))).probability
        (Qbe p S h B words atts) := by
    apply FiniteLaw.QbB
    rintro x ⟨hm, y, hy, hw⟩ i hi j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [words, atts, Fin.cases_zero, zero_add] using hm i hi
    · intro k hk
      rw [← hy i hi]
      exact hw j k i hk
  have hb := hmono.trans (Qd8 (n + 1) B h p hp hpB S words atts)
  apply (mul_le_mul_of_nonneg_left hb (prod_nonneg (fun _ _ => by positivity))).trans_eq
  rw [Qdn]
  have hw (q : ℕ) : (∃ j, q ∈ Qac (words j)) ↔
      q ∈ Qac (QaF main word) := by
    rw [QbE, mem_union, mem_biUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine Fin.cases ?_ (fun i => ?_) j hj
      · exact fun hj => Or.inl hj
      · exact fun hj => Or.inr ⟨i, mem_univ _, hj⟩
    · rintro (hm | ⟨j, _, hj⟩)
      · exact ⟨0, hm⟩
      · exact ⟨j.succ, hj⟩
  have he : S ∪ univ.filter (fun i => ∃ j, p i ∈ Qac (words j)) =
      univ.filter (fun i => p i ∈ Qac (QaF main word)) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, hw]
    constructor
    · rintro (hi | hi)
      · rw [QbE]
        exact mem_union_left _ (hS i hi)
      · exact hi
    · intro hi
      exact Or.inr hi
  rw [he]
  exact Qcy p hinj _ hcover
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeP {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) : |Qa3 I x| ≤ 1 := by
  unfold Qa3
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
noncomputable def Qbi {h J M : ℕ}
    (F : Qag h J M) (s B D : ℕ) (main : List SignedStep)
    (x : ↥(F.P ∪ F.Q) → Fin B) : ℝ :=
  Qa3
    (fun a : Fin (D + 1) × QbO F.pairs h s => fun z => decide
      (QaP (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (Qad h (main.take (min a.1.val main.length))) B z)) x
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
lemma QdS (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ S, θ (label t)) = ∏ i, θ i ^ (S.filter (fun t => label t = i)).card := by
  rw [← prod_fiberwise' S label θ]
  simp only [prod_const]
omit [Fintype ι] in
lemma Qdo (S : Finset τ) (label : τ → ι) (i : ι) :
    i ∈ S.image label ↔ 0 < (S.filter (fun t => label t = i)).card := by
  rw [card_pos, filter_nonempty_iff]
  exact mem_image
lemma QbA (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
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
  have hi := Qdo S label i
  by_cases hc : (S.filter (fun t => label t = i)).card = 0
  · have hn : i ∉ S.image label := by simpa [hc] using hi
    simp [hc, hn]
  · have hm : i ∈ S.image label := hi.mpr (Nat.pos_of_ne_zero hc)
    simp [hc, hm]
lemma QcD (L U : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ U, θ (label t)) * (∏ i ∈ L.image label, θ i) =
      ∏ i, θ i ^ QaS
        (L.filter (fun t => label t = i)).card (U.filter (fun t => label t = i)).card := by
  rw [QdS, QbA, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def QaN (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ Qai label ∧ lit t = true)
def QaO (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ Qai label ∧ lit t = false)
lemma Qdr (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (QaN label lit).filter (fun t => label t = i) =
      if i ∈ Qai label then litOccurrences label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ Qai label <;>
    simp [QaN, litOccurrences, Qao, ht, hi]
lemma Qds (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (QaO label lit).filter (fun t => label t = i) =
      if i ∈ Qai label then Qaw label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ Qai label <;>
    simp [QaO, Qaw, Qao, ht, hi]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
noncomputable def QaD (p : ι → ℕ) (S : Finset ι)
    (L U : Finset τ) (label : τ → ι) : ℝ :=
  (∏ t ∈ U, (p (label t) : ℝ)⁻¹) *
    (∏ i ∈ L.image label, (p i : ℝ)⁻¹) * (∏ i ∈ S, (p i : ℝ)⁻¹)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ A : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def singletonSlots (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ singletonLabels label)
def Qae (label : τ → ι) : Finset τ :=
  univ.filter (fun t => label t ∈ Qai label)
lemma Qem (label : τ → ι) (i : singletonLabels label) :
    ∃ t, label t = i.val := by
  have hc := (mem_filter.mp i.property).2
  have hn : (Qao label i.val).Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hn
  exact ⟨t, (mem_filter.mp ht).2⟩
noncomputable def QbI (label : τ → ι) (i : singletonLabels label) : τ :=
  Classical.choose (Qem label i)
noncomputable def singletonTarget (label : τ → ι) (target : τ → A) (base : ι → A) : ι → A :=
  fun i => if hi : i ∈ singletonLabels label
    then target (QbI label ⟨i, hi⟩) else base i
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma Qbr (S : Finset ι) (θ : ι → ℝ) (e : ι → ℕ) :
    (∏ i ∈ S, θ i ^ e i) = ∏ i, θ i ^ (if i ∈ S then e i else 0) := by
  calc
    _ = ∏ i, if i ∈ S then θ i ^ e i else 1 := by
      rw [← prod_filter]
      simp
    _ = _ := by
      apply prod_congr rfl
      intro i _
      split_ifs <;> simp
theorem Qdv (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) :
    (∏ t ∈ QaO label lit, (p (label t))⁻¹) *
      (∏ i ∈ (QaN label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) =
        (∏ i ∈ univ.image label, (p i)⁻¹) *
          ∏ i ∈ Qai label, (p i)⁻¹ ^
            QaI (litOccurrences label lit i).card
              (Qaw label lit i).card := by
  rw [QcD (QaN label lit)
    (QaO label lit) label (fun i => (p i)⁻¹)]
  have hs : (∏ i ∈ singletonLabels label, (p i)⁻¹) =
      ∏ i, (p i)⁻¹ ^ (if i ∈ singletonLabels label then 1 else 0) := by
    simpa only [pow_one] using
      Qbr (singletonLabels label) (fun i => (p i)⁻¹) (fun _ => 1)
  rw [hs, QbA univ label (fun i => (p i)⁻¹),
    Qbr (Qai label) (fun i => (p i)⁻¹)
      (fun i => QaI (litOccurrences label lit i).card
        (Qaw label lit i).card), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_add]
  congr 1
  rw [Qdr, Qds]
  by_cases hn : i ∈ Qai label
  · have hc := (mem_filter.mp hn).2
    have hm := lit_unlit_count label lit i
    have hp := Qdk (litOccurrences label lit i).card
      (Qaw label lit i).card (by omega)
    have hns : i ∉ singletonLabels label := by
      simp only [singletonLabels, mem_filter, mem_univ, true_and]
      omega
    simp only [if_pos hn, if_neg hns, add_zero,
      QaI]
    have hz : (univ.filter (fun t => label t = i)).card ≠ 0 := by
      change (Qao label i).card ≠ 0
      omega
    simp only [if_neg hz]
    omega
  · have hc : (Qao label i).card < 2 := by
      simpa only [Qai, mem_filter, mem_univ, true_and, not_le] using hn
    simp only [if_neg hn, card_empty, QaS, ↓reduceIte,
      add_zero, zero_add]
    by_cases hzero : (Qao label i).card = 0
    · have hns : i ∉ singletonLabels label := by
        simp [singletonLabels, hzero]
      simp only [if_neg hns]
      change 0 = if (Qao label i).card = 0 then 0 else 1
      rw [if_pos hzero]
    · have hone : (Qao label i).card = 1 := by omega
      have hss : i ∈ singletonLabels label := by simp [singletonLabels, hone]
      simp only [if_pos hss]
      change 1 = if (Qao label i).card = 0 then 0 else 1
      rw [if_neg hzero]
noncomputable def designationLit (U : Finset τ) (t : τ) : Bool := decide (t ∉ U)
lemma QcF (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ Qae label) :
    QaO label (designationLit U) = U := by
  ext t
  simp only [QaO, mem_filter, mem_univ, true_and, designationLit,
    decide_eq_false_iff_not, not_not]
  constructor
  · exact And.right
  · intro ht
    exact ⟨(mem_filter.mp (hU ht)).2, ht⟩
lemma QcE (label : τ → ι) (U : Finset τ) :
    QaN label (designationLit U) = Qae label \ U := by
  ext t
  simp [QaN, Qae, designationLit, and_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) : Fin B :=
  letI : NeZero p := ⟨hp.ne'⟩
  ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def perfectRows {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) : Finset (Fin R) :=
  ((singletonSlots label ∪ U).image Prod.fst)ᶜ
theorem perfectRows_lit {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J))
    (i : Fin R) (hi : i ∈ perfectRows label U) (j : Fin J) :
    (i, j) ∈ Qae label \ U := by
  have hnot : (i, j) ∉ singletonSlots label ∪ U := by
    intro h
    exact (mem_compl.mp hi) (mem_image.mpr ⟨(i, j), h, rfl⟩)
  have hs : label (i, j) ∉ singletonLabels label := by
    intro h
    exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hp : 0 < (Qao label (label (i, j))).card :=
    card_pos.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · simp only [singletonLabels, Qai, mem_filter, mem_univ, true_and] at hs ⊢
    omega
  · exact fun hu => hnot (mem_union_right _ hu)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def QaK {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).padding.primeFactors →
    ((x i).val : ZMod (p i)) = -((Qad h (main.take k.val) : ℤ) : ZMod (p i))
theorem Qdm {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (S : Finset ι) (h B : ℕ) (main : List SignedStep) (x : ι → Fin B)
    (hpad : ∀ t ∈ main, t.padding ≠ 0) (htuple : ∀ t ∈ main, t.tuple ≠ 0)
    (hcover : ∀ (k : Fin main.length) i, p i ∈ (main.get k).tuple.primeFactors → i ∈ S)
    (hx : QaK p h B main x) : Qat p S h B main x := by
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
    (w : Qaj α) (hn : 0 < w.length) (h : ℕ)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length) (r : ℕ) : Prop :=
  ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
    ¬LinearIndependent ℝ (pairFamily (QaR
      (fun i : perfect.erase cut => w.label i.val.val)
      (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qap {R : ℕ} (q : Fin R → ℕ) : Finset ℕ :=
  univ.biUnion (fun i => (q i).primeFactors)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaB {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : Finset ℕ :=
  univ.biUnion (fun j => (univ.image (w j)).image Subtype.val)
lemma Qa7 {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (p : ℕ) :
    p ∈ QaB w ↔ ∃ j i, (w j i).val = p := by
  simp only [QaB, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, q, ⟨i, rfl⟩, rfl⟩
    exact ⟨j, i, rfl⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨j, w j i, ⟨i, rfl⟩, rfl⟩
lemma Qex {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∏ p ∈ QaB w, (p : ℝ)⁻¹) = Qak w := by
  unfold QaB Qak
  rw [prod_biUnion]
  · apply prod_congr rfl
    intro j _
    rw [prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  · intro j _ l _ hjl
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    obtain ⟨b, _, hab⟩ := mem_image.mp hq
    exact disjoint_left.mp (hdisjoint j l (Ne.symm hjl)) a.property (hab ▸ b.property)
lemma QbM {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (hq : ∀ i, q i ≠ 0) :
    Qac (columnTupleWord w forward q) =
      QaB w ∪ Qap q := by
  ext p
  have ht (i : Fin R) : columnTuple w i ≠ 0 :=
    (Qcr w i hprime hdisjoint).ne_zero
  simp only [Qac, columnTupleWord, mem_biUnion, List.mem_toFinset,
    List.mem_ofFn, mem_union, Qa7, Qap, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    rw [Nat.primeFactors_mul (hq i) (ht i), mem_union] at hp
    rcases hp with hp | hp
    · exact Or.inr ⟨i, hp⟩
    · rw [QaX w i hprime hdisjoint] at hp
      obtain ⟨j, _, hj⟩ := mem_image.mp hp
      exact Or.inl ⟨j, i, hj⟩
  · rintro (⟨j, i, rfl⟩ | ⟨i, hp⟩)
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      apply Or.inr
      rw [QaX w i hprime hdisjoint]
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
    · refine ⟨⟨forward i, columnTuple w i, q i⟩, ⟨i, rfl⟩, ?_⟩
      rw [Nat.primeFactors_mul (hq i) (ht i), mem_union]
      exact Or.inl hp
lemma Qey {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) (hq : ∀ i, q i ≠ 0)
    (hsep : Disjoint (QaB w) (Qap q)) :
    Qak w * (∏ p ∈ Qap q, (p : ℝ)⁻¹) =
      ∏ p ∈ Qac (columnTupleWord w forward q), (p : ℝ)⁻¹ := by
  rw [QbM w forward q hprime hdisjoint hq, prod_union hsep,
    Qex w hdisjoint]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (c : ι) :
    c ∈ univ.image label ↔ p c ∈ QaB w := by
  rw [Qa7]
  constructor
  · rintro hc
    obtain ⟨⟨i, j⟩, _, hc⟩ := mem_image.mp hc
    exact ⟨j, i, (hlabel i j).symm.trans (congrArg p hc)⟩
  · rintro ⟨j, i, hi⟩
    exact mem_image.mpr ⟨(i, j), mem_univ _, hinj ((hlabel i j).trans hi)⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QcG {τ : Type*} (d₁ d₂ : DecidableEq τ) (S U : Finset τ) :
    @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₁) S U =
      @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₂) S U := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl
theorem Qc2 {ι τ : Type*}
    [Fintype ι] [Fintype τ] [DecidableEq ι]
    (label : τ → ι) (U : Finset τ) (hU : U ⊆ Qae label)
    (p : ι → ℕ) (H : ℝ) (hH : 0 < H)
    (hp : ∀ i ∈ Qai label, H ≤ p i) :
    QaD p (singletonLabels label) (Qae label \ U) U label ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^
        (∑ i ∈ Qai label,
          QaI (litOccurrences label (designationLit U) i).card
            (Qaw label (designationLit U) i).card) := by
  have he : QaD p (singletonLabels label) (Qae label \ U) U label =
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
        ∏ i ∈ Qai label, (p i : ℝ)⁻¹ ^
          QaI (litOccurrences label (designationLit U) i).card
            (Qaw label (designationLit U) i).card := by
    simpa only [QcF label U hU, QcE, QaD] using
      Qdv label (designationLit U) (fun i => (p i : ℝ))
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
noncomputable def QaU {h J M R B : ℕ}
    (data : Qag h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (t : Fin R × Fin J) : Fin B :=
  forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
    (Qad h (word.take t.1.val))
noncomputable def QbD {h J M R B : ℕ}
    (data : Qag h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin R × Fin J))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  QaJ (singletonLabels label)
    (singletonTarget label (QaU data hB word label) base)
    (fun y => Qbi data s B D word
      (QaE ((Qae label \ U).image label)
        (litForcedTarget (Qae label \ U) label
          (QaU data hB word label) base) y)) x
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qax {h J M R B : ℕ}
    (data : Qag h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
  if LitConsistent (Qae label \ U) label (QaU data hB word label) then
    QaD (fun p : ↥(data.P ∪ data.Q) => p.val)
      (singletonLabels label) (Qae label \ U) U label *
        (data.residueLaw B hB).average
          (fun x => weight x * |QbD data hB s D word label base U x|)
  else 0
lemma QdT {h J M R B : ℕ}
    (data : Qag h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (U : Finset (Fin R × Fin J)) :
    0 ≤ Qax data hB s D word label base weight U := by
  unfold Qax
  split_ifs
  · apply mul_nonneg
    · unfold QaD
      positivity
    · exact (data.residueLaw B hB).average_nonneg (fun x => mul_nonneg (hw x) (abs_nonneg _))
  · exact le_rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qa6 {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (w : Qaa J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs) :
    ∀ a ∈ columnTupleWord w forward padding, (a.tuple, a.padding) ∈ data.pairs := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hpairs i
lemma Qag.supplied_word_support_subset {h J M : ℕ}
    (data : Qag h J M) (word : List SignedStep)
    (hpairs : ∀ a ∈ word, (a.tuple, a.padding) ∈ data.pairs) :
    Qac word ⊆ data.P ∪ data.Q := by
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_biUnion.mp hp
  have hpair := hpairs a (List.mem_toFinset.mp ha)
  rw [Nat.primeFactors_mul (data.padding_squarefree _ hpair).ne_zero
    (data.tuple_squarefree _ hpair).ne_zero, mem_union] at hpa
  rcases hpa with hp | hp
  · exact mem_union_right _ (data.padding_pool _ hpair hp)
  · exact mem_union_left _ (data.tuple_pool _ hpair hp)
lemma Qew {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (w : Qaa J R P)
    (padding : Fin R → ℕ) (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    QaB w ⊆ data.P ∧ Qap padding ⊆ data.Q := by
  constructor
  · intro p hp
    obtain ⟨j, i, rfl⟩ := (Qa7 w p).mp hp
    apply data.tuple_pool _ (hpairs i)
    rw [QaX w i hprime hdisjoint]
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  · intro p hp
    obtain ⟨i, _, hp⟩ := mem_biUnion.mp hp
    exact data.padding_pool _ (hpairs i) hp
lemma Qeu {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (w : Qaa J R P)
    (padding : Fin R → ℕ) (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Disjoint (QaB w) (Qap padding) := by
  have hs := Qew data w padding hpairs hprime hdisjoint
  exact data.disjoint.mono hs.1 hs.2
lemma Qet {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (w : Qaa J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) :
    ∀ i ∈ univ.image label, i.val ∈ Qac (columnTupleWord w forward padding) := by
  intro i hi
  rw [QbM w forward padding hprime hdisjoint
    (fun i => (data.padding_squarefree _ (hpairs i)).ne_zero)]
  exact mem_union_left _ ((QeB w Subtype.val Subtype.val_injective label hlabel i).mp hi)
lemma Qes {h J M R : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (w : Qaa J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val) :
    ∀ (k : Fin (columnTupleWord w forward padding).length) (p : ↥(data.P ∪ data.Q)),
      p.val ∈ ((columnTupleWord w forward padding).get k).tuple.primeFactors →
        p ∈ univ.image label := by
  intro k p hp
  have hk : k.val < R := by simpa only [columnTupleWord, List.length_ofFn] using k.isLt
  let i : Fin R := ⟨k.val, hk⟩
  have hi : ((columnTupleWord w forward padding).get k).tuple = columnTuple w i := by
    change ((List.ofFn (fun i => SignedStep.mk (forward i) (columnTuple w i) (padding i)))[k.val]).tuple = _
    simp only [List.getElem_ofFn]
    rfl
  rw [hi, QaX w i hprime hdisjoint] at hp
  obtain ⟨j, _, hj⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(i, j), mem_univ _, Subtype.ext ((hlabel i j).trans hj)⟩
theorem Qev {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (w : Qaa J R P)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (x : ↥(data.P ∪ data.Q) → Fin B)
    (hx : QaK Subtype.val h B (columnTupleWord w forward padding) x) :
    Qat Subtype.val (univ.image label) h B (columnTupleWord w forward padding) x := by
  apply Qdm Subtype.val (univ.image label) h B
    (columnTupleWord w forward padding) x
    (fun a ha => (data.padding_squarefree _
      (Qa6 data w forward padding hpairs a ha)).ne_zero)
    (fun a ha => (data.tuple_squarefree _
      (Qa6 data w forward padding hpairs a ha)).ne_zero)
    (Qes data w forward padding hprime hdisjoint label hlabel) hx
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
lemma Qcn {J R : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ} :
    Function.Injective (columnNatCode (P := P) (Q := Q) (R := R)) := by
  intro a b hab
  dsimp only [columnNatCode] at hab
  apply Prod.ext
  · exact congrArg (@Prod.fst (Qaa J R P) (Fin R → ℕ)) hab
  · funext i
    exact Subtype.ext (congrFun
      (congrArg (@Prod.snd (Qaa J R P) (Fin R → ℕ)) hab) i)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem FiniteLaw.Qb7 {A : Type*} [Fintype A]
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
    _ = C * μ.probability E := by rw [μ.Qbj]; exact mul_comm _ _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QeI {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B h : ℕ) (p : ι → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (S : Finset ι) (main : List SignedStep)
    (hS : ∀ i ∈ S, p i ∈ Qac main)
    (hcover : ∀ q ∈ Qac main, ∃ i, p i = q) :
    (∏ i ∈ S, (p i : ℝ)⁻¹) *
      (FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))).probability
        (Qat p S h B main) ≤
      ∏ q ∈ Qac main, (q : ℝ)⁻¹ := by
  have hrecord : QaF main (fun i : Fin 0 => i.elim0) = main := by
    simp [QaF]
  have hc : ∀ q ∈ Qac
      (QaF main (fun i : Fin 0 => i.elim0)), ∃ i, p i = q := by
    simpa only [hrecord] using hcover
  have hb := QeH 0 B h p hinj hp hpB S main
    (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) hS hc
  have he (x : ι → Fin B) :
      (Qat p S h B main x ∧
        ∃ y : ι → Fin B, (∀ i, i ∉ S → y i = x i) ∧
          ∀ j : Fin 0, QaP p h j.elim0 j.elim0 B y) ↔
      Qat p S h B main x := by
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
theorem QeM {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (main : List SignedStep) (label : τ → ι) (target : τ → Fin B) (base : ι → Fin B)
    (U : Finset τ) (hU : U ⊆ Qae label) (H C : ℝ)
    (hH : 0 < H) (hC : 0 ≤ C) (hpH : ∀ i ∈ Qai label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ Qac main)
    (hcover : ∀ q ∈ Qac main, ∃ i, p i = q)
    (R G : (ι → Fin B) → ℝ) (hR : ∀ x, 0 ≤ R x) (hRC : ∀ x, R x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hretain : ∀ x, R x ≠ 0 → Qat p (univ.image label) h B main x) :
    QaD p (singletonLabels label) (Qae label \ U) U label *
      (FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))).average
        (fun x => R x * |QaJ (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (QaE ((Qae label \ U).image label)
            (litForcedTarget (Qae label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        H⁻¹ ^ (∑ i ∈ Qai label,
          QaI (litOccurrences label (designationLit U) i).card
            (Qaw label (designationLit U) i).card) *
        ∏ q ∈ Qac main, (q : ℝ)⁻¹ := by
  let μ := FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))
  let delta := QaJ (singletonLabels label) (singletonTarget label target base)
    (fun y => G (QaE ((Qae label \ U).image label)
      (litForcedTarget (Qae label \ U) label target base) y))
  let E := ∑ i ∈ Qai label,
    QaI (litOccurrences label (designationLit U) i).card
      (Qaw label (designationLit U) i).card
  have hdelta (x : ι → Fin B) : |delta x| ≤ 2 ^ (singletonLabels label).card :=
    Qeg _ _ _ (fun _ => hG _) x
  have habs (x : ι → Fin B) : |R x * delta x| = R x * |delta x| := by
    rw [abs_mul, abs_of_nonneg (hR x)]
  have hav : μ.average (fun x => R x * |delta x|) ≤
      (C * 2 ^ (singletonLabels label).card) *
        μ.probability (Qat p (univ.image label) h B main) := by
    have hf := μ.Qb7 (fun x => R x * delta x)
      (Qat p (univ.image label) h B main) (C * 2 ^ (singletonLabels label).card)
      (fun x => by rw [habs]; exact mul_le_mul (hRC x) (hdelta x) (abs_nonneg _) hC)
      (fun x hx => hretain x (fun hr => hx (by rw [hr, zero_mul])))
    simpa only [habs] using hf
  have hc := Qc2 label U hU p H hH hpH
  have hprob := QeI B h p hinj hp hpB
    (univ.image label) main hS hcover
  calc
    _ ≤ ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^ E) *
        ((C * 2 ^ (singletonLabels label).card) *
          μ.probability (Qat p (univ.image label) h B main)) := by
      apply mul_le_mul hc hav
      · exact μ.average_nonneg (fun x => mul_nonneg (hR x) (abs_nonneg _))
      · positivity
    _ = ((C * 2 ^ (singletonLabels label).card) * H⁻¹ ^ E) *
        ((∏ i ∈ univ.image label, (p i : ℝ)⁻¹) *
          μ.probability (Qat p (univ.image label) h B main)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprob (by positivity)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
theorem Qeh (label : ι → α) (offset : ι → α → ℝ)
    (S : Finset (EqualLabelPairs label))
    (hind : LinearIndependent ℝ (pairFamily (QaR label offset) S)) :
    LinearIndependent ℝ (Sum.elim
      (fun p : S => offset p.val.val.2.1 - offset p.val.val.2.2)
      (fun p : S => Pi.basisFun ℝ α p.val.val.1)) := by
  apply QdA
  convert! hind using 1
  funext z
  rcases z with ⟨p, j⟩
  fin_cases j <;> simp [pairFamily, QaR]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {α β ρ : Type*} [Fintype α] [Fintype β]
lemma Qbq (e : α → β) (he : Function.Injective e) (a : α) :
    Function.ExtendByZero.linearMap ℝ e (Pi.basisFun ℝ α a) = Pi.basisFun ℝ β (e a) := by
  classical
  ext b
  by_cases hb : ∃ c, e c = b
  · obtain ⟨c, rfl⟩ := hb
    change Function.extend e (Pi.basisFun ℝ α a) 0 (e c) = _
    rw [he.extend_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, he.eq_iff]
  · change Function.extend e (Pi.basisFun ℝ α a) 0 b = _
    rw [Function.extend_apply' _ _ _ hb]
    have hne : b ≠ e a := fun h => hb ⟨a, h.symm⟩
    simp [Pi.basisFun_apply, hne]
omit [Fintype α] [Fintype β] in
lemma QcW (e : α → β) (he : Function.Injective e) :
    Function.Injective (Function.ExtendByZero.linearMap ℝ e) := by
  intro x y hxy
  funext a
  have h := congrFun hxy (e a)
  simpa only [Function.ExtendByZero.linearMap_apply, he.extend_apply] using h
lemma Qbu (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) :
    Function.ExtendByZero.linearMap ℝ e (formalDeparture label coefficient n) =
      formalDeparture (e ∘ label) coefficient n := by
  unfold formalDeparture
  simp only [map_sum, map_smul, Qbq e he, Function.comp_apply]
theorem Qei (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (left right : ρ → ℕ) (control : ρ → α) :
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) ↔
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i)))) := by
  let E := Function.ExtendByZero.linearMap ℝ e
  have hfamily : (E ∘ Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) = Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i))) := by
    funext i
    rcases i with i | i
    · exact (map_sub E _ _).trans (congrArg₂ (· - ·)
        (Qbu e he label coefficient (left i))
        (Qbu e he label coefficient (right i)))
    · exact Qbq e he (control i)
  constructor
  · intro h
    rw [← hfamily]
    exact h.map' E (LinearMap.ker_eq_bot.mpr (QcW e he))
  · intro h
    rw [← hfamily] at h
    exact LinearIndependent.of_comp E h
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {τ P : Type*} [Fintype τ] [DecidableEq P]
def patternClasses (template : τ → P) : Finset P := univ.image template
def Qav (template : τ → P) (t : τ) : patternClasses template :=
  ⟨template t, mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩
noncomputable def Qa8 (template : τ → P) (c : patternClasses template) : τ :=
  Classical.choose (mem_image.mp c.property)
lemma Qa9 (template : τ → P) (c : patternClasses template) :
    template (Qa8 template c) = c.val :=
  (Classical.choose_spec (mem_image.mp c.property)).2
noncomputable def patternEncode (template w : τ → P) (c : patternClasses template) : P :=
  w (Qa8 template c)
def patternResample (template : τ → P) (a : patternClasses template → P) (t : τ) : P :=
  a (Qav template t)
lemma Qa2 (template w : τ → P)
    (hpattern : ∀ i j, w i = w j ↔ template i = template j) :
    patternResample template (patternEncode template w) = w := by
  funext t
  exact (hpattern _ _).mpr (Qa9 template (Qav template t))
lemma QdB (template : τ → P) (F : Finset (τ → P))
    (hpattern : ∀ w ∈ F, ∀ i j, w i = w j ↔ template i = template j) :
    Set.InjOn (patternEncode template) F := by
  intro w hw v hv he
  calc
    w = patternResample template (patternEncode template w) :=
      (Qa2 template w (hpattern w hw)).symm
    _ = patternResample template (patternEncode template v) := congrArg _ he
    _ = v := Qa2 template v (hpattern v hv)
lemma QdC (template w : τ → P) (a : P → ℝ)
    (hpattern : ∀ i j, w i = w j ↔ template i = template j) :
    (∏ p ∈ univ.image w, a p) = ∏ c : patternClasses template, a (patternEncode template w c) := by
  have hc (t : τ) : w t = patternEncode template w (Qav template t) := by
    exact (congrFun (Qa2 template w hpattern) t).symm
  have he : univ.image (patternEncode template w) = univ.image w := by
    ext p
    constructor
    · rintro hp
      obtain ⟨c, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨Qa8 template c, mem_univ _, rfl⟩
    · rintro hp
      obtain ⟨t, _, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨Qav template t, mem_univ _, (hc t).symm⟩
  rw [← he, prod_image]
  intro c _ d _ hcd
  apply Subtype.ext
  exact (Qa9 template c).symm.trans
    (((hpattern _ _).mp hcd).trans (Qa9 template d))
theorem Qef [Fintype P]
    (template : τ → P) (F : Finset (τ → P)) (a : P → ℝ) (ha : ∀ p, 0 ≤ a p)
    (potential : (τ → P) → ℝ) (hpotential : ∀ w, 0 ≤ potential w)
    (hpattern : ∀ w ∈ F, ∀ i j, w i = w j ↔ template i = template j) :
    (∑ w ∈ F, (∏ p ∈ univ.image w, a p) * potential w) ≤
      ∑ x : patternClasses template → P,
        (∏ c, a (x c)) * potential (patternResample template x) := by
  calc
    _ = ∑ x ∈ F.image (patternEncode template),
        (∏ c, a (x c)) * potential (patternResample template x) := by
      rw [sum_image (QdB template F hpattern)]
      apply sum_congr rfl
      intro w hw
      rw [Qa2 template w (hpattern w hw),
        QdC template w a (hpattern w hw)]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro x _ _
      exact mul_nonneg (prod_nonneg (fun c _ => ha (x c))) (hpotential _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
private def wordPosition (R : ℕ) (hR : 0 < R) (t : ℕ) : Fin R :=
  ⟨t % R, Nat.mod_lt _ hR⟩
private lemma QeV {R : ℕ} (hR : 0 < R) (i : Fin R) :
    wordPosition R hR i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
noncomputable def Qam {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    Qaj (patternClasses (w j)) where
  length := R
  label t := Qav (w j) (wordPosition R hR t)
  forward t := forward (wordPosition R hR t)
  padding t := padding (wordPosition R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (wordPosition R hR t)).val
lemma QbF {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (x : patternClasses (w j) → P j) :
    (Qam w hR forward padding j).word (fun c => (x c).val) =
      columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding := by
  change List.ofFn (fun i : Fin R =>
    (Qam w hR forward padding j).step (fun c => (x c).val) i.val) =
      List.ofFn (fun i : Fin R =>
        (⟨forward i, columnTuple (Function.update w j (patternResample (w j) x)) i, padding i⟩ : SignedStep))
  congr 1
  funext i
  simp only [Qaj.step, Qam, QeV]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  rw [← Qcq _ i j]
  refine congrArg₂ Nat.mul ?_ ?_
  · simp [patternResample]
  · apply prod_congr rfl
    intro l hl
    simp only [Function.update_of_ne (mem_erase.mp hl).1]
theorem Qez {J R : ℕ} {P : Fin J → Finset ℕ}
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < Qab (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j))
    (hl : ∀ i, left i ≤ R) (hr : ∀ i, right i ≤ R)
    (hind : LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (Qam w hR forward padding j).label
          (fun t => ((Qam w hR forward padding j).coefficient h t : ℝ))
          (left i) -
        formalDeparture (Qam w hR forward padding j).label
          (fun t => ((Qam w hR forward padding j).coefficient h t : ℝ))
          (right i))
      (fun i => Pi.basisFun ℝ (patternClasses (w j)) (control i))))
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + Qad h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (left i)))
    (hrit : ∀ x, patternResample (w j) x ∈ F → ∀ i,
      ((x (control i)).val : ℤ) ∣ base x + Qad h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take (right i))) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      Qab (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((Qab (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ Fintype.card ρ) := by
  classical
  have hresample := Qef (w j) F
    (fun p : P j => (p.val : ℝ)⁻¹) (fun p => by positivity)
    (fun v => if v ∈ F then 1 else 0) (fun v => by split_ifs <;> positivity) hpattern
  have hrank := (Qam w hR forward padding j).Qd1
    h Q D B H (P j) hP hV hH hlo hbound
    (fun t _ => hq (wordPosition R hR t))
    (fun t _ => hd (wordPosition R hR t)) left right control hl hr hind base
    (fun x => patternResample (w j) x ∈ F)
    (by intro x hx i; rw [QbF]; exact hlit x hx i)
    (by intro x hx i; rw [QbF]; exact hrit x hx i)
  have hcard : Fintype.card (patternClasses (w j)) = (univ.image (w j)).card :=
    Fintype.card_coe _
  rw [hcard] at hrank
  calc
    _ ≤ ∑ x : patternClasses (w j) → P j,
        if patternResample (w j) x ∈ F then ∏ c, ((x c).val : ℝ)⁻¹ else 0 := by
      simpa [mul_ite] using hresample
    _ ≤ _ := by
      convert! hrank using 1
      · apply sum_congr rfl
        intro x _
        split_ifs <;> rfl
end TPC
end OAI
namespace OAI
namespace TPC
open scoped Classical
lemma Qd6 {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    Subtype.val ∘ (Qam w hR forward padding j).label =
      (Qaf w hR forward padding j).label := rfl
lemma Qd5 {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ) :
    (Qam w hR forward padding j).coefficient h =
      (Qaf w hR forward padding j).coefficient h := rfl
theorem QeA {J R : ℕ} {P : Fin J → Finset ℕ}
    {ρ : Type*} (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ)
    (left right : ρ → ℕ) (control : ρ → patternClasses (w j)) :
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (Qam w hR forward padding j).label
          (fun t => ((Qam w hR forward padding j).coefficient h t : ℝ)) (left i) -
        formalDeparture (Qam w hR forward padding j).label
          (fun t => ((Qam w hR forward padding j).coefficient h t : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ (patternClasses (w j)) (control i))) ↔
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (Qaf w hR forward padding j).label
          (fun t => ((Qaf w hR forward padding j).coefficient h t : ℝ)) (left i) -
        formalDeparture (Qaf w hR forward padding j).label
          (fun t => ((Qaf w hR forward padding j).coefficient h t : ℝ)) (right i))
      (fun i => Pi.basisFun ℝ (P j) (control i).val)) := by
  have he := Qei
    (Subtype.val : patternClasses (w j) → P j) Subtype.val_injective
    (Qam w hR forward padding j).label
    (fun t => ((Qam w hR forward padding j).coefficient h t : ℝ))
    left right control
  simpa only [Qd6,
    Qd5] using he
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qaj.finite_departure {α : Type*} [Fintype α]
    (w : Qaj α) (hn : 0 < w.length) (h n : ℕ) (hn' : n ≤ w.length) :
    formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) n =
      formalDeparture w.label (fun t => (w.coefficient h t : ℝ)) n := by
  unfold formalDeparture
  apply sum_congr rfl
  intro t ht
  have htl : t < w.length := (mem_range.mp ht).trans_le hn'
  simp only [columnNatLabel, dif_pos htl]
theorem QeF {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (h : ℕ)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (S : Finset (EqualLabelPairs (fun i : perfect.erase cut =>
      (Qaf w hR forward padding j).label i.val.val)))
    (hind : LinearIndependent ℝ (pairFamily (QaR
      (fun i : perfect.erase cut => (Qaf w hR forward padding j).label i.val.val)
      (fun i => formalDeparture
        (columnNatLabel (fun i : Fin R => (Qaf w hR forward padding j).label i.val) hR)
        (fun t => ((Qaf w hR forward padding j).coefficient h t : ℝ)) i.val.val)) S)) :
    LinearIndependent ℝ (Sum.elim
      (fun p : S => formalDeparture (Qam w hR forward padding j).label
          (fun t => ((Qam w hR forward padding j).coefficient h t : ℝ))
          p.val.val.2.1.val.val -
        formalDeparture (Qam w hR forward padding j).label
          (fun t => ((Qam w hR forward padding j).coefficient h t : ℝ))
          p.val.val.2.2.val.val)
      (fun p : S => Pi.basisFun ℝ (patternClasses (w j))
        (Qav (w j) p.val.val.2.1.val))) := by
  apply (QeA w hR forward padding j h
    (fun p : S => p.val.val.2.1.val.val) (fun p : S => p.val.val.2.2.val.val)
    (fun p : S => Qav (w j) p.val.val.2.1.val)).mpr
  have hs := Qeh _ _ S hind
  convert! hs using 1
  funext z
  rcases z with p | p
  · simp only [Sum.elim_inl]
    exact congrArg₂ (· - ·)
      (Qaj.finite_departure (Qaf w hR forward padding j)
        hR h _ (Nat.le_of_lt p.val.val.2.1.val.isLt)).symm
      (Qaj.finite_departure (Qaf w hR forward padding j)
        hR h _ (Nat.le_of_lt p.val.val.2.2.val.isLt)).symm
  · simp only [Sum.elim_inr]
    congr 1
    exact (Qbb w hR forward padding j p.val.val.2.1.val).symm.trans
      p.val.property.1
theorem QeG {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < Qab (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (S : Finset (EqualLabelPairs (fun i : perfect.erase cut =>
      (Qaf w hR forward padding j).label i.val.val)))
    (hind : LinearIndependent ℝ (pairFamily (QaR
      (fun i : perfect.erase cut => (Qaf w hR forward padding j).label i.val.val)
      (fun i => formalDeparture
        (columnNatLabel (fun i : Fin R => (Qaf w hR forward padding j).label i.val) hR)
        (fun t => ((Qaf w hR forward padding j).coefficient h t : ℝ)) i.val.val)) S))
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i ∈ perfect,
      ((x (Qav (w j) i)).val : ℤ) ∣ base x + Qad h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take i.val)) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      Qab (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((Qab (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ S.card) := by
  have hs := QeF w hR forward padding j h perfect cut S hind
  have hb := Qez (ρ := S) w hR forward padding j F hpattern
    h Q D B H hP hV hH hlo hbound hq hd
    (fun p => p.val.val.2.1.val.val) (fun p => p.val.val.2.2.val.val)
    (fun p => Qav (w j) p.val.val.2.1.val)
    (fun p => Nat.le_of_lt p.val.val.2.1.val.isLt)
    (fun p => Nat.le_of_lt p.val.val.2.2.val.isLt) hs base
    (fun x hx p => hlit x hx _ (mem_erase.mp p.val.val.2.1.property).2) ?_
  · simpa only [Fintype.card_coe] using hb
  · intro x hx p
    have hew : w j p.val.val.2.1.val = w j p.val.val.2.2.val :=
      (Qbb w hR forward padding j _).symm.trans
        ((p.val.property.1.trans p.val.property.2.symm).trans
          (Qbb w hR forward padding j _))
    have hec : Qav (w j) p.val.val.2.1.val =
        Qav (w j) p.val.val.2.2.val := Subtype.ext hew
    rw [hec]
    exact hlit x hx _ (mem_erase.mp p.val.val.2.2.property).2
theorem QeC {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (F : Finset (Fin R → P j))
    (hpattern : ∀ v ∈ F, ∀ a b, v a = v b ↔ w j a = w j b)
    (h Q D B H : ℕ) (hP : ∀ p ∈ P j, p.Prime)
    (hV : 0 < Qab (P j)) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R) (r : ℕ)
    (hrank : ¬ColumnLowRank (Qaf w hR forward padding j) hR h perfect cut r)
    (base : (patternClasses (w j) → P j) → ℤ)
    (hlit : ∀ x, patternResample (w j) x ∈ F → ∀ i ∈ perfect,
      ((x (Qav (w j) i)).val : ℤ) ∣ base x + Qad h
        ((columnTupleWord (Function.update w j (patternResample (w j) x)) forward padding).take i.val)) :
    (∑ v ∈ F, ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      Qab (P j) ^ (univ.image (w j)).card *
        Real.sqrt (((Qab (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  simp only [ColumnLowRank, not_forall, not_not] at hrank
  obtain ⟨S, hS, hind⟩ := hrank
  have hb := QeG w hR forward padding j F hpattern
    h Q D B H hP hV hH hlo hbound hq hd perfect cut S hind base hlit
  cases hS
  exact hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qee {I : Type*} [Fintype I] [DecidableEq I]
    {R : ℕ} (P : I → Finset ℕ)
    (F : Finset (((j : I) → Fin R → P j))) (template : ((j : I) → Fin R → P j))
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k) :
    (∑ w ∈ F, (∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹)) ≤
      ∏ j, Qab (P j) ^ (univ.image (template j)).card := by
  let C (j : I) := univ.image (template j)
  let rep (j : I) (c : C j) : Fin R := Classical.choose (mem_image.mp c.property)
  have hrep (j : I) (c : C j) : template j (rep j c) = c.val :=
    (Classical.choose_spec (mem_image.mp c.property)).2
  let classify (j : I) (i : Fin R) : C j :=
    ⟨template j i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hconstant (w : ((j : I) → Fin R → P j)) (hw : w ∈ F) (j : I) (i : Fin R) :
      w j i = w j (rep j (classify j i)) :=
    (hpattern w hw j i _).mpr (hrep j (classify j i)).symm
  let encode (w : ((j : I) → Fin R → P j)) : (j : I) → C j → P j :=
    fun j c => w j (rep j c)
  have hinj : Set.InjOn encode F := by
    intro w hw v hv he
    funext j i
    exact (hconstant w hw j i).trans
      ((congrFun (congrFun he j) (classify j i)).trans (hconstant v hv j i).symm)
  have hweight (w : ((j : I) → Fin R → P j)) (hw : w ∈ F) :
      (∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹) = ∏ j, ∏ c : C j, ((encode w j c).val : ℝ)⁻¹ := by
    apply prod_congr rfl
    intro j _
    have himage : univ.image (fun c : C j => w j (rep j c)) = univ.image (w j) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨c, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨rep j c, mem_univ _, rfl⟩
      · rintro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨classify j i, mem_univ _, (hconstant w hw j i).symm⟩
    rw [← himage, prod_image]
    intro c _ d _ hcd
    apply Subtype.ext
    exact (hrep j c).symm.trans (((hpattern w hw j _ _).mp hcd).trans (hrep j d))
  calc
    _ = ∑ z ∈ F.image encode, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      rw [sum_image hinj]
      exact sum_congr rfl hweight
    _ ≤ ∑ z : (j : I) → C j → P j, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      positivity
    _ = ∏ j, ∑ z : C j → P j, ∏ c, ((z c).val : ℝ)⁻¹ := by rw [Fintype.prod_sum]
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simpa only [Fintype.card_coe, C] using Qba (ι := C j) (P j)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qan {I : Type*} {β : I → Type*} (j : I) (w : ∀ i, β i) :
    (i : {i // i ≠ j}) → β i := fun i => w i
lemma QeL {I : Type*} [DecidableEq I] {β : I → Type*}
    (j : I) (u v : ∀ i, β i) (h : Qan j u = Qan j v) :
    Function.update u j (v j) = v := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · rw [Function.update_of_ne hi]
    exact congrFun h ⟨i, hi⟩
theorem Qcx {I : Type*} [Fintype I] [DecidableEq I]
    {β : I → Type*} [∀ i, DecidableEq (β i)]
    (F : Finset (∀ i, β i)) (j : I) (weight : (i : I) → β i → ℝ)
    (hw : ∀ i x, 0 ≤ weight i x) (M : ℝ)
    (hfiber : ∀ x ∈ F.image (Qan j),
      (∑ v ∈ (F.filter (fun w => Qan j w = x)).image (fun w => w j),
        weight j v) ≤ M) :
    (∑ w ∈ F, ∏ i, weight i (w i)) ≤
      M * ∑ x ∈ F.image (Qan j), ∏ i, weight i.val (x i) := by
  let fiber (x : (i : {i // i ≠ j}) → β i) :=
    F.filter (fun w => Qan j w = x)
  have hsplit (w : ∀ i, β i) :
      (∏ i, weight i (w i)) = weight j (w j) *
        ∏ i : {i // i ≠ j}, weight i.val (Qan j w i) := by
    rw [← mul_prod_erase univ (fun i => weight i (w i)) (mem_univ j)]
    congr 1
    exact prod_subtype (univ.erase j) (by simp) (fun i => weight i (w i))
  have hinj (x : (i : {i // i ≠ j}) → β i) :
      Set.InjOn (fun w : ∀ i, β i => w j) (fiber x) := by
    intro u hu v hv he
    funext i
    by_cases hi : i = j
    · subst i
      exact he
    · have ho := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      exact congrFun ho ⟨i, hi⟩
  calc
    _ = ∑ x ∈ F.image (Qan j), ∑ w ∈ fiber x, ∏ i, weight i (w i) :=
      (sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem _ hw) _).symm
    _ = ∑ x ∈ F.image (Qan j),
        (∑ w ∈ fiber x, weight j (w j)) * ∏ i, weight i.val (x i) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_mul]
      apply sum_congr rfl
      intro w hw'
      rw [hsplit, (mem_filter.mp hw').2]
    _ ≤ ∑ x ∈ F.image (Qan j), M * ∏ i, weight i.val (x i) := by
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun i _ => hw _ _))
      rw [← sum_image (hinj x)]
      exact hfiber x hx
    _ = _ := (mul_sum _ _ _).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QeE {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (Qaa J R P)) (w : Qaa J R P)
    (j : Fin J)
    (hpattern : ∀ v ∈ F, ∀ a b, v j a = v j b ↔ w j a = w j b)
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < Qab (P j))
    (hVU : Qab (P j) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ¬ColumnLowRank (Qaf w hR forward padding j) hR h perfect cut r)
    (base : Qaa J R P → ℤ)
    (hlit : ∀ v ∈ F, ∀ i ∈ perfect, ((v j i).val : ℤ) ∣ base v +
      Qad h ((columnTupleWord v forward padding).take i.val)) :
    (∑ v ∈ (F.filter (fun v => Qan j v = Qan j w)).image
        (fun v => v j), ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹) ≤
      U ^ R * Real.sqrt (((Qab (P j) * H)⁻¹ *
        (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  let G := (F.filter (fun z => Qan j z = Qan j w)).image (fun z => z j)
  have hupdate (v : Fin R → P j) (hv : v ∈ G) : Function.update w j v ∈ F := by
    obtain ⟨z, hz, hzv⟩ := mem_image.mp hv
    have he := QeL j w z (mem_filter.mp hz).2.symm
    rw [hzv] at he
    rw [he]
    exact (mem_filter.mp hz).1
  have hp : ∀ v ∈ G, ∀ a b, v a = v b ↔ w j a = w j b := by
    intro v hv a b
    have ht := hpattern (Function.update w j v) (hupdate v hv) a b
    simpa only [Function.update_self] using ht
  have htest : ∀ y, patternResample (w j) y ∈ G → ∀ i ∈ perfect,
      ((y (Qav (w j) i)).val : ℤ) ∣
        base (Function.update w j (patternResample (w j) y)) +
          Qad h
            ((columnTupleWord (Function.update w j (patternResample (w j) y)) forward padding).take i.val) := by
    intro y hy i hi
    have hl := hlit _ (hupdate _ hy) i hi
    simpa only [Function.update_self, patternResample] using hl
  have hb := QeC w hR forward padding j G hp
    h Q D B H hP hV hH hlo hbound hq hd perfect cut r hrank
    (fun y => base (Function.update w j (patternResample (w j) y))) htest
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ hV.le hVU _).trans
    (pow_le_pow_right₀ hU (by
      simpa using (card_image_le (s := (univ : Finset (Fin R))) (f := w j))))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qed {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (Qaa J R P)) (template : Qaa J R P)
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k)
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < Qab (P j))
    (hVU : Qab (P j) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ w ∈ F, ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ w ∈ F,
      ¬ColumnLowRank (Qaf w hR forward padding j) hR h perfect cut r)
    (base : Qaa J R P → ℤ)
    (hlit : ∀ w ∈ F, ∀ i ∈ perfect, ((w j i).val : ℤ) ∣ base w +
      Qad h ((columnTupleWord w forward padding).take i.val)) :
    (∑ w ∈ F, Qak w) ≤
      (U ^ R * Real.sqrt (((Qab (P j) * H)⁻¹ *
        (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)) *
      ∏ l : {l : Fin J // l ≠ j},
        Qab (P l.val) ^ (univ.image (template l.val)).card := by
  let weight (l : Fin J) (v : Fin R → P l) : ℝ :=
    ∏ p ∈ univ.image v, (p.val : ℝ)⁻¹
  let saving := Real.sqrt (((Qab (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hw : ∀ l v, 0 ≤ weight l v := by intros; dsimp [weight]; positivity
  have hfiber : ∀ x ∈ F.image (Qan j),
      (∑ v ∈ (F.filter (fun w => Qan j w = x)).image (fun w => w j),
        weight j v) ≤ U ^ R * saving := by
    intro x hx
    obtain ⟨w, hwF, rfl⟩ := mem_image.mp hx
    exact QeE P F w j
      (fun v hv a b => (hpattern v hv j a b).trans (hpattern w hwF j a b).symm)
      hR forward padding h Q D B H r U hU hP hV hVU hH hlo hbound hq
      (hd w hwF) perfect cut (hrank w hwF) base hlit
  have hout := Qee (fun l : {l : Fin J // l ≠ j} => P l.val)
    (F.image (Qan j)) (Qan j template) (by
      intro x hx l a b
      obtain ⟨w, hwF, rfl⟩ := mem_image.mp hx
      exact hpattern w hwF l.val a b)
  have hb := Qcx F j weight hw (U ^ R * saving) hfiber
  change (∑ w ∈ F, Qak w) ≤
    (U ^ R * saving) * ∑ x ∈ F.image (Qan j),
      ∏ l : {l : Fin J // l ≠ j}, ∏ p ∈ univ.image (x l), (p.val : ℝ)⁻¹ at hb
  have hn : 0 ≤ U ^ R * saving :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  exact hb.trans (mul_le_mul_of_nonneg_left hout hn)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qar (J R : ℕ) := Fin J → Fin R → Fin R
def QaY {J R : ℕ} (c : Qar J R)
    (j : Fin J) (i k : Fin R) : Bool := decide (c j i = c j k)
theorem QcA {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) :
    ∃ c : Qar J R, ∀ j i k,
      QaY c j i k = decide (w j i = w j k) := by
  refine ⟨fun j => QaL (w j) ∅, ?_⟩
  intro j i k
  exact decide_eq_decide.mpr (Qbn (w j) ∅ i k)
lemma Qb9 (J R : ℕ) :
    Fintype.card (Qar J R) = R ^ (R * J) := by
  simp only [Qar, Fintype.card_fun, Fintype.card_fin, pow_mul]
theorem Qcz (J R : ℕ) (L C : ℝ)
    (hL : 0 < L) (hJ : (J : ℝ) ≤ C * Real.log L)
    (hR : (R : ℝ) + 1 ≤ L ^ (2 : ℕ)) :
    (Fintype.card (Qar J R) : ℝ) ≤
      Real.exp (2 * C * R * (Real.log L) ^ 2) := by
  have hlog : Real.log ((R : ℝ) + 1) ≤ 2 * Real.log L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < R + 1) hR
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlogL : 0 ≤ Real.log L := by
    have hp : (1 : ℝ) ≤ L ^ (2 : ℕ) := (by linarith : (1 : ℝ) ≤ R + 1).trans hR
    have hone : 1 ≤ L := by nlinarith
    exact Real.log_nonneg hone
  rw [Qb9]
  push_cast
  calc
    _ ≤ ((R : ℝ) + 1) ^ (R * J) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = Real.exp (((R * J : ℕ) : ℝ) * Real.log ((R : ℝ) + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < R + 1)]
    _ ≤ Real.exp (((R * J : ℕ) : ℝ) * (2 * Real.log L)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2 * R * Real.log L by positivity)
      push_cast
      nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qdw {J R : ℕ} (P : Fin J → Finset ℕ)
    (template : Qaa J R P) (j : Fin J) (U s : ℝ)
    (hU : 1 ≤ U) (hs : 0 ≤ s) (hmass : ∀ l, Qab (P l) ≤ U) :
    (U ^ R * s) * (∏ l : {l : Fin J // l ≠ j},
      Qab (P l.val) ^ (univ.image (template l.val)).card) ≤
        U ^ (R * J) * s := by
  have hp : (∏ l : {l : Fin J // l ≠ j},
      Qab (P l.val) ^ (univ.image (template l.val)).card) ≤
      ∏ _l : {l : Fin J // l ≠ j}, U ^ R := by
    apply Finset.prod_le_prod
    · intro l _
      exact pow_nonneg (by unfold Qab; positivity) _
    · intro l _
      exact (pow_le_pow_left₀ (by unfold Qab; positivity) (hmass l.val) _).trans
        (pow_le_pow_right₀ hU (by
          simpa using (card_image_le (s := (univ : Finset (Fin R))) (f := template l.val))))
  calc
    _ ≤ (U ^ R * s) * ∏ _l : {l : Fin J // l ≠ j}, U ^ R :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg (by linarith) _) hs)
    _ = (∏ _l : Fin J, U ^ R) * s := by
      rw [← prod_subtype (univ.erase j) (by simp) (fun _ => U ^ R)]
      rw [← mul_prod_erase univ (fun _ : Fin J => U ^ R) (mem_univ j)]
      ring
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
theorem Qc6 {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (Qaa J R P))
    (hR : 0 < R) (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (h Q D B H r : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < Qab (P j))
    (hmass : ∀ l, Qab (P l) ≤ U) (hH : 0 < H)
    (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ i, padding i ≤ Q)
    (hd : ∀ w ∈ F, ∀ i, (∏ l ∈ univ.erase j, (w l i).val) ≤ D)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ w ∈ F,
      ¬ColumnLowRank (Qaf w hR forward padding j) hR h perfect cut r)
    (base : Qaa J R P → ℤ)
    (hlit : ∀ w ∈ F, ∀ i ∈ perfect, ((w j i).val : ℤ) ∣ base w +
      Qad h ((columnTupleWord w forward padding).take i.val)) :
    (∑ w ∈ F, Qak w) ≤
      (Fintype.card (Qar J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((Qab (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r) := by
  let fiber (c : Qar J R) := F.filter (fun w =>
    ∀ l i k, QaY c l i k = decide (w l i = w l k))
  let saving := Real.sqrt (((Qab (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hsum : (∑ w ∈ F, Qak w) ≤
      ∑ c, ∑ w ∈ fiber c, Qak w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c : Qar J R,
          if ∀ l i k, QaY c l i k = decide (w l i = w l k)
            then Qak w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := QcA w
        have hs := single_le_sum (s := (univ : Finset (Qar J R)))
          (f := fun d => if ∀ l i k, QaY d l i k = decide (w l i = w l k)
            then Qak w else 0)
          (fun d _ => ite_nonneg (Qbm _) le_rfl) (mem_univ c)
        simpa only [if_pos hc] using hs
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Qar J R) :
      (∑ w ∈ fiber c, Qak w) ≤ U ^ (R * J) * saving := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hp : ∀ w ∈ fiber c, ∀ l i k, w l i = w l k ↔ v l i = v l k := by
        intro w hw l i k
        exact decide_eq_decide.mp (((mem_filter.mp hw).2 l i k).symm.trans
          ((mem_filter.mp hv).2 l i k))
      have hb := Qed P (fiber c) v hp hR forward padding j
        h Q D B H r U hU hP hV (hmass j) hH hlo hbound hq
        (fun w hw => hd w (mem_filter.mp hw).1) perfect cut
        (fun w hw => hrank w (mem_filter.mp hw).1) base
        (fun w hw => hlit w (mem_filter.mp hw).1)
      exact hb.trans (Qdw P v j U saving hU (Real.sqrt_nonneg _) hmass)
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      exact mul_nonneg (pow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  apply hsum.trans
  calc
    _ ≤ ∑ _c : Qar J R, U ^ (R * J) * saving :=
      sum_le_sum (fun c _ => hfiber c)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def paddingOnlyWord {R : ℕ} (q : Fin R → ℕ) : Fin R → SignedStep :=
  fun i => ⟨false, 1, q i⟩
lemma Qdx (R : ℕ) :
    Function.Injective (paddingOnlyWord (R := R)) := by
  intro q r h
  funext i
  exact congrArg SignedStep.padding (congrFun h i)
lemma Qdy {R : ℕ} (q : Fin R → ℕ) :
    Qac (List.ofFn (paddingOnlyWord q)) = Qap q := by
  ext p
  simp only [Qac, List.mem_toFinset, List.mem_ofFn, mem_biUnion,
    Qap, mem_univ, true_and, paddingOnlyWord]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, hp⟩
    refine ⟨i, ?_⟩
    change p ∈ (q i * 1).primeFactors at hp
    simpa only [mul_one] using hp
  · rintro ⟨i, hp⟩
    refine ⟨⟨false, 1, q i⟩, ⟨i, rfl⟩, ?_⟩
    change p ∈ (q i * 1).primeFactors
    simpa only [mul_one] using hp
theorem Qdz (R M : ℕ) (Q : Finset ℕ)
    (F : Finset (Fin R → ℕ)) (U : ℝ) (hU : 1 ≤ U)
    (hQ : Qab Q ≤ U)
    (hsq : ∀ q ∈ F, ∀ i, Squarefree (q i))
    (hpool : ∀ q ∈ F, ∀ i, (q i).primeFactors ⊆ Q)
    (hcount : ∀ q ∈ F, ∀ i, (q i).primeFactors.card ≤ M) :
    (∑ q ∈ F, ∏ p ∈ Qap q, (p : ℝ)⁻¹) ≤
      (∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ (R * M) := by
  have hc : ∀ v ∈ F.image paddingOnlyWord,
      Fintype.card (ActualPrimeSlot v) ≤ R * M := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    simpa only [zero_add] using QbV (paddingOnlyWord q) 0 M
      (by intro i; simp [paddingOnlyWord, SignedStep.tuple, SignedStep.padding]) (hcount q hq)
  have hb := Qdu R (R * M) ∅ Q
    (F.image paddingOnlyWord) (fun _ => 1) 1 U (by norm_num) hU
    (by simpa [Qab] using zero_le_one.trans hU) hQ
    (by intros; exact le_rfl) hc
    (by intro v hv i; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord, SignedStep.tuple, SignedStep.padding])
    (by intro v hv i; obtain ⟨q, hq, rfl⟩ := mem_image.mp hv; exact hsq q hq i)
    (by intro v hv i; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord, SignedStep.tuple, SignedStep.padding])
    (by intro v hv i; obtain ⟨q, hq, rfl⟩ := mem_image.mp hv; exact hpool q hq i)
    (by intro v hv i j; obtain ⟨q, _, rfl⟩ := mem_image.mp hv; simp [paddingOnlyWord, SignedStep.tuple, SignedStep.padding])
  rw [sum_image (fun q _ r _ he => Qdx R he)] at hb
  simpa only [one_mul, Qdy] using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QeO {I Q : Type*} [DecidableEq I] [DecidableEq Q]
    (F : Finset (I × Q)) (b : Q → ℝ) (c : I → ℝ) (K : ℝ)
    (hb : ∀ q, 0 ≤ b q)
    (hfiber : ∀ q ∈ F.image Prod.snd,
      (∑ i ∈ (F.filter (fun a => a.2 = q)).image Prod.fst, c i) ≤ K) :
    (∑ a ∈ F, c a.1 * b a.2) ≤ K * ∑ q ∈ F.image Prod.snd, b q := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.snd ha)
    (fun a : I × Q => c a.1 * b a.2), mul_sum]
  apply sum_le_sum
  intro q hq
  let S := F.filter (fun a => a.2 = q)
  have hinj : Set.InjOn (Prod.fst : I × Q → I) S := by
    intro a ha d hd he
    exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm)
  calc
    _ = (∑ i ∈ S.image Prod.fst, c i) * b q := by
      rw [sum_mul, sum_image hinj]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ K * b q := mul_le_mul_of_nonneg_right (hfiber q hq) (hb q)
theorem Qc4 {J R : ℕ} (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
    (F : Finset (Qaa J R P × (Fin R → ℕ)))
    (hR : 0 < R) (forward : Fin R → Bool) (j : Fin J)
    (h Q D B H r M : ℕ) (U : ℝ) (hU : 1 ≤ U)
    (hP : ∀ p ∈ P j, p.Prime) (hV : 0 < Qab (P j))
    (hmass : ∀ l, Qab (P l) ≤ U) (hQmass : Qab Qp ≤ U)
    (hH : 0 < H) (hlo : ∀ p ∈ P j, H ≤ p) (hbound : ∀ p ∈ P j, p ≤ B)
    (hq : ∀ a ∈ F, ∀ i, a.2 i ≤ Q)
    (hd : ∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D)
    (hsq : ∀ a ∈ F, ∀ i, Squarefree (a.2 i))
    (hpool : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp)
    (hcount : ∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hrank : ∀ a ∈ F,
      ¬ColumnLowRank (Qaf a.1 hR forward a.2 j) hR h perfect cut r)
    (base : Qaa J R P → (Fin R → ℕ) → ℤ)
    (hlit : ∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ base a.1 a.2 +
      Qad h ((columnTupleWord a.1 forward a.2).take i.val)) :
    (∑ a ∈ F, Qak a.1 *
      ∏ p ∈ Qap a.2, (p : ℝ)⁻¹) ≤
      ((Fintype.card (Qar J R) : ℝ) * U ^ (R * J) *
        Real.sqrt (((Qab (P j) * H)⁻¹ *
          (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)) *
      ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) * U ^ (R * M)) := by
  let K := (Fintype.card (Qar J R) : ℝ) * U ^ (R * J) *
    Real.sqrt (((Qab (P j) * H)⁻¹ *
      (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfiber (q : Fin R → ℕ) (hqF : q ∈ F.image Prod.snd) :
      (∑ w ∈ (F.filter (fun a => a.2 = q)).image Prod.fst, Qak w) ≤ K := by
    let G := (F.filter (fun a => a.2 = q)).image Prod.fst
    have hmem (w : Qaa J R P) (hw : w ∈ G) : (w, q) ∈ F := by
      obtain ⟨a, ha, haw⟩ := mem_image.mp hw
      have he : a = (w, q) := Prod.ext haw (mem_filter.mp ha).2
      exact he ▸ (mem_filter.mp ha).1
    obtain ⟨a, ha, haq⟩ := mem_image.mp hqF
    have hq' : ∀ i, q i ≤ Q := by simpa only [haq] using hq a ha
    exact Qc6 P G hR forward q j h Q D B H r U hU
      hP hV hmass hH hlo hbound hq'
      (fun w hw => hd (w, q) (hmem w hw)) perfect cut
      (fun w hw => hrank (w, q) (hmem w hw)) (fun w => base w q)
      (fun w hw => hlit (w, q) (hmem w hw))
  have hpad := Qdz R M Qp (F.image Prod.snd) U hU hQmass
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hsq a ha)
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hpool a ha)
    (by intro q hqF; obtain ⟨a, ha, rfl⟩ := mem_image.mp hqF; exact hcount a ha)
  have hb := QeO F
    (fun q => ∏ p ∈ Qap q, (p : ℝ)⁻¹)
    Qak K (fun _ => by positivity) hfiber
  exact hb.trans (mul_le_mul_of_nonneg_left hpad hK)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qcu (J R M : ℕ) (L Cj Cm U : ℝ)
    (hR : 1 ≤ R) (hL : 0 < L) (hlog : 1 ≤ Real.log L)
    (hJ : (J : ℝ) ≤ Cj * Real.log L) (hM : (M : ℝ) ≤ Cm * Real.log L)
    (hT : ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hRpoly : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hU : 1 ≤ U) (hUP : U ≤ L ^ (2 : ℕ)) :
    ((Fintype.card (Qar J R) : ℝ) * U ^ (R * J)) *
      ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) *
        U ^ (R * M)) ≤
      Real.exp ((3 + 7 * Cm + 4 * Cj) * R * (Real.log L) ^ 2) := by
  have hc := Qcz J R L Cj hL hJ hRpoly
  have hp : U ^ (R * J) ≤ Real.exp (2 * Cj * R * (Real.log L) ^ 2) := by
    calc
      _ ≤ (L ^ (2 : ℕ)) ^ (R * J) := pow_le_pow_left₀ (by linarith) hUP _
      _ = Real.exp (((R * J : ℕ) : ℝ) * (2 * Real.log L)) := by
        rw [Real.exp_nat_mul]
        congr 1
        rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
          Real.exp_add, Real.exp_log hL]
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hm := mul_le_mul_of_nonneg_left hJ
          (show 0 ≤ 2 * R * Real.log L by positivity)
        push_cast
        nlinarith
  have hslots : ((R * M : ℕ) : ℝ) ≤ Cm * R * Real.log L := by
    have hm := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
    push_cast
    nlinarith
  have hpad := QcB R (R * M) 2 L Cm U hR hL hlog
    hslots hT hRpoly hU hUP
  calc
    _ ≤ (Real.exp (2 * Cj * R * (Real.log L) ^ 2) *
        Real.exp (2 * Cj * R * (Real.log L) ^ 2)) *
        Real.exp ((3 + 5 * Cm + 2 * Cm) * R * (Real.log L) ^ 2) := by
      exact mul_le_mul (mul_le_mul hc hp (by positivity) (Real.exp_pos _).le)
        hpad (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QcJ (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Q D B H : ℕ) (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
      (F : Finset (Qaa J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (base : Qaa J R P → (Fin R → ℕ) → ℤ)
      (weight : Qaa J R P × (Fin R → ℕ) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, Qab (P l) ≤ L ^ (2 : ℕ)) →
      Qab Qp ≤ L ^ (2 : ℕ) → 1 ≤ Qab (P j) →
      (∀ p ∈ P j, p.Prime) → (∀ p ∈ P j, H ≤ p) → (∀ p ∈ P j, p ≤ B) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (B : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i, Squarefree (a.2 i)) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M) →
      (∀ a ∈ F, ¬ColumnLowRank (Qaf a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ base a.1 a.2 +
        Qad h ((columnTupleWord a.1 forward a.2).take i.val)) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, weight a ≤ W) →
      (∑ a ∈ F, weight a * Qak a.1 *
        ∏ p ∈ Qap a.2, (p : ℝ)⁻¹) ≤
          Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  let K := Cw + 2 * (3 + 7 * Cm + 4 * Cj) + 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK2 : 2 ≤ K := by dsimp [K]; linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    QcQ, QcK h,
    QcR 105 (by norm_num),
    QcM K hK] with L hL hlog hr hminor hlogminor hdecay
  intro J R M Q D B H P Qp F forward j perfect cut base weight W
    hR hRL hJ hM hT hRp hmass hQmass hV hprime hlo hB hQ hD hBexp hH
    hq hd hsq hpool hcount hrank hlit hW hWexp hweight
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hU : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have hHp : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
  have hHN : 0 < H := by exact_mod_cast hHp
  let r := ⌊L ^ (1 / 50 : ℝ)⌋₊
  let saving := Real.sqrt (((Qab (P j) * H)⁻¹ *
    (1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ))) ^ r)
  let cost := W * (((Fintype.card (Qar J R) : ℝ) * (L ^ (2 : ℕ)) ^ (R * J)) *
    ((∑ n : Fin (R * M + 1), (Fintype.card (CrudeWordCode R n.val R) : ℝ)) *
      (L ^ (2 : ℕ)) ^ (R * M)))
  have hc : cost ≤ Real.exp (K * L * (Real.log L) ^ 2) := by
    have hb := Qcu J R M L Cj Cm (L ^ (2 : ℕ))
      hR hLp hlog hJ hM hT hRp hU le_rfl
    have hb' : (3 + 7 * Cm + 4 * Cj) * R * (Real.log L) ^ 2 ≤
        2 * (3 + 7 * Cm + 4 * Cj) * L * (Real.log L) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hRL
        (show 0 ≤ (3 + 7 * Cm + 4 * Cj) * (Real.log L) ^ 2 by positivity)
      nlinarith
    calc
      cost ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (2 * (3 + 7 * Cm + 4 * Cj) * L * (Real.log L) ^ 2) := by
        exact mul_le_mul hWexp (hb.trans (Real.exp_le_exp.mpr hb')) (by positivity) (by positivity)
      _ = Real.exp ((K - 2) * L * (Real.log L) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [K]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log L)])
  have hraw := Qc4 P Qp F (by omega) forward j h Q D B H r M
    (L ^ (2 : ℕ)) hU hprime (zero_lt_one.trans_le hV) hmass hQmass hHN hlo hB
    hq hd hsq hpool hcount perfect cut hrank base hlit
  have htotal : (∑ a ∈ F, weight a * Qak a.1 *
      ∏ p ∈ Qap a.2, (p : ℝ)⁻¹) ≤ cost * saving := by
    calc
      _ ≤ W * (∑ a ∈ F, Qak a.1 *
          ∏ p ∈ Qap a.2, (p : ℝ)⁻¹) := by
        rw [mul_sum]
        apply sum_le_sum
        intro a ha
        have ha' := mul_le_mul_of_nonneg_right (hweight a ha)
          (mul_nonneg (Qbm a.1) (by positivity :
            0 ≤ ∏ p ∈ Qap a.2, (p : ℝ)⁻¹))
        simpa only [mul_assoc] using ha'
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hraw hW
        convert! hb using 1; dsimp [cost, saving]; ring
  have hm := hlogminor _ (hminor R Q D B hRL hQ hD hBexp)
  have hm' : 1 + (Nat.log 2 (2 * R * (h * Q * D) * B) : ℝ) ≤
      Real.exp (K * Real.log L) := hm.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hK2 (by linarith)))
  exact hdecay r (2 * R * (h * Q * D) * B) (Qab (P j)) H cost _
    hr.1 hr.2 hV hH hm' (by dsimp [cost]; positivity) hc htotal
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QeN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (forward : Fin R → Bool) (q : Fin R → ℕ)
    (hprime : ∀ j, ∀ r ∈ P j, r.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hq : ∀ i, q i ≠ 0) (hsep : Disjoint (QaB w) (Qap q))
    (B h : ℕ) (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, 0 < p i) (hpB : ∀ i, p i ≤ B)
    (label : Fin R × Fin J → ι) (target : Fin R × Fin J → Fin B) (base : ι → Fin B)
    (U : Finset (Fin R × Fin J)) (hU : U ⊆ Qae label) (H C : ℝ)
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hpH : ∀ i ∈ Qai label, H ≤ p i)
    (hS : ∀ i ∈ univ.image label, p i ∈ Qac (columnTupleWord w forward q))
    (hcover : ∀ r ∈ Qac (columnTupleWord w forward q), ∃ i, p i = r)
    (weight G : (ι → Fin B) → ℝ) (hw : ∀ x, 0 ≤ weight x) (hwC : ∀ x, weight x ≤ C)
    (hG : ∀ x, |G x| ≤ 1)
    (hretain : ∀ x, weight x ≠ 0 →
      Qat p (univ.image label) h B (columnTupleWord w forward q) x) :
    QaD p (singletonLabels label) (Qae label \ U) U label *
      (FiniteLaw.independent (fun i => Qaq B (p i) (hp i) (hpB i))).average
        (fun x => weight x * |QaJ (singletonLabels label)
          (singletonTarget label target base)
          (fun y => G (QaE ((Qae label \ U).image label)
            (litForcedTarget (Qae label \ U) label target base) y)) x|) ≤
      (C * 2 ^ (singletonLabels label).card) * Qak w *
        ∏ r ∈ Qap q, (r : ℝ)⁻¹ := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hb := QeM B h p hinj hp hpB (columnTupleWord w forward q)
    label target base U hU H C hHp hC hpH hS hcover weight G hw hwC hG hretain
  have he : H⁻¹ ^ (∑ i ∈ Qai label,
      QaI (litOccurrences label (designationLit U) i).card
        (Qaw label (designationLit U) i).card) ≤ 1 :=
    pow_le_one₀ (by positivity) ((inv_le_one₀ hHp).mpr hH)
  rw [QcG (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
  apply hb.trans
  calc
    _ ≤ (C * 2 ^ (singletonLabels label).card) * 1 *
        ∏ r ∈ Qac (columnTupleWord w forward q), (r : ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_one, ← Qey w forward q hprime hdisjoint hq hsep]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QcT
    (h : ℕ) (Cj Cm Cw : ℝ) (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (J R M Q D B H Z : ℕ)
      (P : Fin J → Finset ℕ) (Qp : Finset ℕ)
      (F : Finset (Qaa J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (origin : Qaa J R P → (Fin R → ℕ) → ℤ)
      (p : ι → ℕ) (hp : ∀ i, 0 < p i) (hpZ : ∀ i, p i ≤ Z)
      (label : (Qaa J R P × (Fin R → ℕ)) → Fin R × Fin J → ι)
      (target : (Qaa J R P × (Fin R → ℕ)) → Fin R × Fin J → Fin Z)
      (base : ι → Fin Z) (U : Finset (Fin R × Fin J))
      (weight G : (Qaa J R P × (Fin R → ℕ)) → (ι → Fin Z) → ℝ)
      (cap : (Qaa J R P × (Fin R → ℕ)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, Qab (P l) ≤ L ^ (2 : ℕ)) →
      Qab Qp ≤ L ^ (2 : ℕ) → 1 ≤ Qab (P j) →
      (∀ l, ∀ r ∈ P l, r.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ r ∈ P j, H ≤ r) → (∀ r ∈ P j, r ≤ B) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (B : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i, Squarefree (a.2 i)) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors ⊆ Qp) →
      (∀ a ∈ F, ∀ i, (a.2 i).primeFactors.card ≤ M) →
      (∀ a ∈ F, ¬ColumnLowRank (Qaf a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i ∈ perfect, ((a.1 j i).val : ℤ) ∣ origin a.1 a.2 +
        Qad h ((columnTupleWord a.1 forward a.2).take i.val)) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      Function.Injective p →
      (∀ a ∈ F, U ⊆ Qae (label a)) →
      (∀ a ∈ F, ∀ i ∈ Qai (label a), (H : ℝ) ≤ p i) →
      (∀ a ∈ F, Disjoint (QaB a.1) (Qap a.2)) →
      (∀ a ∈ F, ∀ i ∈ univ.image (label a),
        p i ∈ Qac (columnTupleWord a.1 forward a.2)) →
      (∀ a ∈ F, ∀ r ∈ Qac (columnTupleWord a.1 forward a.2), ∃ i, p i = r) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, |G a x| ≤ 1) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        Qat p (univ.image (label a)) h Z (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, QaD p (singletonLabels (label a))
        (Qae (label a) \ U) U (label a) *
        (FiniteLaw.independent (fun i => Qaq Z (p i) (hp i) (hpZ i))).average
          (fun x => weight a x * |QaJ (singletonLabels (label a))
            (singletonTarget (label a) (target a) base)
            (fun y => G a (QaE ((Qae (label a) \ U).image (label a))
              (litForcedTarget (Qae (label a) \ U) (label a) (target a) base) y)) x|)) ≤
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    QcJ h Cj Cm Cw hCj hCm hCw] with L hL hdecay
  intro ι _ _ J R M Q D B H Z P Qp F forward j perfect cut origin p hp hpZ label target base U
    weight G cap W hR hRL hJ hM hT hRp hmass hQmass hV hprime hdisjoint hlo hB hQ hD
    hBexp hH hq hd hsq hpool hcount hrank hlit hW hWexp hinj hU hpH hsep hseen hcover
    hcap hw hwcap hG hretain hcost
  have hHone : (1 : ℝ) ≤ H :=
    (Real.one_le_exp (Real.rpow_nonneg (by linarith) _)).trans hH
  apply le_trans _ (hdecay J R M Q D B H P Qp F forward j perfect cut origin
    (fun a => cap a * 2 ^ (singletonLabels (label a)).card) W
    hR hRL hJ hM hT hRp hmass hQmass hV (hprime j) hlo hB hQ hD hBexp hH
    hq hd hsq hpool hcount hrank hlit hW hWexp hcost)
  apply sum_le_sum
  intro a ha
  have hb := QeN a.1 forward a.2 hprime hdisjoint
    (fun i => (hsq a ha i).ne_zero) (hsep a ha) Z h p hinj hp hpZ
    (label a) (target a) base U (hU a ha) H (cap a) hHone (hcap a ha) (hpH a ha)
    (hseen a ha) (hcover a ha) (weight a) (G a) (hw a ha) (hwcap a ha) (hG a ha) (hretain a ha)
  exact hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qdl {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (L : Finset τ) (label : τ → ι) (offset : τ → ℤ)
    (base : ι → Fin B)
    (hL : LitConsistent L label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t))) :
    ∃ n : ℤ, ∀ t ∈ L, (p (label t) : ℤ) ∣ n + offset t := by
  let (i : ι) : NeZero (p i) := ⟨(hprime i).ne_zero⟩
  have hcop : Pairwise (fun i j => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (hinj he))
  let target (t : τ) := forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t)
  let r (i : ι) : ZMod (p i) := ((litForcedTarget L label target base i).val : ZMod (p i))
  obtain ⟨n, hn⟩ := QcU p hcop r
  refine ⟨n, ?_⟩
  intro t ht
  apply (Qd7 (r (label t)) n (offset t) (hn _)).mpr
  change ((litForcedTarget L label target base (label t)).val : ZMod (p (label t))) = _
  rw [Qdj L label target base hL t ht]
  exact ZMod.natCast_zmod_val _
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qb4 {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : Fin R × Fin J → ι)
    (U : Finset (Fin R × Fin J)) (offset : Fin R → ℤ) (base : ι → Fin B)
    (hL : LitConsistent (Qae label \ U) label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t.1))) :
    ∃ n : ℤ, ∀ i ∈ perfectRows label U, ∀ j, (p (label (i, j)) : ℤ) ∣ n + offset i := by
  obtain ⟨n, hn⟩ := Qdl B p hprime hinj hpB
    (Qae label \ U) label (fun t => offset t.1) base hL
  exact ⟨n, fun i hi j => hn (i, j) (perfectRows_lit label U i hi j)⟩
theorem Qb5 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R J : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val)
    (U : Finset (Fin R × Fin J)) (offset : Fin R → ℤ) (base : ι → Fin B)
    (perfect : Finset (Fin R)) (hperfect : perfect ⊆ perfectRows label U)
    (hL : LitConsistent (Qae label \ U) label
      (fun t => forcedResidue B (p (label t)) (hprime _).pos (hpB _) (offset t.1))) :
    ∃ n : ℤ, ∀ i ∈ perfect, ∀ j, ((w j i).val : ℤ) ∣ n + offset i := by
  obtain ⟨n, hn⟩ := Qb4 B p hprime hinj hpB label U offset base hL
  refine ⟨n, ?_⟩
  intro i hi j
  simpa only [hlabel] using hn i (hperfect hi) j
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qb6 {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {R J : ℕ} {P : Fin J → Finset ℕ} (F : Finset α)
    (w : α → Qaa J R P)
    (B : ℕ) (p : ι → ℕ) (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hpB : ∀ i, p i ≤ B) (label : α → Fin R × Fin J → ι)
    (hlabel : ∀ a ∈ F, ∀ i j, p (label a (i, j)) = (w a j i).val)
    (U : Finset (Fin R × Fin J)) (offset : α → Fin R → ℤ) (base : ι → Fin B)
    (perfect : Finset (Fin R)) (hperfect : ∀ a ∈ F, perfect ⊆ perfectRows (label a) U)
    (hL : ∀ a ∈ F, LitConsistent (Qae (label a) \ U) (label a)
      (fun t => forcedResidue B (p (label a t)) (hprime _).pos (hpB _) (offset a t.1))) :
    ∃ origin : α → ℤ, ∀ a ∈ F, ∀ i ∈ perfect, ∀ j,
      ((w a j i).val : ℤ) ∣ origin a + offset a i := by
  have he (a : α) : ∃ n : ℤ, a ∈ F → ∀ i ∈ perfect, ∀ j,
      ((w a j i).val : ℤ) ∣ n + offset a i := by
    by_cases ha : a ∈ F
    · obtain ⟨n, hn⟩ := Qb5 (w a) B p hprime hinj hpB (label a)
        (hlabel a ha) U (offset a) base perfect (hperfect a ha) (hL a ha)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose origin horigin using he
  exact ⟨origin, horigin⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QcO (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Q D Y H Z s N : ℕ)
      (data : Qag h J M)
      (hZ : ∀ p ∈ data.P ∪ data.Q, p ≤ Z)
      (P : Fin J → Finset ℕ)
      (F : Finset (Qaa J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (j : Fin J) (perfect : Finset (Fin R)) (cut : Fin R)
      (label : (Qaa J R P × (Fin R → ℕ)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin Z) (U : Finset (Fin R × Fin J))
      (weight : (Qaa J R P × (Fin R → ℕ)) →
        (↥(data.P ∪ data.Q) → Fin Z) → ℝ)
      (cap : (Qaa J R P × (Fin R → ℕ)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, Qab (P l) ≤ L ^ (2 : ℕ)) →
      Qab data.Q ≤ L ^ (2 : ℕ) → 1 ≤ Qab (P j) →
      (∀ l, ∀ p ∈ P l, p.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, a.2 i) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ¬ColumnLowRank (Qaf a.1 (by omega) forward a.2 j)
        (by change 0 < R; omega) h perfect cut ⌊L ^ (1 / 50 : ℝ)⌋₊) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      (∀ a ∈ F, perfect ⊆ perfectRows (label a) U) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, U ⊆ Qae (label a)) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        QaK Subtype.val h Z (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, Qax data hZ s N
        (columnTupleWord a.1 forward a.2) (label a) base (weight a) U) ≤
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by
  filter_upwards [QcT h Cj Cm Cw hCj hCm hCw] with L hdecay
  intro J R M Q D Y H Z s N data hZ P F forward j perfect cut label base U weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hrank hlabel hperfect hW hWexp hU hcap hw hwcap hpadding hcost
  let E := F.filter (fun a => LitConsistent (Qae (label a) \ U) (label a)
    (QaU data hZ (columnTupleWord a.1 forward a.2) (label a)))
  have hEF : E ⊆ F := filter_subset _ _
  obtain ⟨origin, horigin⟩ := Qb6 E
    (fun a => a.1) Z Subtype.val data.prime Subtype.val_injective
    (fun p => hZ _ p.property) label (fun a ha => hlabel a (hEF ha)) U
    (fun a i => Qad h ((columnTupleWord a.1 forward a.2).take i.val))
    base perfect (fun a ha => hperfect a (hEF ha)) (fun a ha => (mem_filter.mp ha).2)
  have hlow : ∀ a ∈ E, ∀ p ∈ Qai (label a), (H : ℝ) ≤ p.val := by
    intro a ha p hp
    have hn : 0 < (Qao (label a) p).card :=
      lt_of_lt_of_le (by norm_num) (mem_filter.mp hp).2
    obtain ⟨t, ht⟩ := card_pos.mp hn
    have he : label a t = p := (mem_filter.mp ht).2
    rw [← he, hlabel a (hEF ha) t.1 t.2]
    exact_mod_cast hlo _ (hP t.2 (a.1 t.2 t.1).property)
  have hb := hdecay ↥(data.P ∪ data.Q) J R M Q D Y H Z P data.Q E forward j perfect cut
    (fun w q => origin (w, q)) Subtype.val (fun p => (data.prime p).pos)
    (fun p => hZ _ p.property) label
    (fun a => QaU data hZ (columnTupleWord a.1 forward a.2) (label a))
    base U weight (fun a => Qbi data s Z N (columnTupleWord a.1 forward a.2))
    cap W hR hRL hJ hM hT hRp hmass hQmass hV hprime hdisjoint
    (fun p hp => hlo p (hP j hp)) (fun p hp => hY p (hP j hp)) hQ hD hYexp hH
    (fun a ha => hq a (hEF ha)) (fun a ha => hd a (hEF ha))
    (fun a ha i => data.padding_squarefree _ (hpairs a (hEF ha) i))
    (fun a ha i => data.padding_pool _ (hpairs a (hEF ha) i))
    (fun a ha i => data.padding_card _ (hpairs a (hEF ha) i))
    (fun a ha => hrank a (hEF ha))
    (fun a ha i hi => horigin a ha i hi j) hW hWexp Subtype.val_injective
    (fun a ha => hU a (hEF ha)) hlow
    (fun a ha => Qeu data a.1 a.2
      (hpairs a (hEF ha)) hprime hdisjoint)
    (fun a ha => Qet data a.1 forward a.2 (hpairs a (hEF ha))
      hprime hdisjoint (label a) (hlabel a (hEF ha)))
    (fun a ha p hp => ⟨⟨p, data.supplied_word_support_subset _
      (Qa6 data a.1 forward a.2 (hpairs a (hEF ha))) hp⟩, rfl⟩)
    (fun a ha => hcap a (hEF ha)) (fun a ha => hw a (hEF ha))
    (fun a ha => hwcap a (hEF ha))
    (fun _ _ _ => QeP _ _)
    (fun a ha x hx => Qev data a.1 forward a.2
      (hpairs a (hEF ha)) hprime hdisjoint (label a) (hlabel a (hEF ha)) x
      (hpadding a (hEF ha) x hx))
    (fun a ha => hcost a (hEF ha))
  apply le_trans _ hb
  simp only [E, sum_filter, Qax, QbD]
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def Qa0 {J R : ℕ} {P : Fin J → Finset ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Qaa J R P × (Fin R → ℕ)))
    (label : (Qaa J R P × (Fin R → ℕ)) → Fin R × Fin J → ι)
    (forward : Fin R → Bool) (hR : 0 < R) (h r : ℕ) (cut : Fin R)
    (U : Finset (Fin R × Fin J)) (perfect : Finset (Fin R)) (j : Fin J) :=
  F.filter (fun a => U ⊆ Qae (label a) ∧ perfectRows (label a) U = perfect ∧
    ¬ColumnLowRank (Qaf a.1 hR forward a.2 j) hR h perfect cut r)
theorem QdU {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D r : ℕ) (F : Finset (Qaa J R P × (Fin R → ℕ)))
    (label : (Qaa J R P × (Fin R → ℕ)) →
      Fin R × Fin J → ↥(data.P ∪ data.Q))
    (forward : Fin R → Bool) (hR : 0 < R) (cut : Fin R)
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (Qaa J R P × (Fin R → ℕ)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x) :
    (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (Qaf a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r),
      Qax data hB s D (columnTupleWord a.1 forward a.2)
        (label a) base (weight a) U) ≤
      ∑ U : Finset (Fin R × Fin J), ∑ perfect : Finset (Fin R), ∑ j : Fin J,
        ∑ a ∈ Qa0 F label forward hR h r cut U perfect j,
          Qax data hB s D (columnTupleWord a.1 forward a.2)
            (label a) base (weight a) U := by
  let T a U := Qax data hB s D (columnTupleWord a.1 forward a.2)
    (label a) base (weight a) U
  let S a U perfect j := U ⊆ Qae (label a) ∧
    perfectRows (label a) U = perfect ∧
    ¬ColumnLowRank (Qaf a.1 hR forward a.2 j) hR h perfect cut r
  have hT a (ha : a ∈ F) U : 0 ≤ T a U :=
    QdT data hB s D _ _ base _ (hw a ha) U
  have hnonneg a (ha : a ∈ F) U perfect j :
      0 ≤ if S a U perfect j then T a U else 0 := by
    split_ifs
    · exact hT a ha U
    · exact le_rfl
  have hpoint a (ha : a ∈ F) U (hU : U ∈ (Qae (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (Qaf a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r)) :
      T a U ≤ ∑ perfect : Finset (Fin R), ∑ j : Fin J, if S a U perfect j then T a U else 0 := by
    obtain ⟨hU, j, hj⟩ := mem_filter.mp hU
    have hs : S a U (perfectRows (label a) U) j := ⟨mem_powerset.mp hU, rfl, hj⟩
    calc
      T a U = if S a U (perfectRows (label a) U) j then T a U else 0 := (if_pos hs).symm
      _ ≤ ∑ j : Fin J, if S a U (perfectRows (label a) U) j then T a U else 0 :=
        single_le_sum (f := fun j => if S a U (perfectRows (label a) U) j then T a U else 0)
          (fun j _ => hnonneg a ha U _ j) (mem_univ j)
      _ ≤ _ := single_le_sum
        (f := fun perfect => ∑ j : Fin J, if S a U perfect j then T a U else 0)
        (fun perfect _ => sum_nonneg (fun j _ => hnonneg a ha U perfect j))
        (mem_univ (perfectRows (label a) U))
  calc
    _ ≤ ∑ a ∈ F, ∑ U : Finset (Fin R × Fin J), ∑ perfect : Finset (Fin R), ∑ j : Fin J,
        if S a U perfect j then T a U else 0 := by
      apply sum_le_sum
      intro a ha
      apply (sum_le_sum (fun U hU => hpoint a ha U hU)).trans
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro U _ _
      exact sum_nonneg (fun perfect _ => sum_nonneg (fun j _ => hnonneg a ha U perfect j))
    _ = _ := by
      simp only [Qa0, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
      apply sum_congr rfl
      intro perfect _
      rw [sum_comm]
theorem QdV {h J M R B : ℕ} {P : Fin J → Finset ℕ}
    (data : Qag h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D r : ℕ) (F : Finset (Qaa J R P × (Fin R → ℕ)))
    (label : (Qaa J R P × (Fin R → ℕ)) →
      Fin R × Fin J → ↥(data.P ∪ data.Q))
    (forward : Fin R → Bool) (hR : 0 < R) (cut : Fin R)
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (Qaa J R P × (Fin R → ℕ)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x) (E : ℝ)
    (hE : ∀ U perfect j,
      (∑ a ∈ Qa0 F label forward hR h r cut U perfect j,
        Qax data hB s D (columnTupleWord a.1 forward a.2)
          (label a) base (weight a) U) ≤ E) :
    (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter
      (fun U => ∃ j, ¬ColumnLowRank (Qaf a.1 hR forward a.2 j)
        hR h (perfectRows (label a) U) cut r),
      Qax data hB s D (columnTupleWord a.1 forward a.2)
        (label a) base (weight a) U) ≤ (2 : ℝ) ^ (R * J) * 2 ^ R * J * E := by
  apply (QdU data hB s D r F label forward hR cut base weight hw).trans
  calc
    _ ≤ ∑ _U : Finset (Fin R × Fin J), ∑ _perfect : Finset (Fin R), ∑ _j : Fin J, E :=
      sum_le_sum (fun U _ => sum_le_sum (fun perfect _ => sum_le_sum (fun j _ => hE U perfect j)))
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QdY (L Cj : ℝ) (R J : ℕ) (hL : 1 ≤ L)
    (hlog : 1 ≤ Real.log L) (hCj : 0 ≤ Cj)
    (hR : (R : ℝ) ≤ 2 * L) (hJ : (J : ℝ) ≤ Cj * Real.log L) :
    (2 : ℝ) ^ (R * J) * 2 ^ R * J ≤
      Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hJexp : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
  have hprod : ((R * J : ℕ) : ℝ) ≤ 2 * Cj * L * Real.log L := by
    push_cast
    exact (mul_le_mul hR hJ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hl : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
  have hl1 : (1 : ℝ) ≤ (Real.log L) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * Cj * L by positivity)
  have h2 := mul_le_mul_of_nonneg_left hl1 (show 0 ≤ 2 * L by positivity)
  have h3 : (J : ℝ) ≤ Cj * L * (Real.log L) ^ 2 := by
    calc
      _ ≤ Cj * Real.log L := hJ
      _ ≤ Cj * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_left hl hCj
      _ ≤ _ := by nlinarith [mul_nonneg hCj (sq_nonneg (Real.log L))]
  calc
    _ ≤ (Real.exp 1) ^ (R * J) * (Real.exp 1) ^ R * Real.exp J :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) htwo _)
        (pow_le_pow_left₀ (by norm_num) htwo _) (by positivity) (by positivity))
        hJexp (by positivity) (by positivity)
    _ = Real.exp (((R * J : ℕ) : ℝ) + R + J) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
theorem QcS (Cj : ℝ) (hCj : 0 ≤ Cj) :
    ∀ᶠ L : ℝ in atTop, ∀ R J : ℕ,
      (R : ℝ) ≤ 2 * L → (J : ℝ) ≤ Cj * Real.log L →
      ((2 : ℝ) ^ (R * J) * 2 ^ R * J) *
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  have hgap := (tendsto_rpow_atTop (show 0 < (1 / 200 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop 16)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Qbp (2 * (3 * Cj + 2)) (by positivity), hgap]
    with L hL hlog hcost hgap
  intro R J hR hJ
  have hLp : 0 < L := by linarith
  have hsmall : (3 * Cj + 2) * L * (Real.log L) ^ 2 ≤
      (1 / 16 : ℝ) * L ^ (203 / 200 : ℝ) := by nlinarith
  have hpower : L ^ (101 / 100 : ℝ) * L ^ (1 / 200 : ℝ) =
      L ^ (203 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hgap' := mul_le_mul_of_nonneg_left hgap
    (Real.rpow_nonneg hLp.le (101 / 100 : ℝ))
  rw [hpower] at hgap'
  calc
    _ ≤ Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2) *
        Real.exp (-(1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_right (QdY L Cj R J hL hlog hCj hR hJ) (by positivity)
    _ = Real.exp ((3 * Cj + 2) * L * (Real.log L) ^ 2 -
        (1 / 8 : ℝ) * L ^ (203 / 200 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
theorem QcP (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Q D Y H B s N : ℕ)
      (data : Qag h J M)
      (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
      (P : Fin J → Finset ℕ)
      (F : Finset (Qaa J R P × (Fin R → ℕ)))
      (forward : Fin R → Bool) (cut : Fin R)
      (label : (Qaa J R P × (Fin R → ℕ)) →
        Fin R × Fin J → ↥(data.P ∪ data.Q))
      (base : ↥(data.P ∪ data.Q) → Fin B)
      (weight : (Qaa J R P × (Fin R → ℕ)) →
        (↥(data.P ∪ data.Q) → Fin B) → ℝ)
      (cap : (Qaa J R P × (Fin R → ℕ)) → ℝ) (W : ℝ),
      (hR : 1 ≤ R) → (R : ℝ) ≤ 2 * L →
      (J : ℝ) ≤ Cj * Real.log L → (M : ℝ) ≤ Cm * Real.log L →
      ((R * M : ℕ) : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      (∀ l, P l ⊆ data.P) →
      (∀ l, Qab (P l) ≤ L ^ (2 : ℕ)) →
      Qab data.Q ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ Qab (P j)) →
      (∀ l, ∀ p ∈ P l, p.Prime) →
      (∀ l m, m ≠ l → Disjoint (P l) (P m)) →
      (∀ p ∈ data.P, H ≤ p) → (∀ p ∈ data.P, p ≤ Y) →
      (Q : ℝ) ≤ Real.exp (100 * L + 1) → (D : ℝ) ≤ Real.exp (2 * L) →
      (Y : ℝ) ≤ Real.exp L → Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      (∀ a ∈ F, ∀ i, (columnTuple a.1 i, a.2 i) ∈ data.pairs) →
      (∀ a ∈ F, ∀ i, a.2 i ≤ Q) →
      (∀ a ∈ F, ∀ i j, (∏ l ∈ univ.erase j, (a.1 l i).val) ≤ D) →
      (∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val) →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      (∀ a ∈ F, 0 ≤ cap a) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤ cap a) →
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 →
        QaK Subtype.val h B (columnTupleWord a.1 forward a.2) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter
        (fun U => ∃ j, ¬ColumnLowRank (Qaf a.1 (by omega) forward a.2 j)
          (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
        Qax data hB s N (columnTupleWord a.1 forward a.2)
          (label a) base (weight a) U) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [QcO h Cj Cm Cw hCj hCm hCw,
    QcS Cj hCj] with L hdecay hslice
  intro J R M Q D Y H B s N data hB P F forward cut label base weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hlabel hW hWexp hcap hw hwcap hpadding hcost
  refine le_trans ?_ (hslice R J hRL hJ)
  apply QdV data hB s N _ F label forward (by omega)
    cut base weight hw
  intro U perfect j
  let E := Qa0 F label forward (show 0 < R by omega) h
    ⌊L ^ (1 / 50 : ℝ)⌋₊ cut U perfect j
  have hEF : E ⊆ F := filter_subset _ _
  exact hdecay J R M Q D Y H B s N data hB P E forward j perfect cut label base U weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass (hV j) hprime hdisjoint hlo hY hQ hD hYexp hH
    (fun a ha => hpairs a (hEF ha)) (fun a ha => hq a (hEF ha))
    (fun a ha i => hd a (hEF ha) i j)
    (fun _ ha => (mem_filter.mp ha).2.2.2)
    (fun a ha => hlabel a (hEF ha))
    (fun _ ha => by rw [(mem_filter.mp ha).2.2.1]) hW hWexp
    (fun _ ha => (mem_filter.mp ha).2.1)
    (fun a ha => hcap a (hEF ha)) (fun a ha => hw a (hEF ha))
    (fun a ha => hwcap a (hEF ha)) (fun a ha => hpadding a (hEF ha))
    (fun a ha => hcost a (hEF ha))
end TPC
end OAI
namespace OAI.TPC
open Finset Filter
open scoped Classical
theorem QcN (h : ℕ) (Cj Cm Cw : ℝ)
    (hCj : 0 ≤ Cj) (hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (J R M Qmax D Y H B s N : ℕ)
      (data : Qag h J M)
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
      (∀ l, Qab (P l) ≤ L ^ (2 : ℕ)) →
      Qab data.Q ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ Qab (P j)) →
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
        QaK Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
      (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter
        (fun U => ∃ j, ¬ColumnLowRank (Qaf a.1 (by omega) forward (fun i => (a.2 i).val) j)
          (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
        Qax data hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
          (label a) base (weight a) U) ≤
        Real.exp (-L ^ (101 / 100 : ℝ)) := by
  filter_upwards [QcP h Cj Cm Cw hCj hCm hCw] with L hdecay
  intro J R M Qmax D Y H B s N data hB P Q F forward cut label base weight cap W
    hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
    hpairs hq hd hlabel hW hWexp hcap hweight hwcap hpadding hcost
  by_cases hF : F.Nonempty
  · have : Nonempty (Qaa J R P × (Fin R → Q)) := ⟨hF.choose⟩
    let encode := columnNatCode (P := P) (Q := Q) (R := R)
    have hinj : Function.Injective encode := Qcn
    let decode := Function.invFun encode
    have hdecode (a : Qaa J R P × (Fin R → Q)) : decode (encode a) = a :=
      Function.leftInverse_invFun hinj a
    let E := F.image encode
    have hpull (a : Qaa J R P × (Fin R → ℕ)) (ha : a ∈ E) :
        ∃ b ∈ F, a = encode b := by
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact ⟨b, hb, rfl⟩
    have hb := hdecay J R M Qmax D Y H B s N data hB P E forward cut
      (fun a => label (decode a)) base (fun a => weight (decode a)) (fun a => cap (decode a)) W
      hR hRL hJ hM hT hRp hP hmass hQmass hV hprime hdisjoint hlo hY hQ hD hYexp hH
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; exact hpairs b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; exact hq b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; exact hd b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hlabel b hb)
      hW hWexp
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hcap b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hweight b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hwcap b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hpadding b hb)
      (by intro a ha; obtain ⟨b,hb,rfl⟩ := hpull a ha; simp only [hdecode]; simpa only [encode, columnNatCode] using hcost b hb)
    rw [show E = F.image encode from rfl, sum_image (fun _ _ _ _ he => hinj he)] at hb
    simp only [hdecode] at hb
    simp only [encode, columnNatCode] at hb
    convert! hb using 1
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    exact (Real.exp_pos _).le
end OAI.TPC
open Finset Filter OAI.TPC
open scoped Classical
set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
        (∀ l, Qab (P l) ≤ L ^ (2 : ℕ)) →
        Qab dQ ≤ L ^ (2 : ℕ) → (∀ j, 1 ≤ Qab (P j)) →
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
          QaK Subtype.val h B (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        (∀ a ∈ F, cap a * 2 ^ (singletonLabels (label a)).card ≤ W) →
        (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter
          (fun U => ∃ j, ¬ColumnLowRank (Qaf a.1 (by omega) forward (fun i => (a.2 i).val) j)
            (by change 0 < R; omega) h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
          Qax (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qag h J M) hB s N (columnTupleWord a.1 forward (fun i => (a.2 i).val))
            (label a) base (weight a) U) ≤ limit) := by
    funext h Cj Cm Cw L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.rank_bound_exists h Cj Cm Cw L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qad) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@Qbf) rfl
      (@Qbd) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@QaP) rfl
      (@Qa3) rfl
      (@QaK) rfl
      (@Qab) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
      (@singletonSlots) rfl
      (@Qai) rfl
      (@Qae) rfl
      (@perfectRows) rfl
      (@pairFamily) rfl
      (@columnNatLabel) rfl
      (@LitConsistent) rfl
      (@QaD) rfl
      (@QaE) rfl
      (@joinCoordinates) rfl
      (@mixedDifference) rfl
      (@QaJ) rfl
      (@litForcedTarget) rfl
      (@QbI) rfl
      (@singletonTarget) rfl
      (@forcedResidue) rfl
  unfold OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3
  rw [erank]
  intro h Cj Cm Cw hCj hCm hCw
  filter_upwards [QcN h Cj Cm Cw hCj hCm hCw] with L hs J R M Qmax D Y H B s N dP dQ dpairs hprimeP hprimeQ hdis hexc hts hps htc hpc htp hpp
  exact hs J R M Qmax D Y H B s N (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qag h J M)
