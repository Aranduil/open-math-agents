import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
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
lemma average_nonneg (μ : FiniteLaw α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ μ.average f := sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (hf x))
lemma average_mono (μ : FiniteLaw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.average f ≤ μ.average g := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))
@[simp] lemma average_const (μ : FiniteLaw α) (c : ℝ) : μ.average (fun _ => c) = c := by
  simp [average, ← sum_mul, μ.total]
noncomputable def independent [DecidableEq ι] (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
end FiniteLaw
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [DecidableEq α] {N : ℕ}
def QaY (label : Fin N → α) (perfect : Finset (Fin N))
    (i : Fin N) : Finset (Fin N) :=
  let p := perfect.filter (fun j => label j = label i)
  if p.Nonempty then p else univ.filter (fun j => label j = label i)
lemma Qd6 (label : Fin N → α)
    (perfect : Finset (Fin N)) (i : Fin N) :
    (QaY label perfect i).Nonempty := by
  dsimp only [QaY]
  split_ifs with h
  · exact h
  · exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
def Qaw (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) : Fin N :=
  (QaY label perfect i).min'
    (Qd6 label perfect i)
lemma QcG (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    Qaw label perfect i ∈ QaY label perfect i :=
  min'_mem _ _
theorem Qbp (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N) :
    label (Qaw label perfect i) = label i := by
  have hm := QcG label perfect i
  dsimp only [QaY] at hm
  split_ifs at hm <;> exact (mem_filter.mp hm).2
theorem Qd7 (label : Fin N → α) (perfect : Finset (Fin N)) (i : Fin N)
    (h : ∃ j ∈ perfect, label j = label i) : Qaw label perfect i ∈ perfect := by
  have hp : (perfect.filter (fun j => label j = label i)).Nonempty := by
    obtain ⟨j, hj, heq⟩ := h
    exact ⟨j, mem_filter.mpr ⟨hj, heq⟩⟩
  have hm := QcG label perfect i
  simp only [QaY, hp, ite_true] at hm
  exact (mem_filter.mp hm).1
theorem Qch (label : Fin N → α) (perfect : Finset (Fin N))
    (i j : Fin N) : Qaw label perfect i = Qaw label perfect j ↔
      label i = label j := by
  constructor
  · intro h
    exact (Qbp label perfect i).symm.trans
      ((congrArg label h).trans (Qbp label perfect j))
  · intro h
    have hc : QaY label perfect i =
        QaY label perfect j := by
      simp only [QaY, h]
    unfold Qaw
    simp only [hc]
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
instance QhX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)] : NeZero (∏ i, s i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (s i))⟩
theorem QeN {ι : Type*} [Fintype ι] [DecidableEq ι]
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
lemma Qcs {p : ℕ} (r : ZMod p) (n offset : ℤ)
    (hn : (n : ZMod p) = r) :
    (p : ℤ) ∣ n + offset ↔ r = -(offset : ZMod p) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hn, add_eq_zero_iff_eq_neg]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Submodule
variable {K ι κ V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem QgJ (v : κ → V) (hv : LinearIndependent K v)
    (x y : V) (hx : (span K (Set.range v)).mkQ x ≠ 0)
    (hmax : ¬LinearIndependent K (Sum.elim v ![y, x])) :
    ∃ c : K, (span K (Set.range v)).mkQ y = c • (span K (Set.range v)).mkQ x := by
  classical
  let D := span K (Set.range v)
  let vlift : κ → D := fun i => ⟨v i, subset_span ⟨i, rfl⟩⟩
  have hvlift : LinearIndependent K vlift := by
    apply LinearIndependent.of_comp D.subtype
    exact hv
  have hq : ¬LinearIndependent K (D.mkQ ∘ ![y, x]) := by
    intro h
    apply hmax
    exact hvlift.sumElim_of_quotient ![y, x] h
  have heq : ∃ c : K, c • D.mkQ x = D.mkQ y := by
    by_contra! hc
    apply hq
    apply linearIndependent_fin2.mpr
    exact ⟨hx, hc⟩
  obtain ⟨c, hc⟩ := heq
  exact ⟨c, hc.symm⟩
theorem QeO [Fintype ι] [DecidableEq ι]
    (D : Submodule K (ι → K)) :
    ∃ S : Finset ι, Sᶜ.card = Module.finrank K D ∧
      LinearIndependent K (fun i : S => D.mkQ (Pi.basisFun K ι i)) ∧
      span K (Set.range (fun i : S => D.mkQ (Pi.basisFun K ι i))) = ⊤ := by
  classical
  let v : ι → ((ι → K) ⧸ D) := fun i => D.mkQ (Pi.basisFun K ι i)
  have hv : span K (Set.range v) = ⊤ := by
    change span K (Set.range (D.mkQ ∘ Pi.basisFun K ι)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, (Pi.basisFun K ι).span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr D.mkQ_surjective]
  obtain ⟨η, a, ha, hspan, hind⟩ := exists_linearIndependent' K v
  let : Finite η := Finite.of_injective a ha
  let : Fintype η := Fintype.ofFinite η
  let b : Module.Basis η K ((ι → K) ⧸ D) := Module.Basis.mk hind (by rw [hspan, hv])
  let S : Finset ι := univ.image a
  let e : η ≃ S := Equiv.ofBijective (fun j => ⟨a j, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩)
    ⟨fun j k h => ha (congrArg Subtype.val h), by
      intro i
      obtain ⟨j, _, hj⟩ := mem_image.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  let bs := b.reindex e
  have hbs (i : S) : bs i = v i := by
    rw [show bs = b.reindex e from rfl, Module.Basis.reindex_apply]
    simp only [b, Module.Basis.mk_apply, Function.comp_apply]
    have hi : a (e.symm i) = i := congrArg Subtype.val (e.apply_symm_apply i)
    rw [hi]
  have heq : (bs : S → ((ι → K) ⧸ D)) = (fun i : S => D.mkQ (Pi.basisFun K ι i)) :=
    funext hbs
  have hcard : S.card = Module.finrank K ((ι → K) ⧸ D) := by
    simpa only [Fintype.card_coe] using (Module.finrank_eq_card_basis bs).symm
  have hdim := D.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hdim
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [card_compl, hcard]
    omega
  · rw [← heq]
    exact bs.linearIndependent
  · rw [← heq]
    exact bs.span_eq
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Submodule
variable {K κ V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype κ] [DecidableEq κ]
def pairFamily (v : κ → Fin 2 → V) (S : Finset κ) : S × Fin 2 → V :=
  fun z => v z.1 z.2
private noncomputable def insertPairEquiv (S : Finset κ) (k : κ) (hk : k ∉ S) :
    (S × Fin 2) ⊕ Fin 2 ≃ ↥(insert k S) × Fin 2 :=
  Equiv.ofBijective
    (Sum.elim (fun z => (⟨z.1, mem_insert_of_mem z.1.property⟩, z.2))
      (fun b => (⟨k, mem_insert_self k S⟩, b))) (by
    constructor
    · intro z w heq
      cases z with
      | inl z =>
        cases w with
        | inl w =>
          apply congrArg Sum.inl
          apply Prod.ext
          · apply Subtype.ext
            exact congrArg (fun a : ↥(insert k S) × Fin 2 => (a.1 : κ)) heq
          · exact congrArg (fun a : ↥(insert k S) × Fin 2 => a.2) heq
        | inr b =>
          have hz : (z.1 : κ) = k :=
            congrArg (fun a : ↥(insert k S) × Fin 2 => (a.1 : κ)) heq
          exact (hk (hz ▸ z.1.property)).elim
      | inr b =>
        cases w with
        | inl w =>
          have hw : k = (w.1 : κ) :=
            congrArg (fun a : ↥(insert k S) × Fin 2 => (a.1 : κ)) heq
          exact (hk (hw ▸ w.1.property)).elim
        | inr c => exact congrArg Sum.inr (congrArg Prod.snd heq)
    · rintro ⟨⟨j, hj⟩, b⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨.inr b, rfl⟩
      · exact ⟨.inl (⟨j, hj⟩, b), rfl⟩)
omit [Fintype κ] in
private theorem Qfp (v : κ → Fin 2 → V) (S : Finset κ)
    (k : κ) (hk : k ∉ S)
    (h : LinearIndependent K (Sum.elim (pairFamily v S) (v k))) :
    LinearIndependent K (pairFamily v (insert k S)) := by
  apply (linearIndependent_equiv (insertPairEquiv S k hk)).mp
  convert! h using 1
  funext z
  cases z <;> rfl
theorem QeR (v : κ → Fin 2 → V) :
    ∃ S : Finset κ, LinearIndependent K (pairFamily v S) ∧
      Module.finrank K (span K (Set.range (pairFamily v S))) = 2 * S.card ∧
      ∀ k ∉ S, ¬LinearIndependent K (Sum.elim (pairFamily v S) (v k)) := by
  classical
  let good : Finset (Finset κ) := univ.filter (fun S => LinearIndependent K (pairFamily v S))
  have hempty : (∅ : Finset κ) ∈ good := by
    simp only [good, mem_filter, mem_univ, true_and]
    exact linearIndependent_empty_type
  obtain ⟨S, hS, hmax⟩ := good.exists_max_image Finset.card ⟨∅, hempty⟩
  have hind := (mem_filter.mp hS).2
  refine ⟨S, hind, ?_, ?_⟩
  · rw [finrank_span_eq_card hind, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  · intro k hk hnew
    have hgood : insert k S ∈ good := by
      exact mem_filter.mpr ⟨mem_univ _, Qfp v S k hk hnew⟩
    have hc := hmax (insert k S) hgood
    rw [card_insert_of_notMem hk] at hc
    omega
omit [Fintype κ] [DecidableEq κ] in
theorem Qfq (v : κ → Fin 2 → V) {S T : Finset κ}
    (hTS : T ⊆ S) (hS : LinearIndependent K (pairFamily v S)) :
    LinearIndependent K (pairFamily v T) := by
  let f : T × Fin 2 → S × Fin 2 := fun z => (⟨z.1, hTS z.1.property⟩, z.2)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : S × Fin 2 => (z.1 : κ)) hxy
    · exact congrArg (fun z : S × Fin 2 => z.2) hxy
  exact hS.comp f hf
theorem QeW (v : κ → Fin 2 → V) (r : ℕ)
    (hno : ∀ S : Finset κ, S.card = r → ¬LinearIndependent K (pairFamily v S)) :
    ∃ S : Finset κ, S.card < r ∧ LinearIndependent K (pairFamily v S) ∧
      Module.finrank K (span K (Set.range (pairFamily v S))) = 2 * S.card ∧
      ∀ k ∉ S, ¬LinearIndependent K (Sum.elim (pairFamily v S) (v k)) := by
  obtain ⟨S, hS, hdim, hmax⟩ := QeR (K := K) v
  refine ⟨S, ?_, hS, hdim, hmax⟩
  by_contra h
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt h)
  exact hno T hcard (Qfq v hTS hS)
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem Qfo [DecidableEq ι] (d : ι → V) (hd : LinearIndependent K d) :
    ∃ φ : ι → V →ₗ[K] K, ∀ i j, φ i (d j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K d).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hd)
  refine ⟨fun i => (Finsupp.lapply i).comp g, ?_⟩
  intro i j
  have hj := LinearMap.congr_fun hg (Finsupp.single j 1)
  have hdj : g (d j) = Finsupp.single j 1 := by
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] using hj
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, hdj, Finsupp.single_apply]
  simp only [eq_comm]
def Qbz (anchor d : ι → V) : SimpleGraph (ι ⊕ V) where
  Adj
    | .inl i, .inr x => ∃ t : K, x = anchor i + t • d i
    | .inr x, .inl i => ∃ t : K, x = anchor i + t • d i
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩
private theorem Qel (anchor d : ι → V)
    (φ : V →ₗ[K] K) (i : ι) (hφ : φ (d i) = 1)
    {x y : V} (hx : ∃ t : K, x = anchor i + t • d i)
    (hy : ∃ t : K, y = anchor i + t • d i) (hxy : φ x = φ y) : x = y := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  have hst : s = t := by
    simpa only [map_add, map_smul, hφ, smul_eq_mul, mul_one, add_right_inj] using hxy
  rw [hst]
private def edgeSide (anchor : ι → V) (φ : V →ₗ[K] K) (i : ι) (x : V) :
    (ι ⊕ V) → Prop
  | .inl j => j ≠ i ∧ φ (anchor j) = φ x
  | .inr y => φ y = φ x
private theorem QcM [DecidableEq ι] (anchor d : ι → V) (φ : V →ₗ[K] K)
    (i : ι) (hφ : ∀ j, φ (d j) = if i = j then 1 else 0)
    (x : V) (hx : ∃ t : K, x = anchor i + t • d i)
    (j : ι) (y : V) (hy : ∃ t : K, y = anchor j + t • d j)
    (hne : ¬ (j = i ∧ y = x)) :
    edgeSide anchor φ i x (.inl j) ↔ edgeSide anchor φ i x (.inr y) := by
  classical
  by_cases hji : j = i
  · subst j
    have hneq : φ y ≠ φ x := by
      intro heq
      exact hne ⟨rfl, Qel anchor d φ i (by simpa using hφ i)
        hy hx heq⟩
    simp [edgeSide, hneq]
  · obtain ⟨t, rfl⟩ := hy
    have hdir : φ (d j) = 0 := by simp [hφ, Ne.symm hji]
    simp [edgeSide, hji, map_add, map_smul, hdir]
theorem Qcw (anchor d : ι → V)
    (hd : LinearIndependent K d) (i : ι) (x : V)
    (hx : ∃ t : K, x = anchor i + t • d i) :
    (Qbz (K := K) anchor d).IsBridge s(Sum.inl i, Sum.inr x) := by
  classical
  obtain ⟨φ, hφ⟩ := Qfo d hd
  let G := Qbz (K := K) anchor d
  let H := G.deleteEdges {s(Sum.inl i, Sum.inr x)}
  let side := edgeSide anchor (φ i) i x
  have hinv : ∀ {u v}, H.Adj u v → (side u ↔ side v) := by
    intro u v huv
    obtain ⟨huv, hdel⟩ := deleteEdges_adj.mp huv
    have hne : s(u, v) ≠ s(Sum.inl i, Sum.inr x) := by
      simpa only [Set.mem_singleton_iff] using hdel
    cases u with
    | inl j =>
      cases v with
      | inl k => exact huv.elim
      | inr y =>
        apply QcM anchor d (φ i) i (hφ i) x hx j y huv
        rintro ⟨rfl, rfl⟩
        exact hne rfl
    | inr y =>
      cases v with
      | inl j =>
        apply Iff.symm
        apply QcM anchor d (φ i) i (hφ i) x hx j y huv
        rintro ⟨rfl, rfl⟩
        exact hne (by simp only [Sym2.eq_swap])
      | inr z => exact huv.elim
  have hwalk : ∀ {u v} (w : H.Walk u v), side u ↔ side v := by
    intro u v w
    induction w with
    | nil => rfl
    | cons h w ih => exact (hinv h).trans ih
  apply isBridge_iff.mpr
  rintro ⟨w⟩
  have hf := (hwalk w).mpr (show side (Sum.inr x) by rfl)
  exact hf.1 rfl
theorem Qcx (anchor d : ι → V)
    (hd : LinearIndependent K d) : (Qbz (K := K) anchor d).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  cases u with
  | inl i =>
    cases v with
    | inl j => exact huv.elim
    | inr x => exact Qcw anchor d hd i x huv
  | inr x =>
    cases v with
    | inl i =>
      simpa only [Sym2.eq_swap] using Qcw anchor d hd i x huv
    | inr y => exact huv.elim
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Submodule
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι]
def EqualLabelPairs (label : ι → α) :=
  {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1}
instance QhW (label : ι → α) : Fintype (EqualLabelPairs label) :=
  inferInstanceAs (Fintype {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})
instance QhV (label : ι → α) : DecidableEq (EqualLabelPairs label) :=
  inferInstanceAs (DecidableEq {p : α × ι × ι // label p.2.1 = p.1 ∧ label p.2.2 = p.1})
noncomputable def Qbd (label : ι → α) (offset : ι → α → K)
    (p : EqualLabelPairs label) : Fin 2 → (α → K) :=
  ![offset p.val.2.1 - offset p.val.2.2, Pi.basisFun K α p.val.1]
theorem QeU (label : ι → α) (offset : ι → α → K) (r : ℕ)
    (hno : ∀ S : Finset (EqualLabelPairs label), S.card = r →
      ¬LinearIndependent K (pairFamily (Qbd label offset) S)) :
    ∃ (D : Submodule K (α → K)) (R : Finset α), Rᶜ.card < 2 * r ∧
      LinearIndependent K (fun z : R => D.mkQ (Pi.basisFun K α z)) ∧
      span K (Set.range (fun z : R => D.mkQ (Pi.basisFun K α z))) = ⊤ ∧
      ∀ (z : R) i j, label i = z → label j = z →
        ∃ c : K, D.mkQ (offset i) = D.mkQ (offset j) +
          c • D.mkQ (Pi.basisFun K α z) := by
  classical
  let v := Qbd label offset
  obtain ⟨S, hcard, hind, hdim, hmax⟩ := QeW v r hno
  let D := span K (Set.range (pairFamily v S))
  obtain ⟨R, hRcard, hRind, hRspan⟩ := QeO D
  refine ⟨D, R, ?_, hRind, hRspan, ?_⟩
  · rw [hRcard, hdim]
    omega
  · intro z i j hi hj
    let p : EqualLabelPairs label := ⟨(z, i, j), hi, hj⟩
    have hx : D.mkQ (v p 1) ≠ 0 := by
      exact hRind.ne_zero z
    have hpS : p ∉ S := by
      intro hp
      apply hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact subset_span ⟨(⟨p, hp⟩, 1), rfl⟩
    have hpv : v p = ![offset i - offset j, Pi.basisFun K α z] := rfl
    obtain ⟨c, hc⟩ := QgJ (pairFamily v S) hind
      (Pi.basisFun K α z) (offset i - offset j) hx
      (by simpa only [← hpv] using hmax p hpS)
    refine ⟨c, ?_⟩
    rw [map_sub] at hc
    exact sub_eq_iff_eq_add'.mp hc
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {K α V : Type*} [Field K] [Fintype α]
  [AddCommGroup V] [Module K V]
noncomputable def formalDeparture (label : ℕ → α) (coefficient : ℕ → K) (n : ℕ) : α → K :=
  ∑ i ∈ range n, coefficient i • Pi.basisFun K α (label i)
theorem Qfb (label : ℕ → α) (coefficient : ℕ → K)
    (a b : ℕ) (hab : a ≤ b) (z : α) (hz : ∀ i ∈ Ico a b, label i = z) :
    formalDeparture label coefficient b = formalDeparture label coefficient a +
      (∑ i ∈ Ico a b, coefficient i) • Pi.basisFun K α z := by
  unfold formalDeparture
  rw [← sum_range_add_sum_Ico _ hab]
  congr 1
  rw [Finset.sum_smul]
  apply sum_congr rfl
  intro i hi
  rw [hz i hi]
theorem Qc8 (D : Submodule K (α → K))
    (label : ℕ → α) (coefficient : ℕ → K)
    (a b : ℕ) (hab : a ≤ b) (z : α) (hz : ∀ i ∈ Ico a b, label i = z) :
    D.mkQ (formalDeparture label coefficient b) =
      D.mkQ (formalDeparture label coefficient a) +
        (∑ i ∈ Ico a b, coefficient i) • D.mkQ (Pi.basisFun K α z) := by
  rw [Qfb label coefficient a b hab z hz, map_add, map_smul]
theorem Qdw (anchor direction x y : V)
    (hx : ∃ t : K, x = anchor + t • direction)
    (c : K) (hy : y = x + c • direction) :
    ∃ t : K, y = anchor + t • direction := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨t + c, ?_⟩
  rw [hy, add_smul, add_assoc]
theorem QfX {direction x y : V} {c : K}
    (hd : direction ≠ 0) (hc : c ≠ 0) (hy : y = x + c • direction) : x ≠ y := by
  intro heq
  have hz : c • direction = 0 := by
    have h := hy
    rw [← heq] at h
    exact (add_eq_left.mp h.symm)
  exact (smul_ne_zero hc hd) hz
theorem QgK (D : Submodule K (α → K))
    (label : ℕ → α) (coefficient : ℕ → K)
    (a b : ℕ) (hab : a ≤ b) (z : α) (hz : ∀ i ∈ Ico a b, label i = z)
    (hdir : D.mkQ (Pi.basisFun K α z) ≠ 0)
    (hc : (∑ i ∈ Ico a b, coefficient i) ≠ 0) :
    D.mkQ (formalDeparture label coefficient a) ≠ D.mkQ (formalDeparture label coefficient b) :=
  QfX hdir hc
    (Qc8 D label coefficient a b hab z hz)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
def QaE (S : Finset ι) (a x : ι → A) : ι → A := S.piecewise a x
omit [Fintype ι] [Fintype A] [DecidableEq A] in
@[simp] lemma QcO (S : Finset ι) (a x : ι → A) (i : ι) :
    QaE S a x i = if i ∈ S then a i else x i := rfl
noncomputable def mixedDifference (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  ∑ S : Finset ι, (-1 : ℝ) ^ Sᶜ.card * F (QaE S a x)
namespace FiniteLaw
end FiniteLaw
omit [Fintype A] [DecidableEq A] in
theorem Qdu (a : ι → A) (F : (ι → A) → ℝ)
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
omit [Fintype A] [DecidableEq A] in
theorem QeP (a : ι → A) (F : (ι → A) → ℝ) (x : ι → A)
    (h : mixedDifference a F x ≠ 0) :
    ∃ S : Finset ι, F (QaE S a x) ≠ 0 := by
  by_contra! hc
  apply h
  unfold mixedDifference
  apply sum_eq_zero
  intro S _
  rw [hc S, mul_zero]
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
@[simp] lemma QhU (h : ℕ) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement, forward, padding, tuple]
lemma QcL (h : ℕ) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : ℤ), ?_⟩
  simp only [divisor, displacement]
  ring
@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl
lemma Qey (h : ℕ) (a : SignedStep) (x : ℤ) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.QcL h)
lemma QgA (h p : ℕ) (hp : p.Prime) (a : SignedStep)
    (hh : ¬p ∣ h) (hq : ¬p ∣ a.padding) (hd : ¬p ∣ a.tuple) :
    ¬(p : ℤ) ∣ a.displacement h := by
  have hn : ¬p ∣ h * a.padding * a.tuple := hp.not_dvd_mul (hp.not_dvd_mul hh hq) hd
  have hi : ¬(p : ℤ) ∣ ((h * a.padding * a.tuple : ℕ) : ℤ) := by exact_mod_cast hn
  rcases a with ⟨b, d, q⟩
  cases b <;> simpa [displacement, Int.natCast_mul, mul_assoc] using hi
end SignedStep
def Qad (h : ℕ) (w : List SignedStep) : ℤ :=
  (w.map (SignedStep.displacement h)).sum
@[simp] lemma QhL (h : ℕ) : Qad h [] = 0 := rfl
@[simp] lemma Qbm (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qad h (a :: w) = a.displacement h + Qad h w := rfl
@[simp] lemma Qb5 (h : ℕ) (u v : List SignedStep) :
    Qad h (u ++ v) = Qad h u + Qad h v := by
  simp [Qad]
def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip
@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl
@[simp] lemma Qg0 (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]
@[simp] lemma QgZ (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]
@[simp] lemma QhZ (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]
@[simp] lemma Qg1 (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]
@[simp] lemma QhM (h : ℕ) (w : List SignedStep) :
    Qad h (reverseWord w) = -Qad h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]
def PositiveWord (h : ℕ) (x : ℤ) (w : List SignedStep) : Prop :=
  w.foldr (fun a (next : ℤ → Prop) z => a.divisor ∣ z ∧ next (z + a.displacement h)) (fun _ => True) x
@[simp] lemma QhY (h : ℕ) (x : ℤ) : PositiveWord h x [] := trivial
@[simp] lemma Qc5 (h : ℕ) (x : ℤ) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl
lemma Qcq (h : ℕ) (x : ℤ) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + Qad h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, Qc5, ih, Qbm]
      simp only [add_assoc, and_assoc]
lemma PositiveWord.reverse {h : ℕ} {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + Qad h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [Qg0, Qcq]
      constructor
      · simpa only [Qbm, add_assoc] using ih hw
      · have hav := a.Qey h x ha
        simpa [PositiveWord, Qbm, add_assoc] using hav
def WordVertex (h : ℕ) (x : ℤ) (w : List SignedStep) (y : ℤ) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + Qad h u
lemma WordVertex.reverse {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (hy : WordVertex h (x + Qad h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [Qg1, QgZ] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (Qad h) huv
  simp only [QhM, Qb5] at hsum ⊢
  omega
def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w
lemma OrientedInfix.refl (w : List SignedStep) : OrientedInfix w w := Or.inl (List.infix_refl _)
lemma Qdb {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip
lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (Qdb hv))
  · exact Or.inl (hu.trans (by simpa using Qdb hv))
lemma PositiveWord.in_segment {h : ℕ} {x : ℤ} {u w : List SignedStep}
    (hw : PositiveWord h x w) (hu : u <:+: w) :
    ∃ y, WordVertex h x w y ∧ PositiveWord h y u := by
  obtain ⟨a, b, hab⟩ := hu
  have hpositive : PositiveWord h x (a ++ (u ++ b)) := by
    rw [← hab] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨_, hub⟩ := (Qcq h x a (u ++ b)).mp hpositive
  refine ⟨x + Qad h a, ⟨a, u ++ b, by simpa only [List.append_assoc] using hab.symm, rfl⟩,
    ((Qcq h (x + Qad h a) u b).mp hub).1⟩
lemma PositiveWord.orientedInfix {h : ℕ} {x : ℤ} {u w : List SignedStep}
    (hw : PositiveWord h x w) (hu : OrientedInfix u w) :
    ∃ y, WordVertex h x w y ∧ PositiveWord h y u := by
  rcases hu with hu | hu
  · exact hw.in_segment hu
  · obtain ⟨y, hy, hu⟩ := hw.reverse.in_segment hu
    exact ⟨y, hy.reverse, hu⟩
def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u
theorem QeS (P : List SignedStep → Prop) (w : List SignedStep)
    (hw : P w) : ∃ u, OrientedInfix u w ∧ MinimalWord P u := by
  classical
  have hex : ∃ n : ℕ, ∃ u, OrientedInfix u w ∧ u.length = n ∧ P u :=
    ⟨w.length, w, OrientedInfix.refl w, rfl, hw⟩
  obtain ⟨u, hu, hlen, hP⟩ := Nat.find_spec hex
  refine ⟨u, hu, hP, ?_⟩
  intro v hv hlt hPv
  have hmin := Nat.find_min' hex ⟨v, hv.trans hu, rfl, hPv⟩
  omega
def TuplePrimeAt (w : List SignedStep) (p i : ℕ) : Prop :=
  p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple
def Qa9 (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j
def Qa6 (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ Qa9 w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ Qad h (w.drop a)
def Qds (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
    (w : List SignedStep) : Prop :=
  PositiveWord h x w ∧ MinimalWord (Qa6 h s supply) w
def ProhibitedSite (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) : Prop :=
  ∃ w, Qds h s supply x w
theorem PositiveWord.not_prohibited_orientedInfix {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {u w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y)
    (hu : OrientedInfix u w) : ¬Qa6 h s supply u := by
  intro hpro
  obtain ⟨v, hv, hmin⟩ := QeS (Qa6 h s supply) u hpro
  obtain ⟨y, hy, hpositive⟩ := hw.orientedInfix (hv.trans hu)
  exact hsurvive y hy ⟨v, hpositive, hmin⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qa8 {α : Type*} (P : α → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ p i j k, a ≤ i → i ≤ j → j ≤ k → k < b → P p i → P p k → P p j
def OccurrenceHole {α : Type*} (P : α → ℕ → Prop) (n : ℕ) (p : α) (i j : ℕ) : Prop :=
  i < j ∧ j < n ∧ P p i ∧ P p j ∧ ∃ k, i < k ∧ k < j ∧ ¬P p k
lemma QfY {α : Type*} (P : α → ℕ → Prop) (n : ℕ) :
    ¬Qa8 P 0 n ↔ ∃ p i j, OccurrenceHole P n p i j := by
  classical
  constructor
  · intro h
    simp only [Qa8, not_forall] at h
    obtain ⟨p, i, k, j, h⟩ := h
    obtain ⟨_, hik, hkj, hjn, hpi, hpj, hpk⟩ := h
    have hik' : i < k := lt_of_le_of_ne hik (fun heq => hpk (heq ▸ hpi))
    have hkj' : k < j := lt_of_le_of_ne hkj (fun heq => hpk (heq.symm ▸ hpj))
    exact ⟨p, i, j, hik'.trans hkj', hjn, hpi, hpj, k, hik', hkj', hpk⟩
  · rintro ⟨p, i, j, hij, hjn, hpi, hpj, k, hik, hkj, hpk⟩ h
    exact hpk (h p i k j (Nat.zero_le _) hik.le hkj.le hjn hpi hpj)
theorem QeV {α : Type*} (P : α → ℕ → Prop) (n : ℕ)
    (h : ¬Qa8 P 0 n) :
    ∃ p i j, OccurrenceHole P n p i j ∧
      (∀ k, i < k → k < j → ¬P p k) ∧ Qa8 P i j := by
  classical
  obtain ⟨p, i, j, hgap⟩ := (QfY P n).mp h
  have hex : ∃ d : ℕ, ∃ p i j, OccurrenceHole P n p i j ∧ j - i = d :=
    ⟨j - i, p, i, j, hgap, rfl⟩
  obtain ⟨p, i, j, hgap, hlength⟩ := Nat.find_spec hex
  have hmin (q : α) (u v : ℕ) (huv : OccurrenceHole P n q u v) : j - i ≤ v - u := by
    have h := Nat.find_min' hex ⟨q, u, v, huv, rfl⟩
    omega
  rcases hgap with ⟨hij, hjn, hpi, hpj, r, hir, hrj, hpr⟩
  refine ⟨p, i, j, ⟨hij, hjn, hpi, hpj, r, hir, hrj, hpr⟩, ?_, ?_⟩
  · intro k hik hkj hpk
    rcases lt_trichotomy r k with hrk | hrk | hrk
    · have h := hmin p i k ⟨hik, hkj.trans hjn, hpi, hpk, r, hir, hrk, hpr⟩
      omega
    · exact hpr (hrk ▸ hpk)
    · have h := hmin p k j ⟨hkj, hjn, hpk, hpj, r, hrk, hrj, hpr⟩
      omega
  · intro q a b c hia hab hbc hcj hqa hqc
    by_contra hqb
    have hab' : a < b := lt_of_le_of_ne hab (fun heq => hqb (heq ▸ hqa))
    have hbc' : b < c := lt_of_le_of_ne hbc (fun heq => hqb (heq.symm ▸ hqc))
    have h := hmin q a c ⟨hab'.trans hbc', hcj.trans hjn, hqa, hqc, b, hab', hbc', hqb⟩
    omega
def QaN (D : ℕ → ℤ) (a b : ℕ) : ℤ := ∑ i ∈ Ico a b, D i
lemma QbY (D : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    QaN D a b = (∑ i ∈ range b, D i) - ∑ i ∈ range a, D i :=
  sum_Ico_eq_sub D hab
lemma QcV (D : ℕ → ℤ) {a b : ℕ} (hab : a < b) :
    QaN D a b = D a + QaN D (a + 1) b := by
  rw [QbY D hab.le,
    QbY D (by omega), sum_range_succ]
  ring
@[simp] lemma QcW (D : ℕ → ℤ) (a : ℕ) :
    QaN D a (a + 1) = D a := by simp [QaN]
def QbP {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (a b : ℕ) : Prop :=
  a + 2 < b ∧ Qa8 P a b ∧
  ∃ p, P p a ∧ ¬P p (b - 1) ∧ ∃ c, a < c ∧ c + 1 < b ∧
    (prime p : ℤ) ∣ QaN D c b
lemma Qer {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (x : ℤ) (n : ℕ)
    (hpositive : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ x + ∑ a ∈ range i, D a)
    {p : α} {i j : ℕ} (hij : i ≤ j) (hj : j < n) (hi : P p i) (hjP : P p j) :
    (prime p : ℤ) ∣ QaN D i j := by
  have hleft := hpositive p i (lt_of_le_of_lt hij hj) hi
  have hright := hpositive p j hj hjP
  have hsub := hright.sub hleft
  rw [QbY D hij]
  convert! hsub using 1; ring
theorem QdH {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (x : ℤ) (n : ℕ)
    (hpositive : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ x + ∑ a ∈ range i, D a)
    (hon : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ D i)
    (hoff : ∀ p i, (∃ j, j < n ∧ P p j) → i < n → ¬P p i → ¬(prime p : ℤ) ∣ D i)
    (havoid : ∀ a b, b ≤ n → ¬QbP P D prime a b) :
    Qa8 P 0 n := by
  classical
  by_contra h
  obtain ⟨p, i, j, hhole, hgap, hlocal⟩ := QeV P n h
  obtain ⟨hij, hjn, hpi, hpj, k, hik, hkj, _⟩ := hhole
  have hsum := Qer P D prime x n hpositive hij.le hjn hpi hpj
  have hfirst := hon p i (hij.trans hjn) hpi
  have htail : (prime p : ℤ) ∣ QaN D (i + 1) j := by
    rw [QcV D hij] at hsum
    have hd := hsum.sub hfirst
    convert! hd using 1; ring
  have hlength : i + 2 < j := by
    by_contra hlen
    have heq : j = i + 2 := by omega
    subst j
    rw [show i + 2 = (i + 1) + 1 by omega, QcW] at htail
    exact hoff p (i + 1) ⟨i, by omega, hpi⟩ (by omega) (hgap (i + 1) (by omega) (by omega)) htail
  apply havoid i j hjn.le
  exact ⟨hlength, hlocal, p, hpi, hgap (j - 1) (by omega) (by omega),
    i + 1, by omega, by omega, htail⟩
theorem QdG {α : Type*} (P : α → ℕ → Prop) (D : ℕ → ℤ)
    (prime : α → ℕ) (n : ℕ) (hinterval : Qa8 P 0 n)
    (hon : ∀ p i, i < n → P p i → (prime p : ℤ) ∣ D i)
    (hoff : ∀ p i, (∃ j, j < n ∧ P p j) → i < n → ¬P p i → ¬(prime p : ℤ) ∣ D i)
    (hstep : ∀ i, i < n → D i ≠ 0)
    (hchange : ∀ i, i + 1 < n → ∃ p, P p i ∧ ¬P p (i + 1))
    (havoid : ∀ a b, b ≤ n → ¬QbP P D prime a b) :
    ∀ a b, a < b → b ≤ n → QaN D a b ≠ 0 := by
  intro a b hab hbn hzero
  by_cases hshort : b = a + 1
  · subst b
    exact hstep a (by omega) (by simpa using hzero)
  have hab2 : a + 1 < b := by omega
  obtain ⟨p, hpa, hpnext⟩ := hchange a (by omega)
  have hplast : ¬P p (b - 1) := by
    intro hp
    exact hpnext (hinterval p a (a + 1) (b - 1) (Nat.zero_le _) (by omega)
      (by omega) (by omega) hpa hp)
  have htail : (prime p : ℤ) ∣ QaN D (a + 1) b := by
    have hfirst := hon p a (by omega) hpa
    rw [QcV D hab] at hzero
    have heq : QaN D (a + 1) b = -D a := by omega
    rw [heq]
    exact hfirst.neg_right
  by_cases htwo : b = a + 2
  · subst b
    rw [show a + 2 = (a + 1) + 1 by omega, QcW] at htail
    exact hoff p (a + 1) ⟨a, by omega, hpa⟩ (by omega) hpnext htail
  apply havoid a b hbn
  refine ⟨by omega, ?_, p, hpa, hplast, a + 1, by omega, by omega, htail⟩
  intro q i j k hai hij hjk hkb hqi hqk
  exact hinterval q i j k (by omega) hij hjk (by omega) hqi hqk
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def Qav (h : ℕ) (w : List SignedStep) (i : ℕ) : ℤ :=
  ((w[i]?).map (SignedStep.displacement h)).getD 0
@[simp] lemma QhO (h : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qav h (a :: w) 0 = a.displacement h := rfl
@[simp] lemma QhN (h i : ℕ) (a : SignedStep) (w : List SignedStep) :
    Qav h (a :: w) (i + 1) = Qav h w i := rfl
lemma Qcu (h : ℕ) (w : List SignedStep) (n : ℕ) :
    Qad h (w.take n) = ∑ i ∈ range n, Qav h w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
      cases w with
      | nil => simp [Qav]
      | cons a w =>
          rw [List.take_succ_cons, Qbm, Finset.sum_range_succ']
          simp only [QhO, QhN, ih]
          ring
def wordSlice (w : List SignedStep) (a b : ℕ) : List SignedStep := (w.drop a).take (b - a)
lemma Qb6 (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    (wordSlice w a b).length = b - a := by
  simp only [wordSlice, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)
lemma wordSlice_split (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    w.take a ++ wordSlice w a b = w.take b := by
  have h := List.take_append_drop a (w.take b)
  simpa only [List.take_take, Nat.min_eq_left hab, List.drop_take, wordSlice] using h
lemma wordSlice_infix (w : List SignedStep) (a b : ℕ) : wordSlice w a b <:+: w := by
  refine ⟨w.take a, (w.drop a).drop (b - a), ?_⟩
  change (w.take a ++ (w.drop a).take (b - a)) ++ (w.drop a).drop (b - a) = w
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
lemma Qcv (h : ℕ) (w : List SignedStep) {a b : ℕ} (hab : a ≤ b) :
    Qad h (wordSlice w a b) = QaN (Qav h w) a b := by
  have hs := congrArg (Qad h) (wordSlice_split w hab)
  rw [Qb5, Qcu, Qcu] at hs
  rw [QbY _ hab]
  omega
lemma wordSlice_drop (w : List SignedStep) {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (wordSlice w a b).drop (c - a) = wordSlice w c b := by
  simp only [wordSlice, List.drop_take, List.drop_drop]
  rw [show b - a - (c - a) = b - c by omega,
    show a + (c - a) = c by omega]
lemma Qa5 (w : List SignedStep) (a b p i : ℕ) (hi : i < b - a) :
    TuplePrimeAt (wordSlice w a b) p i ↔ TuplePrimeAt w p (a + i) := by
  unfold TuplePrimeAt wordSlice
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
lemma TuplePrimeAt.index_lt {w : List SignedStep} {p i : ℕ} (hp : TuplePrimeAt w p i) :
    i < w.length := by
  obtain ⟨_, a, ha, _⟩ := hp
  exact (List.getElem?_eq_some_iff.mp ha).1
lemma QgC (h s : ℕ) (supply : ℕ → ℕ → Prop)
    (w : List SignedStep) (hlen : w.length ≤ s)
    (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) {a b : ℕ}
    (hb : b ≤ w.length)
    (hpro : QbP (TuplePrimeAt w) (Qav h w) id a b) :
    Qa6 h s supply (wordSlice w a b) := by
  rcases hpro with ⟨hlenab, hinterval, p, hfirst, hlast, c, hac, hcb, hdiv⟩
  have hab : a ≤ b := by omega
  have hlength := Qb6 w hab hb
  refine ⟨by omega, by omega, ?_, (hchain.drop a).take (b - a), ?_, p, ?_, ?_,
    c - a, by omega, by omega, ?_⟩
  · intro t ht
    exact hsupply t ((wordSlice_infix w a b).subset ht)
  · intro q i j k hij hjk hk hqi hqk
    have hi : i < b - a := by omega
    have hj : j < b - a := by omega
    have hk' : k < b - a := by omega
    apply (Qa5 w a b q j hj).mpr
    apply hinterval q (a + i) (a + j) (a + k) (by omega) (by omega) (by omega) (by omega)
    · exact (Qa5 w a b q i hi).mp hqi
    · exact (Qa5 w a b q k hk').mp hqk
  · simpa only [Nat.add_zero] using (Qa5 w a b p 0 (by omega)).mpr hfirst
  · intro hp
    have hp' := (Qa5 w a b p ((wordSlice w a b).length - 1) (by omega)).mp hp
    have heq : a + ((wordSlice w a b).length - 1) = b - 1 := by omega
    exact hlast (heq ▸ hp')
  · rw [wordSlice_drop w hac.le (by omega), Qcv h w (by omega)]
    exact hdiv
theorem PositiveWord.avoids_prohibitedIntervals {h s : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y)
    (hlen : w.length ≤ s) (hsupply : ∀ t ∈ w, supply t.tuple t.padding)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ a b, b ≤ w.length → ¬QbP (TuplePrimeAt w) (Qav h w) id a b := by
  intro a b hb hpro
  have hword := QgC h s supply w hlen hsupply hchain hb hpro
  exact hw.not_prohibited_orientedInfix hsurvive (Or.inl (wordSlice_infix w a b)) hword
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
lemma Qbl (w : List SignedStep) (p i : ℕ) (hi : i < w.length) :
    TuplePrimeAt w p i ↔ p.Prime ∧ p ∣ w[i].tuple := by
  simp [TuplePrimeAt, List.getElem?_eq_getElem hi]
lemma Qb7 (h : ℕ) (w : List SignedStep) (i : ℕ) (hi : i < w.length) :
    Qav h w i = w[i].displacement h := by
  simp [Qav, List.getElem?_eq_getElem hi]
lemma Qdk {h p i : ℕ} {w : List SignedStep} (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ Qav h w i := by
  have hi := hp.index_lt
  have hpd := ((Qbl w p i hi).mp hp).2
  have hcast : (p : ℤ) ∣ (w[i].tuple : ℤ) := by exact_mod_cast hpd
  rw [Qb7 h w i hi]
  exact (hcast.mul_left (w[i].padding : ℤ)).trans (w[i].QcL h)
lemma PositiveWord.tuplePrime_departure {h p i : ℕ} {x : ℤ} {w : List SignedStep}
    (hw : PositiveWord h x w) (hp : TuplePrimeAt w p i) :
    (p : ℤ) ∣ x + Qad h (w.take i) := by
  induction w generalizing x i with
  | nil => simp [TuplePrimeAt] at hp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      cases i with
      | zero =>
          have hp' := (Qbl (a :: w) p 0 (by simp)).mp hp
          have hcast : (p : ℤ) ∣ (a.tuple : ℤ) := by exact_mod_cast hp'.2
          simpa only [List.take_zero, QhL, add_zero] using
            (hcast.mul_left (a.padding : ℤ)).trans ha
      | succ i =>
          have hp' : TuplePrimeAt w p i := by simpa [TuplePrimeAt] using hp
          simpa only [List.take_succ_cons, Qbm, add_assoc] using ih hw hp'
lemma PositiveWord.tuplePrime_departure_sum {h : ℕ} {x : ℤ} {w : List SignedStep}
    (hw : PositiveWord h x w) : ∀ p i, i < w.length → TuplePrimeAt w p i →
      (p : ℤ) ∣ x + ∑ a ∈ range i, Qav h w a := by
  intro p i _ hp
  rw [← Qcu]
  exact hw.tuplePrime_departure hp
lemma Qdv (w : List SignedStep) (J : ℕ)
    (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple)) :
    ∀ i, i + 1 < w.length → ∃ p, TuplePrimeAt w p i ∧ ¬TuplePrimeAt w p (i + 1) := by
  intro i hi
  have hi0 : i < w.length := by omega
  have ha := List.getElem_mem hi0
  have hb := List.getElem_mem hi
  have hneq : w[i].tuple ≠ w[i + 1].tuple := (List.isChain_iff_getElem.mp hchain) i hi
  have hsets : w[i].tuple.primeFactors ≠ w[i + 1].tuple.primeFactors := by
    intro heq
    apply hneq
    calc
      _ = ∏ p ∈ w[i].tuple.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq _ ha)).symm
      _ = ∏ p ∈ w[i + 1].tuple.primeFactors, p := by rw [heq]
      _ = _ := Nat.prod_primeFactors_of_squarefree (hsq _ hb)
  have hnot : ¬w[i].tuple.primeFactors ⊆ w[i + 1].tuple.primeFactors := by
    intro hsub
    apply hsets
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard _ ha, hcard _ hb])
  obtain ⟨p, hpa, hpb⟩ := Finset.not_subset.mp hnot
  have hp := Nat.mem_primeFactors.mp hpa
  refine ⟨p, (Qbl w p i hi0).mpr ⟨hp.1, hp.2.1⟩, ?_⟩
  intro hpi
  have hpbi := (Qbl w p (i + 1) hi).mp hpi
  exact hpb (Nat.mem_primeFactors.mpr ⟨hpbi.1, hpbi.2, (hsq _ hb).ne_zero⟩)
lemma Qdq {h : ℕ} {w : List SignedStep}
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding) :
    ∀ p i, (∃ j, j < w.length ∧ TuplePrimeAt w p j) → i < w.length →
      ¬TuplePrimeAt w p i → ¬(p : ℤ) ∣ Qav h w i := by
  intro p i hseen hi hnot
  obtain ⟨j, _, hpj⟩ := hseen
  have hp := hpj.1
  have hdata := hsupport p j hpj
  have ha := List.getElem_mem hi
  have htuple : ¬p ∣ w[i].tuple := by
    intro hdiv
    exact hnot ((Qbl w p i hi).mpr ⟨hp, hdiv⟩)
  rw [Qb7 h w i hi]
  exact w[i].QgA h p hp hdata.1 (hdata.2 _ ha) htuple
lemma QhQ {h : ℕ} {w : List SignedStep} (hh : 0 < h)
    (hq : ∀ a ∈ w, 0 < a.padding) (hd : ∀ a ∈ w, Squarefree a.tuple) :
    ∀ i, i < w.length → Qav h w i ≠ 0 := by
  intro i hi
  rw [Qb7 h w i hi]
  have ha := List.getElem_mem hi
  have hq' : (w[i].padding : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hq _ ha))
  have hd' : (w[i].tuple : ℤ) ≠ 0 := by exact_mod_cast (hd _ ha).ne_zero
  have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  unfold SignedStep.displacement
  split <;> simp_all
theorem PositiveWord.block_geometry {h s J : ℕ} {supply : ℕ → ℕ → Prop}
    {x : ℤ} {w : List SignedStep} (hw : PositiveWord h x w) (hh : 0 < h)
    (hlen : w.length ≤ s) (heligible : ∀ a ∈ w, supply a.tuple a.padding)
    (hq : ∀ a ∈ w, 0 < a.padding) (hsq : ∀ a ∈ w, Squarefree a.tuple)
    (hcard : ∀ a ∈ w, a.tuple.primeFactors.card = J)
    (hchain : w.IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt w p j → ¬p ∣ h ∧ ∀ a ∈ w, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y) :
    Qa9 w ∧
      ∀ a b, a < b → b ≤ w.length → Qad h (wordSlice w a b) ≠ 0 := by
  have havoid := hw.avoids_prohibitedIntervals hsurvive hlen heligible hchain
  have hinterval := QdH (TuplePrimeAt w) (Qav h w)
    id x w.length hw.tuplePrime_departure_sum (fun _ _ _ hp => Qdk hp)
    (Qdq hsupport) havoid
  refine ⟨?_, ?_⟩
  · intro p i j k hij hjk hk hpi hpk
    exact hinterval p i j k (Nat.zero_le _) hij hjk hk hpi hpk
  · intro a b hab hbw
    rw [Qcv h w hab.le]
    exact QdG (TuplePrimeAt w) (Qav h w) id w.length
      hinterval (fun _ _ _ hp => Qdk hp) (Qdq hsupport)
      (QhQ hh hq hsq) (Qdv w J hsq hcard hchain)
      havoid a b hab hbw
end TPC
end OAI
namespace OAI
namespace TPC
lemma Qa9.slice {w : List SignedStep} (hw : Qa9 w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) : Qa9 (wordSlice w a b) := by
  have hlen := Qb6 w hab hb
  intro p i j k hij hjk hk hpi hpk
  have hi : i < b - a := by omega
  have hj : j < b - a := by omega
  have hk' : k < b - a := by omega
  apply (Qa5 w a b p j hj).mpr
  exact hw p (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    ((Qa5 w a b p i hi).mp hpi)
    ((Qa5 w a b p k hk').mp hpk)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι W A : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
noncomputable def QbN (I : W → (ι → A) → Bool) (x : ι → A) : ℝ :=
  ∏ w : W, (1 - if I w x then 1 else 0)
end TPC
end OAI
namespace OAI
namespace TPC
structure Qai (α : Type*) where
  length : ℕ
  label : ℕ → α
  forward : ℕ → Bool
  padding : ℕ → ℕ
  otherColumns : ℕ → ℕ
namespace Qai
variable {α : Type*}
def step (w : Qai α) (value : α → ℕ) (j : ℕ) : SignedStep :=
  ⟨w.forward j,value (w.label j) * w.otherColumns j,w.padding j⟩
def word (w : Qai α) (value : α → ℕ) : List SignedStep :=
  List.ofFn (fun j : Fin w.length => w.step value j)
def coefficient (w : Qai α) (h j : ℕ) : ℤ :=
  (if w.forward j then 1 else -1) * (h : ℤ) * w.padding j * w.otherColumns j
@[simp] lemma word_length (w : Qai α) (value : α → ℕ) :
    (w.word value).length = w.length := by simp [word]
lemma displacement (w : Qai α) (h : ℕ) (value : α → ℕ)
    (j : ℕ) (hj : j < w.length) :
    Qav h (w.word value) j = w.coefficient h j * value (w.label j) := by
  rw [Qb7 h (w.word value) j (by simpa using hj)]
  simp only [word, List.getElem_ofFn, step, SignedStep.displacement, SignedStep.forward, SignedStep.tuple, SignedStep.padding, coefficient, Nat.cast_mul]
  ring
end Qai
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
@[simp] lemma QbC (t : BinaryTree V) : (forestNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node v l r hl hr => simp [forestNodes, hl, hr]
lemma QcQ (t : BinaryTree V) : forestRoots t ⊆ forestNodes t := by
  induction t with
  | nil => simp [forestRoots, forestNodes]
  | node v l r hl hr =>
      intro x hx
      simp only [forestRoots, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [forestNodes]
      · simp [forestNodes, hr hx]
lemma Qe3 (t : BinaryTree V) {x y : V} (h : forestAdjacent t x y) :
    x ∈ forestNodes t ∧ y ∈ forestNodes t := by
  induction t with
  | nil => exact h.elim
  | node v l r hl hr =>
      rcases h with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ | h | h
      · simp [forestNodes, QcQ l hy]
      · simp [forestNodes, QcQ l hx]
      · obtain ⟨hx, hy⟩ := hl h
        simp [forestNodes, hx, hy]
      · obtain ⟨hx, hy⟩ := hr h
        simp [forestNodes, hx, hy]
def Qay [DecidableEq V] (parent leaf : V) : BinaryTree V → BinaryTree V
  | .nil => .nil
  | .node v children siblings =>
      if v = parent then .node v (.node leaf .nil children) siblings
      else .node v (Qay parent leaf children) (Qay parent leaf siblings)
lemma QbQ [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (hp : parent ∉ forestNodes t) : Qay parent leaf t = t := by
  induction t with
  | nil => rfl
  | node v l r hl hr =>
      have hv : v ≠ parent := by intro h; subst v; exact hp (by simp [forestNodes])
      have hpl : parent ∉ forestNodes l := by intro h; exact hp (by simp [forestNodes, h])
      have hpr : parent ∉ forestNodes r := by intro h; exact hp (by simp [forestNodes, h])
      simp only [Qay, if_neg hv, hl hpl, hr hpr]
@[simp] lemma Qdz [DecidableEq V] (parent leaf : V) (t : BinaryTree V) :
    forestRoots (Qay parent leaf t) = forestRoots t := by
  induction t with
  | nil => rfl
  | node v l r hl hr =>
      by_cases hv : v = parent <;> simp [Qay, hv, forestRoots, hr]
lemma Qcy [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hp : parent ∈ forestNodes t) :
    (forestNodes (Qay parent leaf t)).Perm (leaf :: forestNodes t) := by
  induction t with
  | nil => simp [forestNodes] at hp
  | node v l r hl hr =>
      have hnodup := List.nodup_cons.mp ht
      have hparts := List.nodup_append.mp hnodup.2
      by_cases hv : v = parent
      · simp only [Qay, if_pos hv, forestNodes, List.nil_append]
        exact List.Perm.swap _ _ _
      · have hp' : parent ∈ forestNodes l ∨ parent ∈ forestNodes r := by
          simpa only [forestNodes, List.mem_cons, List.mem_append, Ne.symm hv, false_or] using hp
        rcases hp' with hp' | hp'
        · have hpr : parent ∉ forestNodes r := by
            intro hpr
            exact hparts.2.2 parent hp' parent hpr rfl
          rw [Qay, if_neg hv, QbQ parent leaf r hpr]
          simp only [forestNodes]
          exact ((hl hparts.1 hp').append_right _).cons v |>.trans (List.Perm.swap _ _ _)
        · have hpl : parent ∉ forestNodes l := by
            intro hpl
            exact hparts.2.2 parent hpl parent hp' rfl
          rw [Qay, if_neg hv, QbQ parent leaf l hpl]
          simp only [forestNodes]
          have hperm := ((hr hparts.2.1 hp').append_left (forestNodes l)).cons v
          exact hperm.trans ((List.perm_middle.cons v).trans (List.Perm.swap _ _ _))
private lemma QfU (A B C D E F : Prop) :
    (A ∨ B ∨ (C ∨ E ∨ F) ∨ D) ↔ (A ∨ B ∨ C ∨ D) ∨ E ∨ F := by
  tauto
lemma Qdx [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hp : parent ∈ forestNodes t) (x y : V) :
    forestAdjacent (Qay parent leaf t) x y ↔
      forestAdjacent t x y ∨ (x = parent ∧ y = leaf) ∨ (y = parent ∧ x = leaf) := by
  induction t with
  | nil => simp [forestNodes] at hp
  | node v l r hl hr =>
      have hnodup := List.nodup_cons.mp ht
      have hparts := List.nodup_append.mp hnodup.2
      by_cases hv : v = parent
      · subst v
        rw [Qay, if_pos rfl]
        simp only [forestAdjacent, forestRoots, List.mem_cons,
          List.not_mem_nil, and_false, false_or, and_or_left]
        constructor
        · rintro ((h | h) | (h | h) | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · rintro ((h | h | h | h) | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl (Or.inl h))
      · have hp' : parent ∈ forestNodes l ∨ parent ∈ forestNodes r := by
          simpa only [forestNodes, List.mem_cons, List.mem_append, Ne.symm hv, false_or] using hp
        rcases hp' with hp' | hp'
        · have hpr : parent ∉ forestNodes r := by
            intro hpr
            exact hparts.2.2 parent hp' parent hpr rfl
          rw [Qay, if_neg hv, QbQ parent leaf r hpr]
          simp only [forestAdjacent, Qdz, hl hparts.1 hp']
          exact QfU _ _ _ _ _ _
        · have hpl : parent ∉ forestNodes l := by
            intro hpl
            exact hparts.2.2 parent hpl parent hp' rfl
          rw [Qay, if_neg hv, QbQ parent leaf l hpl]
          simp only [forestAdjacent, hr hparts.2.1 hp', or_assoc]
lemma Qdy [DecidableEq V] (parent leaf : V) (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hp : parent ∈ forestNodes t) (hf : leaf ∉ forestNodes t) :
    (forestNodes (Qay parent leaf t)).Nodup := by
  exact (Qcy parent leaf t ht hp).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨hf, ht⟩)
@[simp] lemma forestNodes_map {W : Type*} (f : V → W) (t : BinaryTree V) :
    forestNodes (t.map f) = (forestNodes t).map f := by
  induction t <;> simp [BinaryTree.map, forestNodes, *]
@[simp] lemma forestRoots_map {W : Type*} (f : V → W) (t : BinaryTree V) :
    forestRoots (t.map f) = (forestRoots t).map f := by
  induction t <;> simp [BinaryTree.map, forestRoots, *]
lemma QbW {W : Type*} (f : V → W) (hf : Function.Injective f)
    (t : BinaryTree V) (x y : V) :
    forestAdjacent (t.map f) (f x) (f y) ↔ forestAdjacent t x y := by
  induction t <;> simp [BinaryTree.map, forestAdjacent, hf.eq_iff, *]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
theorem Qe0 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ x : V, ∀ y z : V, G.Adj x y → G.Adj x z → y = z := by
  classical
  let v : V := Classical.choice inferInstance
  let C := G.connectedComponentMk v
  have htree : C.toSimpleGraph.IsTree := hG.isTree_connectedComponent C
  let : Fintype C := Fintype.ofFinite C
  by_cases hsub : Subsingleton C
  · let : Subsingleton C := hsub
    refine ⟨v, ?_⟩
    intro y z hxy hxz
    have hyv : y = v := congrArg Subtype.val (Subsingleton.elim
      (⟨y, C.mem_supp_of_adj_mem_supp (show v ∈ C from rfl) hxy⟩ : C) ⟨v, rfl⟩)
    exact (hxy.ne hyv.symm).elim
  · let : Nontrivial C := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x, hx⟩ := htree.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
    refine ⟨x.val, ?_⟩
    intro y z hxy hxz
    let y' : C := ⟨y, C.mem_supp_of_adj_mem_supp x.property hxy⟩
    let z' : C := ⟨z, C.mem_supp_of_adj_mem_supp x.property hxz⟩
    have hy' : C.toSimpleGraph.Adj x y' := hxy
    have hz' : C.toSimpleGraph.Adj x z' := hxz
    exact congrArg Subtype.val ((huniq y' hy').trans (huniq z' hz').symm)
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
universe u
theorem QeQ {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ t : BinaryTree V, (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
      ∀ a b, forestAdjacent t a b ↔ G.Adj a b := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Type u) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.IsAcyclic →
        ∃ t : BinaryTree V, (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
          ∀ a b, forestAdjacent t a b ↔ G.Adj a b by
    exact h _ V rfl G hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst hcard G hG
    by_cases hn : n = 0
    · let : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn)
      exact ⟨.nil, by simp [forestNodes], isEmptyElim, fun a => isEmptyElim a⟩
    · let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x, hx⟩ := Qe0 G hG
      let W := {v : V // v ≠ x}
      let H : SimpleGraph W := G.comap Subtype.val
      have hW : Fintype.card W < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := x) (by simp)
      have hH : H.IsAcyclic := hG.of_comap ⟨Subtype.val, Subtype.val_injective⟩
      obtain ⟨t, ht, hcover, hadj⟩ := ih (Fintype.card W) hW W rfl H hH
      let u := t.map (Subtype.val : W → V)
      have hu : (forestNodes u).Nodup := by
        rw [forestNodes_map]
        exact ht.map Subtype.val_injective
      have hnx : x ∉ forestNodes u := by
        rw [forestNodes_map, List.mem_map]
        rintro ⟨v, _, hv⟩
        exact v.property hv
      have hcov (v : V) (hv : v ≠ x) : v ∈ forestNodes u := by
        rw [forestNodes_map]
        exact List.mem_map.mpr ⟨⟨v, hv⟩, hcover _, rfl⟩
      have hOld (a b : V) : forestAdjacent u a b ↔ a ≠ x ∧ b ≠ x ∧ G.Adj a b := by
        constructor
        · intro h
          have hm := Qe3 u h
          have ha : a ≠ x := by intro hax; subst a; exact hnx hm.1
          have hb : b ≠ x := by intro hbx; subst b; exact hnx hm.2
          refine ⟨ha, hb, ?_⟩
          have hh := (QbW (Subtype.val : W → V) Subtype.val_injective t
            (⟨a, ha⟩ : W) (⟨b, hb⟩ : W)).mp h
          exact (hadj _ _).mp hh
        · rintro ⟨ha, hb, h⟩
          exact (QbW (Subtype.val : W → V) Subtype.val_injective t
            (⟨a, ha⟩ : W) (⟨b, hb⟩ : W)).mpr ((hadj _ _).mpr h)
      by_cases hneigh : ∃ p, G.Adj x p
      · obtain ⟨p, hxp⟩ := hneigh
        have hp : p ≠ x := hxp.ne.symm
        let s := Qay p x u
        have hsperm := Qcy p x u hu (hcov p hp)
        refine ⟨s, Qdy p x u hu (hcov p hp) hnx, ?_, ?_⟩
        · intro v
          apply hsperm.mem_iff.mpr
          by_cases hv : v = x
          · simp [hv]
          · simp [hcov v hv]
        · intro a b
          rw [Qdx p x u hu (hcov p hp), hOld]
          constructor
          · rintro (⟨_, _, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hab
            · exact hxp.symm
            · exact hxp
          · intro hab
            by_cases ha : a = x
            · right; right
              subst a
              exact ⟨(hx b p hab hxp), rfl⟩
            · by_cases hb : b = x
              · right; left
                subst b
                exact ⟨hx a p hab.symm hxp, rfl⟩
              · exact Or.inl ⟨ha, hb, hab⟩
      · refine ⟨.node x .nil u, ?_, ?_, ?_⟩
        · simpa only [forestNodes, List.nil_append] using List.nodup_cons.mpr ⟨hnx, hu⟩
        · intro v
          by_cases hv : v = x
          · simp [forestNodes, hv]
          · simp [forestNodes, hcov v hv]
        · intro a b
          simp only [forestAdjacent, forestRoots, List.not_mem_nil, and_false, false_or]
          rw [hOld]
          constructor
          · exact And.right ∘ And.right
          · intro hab
            have ha : a ≠ x := by intro heq; subst a; exact hneigh ⟨b, hab⟩
            have hb : b ≠ x := by intro heq; subst b; exact hneigh ⟨a, hab.symm⟩
            exact ⟨ha, hb, hab⟩
lemma Qck {V : Type*} [Fintype V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) :
    t.numNodes = Fintype.card V := by
  rw [← QbC]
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
lemma QcR (t : BinaryTree V) (f g : V → W)
    (h : ∀ x ∈ forestNodes t, f x = g x) : t.map f = t.map g := by
  induction t with
  | nil => rfl
  | node v l r hl hr =>
      simp only [BinaryTree.map]
      congr 1
      · exact h v (by simp [forestNodes])
      · exact hl (fun x hx => h x (by simp [forestNodes, hx]))
      · exact hr (fun x hx => h x (by simp [forestNodes, hx]))
@[simp] lemma QcS (f : V → W) (t : BinaryTree V) :
    (t.map f).numNodes = t.numNodes := by
  induction t <;> simp [BinaryTree.map, *]
def numberForest : BinaryTree V → ℕ → BinaryTree ℕ
  | .nil, _ => .nil
  | .node _ l r, start =>
      .node start (numberForest l (start + 1)) (numberForest r (start + 1 + l.numNodes))
@[simp] lemma Qf1 (f : V → W) (t : BinaryTree V) (start : ℕ) :
    numberForest (t.map f) start = numberForest t start := by
  induction t generalizing start <;> simp [BinaryTree.map, numberForest, *]
lemma QfZ [DecidableEq V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (start : ℕ) :
    numberForest t start = t.map (fun v => start + (forestNodes t).idxOf v) := by
  induction t generalizing start with
  | nil => rfl
  | node v l r hl hr =>
      have hn := List.nodup_cons.mp ht
      have hp := List.nodup_append.mp hn.2
      simp only [numberForest, BinaryTree.map]
      congr 1
      · simp [forestNodes]
      · rw [hl hp.1 (start + 1)]
        apply QcR
        intro x hx
        have hv : v ≠ x := by intro heq; subst x; exact hn.1 (List.mem_append_left _ hx)
        simp only [forestNodes, List.idxOf_cons_ne _ hv, List.idxOf_append_of_mem hx]
        omega
      · rw [hr hp.2.1 (start + 1 + l.numNodes)]
        apply QcR
        intro x hx
        have hv : v ≠ x := by intro heq; subst x; exact hn.1 (List.mem_append_right _ hx)
        have hxl : x ∉ forestNodes l := by
          intro hxl
          exact hp.2.2 x hxl x hx rfl
        simp only [forestNodes, List.idxOf_cons_ne _ hv, List.idxOf_append_of_notMem hxl,
          QbC]
        omega
theorem Qf0 (t : BinaryTree V) (s : BinaryTree W)
    (hts : t.map (fun _ => ()) = s.map (fun _ => ())) (start : ℕ) :
    numberForest t start = numberForest s start := by
  have h := congrArg (fun a => numberForest a start) hts
  simpa only [Qf1] using h
lemma Qb3 [DecidableEq V] (t : BinaryTree V)
    (hcover : ∀ v, v ∈ forestNodes t) :
    Function.Injective (fun v => (forestNodes t).idxOf v) := by
  intro x y hxy
  exact (List.idxOf_inj (hcover x)).mp hxy
theorem Qc0 [DecidableEq V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hcover : ∀ v, v ∈ forestNodes t) (x y : V) :
    forestAdjacent (numberForest t 0) ((forestNodes t).idxOf x) ((forestNodes t).idxOf y) ↔
      forestAdjacent t x y := by
  rw [QfZ t ht 0]
  simpa only [zero_add] using QbW
    (fun v => (forestNodes t).idxOf v) (Qb3 t hcover) t x y
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph BinaryTree
variable {V W : Type*}
def Qci [DecidableEq V] (t : BinaryTree V)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t) :
    V ≃ Fin (forestNodes t).length :=
  (List.Nodup.getEquivOfForallMemList (forestNodes t) ht hc).symm
lemma Qfa (t : BinaryTree V) (s : BinaryTree W)
    (h : t.map (fun _ => ()) = s.map (fun _ => ())) :
    (forestNodes t).length = (forestNodes s).length := by
  simpa only [QbC, QcS] using congrArg numNodes h
def QaS [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) : V ≃ W :=
  (Qci t ht hc).trans
    ((finCongr (Qfa t s hshape)).trans (Qci s hs hd).symm)
@[simp] theorem QbD [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) (v : V) :
    (forestNodes s).idxOf (QaS t s ht hc hs hd hshape v) =
      (forestNodes t).idxOf v := by
  change (Qci s hs hd (QaS t s ht hc hs hd hshape v)).val = _
  simp only [QaS, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl
theorem Qe7 [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) (a b : V) :
    forestAdjacent s (QaS t s ht hc hs hd hshape a)
      (QaS t s ht hc hs hd hshape b) ↔ forestAdjacent t a b := by
  rw [← Qc0 s hs hd, QbD, QbD,
    ← Qf0 t s hshape 0, Qc0 t ht hc]
def QgR [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hG : ∀ a b, forestAdjacent t a b ↔ G.Adj a b)
    (hH : ∀ a b, forestAdjacent s a b ↔ H.Adj a b)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ())) : G ≃g H where
  toEquiv := QaS t s ht hc hs hd hshape
  map_rel_iff' := by
    intro a b
    rw [← hH, Qe7 t s ht hc hs hd hshape, hG]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
theorem Qe8 (e : G ≃g H) (hH : H.IsAcyclic)
    {a b : V} (p : G.Walk a b) (q : H.Walk (e a) (e b))
    (hp : p.IsPath) (hq : q.IsPath) : p.support.map e = q.support := by
  have heq : p.map e.toHom = q := by
    exact Subtype.mk.inj (hH.subsingleton_path (e a) (e b) |>.elim
      ⟨p.map e.toHom, hp.map e.injective⟩ ⟨q, hq⟩)
  have hh := congrArg SimpleGraph.Walk.support heq
  rw [SimpleGraph.Walk.support_map] at hh
  exact hh
theorem QgS [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hG : ∀ a b, forestAdjacent t a b ↔ G.Adj a b)
    (hH : ∀ a b, forestAdjacent s a b ↔ H.Adj a b)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ()))
    (hGa : G.IsAcyclic) (hHa : H.IsAcyclic)
    {a b : V} (p : G.Walk a b)
    (q : H.Walk (QaS t s ht hc hs hd hshape a)
      (QaS t s ht hc hs hd hshape b))
    (hp : List.IsChain (· ≠ ·) p.edges) (hq : List.IsChain (· ≠ ·) q.edges) :
    p.support.map (fun v => (forestNodes t).idxOf v) =
      q.support.map (fun w => (forestNodes s).idxOf w) := by
  let e := QgR G H t s ht hc hs hd hG hH hshape
  have hsupport := Qe8 e hHa p q
    ((hGa.isPath_iff_isChain p).mpr hp) ((hHa.isPath_iff_isChain q).mpr hq)
  calc
    _ = (p.support.map e).map (fun w => (forestNodes s).idxOf w) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro v _
      exact (QbD t s ht hc hs hd hshape v).symm
    _ = _ := congrArg (List.map (fun w => (forestNodes s).idxOf w)) hsupport
theorem QgT [DecidableEq V] [DecidableEq W]
    (t : BinaryTree V) (s : BinaryTree W)
    (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (hs : (forestNodes s).Nodup) (hd : ∀ w, w ∈ forestNodes s)
    (hG : ∀ a b, forestAdjacent t a b ↔ G.Adj a b)
    (hH : ∀ a b, forestAdjacent s a b ↔ H.Adj a b)
    (hshape : t.map (fun _ => ()) = s.map (fun _ => ()))
    (hGa : G.IsAcyclic) (hHa : H.IsAcyclic)
    {a b : V} {c d : W} (p : G.Walk a b) (q : H.Walk c d)
    (hp : List.IsChain (· ≠ ·) p.edges) (hq : List.IsChain (· ≠ ·) q.edges)
    (ha : (forestNodes t).idxOf a = (forestNodes s).idxOf c)
    (hb : (forestNodes t).idxOf b = (forestNodes s).idxOf d) :
    p.support.map (fun v => (forestNodes t).idxOf v) =
      q.support.map (fun w => (forestNodes s).idxOf w) := by
  have hleft : QaS t s ht hc hs hd hshape a = c :=
    Qb3 s hd ((QbD t s ht hc hs hd hshape a).trans ha)
  have hright : QaS t s ht hc hs hd hshape b = d :=
    Qb3 s hd ((QbD t s ht hc hs hd hshape b).trans hb)
  have h := QgS t s ht hc hs hd hG hH hshape hGa hHa p
    (q.copy hleft.symm hright.symm) hp (by simpa only [Walk.edges_copy] using hq)
  simpa only [Walk.support_copy] using h
end TPC
end OAI
namespace OAI
namespace TPC
open BinaryTree
def forestBits : BinaryTree Bool → List Bool
  | .nil => [false]
  | .node b l r => true :: b :: (forestBits l ++ forestBits r)
@[simp] theorem Qe4 (t : BinaryTree Bool) :
    (forestBits t).length = 3 * t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node b l r hl hr => simp only [forestBits, List.length_cons, List.length_append,
      hl, hr, numNodes]; omega
def parseForestBits : ℕ → List Bool → Option (BinaryTree Bool × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some (.nil, rest)
  | fuel + 1, true :: b :: rest => do
      let (l, rest') ← parseForestBits fuel rest
      let (r, rest'') ← parseForestBits fuel rest'
      some (.node b l r, rest'')
  | _ + 1, _ => none
theorem Qc1 (t : BinaryTree Bool) (fuel : ℕ)
    (hf : t.numNodes < fuel) (rest : List Bool) :
    parseForestBits fuel (forestBits t ++ rest) = some (t, rest) := by
  induction t generalizing fuel rest with
  | nil =>
      cases fuel with
      | zero => simp only [numNodes] at hf; omega
      | succ fuel => rfl
  | node b l r hl hr =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hlf : l.numNodes < fuel := by simp only [numNodes] at hf; omega
          have hrf : r.numNodes < fuel := by simp only [numNodes] at hf; omega
          simp [forestBits, List.append_assoc, parseForestBits, hl fuel hlf, hr fuel hrf]
def QbG (N : ℕ) (t : BinaryTree Bool) : List Bool :=
  forestBits t ++ List.replicate (3 * (N - t.numNodes)) false
lemma Qb0 (N : ℕ) (t : BinaryTree Bool) (ht : t.numNodes ≤ N) :
    (QbG N t).length = 3 * N + 1 := by
  simp only [QbG, List.length_append, Qe4, List.length_replicate]
  omega
theorem Qga (N : ℕ) :
    Function.Injective (fun t : {t : BinaryTree Bool // t.numNodes ≤ N} =>
      QbG N t.val) := by
  intro t u heq
  apply Subtype.ext
  have hp := congrArg (parseForestBits (N + 1)) heq
  simp only [QbG] at hp
  rw [Qc1 _ _ (by omega),
    Qc1 _ _ (by omega)] at hp
  exact congrArg Prod.fst (Option.some.inj hp)
def Qcc (N : ℕ) (t : {t : BinaryTree Bool // t.numNodes ≤ N}) :
    Fin (3 * N + 1) → Bool :=
  fun i => (QbG N t.val).get
    ⟨i, by rw [Qb0 N t.val t.property]; exact i.isLt⟩
theorem QcA (N : ℕ) : Function.Injective (Qcc N) := by
  intro t u heq
  apply Qga N
  apply List.ext_get
  · rw [Qb0 N t.val t.property,
      Qb0 N u.val u.property]
  · intro i ht hu
    have hi : i < 3 * N + 1 := by simpa only [Qb0 N t.val t.property] using ht
    exact congrFun heq ⟨i, hi⟩
instance QhR (N : ℕ) : Finite {t : BinaryTree Bool // t.numNodes ≤ N} :=
  Finite.of_injective (Qcc N) (QcA N)
noncomputable instance QhS (N : ℕ) :
    Fintype {t : BinaryTree Bool // t.numNodes ≤ N} := Fintype.ofFinite _
theorem QdP (N : ℕ) :
    Nat.card {t : BinaryTree Bool // t.numNodes ≤ N} ≤ 2 ^ (3 * N + 1) := by
  have h := Nat.card_le_card_of_injective (Qcc N) (QcA N)
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h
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
def pattern (d : ForestPathData N segments) : Fin segments → List ℕ :=
  fun i => (d.walk i).support.map (fun v => (forestNodes d.tree).idxOf v)
def shape (d : ForestPathData N segments) : {t : BinaryTree Bool // t.numNodes ≤ N} :=
  ⟨d.tree.map d.color, by
    rw [QcS, Qck d.tree d.nodup d.cover]
    simpa only [Fintype.card_fin] using d.vertex_bound⟩
def index (d : ForestPathData N segments) (v : Fin d.vertices) : Fin N :=
  ⟨(forestNodes d.tree).idxOf v, by
    have hlt := List.idxOf_lt_length_iff.mpr (d.cover v)
    rw [QbC, Qck d.tree d.nodup d.cover,
      Fintype.card_fin] at hlt
    exact hlt.trans_le d.vertex_bound⟩
abbrev Code (N segments : ℕ) :=
  {t : BinaryTree Bool // t.numNodes ≤ N} × (Fin segments → Fin N × Fin N)
def code (d : ForestPathData N segments) : Code N segments :=
  (d.shape, fun i => (d.index (d.start i), d.index (d.finish i)))
theorem Qgj (d e : ForestPathData N segments) (h : d.code = e.code) :
    d.pattern = e.pattern := by
  have hshape : d.tree.map (fun _ => ()) = e.tree.map (fun _ => ()) := by
    have ht : d.tree.map d.color = e.tree.map e.color :=
      congrArg Subtype.val (congrArg Prod.fst h)
    have hu := congrArg (fun t => t.map (fun _ => ())) ht
    simpa only [← BinaryTree.comp_map, Function.comp_def] using hu
  have hend := congrArg Prod.snd h
  funext i
  apply QgT d.tree e.tree d.nodup d.cover e.nodup e.cover
    d.adjacent e.adjacent hshape d.acyclic e.acyclic (d.walk i) (e.walk i)
    (d.reduced i) (e.reduced i)
  · exact congrArg Fin.val (congrArg Prod.fst (congrFun hend i))
  · exact congrArg Fin.val (congrArg Prod.snd (congrFun hend i))
theorem card_code_le (N segments : ℕ) :
    Fintype.card (Code N segments) ≤ 2 ^ (3 * N + 1) * N ^ (2 * segments) := by
  have ht : Fintype.card {t : BinaryTree Bool // t.numNodes ≤ N} ≤ 2 ^ (3 * N + 1) := by
    simpa only [Nat.card_eq_fintype_card] using QdP N
  simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (3 * N + 1) * (N * N) ^ segments := Nat.mul_le_mul_right _ ht
    _ = _ := by rw [← pow_two, ← pow_mul]
end ForestPathData
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qas {N segments : ℕ}
    (code : ForestPathData.Code N segments) : Fin segments → List ℕ := by
  classical
  exact if h : ∃ d : ForestPathData N segments, d.code = code then h.choose.pattern else fun _ => []
theorem Qep {N segments : ℕ} (d : ForestPathData N segments) :
    Qas d.code = d.pattern := by
  classical
  unfold Qas
  split_ifs with h
  · exact ForestPathData.Qgj _ _ h.choose_spec
  · exact (h ⟨d, rfl⟩).elim
inductive Qac
  | regular : ℕ → Qac
  | omitted : ℕ → Qac
  | freshImperfect : ℕ → Qac
  deriving DecidableEq
def evenEntries {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenEntries rest
def mergeColumnRuns {α : Type*} : List Bool → List (List α) → List α → List α
  | [], _, _ => []
  | true :: mask, regular, omitted =>
      regular.headD [] ++ mergeColumnRuns mask regular.tail omitted
  | false :: mask, regular, omitted =>
      omitted.head?.toList ++ mergeColumnRuns mask regular omitted.tail
def QaG : List (Bool × Bool) → List Qac →
    Option Qac → List (Option Qac)
  | [], _, _ => []
  | (true, _) :: flags, runs, _ => none :: QaG flags runs none
  | (false, true) :: flags, runs, _ =>
      runs.head? :: QaG flags runs.tail runs.head?
  | (false, false) :: flags, runs, previous =>
      previous :: QaG flags runs previous
def QaM (full : List (Option Qac)) :
    List (Option Qac) → List ℕ → List Qac
  | [], _ => []
  | some a :: rest, refs => a :: QaM full rest refs
  | none :: rest, refs =>
      let j := refs.headD 0
      ((full[j]?.join).getD (.freshImperfect j)) ::
        QaM full rest refs.tail
abbrev Qat (N segments omitted imperfect : ℕ) :=
  ForestPathData.Code N segments ×
    (Fin N → Bool) × (Fin N → Bool × Bool) ×
    (Fin omitted → Fin N) × (Fin imperfect → Fin N)
noncomputable def QaZ {N segments omitted imperfect : ℕ}
    (code : Qat N segments omitted imperfect) : List Qac :=
  let paths := List.ofFn (fun i => (evenEntries (Qas code.1 i)).map
    Qac.regular)
  let omittedLabels := List.ofFn (fun i => Qac.omitted (code.2.2.2.1 i).val)
  let runs := mergeColumnRuns (List.ofFn code.2.1) paths omittedLabels
  let full := QaG (List.ofFn code.2.2.1) runs none
  QaM full full (List.ofFn (fun i => (code.2.2.2.2 i).val))
noncomputable def QcK {N segments omitted imperfect : ℕ}
    (code : Qat N segments omitted imperfect) : Fin N → Fin N → Bool :=
  fun i j => decide ((QaZ code).getD i (.freshImperfect 0) =
    (QaZ code).getD j (.freshImperfect 0))
theorem QdQ (N segments omitted imperfect : ℕ) :
    Fintype.card (Qat N segments omitted imperfect) ≤
      2 ^ (6 * N + 1) * N ^ (2 * segments + omitted + imperfect) := by
  have h := ForestPathData.card_code_le N segments
  calc
    _ = Fintype.card (ForestPathData.Code N segments) *
        (2 ^ N * ((2 * 2) ^ N * (N ^ omitted * N ^ imperfect))) := by
      simp only [Qat, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    _ ≤ (2 ^ (3 * N + 1) * N ^ (2 * segments)) *
        (2 ^ N * ((2 * 2) ^ N * (N ^ omitted * N ^ imperfect))) :=
      Nat.mul_le_mul_right _ h
    _ = _ := by
      rw [mul_pow]
      calc
        _ = (2 ^ (3 * N + 1) * 2 ^ N * 2 ^ N * 2 ^ N) *
            (N ^ (2 * segments) * N ^ omitted * N ^ imperfect) := by ring
        _ = _ := by
          have hb : 2 ^ (3 * N + 1) * 2 ^ N * 2 ^ N * 2 ^ N =
              2 ^ (6 * N + 1) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1
            omega
          rw [hb, ← pow_add, ← pow_add]
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
variable {V : Type*}
def Qa7 : List V → Prop
  | a :: b :: c :: rest => a ≠ c ∧ Qa7 (b :: c :: rest)
  | _ => True
theorem QhI {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : List.IsChain (· ≠ ·) p.edges ↔ Qa7 p.support := by
  induction p with
  | nil => simp [Qa7]
  | @cons a b c hab p ih =>
      cases p with
      | nil => simp [Qa7]
      | @cons b d c hbd q =>
          have he : s(a, b) ≠ s(b, d) ↔ a ≠ d := by
            simp [hab.ne]
          simp only [Walk.edges_cons, List.isChain_cons_cons, Walk.support_cons] at ih ⊢
          rw [← Walk.cons_tail_support q] at ih ⊢
          exact and_congr he ih
theorem QhH {G : SimpleGraph V} (hG : G.IsAcyclic)
    (l : List V) (hne : l ≠ []) (hchain : l.IsChain G.Adj) (hreturn : Qa7 l) :
    (Walk.ofSupport l hne hchain).IsPath := by
  apply (hG.isPath_iff_isChain _).mpr
  apply (QhI _).mpr
  simpa only [Walk.support_ofSupport] using hreturn
variable {K ι : Type*} [Field K] [AddCommGroup V] [Module K V]
def QaB (i : ι) : List (V × ι) → List (ι ⊕ V)
  | [] => [.inl i]
  | (x, j) :: rest => .inl i :: .inr x :: QaB j rest
def IncidenceChain (anchor d : ι → V) (i : ι) : List (V × ι) → Prop
  | [] => True
  | (x, j) :: rest =>
      (∃ t : K, x = anchor i + t • d i) ∧
      (∃ t : K, x = anchor j + t • d j) ∧ IncidenceChain anchor d j rest
def QbO (i : ι) : List (V × ι) → Prop
  | [] => True
  | (x, j) :: rest => i ≠ j ∧
      (∀ y k, rest.head? = some (y, k) → x ≠ y) ∧ QbO j rest
omit [AddCommGroup V] in
lemma Qcn (i : ι) (steps : List (V × ι)) :
    QaB i steps ≠ [] := by
  cases steps <;> simp [QaB]
theorem Qcm (anchor d : ι → V) (i : ι) (steps : List (V × ι))
    (h : IncidenceChain (K := K) anchor d i steps) :
    (QaB i steps).IsChain (Qbz (K := K) anchor d).Adj := by
  induction steps generalizing i with
  | nil => exact .singleton _
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      rcases h with ⟨hi, hj, hrest⟩
      have htail := ih j hrest
      cases rest with
      | nil => exact .cons_cons hi (.cons_cons hj (.singleton _))
      | cons step rest => exact .cons_cons hi (.cons_cons hj htail)
omit [AddCommGroup V] in
theorem Qfm (i : ι) (steps : List (V × ι))
    (h : QbO i steps) : Qa7 (QaB i steps) := by
  induction steps generalizing i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      rcases h with ⟨hij, hpoint, hrest⟩
      have htail := ih j hrest
      cases rest with
      | nil => simpa [QaB, Qa7] using hij
      | cons step rest =>
          rcases step with ⟨y, k⟩
          have hxy : x ≠ y := hpoint y k rfl
          change (Sum.inl i : ι ⊕ V) ≠ Sum.inl j ∧
            (Sum.inr x : ι ⊕ V) ≠ Sum.inr y ∧ _
          exact ⟨fun h => hij (Sum.inl.inj h), fun h => hxy (Sum.inr.inj h), htail⟩
theorem Qfn (anchor d : ι → V) (hd : LinearIndependent K d)
    (i : ι) (steps : List (V × ι))
    (hc : IncidenceChain (K := K) anchor d i steps) (hr : QbO i steps) :
    (Walk.ofSupport (QaB i steps) (Qcn i steps)
      (Qcm anchor d i steps hc)).IsPath :=
  QhH (Qcx anchor d hd) _ _ _
    (Qfm i steps hr)
end TPC
end OAI
namespace OAI
namespace TPC
variable {ι V W : Type*}
theorem Qfl (i : ι) (steps : List (V × ι)) :
    (QaB i steps).length = 2 * steps.length + 1 := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simp only [QaB, List.length_cons, ih]
      omega
theorem QeA (f : ι ⊕ V → W) (i : ι) (steps : List (V × ι)) :
    evenEntries ((QaB i steps).map f) =
      (i :: steps.map Prod.snd).map (fun j => f (.inl j)) := by
  induction steps generalizing i with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨x, j⟩
      simpa only [QaB, List.map_cons, evenEntries] using
        congrArg (fun l => f (.inl i) :: l) (ih j)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset SimpleGraph
variable {K α ι : Type*} [Field K] [Fintype α]
def QuotientRunData (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (a : ℕ) (i : ι) :
    List (ℕ × ι) → Prop
  | [] => True
  | (b, j) :: rest =>
      a ≤ b ∧ (∀ t ∈ Ico a b, label t = regularLabel i) ∧
      (∑ t ∈ Ico a b, coefficient t) ≠ 0 ∧ i ≠ j ∧
      (∃ c : K, D.mkQ (formalDeparture label coefficient b) = anchor j +
        c • D.mkQ (Pi.basisFun K α (regularLabel j))) ∧
      QuotientRunData D anchor regularLabel label coefficient b j rest
noncomputable def Qbj (D : Submodule K (α → K)) (label : ℕ → α)
    (coefficient : ℕ → K) (steps : List (ℕ × ι)) : List (((α → K) ⧸ D) × ι) :=
  steps.map (fun p => (D.mkQ (formalDeparture label coefficient p.1), p.2))
theorem Qcr (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K) (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hstart : ∃ c : K, D.mkQ (formalDeparture label coefficient a) = anchor i +
      c • D.mkQ (Pi.basisFun K α (regularLabel i)))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    IncidenceChain (K := K) anchor (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))) i
      (Qbj D label coefficient steps) := by
  induction steps generalizing a i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨b, j⟩
      rcases hdata with ⟨hab, hconst, _, _, hnext, hrest⟩
      refine ⟨?_, hnext, ih b j hnext hrest⟩
      exact Qdw _ _ _ _ hstart _
        (Qc8 D label coefficient a b hab (regularLabel i) hconst)
theorem QgH (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K)
    (hdir : ∀ j, D.mkQ (Pi.basisFun K α (regularLabel j)) ≠ 0)
    (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    QbO i (Qbj D label coefficient steps) := by
  induction steps generalizing a i with
  | nil => trivial
  | cons step rest ih =>
      rcases step with ⟨b, j⟩
      rcases hdata with ⟨_, _, _, hij, _, hrest⟩
      refine ⟨hij, ?_, ih b j hrest⟩
      intro y k hhead
      cases rest with
      | nil => simp at hhead
      | cons step rest =>
          rcases step with ⟨c, l⟩
          simp only [List.map_cons, List.head?_cons, Option.some.injEq,
            Prod.mk.injEq] at hhead
          rcases hhead with ⟨rfl, rfl⟩
          rcases hrest with ⟨hbc, hconst, hnonzero, _, _, _⟩
          exact QgK D label coefficient b c hbc (regularLabel j)
            hconst (hdir j) hnonzero
theorem QgI (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α)
    (label : ℕ → α) (coefficient : ℕ → K)
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (a : ℕ) (i : ι) (steps : List (ℕ × ι))
    (hstart : ∃ c : K, D.mkQ (formalDeparture label coefficient a) = anchor i +
      c • D.mkQ (Pi.basisFun K α (regularLabel i)))
    (hdata : QuotientRunData D anchor regularLabel label coefficient a i steps) :
    (Walk.ofSupport (QaB i (Qbj D label coefficient steps))
      (Qcn _ _)
      (Qcm anchor _ _ _
        (Qcr D anchor regularLabel label coefficient a i steps hstart hdata))).IsPath := by
  exact Qfn anchor _ hind i _
    (Qcr D anchor regularLabel label coefficient a i steps hstart hdata)
    (QgH D anchor regularLabel label coefficient
      (fun j => hind.ne_zero j) a i steps hdata)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq ι]
def QaJ (runLabel : ℕ → ι) : ℕ → ℕ → ι → List (ℕ × ι)
  | _, 0, _ => []
  | n, len + 1, previous =>
      if runLabel n = previous then QaJ runLabel (n + 1) len previous
      else (n, runLabel n) :: QaJ runLabel (n + 1) len (runLabel n)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
namespace Qai
variable {α : Type*}
lemma Qej (w : Qai α) (h : ℕ)
    (value : α → ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (z : α)
    (hconst : ∀ t ∈ Ico a b, w.label t = z)
    (hnonzero : Qad h (wordSlice (w.word value) a b) ≠ 0) :
    (∑ t ∈ Ico a b, w.coefficient h t) ≠ 0 := by
  intro hz
  apply hnonzero
  rw [Qcv h (w.word value) hab]
  change (∑ t ∈ Ico a b, Qav h (w.word value) t) = 0
  calc
    _ = ∑ t ∈ Ico a b, w.coefficient h t * (value z : ℤ) := by
      apply sum_congr rfl
      intro t ht
      rw [w.displacement h value t ((mem_Ico.mp ht).2.trans_le hb), hconst t ht]
    _ = (∑ t ∈ Ico a b, w.coefficient h t) * (value z : ℤ) := (sum_mul _ _ _).symm
    _ = 0 := by rw [hz, zero_mul]
lemma Qek (w : Qai α) (h : ℕ)
    (value : α → ℕ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length) (z : α)
    (hconst : ∀ t ∈ Ico a b, w.label t = z)
    (hnonzero : Qad h (wordSlice (w.word value) a b) ≠ 0) :
    (∑ t ∈ Ico a b, (w.coefficient h t : ℝ)) ≠ 0 := by
  have hn := w.Qej h value a b hab hb z hconst hnonzero
  exact_mod_cast hn
end Qai
end TPC
end OAI
namespace OAI
namespace TPC.Qai
open Finset
variable {α : Type*}
theorem QfH (w : Qai α) (value : α → ℕ)
    (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    (hinterval : Qa9 (w.word value)) :
    ∀ i j k : Fin w.length, i ≤ j → j ≤ k → w.label i = w.label k → w.label j = w.label i := by
  have hmem (i : Fin w.length) : TuplePrimeAt (w.word value) (value (w.label i)) i := by
    apply (Qbl _ _ i (by simp)).mpr
    refine ⟨hprime _, ?_⟩
    simp [word, step, SignedStep.tuple, SignedStep.padding, SignedStep.forward]
  intro i j k hij hjk heq
  have hpk : TuplePrimeAt (w.word value) (value (w.label i)) k := by
    simpa only [heq] using hmem k
  have hpj := hinterval (value (w.label i)) i j k hij hjk (by simp) (hmem i) hpk
  have hdiv := ((Qbl _ _ j (by simp)).mp hpj).2
  simp only [word, List.getElem_ofFn, step] at hdiv
  have hval : value (w.label i) ∣ value (w.label j) :=
    ((hprime _).dvd_mul.mp hdiv).resolve_right (hother _ j j.isLt)
  have he : value (w.label i) = value (w.label j) :=
    (Nat.dvd_prime (hprime _)).mp hval |>.resolve_left (hprime _).ne_one
  exact hvalue he.symm
theorem Qgz (w : Qai α) (value : α → ℕ)
    (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ}
    (hw : PositiveWord h x (w.word value)) (hh : 0 < h)
    (hlen : w.length ≤ s)
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : (w.word value).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y) :
    (∀ i j k : Fin w.length, i ≤ j → j ≤ k → w.label i = w.label k → w.label j = w.label i) ∧
      ∀ a b z, a < b → b ≤ w.length →
        (∀ t ∈ Ico a b, w.label t = z) →
        (∑ t ∈ Ico a b, (w.coefficient h t : ℝ)) ≠ 0 := by
  have hg := hw.block_geometry hh (by simpa using hlen) heligible hq hsq hcard hchain hsupport hsurvive
  refine ⟨w.QfH value hvalue hprime hother hg.1, ?_⟩
  intro a b z hab hb hconst
  exact w.Qek h value a b hab.le hb z hconst
    (hg.2 a b hab (by simpa using hb))
end TPC.Qai
end OAI
namespace OAI
namespace TPC.Qai
open Finset
variable {α : Type*}
def slice (w : Qai α) (start len : ℕ) : Qai α where
  length := len
  label := fun t => w.label (start + t)
  forward := fun t => w.forward (start + t)
  padding := fun t => w.padding (start + t)
  otherColumns := fun t => w.otherColumns (start + t)
theorem slice_word (w : Qai α) (value : α → ℕ) (start len : ℕ)
    (h : start + len ≤ w.length) :
    (w.slice start len).word value = wordSlice (w.word value) start (start + len) := by
  apply List.ext_getElem
  · rw [word_length, Qb6 _ (by omega) (by simpa using h)]
    simp only [slice, Nat.add_sub_cancel_left]
  · intro i hi hj
    simp only [word, List.getElem_ofFn, wordSlice, List.getElem_take, List.getElem_drop,
      slice, step]
theorem Qhn (w : Qai α) (h start len t : ℕ) :
    (w.slice start len).coefficient h t = w.coefficient h (start + t) := rfl
theorem QdF (w : Qai α) (value : α → ℕ)
    (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (start len : ℕ)
    (hend : start + len ≤ w.length) (hshort : len ≤ s)
    (hw : PositiveWord h x (wordSlice (w.word value) start (start + len))) (hh : 0 < h)
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : (wordSlice (w.word value) start (start + len)).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (wordSlice (w.word value) start (start + len)) y →
      ¬ProhibitedSite h s supply y) :
    (∀ i j k : Fin len, i ≤ j → j ≤ k →
      w.label (start + i) = w.label (start + k) → w.label (start + j) = w.label (start + i)) ∧
    (∀ a b z, start ≤ a → a < b → b ≤ start + len →
      (∀ t ∈ Ico a b, w.label t = z) → (∑ t ∈ Ico a b, (w.coefficient h t : ℝ)) ≠ 0) := by
  let u := w.slice start len
  have he : u.word value = wordSlice (w.word value) start (start + len) := w.slice_word value start len hend
  have hsub := (wordSlice_infix (w.word value) start (start + len)).subset
  have hg := u.Qgz value hvalue hprime
    (fun z t ht => hother z (start + t) (by change t < len at ht; omega))
    (by simpa only [he] using hw) hh hshort
    (fun a ha => heligible a (hsub (he ▸ ha)))
    (fun a ha => hq a (hsub (he ▸ ha)))
    (fun a ha => hsq a (hsub (he ▸ ha)))
    (fun a ha => hcard a (hsub (he ▸ ha)))
    (by rw [he]; exact hchain)
    (by
      intro p j hp
      have hj : j < len := by simpa only [word_length, u, slice] using hp.index_lt
      have hp' : TuplePrimeAt (w.word value) p (start + j) := by
        apply (Qa5 _ start (start + len) p j (by omega)).mp
        rwa [he] at hp
      have hd := hsupport p (start + j) hp'
      exact ⟨hd.1, fun a ha => hd.2 a (hsub (he ▸ ha))⟩)
    (by simpa only [he] using hsurvive)
  refine ⟨hg.1, ?_⟩
  intro a b z ha hab hb hc
  have hn := hg.2 (a - start) (b - start) z (by omega) (by change b - start ≤ len; omega) (by
    intro t ht
    apply hc
    obtain ⟨hl, hu⟩ := mem_Ico.mp ht
    exact mem_Ico.mpr ⟨by omega, by omega⟩)
  have heq := sum_Ico_add (fun t => (w.coefficient h t : ℝ)) (a - start) (b - start) start
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega : start ≤ b)] at heq
  simpa only [u, Qhn, heq] using hn
end TPC.Qai
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [DecidableEq α]
omit [DecidableEq α] in
theorem Qg2 {m n : ℕ} (label : Fin n → α)
    (hinterval : ∀ i j k : Fin n, i ≤ j → j ≤ k → label i = label k → label j = label i)
    (start : Fin m → Fin n) (hstart : StrictMono start)
    (hchange : ∀ i j : Fin m, i.val + 1 = j.val → label (start i) ≠ label (start j)) :
    Function.Injective (label ∘ start) := by
  have hless : ∀ i j : Fin m, i < j → label (start i) ≠ label (start j) := by
    intro i j hij heq
    let next : Fin m := ⟨i.val + 1, by omega⟩
    have hinext : i ≤ next := by change i.val ≤ i.val + 1; omega
    have hnextj : next ≤ j := by change i.val + 1 ≤ j.val; exact hij
    have hn := hinterval (start i) (start next) (start j)
      (hstart.monotone hinext) (hstart.monotone hnextj) heq
    exact hchange i next rfl hn.symm
  intro i j heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hless i j hij heq).elim
  · exact hij
  · exact (hless j i hji heq.symm).elim
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α]
omit [DecidableEq α] in
theorem QfT (pieces : List (List α ⊕ α))
    (padding : List Bool) (regularTail : List (List α)) (omittedTail : List α) :
    mergeColumnRuns
      (pieces.map (Sum.elim (fun _ => true) (fun _ => false)) ++ padding)
      (pieces.filterMap (Sum.elim some (fun _ => none)) ++ regularTail)
      (pieces.filterMap (Sum.elim (fun _ => none) some) ++ omittedTail) =
        pieces.flatMap (Sum.elim id List.singleton) ++
          mergeColumnRuns padding regularTail omittedTail := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih => cases piece <;>
      simp [mergeColumnRuns, List.filterMap_cons, Sum.elim, List.singleton, ih, List.append_assoc]
def columnRunHeads : List (Option α) → Option α → List α
  | [], _ => []
  | none :: rest, _ => columnRunHeads rest none
  | some a :: rest, previous =>
      if previous = some a then columnRunHeads rest (some a)
      else a :: columnRunHeads rest (some a)
theorem QcH (entries : List (Option α)) (previous : Option α) :
    (columnRunHeads entries previous).length ≤ entries.length := by
  induction entries generalizing previous with
  | nil => simp [columnRunHeads]
  | cons a rest ih =>
      cases a with
      | none => simpa only [columnRunHeads, List.length_cons] using (ih none).trans (Nat.le_succ _)
      | some a =>
          simp only [columnRunHeads]
          split_ifs
          · exact (ih (some a)).trans (Nat.le_succ _)
          · simpa only [List.length_cons] using Nat.succ_le_succ (ih (some a))
theorem QeY (flags padding : List (Bool × Bool))
    (runs : List Qac) (previous : Option Qac) :
    (QaG (flags ++ padding) runs previous).take flags.length =
      QaG flags runs previous := by
  induction flags generalizing runs previous with
  | nil => rfl
  | cons flag flags ih =>
      rcases flag with ⟨imperfect, boundary⟩
      cases imperfect <;> cases boundary <;> simp [QaG, ih]
def markedColumn (label : α → Qac) (entries : List (α × Bool)) :
    List (Option Qac) :=
  entries.map (fun a => if a.2 then some (label a.1) else none)
def Qbs (reference : α → ℕ) (entries : List (α × Bool)) : List ℕ :=
  entries.filterMap (fun a => if a.2 then none else some (reference a.1))
def Qa1 (full : List (Option Qac)) (j : ℕ) :
    Qac := (full[j]?.join).getD (.freshImperfect j)
omit [DecidableEq α] in
theorem QdA (full : List (Option Qac))
    (label : α → Qac) (reference : α → ℕ) (entries : List (α × Bool))
    (padding : List (Option Qac)) (referenceTail : List ℕ)
    (hreference : ∀ a ∈ entries, a.2 = false →
      Qa1 full (reference a.1) = label a.1) :
    QaM full (markedColumn label entries ++ padding)
        (Qbs reference entries ++ referenceTail) =
      entries.map (fun a => label a.1) ++ QaM full padding referenceTail := by
  induction entries with
  | nil => rfl
  | cons a rest ih =>
      have hr : ∀ b ∈ rest, b.2 = false →
          Qa1 full (reference b.1) = label b.1 :=
        fun b hb => hreference b (List.mem_cons_of_mem _ hb)
      rcases a with ⟨a, perfect⟩
      cases perfect with
      | false =>
          have ha := hreference (a, false) (List.mem_cons_self) rfl
          dsimp only [Qa1] at ha
          simpa only [markedColumn, Qbs, List.map_cons, List.filterMap_cons,
            Bool.false_eq_true, ↓reduceIte, List.cons_append, QaM,
            List.headD_cons, List.tail_cons, ha] using congrArg (List.cons (label a)) (ih hr)
      | true =>
          simpa only [markedColumn, Qbs, List.map_cons, List.filterMap_cons,
            ↓reduceIte, List.cons_append, QaM] using
              congrArg (List.cons (label a)) (ih hr)
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α]
theorem Qex (a : α) (l : List α) :
    l.destutter' (· ≠ ·) a = a :: columnRunHeads (l.map some) (some a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
      by_cases h : a = b
      · subst b
        simpa [List.destutter', columnRunHeads] using ih a
      · simpa [List.destutter', columnRunHeads, h] using congrArg (List.cons a) (ih b)
theorem QbV (l : List α) :
    columnRunHeads (l.map some) none = l.destutter (· ≠ ·) := by
  cases l with
  | nil => rfl
  | cons a rest =>
      rw [List.destutter_cons', Qex]
      simp [columnRunHeads]
omit [DecidableEq α] in
theorem Qhr (l runs : List α) (hsub : runs.Sublist l)
    (hchain : runs.IsChain (· ≠ ·))
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) : runs.Nodup := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  have hchange : ∀ i j : Fin runs.length, i.val + 1 = j.val → l.get (e i) ≠ l.get (e j) := by
    intro i j hij
    rw [← he i, ← he j]
    have hj : i.val + 1 < runs.length := by omega
    have hc := (List.isChain_iff_getElem.mp hchain) i.val hj
    simpa only [List.get_eq_getElem, hij] using hc
  have hinj := Qg2 l.get hinterval e e.strictMono hchange
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  apply hinj
  change l.get (e i) = l.get (e j)
  rw [← he i, ← he j, hij]
theorem Qeb (l : List α)
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    (columnRunHeads (l.map some) none).Nodup := by
  rw [QbV]
  exact Qhr l _ (List.destutter_sublist (R := (· ≠ ·)) l)
    (List.isChain_destutter (R := (· ≠ ·)) l) hinterval
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*}
def Qab (omitted : α → Bool) : List α → List (List α ⊕ α)
  | [] => []
  | a :: rest =>
      if omitted a then .inr a :: Qab omitted rest
      else match Qab omitted rest with
        | .inl segment :: tail => .inl (a :: segment) :: tail
        | tail => .inl [a] :: tail
theorem QbH (omitted : α → Bool) (runs : List α) :
    (Qab omitted runs).flatMap (Sum.elim id List.singleton) = runs := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
      cases ha : omitted a with
      | true => simpa [Qab, ha, List.singleton] using congrArg (List.cons a) ih
      | false =>
          cases ht : Qab omitted rest with
          | nil => simpa [Qab, ha, ht] using congrArg (List.cons a) ih
          | cons head tail =>
              cases head <;> simpa [Qab, ha, ht] using congrArg (List.cons a) ih
theorem Qbu (omitted : α → Bool) (runs : List α) :
    (Qab omitted runs).filterMap (Sum.elim (fun _ => none) some) =
      runs.filter omitted := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
      cases ha : omitted a with
      | true => simpa [Qab, ha, List.filterMap_cons, Sum.elim] using
          congrArg (List.cons a) ih
      | false =>
          cases ht : Qab omitted rest with
          | nil => simpa [Qab, ha, ht, List.filterMap_cons, Sum.elim] using ih
          | cons head tail =>
              cases head <;> simpa [Qab, ha, ht, List.filterMap_cons, Sum.elim] using ih
theorem Qge (omitted : α → Bool) (runs : List α) :
    (Qab omitted runs).length ≤ runs.length := by
  induction runs with
  | nil => simp [Qab]
  | cons a rest ih =>
      cases ha : omitted a with
      | true => simpa [Qab, ha] using Nat.succ_le_succ ih
      | false =>
          cases ht : Qab omitted rest with
          | nil => simp [Qab, ha, ht]
          | cons head tail =>
              cases head with
              | inl segment =>
                  simp only [ht, List.length_cons] at ih
                  simpa [Qab, ha, ht] using ih.trans (Nat.le_succ _)
              | inr label => simpa [Qab, ha, ht] using Nat.succ_le_succ ih
def QaC (pieces : List (List α ⊕ α)) : ℕ :=
  (pieces.filterMap (Sum.elim some (fun _ => none))).length
def Qau (pieces : List (List α ⊕ α)) : ℕ :=
  (pieces.filterMap (Sum.elim (fun _ => none) some)).length
def Qb4 (pieces : List (List α ⊕ α)) : Bool :=
  (pieces.head?.map (Sum.elim (fun _ => true) (fun _ => false))).getD false
theorem Qgd (omitted : α → Bool) (runs : List α) :
    QaC (Qab omitted runs) ≤
      Qau (Qab omitted runs) +
        if Qb4 (Qab omitted runs) then 1 else 0 := by
  induction runs with
  | nil => simp [Qab, QaC, Qau, Qb4]
  | cons a rest ih =>
      cases ht : Qab omitted rest with
      | nil =>
          cases ha : omitted a <;>
            simp [Qab, ha, ht, QaC, Qau,
              Qb4, List.filterMap_cons, Sum.elim]
      | cons head tail =>
          cases head <;> cases ha : omitted a <;>
            simp [Qab, ha, ht, QaC, Qau,
              Qb4, List.filterMap_cons, Sum.elim] at ih ⊢ <;> omega
theorem Qc2 (omitted : α → Bool) (runs : List α) :
    QaC (Qab omitted runs) ≤ (runs.filter omitted).length + 1 := by
  have h := Qgd omitted runs
  have ho : Qau (Qab omitted runs) = (runs.filter omitted).length := by
    exact congrArg List.length (Qbu omitted runs)
  rw [ho] at h
  split_ifs at h <;> omega
end TPC
end OAI
namespace OAI
namespace TPC
variable {α β : Type*}
theorem QbI (omitted : α → Bool) (runs segment : List α)
    (hsegment : Sum.inl segment ∈ Qab omitted runs) :
    segment.IsInfix runs := by
  have hm : segment ∈ (Qab omitted runs).map (Sum.elim id List.singleton) :=
    List.mem_map.mpr ⟨.inl segment, hsegment, rfl⟩
  have hi := List.infix_of_mem_flatten hm
  change segment.IsInfix ((Qab omitted runs).flatMap (Sum.elim id List.singleton)) at hi
  rwa [QbH] at hi
theorem Qgg (R : α → α → Prop)
    (omitted : α → Bool) (runs segment : List α) (hchain : runs.IsChain R)
    (hsegment : Sum.inl segment ∈ Qab omitted runs) :
    segment.IsChain R :=
  by
    obtain ⟨a,b,rfl⟩ := QbI omitted runs segment hsegment
    exact hchain.left_of_append.right_of_append
theorem Qbi (omitted : α → Bool) (runs : List α) :
    ∀ segment, Sum.inl segment ∈ Qab omitted runs →
      segment ≠ [] ∧ ∀ a ∈ segment, omitted a = false := by
  induction runs with
  | nil => simp [Qab]
  | cons a rest ih =>
      intro segment hs
      cases ha : omitted a with
      | true =>
          simp only [Qab, ha, ↓reduceIte,
            List.mem_cons, Sum.inl_ne_inr, false_or] at hs
          exact ih segment hs
      | false =>
          cases ht : Qab omitted rest with
          | nil =>
              simp only [Qab, ha, Bool.false_eq_true, ↓reduceIte, ht,
                List.mem_singleton, Sum.inl.injEq] at hs
              subst segment
              simp [ha]
          | cons head tail =>
              cases head with
              | inl old =>
                  have hold := ih old (by rw [ht]; simp)
                  simp only [Qab, ha, Bool.false_eq_true, ↓reduceIte, ht,
                    List.mem_cons, Sum.inl.injEq] at hs
                  rcases hs with rfl | hs
                  · exact ⟨List.cons_ne_nil _ _, fun b hb => by
                      rcases List.mem_cons.mp hb with rfl | hb
                      · exact ha
                      · exact hold.2 b hb⟩
                  · exact ih segment (by rw [ht]; exact List.mem_cons_of_mem _ hs)
              | inr b =>
                  simp only [Qab, ha, Bool.false_eq_true, ↓reduceIte, ht,
                    List.mem_cons, Sum.inl.injEq, Sum.inl_ne_inr, false_or] at hs
                  rcases hs with rfl | hs
                  · simp [ha]
                  · exact ih segment (by rw [ht]; exact List.mem_cons_of_mem _ hs)
theorem Qgf (f : α → β) (omitted : β → Bool) (runs : List α) :
    Qab omitted (runs.map f) =
      (Qab (fun a => omitted (f a)) runs).map (Sum.map (List.map f) f) := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
      cases ha : omitted (f a) with
      | true => simpa [Qab, ha] using congrArg (List.cons (.inr (f a))) ih
      | false =>
          cases ht : Qab (fun a => omitted (f a)) rest with
          | nil => simp [Qab, ha, ht, ih]
          | cons head tail =>
              cases head <;> simp [Qab, ha, ht, ih, Sum.map]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [DecidableEq α]
def IndexedRunStep (label : ℕ → α) (a b : ℕ × α) : Prop :=
  a.1 < b.1 ∧ label a.1 = a.2 ∧ label b.1 = b.2 ∧ a.2 ≠ b.2 ∧
    ∀ t ∈ Ico a.1 b.1, label t = a.2
theorem Qg4 (label : ℕ → α) (a n len : ℕ) (i : α)
    (han : a < n) (hcurrent : label a = i)
    (hconst : ∀ t ∈ Ico a n, label t = i) :
    ((a, i) :: QaJ label n len i).IsChain (IndexedRunStep label) := by
  induction len generalizing a n i with
  | zero => exact .singleton _
  | succ len ih =>
      by_cases heq : label n = i
      · rw [QaJ, if_pos heq]
        apply ih a (n + 1) i (by omega) hcurrent
        intro t ht
        rcases mem_Ico.mp ht with ⟨hat, htn⟩
        by_cases htn' : t < n
        · exact hconst t (mem_Ico.mpr ⟨hat, htn'⟩)
        · have he : t = n := by omega
          simpa only [he] using heq
      · rw [QaJ, if_neg heq]
        apply List.IsChain.cons_cons
        · exact ⟨han, hcurrent, rfl, Ne.symm heq, hconst⟩
        · apply ih n (n + 1) (label n) (by omega) rfl
          intro t ht
          have he : t = n := by have := mem_Ico.mp ht; omega
          simp only [he]
theorem Qg6 (label : ℕ → α) (n len : ℕ) (previous : α)
    (p : ℕ × α) (hp : p ∈ QaJ label n len previous) :
    n ≤ p.1 ∧ p.1 < n + len ∧ label p.1 = p.2 := by
  induction len generalizing n previous with
  | zero => simp [QaJ] at hp
  | succ len ih =>
      by_cases heq : label n = previous
      · rw [QaJ, if_pos heq] at hp
        obtain ⟨hl, hu, he⟩ := ih (n + 1) previous hp
        exact ⟨by omega, by omega, he⟩
      · rw [QaJ, if_neg heq, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨le_rfl, by omega, rfl⟩
        · obtain ⟨hl, hu, he⟩ := ih (n + 1) (label n) hp
          exact ⟨by omega, by omega, he⟩
def Qax (label : ℕ → α) (start len : ℕ) : List (ℕ × α) :=
  match len with
  | 0 => []
  | len + 1 => (start, label start) :: QaJ label (start + 1) len (label start)
theorem Qfr (label : ℕ → α) (start len : ℕ) :
    (Qax label start len).IsChain (IndexedRunStep label) := by
  cases len with
  | zero => exact .nil
  | succ len =>
      apply Qg4 label start (start + 1) len (label start) (by omega) rfl
      intro t ht
      have he : t = start := by have := mem_Ico.mp ht; omega
      simp only [he]
theorem QbX (label : ℕ → α) (start len : ℕ) (p : ℕ × α)
    (hp : p ∈ Qax label start len) :
    start ≤ p.1 ∧ p.1 < start + len ∧ label p.1 = p.2 := by
  cases len with
  | zero => simp [Qax] at hp
  | succ len =>
      simp only [Qax, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨le_rfl, by omega, rfl⟩
      · obtain ⟨hl, hu, he⟩ := Qg6 label (start + 1) len (label start) p hp
        exact ⟨by omega, by omega, he⟩
def blockLabelList (label : ℕ → α) (start len : ℕ) : List α :=
  (List.range len).map (fun j => label (start + j))
omit [DecidableEq α] in
lemma QbA (label : ℕ → α) (start len : ℕ) :
    blockLabelList label start (len + 1) = label start :: blockLabelList label (start + 1) len := by
  simp only [blockLabelList, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
    List.map_map, Function.comp_def]
  congr 2
  funext j
  congr 1
  omega
lemma Qg5 (label : ℕ → α) (n len : ℕ) (previous : α) :
    (QaJ label n len previous).map Prod.snd =
      columnRunHeads ((blockLabelList label n len).map some) (some previous) := by
  induction len generalizing n previous with
  | zero => rfl
  | succ len ih =>
      rw [QbA]
      by_cases heq : label n = previous
      · simp [QaJ, columnRunHeads, heq, ih]
      · have hne : previous ≠ label n := Ne.symm heq
        simp [QaJ, columnRunHeads, heq, hne, ih]
theorem Qco (label : ℕ → α) (start len : ℕ) :
    (Qax label start len).map Prod.snd =
      columnRunHeads ((blockLabelList label start len).map some) none := by
  cases len with
  | zero => rfl
  | succ len =>
      simp only [Qax, List.map_cons, Qg5,
        QbA, List.map_cons, columnRunHeads]
      simp
theorem Qft (label : ℕ → α) (start len : ℕ) (omitted : α → Bool) :
    (Qab (fun p => omitted p.2) (Qax label start len)).map
        (Sum.map (List.map Prod.snd) Prod.snd) =
      Qab omitted (columnRunHeads ((blockLabelList label start len).map some) none) := by
  rw [← Qgf, Qco]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq α]
omit [DecidableEq α] in
theorem QfA (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α) (rename : α → ι)
    (label : ℕ → α) (coefficient : ℕ → K)
    (first : ℕ × α) (rest : List (ℕ × α))
    (hchain : (first :: rest).IsChain (IndexedRunStep label))
    (hname : ∀ p ∈ first :: rest, regularLabel (rename p.2) = p.2)
    (hline : ∀ p ∈ first :: rest,
      ∃ c : K, D.mkQ (formalDeparture label coefficient p.1) = anchor (rename p.2) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (rename p.2))))
    (hnonzero : ∀ p q, p ∈ first :: rest → q ∈ first :: rest → p.1 < q.1 →
      (∀ t ∈ Ico p.1 q.1, label t = p.2) → (∑ t ∈ Ico p.1 q.1, coefficient t) ≠ 0) :
    QuotientRunData D anchor regularLabel label coefficient first.1 (rename first.2)
      (rest.map (fun p => (p.1, rename p.2))) := by
  induction rest generalizing first with
  | nil => trivial
  | cons next rest ih =>
      have hfirst : first ∈ first :: next :: rest := List.mem_cons_self
      have hnext : next ∈ first :: next :: rest := by simp
      rcases hchain.rel with ⟨hlt, _, _, hne, hconst⟩
      refine ⟨hlt.le, ?_, hnonzero first next hfirst hnext hlt hconst, ?_, hline next hnext, ?_⟩
      · intro t ht
        rw [hname first hfirst]
        exact hconst t ht
      · intro heq
        apply hne
        calc
          first.2 = regularLabel (rename first.2) := (hname first hfirst).symm
          _ = regularLabel (rename next.2) := congrArg regularLabel heq
          _ = next.2 := hname next hnext
      · apply ih next hchain.tail
        · intro p hp
          exact hname p (List.mem_cons_of_mem _ hp)
        · intro p hp
          exact hline p (List.mem_cons_of_mem _ hp)
        · intro p q hp hq
          exact hnonzero p q (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq)
theorem QfB (D : Submodule K (α → K))
    (anchor : ι → (α → K) ⧸ D) (regularLabel : ι → α) (rename : α → ι)
    (label : ℕ → α) (coefficient : ℕ → K) (start len : ℕ)
    (omitted : α → Bool) (first : ℕ × α) (rest : List (ℕ × α))
    (hpiece : Sum.inl (first :: rest) ∈ Qab (fun p => omitted p.2)
      (Qax label start len))
    (hname : ∀ z, omitted z = false → regularLabel (rename z) = z)
    (hline : ∀ t ∈ Ico start (start + len), omitted (label t) = false →
      ∃ c : K, D.mkQ (formalDeparture label coefficient t) = anchor (rename (label t)) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (rename (label t)))))
    (hnonzero : ∀ a b z, start ≤ a → a < b → b ≤ start + len →
      (∀ t ∈ Ico a b, label t = z) → (∑ t ∈ Ico a b, coefficient t) ≠ 0) :
    QuotientRunData D anchor regularLabel label coefficient first.1 (rename first.2)
      (rest.map (fun p => (p.1, rename p.2))) := by
  have hinfix := QbI (fun p => omitted p.2)
    (Qax label start len) (first :: rest) hpiece
  have hmem : ∀ p ∈ first :: rest, p ∈ Qax label start len :=
    fun p hp => hinfix.sublist.subset hp
  have hreg := (Qbi (fun p => omitted p.2)
    (Qax label start len) (first :: rest) hpiece).2
  apply QfA D anchor regularLabel rename label coefficient first rest
    (Qgg (IndexedRunStep label) _ _ _
      (Qfr label start len) hpiece)
  · intro p hp
    exact hname p.2 (hreg p hp)
  · intro p hp
    obtain ⟨hl, hu, he⟩ := QbX label start len p (hmem p hp)
    simpa only [he] using hline p.1 (mem_Ico.mpr ⟨hl, hu⟩) (by rw [he]; exact hreg p hp)
  · intro p q hp hq hpq hconst
    obtain ⟨hl, _, _⟩ := QbX label start len p (hmem p hp)
    obtain ⟨_, hu, _⟩ := QbX label start len q (hmem q hq)
    exact hnonzero p.1 q.1 p.2 hl hpq hu.le hconst
end TPC
end OAI
namespace OAI
namespace TPC
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {N segments : ℕ}
omit [Fintype V] in
lemma QfI {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (l : List V) (v : V) :
    (l.map f).idxOf (f v) = l.idxOf v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases hav : a = v
      · simp [hav]
      · have hfv : f a ≠ f v := fun h => hav (hf h)
        simp only [List.map_cons, List.idxOf_cons_ne _ hfv, List.idxOf_cons_ne _ hav, ih]
noncomputable def Qcj
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hN : Fintype.card V ≤ N)
    (t : BinaryTree V) (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (ha : ∀ a b, forestAdjacent t a b ↔ G.Adj a b) (color : V → Bool)
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) : ForestPathData N segments := by
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  have hH : H.IsAcyclic := hG.of_comap e.symm.toEmbedding
  let f : G →g H := ⟨e, by
    intro a b hab
    change G.Adj (e.symm (e a)) (e.symm (e b))
    simpa only [Equiv.symm_apply_apply] using hab⟩
  refine {
    vertices := Fintype.card V
    vertex_bound := hN
    graph := H
    acyclic := hH
    tree := t.map e
    nodup := by rw [forestNodes_map]; exact ht.map e.injective
    cover := ?_
    adjacent := ?_
    color := color ∘ e.symm
    start := e ∘ start
    finish := e ∘ finish
    walk := fun i => (p i).map f
    reduced := ?_ }
  · intro v
    rw [forestNodes_map]
    exact List.mem_map.mpr ⟨e.symm v, hc _, e.apply_symm_apply v⟩
  · intro a b
    have h := QbW e e.injective t (e.symm a) (e.symm b)
    change _ ↔ G.Adj (e.symm a) (e.symm b)
    simpa only [Equiv.apply_symm_apply] using h.trans (ha _ _)
  · intro i
    apply (hH.isPath_iff_isChain _).mp
    exact ((hG.isPath_iff_isChain _).mpr (hp i)).map e.injective
theorem Qe5
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hN : Fintype.card V ≤ N)
    (t : BinaryTree V) (ht : (forestNodes t).Nodup) (hc : ∀ v, v ∈ forestNodes t)
    (ha : ∀ a b, forestAdjacent t a b ↔ G.Adj a b) (color : V → Bool)
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) :
    (Qcj G hG hN t ht hc ha color start finish p hp).pattern =
      fun i => (p i).support.map (fun v => (forestNodes t).idxOf v) := by
  funext i
  simp only [ForestPathData.pattern, Qcj, Walk.support_map,
    forestNodes_map, List.map_map]
  apply List.map_congr_left
  intro v _
  exact QfI (Fintype.equivFin V) (Fintype.equivFin V).injective _ v
theorem Qe9 (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hN : Fintype.card V ≤ N) (color : V → Bool)
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) :
    ∃ t : BinaryTree V, (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
      (fun i => (p i).support.map (fun v => (forestNodes t).idxOf v)) ∈
        Set.range (@ForestPathData.pattern N segments) := by
  obtain ⟨t, ht, hc, ha⟩ := QeQ G hG
  refine ⟨t, ht, hc, ?_⟩
  exact ⟨Qcj G hG hN t ht hc ha color start finish p hp,
    Qe5 G hG hN t ht hc ha color start finish p hp⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {segments N : ℕ}
  (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
def QaD : Finset V :=
  univ.biUnion (fun i => (p i).support.toFinset)
lemma Qbt (i : Fin segments) (v : V) (hv : v ∈ (p i).support) :
    v ∈ QaD start finish p :=
  mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr hv⟩
theorem Qdo :
    (QaD start finish p).card ≤ ∑ i, (p i).support.length := by
  apply (card_biUnion_le).trans
  exact sum_le_sum (fun i _ => List.toFinset_card_le (p i).support)
abbrev walkFamilyGraph := G.induce (QaD start finish p : Set V)
def walkFamilyStart (i : Fin segments) : (QaD start finish p) :=
  ⟨start i, Qbt start finish p i _ (p i).start_mem_support⟩
def Qdn (i : Fin segments) : (QaD start finish p) :=
  ⟨finish i, Qbt start finish p i _ (p i).end_mem_support⟩
def Qbk (i : Fin segments) :
    (walkFamilyGraph start finish p).Walk
      (walkFamilyStart start finish p i) (Qdn start finish p i) :=
  (p i).induce _ (Qbt start finish p i)
theorem QgW (hG : G.IsAcyclic)
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges) (i : Fin segments) :
    List.IsChain (· ≠ ·) (Qbk start finish p i).edges := by
  have hH := hG.induce (QaD start finish p : Set V)
  apply (hH.isPath_iff_isChain _).mp
  apply (Walk.isPath_map_iff_of_injective (f := (Embedding.induce _).toHom)
    (show Function.Injective (Subtype.val : (QaD start finish p) → V)
      from Subtype.val_injective)).mp
  have hm : (Qbk start finish p i).map (Embedding.induce _).toHom = p i :=
    Walk.map_induce (p i) (Qbt start finish p i)
  rw [hm]
  exact (hG.isPath_iff_isChain _).mpr (hp i)
theorem Qe2 (hG : G.IsAcyclic)
    (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges)
    (hsize : (∑ i, (p i).support.length) ≤ N) (color : V → Bool) :
    ∃ t : BinaryTree (QaD start finish p),
      (forestNodes t).Nodup ∧ (∀ v, v ∈ forestNodes t) ∧
      (fun i => (Qbk start finish p i).support.map
        (fun v => @List.idxOf _ instBEqOfDecidableEq v (forestNodes t))) ∈
          Set.range (@ForestPathData.pattern N segments) := by
  have hcard : Fintype.card (QaD start finish p) ≤ N := by
    rw [Fintype.card_coe]
    exact (Qdo start finish p).trans hsize
  exact Qe9 (walkFamilyGraph start finish p) (hG.induce _) hcard
    (fun v => color v) (walkFamilyStart start finish p) (Qdn start finish p)
    (Qbk start finish p) (QgW start finish p hG hp)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {segments N : ℕ}
theorem Qe1
    (start finish : Fin segments → V) (p : ∀ i, G.Walk (start i) (finish i))
    (hG : G.IsAcyclic) (hp : ∀ i, List.IsChain (· ≠ ·) (p i).edges)
    (hsize : (∑ i, (p i).support.length) ≤ N) (color : V → Bool) :
    ∃ (number : V → ℕ) (code : ForestPathData.Code N segments),
      Set.InjOn number (QaD start finish p : Set V) ∧
      (∀ v ∈ QaD start finish p, number v < N) ∧
      ∀ i, Qas code i = (p i).support.map number := by
  classical
  obtain ⟨t, ht, hcover, d, hd⟩ := Qe2 start finish p hG hp hsize color
  let index : (QaD start finish p) → ℕ :=
    fun v => @List.idxOf _ instBEqOfDecidableEq v (forestNodes t)
  let number : V → ℕ := fun v =>
    if hv : v ∈ QaD start finish p then index ⟨v, hv⟩ else 0
  have hnumber (v : QaD start finish p) : number v.val = index v := by
    simp only [number, dif_pos v.property]
  have hindex : Function.Injective index := Qb3 t hcover
  have hnodes : (forestNodes t).length ≤ N := by
    rw [QbC, Qck t ht hcover, Fintype.card_coe]
    exact (Qdo start finish p).trans hsize
  refine ⟨number, d.code, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have heq : index ⟨a, ha⟩ = index ⟨b, hb⟩ := by
      simpa only [← hnumber] using hab
    exact congrArg Subtype.val (hindex heq)
  · intro v hv
    let : BEq (QaD start finish p) := instBEqOfDecidableEq
    rw [show number v = index ⟨v, hv⟩ from hnumber ⟨v, hv⟩]
    exact (List.idxOf_lt_length_iff.mpr (hcover ⟨v, hv⟩)).trans_le hnodes
  · intro i
    rw [Qep]
    have hi := congrFun hd i
    change d.pattern i = (Qbk start finish p i).support.map index at hi
    rw [hi]
    have hm : (Qbk start finish p i).map (Embedding.induce _).toHom = p i :=
      Walk.map_induce (p i) (Qbt start finish p i)
    have hs : (p i).support = (Qbk start finish p i).support.map
        (fun v => v.val) := by
      exact (congrArg (fun q : G.Walk (start i) (finish i) => q.support) hm).symm.trans
        (Walk.support_map _ _)
    rw [hs, List.map_map]
    apply List.map_congr_left
    intro v _
    exact (hnumber v).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset SimpleGraph
private theorem QfF {ι V : Type*} (i j : ι) (steps : List (V × ι)) :
    Sum.inl j ∈ QaB i steps ↔ j ∈ i :: steps.map Prod.snd := by
  induction steps generalizing i with
  | nil => simp [QaB]
  | cons step rest ih =>
      rcases step with ⟨x, k⟩
      simp [QaB, ih]
variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq ι]
theorem QgL {S N : ℕ}
    (D : Submodule K (α → K)) (anchor : ι → (α → K) ⧸ D)
    (regularLabel : ι → α) (label : ℕ → α) (coefficient : ℕ → K)
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (start : Fin S → ℕ) (first : Fin S → ι) (steps : Fin S → List (ℕ × ι))
    (hstart : ∀ i, ∃ c : K, D.mkQ (formalDeparture label coefficient (start i)) =
      anchor (first i) + c • D.mkQ (Pi.basisFun K α (regularLabel (first i))))
    (hdata : ∀ i, QuotientRunData D anchor regularLabel label coefficient (start i) (first i) (steps i))
    (hsize : (∑ i, (2 * (steps i).length + 1)) ≤ N) :
    ∃ (number : ι → ℕ) (code : ForestPathData.Code N S),
      (∀ i j, j ∈ first i :: (steps i).map Prod.snd → number j < N) ∧
      (∀ i j, j ∈ first i :: (steps i).map Prod.snd →
        ∀ k l, l ∈ first k :: (steps k).map Prod.snd → number j = number l → j = l) ∧
      ∀ i, evenEntries (Qas code i) =
        (first i :: (steps i).map Prod.snd).map number := by
  classical
  let direction := fun j => D.mkQ (Pi.basisFun K α (regularLabel j))
  let G := Qbz (K := K) anchor direction
  let vertices := fun i => QaB (first i) (Qbj D label coefficient (steps i))
  have hne : ∀ i, vertices i ≠ [] := fun i => Qcn _ _
  have hchain : ∀ i, (vertices i).IsChain G.Adj := fun i =>
    Qcm anchor direction (first i) _
      (Qcr D anchor regularLabel label coefficient
        (start i) (first i) (steps i) (hstart i) (hdata i))
  let starts := fun i => (vertices i).head (hne i)
  let finishes := fun i => (vertices i).getLast (hne i)
  let walk : ∀ i, G.Walk (starts i) (finishes i) := fun i =>
    Walk.ofSupport (vertices i) (hne i) (hchain i)
  have hsupport (i : Fin S) : (walk i).support = vertices i :=
    Walk.support_ofSupport (G := G) (hne i) (hchain i)
  have hG : G.IsAcyclic := Qcx anchor direction hind
  have hred : ∀ i, List.IsChain (· ≠ ·) (walk i).edges := by
    intro i
    apply (hG.isPath_iff_isChain _).mp
    exact QgI D anchor regularLabel label coefficient hind
      (start i) (first i) (steps i) (hstart i) (hdata i)
  have hsize' : (∑ i, (walk i).support.length) ≤ N := by
    simp_rw [hsupport]
    simpa only [vertices, Qfl, Qbj, List.length_map] using hsize
  obtain ⟨number, code, hinj, hbound, hdecode⟩ :=
    Qe1 starts finishes walk hG hred hsize'
      (Sum.elim (fun _ => true) (fun _ => false))
  have hmem : ∀ i j, j ∈ first i :: (steps i).map Prod.snd →
      Sum.inl j ∈ QaD starts finishes walk := by
    intro i j hj
    apply Qbt starts finishes walk i
    rw [hsupport]
    apply (QfF _ _ _).mpr
    simpa only [Qbj, List.map_map, Function.comp_def] using hj
  refine ⟨fun j => number (.inl j), code, ?_, ?_, ?_⟩
  · intro i j hj
    exact hbound _ (hmem i j hj)
  · intro i j hj k l hl heq
    exact Sum.inl.inj (hinj (hmem i j hj) (hmem k l hl) heq)
  · intro i
    rw [hdecode]
    rw [hsupport]
    rw [QeA]
    simp only [Qbj, List.map_map, Function.comp_def]
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α]
def QaR : List (Option α × Bool) → Option α → List (Bool × Bool)
  | [], _ => []
  | (none, _) :: rest, _ => (true, false) :: QaR rest none
  | (some a, cut) :: rest, previous =>
      (false, cut || decide (previous ≠ some a)) :: QaR rest (some a)
def Qal : List (Option α × Bool) → Option α → List α
  | [], _ => []
  | (none, _) :: rest, _ => Qal rest none
  | (some a, cut) :: rest, previous =>
      if cut = false ∧ previous = some a then Qal rest (some a)
      else a :: Qal rest (some a)
@[simp] theorem QcF (entries : List (Option α × Bool)) (previous : Option α) :
    (QaR entries previous).length = entries.length := by
  induction entries generalizing previous with
  | nil => rfl
  | cons entry rest ih => rcases entry with ⟨a, cut⟩; cases a <;> simp [QaR, ih]
theorem QeX (entries : List (Option Qac × Bool))
    (previous : Option Qac) (tail : List Qac) :
    QaG (QaR entries previous)
      (Qal entries previous ++ tail) previous = entries.map Prod.fst := by
  induction entries generalizing previous with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨a, cut⟩
      cases a with
      | none => simpa [QaR, Qal, QaG] using
          congrArg (List.cons none) (ih none)
      | some a =>
          cases cut with
          | true =>
              simpa [QaR, Qal, QaG] using
                congrArg (List.cons (some a)) (ih (some a))
          | false =>
              by_cases h : previous = some a
              · subst previous
                simpa [QaR, Qal, QaG] using
                  congrArg (List.cons (some a)) (ih (some a))
              · simpa [QaR, Qal, h, QaG] using
                  congrArg (List.cons (some a)) (ih (some a))
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α]
def QbR : List (Option α × Bool) → Option α → Option α
  | [], previous => previous
  | (a, _) :: rest, _ => QbR rest a
theorem Qd8 (l r : List (Option α × Bool)) (previous : Option α) :
    Qal (l ++ r) previous =
      Qal l previous ++
        Qal r (QbR l previous) := by
  induction l generalizing previous with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨a, cut⟩
      cases a with
      | none => simpa [Qal, QbR] using ih none
      | some a =>
          simp only [List.cons_append, Qal, QbR]
          split_ifs <;> simp only [ih, List.cons_append]
def Qbv : List α → List (Option α × Bool)
  | [] => []
  | a :: rest => (some a, true) :: rest.map (fun b => (some b, false))
theorem Qgw (l : List α) (previous : Option α) :
    Qal (l.map (fun a => (some a, false))) previous =
      columnRunHeads (l.map some) previous := by
  induction l generalizing previous with
  | nil => rfl
  | cons a rest ih =>
      by_cases h : previous = some a <;> simp [Qal, columnRunHeads, h, ih]
theorem Qgk (l : List α) (previous : Option α) :
    Qal (Qbv l) previous =
      columnRunHeads (l.map some) none := by
  cases l with
  | nil => rfl
  | cons a rest => simp [Qbv, Qal, columnRunHeads, Qgw]
def columnChunkCuts (chunks : List (List α ⊕ α)) : List (Option α × Bool) :=
  chunks.flatMap (Sum.elim Qbv (fun _ => [(none, false)]))
def Qaf (chunks : List (List α ⊕ α)) : List (α × Bool) :=
  chunks.flatMap (Sum.elim (fun l => l.map (fun a => (a, true))) (fun a => [(a, false)]))
def columnChunkRuns (chunks : List (List α ⊕ α)) : List α :=
  chunks.flatMap (Sum.elim (fun l => columnRunHeads (l.map some) none) (fun _ => []))
omit [DecidableEq α] in
theorem Qgl (l : List α) :
    (Qbv l).map Prod.fst = l.map some := by
  cases l <;> simp [Qbv, List.map_map, Function.comp_def]
omit [DecidableEq α] in
theorem QdU (chunks : List (List α ⊕ α)) :
    (columnChunkCuts chunks).map Prod.fst =
      (Qaf chunks).map (fun a => if a.2 then some a.1 else none) := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk <;>
        simp [columnChunkCuts, Qaf, Sum.elim, Qgl,
          List.map_map, Function.comp_def] at ih ⊢ <;> exact ih
theorem Qce (chunks : List (List α ⊕ α)) (previous : Option α) :
    Qal (columnChunkCuts chunks) previous = columnChunkRuns chunks := by
  induction chunks generalizing previous with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl block =>
          change Qal (Qbv block ++ columnChunkCuts rest) previous =
            columnRunHeads (block.map some) none ++ columnChunkRuns rest
          rw [Qd8, Qgk, ih]
      | inr a =>
          simpa [columnChunkCuts, Qal, columnChunkRuns] using ih none
def Qan (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    List (List α ⊕ α) :=
  chunks.flatMap (Sum.elim
    (fun l => Qab omitted (columnRunHeads (l.map some) none)) (fun _ => []))
theorem QdX (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    (Qan omitted chunks).flatMap (Sum.elim id List.singleton) =
      Qal (columnChunkCuts chunks) none := by
  rw [Qce]
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk <;>
        simp [Qan, columnChunkRuns, Sum.elim, List.flatMap_append,
          QbH] at ih ⊢ <;> exact ih
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [DecidableEq α]
omit [DecidableEq α] in
@[simp] theorem QgN (a b : List (List α ⊕ α)) :
    QaC (a ++ b) = QaC a + QaC b := by
  simp [QaC, List.filterMap_append]
omit [DecidableEq α] in
@[simp] theorem Qf8 (a b : List (List α ⊕ α)) :
    Qau (a ++ b) = Qau a + Qau b := by
  simp [Qau, List.filterMap_append]
theorem Qcz (l : List α) (omitted : Finset α)
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    Qau (Qab (fun a => decide (a ∈ omitted))
      (columnRunHeads (l.map some) none)) ≤ omitted.card := by
  let runs := columnRunHeads (l.map some) none
  have hn : (runs.filter (fun a => decide (a ∈ omitted))).Nodup :=
    (Qeb l hinterval).filter _
  change ((Qab _ runs).filterMap _).length ≤ _
  rw [Qbu, ← List.toFinset_card_of_nodup hn]
  apply card_le_card
  intro a ha
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
theorem QdI (l : List α) (omitted : Finset α)
    (hinterval : ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    QaC (Qab (fun a => decide (a ∈ omitted))
      (columnRunHeads (l.map some) none)) ≤ omitted.card + 1 := by
  have ho := Qcz l omitted hinterval
  have hr := Qc2 (fun a => decide (a ∈ omitted))
    (columnRunHeads (l.map some) none)
  have he := congrArg List.length (Qbu
    (fun a => decide (a ∈ omitted)) (columnRunHeads (l.map some) none))
  change Qau _ = _ at he
  omega
def Qam (chunks : List (List α ⊕ α)) : ℕ :=
  (chunks.filterMap (Sum.elim some (fun _ => none))).length
theorem Qd3 (chunks : List (List α ⊕ α)) (omitted : Finset α)
    (hinterval : ∀ l, Sum.inl l ∈ chunks → ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i = l.get k → l.get j = l.get i) :
    Qau (Qan (fun a => decide (a ∈ omitted)) chunks) ≤
        omitted.card * Qam chunks ∧
    QaC (Qan (fun a => decide (a ∈ omitted)) chunks) ≤
        (omitted.card + 1) * Qam chunks := by
  induction chunks with
  | nil => simp [Qan, Qam, Qau, QaC]
  | cons chunk rest ih =>
      have hir := ih (fun l hl => hinterval l (List.mem_cons_of_mem _ hl))
      cases chunk with
      | inl l =>
          have ho := Qcz l omitted (hinterval l (List.mem_cons_self))
          have hr := QdI l omitted (hinterval l (List.mem_cons_self))
          simp only [Qan, List.flatMap_cons, Sum.elim_inl,
            Qf8, QgN]
          change _ ≤ omitted.card * (Qam rest + 1) ∧
            _ ≤ (omitted.card + 1) * (Qam rest + 1)
          constructor
          · change Qau (Qab _ _) +
              Qau (Qan _ rest) ≤ _
            calc
              _ ≤ omitted.card + omitted.card * Qam rest := Nat.add_le_add ho hir.1
              _ = _ := by ring
          · change QaC (Qab _ _) +
              QaC (Qan _ rest) ≤ _
            calc
              _ ≤ (omitted.card + 1) + (omitted.card + 1) * Qam rest :=
                Nat.add_le_add hr hir.2
              _ = _ := by ring
      | inr a =>
          simpa [Qan, Qam, List.filterMap_cons, Sum.elim] using hir
theorem QcE (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    (Qan omitted chunks).length ≤ (Qaf chunks).length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl l =>
          have hl := (Qge omitted (columnRunHeads (l.map some) none)).trans
            (QcH (l.map some) none)
          simp only [List.length_map] at hl
          simpa only [Qan, Qaf, List.flatMap_cons, Sum.elim_inl,
            List.length_append, List.length_map] using Nat.add_le_add hl ih
      | inr a =>
          simpa [Qan, Qaf] using ih.trans (Nat.le_succ _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {K α ι : Type*} [Field K] [Fintype α] [DecidableEq ι]
theorem QgQ {N : ℕ}
    (D : Submodule K (α → K)) (anchor : ι → (α → K) ⧸ D)
    (regularLabel : ι → α) (label : ℕ → α) (coefficient : ℕ → K)
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (segments : List (List (ℕ × ι)))
    (hne : ∀ segment ∈ segments, segment ≠ [])
    (hstart : ∀ first rest, first :: rest ∈ segments → ∃ c : K,
      D.mkQ (formalDeparture label coefficient first.1) =
        anchor first.2 + c • D.mkQ (Pi.basisFun K α (regularLabel first.2)))
    (hdata : ∀ first rest, first :: rest ∈ segments →
      QuotientRunData D anchor regularLabel label coefficient first.1 first.2 rest)
    (hsize : 2 * (segments.map List.length).sum ≤ N) :
    ∃ (number : ι → ℕ) (code : ForestPathData.Code N segments.length),
      (∀ segment ∈ segments, ∀ p ∈ segment, number p.2 < N) ∧
      (∀ segment ∈ segments, ∀ p ∈ segment, ∀ other ∈ segments, ∀ q ∈ other,
        number p.2 = number q.2 → p.2 = q.2) ∧
      List.ofFn (fun i => evenEntries (Qas code i)) =
        segments.map (fun segment => segment.map (fun p => number p.2)) := by
  let seg : Fin segments.length → List (ℕ × ι) := segments.get
  have hseg (i : Fin segments.length) : seg i ∈ segments := List.get_mem _ _
  let first := fun i => (seg i).head (hne _ (hseg i))
  let rest := fun i => (seg i).tail
  have hsplit (i : Fin segments.length) : first i :: rest i = seg i :=
    List.cons_head_tail (hne _ (hseg i))
  have hmem (i : Fin segments.length) : first i :: rest i ∈ segments := by
    rw [hsplit]; exact hseg i
  have hs : (∑ i, (2 * (rest i).length + 1)) ≤ N := by
    apply le_trans (sum_le_sum (fun i _ => ?_))
      ((show (∑ i, 2 * (seg i).length) = 2 * (segments.map List.length).sum by
        rw [← mul_sum]
        congr 1
        rw [← List.sum_ofFn]
        change (List.ofFn (List.length ∘ segments.get)).sum = _
        rw [← List.map_ofFn, List.ofFn_get]).le.trans hsize)
    have hl := congrArg List.length (hsplit i)
    simp only [List.length_cons] at hl
    omega
  obtain ⟨number, code, hbound, hinj, hdecode⟩ :=
    QgL D anchor regularLabel label coefficient hind
      (fun i => (first i).1) (fun i => (first i).2) rest
      (fun i => hstart _ _ (hmem i)) (fun i => hdata _ _ (hmem i)) hs
  have hlabels (i : Fin segments.length) :
      (first i).2 :: (rest i).map Prod.snd = (seg i).map Prod.snd := by
    rw [← hsplit i]; rfl
  refine ⟨number, code, ?_, ?_, ?_⟩
  · intro segment hm p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
    apply hbound i p.2
    rw [hlabels]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · intro segment hm p hp other ho q hq heq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ho
    apply hinj i p.2 _ j q.2 _ heq
    · rw [hlabels]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · rw [hlabels]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · calc
      _ = List.ofFn (fun i => (seg i).map (fun p => number p.2)) := by
        congr 1
        funext i
        rw [hdecode, hlabels, List.map_map]
        rfl
      _ = _ := by
        change List.ofFn ((fun segment => segment.map (fun p => number p.2)) ∘ segments.get) = _
        rw [← List.map_ofFn, List.ofFn_get]
omit [Field K] [Fintype α] [DecidableEq ι] in
theorem QgP (pieces : List (List α ⊕ α)) :
    ((pieces.filterMap (Sum.elim some (fun _ => none))).map List.length).sum ≤
      (pieces.flatMap (Sum.elim id List.singleton)).length := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece with
      | inl segment => simpa using Nat.add_le_add_left ih segment.length
      | inr a =>
          simp only [List.filterMap_cons, Sum.elim_inr, List.flatMap_cons, List.length_append]
          simpa only [List.singleton, List.length_cons, List.length_nil, Nat.add_zero] using
            (ih.trans (Nat.le_add_left _ 1))
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α]
theorem Qd9 (l : List α) (previous : Option α) (a : α) (ha : a ∈ l) :
    previous = some a ∨ a ∈ columnRunHeads (l.map some) previous := by
  induction l generalizing previous with
  | nil => simp at ha
  | cons b rest ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · by_cases hp : previous = some a
        · exact Or.inl hp
        · exact Or.inr (by simp [columnRunHeads, hp])
      · rcases ih (some b) ha with heq | hm
        · have hab : b = a := Option.some.inj heq
          subst b
          by_cases hp : previous = some a
          · exact Or.inl hp
          · exact Or.inr (by simp [columnRunHeads, hp])
        · exact Or.inr (by
            simp only [List.map_cons, columnRunHeads]
            split_ifs <;> simp [hm])
theorem QfP (l : List α) (a : α) (ha : a ∈ l) :
    a ∈ columnRunHeads (l.map some) none := by
  exact (Qd9 l none a ha).resolve_left (by simp)
omit [DecidableEq α] in
theorem Qgh (omitted : α → Bool) (runs : List α)
    (a : α) (ha : a ∈ runs) (hregular : omitted a = false) :
    ∃ segment, Sum.inl segment ∈ Qab omitted runs ∧ a ∈ segment := by
  have hflat : a ∈ (Qab omitted runs).flatMap (Sum.elim id List.singleton) := by
    rwa [QbH]
  obtain ⟨piece, hp, ha⟩ := List.mem_flatMap.mp hflat
  cases piece with
  | inl segment => exact ⟨segment, hp, ha⟩
  | inr b =>
      have hab : a = b := List.mem_singleton.mp ha
      subst b
      have hm : a ∈ (Qab omitted runs).filterMap (Sum.elim (fun _ => none) some) :=
        List.mem_filterMap.mpr ⟨.inr a, hp, rfl⟩
      rw [Qbu] at hm
      have ht := (List.mem_filter.mp hm).2
      simp [hregular] at ht
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
private theorem Qeq {N S T : ℕ} (h : S = T)
    (code : ForestPathData.Code N S) :
    List.ofFn (fun i => evenEntries (Qas (h ▸ code) i)) =
      List.ofFn (fun i => evenEntries (Qas code i)) := by
  cases h
  rfl
variable {α : Type*} [DecidableEq α]
def Qag (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) : List (List (ℕ × α)) :=
  blocks.flatMap (fun b =>
    (Qab (fun p => omitted p.2) (Qax label b.1 b.2)).filterMap
      (Sum.elim some (fun _ => none)))
theorem QbZ (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) (segment : List (ℕ × α)) :
    segment ∈ Qag label omitted blocks ↔
      ∃ b ∈ blocks, Sum.inl segment ∈
        Qab (fun p => omitted p.2) (Qax label b.1 b.2) := by
  simp only [Qag, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, piece, hp, he⟩
    cases piece with
    | inl s => cases he; exact ⟨b, hb, hp⟩
    | inr z => simp at he
  · rintro ⟨b, hb, hs⟩
    exact ⟨b, hb, .inl segment, hs, rfl⟩
theorem Qfx (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) (segment : List (ℕ × α))
    (hs : segment ∈ Qag label omitted blocks) : segment ≠ [] := by
  obtain ⟨b, _, hb⟩ := (QbZ label omitted blocks segment).mp hs
  exact (Qbi _ _ _ hb).1
theorem Qfs (label : ℕ → α) (start len : ℕ) :
    (Qax label start len).length ≤ len := by
  have h := QcH ((blockLabelList label start len).map some) none
  rw [← Qco] at h
  simpa only [List.length_map, blockLabelList, List.length_range] using h
theorem Qfy (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) :
    ((Qag label omitted blocks).map List.length).sum ≤
      (blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
      have hb := QgP
        (Qab (fun p => omitted p.2) (Qax label b.1 b.2))
      rw [QbH] at hb
      have hb' := hb.trans (Qfs label b.1 b.2)
      simpa only [Qag, List.flatMap_cons, List.map_append,
        List.sum_append, List.map_cons, List.sum_cons] using Nat.add_le_add hb' ih
theorem Qfu (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) (b : ℕ × ℕ) (hb : b ∈ blocks) (z : α)
    (hz : z ∈ blockLabelList label b.1 b.2) (hregular : omitted z = false) :
    ∃ segment ∈ Qag label omitted blocks, ∃ p ∈ segment, p.2 = z := by
  have hr := QfP _ z hz
  rw [← Qco] at hr
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hr
  obtain ⟨segment, hs, hps⟩ := Qgh
    (fun p : ℕ × α => omitted p.2) (Qax label b.1 b.2) p hp (by rw [he]; exact hregular)
  exact ⟨segment, (QbZ label omitted blocks segment).mpr ⟨b, hb, hs⟩,
    p, hps, he⟩
variable {K ι : Type*} [Field K] [Fintype α] [DecidableEq ι]
theorem Qfz {N : ℕ}
    (D : Submodule K (α → K)) (anchor : ι → (α → K) ⧸ D)
    (regularLabel : ι → α) (rename : α → ι)
    (label : ℕ → α) (coefficient : ℕ → K) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ))
    (hind : LinearIndependent K (fun j => D.mkQ (Pi.basisFun K α (regularLabel j))))
    (hname : ∀ z, omitted z = false → regularLabel (rename z) = z)
    (hline : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), omitted (label t) = false →
      ∃ c : K, D.mkQ (formalDeparture label coefficient t) = anchor (rename (label t)) +
        c • D.mkQ (Pi.basisFun K α (regularLabel (rename (label t)))))
    (hnonzero : ∀ b ∈ blocks, ∀ a e z, b.1 ≤ a → a < e → e ≤ b.1 + b.2 →
      (∀ t ∈ Ico a e, label t = z) → (∑ t ∈ Ico a e, coefficient t) ≠ 0)
    (hsize : 2 * (blocks.map Prod.snd).sum ≤ N) :
    ∃ (number : ι → ℕ)
      (code : ForestPathData.Code N (Qag label omitted blocks).length),
      (∀ segment ∈ Qag label omitted blocks,
        ∀ p ∈ segment, number (rename p.2) < N) ∧
      (∀ segment ∈ Qag label omitted blocks, ∀ p ∈ segment,
        ∀ other ∈ Qag label omitted blocks, ∀ q ∈ other,
        number (rename p.2) = number (rename q.2) → p.2 = q.2) ∧
      List.ofFn (fun i => evenEntries (Qas code i)) =
        (Qag label omitted blocks).map
          (fun segment => segment.map (fun p => number (rename p.2))) := by
  let segments := Qag label omitted blocks
  let relabel := fun p : ℕ × α => (p.1, rename p.2)
  let renamed := segments.map (List.map relabel)
  have hreg : ∀ segment ∈ segments, ∀ p ∈ segment, omitted p.2 = false := by
    intro segment hs p hp
    obtain ⟨b, _, hb⟩ := (QbZ label omitted blocks segment).mp hs
    exact (Qbi _ _ _ hb).2 p hp
  have horigin : ∀ first rest, first :: rest ∈ renamed →
      ∃ p ps b, p :: ps ∈ segments ∧ b ∈ blocks ∧
        Sum.inl (p :: ps) ∈ Qab (fun p => omitted p.2)
          (Qax label b.1 b.2) ∧ first = relabel p ∧ rest = ps.map relabel := by
    intro first rest hs
    obtain ⟨segment, hsegment, he⟩ := List.mem_map.mp hs
    cases segment with
    | nil => simp at he
    | cons p ps =>
        obtain ⟨b, hb, hp⟩ := (QbZ label omitted blocks _).mp hsegment
        simp only [List.map_cons, List.cons.injEq] at he
        exact ⟨p, ps, b, hsegment, hb, hp, he.1.symm, he.2.symm⟩
  have hne : ∀ segment ∈ renamed, segment ≠ [] := by
    intro segment hs
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hs
    intro he
    exact Qfx label omitted blocks original ho (List.eq_nil_of_map_eq_nil he)
  have hstart : ∀ first rest, first :: rest ∈ renamed → ∃ c : K,
      D.mkQ (formalDeparture label coefficient first.1) =
        anchor first.2 + c • D.mkQ (Pi.basisFun K α (regularLabel first.2)) := by
    intro first rest hs
    obtain ⟨p, ps, b, _, hb, hp, rfl, _⟩ := horigin first rest hs
    have hm := (QbI _ _ _ hp).subset (List.mem_cons_self)
    obtain ⟨hl, hu, he⟩ := QbX label b.1 b.2 p hm
    simpa only [relabel, he] using hline b hb p.1 (mem_Ico.mpr ⟨hl, hu⟩)
      (by rw [he]; exact (Qbi _ _ _ hp).2 p List.mem_cons_self)
  have hdata : ∀ first rest, first :: rest ∈ renamed →
      QuotientRunData D anchor regularLabel label coefficient first.1 first.2 rest := by
    intro first rest hs
    obtain ⟨p, ps, b, _, hb, hp, rfl, rfl⟩ := horigin first rest hs
    exact QfB D anchor regularLabel rename label coefficient
      b.1 b.2 omitted p ps hp hname (hline b hb) (hnonzero b hb)
  have hbudget : 2 * (renamed.map List.length).sum ≤ N := by
    have h := Nat.mul_le_mul_left 2 (Qfy label omitted blocks)
    simpa only [renamed, List.map_map, List.length_map, Function.comp_def] using h.trans hsize
  obtain ⟨number, code, hbound, hinj, hdecode⟩ := QgQ D anchor
    regularLabel label coefficient hind renamed hne hstart hdata hbudget
  have hrenamedLength : renamed.length = segments.length := List.length_map (List.map relabel)
  let code' : ForestPathData.Code N segments.length := hrenamedLength ▸ code
  have hcode : List.ofFn (fun i => evenEntries (Qas code' i)) =
      segments.map (fun segment => segment.map (fun p => number (rename p.2))) := by
    change List.ofFn (fun i => evenEntries (Qas (hrenamedLength ▸ code) i)) = _
    rw [Qeq]
    simpa only [renamed, List.map_map, relabel, Function.comp_def] using hdecode
  refine ⟨number, code', ?_, ?_, hcode⟩
  · intro segment hs p hp
    exact hbound (segment.map relabel) (List.mem_map.mpr ⟨segment, hs, rfl⟩)
      (relabel p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro segment hs p hp other ho q hq he
    have hr := hinj (segment.map relabel) (List.mem_map.mpr ⟨segment, hs, rfl⟩)
      (relabel p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (other.map relabel) (List.mem_map.mpr ⟨other, ho, rfl⟩)
      (relabel q) (List.mem_map.mpr ⟨q, hq, rfl⟩) he
    exact (hname p.2 (hreg segment hs p hp)).symm.trans
      ((congrArg regularLabel hr).trans (hname q.2 (hreg other ho q hq)))
end TPC
end OAI
namespace OAI
namespace TPC
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
theorem Qea (f : α → β) (l : List α)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ a = b) :
    (columnRunHeads (l.map some) none).map f =
      columnRunHeads ((l.map f).map some) none := by
  rw [QbV, QbV]
  exact List.map_destutter (fun a ha b hb => not_congr (hinj a ha b hb).symm)
theorem Qd2 (f : α → β) (chunks : List (List α ⊕ α))
    (hinj : ∀ l, Sum.inl l ∈ chunks → ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ a = b) :
    (columnChunkRuns chunks).map f =
      columnChunkRuns (chunks.map (Sum.map (List.map f) f)) := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      have hi := ih (fun l hl => hinj l (List.mem_cons_of_mem _ hl))
      cases chunk with
      | inl l =>
          simp only [List.map_cons, Sum.map_inl, columnChunkRuns, List.flatMap_cons,
            Sum.elim_inl, List.map_append]
          rw [Qea f l (hinj l List.mem_cons_self)]
          exact congrArg (fun tail => columnRunHeads ((l.map f).map some) none ++ tail) hi
      | inr a => simpa only [columnChunkRuns, List.flatMap_cons, Sum.elim_inr, List.map_nil,
          List.nil_append, List.map_cons, Sum.map_inr] using hi
omit [DecidableEq α] [DecidableEq β] in
theorem QfO (f : α → β) (pieces : List (List α ⊕ α)) :
    (pieces.map (Sum.map (List.map f) f)).flatMap (Sum.elim id List.singleton) =
      (pieces.flatMap (Sum.elim id List.singleton)).map f := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        List.flatMap_cons, Sum.elim_inl, Sum.elim_inr, List.map_append,
        id_eq] <;> rw [ih]
      all_goals simp only [List.singleton, List.map_cons, List.map_nil]
theorem QfN (f : α → β) (omitted : α → Bool)
    (chunks : List (List α ⊕ α))
    (hinj : ∀ l, Sum.inl l ∈ chunks → ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ a = b) :
    ((Qan omitted chunks).map (Sum.map (List.map f) f)).flatMap
        (Sum.elim id List.singleton) =
      Qal (columnChunkCuts (chunks.map (Sum.map (List.map f) f))) none := by
  rw [QfO, QdX, Qce,
    Qce, Qd2 f chunks hinj]
omit [DecidableEq α] [DecidableEq β] in
theorem Qcp (f : α → β) (pieces : List (List α ⊕ α)) :
    (pieces.map (Sum.map (List.map f) f)).filterMap (Sum.elim some (fun _ => none)) =
      (pieces.filterMap (Sum.elim some (fun _ => none))).map (List.map f) := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        List.filterMap_cons, Sum.elim_inl, Sum.elim_inr] <;> rw [ih]
omit [DecidableEq α] [DecidableEq β] in
theorem QcY (f : α → β) (pieces : List (List α ⊕ α)) :
    (pieces.map (Sum.map (List.map f) f)).filterMap (Sum.elim (fun _ => none) some) =
      (pieces.filterMap (Sum.elim (fun _ => none) some)).map f := by
  induction pieces with
  | nil => rfl
  | cons piece pieces ih =>
      cases piece <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        List.filterMap_cons, Sum.elim_inl, Sum.elim_inr] <;> rw [ih]
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α]
theorem Qd1 (omitted : α → Bool) (chunks : List (List α ⊕ α)) :
    Qan omitted chunks =
      (chunks.filterMap (Sum.elim some (fun _ => none))).flatMap
        (fun block => Qab omitted (columnRunHeads (block.map some) none)) := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      cases chunk with
      | inl block =>
          simpa only [Qan, List.flatMap_cons, List.filterMap_cons, Sum.elim_inl] using
            congrArg (fun rest => Qab omitted
              (columnRunHeads (block.map some) none) ++ rest) ih
      | inr a =>
          simpa only [Qan, List.flatMap_cons, List.filterMap_cons,
            Sum.elim_inr, List.nil_append] using ih
theorem QdY (label : ℕ → α) (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList label b.1 b.2)) :
    Qan omitted chunks = blocks.flatMap (fun b =>
      Qab omitted (columnRunHeads ((blockLabelList label b.1 b.2).map some) none)) := by
  rw [Qd1, hblocks, List.flatMap_map]
theorem Qfw (label : ℕ → α) (omitted : α → Bool)
    (blocks : List (ℕ × ℕ)) :
    (Qag label omitted blocks).map (List.map Prod.snd) =
      (blocks.flatMap (fun b => Qab omitted
        (columnRunHeads ((blockLabelList label b.1 b.2).map some) none))).filterMap
          (Sum.elim some (fun _ => none)) := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
      change ((_ ++ Qag label omitted blocks).map (List.map Prod.snd)) = _
      rw [List.map_append]
      simp only [List.flatMap_cons, List.filterMap_append]
      rw [ih]
      congr 1
      rw [← Qcp, Qft]
theorem QcT (label : ℕ → α) (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList label b.1 b.2)) :
    (Qag label omitted blocks).map (List.map Prod.snd) =
      (Qan omitted chunks).filterMap (Sum.elim some (fun _ => none)) := by
  rw [QdY label omitted chunks blocks hblocks]
  exact Qfw label omitted blocks
omit [DecidableEq α] in
theorem Qgt (chunks : List (List α ⊕ α)) (a : α)
    (ha : (a, true) ∈ Qaf chunks) :
    ∃ block, Sum.inl block ∈ chunks ∧ a ∈ block := by
  obtain ⟨chunk, hc, ha⟩ := List.mem_flatMap.mp ha
  cases chunk with
  | inl block =>
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp ha
      have he : b = a := congrArg Prod.fst heq
      exact ⟨block, hc, he ▸ hb⟩
  | inr b =>
      have heq := List.mem_singleton.mp ha
      have hfalse : false = true := (congrArg Prod.snd heq).symm
      contradiction
theorem Qgv (label : ℕ → α) (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList label b.1 b.2))
    (a : α) (ha : (a, true) ∈ Qaf chunks) (hr : omitted a = false) :
    ∃ segment ∈ Qag label omitted blocks, ∃ p ∈ segment, p.2 = a := by
  obtain ⟨block, hb, hab⟩ := Qgt chunks a ha
  have hm : block ∈ chunks.filterMap (Sum.elim some (fun _ => none)) :=
    List.mem_filterMap.mpr ⟨.inl block, hb, rfl⟩
  rw [hblocks] at hm
  obtain ⟨b, hbb, he⟩ := List.mem_map.mp hm
  apply Qfu label omitted blocks b hbb a _ hr
  rwa [he]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [DecidableEq α] {N : ℕ}
def QaT : ℕ ⊕ ℕ → Qac
  | .inl a => .regular a
  | .inr a => .omitted a
lemma Qgq : Function.Injective QaT := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl
lemma Qc4 (a : ℕ ⊕ ℕ) (j : ℕ) :
    QaT a ≠ .freshImperfect j := by
  cases a <;> simp [QaT]
def Qaq (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) (i : Fin N) : Qac :=
  let j := Qaw label perfect i
  if j ∈ perfect then QaT (name j) else .freshImperfect j.val
lemma Qcd (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) {i j : Fin N} (h : label i = label j) :
    Qaq label perfect name i = Qaq label perfect name j := by
  have hr := (Qch label perfect i j).mpr h
  simp only [Qaq, hr]
theorem QdM (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ)
    (hname : ∀ i ∈ perfect, ∀ j ∈ perfect, name i = name j ↔ label i = label j)
    (i j : Fin N) :
    Qaq label perfect name i = Qaq label perfect name j ↔
      label i = label j := by
  constructor
  · intro heq
    let ri := Qaw label perfect i
    let rj := Qaw label perfect j
    change (if ri ∈ perfect then QaT (name ri) else .freshImperfect ri.val) =
      (if rj ∈ perfect then QaT (name rj) else .freshImperfect rj.val) at heq
    have hi := Qbp label perfect i
    have hj := Qbp label perfect j
    by_cases hri : ri ∈ perfect <;> by_cases hrj : rj ∈ perfect
    · rw [if_pos hri, if_pos hrj] at heq
      exact hi.symm.trans (((hname ri hri rj hrj).mp
        (Qgq heq)).trans hj)
    · rw [if_pos hri, if_neg hrj] at heq
      exact (Qc4 _ _ heq).elim
    · rw [if_neg hri, if_pos hrj] at heq
      exact (Qc4 _ _ heq.symm).elim
    · rw [if_neg hri, if_neg hrj] at heq
      have hr : ri = rj := Fin.ext (Qac.freshImperfect.inj heq)
      exact hi.symm.trans ((congrArg label hr).trans hj)
  · exact Qcd label perfect name
noncomputable def QaX (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) : List (Option Qac) :=
  List.ofFn (fun i => if i ∈ perfect then some (Qaq label perfect name i) else none)
theorem QdO (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) (i : Fin N) :
    Qa1 (QaX label perfect name)
      (Qaw label perfect i).val = Qaq label perfect name i := by
  let j := Qaw label perfect i
  have hj : j.val < N := j.isLt
  have heq : Qaq label perfect name j = Qaq label perfect name i :=
    Qcd label perfect name (Qbp label perfect i)
  have hget : (QaX label perfect name)[j.val]? =
      some (if j ∈ perfect then some (Qaq label perfect name j) else none) := by
    simp only [QaX, List.getElem?_ofFn, dif_pos hj, Fin.eta]
  change ((QaX label perfect name)[j.val]?.join).getD
    (.freshImperfect j.val) = _
  rw [hget]
  by_cases hp : j ∈ perfect
  · rw [if_pos hp]
    exact heq
  · rw [if_neg hp]
    change .freshImperfect j.val = Qaq label perfect name i
    symm
    exact if_neg hp
def Qak (perfect : Finset (Fin N)) : List (Fin N × Bool) :=
  List.ofFn (fun i => (i, decide (i ∈ perfect)))
theorem QcZ (label : Fin N → α) (perfect : Finset (Fin N))
    (name : Fin N → ℕ ⊕ ℕ) :
    markedColumn (Qaq label perfect name) (Qak perfect) =
      QaX label perfect name := by
  simp [markedColumn, Qak, QaX, List.map_ofFn,
    Function.comp_def]
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α] {n : ℕ}
def Qap (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n) : ℕ ⊕ ℕ :=
  if hi : label i ∈ regular then .inl (number ⟨label i, hi⟩)
  else .inr (Qaw label perfect i).val
theorem QcP (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i j : Fin n) (h : label i = label j) :
    Qap label perfect regular number i = Qap label perfect regular number j := by
  by_cases hi : label i ∈ regular <;> by_cases hj : label j ∈ regular
  · have he : (⟨label i, hi⟩ : regular) = ⟨label j, hj⟩ := Subtype.ext h
    simp only [Qap, dif_pos hi, dif_pos hj, he]
  · exact (hj (h ▸ hi)).elim
  · exact (hi (h.symm ▸ hj)).elim
  · simp only [Qap, dif_neg hi, dif_neg hj,
      (Qch label perfect i j).mpr h]
theorem Qe6 (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ)
    (hinj : ∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j)
    (i : Fin n) (hi : i ∈ perfect) (j : Fin n) (hj : j ∈ perfect) :
    Qap label perfect regular number i = Qap label perfect regular number j ↔
      label i = label j := by
  constructor
  · intro heq
    by_cases hir : label i ∈ regular <;> by_cases hjr : label j ∈ regular
    · simp only [Qap, dif_pos hir, dif_pos hjr, Sum.inl.injEq] at heq
      exact hinj i hi j hj hir hjr heq
    · simp only [Qap, dif_pos hir, dif_neg hjr, Sum.inl_ne_inr] at heq
    · simp only [Qap, dif_neg hir, dif_pos hjr, Sum.inr_ne_inl] at heq
    · simp only [Qap, dif_neg hir, dif_neg hjr, Sum.inr.injEq] at heq
      exact (Qch label perfect i j).mp (Fin.ext heq)
  · exact QcP label perfect regular number i j
theorem QcC (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ)
    (hinj : ∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j)
    (i j : Fin n) :
    Qaq label perfect (Qap label perfect regular number) i =
      Qaq label perfect (Qap label perfect regular number) j ↔ label i = label j := by
  apply QdM
  exact Qe6 label perfect regular number hinj
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α] {n : ℕ}
noncomputable def Qbg (label : Fin n → α) (perfect : Finset (Fin n))
    (name : Fin n → ℕ ⊕ ℕ) (a : α) : Qac := by
  classical
  exact if h : ∃ i, label i = a then Qaq label perfect name h.choose
    else .freshImperfect 0
theorem QbF (label : Fin n → α) (perfect : Finset (Fin n))
    (name : Fin n → ℕ ⊕ ℕ) (i : Fin n) :
    Qbg label perfect name (label i) = Qaq label perfect name i := by
  classical
  have h : ∃ j, label j = label i := ⟨i, rfl⟩
  simp only [Qbg, dif_pos h]
  exact Qcd label perfect name h.choose_spec
theorem QcB (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n) (hi : i ∈ perfect) :
    Qaq label perfect (Qap label perfect regular number) i =
      QaT (Qap label perfect regular number i) := by
  have hp := Qd7 label perfect i ⟨i, hi, rfl⟩
  rw [Qaq, if_pos hp]
  exact congrArg QaT (QcP label perfect regular number
    _ i (Qbp label perfect i))
theorem Qf7 (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n)
    (hi : i ∈ perfect) (hr : label i ∈ regular) :
    Qbg label perfect (Qap label perfect regular number) (label i) =
      .regular (number ⟨label i, hr⟩) := by
  rw [QbF, QcB label perfect regular number i hi]
  simp only [Qap, dif_pos hr, QaT]
theorem Qf6 (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (i : Fin n)
    (hi : i ∈ perfect) (hr : label i ∉ regular) :
    Qbg label perfect (Qap label perfect regular number) (label i) =
      .omitted (Qaw label perfect i).val := by
  rw [QbF, QcB label perfect regular number i hi]
  simp only [Qap, dif_neg hr, QaT]
theorem Qf5 (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ)
    (hinj : ∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j)
    (i j : Fin n) :
    Qbg label perfect (Qap label perfect regular number) (label i) =
      Qbg label perfect (Qap label perfect regular number) (label j) ↔
        label i = label j := by
  rw [QbF, QbF]
  exact QcC label perfect regular number hinj i j
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α] {n N : ℕ}
omit [DecidableEq α] in
theorem Qgu (label : Fin n → α) (perfect : Finset (Fin n))
    (chunks : List (List α ⊕ α))
    (hentries : Qaf chunks =
      (Qak perfect).map (fun p => (label p.1, p.2)))
    (i : Fin n) (hi : i ∈ perfect) : (label i, true) ∈ Qaf chunks := by
  rw [hentries]
  simp only [Qak, List.map_ofFn, Function.comp_def]
  apply List.mem_ofFn.mpr
  exact ⟨i, by simp [hi]⟩
omit [DecidableEq α] in
theorem Qb2 (label : Fin n → α) (perfect : Finset (Fin n))
    (chunks : List (List α ⊕ α))
    (hentries : Qaf chunks =
      (Qak perfect).map (fun p => (label p.1, p.2)))
    (a : α) (ha : (a, true) ∈ Qaf chunks) :
    ∃ i ∈ perfect, label i = a := by
  rw [hentries] at ha
  simp only [Qak, List.map_ofFn, Function.comp_def, List.mem_ofFn] at ha
  obtain ⟨i, he⟩ := ha
  have hlabel : label i = a := congrArg Prod.fst he
  have hperfect : decide (i ∈ perfect) = true := congrArg Prod.snd he
  exact ⟨i, of_decide_eq_true hperfect, hlabel⟩
theorem QgO (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (lineNumber : α → ℕ)
    (hnumber : ∀ z (hz : z ∈ regular), lineNumber z = number ⟨z, hz⟩)
    (labelNat : ℕ → α)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hentries : Qaf chunks =
      (Qak perfect).map (fun p => (label p.1, p.2)))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList labelNat b.1 b.2))
    (hbound : ∀ segment ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment, lineNumber p.2 < N)
    (hinj : ∀ segment ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment,
      ∀ other ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ q ∈ other, lineNumber p.2 = lineNumber q.2 → p.2 = q.2) :
    (∀ i ∈ perfect, ∀ hi : label i ∈ regular, number ⟨label i, hi⟩ < N) ∧
    (∀ i ∈ perfect, ∀ j ∈ perfect, ∀ (hi : label i ∈ regular) (hj : label j ∈ regular),
      number ⟨label i, hi⟩ = number ⟨label j, hj⟩ → label i = label j) := by
  have hcover (i : Fin n) (hi : i ∈ perfect) (hr : label i ∈ regular) :
      ∃ segment ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
        ∃ p ∈ segment, p.2 = label i := by
    exact Qgv labelNat (fun z => decide (z ∉ regular)) chunks blocks
      hblocks (label i) (Qgu label perfect chunks hentries i hi) (by simp [hr])
  have hnamed (i : Fin n) (hi : label i ∈ regular) (p : ℕ × α) (hp : p.2 = label i) :
      lineNumber p.2 = number ⟨label i, hi⟩ := by
    rw [hp]
    exact hnumber (label i) hi
  constructor
  · intro i hi hr
    obtain ⟨segment, hs, p, hp, he⟩ := hcover i hi hr
    simpa only [hnamed i hr p he] using hbound segment hs p hp
  · intro i hi j hj hri hrj heq
    obtain ⟨segment, hs, p, hp, hpi⟩ := hcover i hi hri
    obtain ⟨other, ho, q, hq, hqj⟩ := hcover j hj hrj
    have he : lineNumber p.2 = lineNumber q.2 := by
      simpa only [hnamed i hri p hpi, hnamed j hrj q hqj] using heq
    exact hpi.symm.trans ((hinj segment hs p hp other ho q hq he).trans hqj)
end TPC
end OAI
namespace OAI
namespace TPC
variable {α β : Type*} [DecidableEq α]
omit [DecidableEq α] in
theorem QcD (f : α → β) (chunks : List (List α ⊕ α)) :
    Qaf (chunks.map (Sum.map (List.map f) f)) =
      (Qaf chunks).map (fun a => (f a.1, a.2)) := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      cases chunk <;> simp only [List.map_cons, Sum.map_inl, Sum.map_inr,
        Qaf, List.flatMap_cons, Sum.elim_inl, Sum.elim_inr,
        List.map_append, List.map_map, Function.comp_def, List.map_nil] at ih ⊢ <;> rw [ih]
theorem QcI (l : List α) (a : α)
    (ha : a ∈ columnRunHeads (l.map some) none) : a ∈ l := by
  rw [QbV] at ha
  exact (List.destutter_sublist (R := (· ≠ ·)) l).subset ha
theorem Qd0 (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (segment : List α)
    (hs : Sum.inl segment ∈ Qan omitted chunks) :
    segment ≠ [] ∧ ∀ a ∈ segment, omitted a = false ∧ (a, true) ∈ Qaf chunks := by
  obtain ⟨chunk, hc, hs⟩ := List.mem_flatMap.mp hs
  cases chunk with
  | inr a => simp at hs
  | inl block =>
      have hr := Qbi omitted
        (columnRunHeads (block.map some) none) segment hs
      refine ⟨hr.1, ?_⟩
      intro a ha
      have hm := (QbI omitted
        (columnRunHeads (block.map some) none) segment hs).subset ha
      have hb := QcI block a hm
      exact ⟨hr.2 a ha, List.mem_flatMap.mpr ⟨.inl block, hc, List.mem_map.mpr ⟨a, hb, rfl⟩⟩⟩
theorem QdZ (omitted : α → Bool)
    (chunks : List (List α ⊕ α)) (a : α)
    (ha : Sum.inr a ∈ Qan omitted chunks) :
    omitted a = true ∧ (a, true) ∈ Qaf chunks := by
  obtain ⟨chunk, hc, ha⟩ := List.mem_flatMap.mp ha
  cases chunk with
  | inr z => simp at ha
  | inl block =>
      have hm : a ∈ (Qab omitted (columnRunHeads (block.map some) none)).filterMap
          (Sum.elim (fun _ => none) some) := List.mem_filterMap.mpr ⟨.inr a, ha, rfl⟩
      rw [Qbu] at hm
      obtain ⟨hr, ho⟩ := List.mem_filter.mp hm
      have hb := QcI block a hr
      exact ⟨ho, List.mem_flatMap.mpr ⟨.inl block, hc, List.mem_map.mpr ⟨a, hb, rfl⟩⟩⟩
omit [DecidableEq α] in
theorem Qf9 {N : ℕ} (names : List Qac)
    (h : ∀ a ∈ names, ∃ j : Fin N, a = .omitted j.val) :
    ∃ indices : List (Fin N), indices.length = names.length ∧
      indices.map (fun j => Qac.omitted j.val) = names := by
  induction names with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a names ih =>
      obtain ⟨j, hj⟩ := h a List.mem_cons_self
      obtain ⟨indices, hl, he⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      exact ⟨j :: indices, by simp only [List.length_cons, hl], by rw [List.map_cons, he, ← hj]⟩
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} {N : ℕ}
def paddedListCode (l : List α) (h : l.length ≤ N) (default : α) : Fin N → α :=
  fun i => (l ++ List.replicate (N - l.length) default)[i.val]'(by
    simp only [List.length_append, List.length_replicate]
    omega)
@[simp] theorem Qb1 (l : List α) (h : l.length ≤ N) (default : α) :
    List.ofFn (paddedListCode l h default) = l ++ List.replicate (N - l.length) default := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, paddedListCode]
end TPC
end OAI
namespace OAI
namespace TPC
private def columnPieceMask (pieces : List (List Qac ⊕ Qac)) :
    List Bool := pieces.map (Sum.elim (fun _ => true) (fun _ => false))
private def QbT (pieces : List (List Qac ⊕ Qac)) :
    List (List Qac) :=
  pieces.filterMap (Sum.elim some (fun _ => none))
private def QbS (pieces : List (List Qac ⊕ Qac)) :
    List Qac :=
  pieces.filterMap (Sum.elim (fun _ => none) some)
private def Qcg (pieces : List (List Qac ⊕ Qac)) :
    List Qac :=
  pieces.flatMap (Sum.elim id List.singleton)
theorem QgV (full padding : List (Option Qac))
    (j : ℕ) (hj : j < full.length) :
    Qa1 (full ++ padding) j = Qa1 full j := by
  simp only [Qa1, List.getElem?_append_left hj]
theorem Qeg {α : Type*} {N segments omitted imperfect : ℕ} (hN : 0 < N)
    (name : α → Qac)
    (pathCode : ForestPathData.Code N segments)
    (entries : List (α × Bool)) (hentries : entries.length ≤ N)
    (cuts : List (Option Qac × Bool))
    (hcuts : cuts.map Prod.fst = markedColumn name entries)
    (pieces : List (List Qac ⊕ Qac))
    (hpieces : pieces.length ≤ N)
    (regularTail : List (List Qac))
    (hregular : List.ofFn (fun i => (evenEntries (Qas pathCode i)).map Qac.regular) =
      QbT pieces ++ regularTail)
    (omittedNames : List (Fin N)) (homittedSize : omittedNames.length ≤ omitted)
    (homitted : QbS pieces =
      omittedNames.map (fun j => Qac.omitted j.val))
    (hheads : Qcg pieces = Qal cuts none)
    (reference : α → Fin N)
    (hreferenceSize :
      (entries.filterMap (fun a => if a.2 then none else some (reference a.1))).length ≤ imperfect)
    (hreferenceBound : ∀ a ∈ entries, a.2 = false → (reference a.1).val < entries.length)
    (hreference : ∀ a ∈ entries, a.2 = false →
      Qa1 (markedColumn name entries) (reference a.1).val = name a.1) :
    ∃ code : Qat N segments omitted imperfect,
      (QaZ code).take entries.length = entries.map (fun a => name a.1) := by
  let zero : Fin N := ⟨0, hN⟩
  let marked := markedColumn name entries
  let flags := QaR cuts none
  have hflags : flags.length ≤ N := by
    have hc := congrArg List.length hcuts
    simp only [List.length_map, markedColumn] at hc
    simpa only [flags, QcF] using hc.le.trans hentries
  have hmask : (columnPieceMask pieces).length ≤ N := by
    simpa only [columnPieceMask, List.length_map] using hpieces
  let refs := entries.filterMap (fun a => if a.2 then none else some (reference a.1))
  let code : Qat N segments omitted imperfect :=
    (pathCode, paddedListCode (columnPieceMask pieces) hmask false,
      paddedListCode flags hflags (false, false),
      paddedListCode omittedNames homittedSize zero,
      paddedListCode refs hreferenceSize zero)
  let omittedTail := (List.replicate (omitted - omittedNames.length) zero).map
    (fun j => Qac.omitted j.val)
  let maskPadding := List.replicate (N - (columnPieceMask pieces).length) false
  let extraRuns := mergeColumnRuns maskPadding regularTail omittedTail
  have hpaths : List.ofFn (fun i => (evenEntries (Qas code.1 i)).map
      Qac.regular) = QbT pieces ++ regularTail := by
    change List.ofFn (fun i => (evenEntries (Qas pathCode i)).map
      Qac.regular) = _
    exact hregular
  have homit : List.ofFn (fun i => Qac.omitted (code.2.2.2.1 i).val) =
      QbS pieces ++ omittedTail := by
    change List.ofFn (fun i => Qac.omitted
      (paddedListCode omittedNames homittedSize zero i).val) = _
    rw [List.ofFn_comp' (paddedListCode omittedNames homittedSize zero)
      (fun j : Fin N => Qac.omitted j.val),
      Qb1, List.map_append, ← homitted]
  have hruns : mergeColumnRuns (List.ofFn code.2.1)
      (List.ofFn (fun i => (evenEntries (Qas code.1 i)).map Qac.regular))
      (List.ofFn (fun i => Qac.omitted (code.2.2.2.1 i).val)) =
        Qal cuts none ++ extraRuns := by
    rw [hpaths, homit]
    change mergeColumnRuns (List.ofFn (paddedListCode (columnPieceMask pieces) hmask false)) _ _ = _
    rw [Qb1]
    have hm := QfT pieces maskPadding regularTail omittedTail
    have hm' : mergeColumnRuns (columnPieceMask pieces ++ maskPadding)
        (QbT pieces ++ regularTail) (QbS pieces ++ omittedTail) =
        Qcg pieces ++ extraRuns := by
      simpa only [columnPieceMask, QbT, QbS,
        Qcg, extraRuns] using hm
    rw [hheads] at hm'
    exact hm'
  let full := QaG (List.ofFn code.2.2.1) (Qal cuts none ++ extraRuns) none
  have hfullPrefix : full.take entries.length = marked := by
    have ht := QeY flags (List.replicate (N - flags.length) (false, false))
      (Qal cuts none ++ extraRuns) none
    rw [QeX] at ht
    rw [hcuts] at ht
    change (QaG (List.ofFn (paddedListCode flags hflags (false, false)))
      (Qal cuts none ++ extraRuns) none).take entries.length = marked
    rw [Qb1]
    have hc : cuts.length = entries.length := by
      have hh := congrArg List.length hcuts
      simpa only [List.length_map, markedColumn] using hh
    simpa only [flags, QcF, hc, marked] using ht
  have hfull : full = marked ++ full.drop entries.length := by
    rw [← hfullPrefix]
    exact (List.take_append_drop _ _).symm
  have hlookup : ∀ a ∈ entries, a.2 = false →
      Qa1 full (reference a.1).val = name a.1 := by
    intro a ha hp
    rw [hfull, QgV]
    · exact hreference a ha hp
    · simpa only [marked, markedColumn, List.length_map] using hreferenceBound a ha hp
  have hrefs : List.ofFn (fun i => (code.2.2.2.2 i).val) =
      Qbs (fun a => (reference a).val) entries ++
        (List.replicate (imperfect - refs.length) zero).map Fin.val := by
    change List.ofFn (fun i => (paddedListCode refs hreferenceSize zero i).val) = _
    rw [List.ofFn_comp', Qb1, List.map_append]
    congr 1
    simp only [refs, Qbs, List.map_filterMap]
    apply List.filterMap_congr
    intro a _
    cases a.2 <;> rfl
  have hatt := QdA full name (fun a => (reference a).val)
    entries (full.drop entries.length)
    ((List.replicate (imperfect - refs.length) zero).map Fin.val) hlookup
  refine ⟨code, ?_⟩
  have hdecode : QaZ code =
      entries.map (fun a => name a.1) ++ QaM full (full.drop entries.length)
        ((List.replicate (imperfect - refs.length) zero).map Fin.val) := by
    dsimp only [QaZ]
    rw [hruns]
    change QaM full full (List.ofFn (fun i => (code.2.2.2.2 i).val)) = _
    rw [hrefs]
    calc
      _ = QaM full (marked ++ full.drop entries.length)
          (Qbs (fun a => (reference a).val) entries ++
            (List.replicate (imperfect - refs.length) zero).map Fin.val) :=
        congrArg (fun l => QaM full l _) hfull
      _ = _ := hatt
  rw [hdecode]
  simpa only [List.length_map] using
    (List.take_left (l₁ := entries.map (fun a => name a.1))
      (l₂ := QaM full (full.drop entries.length)
        ((List.replicate (imperfect - refs.length) zero).map Fin.val)))
end TPC
end OAI
namespace OAI
namespace TPC
private theorem QgM {α β : Type*} (reference : α → β)
    (entries : List (α × Bool)) :
    (entries.filterMap (fun a => if a.2 then none else some (reference a.1))).length =
      (entries.filter (fun a => !a.2)).length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨a, flag⟩
      cases flag <;> simp [ih]
theorem QdN {α : Type*} [DecidableEq α]
    {n N segments omitted imperfect : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (label : Fin n → α) (perfect : Finset (Fin n)) (name : Fin n → ℕ ⊕ ℕ)
    (pathCode : ForestPathData.Code N segments)
    (cuts : List (Option Qac × Bool))
    (hcuts : cuts.map Prod.fst = QaX label perfect name)
    (pieces : List (List Qac ⊕ Qac))
    (hpieces : pieces.length ≤ N)
    (regularTail : List (List Qac))
    (hregular : List.ofFn (fun i => (evenEntries (Qas pathCode i)).map
      Qac.regular) =
        pieces.filterMap (Sum.elim some (fun _ => none)) ++ regularTail)
    (omittedNames : List (Fin N)) (homittedSize : omittedNames.length ≤ omitted)
    (homitted : pieces.filterMap (Sum.elim (fun _ => none) some) =
      omittedNames.map (fun j => Qac.omitted j.val))
    (hheads : pieces.flatMap (Sum.elim id List.singleton) = Qal cuts none)
    (hI : ((Qak perfect).filter (fun a => !a.2)).length ≤ imperfect) :
    ∃ code : Qat N segments omitted imperfect,
      (QaZ code).take n = List.ofFn (Qaq label perfect name) := by
  let reference : Fin n → Fin N := fun i => Fin.castLE hn (Qaw label perfect i)
  have h := Qeg (imperfect := imperfect) hN (Qaq label perfect name) pathCode
    (Qak perfect) (by simpa [Qak] using hn)
    cuts (hcuts.trans (QcZ label perfect name).symm)
    pieces hpieces regularTail hregular omittedNames homittedSize homitted hheads reference
    (by rw [QgM]; exact hI)
    (by intro a _ _; simpa only [reference, Qak, List.length_ofFn, Fin.val_castLE] using
      (Qaw label perfect a.1).isLt)
    (by intro a _ _; rw [QcZ]; exact QdO label perfect name a.1)
  simpa only [Qak, List.length_ofFn, List.map_ofFn, Function.comp_def] using h
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
lemma QeL (d C : ℝ) (hd : d < 1) (hC : 0 ≤ C) :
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
lemma QeF (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, C * L ^ (0.92 : ℝ) * Real.log (4 * L) ≤ L := by
  filter_upwards [eventually_ge_atTop 4,
    QeL 0.92 (2 * C) (by norm_num) (by positivity)] with L hL hc
  have hLp : 0 < L := by linarith
  have hlog : Real.log (4 * L) ≤ 2 * Real.log L := by
    rw [Real.log_mul (by norm_num) hLp.ne']
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hL
    linarith
  calc
    _ ≤ C * L ^ (0.92 : ℝ) * (2 * Real.log L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (2 * C) * L ^ (0.92 : ℝ) * Real.log L := by ring
    _ ≤ L := hc
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QeE (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k N segments omitted imperfect : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      ((2 * segments + omitted + imperfect : ℕ) : ℝ) ≤ C * L ^ (0.92 : ℝ) →
      (Fintype.card (Qat N segments omitted imperfect) : ℝ) ≤
        Real.exp (52 * k) := by
  filter_upwards [eventually_ge_atTop 4, QeF C hC] with L hL hcost
  intro k N segments omitted imperfect hklo hkhi hN hNk hM
  let M := 2 * segments + omitted + imperfect
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNreal : (N : ℝ) ≤ 4 * L := by
    have h := (show (N : ℝ) ≤ 4 * k by exact_mod_cast hNk)
    linarith
  have hlogN : Real.log N ≤ Real.log (4 * L) := Real.log_le_log hNpos hNreal
  have hlogpos : 0 ≤ Real.log (4 * L) := Real.log_nonneg (by linarith)
  have hMcost : (M : ℝ) * Real.log N ≤ L := by
    calc
      _ ≤ (M : ℝ) * Real.log (4 * L) := mul_le_mul_of_nonneg_left hlogN (by positivity)
      _ ≤ (C * L ^ (0.92 : ℝ)) * Real.log (4 * L) :=
        mul_le_mul_of_nonneg_right hM hlogpos
      _ ≤ L := hcost
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbits : (2 : ℝ) ^ (6 * N + 1) ≤ Real.exp (6 * N + 1) := by
    calc
      _ ≤ (Real.exp 1) ^ (6 * N + 1) := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcard : (Fintype.card (Qat N segments omitted imperfect) : ℝ) ≤
      (2 : ℝ) ^ (6 * N + 1) * (N : ℝ) ^ M := by
    exact_mod_cast QdQ N segments omitted imperfect
  calc
    _ ≤ (2 : ℝ) ^ (6 * N + 1) * (N : ℝ) ^ M := hcard
    _ ≤ Real.exp (6 * N + 1) * Real.exp ((M : ℝ) * Real.log N) := by
      rw [Real.exp_nat_mul, Real.exp_log hNpos]
      exact mul_le_mul_of_nonneg_right hbits (by positivity)
    _ = Real.exp ((6 * N + 1) + (M : ℝ) * Real.log N) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (52 * k) := by
      apply Real.exp_le_exp.mpr
      have hNbound : (N : ℝ) ≤ 4 * k := by exact_mod_cast hNk
      linarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
abbrev Qb8 (N segments omitted imperfect : ℕ) :=
  Σ s : Fin (segments + 1), Σ o : Fin (omitted + 1), Σ i : Fin (imperfect + 1),
    Qat N s.val o.val i.val
theorem QeB (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ k N segments omitted imperfect : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      segments ≤ N → omitted ≤ N → imperfect ≤ N →
      ((2 * segments + omitted + imperfect : ℕ) : ℝ) ≤ C * L ^ (0.92 : ℝ) →
      (Fintype.card (Qb8 N segments omitted imperfect) : ℝ) ≤
        Real.exp (64 * k) := by
  filter_upwards [QeE C hC] with L hcode
  intro k N segments omitted imperfect hklo hkhi hN hNk hS hO hI hbudget
  have heach (s : Fin (segments + 1)) (o : Fin (omitted + 1)) (i : Fin (imperfect + 1)) :
      (Fintype.card (Qat N s.val o.val i.val) : ℝ) ≤ Real.exp (52 * k) := by
    apply hcode k N s.val o.val i.val hklo hkhi hN hNk
    apply le_trans _ hbudget
    exact_mod_cast (show 2 * s.val + o.val + i.val ≤ 2 * segments + omitted + imperfect by omega)
  have hfactor (a : ℕ) (ha : a ≤ N) : (a : ℝ) + 1 ≤ Real.exp N := by
    have h : (a : ℝ) ≤ N := by exact_mod_cast ha
    linarith [Real.add_one_le_exp (N : ℝ)]
  have hcounts : ((segments : ℝ) + 1) * (omitted + 1) * (imperfect + 1) ≤
      Real.exp (3 * N) := by
    calc
      _ ≤ Real.exp N * Real.exp N * Real.exp N := by
        gcongr
        · exact hfactor segments hS
        · exact hfactor omitted hO
        · exact hfactor imperfect hI
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    _ = ∑ s : Fin (segments + 1), ∑ o : Fin (omitted + 1), ∑ i : Fin (imperfect + 1),
        (Fintype.card (Qat N s.val o.val i.val) : ℝ) := by
      simp only [Qb8, Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _s : Fin (segments + 1), ∑ _o : Fin (omitted + 1), ∑ _i : Fin (imperfect + 1),
        Real.exp (52 * k) := by
      exact sum_le_sum (fun s _ => sum_le_sum (fun o _ => sum_le_sum (fun i _ => heach s o i)))
    _ = (((segments : ℝ) + 1) * (omitted + 1) * (imperfect + 1)) * Real.exp (52 * k) := by
      simp [mul_assoc]
    _ ≤ Real.exp (3 * N) * Real.exp (52 * k) :=
      mul_le_mul_of_nonneg_right hcounts (Real.exp_pos _).le
    _ = Real.exp (3 * N + 52 * k) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (64 * k) := by
      apply Real.exp_le_exp.mpr
      have h : (N : ℝ) ≤ 4 * k := by exact_mod_cast hNk
      linarith
end TPC
end OAI
namespace OAI
namespace TPC
noncomputable def Qbb {n N S O I : ℕ} (hn : n ≤ N)
    (code : Qat N S O I) : Fin n → Fin n → Bool :=
  fun i j => QcK code (Fin.castLE hn i) (Fin.castLE hn j)
theorem Qei {α : Type*} [DecidableEq α] {n N S O I : ℕ}
    (hn : n ≤ N) (code : Qat N S O I)
    (label : Fin n → α) (names : Fin n → Qac)
    (hprefix : (QaZ code).take n = List.ofFn names)
    (heq : ∀ i j, names i = names j ↔ label i = label j) :
    Qbb hn code = fun i j => decide (label i = label j) := by
  have hlookup (i : Fin n) :
      (QaZ code).getD i.val (.freshImperfect 0) = names i := by
    have h := congrArg (fun l => l.getD i.val (.freshImperfect 0)) hprefix
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt,
      List.getElem?_ofFn, dif_pos i.isLt, Fin.eta, Option.getD_some] using h
  funext i j
  unfold Qbb QcK
  simp only [Fin.val_castLE, hlookup]
  simp only [heq i j]
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} [DecidableEq α]
theorem QcJ {n N O I : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (label : Fin n → α) (perfect : Finset (Fin n))
    (regular : Finset α) (number : regular → ℕ) (lineNumber : α → ℕ)
    (hnumber : ∀ z (hz : z ∈ regular), lineNumber z = number ⟨z, hz⟩)
    (labelNat : ℕ → α)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hentries : Qaf chunks =
      (Qak perfect).map (fun p => (label p.1, p.2)))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList labelNat b.1 b.2))
    (pathCode : ForestPathData.Code N
      (Qag labelNat (fun z => decide (z ∉ regular)) blocks).length)
    (hbound : ∀ segment ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment, lineNumber p.2 < N)
    (hinj : ∀ segment ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ p ∈ segment,
      ∀ other ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
      ∀ q ∈ other, lineNumber p.2 = lineNumber q.2 → p.2 = q.2)
    (hdecode : List.ofFn (fun i => evenEntries (Qas pathCode i)) =
      (Qag labelNat (fun z => decide (z ∉ regular)) blocks).map
        (fun segment => segment.map (fun p => lineNumber p.2)))
    (hO : Qau (Qan (fun z => decide (z ∉ regular)) chunks) ≤ O)
    (hI : ((Qak perfect).filter (fun a => !a.2)).length ≤ I) :
    ∃ code : Qat N
        (Qag labelNat (fun z => decide (z ∉ regular)) blocks).length O I,
      (QaZ code).take n =
        List.ofFn (Qaq label perfect (Qap label perfect regular number)) ∧
      Qbb hn code = (fun i j => decide (label i = label j)) := by
  let isOmitted := fun z : α => decide (z ∉ regular)
  let segments := Qag labelNat isOmitted blocks
  let names := Qap label perfect regular number
  let f := Qbg label perfect names
  let raw := Qan isOmitted chunks
  let pieces := raw.map (Sum.map (List.map f) f)
  let namedChunks := chunks.map (Sum.map (List.map f) f)
  let cuts := columnChunkCuts namedChunks
  have hprops := QgO label perfect regular number lineNumber hnumber
    labelNat chunks blocks hentries hblocks hbound hinj
  have heq (i j : Fin n) : f (label i) = f (label j) ↔ label i = label j :=
    Qf5 label perfect regular number hprops.2 i j
  have hlocal : ∀ block, Sum.inl block ∈ chunks →
      ∀ a ∈ block, ∀ b ∈ block, f a = f b ↔ a = b := by
    intro block hb a ha b hbb
    have ha' : (a, true) ∈ Qaf chunks :=
      List.mem_flatMap.mpr ⟨.inl block, hb, List.mem_map.mpr ⟨a, ha, rfl⟩⟩
    have hb' : (b, true) ∈ Qaf chunks :=
      List.mem_flatMap.mpr ⟨.inl block, hb, List.mem_map.mpr ⟨b, hbb, rfl⟩⟩
    obtain ⟨i, _, hi⟩ := Qb2 label perfect chunks hentries a ha'
    obtain ⟨j, _, hj⟩ := Qb2 label perfect chunks hentries b hb'
    simpa only [hi, hj] using heq i j
  have hcuts : cuts.map Prod.fst = QaX label perfect names := by
    change (columnChunkCuts namedChunks).map Prod.fst = _
    rw [QdU]
    change (Qaf (chunks.map (Sum.map (List.map f) f))).map _ = _
    rw [QcD, hentries]
    simp only [Qak, List.map_ofFn, QaX,
      Function.comp_def]
    congr 1
    funext i
    by_cases hi : i ∈ perfect <;> simp [f, QbF, hi]
  have hpieces : pieces.length ≤ N := by
    change (raw.map _).length ≤ N
    rw [List.length_map]
    apply (QcE isOmitted chunks).trans
    rw [hentries, List.length_map]
    simpa only [Qak, List.length_ofFn] using hn
  have hlabels : segments.map (List.map Prod.snd) =
      raw.filterMap (Sum.elim some (fun _ => none)) :=
    QcT labelNat isOmitted chunks blocks hblocks
  have hregularName : ∀ segment ∈ segments, ∀ p ∈ segment,
      f p.2 = .regular (lineNumber p.2) := by
    intro segment hs p hp
    have hs' : segment.map Prod.snd ∈ raw.filterMap (Sum.elim some (fun _ => none)) := by
      rw [← hlabels]
      exact List.mem_map.mpr ⟨segment, hs, rfl⟩
    obtain ⟨piece, hpiece, hs'⟩ := List.mem_filterMap.mp hs'
    have hinl : Sum.inl (segment.map Prod.snd) ∈ raw := by
      cases piece with
      | inl l => cases hs'; exact hpiece
      | inr a => simp at hs'
    have hm := (Qd0 isOmitted chunks _ hinl).2 p.2
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hr : p.2 ∈ regular := by simpa only [isOmitted, decide_eq_false_iff_not, not_not] using hm.1
    obtain ⟨i, hip, hi⟩ := Qb2 label perfect chunks hentries p.2 hm.2
    have hir : label i ∈ regular := hi.symm ▸ hr
    have hn' : lineNumber p.2 = number ⟨label i, hir⟩ := by
      rw [← hi]
      exact hnumber (label i) hir
    calc
      f p.2 = f (label i) := congrArg f hi.symm
      _ = .regular (number ⟨label i, hir⟩) := Qf7 label perfect regular number i hip hir
      _ = _ := congrArg Qac.regular hn'.symm
  have hregular : List.ofFn (fun i => (evenEntries (Qas pathCode i)).map
      Qac.regular) = pieces.filterMap (Sum.elim some (fun _ => none)) := by
    have hd := congrArg (List.map (List.map Qac.regular)) hdecode
    simp only [List.map_ofFn, List.map_map, Function.comp_def] at hd
    calc
      _ = segments.map (fun segment => segment.map (fun p => .regular (lineNumber p.2))) := hd
      _ = segments.map (fun segment => segment.map (fun p => f p.2)) := by
        apply List.map_congr_left
        intro segment hs
        apply List.map_congr_left
        intro p hp
        exact (hregularName segment hs p hp).symm
      _ = (segments.map (List.map Prod.snd)).map (List.map f) := by
        simp only [List.map_map, Function.comp_def]
      _ = (raw.filterMap (Sum.elim some (fun _ => none))).map (List.map f) := by rw [hlabels]
      _ = _ := (Qcp f raw).symm
  have homit : ∀ a ∈ pieces.filterMap (Sum.elim (fun _ => none) some),
      ∃ j : Fin N, a = .omitted j.val := by
    intro a ha
    change a ∈ (raw.map (Sum.map (List.map f) f)).filterMap _ at ha
    rw [QcY] at ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    obtain ⟨piece, hp, hz⟩ := List.mem_filterMap.mp hz
    have hinr : Sum.inr z ∈ raw := by
      cases piece with
      | inl l => simp at hz
      | inr b => cases hz; exact hp
    have hm := QdZ isOmitted chunks z hinr
    have hr : z ∉ regular := of_decide_eq_true hm.1
    obtain ⟨i, hip, hi⟩ := Qb2 label perfect chunks hentries z hm.2
    have hir : label i ∉ regular := hi.symm ▸ hr
    refine ⟨Fin.castLE hn (Qaw label perfect i), ?_⟩
    simpa only [f, names, hi, Fin.val_castLE] using
      Qf6 label perfect regular number i hip hir
  obtain ⟨omittedNames, holen, homap⟩ := Qf9 _ homit
  have ho : omittedNames.length ≤ O := by
    rw [holen]
    change ((raw.map (Sum.map (List.map f) f)).filterMap _).length ≤ O
    rw [QcY, List.length_map]
    exact hO
  have hheads : pieces.flatMap (Sum.elim id List.singleton) = Qal cuts none :=
    QfN f isOmitted chunks hlocal
  obtain ⟨code, hprefix⟩ := QdN hN hn label perfect names pathCode cuts hcuts pieces hpieces []
    (by simpa only [List.append_nil] using hregular) omittedNames ho homap.symm hheads hI
  exact ⟨code, hprefix, Qei hn code label _ hprefix
    (QcC label perfect regular number hprops.2)⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
private theorem Qgi {α : Type*} (runs : List α) :
    Qab (fun _ => true) runs = runs.map Sum.inr := by
  induction runs with
  | nil => rfl
  | cons a runs ih => simp only [Qab, ite_true, List.map_cons, ih]
theorem Qfv {α : Type*} [DecidableEq α]
    (label : ℕ → α) (omitted : α → Bool) (blocks : List (ℕ × ℕ))
    (h : ∀ z, omitted z = true) : Qag label omitted blocks = [] := by
  have ho : omitted = fun _ => true := funext h
  subst omitted
  have hp (runs : List (ℕ × α)) :
      (Qab (fun _ => true) runs).filterMap (Sum.elim some (fun _ => none)) = [] := by
    rw [Qgi]
    simp only [List.filterMap_map, Function.comp_def, Sum.elim_inr, List.filterMap_eq_nil_iff]
    simp
  apply List.flatMap_eq_nil_iff.mpr
  intro b _
  exact hp _
private def Qez (N : ℕ) : ForestPathData.Code N 0 :=
  (⟨BinaryTree.nil, by simp⟩, Fin.elim0)
theorem Qef {α : Type*} [Fintype α] [DecidableEq α]
    {n N O I : ℕ} (hN : 0 < N) (hn : n ≤ N)
    (label : Fin n → α) (perfect : Finset (Fin n)) (regular : Finset α)
    (labelNat : ℕ → α) (coefficient : ℕ → ℝ)
    (chunks : List (List α ⊕ α)) (blocks : List (ℕ × ℕ))
    (hentries : Qaf chunks =
      (Qak perfect).map (fun p => (label p.1, p.2)))
    (hblocks : chunks.filterMap (Sum.elim some (fun _ => none)) =
      blocks.map (fun b => blockLabelList labelNat b.1 b.2))
    (D : Submodule ℝ (α → ℝ)) (anchor : regular → (α → ℝ) ⧸ D)
    (hind : LinearIndependent ℝ (fun z : regular => D.mkQ (Pi.basisFun ℝ α z)))
    (hline : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), ∀ ht : labelNat t ∈ regular,
      ∃ c : ℝ, D.mkQ (formalDeparture labelNat coefficient t) = anchor ⟨labelNat t, ht⟩ +
        c • D.mkQ (Pi.basisFun ℝ α (labelNat t)))
    (hnonzero : ∀ b ∈ blocks, ∀ a e z, b.1 ≤ a → a < e → e ≤ b.1 + b.2 →
      (∀ t ∈ Ico a e, labelNat t = z) → (∑ t ∈ Ico a e, coefficient t) ≠ 0)
    (hsize : 2 * (blocks.map Prod.snd).sum ≤ N)
    (hO : Qau (Qan (fun z => decide (z ∉ regular)) chunks) ≤ O)
    (hI : ((Qak perfect).filter (fun a => !a.2)).length ≤ I) :
    ∃ code : Qat N
        (Qag labelNat (fun z => decide (z ∉ regular)) blocks).length O I,
      Qbb hn code = fun i j => decide (label i = label j) := by
  classical
  by_cases hR : regular.Nonempty
  · let base : regular := ⟨hR.choose, hR.choose_spec⟩
    let rename : α → regular := fun z => if hz : z ∈ regular then ⟨z, hz⟩ else base
    have hrename (z : α) (hz : z ∈ regular) : rename z = ⟨z, hz⟩ := by
      simp only [rename, dif_pos hz]
    have hname : ∀ z, decide (z ∉ regular) = false → (rename z : α) = z := by
      intro z hz
      have hr : z ∈ regular := by simpa using hz
      rw [hrename z hr]
    have hl : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), decide (labelNat t ∉ regular) = false →
        ∃ c : ℝ, D.mkQ (formalDeparture labelNat coefficient t) = anchor (rename (labelNat t)) +
          c • D.mkQ (Pi.basisFun ℝ α (rename (labelNat t))) := by
      intro b hb t ht hr
      have hm : labelNat t ∈ regular := by simpa using hr
      simpa only [hrename _ hm] using hline b hb t ht hm
    obtain ⟨number, pathCode, hbound, hinj, hdecode⟩ := Qfz D anchor
      (fun z : regular => (z : α)) rename labelNat coefficient (fun z => decide (z ∉ regular))
      blocks hind hname hl hnonzero hsize
    obtain ⟨code, _, hp⟩ := QcJ hN hn label perfect regular number
      (fun z => number (rename z)) (fun z hz => congrArg number (hrename z hz))
      labelNat chunks blocks hentries hblocks pathCode hbound hinj hdecode hO hI
    exact ⟨code, hp⟩
  · have hno (z : α) : z ∉ regular := fun hz => hR ⟨z, hz⟩
    have hs := Qfv labelNat (fun z => decide (z ∉ regular)) blocks
      (fun z => by simp [hno z])
    let number : regular → ℕ := fun z => False.elim (hno z z.property)
    let pathCode : ForestPathData.Code N
        (Qag labelNat (fun z => decide (z ∉ regular)) blocks).length := by
      rw [hs]
      exact Qez N
    have hbound : ∀ segment ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ p ∈ segment, (0 : ℕ) < N := by simp only [hs, List.not_mem_nil, false_implies, implies_true]
    have hinj : ∀ segment ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ p ∈ segment,
        ∀ other ∈ Qag labelNat (fun z => decide (z ∉ regular)) blocks,
        ∀ q ∈ other, (0 : ℕ) = 0 → p.2 = q.2 := by
      simp only [hs, List.not_mem_nil, false_implies, implies_true]
    have hd : List.ofFn (fun i => evenEntries (Qas pathCode i)) =
        (Qag labelNat (fun z => decide (z ∉ regular)) blocks).map
          (fun segment => segment.map (fun _ => (0 : ℕ))) := by
      have hl : (Qag labelNat (fun z => decide (z ∉ regular)) blocks).length = 0 := by rw [hs]; rfl
      exact List.eq_nil_of_length_eq_zero (by simp only [List.length_ofFn, hl]) |>.trans (by rw [hs]; rfl)
    obtain ⟨code, _, hp⟩ := QcJ hN hn label perfect regular number
      (fun _ => 0) (fun z hz => (hno z hz).elim)
      labelNat chunks blocks hentries hblocks pathCode hbound hinj hd hO hI
    exact ⟨code, hp⟩
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*}
def QbK (n s : ℕ) : List ℕ := List.replicate (n / s) s ++ [n % s]
lemma Qhb (n s : ℕ) : (QbK n s).sum = n := by
  simpa [QbK, Nat.mul_comm] using Nat.div_add_mod n s
def shortBlocks (s : ℕ) (l : List α) : List (List α) :=
  (QbK l.length s).splitLengths l
@[simp] theorem Qdc (s : ℕ) (l : List α) : (shortBlocks s l).flatten = l := by
  exact List.flatten_splitLengths l _ (by rw [Qhb])
@[simp] theorem Qhd (s : ℕ) (l : List α) :
    (shortBlocks s l).length = l.length / s + 1 := by
  simp [shortBlocks, QbK]
theorem Qhe (s : ℕ) (hs : 0 < s) (l : List α) :
    ∀ block ∈ shortBlocks s l, block.length ≤ s := by
  apply List.length_mem_splitLengths
  intro n hn
  simp only [QbK, List.mem_append, List.mem_replicate, List.mem_singleton] at hn
  rcases hn with ⟨_, rfl⟩ | rfl
  · exact le_rfl
  · exact (Nat.mod_lt _ hs).le
theorem Qhc (s : ℕ) (l block : List α) (hb : block ∈ shortBlocks s l) :
    block.IsInfix l := by
  have h := List.infix_of_mem_flatten hb
  rwa [Qdc] at h
def Qa4 (s : ℕ) (chunks : List (List α ⊕ α)) : List (List α ⊕ α) :=
  chunks.flatMap (Sum.elim (fun l => (shortBlocks s l).map Sum.inl) (fun a => [Sum.inr a]))
lemma QdW (blocks : List (List α)) :
    Qaf (blocks.map Sum.inl) = blocks.flatten.map (fun a => (a, true)) := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
      simpa [Qaf, Sum.elim, List.map_append] using
        congrArg (List.append (block.map (fun a => (a, true)))) ih
lemma QdV (a b : List (List α ⊕ α)) :
    Qaf (a ++ b) = Qaf a ++ Qaf b := by
  simp [Qaf, List.flatMap_append]
theorem Qhq (s : ℕ) (chunks : List (List α ⊕ α)) :
    Qaf (Qa4 s chunks) = Qaf chunks := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl l =>
          change Qaf ((shortBlocks s l).map Sum.inl ++ Qa4 s rest) =
            l.map (fun a => (a, true)) ++ Qaf rest
          rw [QdV, QdW, Qdc, ih]
      | inr a =>
          simpa [Qa4, Qaf] using
            congrArg (List.cons (a, false)) ih
def QaO (chunks : List (List α ⊕ α)) : ℕ :=
  (chunks.map (Sum.elim List.length (fun _ => 0))).sum
lemma Qgm (a b : List (List α ⊕ α)) :
    Qam (a ++ b) = Qam a + Qam b := by
  simp [Qam, List.filterMap_append]
lemma Qgo (blocks : List (List α)) :
    Qam (blocks.map Sum.inl) = blocks.length := by
  simp [Qam, List.filterMap_map, Function.comp_def, Sum.elim]
theorem Qhp (s : ℕ) (chunks : List (List α ⊕ α)) :
    Qam (Qa4 s chunks) ≤
      QaO chunks / s + Qam chunks := by
  induction chunks with
  | nil => simp [Qa4, Qam, QaO]
  | cons chunk rest ih =>
      cases chunk with
      | inl l =>
          have hd := Nat.div_add_div_le_add_div (x := l.length) (y := QaO rest) (z := s)
          change Qam ((shortBlocks s l).map Sum.inl ++ Qa4 s rest) ≤
            (l.length + QaO rest) / s + (Qam rest + 1)
          rw [Qgm, Qgo, Qhd]
          omega
      | inr a =>
          simpa [Qa4, Qam, QaO, Sum.elim,
            List.filterMap_cons] using ih
end TPC
end OAI
namespace OAI
namespace TPC
variable {α β : Type*}
def Qa0 (entries : List (α × Bool)) : List (List α ⊕ α) :=
  (Qab (fun a => !a.2) entries).map (Sum.map (List.map Prod.fst) Prod.fst)
theorem QcU (entries : List (α × Bool)) :
    Qaf (Qa0 entries) = entries := by
  let raw := Qab (fun a : α × Bool => !a.2) entries
  have hf := QbH (fun a : α × Bool => !a.2) entries
  change Qaf (raw.map (Sum.map (List.map Prod.fst) Prod.fst)) = entries
  apply Eq.trans _ hf
  simp only [Qaf, List.flatMap_map]
  apply List.flatMap_congr
  intro piece hp
  cases piece with
  | inl segment =>
      have hreg := (Qbi (fun a : α × Bool => !a.2)
        entries segment hp).2
      simp only [Function.comp_def, Sum.map_inl, Sum.elim_inl, List.map_map, id_eq]
      calc
        _ = segment.map id := by
          apply List.map_congr_left
          intro a ha
          have hb := hreg a ha
          cases a with
          | mk a b => cases b <;> simp_all
        _ = segment := List.map_id _
  | inr a =>
      have hom : a ∈ raw.filterMap (Sum.elim (fun _ => none) some) :=
        List.mem_filterMap.mpr ⟨.inr a, hp, rfl⟩
      rw [show raw.filterMap (Sum.elim (fun _ => none) some) =
        entries.filter (fun a => !a.2) from Qbu _ _] at hom
      have hb := (List.mem_filter.mp hom).2
      cases a with
      | mk a b => cases b <;> simp_all [Sum.map, Function.comp_def, List.singleton]
lemma Qgn (f : α → β) (chunks : List (List α ⊕ α)) :
    Qam (chunks.map (Sum.map (List.map f) f)) = Qam chunks := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih => cases chunk <;>
      simpa [Qam, Sum.map, List.filterMap_cons, Sum.elim] using ih
lemma Qc3 (chunks : List (List α ⊕ α)) :
    QaO chunks ≤ (Qaf chunks).length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      cases chunk with
      | inl l => simpa [QaO, Qaf] using Nat.add_le_add_left ih l.length
      | inr a => simpa [QaO, Qaf] using ih.trans (Nat.le_succ _)
theorem QfD (entries : List (α × Bool)) :
    Qam (Qa0 entries) ≤
      (entries.filter (fun a => !a.2)).length + 1 := by
  unfold Qa0
  rw [Qgn]
  exact Qc2 _ _
def QaQ (s : ℕ) (entries : List (α × Bool)) : List (List α ⊕ α) :=
  Qa4 s (Qa0 entries)
@[simp] theorem Qdd (s : ℕ) (entries : List (α × Bool)) :
    Qaf (QaQ s entries) = entries := by
  rw [QaQ, Qhq, QcU]
theorem Qhh (s : ℕ) (entries : List (α × Bool)) :
    Qam (QaQ s entries) ≤
      entries.length / s + (entries.filter (fun a => !a.2)).length + 1 := by
  have h := Qhp s (Qa0 entries)
  have hn := Qc3 (Qa0 entries)
  rw [QcU] at hn
  have hd := Nat.div_le_div_right (c := s) hn
  have hc := QfD entries
  exact h.trans (by omega)
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*}
theorem Qdh (s : ℕ) (chunks : List (List α ⊕ α))
    (block : List α) (hb : Sum.inl block ∈ Qa4 s chunks) :
    ∃ large, Sum.inl large ∈ chunks ∧ block ∈ shortBlocks s large := by
  obtain ⟨piece, hp, hb⟩ := List.mem_flatMap.mp hb
  cases piece with
  | inl large =>
      simp only [Sum.elim_inl, List.mem_map, Sum.inl.injEq] at hb
      obtain ⟨l, hl, rfl⟩ := hb
      exact ⟨large, hp, hl⟩
  | inr a => simp at hb
theorem QfE (entries : List (α × Bool))
    (block : List α) (hb : Sum.inl block ∈ Qa0 entries) :
    ∃ raw, Sum.inl raw ∈ Qab (fun a : α × Bool => !a.2) entries ∧
      block = raw.map Prod.fst := by
  obtain ⟨piece, hp, he⟩ := List.mem_map.mp hb
  cases piece with
  | inl raw =>
      simp only [Sum.map_inl, Sum.inl.injEq] at he
      exact ⟨raw, hp, he.symm⟩
  | inr a => simp at he
theorem Qhk (s : ℕ) (entries : List (α × Bool))
    (block : List α) (hb : Sum.inl block ∈ QaQ s entries) :
    block.IsInfix (entries.map Prod.fst) ∧ ∀ a ∈ block, (a, true) ∈ entries := by
  obtain ⟨large, hl, hsub⟩ := Qdh s
    (Qa0 entries) block hb
  obtain ⟨raw, hr, rfl⟩ := QfE entries large hl
  have hi := QbI (fun a : α × Bool => !a.2) entries raw hr
  have hs := Qhc s (raw.map Prod.fst) block hsub
  refine ⟨hs.trans (hi.map Prod.fst), ?_⟩
  intro a ha
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (hs.subset ha)
  have hpreg := (Qbi (fun a : α × Bool => !a.2) entries raw hr).2 p hp
  have hmem := hi.subset hp
  rcases p with ⟨b, perfect⟩
  cases perfect <;> simp_all
theorem QdE (label : ℕ → α) (start total len : ℕ) (h : len ≤ total) :
    (blockLabelList label start total).take len = blockLabelList label start len := by
  induction len generalizing start total with
  | zero => simp [blockLabelList]
  | succ len ih =>
      cases total with
      | zero => omega
      | succ total =>
          rw [QbA, QbA, List.take_succ_cons, ih]
          omega
theorem QdD (label : ℕ → α) (start total a len : ℕ)
    (h : a + len ≤ total) :
    ((blockLabelList label start total).drop a).take len = blockLabelList label (start + a) len := by
  induction a generalizing start total with
  | zero => simpa using QdE label start total len (by simpa using h)
  | succ a ih =>
      cases total with
      | zero => omega
      | succ total =>
          rw [QbA, List.drop_succ_cons, ih (start + 1) total (by omega)]
          congr 1
          omega
theorem QfC (label : ℕ → α) (start total : ℕ)
    (block : List α) (hb : block.IsInfix (blockLabelList label start total)) :
    ∃ a, a + block.length ≤ total ∧ block = blockLabelList label (start + a) block.length := by
  obtain ⟨before, after, he⟩ := hb
  have hlen : before.length + block.length ≤ total := by
    have ht := congrArg List.length he
    simp only [List.length_append, blockLabelList, List.length_map, List.length_range] at ht
    omega
  refine ⟨before.length, hlen, ?_⟩
  rw [← QdD label start total before.length block.length hlen, ← he]
  simp
theorem Qhl (s : ℕ) (hs : 0 < s)
    (entries : List (α × Bool)) (block : List α)
    (hb : Sum.inl block ∈ QaQ s entries) : block.length ≤ s := by
  obtain ⟨large, _, hsub⟩ := Qdh s
    (Qa0 entries) block hb
  exact Qhe s hs large block hsub
theorem Qhj (N s : ℕ) (perfect : ℕ → Bool)
    (block : List ℕ)
    (hb : Sum.inl block ∈ QaQ s
      ((List.range N).map (fun i => (i, perfect i)))) :
    ∃ start, start + block.length ≤ N ∧
      block = (List.range block.length).map (fun i => start + i) ∧
      ∀ i ∈ block, perfect i = true := by
  obtain ⟨hinfix, hperfect⟩ := Qhk s _ block hb
  have hi : block.IsInfix (blockLabelList id 0 N) := by
    simpa [blockLabelList, List.map_map, Function.comp_def] using hinfix
  obtain ⟨start, hbound, hblock⟩ := QfC id 0 N block hi
  refine ⟨start, hbound, ?_, ?_⟩
  · simpa [blockLabelList] using hblock
  · intro i hi
    obtain ⟨j, _, heq⟩ := List.mem_map.mp (hperfect i hi)
    have hji : j = i := congrArg Prod.fst heq
    simpa only [hji] using congrArg Prod.snd heq
end TPC
end OAI
namespace OAI
namespace TPC
def Qar (b : ℕ × ℕ) : List ℕ :=
  (List.range b.2).map (fun j => b.1 + j)
private theorem QdT (N : ℕ) (perfect : ℕ → Bool)
    (blocks : List (List ℕ))
    (hblocks : ∀ block ∈ blocks, ∃ start, start + block.length ≤ N ∧
      block = Qar (start, block.length) ∧ ∀ i ∈ block, perfect i = true) :
    ∃ intervals : List (ℕ × ℕ), intervals.map Qar = blocks ∧
      ∀ b ∈ intervals, b.1 + b.2 ≤ N ∧ ∀ i ∈ Qar b, perfect i = true := by
  induction blocks with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons block blocks ih =>
      obtain ⟨start, hbound, heq, hp⟩ := hblocks block List.mem_cons_self
      obtain ⟨intervals, hi, hv⟩ := ih (fun b hb => hblocks b (List.mem_cons_of_mem _ hb))
      refine ⟨(start, block.length) :: intervals, ?_, ?_⟩
      · simpa only [List.map_cons, hi] using congrArg (fun tail => tail :: blocks) heq.symm
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨hbound, by simpa only [← heq] using hp⟩
        · exact hv b hb
variable {α : Type*}
theorem Qgp (chunks : List (List α ⊕ α)) :
    QaO chunks =
      ((chunks.filterMap (Sum.elim some (fun _ => none))).map List.length).sum := by
  induction chunks with
  | nil => rfl
  | cons chunk chunks ih =>
      cases chunk with
      | inl block =>
          simpa [QaO, List.filterMap_cons, Sum.elim] using
            congrArg (fun n => block.length + n) ih
      | inr a =>
          simpa [QaO, List.filterMap_cons, Sum.elim] using ih
theorem Qhi (N s : ℕ) (perfect : ℕ → Bool) :
    ∃ intervals : List (ℕ × ℕ),
      intervals.map Qar =
        ((QaQ s ((List.range N).map (fun i => (i, perfect i)))).filterMap
          (Sum.elim some (fun _ => none))) ∧
      intervals.length = Qam
        (QaQ s ((List.range N).map (fun i => (i, perfect i)))) ∧
      (intervals.map Prod.snd).sum ≤ N ∧
      ∀ b ∈ intervals, b.1 + b.2 ≤ N ∧ ∀ i ∈ Qar b, perfect i = true := by
  let chunks := QaQ s ((List.range N).map (fun i => (i, perfect i)))
  obtain ⟨intervals, he, hv⟩ := QdT N perfect
    (chunks.filterMap (Sum.elim some (fun _ => none))) (by
      intro block hb
      obtain ⟨piece, hp, heq⟩ := List.mem_filterMap.mp hb
      cases piece with
      | inl b =>
          cases heq
          exact Qhj N s perfect block hp
      | inr a => simp at heq)
  refine ⟨intervals, he, ?_, ?_, hv⟩
  · have h := congrArg List.length he
    simpa only [List.length_map, Qam] using h
  · have hlen : (intervals.map Prod.snd).sum = QaO chunks := by
      rw [Qgp, ← he, List.map_map]
      simp only [Qar, List.length_map, List.length_range, Function.comp_def]
    rw [hlen]
    have h := Qc3 chunks
    rw [show Qaf chunks = (List.range N).map (fun i => (i, perfect i)) from
      Qdd s _] at h
    simpa only [List.length_map, List.length_range] using h
end TPC
end OAI
namespace OAI
namespace TPC
variable {α : Type*} {n : ℕ}
def columnNatLabel (label : Fin n → α) (hn : 0 < n) (t : ℕ) : α :=
  if ht : t < n then label ⟨t, ht⟩ else label ⟨0, hn⟩
def QaI (perfect : Finset (Fin n)) (t : ℕ) : Bool :=
  if ht : t < n then decide ((⟨t, ht⟩ : Fin n) ∈ perfect) else false
theorem Qd4 (label : Fin n → α) (hn : 0 < n) (i : Fin n) :
    columnNatLabel label hn i.val = label i := by
  simp only [columnNatLabel, dif_pos i.isLt, Fin.eta]
theorem Qcf (perfect : Finset (Fin n)) (i : Fin n) :
    QaI perfect i.val = decide (i ∈ perfect) := by
  simp [QaI, i.isLt]
theorem Qc9 {β : Type*} (f : ℕ → β) (n : ℕ) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  simpa using (List.ofFn_getElem_eq_map (List.range n) f).symm
def QbL (label : Fin n → α) (hn : 0 < n) (perfect : Finset (Fin n)) (s : ℕ) :
    List (List α ⊕ α) :=
  (QaQ s ((List.range n).map (fun t => (t, QaI perfect t)))).map
    (Sum.map (List.map (columnNatLabel label hn)) (columnNatLabel label hn))
theorem Qhg (label : Fin n → α) (hn : 0 < n)
    (perfect : Finset (Fin n)) (s : ℕ) :
    Qaf (QbL label hn perfect s) =
      (Qak perfect).map (fun p => (label p.1, p.2)) := by
  rw [QbL, QcD, Qdd]
  simp only [Function.comp_def, Qc9, Qd4,
    Qcf, Qak, List.map_ofFn]
theorem Qhf (label : Fin n → α) (hn : 0 < n)
    (perfect : Finset (Fin n)) (s : ℕ) (hs : 0 < s) :
    ∃ blocks : List (ℕ × ℕ),
      (QbL label hn perfect s).filterMap (Sum.elim some (fun _ => none)) =
        blocks.map (fun b => blockLabelList (columnNatLabel label hn) b.1 b.2) ∧
      (blocks.map Prod.snd).sum ≤ n ∧
      blocks.length ≤ n / s + ((Qak perfect).filter (fun p => !p.2)).length + 1 ∧
      ∀ b ∈ blocks, b.1 + b.2 ≤ n ∧ b.2 ≤ s ∧
        ∀ t ∈ Qar b, QaI perfect t = true := by
  let entries := (List.range n).map (fun t => (t, QaI perfect t))
  let chunks := QaQ s entries
  obtain ⟨blocks, hblocks, hcount, hsum, hvalid⟩ :=
    Qhi n s (QaI perfect)
  refine ⟨blocks, ?_, hsum, ?_, ?_⟩
  · change (chunks.map (Sum.map (List.map (columnNatLabel label hn)) (columnNatLabel label hn))).filterMap _ = _
    rw [Qcp, ← hblocks, List.map_map]
    simp only [Qar, blockLabelList, List.map_map, Function.comp_def]
  · have hc := Qhh s entries
    rw [← hcount] at hc
    have hflags : (entries.filter (fun p => !p.2)).length =
        ((Qak perfect).filter (fun p => !p.2)).length := by
      have he : entries = (Qak perfect).map (fun p => (p.1.val, p.2)) := by
        simp only [entries, Qc9, Qcf, Qak, List.map_ofFn, Function.comp_def]
      rw [he, List.filter_map, List.length_map]
      rfl
    have he : entries.length = n := by simp only [entries, List.length_map, List.length_range]
    simpa only [he, hflags] using hc
  · intro b hb
    refine ⟨(hvalid b hb).1, ?_, (hvalid b hb).2⟩
    have hm : Qar b ∈ chunks.filterMap (Sum.elim some (fun _ => none)) := by
      rw [← hblocks]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
    obtain ⟨piece, hp, he⟩ := List.mem_filterMap.mp hm
    have hi : Sum.inl (Qar b) ∈ chunks := by
      cases piece with
      | inl block => cases he; exact hp
      | inr a => simp at he
    have hl := Qhl s hs entries (Qar b) hi
    simpa only [Qar, List.length_map, List.length_range] using hl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Submodule
variable {K α ι : Type*} [Field K] [Fintype α] [Fintype ι]
  [DecidableEq α] [DecidableEq ι]
theorem QeT (label : ι → α) (offset : ι → α → K) (r : ℕ)
    (hno : ∀ S : Finset (EqualLabelPairs label), S.card = r →
      ¬LinearIndependent K (pairFamily (Qbd label offset) S)) :
    ∃ (D : Submodule K (α → K)) (R : Finset α)
      (anchor : R → (α → K) ⧸ D), Rᶜ.card < 2 * r ∧
      LinearIndependent K (fun z : R => D.mkQ (Pi.basisFun K α z)) ∧
      ∀ (z : R) i, label i = z →
        ∃ c : K, D.mkQ (offset i) = anchor z + c • D.mkQ (Pi.basisFun K α z) := by
  classical
  obtain ⟨D, R, hcard, hind, _, hline⟩ := QeU label offset r hno
  let anchor : R → (α → K) ⧸ D := fun z =>
    if h : ∃ i, label i = z then D.mkQ (offset h.choose) else 0
  refine ⟨D, R, anchor, hcard, hind, ?_⟩
  intro z i hi
  have hex : ∃ j, label j = z := ⟨i, hi⟩
  obtain ⟨c, hc⟩ := hline z i hex.choose hi hex.choose_spec
  refine ⟨c, ?_⟩
  simpa only [anchor, dif_pos hex] using hc
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem Qee (L : ℝ) (hL : 1 ≤ L)
    (n s imperfect omittedLabels blocks segments omittedRuns : ℕ)
    (hn : (n : ℝ) ≤ 2 * L)
    (hs : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hI : (imperfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hO : (omittedLabels : ℝ) ≤ 2 * L ^ (1 / 50 : ℝ))
    (hB : blocks ≤ n / s + imperfect + 2)
    (hS : segments ≤ (omittedLabels + 1) * blocks)
    (hR : omittedRuns ≤ omittedLabels * blocks) :
    ((2 * segments + omittedRuns + imperfect : ℕ) : ℝ) ≤ 66 * L ^ (0.92 : ℝ) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hspos : (0 : ℝ) < s := (by positivity : (0 : ℝ) < L ^ (1 / 10 : ℝ) / 2).trans_le hs
  have hr : 1 ≤ L ^ (1 / 50 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hd : 1 ≤ L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hId : (imperfect : ℝ) ≤ 2 * L ^ (9 / 10 : ℝ) := hI.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num))
  have hprod : L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = L := by
    rw [← Real.rpow_add hLp]
    norm_num
  have hdiv : ((n / s : ℕ) : ℝ) ≤ 4 * L ^ (9 / 10 : ℝ) := by
    apply Nat.cast_div_le.trans
    apply (div_le_iff₀ hspos).mpr
    have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * L ^ (9 / 10 : ℝ) by positivity)
    calc
      (n : ℝ) ≤ 2 * L := hn
      _ = 2 * (L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by rw [hprod]
      _ = 4 * L ^ (9 / 10 : ℝ) * (L ^ (1 / 10 : ℝ) / 2) := by ring
      _ ≤ _ := hm
  have hB' : (blocks : ℝ) ≤ 8 * L ^ (9 / 10 : ℝ) := by
    have hb : (blocks : ℝ) ≤ ((n / s : ℕ) : ℝ) + imperfect + 2 := by exact_mod_cast hB
    linarith
  have hS' : (segments : ℝ) ≤ ((omittedLabels : ℝ) + 1) * blocks := by exact_mod_cast hS
  have hR' : (omittedRuns : ℝ) ≤ (omittedLabels : ℝ) * blocks := by exact_mod_cast hR
  have hfactor : 3 * (omittedLabels : ℝ) + 2 ≤ 8 * L ^ (1 / 50 : ℝ) := by linarith
  have hcost : (2 * (segments : ℝ) + omittedRuns + imperfect) ≤
      (3 * (omittedLabels : ℝ) + 2) * blocks + imperfect := by nlinarith
  have hm := mul_le_mul hfactor hB' (Nat.cast_nonneg blocks) (by positivity)
  have hI' : (imperfect : ℝ) ≤ 2 * (L ^ (1 / 50 : ℝ) * L ^ (9 / 10 : ℝ)) := by
    have ht := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hLp.le (9 / 10 : ℝ))
    nlinarith
  have hp : L ^ (1 / 50 : ℝ) * L ^ (9 / 10 : ℝ) = L ^ (0.92 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  push_cast
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
def QaA (perfect : Finset (Fin n)) : ℕ :=
  ((Qak perfect).filter (fun p => !p.2)).length
theorem Qfk (perfect : Finset (Fin n)) :
    QaA perfect ≤ n := by
  exact (List.length_filter_le _ _).trans (by simp [Qak])
def Qcb (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℝ) (perfect : Finset (Fin n)) (s : ℕ) : Prop :=
  ∀ start len, start + len ≤ n → len ≤ s →
      (∀ t ∈ Qar (start, len), QaI perfect t = true) →
      (∀ i j k : Fin (blockLabelList (columnNatLabel label hn) start len).length,
        i ≤ j → j ≤ k →
        (blockLabelList (columnNatLabel label hn) start len).get i =
          (blockLabelList (columnNatLabel label hn) start len).get k →
        (blockLabelList (columnNatLabel label hn) start len).get j =
          (blockLabelList (columnNatLabel label hn) start len).get i) ∧
      (∀ a b z, start ≤ a → a < b → b ≤ start + len →
        (∀ t ∈ Ico a b, columnNatLabel label hn t = z) →
        (∑ t ∈ Ico a b, coefficient t) ≠ 0)
theorem QfM (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℝ) (perfect : Finset (Fin n)) (s r : ℕ) (hs : 0 < s)
    (hno : ∀ S : Finset (EqualLabelPairs (fun i : perfect => label i.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (Qbd (fun i : perfect => label i.val)
        (fun i => formalDeparture (columnNatLabel label hn) coefficient i.val.val)) S))
    (hgeometry : Qcb label hn coefficient perfect s) :
    ∃ omittedLabels blocks segments omittedRuns : ℕ,
      omittedLabels < 2 * r ∧
      blocks ≤ n / s + QaA perfect + 1 ∧
      segments ≤ (omittedLabels + 1) * blocks ∧
      omittedRuns ≤ omittedLabels * blocks ∧
      segments ≤ n ∧ omittedRuns ≤ n ∧
      ∃ code : Qat (2 * n) segments omittedRuns (QaA perfect),
        Qbb (show n ≤ 2 * n by omega) code =
          fun i j => decide (label i = label j) := by
  classical
  let labelNat := columnNatLabel label hn
  let chunks := QbL label hn perfect s
  obtain ⟨blocks, hblocks, hsum, hcount, hvalid⟩ := Qhf label hn perfect s hs
  obtain ⟨D, regular, anchor, hsmall, hind, hline⟩ :=
    QeT (fun i : perfect => label i.val)
      (fun i => formalDeparture labelNat coefficient i.val.val) r hno
  have hl : ∀ b ∈ blocks, ∀ t ∈ Ico b.1 (b.1 + b.2), ∀ ht : labelNat t ∈ regular,
      ∃ c : ℝ, D.mkQ (formalDeparture labelNat coefficient t) =
        anchor ⟨labelNat t, ht⟩ + c • D.mkQ (Pi.basisFun ℝ α (labelNat t)) := by
    intro b hb t ht hr
    obtain ⟨htlo, hthi⟩ := mem_Ico.mp ht
    have htn : t < n := (mem_Ico.mp ht).2.trans_le (hvalid b hb).1
    have htp : QaI perfect t = true := (hvalid b hb).2.2 t (by
      simp only [Qar, List.mem_map, List.mem_range]
      exact ⟨t - b.1, by omega, by omega⟩)
    have hip : (⟨t, htn⟩ : Fin n) ∈ perfect := by
      simpa only [QaI, dif_pos htn, decide_eq_true_eq] using htp
    exact hline ⟨labelNat t, hr⟩ ⟨⟨t, htn⟩, hip⟩ (by
      change label ⟨t, htn⟩ = columnNatLabel label hn t
      simp only [columnNatLabel, dif_pos htn])
  have hg (b) (hb : b ∈ blocks) := hgeometry b.1 b.2
    (hvalid b hb).1 (hvalid b hb).2.1 (hvalid b hb).2.2
  have hi : ∀ l, Sum.inl l ∈ chunks → ∀ i j k : Fin l.length,
      i ≤ j → j ≤ k → l.get i = l.get k → l.get j = l.get i := by
    intro l hl
    have hm : l ∈ chunks.filterMap (Sum.elim some (fun _ => none)) :=
      List.mem_filterMap.mpr ⟨.inl l, hl, rfl⟩
    rw [hblocks] at hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact (hg b hb).1
  have ho := Qd3 chunks regularᶜ hi
  let pieces := Qan (fun z => decide (z ∉ regular)) chunks
  let S := (Qag labelNat (fun z => decide (z ∉ regular)) blocks).length
  let O := Qau pieces
  have hp : (Qag labelNat (fun z => decide (z ∉ regular)) blocks).map
      (List.map Prod.snd) = pieces.filterMap (Sum.elim some (fun _ => none)) :=
    QcT labelNat _ chunks blocks hblocks
  have hS : S = QaC pieces := by
    have he := congrArg List.length hp
    simpa only [List.length_map, QaC] using he
  have hB : Qam chunks = blocks.length := by
    change (chunks.filterMap (Sum.elim some (fun _ => none))).length = blocks.length
    change (QbL label hn perfect s |>.filterMap (Sum.elim some (fun _ => none))).length = _
    rw [hblocks, List.length_map]
  have hO : O ≤ regularᶜ.card * blocks.length := by
    simpa only [pieces, mem_compl, hB] using ho.1
  have hSbound : S ≤ (regularᶜ.card + 1) * blocks.length := by
    rw [hS]
    simpa only [pieces, mem_compl, hB] using ho.2
  have hentries := Qhg label hn perfect s
  have hpieces : pieces.length ≤ n := (QcE _ chunks).trans (by
    rw [hentries]
    simp only [List.length_map, Qak, List.length_ofFn]
    exact le_rfl)
  have hSn : S ≤ n := by
    rw [hS]
    exact (List.length_filterMap_le _ _).trans hpieces
  have hOn : O ≤ n := (List.length_filterMap_le _ _).trans hpieces
  obtain ⟨code, hcode⟩ := Qef (by omega : 0 < 2 * n)
    (by omega : n ≤ 2 * n) label perfect regular labelNat coefficient chunks blocks hentries hblocks
    D anchor hind hl (fun b hb => (hg b hb).2) (Nat.mul_le_mul_left 2 hsum) le_rfl le_rfl
  exact ⟨regularᶜ.card, blocks.length, S, O, hsmall, hcount, hSbound, hO, hSn, hOn, code, hcode⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qc6 (h : ℕ) (x : ℤ) (w : List SignedStep) :
    PositiveWord h x w ↔ ∀ i : Fin w.length,
      (w.get i).divisor ∣ x + Qad h (w.take i.val) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rw [Qc5, ih]
      constructor
      · rintro ⟨ha, hw⟩ i
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => simpa using ha
        | succ i =>
            simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
              Qbm, add_assoc] using hw ⟨i, by simpa using hi⟩
      · intro hw
        refine ⟨?_, ?_⟩
        · simpa using hw ⟨0, by simp⟩
        · intro i
          simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons,
            Qbm, add_assoc] using hw ⟨i.val + 1, by simp⟩
theorem Qgy {h : ℕ} {x : ℤ} {w : List SignedStep}
    (start len : ℕ) (hend : start + len ≤ w.length)
    (hlit : ∀ i : Fin w.length, start ≤ i.val → i.val < start + len →
      (w.get i).divisor ∣ x + Qad h (w.take i.val)) :
    PositiveWord h (x + Qad h (w.take start)) (wordSlice w start (start + len)) := by
  rw [Qc6]
  intro i
  have hi : i.val < len := by
    have hl : (wordSlice w start (start + len)).length = len := by
      rw [Qb6 w (a := start) (b := start + len) (by omega) hend, Nat.add_sub_cancel_left]
    exact i.isLt.trans_eq hl
  have hp := hlit ⟨start + i.val, by omega⟩
    (show start ≤ start + i.val by omega) (show start + i.val < start + len by omega)
  have htake : (wordSlice w start (start + len)).take i.val = wordSlice w start (start + i.val) := by
    simp only [wordSlice, List.take_take, Nat.add_sub_cancel_left, Nat.min_eq_left hi.le]
  have he := congrArg (Qad h) (wordSlice_split w (show start ≤ start + i.val by omega))
  rw [Qb5] at he
  change ((wordSlice w start (start + len))[i.val]).divisor ∣ _
  rw [htake]
  simpa only [List.get_eq_getElem, wordSlice, List.getElem_take, List.getElem_drop,
    ← he, add_assoc] using hp
theorem QhP {h : ℕ} {x y : ℤ} {w : List SignedStep}
    (start len : ℕ)
    (hy : WordVertex h (x + Qad h (w.take start))
      (wordSlice w start (start + len)) y) : WordVertex h x w y := by
  obtain ⟨a, b, hab, hy⟩ := hy
  refine ⟨w.take start ++ a, b ++ w.drop (start + len), ?_, ?_⟩
  · calc
      w = w.take (start + len) ++ w.drop (start + len) := (List.take_append_drop _ _).symm
      _ = (w.take start ++ wordSlice w start (start + len)) ++ w.drop (start + len) := by
        rw [wordSlice_split w (by omega)]
      _ = (w.take start ++ a) ++ (b ++ w.drop (start + len)) := by
        rw [hab]
        simp only [List.append_assoc]
  · rw [Qb5]
    simpa only [add_assoc] using hy
namespace Qai
variable {α : Type*} [Fintype α] [DecidableEq α]
omit [Fintype α] [DecidableEq α] in
theorem Qhm (w : Qai α) (hn : 0 < w.length)
    (value : α → ℕ) (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h)
    (perfect : Finset (Fin w.length))
    (hlit : ∀ i ∈ perfect, (w.step value i.val).divisor ∣
      x + Qad h ((w.word value).take i.val))
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hchain : ∀ start len, start + len ≤ w.length → len ≤ s →
      (∀ t ∈ Qar (start, len), QaI perfect t = true) →
      (wordSlice (w.word value) start (start + len)).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y) :
    Qcb (fun i : Fin w.length => w.label i.val) hn
      (fun t => (w.coefficient h t : ℝ)) perfect s := by
  intro start len hend hlen hperfect
  have hlabel (t : ℕ) (ht : t < w.length) :
      columnNatLabel (fun i : Fin w.length => w.label i.val) hn t = w.label t := by
    simp only [columnNatLabel, dif_pos ht]
  have hpositive := Qgy (h := h) (x := x) (w := w.word value)
    start len (by simpa using hend) (by
      intro i hlo hhi
      have hit : i.val < w.length := by simpa only [word_length] using i.isLt
      have hp := hperfect i.val (by
        simp only [Qar, List.mem_map, List.mem_range]
        exact ⟨i.val - start, by omega, by omega⟩)
      have him : (⟨i.val, hit⟩ : Fin w.length) ∈ perfect := by
        simpa only [QaI, dif_pos hit, decide_eq_true_eq] using hp
      change ((w.word value)[i.val]).divisor ∣ _
      simpa only [word, List.getElem_ofFn] using hlit ⟨i.val, hit⟩ him)
  have hg := w.QdF value hvalue hprime hother start len hend hlen
    hpositive hh heligible hq hsq hcard (hchain start len hend hlen hperfect) hsupport
    (fun y hy => hsurvive y (QhP start len hy))
  constructor
  · intro i j k hij hjk he
    have hi : i.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using i.isLt
    have hj : j.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using j.isLt
    have hk : k.val < len := by simpa only [blockLabelList, List.length_map, List.length_range] using k.isLt
    have hget (q : Fin (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len).length)
        (hq : q.val < len) :
        (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len).get q =
          w.label (start + q.val) := by
      change (blockLabelList (columnNatLabel (fun i : Fin w.length => w.label i.val) hn) start len)[q.val] = _
      simp only [blockLabelList, List.getElem_map, List.getElem_range]
      exact hlabel _ (by omega)
    rw [hget i hi, hget k hk] at he
    rw [hget j hj, hget i hi]
    exact hg.1 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk he
  · intro a b z ha hab hb hc
    apply hg.2 a b z ha hab hb
    intro t ht
    rw [← hlabel t (by have := (mem_Ico.mp ht).2; omega)]
    exact hc t ht
end Qai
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
abbrev Qb9 (pairs : Finset (ℕ × ℕ)) (s : ℕ) :=
  (m : Fin (s + 1)) × (Fin m.val → StepAlphabet pairs)
def decodeStepWord {pairs : Finset (ℕ × ℕ)} {s : ℕ} (c : Qb9 pairs s) :
    List SignedStep := List.ofFn (fun i => decodeStep (c.2 i))
lemma Qho (pairs : Finset (ℕ × ℕ)) (s : ℕ) (w : List SignedStep)
    (hlen : w.length ≤ s) (hpairs : ∀ a ∈ w, (a.tuple, a.padding) ∈ pairs) :
    ∃ c : Qb9 pairs s, decodeStepWord c = w := by
  let f : Fin w.length → StepAlphabet pairs := fun i =>
    ⟨(w.get i).forward, ⟨((w.get i).tuple, (w.get i).padding), hpairs _ (List.get_mem _ _)⟩⟩
  refine ⟨⟨⟨w.length, by omega⟩, f⟩, ?_⟩
  change List.ofFn (fun i : Fin w.length => decodeStep (f i)) = w
  have he : (fun i : Fin w.length => decodeStep (f i)) = w.get := by
    funext i
    cases hw : w.get i
    simp only [f, decodeStep, hw]
  rw [he, List.ofFn_get]
abbrev Qbo (pairs : Finset (ℕ × ℕ)) (h s : ℕ) :=
  {c : Qb9 pairs s //
    MinimalWord (Qa6 h s (fun d q => (d, q) ∈ pairs)) (decodeStepWord c)}
lemma Qdg (d : ℕ) (hd : Squarefree d) (n : ℤ) :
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
lemma Qgx (h : ℕ) (n : ℤ) (w : List SignedStep)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple)) :
    PositiveWord h n w ↔ ∀ i : Fin w.length,
      ∀ p ∈ ((w.get i).padding * (w.get i).tuple).primeFactors,
        (p : ℤ) ∣ n + Qad h (w.take i.val) := by
  rw [Qc6]
  apply forall_congr'
  intro i
  simpa only [SignedStep.divisor, Nat.cast_mul] using
    Qdg _ (hsq _ (List.get_mem _ _)) (n + Qad h (w.take i.val))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
noncomputable def Qa3 (S : Finset ι) (a : ι → A)
    (F : (ι → A) → ℝ) (x : ι → A) : ℝ :=
  mixedDifference (fun i : S => a i)
    (fun z : S → A => F (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i)
omit [Fintype ι] [Fintype A] [DecidableEq A] in
lemma Qg7 (S : Finset ι) (a : ι → A) (F : (ι → A) → ℝ)
    (hF : ∀ x, |F x| ≤ 1) (x : ι → A) :
    |Qa3 S a F x| ≤ 2 ^ S.card := by
  simpa only [Qa3, Fintype.card_coe] using
    Qdu (fun i : S => a i)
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
noncomputable def QaH (P : Finset ℕ) : ℝ :=
  ∑ p : P, (p.val : ℝ)⁻¹
variable {α : Type*} [Fintype α] [DecidableEq α]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
def QbE (lit unlit : ℕ) : ℕ :=
  unlit + if lit = 0 then 0 else 1
def QbB (lit unlit : ℕ) : ℕ :=
  QbE lit unlit - 1
lemma QfK (lit unlit : ℕ) (hm : 2 ≤ lit + unlit) :
    1 ≤ QbE lit unlit := by
  unfold QbE
  split_ifs <;> omega
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
def Qah (label : τ → ι) (i : ι) : Finset τ :=
  univ.filter (fun t => label t = i)
def litOccurrences (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qah label i).filter (fun t => lit t = true)
def QaW (label : τ → ι) (lit : τ → Bool) (i : ι) : Finset τ :=
  (Qah label i).filter (fun t => lit t = false)
omit [Fintype ι] in
lemma lit_unlit_count (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (litOccurrences label lit i).card + (QaW label lit i).card =
      (Qah label i).card := by
  have he : QaW label lit i =
      (Qah label i).filter (fun t => ¬lit t = true) := by
    ext t
    simp [QaW]
  rw [litOccurrences, he]
  exact card_filter_add_card_filter_not (s := Qah label i) (fun t => lit t = true)
lemma Qht (label : τ → ι) :
    ∑ i, (Qah label i).card = Fintype.card τ := by
  simpa only [Qah, mem_univ, filter_true, card_univ] using
    sum_card_fiberwise_eq_card_filter (univ : Finset τ) (univ : Finset ι) label
def singletonLabels (label : τ → ι) : Finset ι :=
  univ.filter (fun i => (Qah label i).card = 1)
def QaF (label : τ → ι) : Finset ι :=
  univ.filter (fun i => 2 ≤ (Qah label i).card)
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
lemma QfJ (L : Finset τ) (label : τ → ι) (target : τ → A)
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
noncomputable def QhG (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) :
    FiniteLaw (Fin B) where
  weight x := if x.val < p then (p : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    rw [← sum_filter]
    simp [Fin.card_filter_val_lt, min_eq_right hpB, ne_of_gt hp]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qbx (w : List SignedStep) : Finset ℕ :=
  w.toFinset.biUnion (fun a => (a.padding * a.tuple).primeFactors)
lemma QfS (w : List SignedStep) (p : ℕ) :
    p ∈ Qbx w ↔
      ∃ k : Fin w.length, p ∈ ((w.get k).padding * (w.get k).tuple).primeFactors := by
  simp only [Qbx, mem_biUnion, List.mem_toFinset]
  exact List.exists_mem_iff_get
def Qdt {ι : Type*} (p : ι → ℕ) (h : ℕ) (w : List SignedStep)
    (r : ∀ i, ZMod (p i)) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      r i = -((Qad h (w.take k.val) : ℤ) : ZMod (p i))
theorem QgU {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (r : ∀ i, ZMod (p i)) (n : ℤ)
    (hn : ∀ i, (n : ZMod (p i)) = r i)
    (hsq : ∀ a ∈ w, Squarefree (a.padding * a.tuple))
    (hcover : ∀ q ∈ Qbx w, ∃ i, p i = q) :
    Qdt p h w r ↔ PositiveWord h n w := by
  rw [Qgx h n w hsq]
  constructor
  · intro hr k q hq
    have hmem : q ∈ Qbx w :=
      (QfS w q).mpr ⟨k, hq⟩
    obtain ⟨i, rfl⟩ := hcover q hmem
    exact (Qcs (r i) n _ (hn i)).mpr (hr k i hq)
  · intro hn' k i hi
    exact (Qcs (r i) n _ (hn i)).mp (hn' k (p i) hi)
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
  (a.forward, Qaw a.prime ∅, a.row, a.isPadding)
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
lemma Qhs {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :
    (∑ x : ι → P, ∏ i, ((x i).val : ℝ)⁻¹) = QaH P ^ Fintype.card ι := by
  simpa only [prod_const, card_univ, QaH] using
    (Fintype.prod_sum (fun (_ : ι) (p : P) => (p.val : ℝ)⁻¹)).symm
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qaa (J R : ℕ) (P : Fin J → Finset ℕ) :=
  (j : Fin J) → Fin R → P j
noncomputable def Qaj {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : ℝ :=
  ∏ j, ∏ p ∈ univ.image (w j), (p.val : ℝ)⁻¹
lemma QbU {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : 0 ≤ Qaj w := by
  unfold Qaj
  positivity
theorem Qg3 {J R : ℕ} (P : Fin J → Finset ℕ)
    (F : Finset (Qaa J R P)) (template : Qaa J R P)
    (hpattern : ∀ w ∈ F, ∀ j i k, w j i = w j k ↔ template j i = template j k) :
    (∑ w ∈ F, Qaj w) ≤
      ∏ j, QaH (P j) ^ (univ.image (template j)).card := by
  let C (j : Fin J) := univ.image (template j)
  let rep (j : Fin J) (c : C j) : Fin R := Classical.choose (mem_image.mp c.property)
  have hrep (j : Fin J) (c : C j) : template j (rep j c) = c.val :=
    (Classical.choose_spec (mem_image.mp c.property)).2
  let classify (j : Fin J) (i : Fin R) : C j :=
    ⟨template j i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hconstant (w : Qaa J R P) (hw : w ∈ F) (j : Fin J) (i : Fin R) :
      w j i = w j (rep j (classify j i)) :=
    (hpattern w hw j i _).mpr (hrep j (classify j i)).symm
  let encode (w : Qaa J R P) : (j : Fin J) → C j → P j :=
    fun j c => w j (rep j c)
  have hinj : Set.InjOn encode F := by
    intro w hw v hv he
    funext j i
    exact (hconstant w hw j i).trans
      ((congrFun (congrFun he j) (classify j i)).trans (hconstant v hv j i).symm)
  have hweight (w : Qaa J R P) (hw : w ∈ F) :
      Qaj w = ∏ j, ∏ c : C j, ((encode w j c).val : ℝ)⁻¹ := by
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
    _ ≤ ∑ z : (j : Fin J) → C j → P j, ∏ j, ∏ c : C j, ((z j c).val : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro z _ _
      positivity
    _ = ∏ j, ∑ z : C j → P j, ∏ c, ((z c).val : ℝ)⁻¹ := by rw [Fintype.prod_sum]
    _ = _ := by
      apply prod_congr rfl
      intro j _
      simpa only [Fintype.card_coe, C] using Qhs (ι := C j) (P j)
theorem Qen {J R : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (Qaa J R P))
    (decode : Code → Fin J → Fin R → Fin R → Bool) (A : ℝ) (M : ℕ)
    (hA : 1 ≤ A) (hmass : ∀ j, QaH (P j) ≤ A)
    (hlabels : ∀ w ∈ F, (∑ j, (univ.image (w j)).card) ≤ M)
    (hcover : ∀ w ∈ F, ∃ c, ∀ j i k, decode c j i k = decide (w j i = w j k)) :
    (∑ w ∈ F, Qaj w) ≤ (Fintype.card Code : ℝ) * A ^ M := by
  let fiber (c : Code) := F.filter (fun w => ∀ j i k, decode c j i k = decide (w j i = w j k))
  have hsum : (∑ w ∈ F, Qaj w) ≤
      ∑ c, ∑ w ∈ fiber c, Qaj w := by
    calc
      _ ≤ ∑ w ∈ F, ∑ c, if ∀ j i k, decode c j i k = decide (w j i = w j k)
          then Qaj w else 0 := by
        apply sum_le_sum
        intro w hw
        obtain ⟨c, hc⟩ := hcover w hw
        exact le_trans (by simp only [if_pos hc]; exact le_rfl)
          (single_le_sum (s := (univ : Finset Code))
            (f := fun d => if ∀ j i k, decode d j i k = decide (w j i = w j k)
              then Qaj w else 0)
            (fun d _ => ite_nonneg (QbU w) le_rfl) (mem_univ c))
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) : (∑ w ∈ fiber c, Qaj w) ≤ A ^ M := by
    by_cases he : (fiber c).Nonempty
    · obtain ⟨v, hv⟩ := he
      have hp : ∀ w ∈ fiber c, ∀ j i k, w j i = w j k ↔ v j i = v j k := by
        intro w hw j i k
        exact decide_eq_decide.mp (((mem_filter.mp hw).2 j i k).symm.trans
          ((mem_filter.mp hv).2 j i k))
      apply (Qg3 P (fiber c) v hp).trans
      calc
        _ ≤ ∏ j, A ^ (univ.image (v j)).card := by
          apply Finset.prod_le_prod
          · intro j _
            exact pow_nonneg (by unfold QaH; positivity) _
          · intro j _
            exact pow_le_pow_left₀ (by unfold QaH; positivity) (hmass j) _
        _ = A ^ (∑ j, (univ.image (v j)).card) := prod_pow_eq_pow_sum _ _ _
        _ ≤ A ^ M := pow_le_pow_right₀ hA (hlabels v (mem_filter.mp hv).1)
    · simp only [not_nonempty_iff_eq_empty.mp he, sum_empty]
      positivity
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
theorem Qcl {n : ℕ} (perfect : Finset (Fin n)) :
    QaA perfect = perfectᶜ.card := by
  classical
  let entries := (List.finRange n).filter (fun i => !decide (i ∈ perfect))
  have he : Qak perfect =
      (List.finRange n).map (fun i => (i, decide (i ∈ perfect))) := by
    simp [Qak, List.finRange, List.map_ofFn, Function.comp_def]
  have hn : entries.Nodup := (List.nodup_finRange n).filter _
  have hs : entries.toFinset = perfectᶜ := by
    ext i
    simp [entries]
  rw [QaA, he, List.filter_map, List.length_map]
  change entries.length = perfectᶜ.card
  rw [← List.toFinset_card_of_nodup hn, hs]
theorem Qfj {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n) :
    QaA (perfect.erase cut) ≤ QaA perfect + 1 := by
  classical
  rw [Qcl, Qcl]
  have hs : (perfect.erase cut)ᶜ ⊆ insert cut perfectᶜ := by
    intro i hi
    by_cases he : i = cut
    · simp [he]
    · have hp : i ∉ perfect := by
        intro hip
        exact (mem_compl.mp hi) (mem_erase.mpr ⟨he, hip⟩)
      exact mem_insert_of_mem (mem_compl.mpr hp)
  exact (card_le_card hs).trans (card_insert_le _ _)
theorem Qgs {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n)
    (start len : ℕ) (_hend : start + len ≤ n)
    (hperfect : ∀ t ∈ Qar (start, len),
      QaI (perfect.erase cut) t = true) :
    start + len ≤ cut.val ∨ cut.val < start := by
  by_contra h
  have hlo : start ≤ cut.val := by omega
  have hhi : cut.val < start + len := by omega
  have hm : cut.val ∈ Qar (start, len) := by
    simp only [Qar, List.mem_map, List.mem_range]
    exact ⟨cut.val - start, by omega, by omega⟩
  have hp := hperfect cut.val hm
  simp [Qcf] at hp
theorem QfG {α : Type*} {R : α → α → Prop}
    (w : List α) (cut start len : ℕ)
    (hleft : (w.take cut).IsChain R) (hright : (w.drop cut).IsChain R)
    (hside : start + len ≤ cut ∨ cut ≤ start) :
    ((w.drop start).take len).IsChain R := by
  rcases hside with hl | hr
  · have hs := (hleft.drop start).take len
    simpa only [List.drop_take, List.take_take, Nat.min_eq_left (by omega : len ≤ cut - start)] using hs
  · have hs := (hright.drop (start - cut)).take len
    simpa only [List.drop_drop, Nat.add_sub_cancel' hr] using hs
theorem Qhu {n : ℕ} (perfect : Finset (Fin n)) (cut : Fin n)
    (w : List SignedStep)
    (hleft : (w.take cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hright : (w.drop cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (start len : ℕ) (hend : start + len ≤ n)
    (hperfect : ∀ t ∈ Qar (start, len),
      QaI (perfect.erase cut) t = true) :
    (wordSlice w start (start + len)).IsChain (fun a b => a.tuple ≠ b.tuple) := by
  have hs := Qgs perfect cut start len hend hperfect
  have hc := QfG w cut.val start len hleft hright
    (hs.imp_right Nat.le_of_lt)
  simpa only [wordSlice, Nat.add_sub_cancel_left] using hc
theorem QeJ :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ singletons unlit imperfect : ℕ,
      imperfect ≤ singletons + unlit + 1 →
      (singletons : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (unlit : ℝ) ≤ L ^ (1 / 50 : ℝ) →
      (imperfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
  have hp := (tendsto_rpow_atTop (show 0 < (23 / 100 : ℝ) by norm_num)).eventually
    (Filter.eventually_ge_atTop 2)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hp] with L hL hp
  intro S U I hI hS hU
  have hone : 1 ≤ L ^ (1 / 50 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : L ^ (1 / 50 : ℝ) * L ^ (23 / 100 : ℝ) = L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    norm_num
  have hprod := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (by linarith) (1 / 50 : ℝ))
  have hi : (I : ℝ) ≤ (S : ℝ) + U + 1 := by exact_mod_cast hI
  nlinarith
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
noncomputable def columnBudgetCap (N : ℕ) (L : ℝ) : ℕ :=
  min N ⌊66 * L ^ (0.92 : ℝ)⌋₊
noncomputable abbrev QaP (N : ℕ) (L : ℝ) :=
  Qb8 N (columnBudgetCap N L) (columnBudgetCap N L) (columnBudgetCap N L)
noncomputable def Qbr {n N : ℕ} {L : ℝ} (hn : n ≤ N)
    (code : QaP N L) : Fin n → Fin n → Bool :=
  Qbb hn code.2.2.2
theorem QdL {n N S O I : ℕ} {L : ℝ}
    (hn : n ≤ N) (hS : S ≤ N) (hO : O ≤ N) (hI : I ≤ N)
    (hcost : ((2 * S + O + I : ℕ) : ℝ) ≤ 66 * L ^ (0.92 : ℝ))
    (code : Qat N S O I) :
    ∃ full : QaP N L,
      Qbr hn full = Qbb hn code := by
  have htotal : 2 * S + O + I ≤ ⌊66 * L ^ (0.92 : ℝ)⌋₊ := Nat.le_floor hcost
  have hs : S < columnBudgetCap N L + 1 := by
    unfold columnBudgetCap
    omega
  have ho : O < columnBudgetCap N L + 1 := by
    unfold columnBudgetCap
    omega
  have hi : I < columnBudgetCap N L + 1 := by
    unfold columnBudgetCap
    omega
  exact ⟨⟨⟨S, hs⟩, ⟨O, ho⟩, ⟨I, hi⟩, code⟩, rfl⟩
theorem QeD :
    ∀ᶠ L : ℝ in atTop, ∀ k N : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      (Fintype.card (QaP N L) : ℝ) ≤ Real.exp (64 * k) := by
  filter_upwards [QeB 264 (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L h hL
  intro k N hklo hkhi hN hNk
  have hc : columnBudgetCap N L ≤ N := Nat.min_le_left _ _
  have hfloor : (columnBudgetCap N L : ℝ) ≤ 66 * L ^ (0.92 : ℝ) := by
    have hf := Nat.floor_le (show 0 ≤ 66 * L ^ (0.92 : ℝ) by positivity)
    have hm : (columnBudgetCap N L : ℝ) ≤ ⌊66 * L ^ (0.92 : ℝ)⌋₊ := by
      exact_mod_cast (Nat.min_le_right N ⌊66 * L ^ (0.92 : ℝ)⌋₊)
    exact hm.trans hf
  apply h k N _ _ _ hklo hkhi hN hNk hc hc hc
  push_cast
  nlinarith
noncomputable abbrev QaL (J N : ℕ) (L : ℝ) :=
  Fin J → QaP N L
noncomputable instance QhT (J N : ℕ) (L : ℝ) :
    Fintype (QaL J N L) := by
  classical
  letI : Fintype (QaP N L) := inferInstance
  exact Pi.instFintype
noncomputable def Qbq {n J N : ℕ} {L : ℝ} (hn : n ≤ N)
    (code : QaL J N L) : Fin J → Fin n → Fin n → Bool :=
  fun j => Qbr hn (code j)
theorem QdK {n J N : ℕ} {L : ℝ} (hn : n ≤ N)
    (pattern : Fin J → Fin n → Fin n → Bool)
    (h : ∀ j, ∃ code : QaP N L, Qbr hn code = pattern j) :
    ∃ code : QaL J N L, Qbq hn code = pattern := by
  classical
  choose code hc using h
  exact ⟨code, funext hc⟩
theorem QeC :
    ∀ᶠ L : ℝ in atTop, ∀ k J N : ℕ,
      L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L → 1 ≤ N → N ≤ 4 * k →
      (Fintype.card (QaL J N L) : ℝ) ≤ Real.exp (64 * k * J) := by
  filter_upwards [QeD] with L h
  intro k J N hklo hkhi hN hNk
  let : Fintype (QaP N L) := inferInstance
  have hc := h k N hklo hkhi hN hNk
  calc
    _ = (Fintype.card (QaP N L) : ℝ) ^ J := by
      simp only [QaL, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    _ ≤ (Real.exp (64 * k)) ^ J := pow_le_pow_left₀ (by positivity) hc J
    _ = Real.exp (64 * k * J) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
theorem QfL {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (label : Fin n → α) (hn : 0 < n)
    (coefficient : ℕ → ℝ) (perfect : Finset (Fin n)) (s r : ℕ) (hs : 0 < s)
    (L : ℝ) (hL : 1 ≤ L) (hnL : (n : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (QaA perfect : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ S : Finset (EqualLabelPairs (fun i : perfect => label i.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (Qbd (fun i : perfect => label i.val)
        (fun i => formalDeparture (columnNatLabel label hn) coefficient i.val.val)) S))
    (hgeometry : Qcb label hn coefficient perfect s) :
    ∃ code : QaP (2 * n) L,
      Qbr (show n ≤ 2 * n by omega) code =
        fun i j => decide (label i = label j) := by
  obtain ⟨O, B, S, R, hO, hB, hS, hR, hSn, hRn, code, hcode⟩ :=
    QfM label hn coefficient perfect s r hs hno hgeometry
  have hO' : (O : ℝ) ≤ 2 * L ^ (1 / 50 : ℝ) := by
    have : (O : ℝ) < 2 * r := by exact_mod_cast hO
    linarith
  have hbudget := Qee L hL n s (QaA perfect) O B S R
    hnL hsL hI hO' (by omega) hS hR
  obtain ⟨full, hfull⟩ := QdL (by omega : n ≤ 2 * n)
    (by omega : S ≤ 2 * n) (by omega : R ≤ 2 * n)
    ((Qfk perfect).trans (by omega)) hbudget code
  exact ⟨full, hfull.trans hcode⟩
end TPC
end OAI
namespace OAI
namespace TPC.Qai
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem Qf2 (w : Qai α) (hn : 0 < w.length)
    (value : α → ℕ) (hvalue : Function.Injective value) (hprime : ∀ z, (value z).Prime)
    (hother : ∀ z t, t < w.length → ¬value z ∣ w.otherColumns t)
    {h s J r : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h) (hs : 0 < s)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length)
    (hlit : ∀ i ∈ perfect, (w.step value i.val).divisor ∣
      x + Qad h ((w.word value).take i.val))
    (heligible : ∀ a ∈ w.word value, supply a.tuple a.padding)
    (hq : ∀ a ∈ w.word value, 0 < a.padding)
    (hsq : ∀ a ∈ w.word value, Squarefree a.tuple)
    (hcard : ∀ a ∈ w.word value, a.tuple.primeFactors.card = J)
    (hleft : ((w.word value).take cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hright : ((w.word value).drop cut.val).IsChain (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (w.word value) p j →
      ¬p ∣ h ∧ ∀ a ∈ w.word value, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (w.word value) y → ¬ProhibitedSite h s supply y)
    (L : ℝ) (hL : 1 ≤ L) (hnL : (w.length : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (QaA (perfect.erase cut) : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ S : Finset (EqualLabelPairs
        (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
      ¬LinearIndependent ℝ (pairFamily (Qbd
        (fun i : perfect.erase cut => w.label i.val.val)
        (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
          (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)) :
    ∃ code : QaP (2 * w.length) L,
      Qbr (show w.length ≤ 2 * w.length by omega) code =
        fun i j => decide (w.label i.val = w.label j.val) := by
  have hg := w.Qhm hn value hvalue hprime hother hh (perfect.erase cut)
    (fun i hi => hlit i (mem_of_mem_erase hi)) heligible hq hsq hcard
    (fun start len hend _ hp => Qhu perfect cut (w.word value)
      hleft hright start len hend hp) hsupport hsurvive
  exact QfL (fun i : Fin w.length => w.label i.val) hn
    (fun t => (w.coefficient h t : ℝ)) (perfect.erase cut) s r hs L hL hnL hsL hrL hI hno hg
end TPC.Qai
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
noncomputable def QaK {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) : Qai (P j) where
  length := R
  label t := w j (cyclicIndex R hR t)
  forward t := forward (cyclicIndex R hR t)
  padding t := padding (cyclicIndex R hR t)
  otherColumns t := ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val
lemma Qdi {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (i : Fin R) :
    (QaK w hR forward padding j).label i.val = w j i := by
  simp only [QaK, cyclicIndex_val]
lemma Qed {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R) (j : Fin J) :
    (w j i).val * (∏ l ∈ univ.erase j, (w l i).val) = columnTuple w i := by
  exact mul_prod_erase univ (fun l => (w l i).val) (mem_univ j)
lemma Qdj {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) (i : Fin R) :
    (QaK w hR forward padding j).step Subtype.val i.val =
      ⟨forward i, columnTuple w i, padding i⟩ := by
  simp only [Qai.step, QaK, cyclicIndex_val, Qed]
lemma Qhw {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J) :
    (QaK w hR forward padding j).word Subtype.val =
      columnTupleWord w forward padding := by
  unfold Qai.word columnTupleWord
  congr 1
  funext i
  exact Qdj w hR forward padding j i
lemma Qhv {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ) (j : Fin J)
    (hprime : ∀ l, ∀ p ∈ P l, p.Prime) (hdisjoint : ∀ l, l ≠ j → Disjoint (P j) (P l)) :
    ∀ p : P j, ∀ t < R,
      ¬p.val ∣ (QaK w hR forward padding j).otherColumns t := by
  intro p t _ hdiv
  have hp := hprime j p.val p.property
  change p.val ∣ ∏ l ∈ univ.erase j, (w l (cyclicIndex R hR t)).val at hdiv
  have hex := (hp.prime.dvd_finsetProd_iff (S := univ.erase j) (fun l => (w l (cyclicIndex R hR t)).val)).mp hdiv
  obtain ⟨l, hl, hpl⟩ := hex
  have hlne := (mem_erase.mp hl).1
  have hq : (w l (cyclicIndex R hR t)).val = p.val :=
    ((Nat.prime_dvd_prime_iff_eq hp (hprime l _ (w l _).property)).mp hpl).symm
  exact (disjoint_left.mp (hdisjoint l hlne)) p.property (hq ▸ (w l _).property)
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
noncomputable def Qa2 (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) : ℝ := by
  classical
  exact if eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n
    then L * u q / (g n) ^ 2 else 0
lemma Qda (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (q : ℕ) (hL : 0 ≤ L) (hu : 0 ≤ u q) :
    0 ≤ Qa2 Q u eligible g L K extra n q := by
  unfold Qa2
  split_ifs
  · exact div_nonneg (mul_nonneg hL hu) (sq_nonneg _)
  · exact le_rfl
lemma QgX (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℤ → Prop) (n : ℤ) (hL : 0 < L) (hK : 0 ≤ K) :
    ∑ q ∈ Q, Qa2 Q u eligible g L K extra n q ≤ K := by
  classical
  by_cases hk : integerEdgeKeep Q u eligible g L K extra n
  · have heq : (∑ q ∈ Q, Qa2 Q u eligible g L K extra n q) =
        L * paddingDensity Q u eligible g n := by
      simp only [Qa2, paddingDensity]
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
  · simpa [Qa2, hk] using hK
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
lemma QeZ (value : (i : α) → P i → ℕ)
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
lemma Qg8 {J : ℕ} {P : Fin J → Finset ℕ}
    (x : (j : Fin J) → P j)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun j => (x j).val) := by
  intro j l he
  change (x j).val = (x l).val at he
  by_contra hne
  have hj : (x j).val ∈ P l := by rw [he]; exact (x l).property
  exact (disjoint_left.mp (hdisjoint j l (Ne.symm hne))) (x j).property hj
lemma Qec {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (i : Fin R)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (columnTuple w i).primeFactors = univ.image (fun j => (w j i).val) := by
  exact QeZ (fun _ p => p.val)
    (fun j p => hprime j _ p.property) (fun j => w j i)
    (Qg8 (fun j => w j i) hdisjoint)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
abbrev Qca (R T : ℕ) (P Q : Finset ℕ) :=
  (n : Fin (T + 1)) × (c : CrudeWordCode R n.val R) ×
    (c.tupleClasses → P) × ({z : c.usedClasses // z ∉ c.tupleClasses} → Q)
namespace Qca
variable {R T : ℕ} {P Q : Finset ℕ}
noncomputable def weight (e : Qca R T P Q) : ℝ :=
  ∏ z : e.2.1.usedClasses, ((joinCoordinates e.2.1.tupleClasses
    (fun z => (e.2.2.1 z).val) (fun z => (e.2.2.2 z).val) z : ℕ) : ℝ)⁻¹
end Qca
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
structure Qao (h J M : ℕ) where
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
namespace Qao
variable {h J M : ℕ} (F : Qao h J M)
lemma prime (p : ↥(F.P ∪ F.Q)) : p.val.Prime := by
  rcases mem_union.mp p.property with hp | hp
  · exact F.primeP _ hp
  · exact F.primeQ _ hp
lemma Qdp (dq : ℕ × ℕ) (hdq : dq ∈ F.pairs) : Squarefree (dq.2 * dq.1) := by
  apply (Nat.squarefree_mul ?_).mpr
  · exact ⟨F.padding_squarefree _ hdq, F.tuple_squarefree _ hdq⟩
  · apply (Nat.disjoint_primeFactors (F.padding_squarefree _ hdq).ne_zero
      (F.tuple_squarefree _ hdq).ne_zero).mp
    exact F.disjoint.symm.mono (F.padding_pool _ hdq) (F.tuple_pool _ hdq)
lemma support_subset (s : ℕ) (c : Qbo F.pairs h s) :
    Qbx (decodeStepWord c.val) ⊆ F.P ∪ F.Q := by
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
  FiniteLaw.independent (fun p => QhG B p.val (F.prime p).pos (hB _ p.property))
end Qao
open Filter
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QhF
    {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] (label : τ → ι) :
    2 * (univ.image label).card ≤ Fintype.card τ + (singletonLabels label).card := by
  have hlocal (i : ι) :
      2 * (if 0 < (Qah label i).card then 1 else 0) ≤
        (Qah label i).card +
          (if (Qah label i).card = 1 then 1 else 0) := by
    split_ifs <;> omega
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hlocal i)
  rw [← mul_sum, sum_add_distrib, Qht] at hs
  have hused : (∑ i : ι, if 0 < (Qah label i).card then (1 : ℕ) else 0) =
      (univ.image label).card := by
    have hi (i : ι) : 0 < (Qah label i).card ↔ i ∈ univ.image label := by
      rw [card_pos]
      simp [Qah, filter_nonempty_iff, mem_image]
    simp only [hi]
    simp
  have hsingle : (∑ i : ι, if (Qah label i).card = 1 then (1 : ℕ) else 0) =
      (singletonLabels label).card := by simp [singletonLabels, sum_boole]
  rwa [hused, hsingle] at hs
def Qaz {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : ℕ :=
  ∑ j, (singletonLabels (w j)).card
lemma Qeh {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) :
    2 * (∑ j, (univ.image (w j)).card) ≤ J * R + Qaz w := by
  have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin J))) =>
    QhF (w j))
  simpa only [← mul_sum, sum_add_distrib, Fintype.card_fin, sum_const,
    card_univ, smul_eq_mul, Qaz] using hs
lemma Qfd {J k S : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J (2 * k) P) (hs : Qaz w ≤ 2 * S) :
    (∑ j, (univ.image (w j)).card) ≤ J * k + S := by
  have h := Qeh w
  nlinarith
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
end Paths
section Nonbacktracking
variable {D V : Type*} [DecidableEq D]
variable [DecidableEq V]
end Nonbacktracking
end TPC
end OAI
namespace OAI
open scoped BigOperators
namespace TPC
def paddingMass (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) : ℕ → ℕ → ℤ → ℝ
  | 0, _, _ => 1
  | m + 1, i, n => ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q)
theorem paddingMass_le (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hweight : ∀ i n q, q ∈ Q → 0 ≤ weight i n q)
    (hrow : ∀ i n, ∑ q ∈ Q, weight i n q ≤ K)
    (m i : ℕ) (n : ℤ) : paddingMass Q weight next m i n ≤ K ^ m := by
  induction m generalizing i n with
  | zero => simp [paddingMass]
  | succ m ih =>
    calc
      paddingMass Q weight next (m + 1) i n =
          ∑ q ∈ Q, weight i n q * paddingMass Q weight next m (i + 1) (next i n q) := rfl
      _ ≤ ∑ q ∈ Q, weight i n q * K ^ m := by
        apply Finset.sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_left (ih _ _) (hweight i n q hq)
      _ = (∑ q ∈ Q, weight i n q) * K ^ m := by rw [Finset.sum_mul]
      _ ≤ K * K ^ m := mul_le_mul_of_nonneg_right (hrow i n) (pow_nonneg hK _)
      _ = K ^ (m + 1) := by ring
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
noncomputable def Qbh (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) {m:ℕ} : ℕ → ℤ → (Fin m → Q) → ℝ :=
  Nat.rec (motive := fun r => ℕ → ℤ → (Fin r → Q) → ℝ) (fun _ _ _ => 1)
    (fun _ prev i n q => weight i n (q 0).val * prev (i+1) (next i n (q 0).val) (Fin.tail q)) m
theorem Qgb (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (m i : ℕ) (n : ℤ) :
    paddingMass Q weight next m i n = ∑ q : Fin m → Q, Qbh Q weight next i n q := by
  classical
  induction m generalizing i n with
  | zero => simp [paddingMass, Qbh]
  | succ m ih =>
      rw [paddingMass, sum_fin_cons, ← sum_coe_sort Q]
      apply sum_congr rfl
      intro q _
      rw [ih, mul_sum]
      apply sum_congr rfl
      intro tail _
      simp only [Qbh, Fin.cons_zero, Fin.tail_cons]
theorem QgY (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ)
    (extra : ℕ → ℤ → Prop) (next : ℕ → ℤ → ℕ → ℤ)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q)
    (m i : ℕ) (n : ℤ) :
    (∑ q : Fin m → Q, Qbh Q
      (fun i n q => Qa2 Q u (eligible i) g L K (extra i) n q)
      next i n q) ≤ K ^ m := by
  rw [← Qgb]
  apply paddingMass_le Q _ next K hK
  · intro i n q hq
    exact Qda Q u (eligible i) g L K (extra i) n q hL.le (hu q hq)
  · intro i n
    exact QgX Q u (eligible i) g L K (extra i) n hL hK
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma QhJ {I Q : Type*} [DecidableEq I] [Fintype Q]
    (F : Finset (I × Q)) (b : I → ℝ) (weight : I → Q → ℝ) (K : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hw : ∀ i q, 0 ≤ weight i q)
    (hK : ∀ i, (∑ q, weight i q) ≤ K) :
    (∑ a ∈ F, b a.1 * weight a.1 a.2) ≤ K * ∑ i ∈ F.image Prod.fst, b i := by
  rw [← sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem Prod.fst ha)
    (fun a : I × Q => b a.1 * weight a.1 a.2), mul_sum]
  apply sum_le_sum
  intro i _
  let S := F.filter (fun a => a.1 = i)
  have hinj : Set.InjOn (Prod.snd : I × Q → Q) S := by
    intro a ha c hc he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm) he
  calc
    _ = ∑ q ∈ S.image Prod.snd, b i * weight i q := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ ∑ q : Q, b i * weight i q := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro q _ _
      exact mul_nonneg (hb i) (hw i q)
    _ = b i * ∑ q, weight i q := (mul_sum _ _ _).symm
    _ ≤ b i * K := mul_le_mul_of_nonneg_left (hK i) (hb i)
    _ = K * b i := mul_comm _ _
theorem Qem {J R M : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (Qaa J R P × Q))
    (decode : Code → Fin J → Fin R → Fin R → Bool)
    (weight : Qaa J R P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K)
    (hmass : ∀ j, QaH (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hlabels : ∀ a ∈ F, (∑ j, (univ.image (a.1 j)).card) ≤ M)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, Qaj a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ M := by
  let fiber (c : Code) := F.filter (fun a =>
    ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l))
  have hsum : (∑ a ∈ F, Qaj a.1 * weight a.1 a.2) ≤
      ∑ c, ∑ a ∈ fiber c, Qaj a.1 * weight a.1 a.2 := by
    calc
      _ ≤ ∑ a ∈ F, ∑ c, if ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)
          then Qaj a.1 * weight a.1 a.2 else 0 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨c, hc⟩ := hcover a ha
        have hs := single_le_sum (s := (univ : Finset Code))
          (f := fun d => if ∀ j i l, decode d j i l = decide (a.1 j i = a.1 j l)
            then Qaj a.1 * weight a.1 a.2 else 0)
          (fun d _ => ite_nonneg (mul_nonneg (QbU _) (hw _ _)) le_rfl)
          (mem_univ c)
        simpa only [if_pos hc] using hs
      _ = _ := by rw [sum_comm]; simp only [fiber, sum_filter]
  have hfiber (c : Code) :
      (∑ a ∈ fiber c, Qaj a.1 * weight a.1 a.2) ≤ K * A ^ M := by
    apply (QhJ (fiber c) Qaj weight K
      QbU hw hpad).trans
    apply mul_le_mul_of_nonneg_left _ hK
    have hm : ∀ w ∈ (fiber c).image Prod.fst, (∑ j, (univ.image (w j)).card) ≤ M := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact hlabels a (mem_filter.mp ha).1
    have hc : ∀ w ∈ (fiber c).image Prod.fst, ∃ _d : Unit,
        ∀ j i l, decode c j i l = decide (w j i = w j l) := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact ⟨(), (mem_filter.mp ha).2⟩
    simpa only [Fintype.card_unit, Nat.cast_one, one_mul] using
      Qen P ((fiber c).image Prod.fst)
        (fun (_ : Unit) => decode c) A M hA hmass hm hc
  exact hsum.trans (by
    calc
      _ ≤ ∑ _c : Code, K * A ^ M := sum_le_sum (fun c _ => hfiber c)
      _ = _ := by simp [mul_assoc])
theorem Qeo {J k S : ℕ} {Q Code : Type*}
    [Fintype Q] [Fintype Code]
    (P : Fin J → Finset ℕ) (F : Finset (Qaa J (2 * k) P × Q))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (weight : Qaa J (2 * k) P → Q → ℝ) (A K : ℝ)
    (hA : 1 ≤ A) (hK : 0 ≤ K) (hmass : ∀ j, QaH (P j) ≤ A)
    (hw : ∀ w q, 0 ≤ weight w q) (hpad : ∀ w, (∑ q, weight w q) ≤ K)
    (hsingle : ∀ a ∈ F, Qaz a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, Qaj a.1 * weight a.1 a.2) ≤
      (Fintype.card Code : ℝ) * K * A ^ (J * k + S) :=
  Qem P F decode weight A K hA hK hmass hw hpad
    (fun a ha => Qfd a.1 (hsingle a ha)) hcover
end TPC
end OAI
namespace OAI
namespace TPC
open Finset Filter
open scoped Classical
lemma Qgc (Q : Finset ℕ) (weight : ℕ → ℤ → ℕ → ℝ)
    (next : ℕ → ℤ → ℕ → ℤ) (hweight : ∀ i n q, 0 ≤ weight i n q)
    {m : ℕ} (i : ℕ) (n : ℤ) (q : Fin m → Q) :
    0 ≤ Qbh Q weight next i n q := by
  induction m generalizing i n with
  | zero => exact zero_le_one
  | succ m ih =>
      exact mul_nonneg (hweight _ _ _) (ih _ _ (Fin.tail q))
noncomputable def QaV {J k : ℕ} {P : Fin J → Finset ℕ}
    (Q : Finset ℕ) (u : ℕ → ℝ)
    (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ)
    (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
    (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (n : ℤ) (w : Qaa J (2 * k) P) (q : Fin (2 * k) → Q) : ℝ :=
  Qbh Q
    (fun i n q => Qa2 Q u (eligible w i) g L K (extra w i) n q)
    (next w) 0 n q
theorem Qff {J k S : ℕ} {Code : Type*} [Fintype Code]
    (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K A : ℝ)
    (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
    (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ) (n : ℤ)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, QaH (P j) ≤ A)
    (hsingle : ∀ a ∈ F, Qaz a.1 ≤ 2 * S)
    (hcover : ∀ a ∈ F, ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, Qaj a.1 *
      QaV Q u eligible g L K extra next n a.1 a.2) ≤
        (Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S) := by
  apply Qeo P F decode
    (QaV Q u eligible g L K extra next n) A (K ^ (2 * k))
    hA (pow_nonneg hK _) hmass ?_ ?_ hsingle hcover
  · intro w q
    apply Qgc
    intro i n q
    exact Qda Q u (eligible w i) g L K (extra w i) n q hL.le (hu q)
  · intro w
    exact QgY Q u (eligible w) g L K (extra w) (next w)
      hL hK (fun q _ => hu q) (2 * k) 0 n
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qby {ι : Type*} (p : ι → ℕ) (h : ℕ)
    (w : List SignedStep) (attachment : ℤ) (B : ℕ) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin w.length) (i : ι),
    p i ∈ ((w.get k).padding * (w.get k).tuple).primeFactors →
      ((x i).val : ZMod (p i)) =
        -((attachment + Qad h (w.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC.Qao
open Finset
open scoped Classical
variable {h J M : ℕ} (F : Qao h J M)
lemma catalog_pairs (s : ℕ) (c : Qbo F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : (t.tuple, t.padding) ∈ F.pairs :=
  c.property.1.2.2.1 t ht
lemma QdR (s : ℕ) (c : Qbo F.pairs h s)
    (t : SignedStep) (ht : t ∈ decodeStepWord c.val) : Squarefree (t.padding * t.tuple) :=
  F.Qdp _ (F.catalog_pairs s c t ht)
end TPC.Qao
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QhK {ι A W : Type*} [Fintype W]
    (I : W → (ι → A) → Bool) (x : ι → A) : |QbN I x| ≤ 1 := by
  unfold QbN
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
lemma QdC {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (w : List SignedStep) (a n : ℤ) (x : ι → Fin B)
    (hn : ∀ i, (n : ZMod (p i)) = ((x i).val : ZMod (p i)))
    (hsq : ∀ t ∈ w, Squarefree (t.padding * t.tuple))
    (hcover : ∀ q ∈ Qbx w, ∃ i, p i = q) :
    Qby p h w a B x ↔ PositiveWord h (n + a) w := by
  let r (i : ι) : ZMod (p i) := ((x i).val : ZMod (p i)) + (a : ZMod (p i))
  have hr : ∀ i, ((n + a : ℤ) : ZMod (p i)) = r i := by
    intro i
    simp only [Int.cast_add, hn, r]
  rw [← QgU p h w r (n + a) hr hsq hcover]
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
noncomputable def Qba {h J M : ℕ}
    (F : Qao h J M) (s B D : ℕ) (main : List SignedStep)
    (x : ↥(F.P ∪ F.Q) → Fin B) : ℝ :=
  QbN
    (fun a : Fin (D + 1) × Qbo F.pairs h s => fun z => decide
      (Qby (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (Qad h (main.take (min a.1.val main.length))) B z)) x
theorem QdB {h J M : ℕ}
    (F : Qao h J M) (s B D : ℕ) (main : List SignedStep)
    (hD : main.length ≤ D) (x : ↥(F.P ∪ F.Q) → Fin B) (n : ℤ)
    (hn : ∀ p : ↥(F.P ∪ F.Q), (n : ZMod p.val) = ((x p).val : ZMod p.val)) :
    Qba F s B D main x ≠ 0 ↔
      ∀ v ≤ main.length, ¬ProhibitedSite h s (fun d q => (d, q) ∈ F.pairs)
        (n + Qad h (main.take v)) := by
  have htest (a : Fin (D + 1) × Qbo F.pairs h s) :
      Qby (fun p : ↥(F.P ∪ F.Q) => p.val) h
        (decodeStepWord a.2.val) (Qad h (main.take (min a.1.val main.length))) B x ↔
      PositiveWord h (n + Qad h (main.take (min a.1.val main.length)))
        (decodeStepWord a.2.val) := by
    apply QdC _ h B _ _ n x hn
    · exact F.QdR s a.2
    · intro q hq
      exact ⟨⟨q, F.support_subset s a.2 hq⟩, rfl⟩
  have hne : Qba F s B D main x ≠ 0 ↔
      ∀ a : Fin (D + 1) × Qbo F.pairs h s,
        ¬PositiveWord h (n + Qad h (main.take (min a.1.val main.length)))
          (decodeStepWord a.2.val) := by
    unfold Qba QbN
    rw [prod_ne_zero_iff]
    constructor
    · intro hx a ha
      have hz := hx a (mem_univ a)
      have ht := (htest a).mpr ha
      simp [ht] at hz
    · intro hx a _
      have ht : ¬Qby (fun p : ↥(F.P ∪ F.Q) => p.val) h
          (decodeStepWord a.2.val)
          (Qad h (main.take (min a.1.val main.length))) B x :=
        fun hp => hx a ((htest a).mp hp)
      simp [ht]
  rw [hne]
  constructor
  · intro ha v hv ⟨w, hw, hm⟩
    obtain ⟨c, hc⟩ := Qho F.pairs s w hm.1.2.1 hm.1.2.2.1
    have hcm : MinimalWord (Qa6 h s (fun d q => (d, q) ∈ F.pairs))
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
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma Qct (label : τ → ι) :
    (univ.filter (fun t : τ => label t ∈ singletonLabels label)).card =
      (singletonLabels label).card := by
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset τ) (singletonLabels label) label
  have hs : (∑ i ∈ singletonLabels label, (Qah label i).card) =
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
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
lemma QgB (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ S, θ (label t)) = ∏ i, θ i ^ (S.filter (fun t => label t = i)).card := by
  rw [← prod_fiberwise' S label θ]
  simp only [prod_const]
omit [Fintype ι] in
lemma QfQ (S : Finset τ) (label : τ → ι) (i : ι) :
    i ∈ S.image label ↔ 0 < (S.filter (fun t => label t = i)).card := by
  rw [card_pos, filter_nonempty_iff]
  exact mem_image
lemma QcX (S : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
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
  have hi := QfQ S label i
  by_cases hc : (S.filter (fun t => label t = i)).card = 0
  · have hn : i ∉ S.image label := by simpa [hc] using hi
    simp [hc, hn]
  · have hm : i ∈ S.image label := hi.mpr (Nat.pos_of_ne_zero hc)
    simp [hc, hm]
lemma Qet (L U : Finset τ) (label : τ → ι) (θ : ι → ℝ) :
    (∏ t ∈ U, θ (label t)) * (∏ i ∈ L.image label, θ i) =
      ∏ i, θ i ^ QbE
        (L.filter (fun t => label t = i)).card (U.filter (fun t => label t = i)).card := by
  rw [QgB, QcX, ← prod_mul_distrib]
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
def Qbe (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ QaF label ∧ lit t = true)
def Qbf (label : τ → ι) (lit : τ → Bool) : Finset τ :=
  univ.filter (fun t => label t ∈ QaF label ∧ lit t = false)
lemma QfV (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (Qbe label lit).filter (fun t => label t = i) =
      if i ∈ QaF label then litOccurrences label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ QaF label <;>
    simp [Qbe, litOccurrences, Qah, ht, hi]
lemma QfW (label : τ → ι) (lit : τ → Bool) (i : ι) :
    (Qbf label lit).filter (fun t => label t = i) =
      if i ∈ QaF label then QaW label lit i else ∅ := by
  classical
  ext t
  by_cases ht : label t = i <;> by_cases hi : i ∈ QaF label <;>
    simp [Qbf, QaW, Qah, ht, hi]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
noncomputable def Qbc (p : ι → ℕ) (S : Finset ι)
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
  univ.filter (fun t => label t ∈ QaF label)
lemma Qdf (label : τ → ι) (i : singletonLabels label) :
    ∃ t, label t = i.val := by
  have hc := (mem_filter.mp i.property).2
  have hn : (Qah label i.val).Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := hn
  exact ⟨t, (mem_filter.mp ht).2⟩
noncomputable def Qde (label : τ → ι) (i : singletonLabels label) : τ :=
  Classical.choose (Qdf label i)
noncomputable def singletonTarget (label : τ → ι) (target : τ → A) (base : ι → A) : ι → A :=
  fun i => if hi : i ∈ singletonLabels label
    then target (Qde label ⟨i, hi⟩) else base i
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qg9 {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S : Finset ι) (a x : ι → A) (G : (ι → A) → ℝ)
    (hG : Qa3 S a G x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ S → y i = x i) ∧ G y ≠ 0 := by
  obtain ⟨T, hT⟩ := QeP (fun i : S => a i)
    (fun z : S → A => G (joinCoordinates S z (fun i : {i // i ∉ S} => x i)))
    (fun i : S => x i) hG
  refine ⟨joinCoordinates S (QaE T (fun i : S => a i) (fun i : S => x i))
    (fun i : {i // i ∉ S} => x i), ?_, hT⟩
  intro i hi
  simp only [joinCoordinates, hi, dite_false]
theorem Qha {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (S T M : Finset ι) (hS : S ⊆ M) (hT : T ⊆ M)
    (a b x : ι → A) (G weight : (ι → A) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ M → y i = z i) → weight y = weight z)
    (hG : Qa3 S a (fun y => G (QaE T b y)) x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ M → y i = x i) ∧
      (∀ i ∈ T, y i = b i) ∧ weight y = weight x ∧ G y ≠ 0 := by
  obtain ⟨z, hz, hGz⟩ := Qg9 S a x
    (fun y => G (QaE T b y)) hG
  have he : ∀ i, i ∉ M → QaE T b z i = x i := by
    intro i hi
    have hiT : i ∉ T := fun hit => hi (hT hit)
    have hiS : i ∉ S := fun his => hi (hS his)
    simpa only [QcO, hiT, ite_false] using hz i hiS
  exact ⟨QaE T b z, he, (fun i hi => by simp only [QcO, hi, ite_true]),
    hweight _ _ he, hGz⟩
theorem QdS {ι τ A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype A] [DecidableEq A]
    (label : τ → ι) (target : τ → A) (base x : ι → A) (U : Finset τ)
    (G weight : (ι → A) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ univ.image label → y i = z i) → weight y = weight z)
    (hL : LitConsistent (Qae label \ U) label target)
    (hG : Qa3 (singletonLabels label) (singletonTarget label target base)
      (fun y => G (QaE ((Qae label \ U).image label)
        (litForcedTarget (Qae label \ U) label target base) y)) x ≠ 0) :
    ∃ y : ι → A, (∀ i, i ∉ univ.image label → y i = x i) ∧
      (∀ t ∈ Qae label \ U, y (label t) = target t) ∧
      weight y = weight x ∧ G y ≠ 0 := by
  have hS : singletonLabels label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, ht⟩ := Qdf label ⟨i, hi⟩
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  have hT : (Qae label \ U).image label ⊆ univ.image label := by
    intro i hi
    obtain ⟨t, _, ht⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨t, mem_univ _, ht⟩
  obtain ⟨y, hy, hylit, hyw, hyG⟩ := Qha (singletonLabels label)
    ((Qae label \ U).image label) (univ.image label) hS hT
    (singletonTarget label target base) (litForcedTarget (Qae label \ U) label target base)
    x G weight hweight hG
  refine ⟨y, hy, ?_, hyw, hyG⟩
  intro t ht
  rw [hylit _ (mem_image.mpr ⟨t, ht, rfl⟩), QfJ _ _ _ _ hL t ht]
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
lemma QcN (S : Finset ι) (θ : ι → ℝ) (e : ι → ℕ) :
    (∏ i ∈ S, θ i ^ e i) = ∏ i, θ i ^ (if i ∈ S then e i else 0) := by
  calc
    _ = ∏ i, if i ∈ S then θ i ^ e i else 1 := by
      rw [← prod_filter]
      simp
    _ = _ := by
      apply prod_congr rfl
      intro i _
      split_ifs <;> simp
theorem Qf4 (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) :
    (∏ t ∈ Qbf label lit, (p (label t))⁻¹) *
      (∏ i ∈ (Qbe label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) =
        (∏ i ∈ univ.image label, (p i)⁻¹) *
          ∏ i ∈ QaF label, (p i)⁻¹ ^
            QbB (litOccurrences label lit i).card
              (QaW label lit i).card := by
  rw [Qet (Qbe label lit)
    (Qbf label lit) label (fun i => (p i)⁻¹)]
  have hs : (∏ i ∈ singletonLabels label, (p i)⁻¹) =
      ∏ i, (p i)⁻¹ ^ (if i ∈ singletonLabels label then 1 else 0) := by
    simpa only [pow_one] using
      QcN (singletonLabels label) (fun i => (p i)⁻¹) (fun _ => 1)
  rw [hs, QcX univ label (fun i => (p i)⁻¹),
    QcN (QaF label) (fun i => (p i)⁻¹)
      (fun i => QbB (litOccurrences label lit i).card
        (QaW label lit i).card), ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_add]
  congr 1
  rw [QfV, QfW]
  by_cases hn : i ∈ QaF label
  · have hc := (mem_filter.mp hn).2
    have hm := lit_unlit_count label lit i
    have hp := QfK (litOccurrences label lit i).card
      (QaW label lit i).card (by omega)
    have hns : i ∉ singletonLabels label := by
      simp only [singletonLabels, mem_filter, mem_univ, true_and]
      omega
    simp only [if_pos hn, if_neg hns, add_zero,
      QbB]
    have hz : (univ.filter (fun t => label t = i)).card ≠ 0 := by
      change (Qah label i).card ≠ 0
      omega
    simp only [if_neg hz]
    omega
  · have hc : (Qah label i).card < 2 := by
      simpa only [QaF, mem_filter, mem_univ, true_and, not_le] using hn
    simp only [if_neg hn, card_empty, QbE, ↓reduceIte,
      add_zero, zero_add]
    by_cases hzero : (Qah label i).card = 0
    · have hns : i ∉ singletonLabels label := by
        simp [singletonLabels, hzero]
      simp only [if_neg hns]
      change 0 = if (Qah label i).card = 0 then 0 else 1
      rw [if_pos hzero]
    · have hone : (Qah label i).card = 1 := by omega
      have hss : i ∈ singletonLabels label := by simp [singletonLabels, hone]
      simp only [if_pos hss]
      change 1 = if (Qah label i).card = 0 then 0 else 1
      rw [if_neg hzero]
theorem Qf3 (label : τ → ι) (lit : τ → Bool)
    (p : ι → ℝ) (H : ℝ) (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    (∏ t ∈ Qbf label lit, (p (label t))⁻¹) *
      (∏ i ∈ (Qbe label lit).image label, (p i)⁻¹) *
      (∏ i ∈ singletonLabels label, (p i)⁻¹) ≤
        (∏ i ∈ univ.image label, (p i)⁻¹) * H⁻¹ ^
          (∑ i ∈ QaF label,
            QbB (litOccurrences label lit i).card
              (QaW label lit i).card) := by
  rw [Qf4, ← prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left
  · apply Finset.prod_le_prod
    · intro i _
      exact pow_nonneg (inv_nonneg.mpr (hH.trans_le (hp i)).le) _
    · intro i _
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hH.trans_le (hp i)).le)
        (inv_anti₀ hH (hp i)) _
  · exact prod_nonneg (fun i _ => inv_nonneg.mpr (hH.trans_le (hp i)).le)
noncomputable def designationLit (U : Finset τ) (t : τ) : Bool := decide (t ∉ U)
lemma Qev (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ Qae label) :
    Qbf label (designationLit U) = U := by
  ext t
  simp only [Qbf, mem_filter, mem_univ, true_and, designationLit,
    decide_eq_false_iff_not, not_not]
  constructor
  · exact And.right
  · intro ht
    exact ⟨(mem_filter.mp (hU ht)).2, ht⟩
lemma Qeu (label : τ → ι) (U : Finset τ) :
    Qbe label (designationLit U) = Qae label \ U := by
  ext t
  simp [Qbe, Qae, designationLit, and_comm]
theorem Qfc (label : τ → ι) (U : Finset τ)
    (hU : U ⊆ Qae label) (p : ι → ℕ) (H : ℝ)
    (hH : 0 < H) (hp : ∀ i, H ≤ p i) :
    Qbc p (singletonLabels label) (Qae label \ U) U label ≤
      (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) * H⁻¹ ^
        (∑ i ∈ QaF label,
          QbB (litOccurrences label (designationLit U) i).card
            (QaW label (designationLit U) i).card) := by
  simpa only [Qev label U hU, Qeu, Qbc]
    using Qf3 label (designationLit U)
      (fun i => (p i : ℝ)) H hH hp
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def forcedResidue (B p : ℕ) (hp : 0 < p) (hpB : p ≤ B) (offset : ℤ) : Fin B :=
  letI : NeZero p := ⟨hp.ne'⟩
  ⟨(- (offset : ZMod p)).val, (ZMod.val_lt _).trans_le hpB⟩
abbrev Qdr {J : ℕ} (P : Fin J → Finset ℕ) := Σ j, P j
def tupleSlotLabel {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (t : Fin R × Fin J) : Qdr P :=
  ⟨t.2, w t.2 t.1⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qhy {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (j : Fin J) (p : P j) :
    (Qah (tupleSlotLabel w) ⟨j, p⟩).card = (Qah (w j) p).card := by
  have he : Qah (tupleSlotLabel w) ⟨j, p⟩ =
      (Qah (w j) p).image (fun i => (i, j)) := by
    ext t
    rcases t with ⟨i, l⟩
    by_cases hl : l = j
    · subst l
      simp [Qah, tupleSlotLabel]
    · have hn : tupleSlotLabel w (i, l) ≠ ⟨j, p⟩ := by
        intro h
        exact hl (congrArg Sigma.fst h)
      simp [Qah, hn, Ne.symm hl]
  rw [he, card_image_of_injective]
  exact fun a b h => congrArg Prod.fst h
lemma Qdl {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) :
    (singletonLabels (tupleSlotLabel w)).card = Qaz w := by
  simp only [singletonLabels, card_filter, Fintype.sum_sigma,
    Qhy, Qaz]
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
  have hp : 0 < (Qah label (label (i, j))).card :=
    card_pos.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · simp only [singletonLabels, QaF, mem_filter, mem_univ, true_and] at hs ⊢
    omega
  · exact fun hu => hnot (mem_union_right _ hu)
theorem Qgr {ι : Type*} [Fintype ι] [DecidableEq ι] {R J : ℕ}
    (label : Fin R × Fin J → ι) (U : Finset (Fin R × Fin J)) (cut : Fin R) :
    QaA ((perfectRows label U).erase cut) ≤
      (singletonLabels label).card + U.card + 1 := by
  apply (Qfj _ _).trans
  apply Nat.add_le_add_right
  rw [Qcl, perfectRows, compl_compl]
  exact (card_image_le.trans (card_union_le _ _)).trans_eq
    (congrArg (· + U.card) (Qct label))
theorem QhE {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (U : Finset (Fin R × Fin J)) (cut : Fin R) :
    QaA ((perfectRows (tupleSlotLabel w) U).erase cut) ≤
      Qaz w + U.card + 1 := by
  simpa only [Qdl] using
    Qgr (tupleSlotLabel w) U cut
theorem QeM :
    ∀ᶠ L : ℝ in Filter.atTop, ∀ (J R : ℕ) (P : Fin J → Finset ℕ)
      (w : Qaa J R P) (U : Finset (Fin R × Fin J)) (cut : Fin R),
      (Qaz w : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      (U.card : ℝ) ≤ L ^ (1 / 50 : ℝ) →
      (QaA ((perfectRows (tupleSlotLabel w) U).erase cut) : ℝ) ≤
        2 * L ^ (1 / 4 : ℝ) := by
  filter_upwards [QeJ] with L hL
  intro J R P w U cut hS hU
  exact hL _ _ _ (QhE w U cut) hS hU
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
def Qbn {ι : Type*} (p : ι → ℕ) (h B : ℕ)
    (main : List SignedStep) (x : ι → Fin B) : Prop :=
  ∀ (k : Fin main.length) (i : ι), p i ∈ (main.get k).padding.primeFactors →
    ((x i).val : ZMod (p i)) = -((Qad h (main.take k.val) : ℤ) : ZMod (p i))
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qfi {h J M B s D m : ℕ}
    (data : Qao h J M) (step : Fin m → SignedStep)
    (hstep : ∀ i, ((step i).tuple, (step i).padding) ∈ data.pairs)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (hmD : m ≤ D)
    (label : Fin m × Fin J → ↥(data.P ∪ data.Q))
    (hlabels : ∀ i (p : ↥(data.P ∪ data.Q)), p.val ∈ (step i).tuple.primeFactors →
      ∃ j, label (i, j) = p)
    (U : Finset (Fin m × Fin J)) (base x : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ univ.image label → y i = z i) → weight y = weight z)
    (hpadding : ∀ y, weight y ≠ 0 → Qbn
      (fun p : ↥(data.P ∪ data.Q) => p.val) h B (List.ofFn step) y)
    (hx : weight x ≠ 0)
    (hL : LitConsistent (Qae label \ U) label
      (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
        (Qad h ((List.ofFn step).take t.1.val))))
    (hnz : Qa3 (singletonLabels label)
      (singletonTarget label
        (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
          (Qad h ((List.ofFn step).take t.1.val))) base)
      (fun z => Qba data s B D (List.ofFn step)
        (QaE ((Qae label \ U).image label)
          (litForcedTarget (Qae label \ U) label
            (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
              (Qad h ((List.ofFn step).take t.1.val))) base) z)) x ≠ 0) :
    ∃ n : ℤ,
      (∀ i ∈ perfectRows label U, (step i).divisor ∣
        n + Qad h ((List.ofFn step).take i.val)) ∧
      (∀ v ≤ m, ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
        (n + Qad h ((List.ofFn step).take v))) := by
  let main := List.ofFn step
  let target (t : Fin m × Fin J) := forcedResidue B (label t).val (data.prime _).pos
    (hB _ (label t).property) (Qad h (main.take t.1.val))
  obtain ⟨y, _hy, hylit, hyw, hyG⟩ := QdS label target base x U
    (Qba data s B D main) weight hweight hL hnz
  have hypad := hpadding y (fun hzero => hx (hyw.symm.trans hzero))
  let (p : ↥(data.P ∪ data.Q)) : NeZero p.val := ⟨(data.prime p).ne_zero⟩
  have hcop : Pairwise (fun p q : ↥(data.P ∪ data.Q) => p.val.Coprime q.val) := by
    intro p q hpq
    exact (Nat.coprime_primes (data.prime p) (data.prime q)).mpr
      (fun he => hpq (Subtype.ext he))
  obtain ⟨n, hn⟩ := QeN (fun p : ↥(data.P ∪ data.Q) => p.val)
    hcop (fun p => ((y p).val : ZMod p.val))
  refine ⟨n, ?_, ?_⟩
  · intro i hi
    have hsquare := data.Qdp _ (hstep i)
    have htests : ∀ q ∈ ((step i).padding * (step i).tuple).primeFactors,
        (q : ℤ) ∣ n + Qad h (main.take i.val) := by
      intro q hq
      have hq' := hq
      rw [Nat.primeFactors_mul (data.padding_squarefree _ (hstep i)).ne_zero
        (data.tuple_squarefree _ (hstep i)).ne_zero, mem_union] at hq'
      have hqpool : q ∈ data.P ∪ data.Q := by
        rcases hq' with hpad | htup
        · exact mem_union_right _ (data.padding_pool _ (hstep i) hpad)
        · exact mem_union_left _ (data.tuple_pool _ (hstep i) htup)
      let c : ↥(data.P ∪ data.Q) := ⟨q, hqpool⟩
      apply (Qcs (((y c).val : ZMod c.val)) n
        (Qad h (main.take i.val)) (hn c)).mpr
      rcases hq' with hpad | htup
      · have hk : i.val < main.length := by simpa only [main, List.length_ofFn] using i.isLt
        have ht := hypad (⟨i.val, hk⟩ : Fin main.length) c
        have he : main.get ⟨i.val, hk⟩ = step i := by simp [main, List.get_eq_getElem]
        have hpad' : c.val ∈ (main.get ⟨i.val, hk⟩).padding.primeFactors := by
          simpa only [he] using hpad
        exact ht hpad'
      · obtain ⟨j, hj⟩ := hlabels i c htup
        have hyl := hylit (i, j) (perfectRows_lit label U i hi j)
        rw [hj] at hyl
        rw [hyl]
        dsimp [target]
        rw [hj]
        exact ZMod.natCast_zmod_val
          (-(Qad h (main.take i.val) : ZMod c.val))
    have hd := (Qdg ((step i).padding * (step i).tuple) hsquare
      (n + Qad h (main.take i.val))).mpr htests
    simpa only [SignedStep.divisor, Nat.cast_mul] using hd
  · have hmainD : main.length ≤ D := by simpa only [main, List.length_ofFn] using hmD
    have havoid := (QdB data s B D main hmainD y n hn).mp hyG
    simpa only [main, List.length_ofFn] using havoid
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def ColumnLowRank {α : Type*} [Fintype α] [DecidableEq α]
    (w : Qai α) (hn : 0 < w.length) (h : ℕ)
    (perfect : Finset (Fin w.length)) (cut : Fin w.length) (r : ℕ) : Prop :=
  ∀ S : Finset (EqualLabelPairs (fun i : perfect.erase cut => w.label i.val.val)), S.card = r →
    ¬LinearIndependent ℝ (pairFamily (Qbd
      (fun i : perfect.erase cut => w.label i.val.val)
      (fun i => formalDeparture (columnNatLabel (fun i : Fin w.length => w.label i.val) hn)
        (fun t => (w.coefficient h t : ℝ)) i.val.val)) S)
theorem Qhz {J R : ℕ} (P : Fin J → Finset ℕ)
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    {h s r : ℕ} {supply : ℕ → ℕ → Prop} {x : ℤ} (hh : 0 < h) (hs : 0 < s)
    (perfect : Finset (Fin R)) (cut : Fin R)
    (hlit : ∀ i ∈ perfect, ((padding i : ℤ) * columnTuple w i) ∣
      x + Qad h ((columnTupleWord w forward padding).take i.val))
    (heligible : ∀ a ∈ columnTupleWord w forward padding, supply a.tuple a.padding)
    (hq : ∀ a ∈ columnTupleWord w forward padding, 0 < a.padding)
    (hsq : ∀ a ∈ columnTupleWord w forward padding, Squarefree a.tuple)
    (hcard : ∀ a ∈ columnTupleWord w forward padding, a.tuple.primeFactors.card = J)
    (hleft : ((columnTupleWord w forward padding).take cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hright : ((columnTupleWord w forward padding).drop cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hsupport : ∀ p j, TuplePrimeAt (columnTupleWord w forward padding) p j →
      ¬p ∣ h ∧ ∀ a ∈ columnTupleWord w forward padding, ¬p ∣ a.padding)
    (hsurvive : ∀ y, WordVertex h x (columnTupleWord w forward padding) y →
      ¬ProhibitedSite h s supply y)
    (L : ℝ) (hL : 1 ≤ L) (hRL : (R : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (QaA (perfect.erase cut) : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ j, ColumnLowRank (QaK w hR forward padding j) hR h perfect cut r) :
    ∃ code : QaL J (2 * R) L,
      ∀ j i l, Qbq (show R ≤ 2 * R by omega) code j i l =
        decide (w j i = w j l) := by
  have hcol : ∀ j, ∃ code : QaP (2 * R) L,
      Qbr (show R ≤ 2 * R by omega) code =
        fun i l => decide (w j i = w j l) := by
    intro j
    let c := QaK w hR forward padding j
    have he : c.word Subtype.val = columnTupleWord w forward padding :=
      Qhw w hR forward padding j
    have hv : Function.Injective (Subtype.val : P j → ℕ) := Subtype.val_injective
    have hp : ∀ p : P j, p.val.Prime := fun p => hprime j _ p.property
    have ho := Qhv w hR forward padding j hprime (hdisjoint j)
    have ht : ∀ i ∈ perfect, (c.step Subtype.val i.val).divisor ∣
        x + Qad h ((c.word Subtype.val).take i.val) := by
      intro i hi
      rw [he, Qdj]
      exact hlit i hi
    obtain ⟨code, hc⟩ := c.Qf2 hR Subtype.val hv hp ho hh hs
      perfect cut ht (by simpa only [he] using heligible)
      (by simpa only [he] using hq) (by simpa only [he] using hsq)
      (by simpa only [he] using hcard) (by simpa only [he] using hleft)
      (by simpa only [he] using hright) (by simpa only [he] using hsupport)
      (by simpa only [he] using hsurvive) L hL hRL hsL hrL hI (hno j)
    refine ⟨code, hc.trans ?_⟩
    funext i l
    exact congrArg₂ (fun a b : P j => decide (a = b))
      (Qdi w hR forward padding j i)
      (Qdi w hR forward padding j l)
  obtain ⟨code, hc⟩ := QdK (show R ≤ 2 * R by omega)
    (fun j i l => decide (w j i = w j l)) hcol
  exact ⟨code, fun j i l => congrFun (congrFun (congrFun hc j) i) l⟩
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qao.supplied_word_support {h J M : ℕ}
    (data : Qao h J M) (word : List SignedStep)
    (hpairs : ∀ a ∈ word, (a.tuple, a.padding) ∈ data.pairs)
    (p v : ℕ) (hp : TuplePrimeAt word p v) :
    ¬p ∣ h ∧ ∀ a ∈ word, ¬p ∣ a.padding := by
  obtain ⟨hpprime, t, ht, hpt⟩ := hp
  have htword := List.mem_of_getElem? ht
  have htpair := hpairs t htword
  have hpP : p ∈ data.P := data.tuple_pool _ htpair
    (hpprime.mem_primeFactors hpt (data.tuple_squarefree _ htpair).ne_zero)
  refine ⟨data.excluded p hpP, ?_⟩
  intro a ha hpa
  have hapair := hpairs a ha
  have hpQ : p ∈ data.Q := data.padding_pool _ hapair
    (hpprime.mem_primeFactors hpa (data.padding_squarefree _ hapair).ne_zero)
  exact disjoint_left.mp data.disjoint hpP hpQ
theorem Qfh {h J M B s D R r : ℕ}
    (data : Qao h J M) (P : Fin J → Finset ℕ)
    (w : Qaa J R P) (hR : 0 < R)
    (forward : Fin R → Bool) (padding : Fin R → ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hpairs : ∀ i, (columnTuple w i, padding i) ∈ data.pairs)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (hRD : R ≤ D)
    (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ i j, (label (i, j)).val = (w j i).val)
    (U : Finset (Fin R × Fin J)) (base x : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hweight : ∀ y z, (∀ i, i ∉ univ.image label → y i = z i) → weight y = weight z)
    (hpadding : ∀ y, weight y ≠ 0 → Qbn
      (fun p : ↥(data.P ∪ data.Q) => p.val) h B (columnTupleWord w forward padding) y)
    (hx : weight x ≠ 0)
    (hL : LitConsistent (Qae label \ U) label
      (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
        (Qad h ((columnTupleWord w forward padding).take t.1.val))))
    (hnz : Qa3 (singletonLabels label)
      (singletonTarget label
        (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
          (Qad h ((columnTupleWord w forward padding).take t.1.val))) base)
      (fun z => Qba data s B D (columnTupleWord w forward padding)
        (QaE ((Qae label \ U).image label)
          (litForcedTarget (Qae label \ U) label
            (fun t => forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
              (Qad h ((columnTupleWord w forward padding).take t.1.val))) base) z)) x ≠ 0)
    (hh : 0 < h) (hs : 0 < s) (cut : Fin R)
    (hleft : ((columnTupleWord w forward padding).take cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hright : ((columnTupleWord w forward padding).drop cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (L : ℝ) (hLone : 1 ≤ L) (hRL : (R : ℝ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : (QaA ((perfectRows label U).erase cut) : ℝ) ≤
      2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ j, ColumnLowRank (QaK w hR forward padding j)
      hR h (perfectRows label U) cut r) :
    ∃ code : QaL J (2 * R) L,
      ∀ j i l, Qbq (show R ≤ 2 * R by omega) code j i l =
        decide (w j i = w j l) := by
  let step : Fin R → SignedStep := fun i => ⟨forward i, columnTuple w i, padding i⟩
  have hlabels : ∀ i (p : ↥(data.P ∪ data.Q)), p.val ∈ (step i).tuple.primeFactors →
      ∃ j, label (i, j) = p := by
    intro i p hp
    change p.val ∈ (columnTuple w i).primeFactors at hp
    rw [Qec w i hprime hdisjoint] at hp
    obtain ⟨j, _, hj⟩ := mem_image.mp hp
    exact ⟨j, Subtype.ext ((hlabel i j).trans hj)⟩
  obtain ⟨n, hn, havoid⟩ := Qfi data step hpairs hB hRD label
    hlabels U base x weight hweight hpadding hx hL hnz
  have hpairword : ∀ a ∈ columnTupleWord w forward padding,
      (a.tuple, a.padding) ∈ data.pairs := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hpairs i
  apply Qhz P w hR forward padding hprime hdisjoint
    (supply := fun d q => (d, q) ∈ data.pairs) (x := n) hh hs
    (perfectRows label U) cut ?_ hpairword ?_ ?_ ?_ hleft hright
    (data.supplied_word_support _ hpairword) ?_ L hLone hRL hsL hrL hI hno
  · intro i hi
    simpa only [step, SignedStep.divisor, columnTupleWord] using hn i hi
  · intro a ha
    exact Nat.pos_of_ne_zero (data.padding_squarefree _ (hpairword a ha)).ne_zero
  · intro a ha
    exact data.tuple_squarefree _ (hpairword a ha)
  · intro a ha
    exact data.tuple_card _ (hpairword a ha)
  · intro y hy
    obtain ⟨a, b, hab, rfl⟩ := hy
    have ha : a.length ≤ R := by
      have hlen := congrArg List.length hab
      simp only [columnTupleWord, List.length_ofFn, List.length_append] at hlen
      omega
    have htake : (columnTupleWord w forward padding).take a.length = a := by
      rw [hab, List.take_left]
    have hv := havoid a.length ha
    change ¬ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
      (n + Qad h ((columnTupleWord w forward padding).take a.length)) at hv
    rw [htake] at hv
    exact hv
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem Qfg {α : Type*} [Fintype α]
    {J k S : ℕ} {Code : Type*} [Fintype Code]
    (μ : FiniteLaw α) (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
    (decode : Code → Fin J → Fin (2 * k) → Fin (2 * k) → Bool)
    (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K A T : ℝ)
    (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
    (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ) (origin : α → ℤ)
    (weight delta : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) → α → ℝ)
    (hL : 0 < L) (hK : 0 ≤ K) (hA : 1 ≤ A) (hT : 0 ≤ T) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, QaH (P j) ≤ A)
    (hsingle : ∀ a ∈ F, Qaz a.1 ≤ 2 * S)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hpad : ∀ a ∈ F, ∀ x, weight a x ≤
      QaV Q u eligible g L K extra next (origin x) a.1 a.2)
    (hdelta : ∀ a ∈ F, ∀ x, |delta a x| ≤ T)
    (hcover : ∀ a ∈ F, ∀ x, weight a x ≠ 0 → delta a x ≠ 0 →
      ∃ c, ∀ j i l, decode c j i l = decide (a.1 j i = a.1 j l)) :
    (∑ a ∈ F, Qaj a.1 *
      μ.average (fun x => weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
  have hpoint (x : α) :
      (∑ a ∈ F, Qaj a.1 * (weight a x * |delta a x|)) ≤
      T * ((Fintype.card Code : ℝ) * K ^ (2 * k) * A ^ (J * k + S)) := by
    let Fx := F.filter (fun a => weight a x ≠ 0 ∧ delta a x ≠ 0)
    have heq : (∑ a ∈ F, Qaj a.1 * (weight a x * |delta a x|)) =
        ∑ a ∈ Fx, Qaj a.1 * (weight a x * |delta a x|) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      split_ifs with ha
      · rfl
      · rcases not_and_or.mp ha with hw | hd
        · simp only [not_not] at hw
          rw [hw, zero_mul, mul_zero]
        · simp only [not_not] at hd
          rw [hd, abs_zero, mul_zero, mul_zero]
    rw [heq]
    calc
      _ ≤ ∑ a ∈ Fx, T * (Qaj a.1 *
          QaV Q u eligible g L K extra next (origin x) a.1 a.2) := by
        apply sum_le_sum
        intro a ha
        have haF := (mem_filter.mp ha).1
        have hb := mul_le_mul (hpad a haF x) (hdelta a haF x)
          (abs_nonneg _) (le_trans (hw a haF x) (hpad a haF x))
        calc
          _ ≤ Qaj a.1 *
              (QaV Q u eligible g L K extra next (origin x) a.1 a.2 * T) :=
            mul_le_mul_of_nonneg_left hb (QbU _)
          _ = _ := by ring
      _ = T * ∑ a ∈ Fx, Qaj a.1 *
          QaV Q u eligible g L K extra next (origin x) a.1 a.2 :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Qff P Q Fx decode u eligible g L K A extra next (origin x)
          hL hK hA hu hmass (fun a ha => hsingle a (mem_filter.mp ha).1)
          (fun a ha => hcover a (mem_filter.mp ha).1 x
            (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2)) hT
  calc
    _ = μ.average (fun x => ∑ a ∈ F,
        Qaj a.1 * (weight a x * |delta a x|)) := by
      simp only [FiniteLaw.average, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ _ := (μ.average_mono hpoint).trans_eq (μ.average_const _)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QbM {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) : Finset ℕ :=
  univ.biUnion (fun j => (univ.image (w j)).image Subtype.val)
lemma QfR {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P) (p : ℕ) :
    p ∈ QbM w ↔ ∃ j i, (w j i).val = p := by
  simp only [QbM, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, q, ⟨i, rfl⟩, rfl⟩
    exact ⟨j, i, rfl⟩
  · rintro ⟨j, i, rfl⟩
    exact ⟨j, w j i, ⟨i, rfl⟩, rfl⟩
lemma Qhx {J R : ℕ} {P : Fin J → Finset ℕ}
    (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∏ p ∈ QbM w, (p : ℝ)⁻¹) = Qaj w := by
  unfold QbM Qaj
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
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qew {τ : Type*} (d₁ d₂ : DecidableEq τ) (S U : Finset τ) :
    @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₁) S U =
      @SDiff.sdiff (Finset τ) (@Finset.instSDiff τ d₂) S U := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma Qd5 {J : ℕ} {P : Fin J → Finset ℕ}
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    Function.Injective (fun c : (j : Fin J) × P j => c.2.val) := by
  rintro ⟨j, p⟩ ⟨l, q⟩ hpq
  change p.val = q.val at hpq
  have hjl : j = l := by
    by_contra hne
    exact disjoint_left.mp (hdisjoint j l (Ne.symm hne)) p.property (hpq.symm ▸ q.property)
  subst l
  exact congrArg (Sigma.mk j) (Subtype.ext hpq)
lemma QhA {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (t u : Fin R × Fin J) :
    label t = label u ↔ tupleSlotLabel w t = tupleSlotLabel w u := by
  rw [← hinj.eq_iff, ← (Qd5 hdisjoint).eq_iff]
  change p (label t) = p (label u) ↔ (w t.2 t.1).val = (w u.2 u.1).val
  rw [show p (label t) = (w t.2 t.1).val from hlabel t.1 t.2,
    show p (label u) = (w u.2 u.1).val from hlabel u.1 u.2]
lemma Qdm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    singletonSlots label = singletonSlots (tupleSlotLabel w) := by
  have he (t : Fin R × Fin J) : Qah label (label t) =
      Qah (tupleSlotLabel w) (tupleSlotLabel w t) := by
    ext u
    simp only [Qah, mem_filter, mem_univ, true_and]
    exact QhA w hdisjoint p hinj label hlabel u t
  ext t
  simp only [singletonSlots, singletonLabels, mem_filter, mem_univ, true_and, he]
lemma QhD {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    (singletonLabels label).card = Qaz w := by
  calc
    _ = (singletonSlots label).card := (Qct label).symm
    _ = (singletonSlots (tupleSlotLabel w)).card :=
      congrArg Finset.card (Qdm w hdisjoint p hinj label hlabel)
    _ = _ := (Qct (tupleSlotLabel w)).trans (Qdl w)
lemma QhB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) (U : Finset (Fin R × Fin J)) :
    perfectRows label U = perfectRows (tupleSlotLabel w) U := by
  simp only [perfectRows, Qdm w hdisjoint p hinj label hlabel]
lemma QhC {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val) :
    (∏ i ∈ univ.image label, (p i : ℝ)⁻¹) = Qaj w := by
  have he : (univ.image label).image p = QbM w := by
    ext q
    simp only [mem_image, mem_univ, true_and, QfR]
    constructor
    · rintro ⟨i, ⟨t, rfl⟩, rfl⟩
      exact ⟨t.2, t.1, (hlabel t.1 t.2).symm⟩
    · rintro ⟨j, i, rfl⟩
      exact ⟨label (i, j), ⟨(i, j), rfl⟩, hlabel i j⟩
  rw [← Qhx w hdisjoint, ← he]
  exact (prod_image (g := p) (f := fun q : ℕ => (q : ℝ)⁻¹)
    (fun _ _ _ _ h => hinj h)).symm
theorem Qes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R : ℕ} {P : Fin J → Finset ℕ} (w : Qaa J R P)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (p : ι → ℕ) (hinj : Function.Injective p) (hp : ∀ i, 0 < p i)
    (label : Fin R × Fin J → ι)
    (hlabel : ∀ i j, p (label (i, j)) = (w j i).val)
    (U : Finset (Fin R × Fin J)) (hU : U ⊆ Qae label) :
    Qbc p (singletonLabels label) (Qae label \ U) U label ≤
      Qaj w := by
  have hb := Qfc label U hU p 1
    (by norm_num) (fun i => by exact_mod_cast hp i)
  rw [Qew (fun a b => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin R × Fin J)) _ _] at hb
  simpa only [inv_one, one_pow, mul_one, QhC w hdisjoint p hinj label hlabel]
    using hb
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
lemma QdJ {n J N M : ℕ} {L : ℝ}
    (hn : n ≤ N) (hm : n ≤ M) (he : N = M)
    (pattern : Fin J → Fin n → Fin n → Bool)
    (hc : ∃ code : QaL J N L,
      ∀ j i l, Qbq hn code j i l = pattern j i l) :
    ∃ code : QaL J M L,
      ∀ j i l, Qbq hm code j i l = pattern j i l := by
  subst M
  exact hc
noncomputable def Qbw {h J M R B : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (t : Fin R × Fin J) : Fin B :=
  forcedResidue B (label t).val (data.prime _).pos (hB _ (label t).property)
    (Qad h (word.take t.1.val))
noncomputable def QbJ {h J M R B : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin R × Fin J))
    (x : ↥(data.P ∪ data.Q) → Fin B) : ℝ :=
  Qa3 (singletonLabels label)
    (singletonTarget label (Qbw data hB word label) base)
    (fun y => Qba data s B D word
      (QaE ((Qae label \ U).image label)
        (litForcedTarget (Qae label \ U) label
          (Qbw data hB word label) base) y)) x
lemma QgD {h J M R B : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin R × Fin J))
    (x : ↥(data.P ∪ data.Q) → Fin B) :
    |QbJ data hB s D word label base U x| ≤
      2 ^ (singletonLabels label).card := by
  apply Qg7
  intro y
  exact QhK _ _
theorem Qfe {h J M B s D k S r : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (F : Finset (Qaa J (2 * k) P × (Fin (2 * k) → Q)))
    (hR : 0 < 2 * k) (forward : Fin (2 * k) → Bool)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (hpairs : ∀ a ∈ F, ∀ i, (columnTuple a.1 i, (a.2 i).val) ∈ data.pairs)
    (hRD : 2 * k ≤ D)
    (label : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
      Fin (2 * k) × Fin J → ↥(data.P ∪ data.Q))
    (hlabel : ∀ a ∈ F, ∀ i j, (label a (i, j)).val = (a.1 j i).val)
    (base : ↥(data.P ∪ data.Q) → Fin B) (U : Finset (Fin (2 * k) × Fin J))
    (hU : ∀ a ∈ F, U ⊆ Qae (label a))
    (hLit : ∀ a ∈ F, LitConsistent (Qae (label a) \ U) (label a)
      (Qbw data hB (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a)))
    (weight : (Qaa J (2 * k) P × (Fin (2 * k) → Q)) →
      (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (hweight : ∀ a ∈ F, ∀ y z, (∀ i, i ∉ univ.image (label a) → y i = z i) →
      weight a y = weight a z)
    (hpadding : ∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qbn
      (fun p : ↥(data.P ∪ data.Q) => p.val) h B
      (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x)
    (hh : 0 < h) (hs : 0 < s) (cut : Fin (2 * k))
    (hleft : ∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (hright : ∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
      (fun a b => a.tuple ≠ b.tuple))
    (L K A : ℝ) (hL : 1 ≤ L) (hRL : (2 * k : ℕ) ≤ 2 * L)
    (hsL : L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ))
    (hrL : (r : ℝ) ≤ L ^ (1 / 50 : ℝ))
    (hI : ∀ a ∈ F, (QaA ((perfectRows (label a) U).erase cut) : ℝ) ≤
      2 * L ^ (1 / 4 : ℝ))
    (hno : ∀ a ∈ F, ∀ j, ColumnLowRank
      (QaK a.1 hR forward (fun i => (a.2 i).val) j)
      hR h (perfectRows (label a) U) cut r)
    (u : ℕ → ℝ) (eligible : Qaa J (2 * k) P → ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (extra : Qaa J (2 * k) P → ℕ → ℤ → Prop)
    (next : Qaa J (2 * k) P → ℕ → ℤ → ℕ → ℤ)
    (origin : (↥(data.P ∪ data.Q) → Fin B) → ℤ)
    (hK : 0 ≤ K) (hA : 1 ≤ A) (hu : ∀ q, 0 ≤ u q)
    (hmass : ∀ j, QaH (P j) ≤ A)
    (hsingle : ∀ a ∈ F, Qaz a.1 ≤ 2 * S)
    (hw : ∀ a ∈ F, ∀ x, 0 ≤ weight a x)
    (hpad : ∀ a ∈ F, ∀ x, weight a x ≤
      QaV Q u eligible g L K extra next (origin x) a.1 a.2) :
    (∑ a ∈ F, Qbc (fun p : ↥(data.P ∪ data.Q) => p.val)
      (singletonLabels (label a)) (Qae (label a) \ U) U (label a) *
      (data.residueLaw B hB).average (fun x => weight a x *
        |QbJ data hB s D
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base U x|)) ≤
      (2 : ℝ) ^ (2 * S) * ((Fintype.card (QaL J (4 * k) L) : ℝ) *
        K ^ (2 * k) * A ^ (J * k + S)) := by
  let delta a := QbJ data hB s D
    (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base U
  apply le_trans _ (Qfg (data.residueLaw B hB) P Q F
    (Qbq (show 2 * k ≤ 4 * k by omega)) u eligible g L K A
    (2 ^ (2 * S)) extra next origin weight delta (by linarith) hK hA (by positivity)
    hu hmass hsingle hw hpad ?_ ?_)
  · apply sum_le_sum
    intro a ha
    exact mul_le_mul_of_nonneg_right
      (Qes a.1 hdisjoint _ Subtype.val_injective
        (fun p => (data.prime p).pos) (label a) (hlabel a ha) U (hU a ha))
      ((data.residueLaw B hB).average_nonneg
        (fun x => mul_nonneg (hw a ha x) (abs_nonneg _)))
  · intro a ha x
    apply (QgD data hB s D _ _ base U x).trans
    apply pow_le_pow_right₀ (by norm_num)
    rw [QhD a.1 hdisjoint _ Subtype.val_injective _ (hlabel a ha)]
    exact hsingle a ha
  · intro a ha x hx hd
    apply QdJ (show 2 * k ≤ 2 * (2 * k) by omega)
      (show 2 * k ≤ 4 * k by omega) (show 2 * (2 * k) = 4 * k by omega)
      (fun j i l => decide (a.1 j i = a.1 j l))
    exact Qfh data P a.1 hR forward (fun i => (a.2 i).val)
      hprime hdisjoint (hpairs a ha) hB hRD (label a) (hlabel a ha) U base x
      (weight a) (hweight a ha) (hpadding a ha) hx (hLit a ha) hd hh hs cut
      (hleft a ha) (hright a ha) L hL hRL hsL hrL (hI a ha) (hno a ha)
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
noncomputable def QaU {h J M R B : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (word : List SignedStep) (label : Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) : ℝ :=
  if LitConsistent (Qae label \ U) label (Qbw data hB word label) then
    Qbc (fun p : ↥(data.P ∪ data.Q) => p.val)
      (singletonLabels label) (Qae label \ U) U label *
        (data.residueLaw B hB).average
          (fun x => weight x * |QbJ data hB s D word label base U x|)
  else 0
end TPC
end OAI
namespace OAI
namespace TPC
open Finset
open scoped Classical
theorem QgF {α : Type*} {h J M R B : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (keep : α → Finset (Fin R × Fin J) → Prop) :
    (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter (keep a),
      QaU data hB s D (word a) (label a) base (weight a) U) =
    ∑ U : Finset (Fin R × Fin J),
      ∑ a ∈ F.filter (fun a => U ⊆ Qae (label a) ∧ keep a U),
        QaU data hB s D (word a) (label a) base (weight a) U := by
  symm
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hset : (univ : Finset (Finset (Fin R × Fin J))).filter
      (fun U => U ⊆ Qae (label a) ∧ keep a U) =
      (Qae (label a)).powerset.filter (keep a) := by
    ext U
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
  rw [← sum_filter, hset, sum_filter]
theorem QgE {α : Type*} {h J M R B : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ) (U : Finset (Fin R × Fin J)) :
    (∑ a ∈ F, QaU data hB s D (word a) (label a) base (weight a) U) =
      ∑ a ∈ F.filter (fun a => LitConsistent (Qae (label a) \ U) (label a)
        (Qbw data hB (word a) (label a))),
        Qbc (fun p : ↥(data.P ∪ data.Q) => p.val)
          (singletonLabels (label a)) (Qae (label a) \ U) U (label a) *
          (data.residueLaw B hB).average
            (fun x => weight a x * |QbJ data hB s D (word a) (label a) base U x|) := by
  simp only [QaU, sum_filter]
theorem QgG {α : Type*} {h J M R B : ℕ}
    (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s D : ℕ) (F : Finset α) (word : α → List SignedStep)
    (label : α → Fin R × Fin J → ↥(data.P ∪ data.Q))
    (base : ↥(data.P ∪ data.Q) → Fin B)
    (weight : α → (↥(data.P ∪ data.Q) → Fin B) → ℝ)
    (keep : α → Finset (Fin R × Fin J) → Prop) (A : ℝ)
    (hA : ∀ U : Finset (Fin R × Fin J),
      (∑ a ∈ F.filter (fun a => U ⊆ Qae (label a) ∧ keep a U),
        QaU data hB s D (word a) (label a) base (weight a) U) ≤ A) :
    (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter (keep a),
      QaU data hB s D (word a) (label a) base (weight a) U) ≤
        (2 : ℝ) ^ (R * J) * A := by
  calc
    _ = ∑ U : Finset (Fin R × Fin J),
        ∑ a ∈ F.filter (fun a => U ⊆ Qae (label a) ∧ keep a U),
          QaU data hB s D (word a) (label a) base (weight a) U :=
      QgF data hB s D F word label base weight keep
    _ ≤ ∑ _U : Finset (Fin R × Fin J), A := sum_le_sum (fun U _ => hA U)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
private lemma Qc7 (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]
theorem QeG (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ,
      1 ≤ J → L / 2 ≤ (k : ℝ) → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * (2 * W) ^ (J * k + S) ≤
          (Real.exp 150 * Real.sqrt W) ^ (2 * k * J) := by
  let C := 2 * Real.log 2 + Real.log (2 * W)
  have hWp : 0 < W := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by linarith))
  have hgrow := (tendsto_rpow_atTop (show 0 < (3 / 4 : ℝ) by norm_num)).eventually
    (eventually_ge_atTop (2 * C))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgrow] with L hL hgrow
  intro J k S hJ hk hS
  have hJreal : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkj : (k : ℝ) ≤ k * J := by nlinarith
  have hL2 : L ≤ 2 * (k : ℝ) := by linarith
  have hprod : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hCS : C * (S : ℝ) ≤ (k : ℝ) * J := by
    have hh := mul_le_mul_of_nonneg_left hgrow
      (Real.rpow_nonneg hL.le (1 / 4 : ℝ))
    rw [hprod] at hh
    have hs := mul_le_mul_of_nonneg_left hS hC
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (2 * W) = Real.log 2 + Real.log W :=
    Real.log_mul (by norm_num) hWp.ne'
  have hE : 108 * L + ((4 * k * J + 2 * S : ℕ) : ℝ) * Real.log 2 +
      64 * k * J + ((J * k + S : ℕ) : ℝ) * Real.log (2 * W) ≤
      ((J * k : ℕ) : ℝ) * (300 + Real.log W) := by
    push_cast
    dsimp [C] at hCS
    rw [hlog] at hCS ⊢
    have h2 := mul_le_mul_of_nonneg_right hlog2
      (show 0 ≤ 5 * (k : ℝ) * J by positivity)
    nlinarith
  have hsq : (Real.exp 150 * Real.sqrt W) ^ 2 = Real.exp 300 * W := by
    rw [mul_pow, Real.sq_sqrt hWp.le, ← Real.exp_nat_mul]
    norm_num
  calc
    _ = Real.exp (108 * L + ((4 * k * J + 2 * S : ℕ) : ℝ) * Real.log 2 +
        64 * k * J + ((J * k + S : ℕ) : ℝ) * Real.log (2 * W)) := by
      rw [Qc7 2 (by norm_num),
        Qc7 (2 * W) (by positivity), ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (((J * k : ℕ) : ℝ) * (300 + Real.log W)) := Real.exp_le_exp.mpr hE
    _ = (Real.exp 300 * W) ^ (J * k) := by
      have he : Real.exp 300 * W = Real.exp (300 + Real.log W) := by
        rw [Real.exp_add, Real.exp_log hWp]
      rw [he, ← Real.exp_nat_mul]
    _ = (Real.exp 150 * Real.sqrt W) ^ (2 * (J * k)) := by
      exact ((pow_mul (Real.exp 150 * Real.sqrt W) 2 (J * k)).trans
        (congrArg (fun a : ℝ => a ^ (J * k)) hsq)).symm
    _ = _ := by congr 1; ring
theorem QeH (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ J k S : ℕ, ∀ K : ℝ,
      1 ≤ J → L / 2 ≤ (k : ℝ) → (S : ℝ) ≤ L ^ (1 / 4 : ℝ) → 0 ≤ K →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S) ≤
          (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [QeG W hW] with L hc
  intro J k S K hJ hk hS hK
  have hh := mul_le_mul_of_nonneg_right (hc J k S hJ hk hS) (pow_nonneg hK (2 * k))
  calc
    _ = (Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * (2 * W) ^ (J * k + S)) * K ^ (2 * k) := by ring
    _ ≤ (Real.exp 150 * Real.sqrt W) ^ (2 * k * J) * K ^ (2 * k) := hh
    _ = _ := by
      symm
      rw [mul_pow, ← pow_mul, show J * (2 * k) = 2 * k * J by ring, mul_comm]
end TPC
end OAI
namespace OAI
namespace TPC
open Filter
theorem QeI (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (J k S : ℕ) (K M : ℝ),
      1 ≤ J → L / 2 ≤ (k : ℝ) → (k : ℝ) ≤ L →
      (S : ℝ) ≤ L ^ (1 / 4 : ℝ) → 0 ≤ K →
      M ≤ (2 : ℝ) ^ (2 * S) *
        ((Fintype.card (QaL J (4 * k) L) : ℝ) *
          K ^ (2 * k) * (2 * W) ^ (J * k + S)) →
      Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J) * M ≤
        (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), QeC,
    QeH W hW] with L hL hcard hmoment
  intro J k S K M hJ hklo hkhi hS hK hM
  have hk : 1 ≤ k := by
    by_contra hn
    have hz : k = 0 := by omega
    subst k
    norm_num at hklo
    linarith
  have hc := hcard k J (4 * k) hklo hkhi (by omega) le_rfl
  have hb : M ≤ (2 : ℝ) ^ (2 * S) *
      (Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S)) := by
    apply hM.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg hK _)
  calc
    _ ≤ Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J) *
        ((2 : ℝ) ^ (2 * S) *
          (Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Real.exp (108 * L) * (2 : ℝ) ^ (4 * k * J + 2 * S) *
        Real.exp (64 * k * J) * K ^ (2 * k) * (2 * W) ^ (J * k + S) := by
      rw [pow_add]
      ring
    _ ≤ _ := hmoment J k S K hJ hklo hS hK
end TPC
end OAI
namespace OAI.TPC
open Finset Filter
open scoped Classical
theorem QeK (W : ℝ) (hW : 1 ≤ W) :
    ∀ᶠ L : ℝ in atTop, ∀ (h J M B s D k S : ℕ)
      (data : Qao h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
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
      (∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qbn Subtype.val h B
        (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
      0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
        (fun a b => a.tuple ≠ b.tuple)) →
      0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, QaH (P j) ≤ 2 * W) →
      (∀ a ∈ F, Qaz a.1 ≤ S) →
      (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
      (∀ a ∈ F, ∀ x, weight a x ≤
        QaV Q u eligible g L K extra next (origin x) a.1 a.2) →
      Real.exp (108 * L) *
        (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter
          (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
            (QaK a.1 hR forward (fun i => (a.2 i).val) j)
            hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
          QaU data hB s D
            (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤
      (K * (Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), QeM,
    QeI W hW] with L hL hbudget hcost
  intro h J M B s D k S data hB P Q F hR forward label base weight cut u eligible g K extra next origin
    hJ hklo hkhi hS hprime hdisjoint hpairs hRD hlabel hweight hpadding hh hs hsL
    hleft hright hK hu hmass hsingle hw hpad
  let word (a : Qaa J (2 * k) P × (Fin (2 * k) → Q)) :=
    columnTupleWord a.1 forward (fun i => (a.2 i).val)
  let keep (a : Qaa J (2 * k) P × (Fin (2 * k) → Q))
      (U : Finset (Fin (2 * k) × Fin J)) := U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
    (QaK a.1 hR forward (fun i => (a.2 i).val) j)
    hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊
  let A := (2 : ℝ) ^ (2 * S) * ((Fintype.card (QaL J (4 * k) L) : ℝ) *
    K ^ (2 * k) * (2 * W) ^ (J * k + S))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hslice (U : Finset (Fin (2 * k) × Fin J)) :
      (∑ a ∈ F.filter (fun a => U ⊆ Qae (label a) ∧ keep a U),
        QaU data hB s D (word a) (label a) base (weight a) U) ≤ A := by
    let E := (F.filter (fun a => U ⊆ Qae (label a) ∧ keep a U)).filter
      (fun a => LitConsistent (Qae (label a) \ U) (label a)
        (Qbw data hB (word a) (label a)))
    have hEF : E ⊆ F := (filter_subset _ _).trans (filter_subset _ _)
    rw [QgE]
    apply Qfe data hB P Q E hR forward hprime hdisjoint
      (fun a ha => hpairs a (hEF ha)) hRD label (fun a ha => hlabel a (hEF ha)) base U
      (fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).2.1)
      (fun _ ha => (mem_filter.mp ha).2) weight
      (fun a ha => hweight a (hEF ha)) (fun a ha => hpadding a (hEF ha)) hh hs cut
      (fun a ha => hleft a (hEF ha)) (fun a ha => hright a (hEF ha))
      L K (2 * W) hL (by exact_mod_cast (mul_le_mul_of_nonneg_left hkhi (by norm_num : (0 : ℝ) ≤ 2)))
      hsL (Nat.floor_le (Real.rpow_nonneg (by linarith) _)) ?_ ?_
      u eligible g extra next origin hK (by linarith) hu hmass
      (fun a ha => (hsingle a (hEF ha)).trans (by omega))
      (fun a ha => hw a (hEF ha)) (fun a ha => hpad a (hEF ha))
    · intro a ha
      rw [QhB a.1 hdisjoint _ Subtype.val_injective _ (hlabel a (hEF ha))]
      apply hbudget J (2 * k) P a.1 U cut
      · exact (show (Qaz a.1 : ℝ) ≤ S by exact_mod_cast hsingle a (hEF ha)).trans hS
      · exact (show (U.card : ℝ) ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ by
          exact_mod_cast (mem_filter.mp (mem_filter.mp ha).1).2.2.1).trans
          (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    · intro a ha
      exact (mem_filter.mp (mem_filter.mp ha).1).2.2.2
  have htotal := QgG data hB s D F word label base weight keep A
    (by
      intro U
      convert! hslice U using 1
      apply sum_congr
      · ext a
        simp only [mem_filter]
      · intro a _
        rfl)
  have hexp : 2 * k * J ≤ 4 * k * J :=
    Nat.mul_le_mul_right J (Nat.mul_le_mul_right k (by decide : 2 ≤ 4))
  have htotal' := htotal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hexp) hA)
  convert! (mul_le_mul_of_nonneg_left htotal' (Real.exp_pos (108 * L)).le).trans
    (by simpa only [mul_assoc] using hcost J k S K A hJ hklo hkhi hS hK le_rfl) using 1
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr
  · ext U
    simp only [mem_filter, keep]
  · intro U _
    rfl
end OAI.TPC
open Finset Filter OAI.TPC
open scoped Classical
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
        (∀ a ∈ F, ∀ x, weight a x ≠ 0 → Qbn Subtype.val h B
          (columnTupleWord a.1 forward (fun i => (a.2 i).val)) x) →
        0 < h → 0 < s → L ^ (1 / 10 : ℝ) / 2 ≤ (s : ℝ) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).take cut.val).IsChain
          (fun a b => a.tuple ≠ b.tuple)) →
        (∀ a ∈ F, ((columnTupleWord a.1 forward (fun i => (a.2 i).val)).drop cut.val).IsChain
          (fun a b => a.tuple ≠ b.tuple)) →
        0 ≤ K → (∀ q, 0 ≤ u q) → (∀ j, QaH (P j) ≤ 2 * W) →
        (∀ a ∈ F, Qaz a.1 ≤ S) →
        (∀ a ∈ F, ∀ x, 0 ≤ weight a x) →
        (∀ a ∈ F, ∀ x, weight a x ≤
          QaV Q u eligible g L K extra next (origin x) a.1 a.2) →
        Real.exp (108 * L) *
          (∑ a ∈ F, ∑ U ∈ (Qae (label a)).powerset.filter
            (fun U => U.card ≤ ⌊L ^ (1 / 50 : ℝ)⌋₊ ∧ ∀ j, ColumnLowRank
              (QaK a.1 hR forward (fun i => (a.2 i).val) j)
              hR h (perfectRows (label a) U) cut ⌊L ^ (1 / 50 : ℝ)⌋₊),
            QaU (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qao h J M) hB s D
              (columnTupleWord a.1 forward (fun i => (a.2 i).val)) (label a) base (weight a) U) ≤ limit K J k) := by
    funext W L limit
    exact Classical.choose_spec OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.good_bound_exists W L limit
      (@SignedStep.flip) rfl
      (@SignedStep.displacement) rfl
      (@Qad) rfl
      (@reverseWord) rfl
      (@OrientedInfix) rfl
      (@MinimalWord) rfl
      (@TuplePrimeAt) rfl
      (@Qa9) rfl
      (@Qa6) rfl
      (@decodeStep) rfl
      (@decodeStepWord) rfl
      (@Qby) rfl
      (@QbN) rfl
      (@Qbn) rfl
      (@QaH) rfl
      (@columnTuple) rfl
      (@columnTupleWord) rfl
      (@singletonSlots) rfl
      (@QaF) rfl
      (@Qae) rfl
      (@perfectRows) rfl
      (@pairFamily) rfl
      (@columnNatLabel) rfl
      (@LitConsistent) rfl
      (@Qbc) rfl
      (@QaE) rfl
      (@joinCoordinates) rfl
      (@mixedDifference) rfl
      (@Qa3) rfl
      (@litForcedTarget) rfl
      (@Qde) rfl
      (@singletonTarget) rfl
      (@forcedResidue) rfl
      (@paddingDensity) rfl
      (@integerEdgeKeep) rfl
      (@Qa2) rfl
      (@Qbh) rfl
      (@QaV) rfl
      (@Qaz) rfl
  unfold OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
  rw [egood]
  intro W hW
  filter_upwards [QeK W hW] with L hs h J M B s D k S dP dQ dpairs hprimeP hprimeQ hdis hexc hts hps htc hpc htp hpp
  exact hs h J M B s D k S (⟨dP,dQ,dpairs,hprimeP,hprimeQ,hdis,hexc,hts,hps,htc,hpc,htp,hpp⟩ : Qao h J M)
