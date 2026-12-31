-- Credit: @GusEllerm
-- Adapted from OpenAI's openai/math repository (Apache-2.0 License,
-- https://github.com/openai/math, Curves/Continuation and Curves/Localization).
import OMAReductions.R_mse_511378_c2_R1_H1_R1
import Mathlib


section Mod_OAI_NumberTheory_Transcendence_Curves_Basic
section

namespace OAI511378H1.Curves

abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ

@[simp] lemma mem_U {S : Finset ℂ} {z : ℂ} : z ∈ U S ↔ z ∉ S := Iff.rfl

lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl

abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))

end OAI511378H1.Curves
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Basic

section Mod_OAI_NumberTheory_Transcendence_Curves_Punctured
section
noncomputable section

open Set Filter Path.Homotopic.Quotient
open scoped Topology

namespace OAI511378H1.Curves

namespace πpath

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z : X}

protected theorem ind {motive : πpath x y → Prop}
    (mk : (p : Path x y) → motive (mk p)) (p : πpath x y) : motive p :=
  Path.Homotopic.Quotient.ind mk p

@[simp] lemma symm_refl (x : X) : (refl x).symm = refl x := rfl

@[simp] lemma symm_symm (p : πpath x y) : p.symm.symm = p := by
  induction p using πpath.ind with
  | mk p => exact congrArg mk p.symm_symm

@[simp] lemma symm_of_trans (p : πpath x y) (q : πpath y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (Path.trans_symm p q)

@[simp] lemma trans_symm_trans (p : πpath x y) (q : πpath x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]

@[simp] lemma symm_trans_trans (p : πpath x y) (q : πpath y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]

@[simp] lemma map_refl (x : X) (f : C(X,Y)) :
    (refl x).map f = refl (f x) := rfl

@[simp] lemma map_symm (p : πpath x y) (f : C(X,Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using πpath.ind with
  | mk p => rfl

@[simp] lemma map_trans (p : πpath x y) (q : πpath y z) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using πpath.ind with
  | mk p =>
    induction q using πpath.ind with
    | mk q => exact congrArg mk (p.map_trans q f.continuous)

@[simp] lemma map_id (p : πpath x y) :
    p.map (.id X) = p := by
  induction p using πpath.ind with
  | mk p => rfl

lemma cast_trans {x' y' z' : X} (p : πpath x y) (q : πpath y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst x' y' z'; simp

lemma cast_symm {x' y' : X} (p : πpath x y) (hx : x' = x) (hy : y' = y) :
    p.symm.cast hy hx = (p.cast hx hy).symm := by
  subst x' y'; simp

lemma trans_left_cancel (p : πpath x y) {q₁ q₂ : πpath y z}
    (h : p.trans q₁ = p.trans q₂) : q₁ = q₂ := by
  simpa using congrArg p.symm.trans h

lemma trans_right_cancel {p₁ p₂ : πpath x y} (q : πpath y z)
    (h : p₁.trans q = p₂.trans q) : p₁ = p₂ := by
  simpa using congrArg (·.trans q.symm) h

end πpath

section segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}

lemma πpath.eq_of_segment {x y : s} (p q : Path x y)
    (h : ∀ b, segment ℝ (p b : E) (q b : E) ⊆ s) : mk p = mk q := by
  let f (a b : unitInterval) : E := Path.segment (p b : E) (q b : E) a
  have hf (a b) : f a b ∈ s := by
    apply h b
    rw [← Path.range_segment]
    exact mem_range_self (f := Path.segment _ _) a
  apply eq.mpr
  refine ⟨{
    toFun := fun (a,b) => ⟨f a b, hf a b⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · exact Continuous.subtype_mk (by
      simp only [f, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        (p.continuous.subtype_val.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (q.continuous.subtype_val.comp continuous_snd))) _
  · intro b
    apply Subtype.ext
    exact Path.source _
  · intro b
    apply Subtype.ext
    exact Path.target _
  · intro a b hb
    change b = 0 ∨ b = 1 at hb
    rcases hb with hb | hb <;> simp [hb, f]

lemma πpath.eq_of_convex {x y : s} {p q : Path x y}
    (ht : Convex ℝ t) (hts : t ⊆ s)
    (hp : ∀ b, (p b : E) ∈ t)
    (hq : ∀ b, (q b : E) ∈ t) : mk p = mk q :=
  πpath.eq_of_segment p q fun b => (ht.segment_subset (hp b) (hq b)).trans hts

lemma πpath.allEq_of_convex {x y : s} (hs : Convex ℝ s)
    (p q : πpath x y) : p = q := by
  induction p using πpath.ind with | mk p =>
    induction q using πpath.ind with | mk q =>
      exact πpath.eq_of_convex hs (Subset.refl _) (fun b => (p b).prop) (fun b => (q b).prop)

def segPathRep (x y : s) (h : segment ℝ (x : E) y ⊆ s) : Path x y where
  toFun b := ⟨Path.segment (x : E) y b, h (Path.range_segment (x : E) y ▸ mem_range_self b)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := Subtype.ext (Path.source _)
  target' := Subtype.ext (Path.target _)

def segPath (x y : s) (h : segment ℝ (x : E) y ⊆ s) : πpath x y :=
  mk (segPathRep x y h)

variable {x y z : s}

lemma segPathRep_apply (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) = Path.segment (x : E) y b := rfl

lemma segPathRep_mem (h : segment ℝ (x : E) y ⊆ s) (b : unitInterval) :
    (segPathRep x y h b : E) ∈ segment ℝ (x : E) y := by
  rw [segPathRep_apply, ← Path.range_segment]
  exact mem_range_self b

@[simp] lemma segPath_refl (x : s) (h : segment ℝ (x : E) x ⊆ s) :
    segPath x x h = refl x := by
  apply congrArg mk
  ext b
  rw [segPathRep_apply, Path.segment_same]
  rfl

lemma segPath_symm (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).symm = segPath y x (by rwa [segment_symm]) := by
  unfold segPath
  rw [← mk_symm]
  apply congrArg mk
  ext b
  exact congrArg (fun p => p b) (Path.segment_symm (x : E) y)

lemma segPath_inclusion (hst : s ⊆ t) (h : segment ℝ (x : E) y ⊆ s) :
    (segPath x y h).map (.inclusion hst) = segPath _ _ (by exact h.trans hst) := rfl

lemma segPath_trans (ht : Convex ℝ t) (hts : t ⊆ s)
    (hx : (x : E) ∈ t) (hy : (y : E) ∈ t) (hz : (z : E) ∈ t) :
    (segPath x y ((ht.segment_subset hx hy).trans hts)).trans
        (segPath y z ((ht.segment_subset hy hz).trans hts)) =
      segPath x z ((ht.segment_subset hx hz).trans hts) := by
  let X : t := ⟨x, hx⟩
  let Y : t := ⟨y, hy⟩
  let Z : t := ⟨z, hz⟩
  let p := segPath X Y (ht.segment_subset hx hy)
  let q := segPath Y Z (ht.segment_subset hy hz)
  let r := segPath X Z (ht.segment_subset hx hz)
  let i := ContinuousMap.inclusion hts
  change (p.map i).trans (q.map i) = r.map i
  rw [← πpath.map_trans, πpath.allEq_of_convex ht (p.trans q) r]

lemma segPath_cast (h : segment ℝ (x : E) y ⊆ s) {x' y' : s}
    (hx : x' = x) (hy : y' = y) :
    (segPath x y h).cast hx hy = segPath x' y' (by rwa [hx,hy]) := by
  subst x' y'; simp

lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩

lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub

lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)

end segments

variable (A : Finset ℂ)

lemma isPathConnected_U : IsPathConnected (U A) :=
  A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)

instance U_pathConnectedSpace : PathConnectedSpace (U A) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_U A)

instance U_locPathConnectedSpace : LocallyPathConnectedSpace (U A) :=
  (isOpen_U A).locallyPathConnectedSpace

open Classical in

def toU (z : ℂ) : U A :=
  if h : z ∈ U A then ⟨z, h⟩ else Classical.ofNonempty

variable {A}

lemma toU_of_mem {z : ℂ} (h : z ∈ U A) : toU A z = ⟨z, h⟩ := dif_pos h

lemma coe_toU {z : ℂ} (h : z ∈ U A) : (toU A z : ℂ) = z := by rw [toU_of_mem h]

@[simp] lemma toU_coe (x : U A) : toU A x = x := toU_of_mem x.prop

lemma map_coe_nhds_U (x : U A) :
    map (fun y : U A => (y : ℂ)) (𝓝 x) = 𝓝 (x : ℂ) :=
  (map_nhds_subtype_val x).trans ((isOpen_U A).nhdsWithin_eq x.prop)

lemma map_toU_nhds (x : U A) :
    map (toU A) (𝓝 (x : ℂ)) = 𝓝 x := by
  rw [← map_coe_nhds_U, map_map]
  simp [Function.comp_def]

lemma tendsto_toU (x : U A) : Tendsto (toU A) (𝓝 (x : ℂ)) (𝓝 x) :=
  (map_toU_nhds x).le

lemma eventually_coe_toU (x : U A) : ∀ᶠ z in 𝓝 (x : ℂ), (toU A z : ℂ) = z :=
  ((isOpen_U A).eventually_mem x.prop).mono fun _ => coe_toU

private def fallbackLeg (x : U A) : πpath (toU A 0) x :=
  mk (PathConnectedSpace.somePath _ _)

open Classical in

def direct (x y : U A) : πpath x y :=
  if h : segment ℝ (x : ℂ) y ⊆ U A then segPath x y h
  else (fallbackLeg x).symm.trans (fallbackLeg y)

variable {x y z : U A}

lemma direct_eq (h : segment ℝ (x : ℂ) y ⊆ U A) :
    direct x y = segPath x y h := dif_pos h

@[simp] lemma direct_refl (x : U A) : direct x x = refl x := by
  rw [direct_eq, segPath_refl]
  rw [segment_same]
  exact singleton_subset_iff.mpr x.prop

lemma direct_symm (x y : U A) : (direct x y).symm = direct y x := by
  by_cases h : segment ℝ (x : ℂ) y ⊆ U A
  · rw [direct_eq h, direct_eq (by rwa [segment_symm]), segPath_symm]
  · unfold direct
    rw [dif_neg h, dif_neg (by rwa [segment_symm])]
    simp

lemma direct_trans {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    (hx : (x : ℂ) ∈ s) (hy : (y : ℂ) ∈ s) (hz : (z : ℂ) ∈ s) :
    (direct x y).trans (direct y z) = direct x z := by
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU),
    direct_eq ((hs.segment_subset hy hz).trans hsU),
    direct_eq ((hs.segment_subset hx hz).trans hsU)]
  exact segPath_trans hs hsU hx hy hz

lemma direct_inclusion {B : Finset ℂ} (hAB : U A ⊆ U B)
    (h : segment ℝ (x : ℂ) y ⊆ U A) :
    (direct x y).map (.inclusion hAB) = direct _ _ := by
  rw [direct_eq h, direct_eq (by exact h.trans hAB)]
  exact segPath_inclusion hAB h

lemma direct_cast {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    (direct x y).cast hx hy = direct x' y' := by subst x' y'; simp

lemma eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {p : Path x y} (hp : ∀ b, (p b : ℂ) ∈ s) : mk p = direct x y := by
  have hx : (x : ℂ) ∈ s := p.source ▸ hp 0
  have hy : (y : ℂ) ∈ s := p.target ▸ hp 1
  rw [direct_eq ((hs.segment_subset hx hy).trans hsU)]
  exact πpath.eq_of_convex hs hsU hp
    fun b => hs.segment_subset hx hy (segPathRep_mem _ b)

lemma map_inclusion_eq_direct {s : Set ℂ} (hs : Convex ℝ s) (hsU : s ⊆ U A)
    {a b : s} (p : πpath a b) : p.map (.inclusion hsU) = direct _ _ := by
  induction p using πpath.ind with
  | mk p =>
    rw [← mk_map]
    exact eq_direct hs hsU (fun t => (p t).prop)

lemma eventually_segment_subset_U (x : U A) :
    ∀ᶠ y : U A in 𝓝 x, segment ℝ (x : ℂ) y ⊆ U A :=
  continuous_subtype_val.continuousAt.eventually <|
    eventually_segment_subset (isOpen_U A)
      (by rw [segment_same]; exact singleton_subset_iff.mpr x.prop)

lemma eventually_direct_trans (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ z in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun z hz => direct_trans hc hsub hx hy hz

lemma eventually_direct_trans_left (h : segment ℝ (y : ℂ) z ⊆ U A) :
    ∀ᶠ x in 𝓝 y, (direct x y).trans (direct y z) = direct x z := by
  obtain ⟨t, hsub, ho, hc, hy, hz⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  exact (continuous_subtype_val.continuousAt.eventually (ho.eventually_mem hy)).mono
    fun x hx => direct_trans hc hsub hx hy hz

lemma eventually_direct_square (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ∀ᶠ p in 𝓝 (x,y), (direct x y).trans (direct y p.2) =
      (direct x p.1).trans (direct p.1 p.2) := by
  obtain ⟨t, hsub, ho, hc, hx, hy⟩ := exists_open_convex_of_segment_subset (isOpen_U A) h
  have ho' := ho.preimage (continuous_subtype_val (p := (· ∈ U A)))
  exact ((ho'.prod ho').eventually_mem (x := (x,y)) ⟨hx,hy⟩).mono fun p hp =>
    (direct_trans hc hsub hx hy hp.2).trans (direct_trans hc hsub hx hp.1 hp.2).symm

end OAI511378H1.Curves
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Punctured

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Defs
noncomputable section

open Path.Homotopic.Quotient

namespace OAI511378H1.Curves.Kernel

variable {A : Finset ℂ}

structure Geometry (A : Finset ℂ) (R : ℝ) : Prop where
  large : 100 ≤ R
  card_le : (A.card : ℝ) ≤ R
  norm_le {a : ℂ} : a ∈ A → ‖a‖ ≤ R / 4
  sep {a b : ℂ} : a ∈ A → b ∈ A → a ≠ b → 4 / R ≤ dist a b

structure InCore (R : ℝ) (x : U A) : Prop where
  norm_le : ‖(x : ℂ)‖ ≤ R
  le_dist {a : ℂ} : a ∈ A → 1 / R ≤ dist (x : ℂ) a

def core (A : Finset ℂ) (R : ℝ) : Set (U A) := {x | InCore R x}

structure Edge (R : ℝ) (x y : U A) : Prop where
  source : InCore R x
  target : InCore R y
  left {a : ℂ} : a ∈ A → dist x y ≤ dist (x : ℂ) a / 2
  right {a : ℂ} : a ∈ A → dist x y ≤ dist (y : ℂ) a / 2

inductive Short (R : ℝ) {x : U A} : ℕ → {y : U A} → πpath x y → Prop where
| refl (hx : InCore R x) : Short R 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Short R n p) (h : Edge R y z) :
    Short R (n + 1) (p.trans (direct y z))

def overhead (R : ℝ) : ℝ := R ^ 200

def testRadius (R X : ℝ) : ℝ := Real.exp (overhead R * X)

section
variable {M : Type*}

def Poly [AddCommMonoid M] [Module ℂ M] (n : ℕ) (P : ℂ → M) : Prop :=
  ∃ f : ℕ → M, ∀ z, P z = ∑ i ∈ Finset.range (n + 1), z ^ i • f i

structure Extends [AddCommGroup M] [Module ℂ M] (K : Set (U A))
    (N : U A → Seminorm ℂ M) (n : ℕ) (B : ℝ) : Prop where
  sep {y} : y ∈ K → ∀ m : M, N y m = 0 → m = 0
  poly {y} : y ∈ K → ∀ m : M, ∃ P : ℂ → M,
    Poly n P ∧ P y = m ∧ ∀ z ∈ K, N z (P z) ≤ B * N y m

variable [NormedAddCommGroup M] [NormedSpace ℂ M] {x : U A}

structure Test (R X : ℝ) (h : ℕ) (N : U A → Seminorm ℂ M)
    (q : ∀ y, πpath x y → M) : Prop where
  extn : Extends (core A (testRadius R X)) N h (Real.exp (X * h))
  analytic {y} (p : πpath x y) :
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)
  growth {n : ℕ} {y} {p : πpath x y} : Short (testRadius R X) n p →
    N y (q y p) ≤ Real.exp (X * h + (n : ℝ) * h / (overhead R * X))

end

structure Packet (A : Finset ℂ) (R X : ℝ) (h : ℕ) where
  w : ∀ x y : U A, πpath x y →₀ ℂ
  short {x y p} : p ∈ (w x y).support → Short R ⌈overhead R * X ^ 2⌉₊ p
  diag {x : U A} : InCore R x → w x x = Finsupp.single (.refl x) 1
  mass (x y : U A) : ∑ p ∈ (w x y).support, ‖w x y p‖ ≤ Real.exp (overhead R * h)
  direct_lower {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    Real.exp (-overhead R * h) ≤ ‖w x y (direct x y)‖
  off_direct {x y : U A} : InCore R x → InCore R y → dist x y ≤ 1 / overhead R →
    ∀ s : Finset (πpath x y), direct x y ∉ s →
    ∑ p ∈ s, ‖w x y p‖ ≤ Real.exp (-(h : ℝ)) * ‖w x y (direct x y)‖
  localize {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {N : U A → Seminorm ℂ M} {q : ∀ y, πpath x y → M} :
    InCore R x → Test R X h N q → ∃ P : ℂ → M, Poly ⌈overhead R * h⌉₊ P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (P y - ∑ p ∈ (w x y).support, w x y p • q y p) ≤ Real.exp (-X * h)

class KernelClaim : Prop where
  packet {A : Finset ℂ} {R X : ℝ} {h : ℕ} :
    Geometry A R → 1 ≤ X → 4 ≤ h → Nonempty (Packet A R X h)

def SeparatorClaim.{u} : Prop :=
  ∀ {A : Finset ℂ} {S : U A → Type u}
    (T : ∀ {x y}, πpath x y → S x ≃ S y),
    (∀ x, T (.refl x) = .refl _) →
    (∀ {x y z} (p : πpath x y) (q : πpath y z), T (p.trans q) = (T p).trans (T q)) →
    ∀ (x : U A) (s : S x), ∃ F : ∀ y, S y → ℂ,
      F x s = 1 ∧ (∀ i, i ≠ s → F x i = 0) ∧
      (∀ y i, AnalyticAt ℂ (fun z => F _ (T (direct y (toU A z)) i)) (y : ℂ)) ∧
      ∃ (d : ℕ) (B : ℝ), 0 < B ∧ ∀ y i, ‖F y i‖ ≤ B * (1 + ‖(y : ℂ)‖) ^ d

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Defs

section Mod_OAI_NumberTheory_Transcendence_Shared_JetMat
section

noncomputable section
namespace OAI511378H1

open scoped Kronecker
variable {α β γ R S : Type*}

section jetMat
open PowerSeries

variable [Semiring R]

def jetMat (n : ℕ) (f : Matrix α β R⟦X⟧) : Matrix (α × Fin n) (β × Fin n) R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)))

variable (n : ℕ) (f : Matrix α β R⟦X⟧)

theorem jetMat_apply (i j) : jetMat n f i j =
    if (j.2 : ℕ) ≤ i.2 then coeff ((i.2 : ℕ) - j.2) (f i.1 j.1) else 0 :=
  coeff_mul_X_pow' ..

theorem jetMat_apply' (i j) :
    jetMat n f i j = coeff i.2 (f i.1 j.1 * X ^ (j.2 : ℕ)) := rfl

@[simp] theorem jetMat_zero : jetMat n (0 : Matrix α β R⟦X⟧) = 0 := by
  ext
  simp [jetMat]

theorem jetMat_add (g) : jetMat n (f + g) = jetMat n f + jetMat n g := by
  ext
  simp [jetMat, add_mul]

theorem jetMat_map [Semiring S] (φ : R →+* S) :
    jetMat n (f.map (PowerSeries.map φ)) = (jetMat n f).map φ := by
  ext
  simp [jetMat_apply, apply_ite φ]

theorem jetMat_C (g : Matrix α β R) :
    jetMat n (g.map PowerSeries.C) = g ⊗ₖ 1 := by
  ext
  simp [jetMat, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Matrix.one_apply,
    Fin.ext_iff]

@[simp] theorem jetMat_one [DecidableEq α] :
    jetMat n (1 : Matrix α α R⟦X⟧) = 1 := by
  simpa [Matrix.one_kronecker_one] using jetMat_C n (1 : Matrix α α R)

theorem coeff_mul_jet (i : Fin n) (p q : R⟦X⟧) :
    coeff i (p * q) =
      ∑ j : Fin n, coeff i (p * X ^ (j : ℕ)) * coeff j q := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff i (p * X ^ j) * coeff j q)]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono i.isLt) ?_ ?_
  · intro j hj
    have hij : ¬ j ≤ i.val := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [coeff_mul_X_pow', if_neg hij, zero_mul]
  · intro j hj
    rw [coeff_mul_X_pow', if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl

theorem jetMat_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetMat n (f * g) = jetMat n f * jetMat n g := by
  ext
  simp only [jetMat_apply', Matrix.mul_apply, Finset.sum_mul, map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, coeff_mul_jet n]

def jetCols (n : ℕ) (f : Matrix α β R⟦X⟧) : Matrix (α × Fin n) β R :=
  Matrix.of (fun i j => coeff i.2 (f i.1 j))

@[simp] theorem jetCols_apply (i j) :
    jetCols n f i j = coeff i.2 (f i.1 j) := rfl

theorem jetCols_mul [Fintype β] (g : Matrix β γ R⟦X⟧) :
    jetCols n (f * g) = jetMat n f * jetCols n g := by
  ext
  simp only [jetCols_apply, jetMat_apply', Matrix.mul_apply, map_sum,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => coeff_mul_jet ..

theorem jetMat_submatrix {ι κ : Type*} (a : ι → α) (b : κ → β) :
    jetMat n (f.submatrix a b) =
      (jetMat n f).submatrix (Prod.map a id) (Prod.map b id) := rfl

theorem jetMat_eq_of_coeff_eq (g)
    (h : ∀ i j, ∀ k < n, coeff k (f i j) = coeff k (g i j)) :
    jetMat n f = jetMat n g := by
  ext i j
  rw [jetMat_apply, jetMat_apply, h _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)]

theorem jetMat_submatrix_of_le {m : ℕ} (h : n ≤ m) :
    (jetMat m f).submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h)) =
      jetMat n f := rfl

end jetMat

section translateMat
variable [CommSemiring R]
open Polynomial

def translateMat (m n : ℕ) (a : R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of (fun i j => (taylor a (X ^ (j : ℕ))).coeff i)

variable (m n : ℕ) (a : R)

theorem translateMat_apply (i j) :
    translateMat m n a i j = j.val.choose i.val * a ^ (j.val - i.val) := by
  rw [translateMat, Matrix.of_apply, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one]

theorem translateMat_zero_apply (i j) :
    translateMat m n (0 : R) i j = if i.val = j.val then 1 else 0 := by
  simp [translateMat, coeff_X_pow]

@[simp] theorem translateMat_zero : translateMat m m (0 : R) = 1 := by
  ext
  simp [translateMat_zero_apply, Matrix.one_apply, Fin.ext_iff]

theorem translateMat_map [CommSemiring S] (φ : R →+* S) :
    translateMat m n (φ a) = (translateMat m n a).map φ := by
  ext
  simp [translateMat_apply]

theorem coeff_taylor_eq_sum_translateMat (p : R[X]) (hp : p.natDegree < n) (i : Fin m) :
    (taylor a p).coeff i = ∑ j, translateMat m n a i j * p.coeff j.val := by
  have H := p.as_sum_range_C_mul_X_pow' hp
  rw [← Fin.sum_univ_eq_sum_range] at H
  conv_lhs => rw [H, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  rfl

theorem translateMat_mul {ℓ m n : ℕ} (h : n ≤ m) (a b : R) :
    translateMat ℓ m a * translateMat m n b = translateMat ℓ n (a + b) := by
  ext i j
  symm
  rw [Matrix.mul_apply]
  rw [translateMat, Matrix.of_apply, ← taylor_taylor]
  rw [coeff_taylor_eq_sum_translateMat ℓ m]
  · rfl
  · rw [natDegree_taylor]
    exact (natDegree_X_pow_le j.val).trans_lt (j.isLt.trans_le h)

theorem translateMat_zero_mul {ℓ m n : ℕ} (h : ℓ ≤ m) (a : R) :
    translateMat ℓ m (0 : R) * translateMat m n a = translateMat ℓ n a := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
  · rw [translateMat_zero_apply, if_pos (by rfl), one_mul]
    rfl
  · intro k _ hk
    rw [translateMat_zero_apply, if_neg (fun h => hk (Fin.ext h.symm)), zero_mul]
  · simp

end translateMat

end OAI511378H1
end
end
end Mod_OAI_NumberTheory_Transcendence_Shared_JetMat

section Mod_OAI_NumberTheory_Transcendence_Shared_TaylorSeries
section
noncomputable section

namespace OAI511378H1

open Filter PowerSeries Metric
open scoped Topology

def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..

@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]

lemma iteratedDeriv_eq_factorial_mul_coeff_taylorSeries (n : ℕ) (f) (x) :
    iteratedDeriv n f x = n.factorial * coeff n (taylorSeries x f) := by
  rw [coeff_taylorSeries]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]

@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)

@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp

@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x

lemma taylorSeries_smul (x) (c : ℂ) (f) :
    taylorSeries x (c • f) = c • taylorSeries x f := by
  ext
  simp [coeff_taylorSeries, iteratedDeriv_const_smul_field, mul_div_assoc]

lemma taylorSeries_const_mul (x c f) :
    taylorSeries x (fun z => c * f z) = C c * taylorSeries x f := by
  rw [← smul_eq_C_mul]
  exact taylorSeries_smul ..

@[simp] lemma taylorSeries_neg (x f) :
    taylorSeries x (-f) = -taylorSeries x f := by simpa using taylorSeries_smul x (-1) f

lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]

lemma taylorSeries_sub (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f - g) = taylorSeries x f - taylorSeries x g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, taylorSeries_add hf hg.neg, taylorSeries_neg]

@[simp] lemma taylorSeries_fun_sub_center (x) :
    taylorSeries x (fun z => z - x) = X := by
  change taylorSeries x (id - fun _ => x) = X
  rw [taylorSeries_sub analyticAt_id analyticAt_const, taylorSeries_id,
    taylorSeries_const, add_sub_cancel_right]

lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp

lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h

lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]

lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]

lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]

@[simp] lemma taylorSeries_fun_neg (x : ℂ) (f : ℂ → ℂ) :
    taylorSeries x (fun z => -f z) = -taylorSeries x f := taylorSeries_neg x f
lemma taylorSeries_fun_add {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z + g z) = taylorSeries x f + taylorSeries x g := taylorSeries_add hf hg
lemma taylorSeries_fun_sub {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z - g z) = taylorSeries x f - taylorSeries x g := taylorSeries_sub hf hg
lemma taylorSeries_fun_mul {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (fun z => f z * g z) = taylorSeries x f * taylorSeries x g := taylorSeries_mul hf hg
lemma taylorSeries_fun_pow {x : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (fun z => f z ^ n) = taylorSeries x f ^ n := taylorSeries_pow hf n
lemma taylorSeries_fun_inv {x : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x (fun z => (f z)⁻¹) = (taylorSeries x f)⁻¹ := taylorSeries_inv hf hn
lemma taylorSeries_fun_div {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (fun z => f z / g z) = taylorSeries x f * (taylorSeries x g)⁻¹ := taylorSeries_div hf hg hn
lemma taylorSeries_fun_prod {ι : Type*} {x : ℂ} {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∏ i ∈ s, f i z) = ∏ i ∈ s, taylorSeries x (f i) := by
  simpa only [← Finset.prod_apply] using taylorSeries_prod h
lemma taylorSeries_fun_sum {ι : Type*} {x : ℂ} {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  simpa only [← Finset.sum_apply] using taylorSeries_sum h

def analyticAtSubalgebra (x : ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' _ := analyticAt_const

@[simp] lemma mem_analyticAtSubalgebra : f ∈ analyticAtSubalgebra x ↔ AnalyticAt ℂ f x := .rfl

def taylorSeriesHom (x : ℂ) : analyticAtSubalgebra x →ₐ[ℂ] PowerSeries ℂ where
  toFun f := taylorSeries x f
  map_one' := taylorSeries_one x
  map_zero' := taylorSeries_zero x
  map_mul' f g := taylorSeries_mul f.2 g.2
  map_add' f g := taylorSeries_add f.2 g.2
  commutes' r := taylorSeries_const x r

lemma taylorSeriesHom_apply (x f) : taylorSeriesHom x f = taylorSeries x f := rfl

lemma natCast_le_analyticOrderAt_iff_coeff_taylorSeries (hf : AnalyticAt ℂ f x) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f x ↔ ∀ i < n, coeff i (taylorSeries x f) = 0 := by
  simp [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf, coeff_taylorSeries,
    div_eq_zero_iff, Nat.factorial_ne_zero]

lemma order_taylorSeries (hf : AnalyticAt ℂ f x) :
    (taylorSeries x f).order = analyticOrderAt f x := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries hf]
  exact ⟨fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h), nat_le_order _ _⟩

lemma taylorSeries_eq_zero_iff (hf : AnalyticAt ℂ f x) :
    taylorSeries x f = 0 ↔ f =ᶠ[𝓝 x] 0 := by
  rw [← order_eq_top, order_taylorSeries hf, analyticOrderAt_eq_top]
  rfl

lemma taylorSeries_eq_iff (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x f = taylorSeries x g ↔ f =ᶠ[𝓝 x] g := by
  rw [← sub_eq_zero, ← taylorSeries_sub hf hg, taylorSeries_eq_zero_iff (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]

variable {r C₀ : ℝ}

lemma norm_coeff_taylorSeries_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    (hC : ∀ z ∈ sphere x r, ‖f z‖ ≤ C₀) (n : ℕ) :
    ‖coeff n (taylorSeries x f)‖ ≤ C₀ / r ^ n := by
  rw [coeff_taylorSeries, norm_div, Complex.norm_natCast, div_le_iff₀' (by positivity),
    ← mul_div_assoc]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hC

lemma hasSum_taylorSeries (hf : DifferentiableOn ℂ f (ball x r)) {z : ℂ} (hz : z ∈ ball x r) :
    HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  simpa [coeff_taylorSeries, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    using Complex.hasSum_taylorSeries_on_ball hf hz

open scoped NNReal ENNReal

variable {a : ℕ → ℂ}

lemma hasFPowerSeriesOnBall_of_hasSum {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball x (r : ℝ), HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) x r := by
  constructor
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : x + s ∈ ball x (r : ℝ) := by simpa [mem_ball, dist_eq_norm] using hs
    simpa [FormalMultilinearSeries.ofScalars_norm] using (h _ hs').summable.norm
  · positivity
  · intro y hy
    have hy' : x + y ∈ ball x (r : ℝ) := by
      simpa [eball_coe, mem_ball, dist_eq_norm] using hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, add_sub_cancel_left]
      using h _ hy'

lemma analyticOnNhd_ball_of_hasSum
    (h : ∀ z ∈ ball x r, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticOnNhd ℂ f (ball x r) := by
  intro z hz
  have hr := pos_of_mem_ball hz
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr h).analyticOnNhd z (by rwa [eball_coe])

lemma eventually_hasSum_taylorSeries (hf : AnalyticAt ℂ f x) :
    ∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n (taylorSeries x f) * (z - x) ^ n) (f z) := by
  obtain ⟨r, hr, ha⟩ := nhds_basis_ball.eventually_iff.mp hf.eventually_analyticAt
  exact mem_of_superset (ball_mem_nhds _ hr) fun z hz =>
    hasSum_taylorSeries (AnalyticOnNhd.differentiableOn ha) hz

lemma hasFPowerSeriesAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_ball.eventually_iff.mp h
  lift r to ℝ≥0 using hr.le
  exact (hasFPowerSeriesOnBall_of_hasSum hr (fun _ hz => h hz)).hasFPowerSeriesAt

lemma hasFPowerSeriesAt_taylorSeries (hf : AnalyticAt ℂ f x) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff n (taylorSeries x f))) x :=
  hasFPowerSeriesAt_of_eventually_hasSum (eventually_hasSum_taylorSeries hf)

lemma coeff_taylorSeries_of_hasFPowerSeriesAt {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p x) (n : ℕ) :
    coeff n (taylorSeries x f) = p.coeff n := by
  rw [h.eq_formalMultilinearSeries (hasFPowerSeriesAt_taylorSeries h.analyticAt),
    FormalMultilinearSeries.coeff_ofScalars]

lemma analyticAt_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) :
    AnalyticAt ℂ f x := (hasFPowerSeriesAt_of_eventually_hasSum h).analyticAt

lemma coeff_taylorSeries_of_eventually_hasSum
    (h : ∀ᶠ z in 𝓝 x, HasSum (fun n => a n * (z - x) ^ n) (f z)) (n : ℕ) :
    coeff n (taylorSeries x f) = a n := by
  rw [coeff_taylorSeries_of_hasFPowerSeriesAt (hasFPowerSeriesAt_of_eventually_hasSum h),
    FormalMultilinearSeries.coeff_ofScalars]

lemma eventually_hasSum_iff {p : PowerSeries ℂ} :
    (∀ᶠ z in 𝓝 x, HasSum (fun n => coeff n p * (z - x) ^ n) (f z)) ↔
      AnalyticAt ℂ f x ∧ taylorSeries x f = p := by
  constructor
  · exact fun h => ⟨analyticAt_of_eventually_hasSum h,
      PowerSeries.ext (coeff_taylorSeries_of_eventually_hasSum h)⟩
  · rintro ⟨hf, rfl⟩
    exact eventually_hasSum_taylorSeries hf

lemma taylorSeries_comp_const_add (x c f) :
    taylorSeries x (fun z => f (c + z)) = taylorSeries (c + x) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_const_add]

lemma taylorSeries_comp_add_const (x c f) :
    taylorSeries x (fun z => f (z + c)) = taylorSeries (x + c) f := by
  ext; rw [coeff_taylorSeries, coeff_taylorSeries, iteratedDeriv_comp_add_const]

lemma taylorSeries_zero_polynomial (p : Polynomial ℂ) :
    taylorSeries 0 (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [taylorSeries_fun_add (AnalyticOnNhd.eval_polynomial p 0 trivial)
      (AnalyticOnNhd.eval_polynomial q 0 trivial), ip, iq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow (f := fun z => z) analyticAt_id]
    simp

lemma taylorSeries_polynomial (x) (p : Polynomial ℂ) :
    taylorSeries x (fun z => p.eval z) = Polynomial.taylor x p := by
  rw [← taylorSeries_zero_polynomial]
  simp_rw [Polynomial.taylor_eval]
  simpa using (taylorSeries_comp_add_const 0 x (fun z => p.eval z)).symm

private lemma split_center (hf : AnalyticAt ℂ f x) :
    ∃ h, AnalyticAt ℂ h x ∧ f =ᶠ[𝓝 x] (fun z => f x + (z - x) * h z) := by
  have ha : AnalyticAt ℂ (fun z => f z - f x) x := hf.sub analyticAt_const
  have ho : (1 : ℕ) ≤ analyticOrderAt (fun z => f z - f x) x := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    simp
  obtain ⟨h, hh, eq⟩ := (natCast_le_analyticOrderAt ha).mp ho
  refine ⟨h, hh, ?_⟩
  simpa [EventuallyEq, sub_eq_iff_eq_add'] using eq

lemma taylorSeries_comp (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f ∘ g) =
      (taylorSeries (g x) f).subst (taylorSeries x g - C (g x)) := by
  let b := taylorSeries x g - C (g x)
  have b0 : constantCoeff b = 0 := by simp [b]
  have hb : HasSubst b := HasSubst.of_constantCoeff_zero b0
  change taylorSeries x (f ∘ g) = (taylorSeries (g x) f).subst b
  ext n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨h, hh, he⟩ := split_center hf
    have e1 : taylorSeries (g x) f =
        C (f (g x)) + X * taylorSeries (g x) h := by
      have ha : AnalyticAt ℂ (fun z => z - g x) (g x) := analyticAt_id.sub analyticAt_const
      rw [taylorSeries_congr he, taylorSeries_fun_add analyticAt_const (ha.fun_mul hh),
        taylorSeries_const, taylorSeries_fun_mul ha hh, taylorSeries_fun_sub_center]
    have e2 : taylorSeries x (f ∘ g) =
        C (f (g x)) + b * taylorSeries x (h ∘ g) := by
      have ha : AnalyticAt ℂ (fun z => g z - g x) x := hg.sub analyticAt_const
      rw [taylorSeries_congr (he.comp_tendsto hg.continuousAt)]
      change taylorSeries x (fun z => _ + _ * (h ∘ g) z) = _
      rw [taylorSeries_fun_add analyticAt_const (ha.fun_mul (hh.comp hg)),
        taylorSeries_const, taylorSeries_fun_mul ha (hh.comp hg),
        taylorSeries_fun_sub hg analyticAt_const, taylorSeries_const]
    have e3 : ((taylorSeries (g x) f).subst b : PowerSeries ℂ) =
        C (f (g x)) + b * ((taylorSeries (g x) h).subst b : PowerSeries ℂ) := by
      rw [e1, subst_add hb, subst_mul hb, subst_C, subst_X hb]
      rfl
    rw [e2, e3, map_add, map_add, coeff_mul, coeff_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have : i + j = n := by simpa using hij
    by_cases hi : i = 0
    · simp [hi, b0]
    · rw [ih j (by omega) hh]

lemma taylorSeries_comp_zero (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g x)
    (h : g x = 0) :
    taylorSeries x (f ∘ g) = (taylorSeries 0 f).subst (taylorSeries x g) := by
  rw [taylorSeries_comp (h.symm ▸ hf) hg, h, map_zero, sub_zero]

variable {R : Type*} [CommSemiring R] [Algebra R ℂ]

lemma taylorSeries_aeval_polynomial (hf : AnalyticAt ℂ f x) (p : Polynomial R) :
    taylorSeries x (fun z => Polynomial.aeval (f z) p) =
      Polynomial.aeval (taylorSeries x f) p := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (hf.aeval_polynomial p) (hf.aeval_polynomial q), ip, iq]
  | monomial n c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
    rw [taylorSeries_const_mul, taylorSeries_fun_pow hf, PowerSeries.algebraMap_apply]

lemma taylorSeries_aeval_mvPolynomial {f : ℂ → ι → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) x) (p : MvPolynomial ι R) :
    taylorSeries x (fun z => MvPolynomial.aeval (f z) p) =
      MvPolynomial.aeval (fun i => taylorSeries x (fun z => f z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [PowerSeries.algebraMap_apply]
  | add p q ip iq =>
    simp_rw [map_add]
    rw [taylorSeries_fun_add (.aeval_mvPolynomial hf p) (.aeval_mvPolynomial hf q), ip, iq]
  | mul_X p i ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    rw [taylorSeries_fun_mul (.aeval_mvPolynomial hf p) (hf i), ih]

end OAI511378H1
end
end
end Mod_OAI_NumberTheory_Transcendence_Shared_TaylorSeries

section Mod_OAI_NumberTheory_Transcendence_MatrixApprox_Defs
section

noncomputable section

namespace OAI511378H1.MatrixApprox

variable {m n K : Type*}

def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h

def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r

def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)

structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1

namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]

@[simp] lemma mat_inv_simp [DecidableEq m] (G : Coord m n K) : G.mat * G.inv = 1 := G.mat_inv
@[simp] lemma inv_mat_simp [DecidableEq n] (G : Coord m n K) : G.inv * G.mat = 1 := G.inv_mat

def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv

def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]

def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv

def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv

end Coord

variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]

def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl

end OAI511378H1.MatrixApprox
end
end
end Mod_OAI_NumberTheory_Transcendence_MatrixApprox_Defs

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Spec
noncomputable section
open Filter
open scoped Kronecker

namespace OAI511378H1.Curves.Continuation

open Kernel MatrixApprox

structure System (A : Finset ℂ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  T : ∀ {x y : U A}, πpath x y → Matrix ι ι ℂ
  refl (x) : T (.refl x) = 1
  trans {x y z} (p : πpath x y) (q : πpath y z) : T (p.trans q) = T q * T p
  analytic (x : U A) (i j : ι) :
    AnalyticAt ℂ (fun z => T (direct x (toU A z)) i j) (x : ℂ)
  analytic_rev (x : U A) (i j : ι) :
    AnalyticAt ℂ (fun z => T (direct (toU A z) x) i j) (x : ℂ)

variable {A : Finset ℂ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]

def System.H (s : System A ι) (x : U A) : Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct x (toU A z)) i j)

def System.I (s : System A ι) (x : U A) : Matrix ι ι (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries x (fun z => s.T (direct (toU A z) x) i j)

structure Chain (R δ : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  inCore {i : ℕ} (hi : i ≤ t) : InCore R (z i)
  dist_le {i : ℕ} (hi : i < t) : dist (z i) (z (i+1)) ≤ δ

def path : (t : ℕ) → (z : ℕ → U A) → πpath (z 0) (z t)
  | 0, z => .refl (z 0)
  | t+1, z => (direct (z 0) (z 1)).trans (path t (fun i => z (i+1)))

def len (m : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 => 2 * len m t

lemma len_eq (m t : ℕ) : len m t = 2^t * m := by
  induction t with
  | zero => simp [len]
  | succ t ih => rw [len, ih, pow_succ', mul_assoc]

def tau {K : Type*} [CommRing K] (m : ℕ) :
    (t : ℕ) → (ℕ → K) → Matrix (Fin m) (Fin (len m t)) K
  | 0, _ => (1 : Matrix (Fin m) (Fin m) K)
  | t+1, z =>
    tau m t (fun i => z (i+1)) * translateMat (len m t) (len m (t+1)) (z 1 - z 0)

def System.full (s : System A ι) (m t : ℕ) (z : ℕ → U A) :
    Matrix (ι × Fin m) (ι × Fin (len m t)) ℂ :=
  jetMat m (s.I (z t)) *
    ((1 : Matrix ι ι ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
    jetMat (len m t) (s.H (z 0))

def System.fullG (s : System A ι) (m t : ℕ) (z : ℕ → U A)
    (a : Matrix ι ι' ℂ) (b : Matrix ι'' ι ℂ) :
    Matrix (ι'' × Fin m) (ι' × Fin (len m t)) ℂ :=
  (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * s.full m t z *
    (a ⊗ₖ (1 : Matrix (Fin (len m t)) (Fin (len m t)) ℂ))

variable {m n : ℕ} [Fintype ι'] [DecidableEq ι']

def allowed (m n : ℕ) (S : Set (Matrix ι'' ι' ℂ)) :
    Submodule ℂ (Matrix (ι'' × Fin m) (ι' × Fin n) ℂ) :=
  Submodule.span ℂ {M | ∃ a ∈ S, ∃ b : Matrix (Fin m) (Fin n) ℂ, M = a ⊗ₖ b}

def cut {K : Type*} [CommSemiring K] (d : K)
    (M : Matrix (ι'' × Fin m) (ι' × Fin n) K) :
    Matrix (ι'' × Fin m) (ι' × Fin m) K :=
  M * ((1 : Matrix ι' ι' K) ⊗ₖ translateMat n m d)

def HasModel (h e r j : ℝ) (S : Set (Matrix ι'' ι' ℂ)) (d : ℂ)
    (g : Matrix ι'' ι' ℂ) (F : Matrix (ι'' × Fin m) (ι' × Fin n) ℂ) : Prop :=
  MatSmall h F ∧
  MatSmall j (cut d F - g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ∧
  ∃ M ∈ allowed m n S,
    MatSmall h M ∧ MatSmall j (cut d M - g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ∧ Near r e F M

def ContinuationClaim : Prop :=
  ∀ (R k : ℝ), 100 ≤ R → 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, ∀ (m : ℕ) (_ : X^20 ≤ m)
        {A : Finset ℂ} (_ : Geometry A R)
        {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        (s : System A ι) (z : ℕ → U A) (_ : Chain R δ t z)
        (a : Matrix ι ι' ℂ) (b : Matrix ι'' ι ℂ),
        (Fintype.card ι : ℝ) ≤ Real.exp (m / X^20) →
        (∀ {x y}, Edge (Real.exp (X^20)) x y → MatSmall (m / X^20) (s.T (direct x y))) →
        MatSmall (m / X^20) a →
        MatSmall (m / X^20) b →
        HasModel (C * m) (-X * m) (Fintype.card ι * (m : ℝ) / X) (-k * m)
          {g | ∃ p : πpath (z 0) (z t), Short (4 * R) ⌈X^20⌉₊ p ∧ g = b * s.T p * a}
          ((z 0 : ℂ) - z t) (b * s.T (path t z) * a) (s.fullG m t z a b)

end OAI511378H1.Curves.Continuation
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Spec

section Mod_OAI_NumberTheory_Transcendence_Shared_MatOp
section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

section Block

def prodBlock (A : Matrix (m × p) (n × q) R) : Matrix m n (Matrix p q R) :=
  (comp ..).symm A

variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)

theorem prodBlock_injective :
    Function.Injective (prodBlock (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  (comp ..).symm.injective

theorem prodBlock_ext {A B : Matrix (m × p) (n × q) R}
    (h : ∀ i j, A.prodBlock i j = B.prodBlock i j) : A = B :=
  prodBlock_injective (Matrix.ext h)

@[simp]
theorem prodBlock_apply (k l) : A.prodBlock i j k l = A (i, k) (j, l) := rfl

theorem prodBlock_zero [Zero R] : (0 : Matrix (m × p) (n × q) R).prodBlock i j = 0 := rfl

theorem prodBlock_add [Add R] :
    (A + B).prodBlock i j = A.prodBlock i j + B.prodBlock i j := rfl

theorem prodBlock_sub [Sub R] :
    (A - B).prodBlock i j = A.prodBlock i j - B.prodBlock i j := rfl

theorem prodBlock_smul [SMul S R] (a : S) :
    (a • A).prodBlock i j = a • A.prodBlock i j := rfl

theorem prodBlock_sum {ι : Type*} [AddCommMonoid R]
    (t : Finset ι) (F : ι → Matrix (m × p) (n × q) R) (i : m) (j : n) :
    (∑ k ∈ t, F k).prodBlock i j = ∑ k ∈ t, (F k).prodBlock i j := by
  ext; simp only [prodBlock_apply, Matrix.sum_apply]

theorem prodBlock_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] (i' : m) :
    (1 : Matrix (m × p) (m × p) R).prodBlock i i' = if i = i' then 1 else 0 := by
  ext
  by_cases h : i = i' <;> simp [h, Matrix.one_apply]

theorem prodBlock_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (B : Matrix (n × q) (r × s) R) (i : m) (j : r) :
    (A * B).prodBlock i j = ∑ k, A.prodBlock i k * B.prodBlock k j := by
  ext; simp only [prodBlock_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem prodBlock_kronecker [Semiring R]
    (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B := rfl

end Block

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

section Basic

variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]

theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'

theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i

theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)

theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)

theorem opNorm_mono {A : Matrix m n R} {B : Matrix m n S}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)

theorem opNorm_map_le (A : Matrix m n R) (f : R → S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ :=
  opNorm_mono fun _ _ => hf _

theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1 : Matrix m m R)‖ ≤ 1 := by
  change ‖diagonal (fun _ : m => (1 : R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le

theorem opNorm_transpose_le (A : Matrix m n R) :
    ‖Aᵀ‖ ≤ Fintype.card m * ‖A‖ :=
  opNorm_le_card (norm_nonneg _) fun _ _ => A.entry_le_opNorm _ _

theorem opNorm_submatrix_le (A : Matrix m n R) (u : p → m) {v : q → n} (hv : Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl

theorem opNorm_submatrix_equiv (A : Matrix m n R) (u : p ≃ m) (v : q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖ := by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective

theorem opNorm_reindex (A : Matrix m n R) (u : m ≃ p) (v : n ≃ q) :
    ‖reindex u v A‖ = ‖A‖ :=
  A.opNorm_submatrix_equiv u.symm v.symm

theorem opNorm_comp_le (A : Matrix m n (Matrix p q R)) :
    ‖comp _ _ _ _ _ A‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm i.1)
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun j _ => (A i.1 j).row_le_opNorm i.2)

theorem opNorm_le_prodBlock (A : Matrix (m × p) (n × q) R) :
    ‖A‖ ≤ ‖A.prodBlock‖ :=
  A.prodBlock.opNorm_comp_le

theorem opNorm_le_card_block {A : Matrix (m × p) (n × q) R} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A.prodBlock i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c :=
  A.opNorm_le_prodBlock.trans (opNorm_le_card hc h)

theorem opNorm_block_le (A : Matrix (m × p) (n × q) R) (i j) :
    ‖A.prodBlock i j‖ ≤ ‖A‖ :=
  A.opNorm_submatrix_le (Prod.mk i) (v := Prod.mk j) (fun _ _ => congrArg Prod.snd)

theorem opNorm_fromRows_le (A : Matrix m n R) (B : Matrix p n R) :
    ‖fromRows A B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  rintro (i | i)
  · exact (A.row_le_opNorm i).trans (le_max_left _ _)
  · exact (B.row_le_opNorm i).trans (le_max_right _ _)

theorem opNorm_fromCols_le (A : Matrix m n R) (B : Matrix m q R) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (A.row_le_opNorm i) (B.row_le_opNorm i)

theorem opNorm_fromBlocks_le (A : Matrix m n R) (B : Matrix m q R)
    (C : Matrix p n R) (D : Matrix p q R) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (opNorm_fromRows_le ..).trans
    (max_le_max (opNorm_fromCols_le A B) (opNorm_fromCols_le C D))

theorem opNorm_blockDiagonal_le [DecidableEq p] {A : p → Matrix m n R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply, apply_ite (‖·‖)]

theorem opNorm_blockDiagonal'_le [DecidableEq p] {ι κ : p → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {A : ∀ i, Matrix (ι i) (κ i) R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal' A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨k, i⟩
  rw [Fintype.sum_sigma, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq]
    exact ((A k).row_le_opNorm i).trans (h k)
  intro k' _ hk
  simp only [blockDiagonal'_apply_ne _ _ _ hk.symm, norm_zero, sum_const_zero]

end Basic

theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _

namespace Norms.Operator

scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance : CompleteSpace (m → n → R))

end Norms.Operator

section Analytic

variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x : E}

theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f : E → Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j, AnalyticAt K (fun z => f z i j) x := by
  have ha : AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x := by
    let e : Matrix m n R ≃L[K] (m → n → R) := ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f := fun z i j => f z i j) h
  rw [ha, analyticAt_pi_iff (f := fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f := fun j z => f z i j)

theorem _root_.AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f : E → Matrix m n R} (h : AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j

theorem _root_.AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f : E → Matrix m n R} {g : E → Matrix n p R}
    (h : AnalyticAt K f x) (k : AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (h.op_apply i t).fun_mul (k.op_apply t j)

theorem _root_.AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f : E → Matrix m m R} (h : AnalyticAt K f x) (k : IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f := f) (x := x) h

end Analytic
end Matrix

namespace OAI511378H1.MatrixApprox

variable {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
  {A : Matrix m n R} {c : ℝ}

theorem MatSmall.of_op (h : ‖A‖ ≤ Real.exp c) : MatSmall c A :=
  fun i j => (A.entry_le_opNorm i j).trans h

theorem MatSmall.op (h : MatSmall c A) :
    ‖A‖ ≤ Fintype.card n * Real.exp c :=
  Matrix.opNorm_le_card (Real.exp_pos c).le h

end OAI511378H1.MatrixApprox
end
end
end Mod_OAI_NumberTheory_Transcendence_Shared_MatOp

section Mod_OAI_NumberTheory_Transcendence_MatrixApprox_Basic
section

noncomputable section

namespace OAI511378H1.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

namespace LowRank

theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs

theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h

theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]

theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height

theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')

theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h

theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h

theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B

theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))

theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)

theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h

theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h

theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _

theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)

theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)

theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')

theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  letI := Classical.decEq n
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  ext i k
  change ∑ j : {j // P j}, A.submatrix id Subtype.val i j * V j k = A i k
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]

theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose

end LowRank
end rank

section small

variable [NormedField K]

theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le

theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]

theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le

theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j

theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)

theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg

theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i

theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)

theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _

theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)

theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)

theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le

theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩

theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩

namespace Near

theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩

theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg

theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)

theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩

theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e

theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩

theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩

theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩

theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f

theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')

theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩

theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f

theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩

theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩

theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩

theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _

theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩

theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)

theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩

theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩

variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}

theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)

theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])

theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)

theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith

end Near
end near

end OAI511378H1.MatrixApprox
end
end
end Mod_OAI_NumberTheory_Transcendence_MatrixApprox_Basic

section Mod_OAI_NumberTheory_Transcendence_Shared_ProdSwap
section

open scoped Kronecker

variable {m n k p q r R : Type*}

namespace Matrix

def prodSwap (A : Matrix (m × p) (n × q) R) :
    Matrix (p × m) (q × n) R :=
  A.submatrix Prod.swap Prod.swap

variable (A B : Matrix (m × p) (n × q) R)

@[simp] theorem prodSwap_apply (i j) :
    A.prodSwap i j = A i.swap j.swap := rfl

@[simp] theorem prodSwap_prodSwap : A.prodSwap.prodSwap = A := rfl

theorem prodSwap_injective :
    Function.Injective (prodSwap (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  Function.LeftInverse.injective (g := prodSwap) prodSwap_prodSwap

theorem prodSwap_zero [Zero R] :
    (0 : Matrix (m × p) (n × q) R).prodSwap = 0 := rfl

theorem prodSwap_add [Add R] :
    (A + B).prodSwap = A.prodSwap + B.prodSwap := rfl

theorem prodSwap_sub [Sub R] :
    (A - B).prodSwap = A.prodSwap - B.prodSwap := rfl

theorem prodSwap_smul {S : Type*} [SMul S R] (x : S) :
    (x • A).prodSwap = x • A.prodSwap := rfl

theorem prodSwap_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (m × p) (n × q) R) :
    (∑ i ∈ s, f i).prodSwap = ∑ i ∈ s, (f i).prodSwap := by
  ext
  simp only [prodSwap_apply, Matrix.sum_apply]

theorem prodSwap_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (C : Matrix (n × q) (k × r) R) :
    (A * C).prodSwap = A.prodSwap * C.prodSwap :=
  (submatrix_mul_equiv A C _ (Equiv.prodComm ..) _).symm

theorem prodSwap_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] :
    (1 : Matrix (m × p) (m × p) R).prodSwap = 1 := by
  ext
  simp [Matrix.one_apply]

theorem prodSwap_kron [CommMonoid R] (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _

variable [Semiring R]

theorem prodBlock_one_kron [DecidableEq m] (b : Matrix p q R) (i j : m) :
    ((1 : Matrix m m R) ⊗ₖ b).prodBlock i j = if i = j then b else 0 := by
  rw [prodBlock_kronecker, one_apply]
  split <;> simp

theorem prodBlock_mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    (b : Matrix q r R) (i : m) (j : n) :
    (A * ((1 : Matrix n n R) ⊗ₖ b)).prodBlock i j = A.prodBlock i j * b := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h, Matrix.mul_zero]

theorem prodBlock_one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    (b : Matrix r p R) (i : m) (j : n) :
    (((1 : Matrix m m R) ⊗ₖ b) * A).prodBlock i j = b * A.prodBlock i j := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h.symm, Matrix.zero_mul]

theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i, ∑ j, single i j 1 ⊗ₖ A.prodBlock i j = A := by
  ext
  simp [Matrix.sum_apply, single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]

end Matrix

namespace OAI511378H1.MatrixApprox

open Matrix
open Real (log)
variable [NormedField R] {A B : Matrix (m × p) (n × q) R} {a b : ℝ}

theorem Near.prodSwap [Fintype n] [Fintype q] (h : Near a b A B) :
    Near a b A.prodSwap B.prodSwap :=
  h.submatrix _ _

namespace MatSmall

theorem prodSwap (h : MatSmall a A) : MatSmall a A.prodSwap :=
  h.submatrix _ _

theorem prodSwap_iff : MatSmall a A.prodSwap ↔ MatSmall a A :=
  ⟨fun h => h.prodSwap, prodSwap⟩

theorem prodBlock (h : MatSmall a A) (i j) : MatSmall a (A.prodBlock i j) :=
  h.submatrix _ _

theorem prodBlock_iff : MatSmall a A ↔ ∀ i j, MatSmall a (A.prodBlock i j) :=
  ⟨prodBlock, fun h i j => h i.1 j.1 i.2 j.2⟩

theorem mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    {c : Matrix q r R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card q)) (A * ((1 : Matrix n n R) ⊗ₖ c)) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_mul_one_kron]
  exact (h.prodBlock i j).mul hc

theorem one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    {c : Matrix r p R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card p)) (((1 : Matrix m m R) ⊗ₖ c) * A) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_one_kron_mul]
  exact hc.mul (h.prodBlock i j)

theorem mul_kron_one [Fintype n] [Fintype q] [DecidableEq q]
    {c : Matrix n k R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card n)) (A * (c ⊗ₖ (1 : Matrix q q R))) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact h.prodSwap.mul_one_kron hc

theorem kron_one_mul [Fintype m] [Fintype p] [DecidableEq p]
    {c : Matrix k m R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card m)) ((c ⊗ₖ (1 : Matrix p p R)) * A) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact hc.one_kron_mul h.prodSwap

end MatSmall
end OAI511378H1.MatrixApprox
end
end Mod_OAI_NumberTheory_Transcendence_Shared_ProdSwap

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Model
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

open Matrix MatrixApprox
open Real (log)
open scoped Kronecker

variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}

theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩

theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx

theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _

theorem allowed_mono {S' : Set (Matrix X Y ℂ)} (h : S ⊆ S') :
    allowed m n S ≤ allowed m n S' :=
  fun _ hf => mem_allowed_iff.mpr fun i k =>
    Submodule.span_mono h (mem_allowed_iff.mp hf i k)

theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩

theorem HasModel.widen [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {S' : Set (Matrix X Y ℂ)} (hs : S ⊆ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1, h2, M, allowed_mono hs h3, h4⟩

variable [Fintype X] [Fintype Y] (a : Matrix Y Y' ℂ) (b : Matrix X' X ℂ)
  {S' : Set (Matrix X' Y' ℂ)} {u v c : ℝ}

def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem gauge_kron (g : Matrix X Y ℂ) (D : Matrix (Fin m) (Fin n) ℂ) :
    gauge a b (g ⊗ₖ D) = (b * g * a) ⊗ₖ D := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem gauge_allowed (hf : F ∈ allowed m n S) (hs : ∀ g ∈ S, b * g * a ∈ S') :
    gauge a b F ∈ allowed m n S' := by
  suffices allowed m n S ≤ (allowed m n S').comap (gauge a b) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, D, rfl⟩
  change gauge a b _ ∈ allowed m n S'
  rw [gauge_kron]
  exact kron_mem_allowed (hs x hx) D

theorem cut_gauge [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (d : ℂ)
    (F : Matrix (X × Fin m) (Y × Fin n) ℂ) :
    cut d (gauge a b F) = gauge a b (cut d F) := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk, cut, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable {a b}

theorem small_gauge (hf : MatSmall h F) (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c) :
    MatSmall (h+c) (gauge a b F) :=
  ((hb.kron_one_mul hf).mul_kron_one ha).mono (by linarith only [hc])

variable [Fintype Y'] [DecidableEq Y] [DecidableEq Y']

theorem HasModel.transform (hf : HasModel h p r j S d g F)
    (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c)
    (hs : ∀ x ∈ S, b * x * a ∈ S') :
    HasModel (h+c) (p+c) r (j+c) S' d (b * g * a) (gauge a b F) := by
  obtain ⟨h1, h2, M, h3, h4, h5, L, hl, he⟩ := hf
  refine ⟨small_gauge h1 ha hb hc, ?_, _, gauge_allowed a b h3 hs,
    small_gauge h4 ha hb hc, ?_, gauge a b L, ?_, ?_⟩
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h2 ha hb hc
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h5 ha hb hc
  · exact (hl.mul_left _).mul_right _
  · rw [← map_sub, ← map_sub]
    exact small_gauge he ha hb hc

end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Model

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Geometry
noncomputable section

open Set Filter Path.Homotopic.Quotient Metric
open scoped Topology

namespace OAI511378H1.Curves.Kernel

variable {A : Finset ℂ} {R S X : ℝ}

lemma Geometry.one_le (h : Geometry A R) : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 100).trans h.large

lemma Geometry.pos (h : Geometry A R) : 0 < R := one_pos.trans_le h.one_le

lemma Geometry.mono (h : Geometry A R) (hrs : R ≤ S) : Geometry A S where
  large := h.large.trans hrs
  card_le := h.card_le.trans hrs
  norm_le ha := (h.norm_le ha).trans (by gcongr)
  sep ha hb hab := le_trans (div_le_div_of_nonneg_left (by norm_num) h.pos hrs) (h.sep ha hb hab)

lemma eventually_geometry (A : Finset ℂ) : ∀ᶠ R in atTop, Geometry A R := by
  have h₁ : ∀ᶠ R in atTop, ∀ a ∈ A, ‖a‖ ≤ R / 4 := by
    exact A.eventually_all.mpr fun a _ =>
      (eventually_ge_atTop (‖a‖ * 4)).mono fun _ => (le_div_iff₀ (by norm_num)).mpr
  have h₂ : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 4 / R ≤ dist a b := by
    refine A.eventually_all.mpr fun a _ => A.eventually_all.mpr fun b _ => ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 / dist a b)]
      with R hR h hab
    exact (div_le_iff₀' hR).mpr ((div_le_iff₀ (dist_pos.mpr hab)).mp h)
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (A.card : ℝ), h₁, h₂]
    with R hR h hc hs
  exact ⟨hR, h, fun {_} => hc _, fun ha => hs _ ha _⟩

lemma Geometry.subset (h : Geometry A R) {B : Finset ℂ} (hBA : B ⊆ A) : Geometry B R where
  large := h.large
  card_le := (Nat.cast_le.mpr (Finset.card_le_card hBA)).trans h.card_le
  norm_le ha := h.norm_le (hBA ha)
  sep ha hb := h.sep (hBA ha) (hBA hb)

lemma overhead_mono (hR : 0 ≤ R) (hrs : R ≤ S) : overhead R ≤ overhead S :=
  pow_le_pow_left₀ hR hrs _

lemma overhead_ge (hR : 1 ≤ R) : R ≤ overhead R :=
  le_self_pow₀ hR (by decide)

lemma overhead_pos (hR : 0 < R) : 0 < overhead R :=
  pow_pos hR _

lemma testRadius_pos (R X : ℝ) : 0 < testRadius R X := Real.exp_pos _

lemma testRadius_ge (hR : 1 ≤ R) (hX : 1 ≤ X) : R ≤ testRadius R X := calc
  _ ≤ overhead R := overhead_ge hR
  _ ≤ overhead R * X := le_mul_of_one_le_right (overhead_pos (one_pos.trans_le hR)).le hX
  _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

variable {x y z : U A}

@[simp] lemma mem_core : x ∈ core A R ↔ InCore R x := .rfl

lemma InCore.mono (hx : InCore R x) (hR : 0 < R) (hrs : R ≤ S) : InCore S x where
  norm_le := hx.norm_le.trans hrs
  le_dist ha := (one_div_le_one_div_of_le hR hrs).trans (hx.le_dist ha)

lemma core_mono (hR : 0 < R) (hrs : R ≤ S) : core A R ⊆ core A S :=
  fun _ hx => InCore.mono hx hR hrs

lemma dist_pos_puncture (x : U A) {a : ℂ} (ha : a ∈ A) :
    0 < dist (x : ℂ) a :=
  dist_pos.mpr fun he => x.prop (he.symm ▸ ha)

lemma mem_U_of_separated (hR : 0 < R) {z : ℂ}
    (h : ∀ a ∈ A, 1 / R ≤ dist z a) : z ∈ U A :=
  fun hz => (one_div_pos.mpr hR).not_ge ((h z hz).trans_eq (dist_self _))

lemma image_val_core (A : Finset ℂ) (hR : 0 < R) :
    Subtype.val '' core A R = closedBall 0 R ∩ ⋂ a ∈ A, {z | 1 / R ≤ dist z a} := by
  ext w
  simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.norm_le, fun _ => hw.le_dist⟩
  · rintro ⟨hn, hd⟩
    exact ⟨⟨w, mem_U_of_separated hR hd⟩, ⟨hn, fun {_} => hd _⟩, rfl⟩

lemma isCompact_core (A : Finset ℂ) (hR : 0 < R) :
    IsCompact (core A R) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_val_core A hR]
  exact (isCompact_closedBall ..).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))

lemma eventually_subset_core {K : Set (U A)} (hK : IsCompact K) :
    ∀ᶠ R in atTop, K ⊆ core A R := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_subtype_val.norm.continuousOn
  have hd : ∀ᶠ R in atTop, ∀ a ∈ A, ∀ y ∈ K, 1 / R ≤ dist (y : ℂ) a := by
    refine A.eventually_all.mpr fun a ha => ?_
    obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le'
      (continuous_subtype_val.dist continuous_const).continuousOn
      (fun y _ => dist_pos_puncture y ha)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 / d)] with R hR h y hy
    exact ((div_le_iff₀' hR).mpr ((div_le_iff₀ hd).mp h)).trans (hd' y hy)
  filter_upwards [eventually_ge_atTop B, hd] with R hR hd y hy
  exact ⟨(hB (mem_image_of_mem _ hy)).trans hR, fun ha => hd _ ha y hy⟩

lemma eventually_inCore (x : U A) : ∀ᶠ R in atTop, InCore R x := by
  filter_upwards [eventually_subset_core (K := {x}) isCompact_singleton]
    with R h using h (mem_singleton x)

lemma InCore.ball_subset (hx : InCore R x) : ball (x : ℂ) (1 / R) ⊆ U A :=
  fun _ hz h => (hx.le_dist h).not_gt (mem_ball'.mp hz)

lemma InCore.of_near (hx : InCore R x) {d : ℝ} (hxy : dist x y ≤ d)
    (hn : R + d ≤ S) (hd : 1 / S + d ≤ 1 / R) : InCore S y where
  norm_le := by
    calc
      _ ≤ ‖(x : ℂ)‖ + dist (x : ℂ) y := by
        rw [dist_comm, dist_eq_norm]
        exact norm_le_insert' ..
      _ ≤ R + d := add_le_add hx.norm_le hxy
      _ ≤ _ := hn
  le_dist {a} ha := by
    have h := hd.trans (hx.le_dist ha)
    change dist (x : ℂ) y ≤ d at hxy
    linarith [dist_triangle (x : ℂ) y a]

lemma InCore.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 2) : InCore (2 * R) y := by
  apply hx.of_near hxy
  · linarith [one_div_le_one_div_of_le one_pos hR]
  · rw [mul_comm 2, ← div_div]; linarith

lemma core_subset_interior (A : Finset ℂ) (hR : 0 < R) (hrs : R < S) :
    core A R ⊆ interior (core A S) := by
  intro x hx
  let d := min (S - R) (1 / R - 1 / S)
  have hd : 0 < d := lt_min (sub_pos.mpr hrs)
    (sub_pos.mpr (one_div_lt_one_div_of_lt hR hrs))
  refine mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x hd) fun y hy => ?_)
  exact InCore.of_near hx (mem_ball'.mp hy).le
    (le_sub_iff_add_le'.mp (min_le_left ..))
    (le_sub_iff_add_le'.mp (min_le_right ..))

lemma Edge.refl (hx : InCore R x) : Edge R x x := by
  refine ⟨hx, hx, ?_, ?_⟩ <;> intro _ _ <;> rw [dist_self] <;> positivity

lemma Edge.symm (h : Edge R x y) : Edge R y x :=
  ⟨h.target, h.source,
    fun ha => (dist_comm y x).trans_le (h.right ha),
    fun ha => (dist_comm y x).trans_le (h.left ha)⟩

lemma Edge.mono (h : Edge R x y) (hR : 0 < R) (hrs : R ≤ S) : Edge S x y :=
  ⟨h.source.mono hR hrs, h.target.mono hR hrs, h.left, h.right⟩

lemma Edge.of_dist (hx : InCore R x) (hy : InCore R y)
    (hxy : dist x y ≤ 1 / R / 2) : Edge R x y :=
  ⟨hx, hy,
    fun ha => hxy.trans (by gcongr; exact hx.le_dist ha),
    fun ha => hxy.trans (by gcongr; exact hy.le_dist ha)⟩

lemma Edge.of_close (hx : InCore R x) (hR : 1 ≤ R)
    (hxy : dist x y ≤ 1 / R / 4) : Edge (2 * R) x y := by
  have hr := one_pos.trans_le hR
  exact .of_dist (hx.mono hr (by linarith)) (hx.of_close hR (by
      linarith [one_div_pos.mpr hr]))
    (by rw [mul_comm 2, ← div_div]; linarith)

lemma isCompact_edges (A : Finset ℂ) (hR : 0 < R) :
    IsCompact {p : U A × U A | Edge R p.1 p.2} := by
  let K := core A R
  have heq : {p : U A × U A | Edge R p.1 p.2} = K ×ˢ K ∩ ⋂ a ∈ A,
      ({p | dist p.1 p.2 ≤ dist (p.1 : ℂ) a / 2} ∩ {p | dist p.1 p.2 ≤ dist (p.2 : ℂ) a / 2}) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter]
    exact ⟨fun h => ⟨⟨h.source, h.target⟩, fun _ ha => ⟨h.left ha, h.right ha⟩⟩,
      fun h => ⟨h.1.1, h.1.2, fun ha => (h.2 _ ha).1, fun ha => (h.2 _ ha).2⟩⟩
  rw [heq]
  refine ((isCompact_core A hR).prod (isCompact_core A hR)).inter_right ?_
  refine isClosed_iInter fun a => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  all_goals exact isClosed_le (continuous_fst.dist continuous_snd) (by fun_prop)

def bubble (x : U A) : Set ℂ :=
  ⋂ a ∈ A, ball (x : ℂ) (dist (x : ℂ) a)

lemma mem_bubble {t : ℂ} :
    t ∈ bubble x ↔ ∀ a ∈ A, dist (x : ℂ) t < dist (x : ℂ) a := by
  simp only [bubble, mem_iInter, mem_ball']

lemma isOpen_bubble (x : U A) : IsOpen (bubble x) :=
  isOpen_biInter_finset fun _ _ => isOpen_ball

lemma convex_bubble (x : U A) : Convex ℝ (bubble x) :=
  convex_iInter fun _ => convex_iInter fun _ => convex_ball ..

lemma self_mem_bubble (x : U A) : (x : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => (dist_self _).trans_lt (dist_pos_puncture x ha)

lemma bubble_subset (x : U A) : bubble x ⊆ U A :=
  fun _ ht ha => lt_irrefl _ (mem_bubble.mp ht _ ha)

lemma Edge.mem_bubble (h : Edge R x y) : (y : ℂ) ∈ bubble x :=
  Kernel.mem_bubble.mpr fun _ ha =>
    (h.left ha).trans_lt (half_lt_self (dist_pos_puncture x ha))

lemma Edge.segment_subset (h : Edge R x y) :
    segment ℝ (x : ℂ) y ⊆ U A :=
  ((convex_bubble x).segment_subset (self_mem_bubble x) h.mem_bubble).trans (bubble_subset x)

lemma Edge.direct_trans (h : Edge R x y) (g : Edge S y z) :
    (direct x y).trans (direct y z) = direct x z :=
  Curves.direct_trans (convex_bubble y) (bubble_subset y)
    h.symm.mem_bubble (self_mem_bubble y) g.mem_bubble

lemma Edge.segment_core (h : Edge R x y) {t : U A}
    (ht : (t : ℂ) ∈ segment ℝ (x : ℂ) y) : InCore (2 * R) t where
  norm_le := by
    have hx := h.source.norm_le
    have ht' : ‖(t : ℂ)‖ ≤ R :=
      mem_closedBall_zero_iff.mp ((convex_closedBall (0 : ℂ) R).segment_subset
        (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr h.target.norm_le) ht)
    linarith [norm_nonneg (x : ℂ)]
  le_dist {a} ha := by
    have hxt : dist (x : ℂ) t ≤ dist (x : ℂ) a / 2 :=
      mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist (x : ℂ) a / 2)).segment_subset
        (mem_closedBall_self (by positivity)) (mem_closedBall'.mpr (h.left ha)) ht)
    rw [mul_comm 2, ← div_div]
    linarith [dist_triangle (x : ℂ) t a, h.source.le_dist ha]

variable {n m : ℕ} {p : πpath x y}

lemma Short.source (hp : Short R n p) : InCore R x := by
  induction hp with
  | refl hx => exact hx
  | step _ _ ih => exact ih

lemma Short.target (hp : Short R n p) : InCore R y := by
  cases hp with
  | refl hx => exact hx
  | step _ h => exact h.target

lemma Edge.short (h : Edge R x y) : Short R 1 (direct x y) := by
  simpa only [refl_trans] using (Short.refl h.source).step h

lemma Short.trans (hp : Short R n p) {q : πpath y z} (hq : Short R m q) :
    Short R (n + m) (p.trans q) := by
  induction hq with
  | refl _ => simpa only [trans_refl, Nat.add_zero] using hp
  | step _ h ih =>
    rw [← trans_assoc, ← Nat.add_assoc]
    exact ih.step h

lemma Short.symm (hp : Short R n p) : Short R n p.symm := by
  induction hp with
  | refl hx => exact Short.refl hx
  | step _ h ih =>
    rw [πpath.symm_of_trans, direct_symm, Nat.add_comm]
    exact h.symm.short.trans ih

lemma Short.cast (hp : Short R n p) {x' y' : U A}
    (hx : x' = x) (hy : y' = y) : Short R n (p.cast hx hy) := by
  subst x' y'
  simpa using hp

lemma Short.mono_length (hp : Short R n p) (hnm : n ≤ m) : Short R m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih =>
    simpa only [direct_refl, trans_refl] using ih.step (Edge.refl hp.target)

lemma Short.mono_radius (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) : Short S n p := by
  induction hp with
  | refl hx => exact Short.refl (hx.mono hR hrs)
  | step _ h ih => exact ih.step (h.mono hR hrs)

lemma Short.mono (hp : Short R n p) (hR : 0 < R) (hrs : R ≤ S) (hnm : n ≤ m) : Short S m p :=
  (hp.mono_length hnm).mono_radius hR hrs

section

variable {B : Finset ℂ}

lemma InCore.inclusion (hx : InCore R x) (hAB : U A ⊆ U B) :
    InCore R (inclusion hAB x) :=
  let h : (B : Set ℂ) ⊆ A := compl_subset_compl.mp hAB
  ⟨hx.norm_le, fun ha => hx.le_dist (h ha)⟩

lemma Edge.inclusion (h : Edge R x y) (hAB : U A ⊆ U B) :
    Edge R (inclusion hAB x) (inclusion hAB y) :=
  let hh : (B : Set ℂ) ⊆ A := compl_subset_compl.mp hAB
  ⟨h.source.inclusion hAB, h.target.inclusion hAB,
    fun ha => h.left (hh ha), fun ha => h.right (hh ha)⟩

lemma Short.inclusion (hp : Short R n p) (hAB : U A ⊆ U B) :
    Short R n (p.map (.inclusion hAB)) := by
  induction hp with
  | refl hx => exact Short.refl (hx.inclusion hAB)
  | step _ h ih =>
    rw [πpath.map_trans, direct_inclusion hAB h.segment_subset]
    exact ih.step (h.inclusion hAB)

end

lemma iterate_unit (P : ℕ → unitInterval → Prop) (hn : 0 < n)
    (h₀ : P 0 0)
    (hstep : ∀ k < n, ∀ a b : unitInterval, a ≤ b → dist a b ≤ 1 / (n : ℝ) →
        P k a → P (k + 1) b) :
    P n 1 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let t (k : ℕ) (hk : k ≤ n) : unitInterval :=
    ⟨k / (n : ℝ), by positivity, (div_le_one hn').mpr (by exact_mod_cast hk)⟩
  have H (k : ℕ) (hk : k ≤ n) : P k (t k hk) := by
    induction k with
    | zero =>
      simpa [t] using h₀
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have he : (t k hk' : ℝ) ≤ t (k + 1) hk :=
        show (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n by gcongr; exact Nat.le_succ _
      refine hstep _ hk _ _ he ?_ (ih hk')
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr he)]
      dsimp [t]
      rw [← sub_div]
      simp
  simpa [t, hn'.ne'] using H n le_rfl

lemma short_of_motion {γ : Path x y} (hn : 0 < n)
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) → Edge R (γ s) (γ t)) :
    Short R n (mk γ) := by
  have H : Short R n (mk (γ.subpath 0 1)) := by
    refine iterate_unit (fun k t => Short R k (mk (γ.subpath 0 t))) hn ?_ ?_
    · rw [γ.subpath_self, mk_refl]
      exact Short.refl (h 0 0 (by rw [dist_self]; positivity)).source
    · intro k _ s t hst hd hk
      have heq : mk (γ.subpath s t) = direct (γ s) (γ t) := by
        refine eq_direct (convex_bubble (γ s)) (bubble_subset _) ?_
        intro b
        obtain ⟨u, hu, hu'⟩ := (γ.range_subpath_of_le s t hst).le (mem_range_self b)
        have hd' : dist s u ≤ dist s t := by
          rw [Subtype.dist_eq, Subtype.dist_eq]
          exact Real.dist_le_of_mem_uIcc left_mem_uIcc (Icc_subset_uIcc hu)
        rw [← hu']
        exact (h s u (hd'.trans hd)).mem_bubble
      have heq' : mk ((γ.subpath 0 s).trans (γ.subpath s t)) = mk (γ.subpath 0 t) :=
        eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
      rw [← heq', mk_trans, heq]
      exact hk.step (h s t hd)
  rw [γ.subpath_zero_one, mk_cast] at H
  simpa using H.cast γ.source.symm γ.target.symm

lemma exists_short_of_inCore {γ : Path x y} (hR : 0 < R)
    (h : ∀ t, InCore R (γ t)) : ∃ n, Short R n (mk γ) := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (1 / R / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n + 1, short_of_motion (by omega) ?_⟩
  intro s t hst
  exact .of_dist (h s) (h t) (hcont (hst.trans_lt (by simpa using hn))).le

lemma exists_short (p : πpath x y) :
    ∃ R, Geometry A R ∧ ∃ n, Short R n p := by
  induction p using πpath.ind with
  | mk γ =>
    obtain ⟨R, hR, h⟩ := ((eventually_geometry A).and
      (eventually_subset_core (isCompact_range γ.continuous))).exists
    exact ⟨R, hR, exists_short_of_inCore hR.pos fun t => h (mem_range_self t)⟩

lemma eventually_short (p : πpath x y) :
    ∀ᶠ R in atTop, Short R ⌈R⌉₊ p := by
  obtain ⟨S, hS, n, h⟩ := exists_short p
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop (n : ℝ)] with R hrs hn
  exact h.mono hS.pos hrs (Nat.cast_le.mp (hn.trans (Nat.le_ceil R)))

lemma eventually_short_nat (p : πpath x y) :
    ∀ᶠ n : ℕ in atTop, Short n n p := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_short p)

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Geometry

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_System
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

variable {A : Finset ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace System

open Path.Homotopic.Quotient

variable (s : System A ι) {x y z : U A} {R : ℝ}

theorem mul_symm (p : πpath x y) : s.T p * s.T p.symm = 1 := by
  rw [← s.trans, symm_trans, s.refl]

theorem symm_mul (p : πpath x y) : s.T p.symm * s.T p = 1 := by
  rw [← s.trans, trans_symm, s.refl]

theorem symm (p : πpath x y) : s.T p.symm = (s.T p)⁻¹ :=
  (inv_eq_right_inv (s.mul_symm p)).symm

def iso (p : πpath x y) : (Matrix ι ι ℂ)ˣ :=
  ⟨s.T p, s.T p.symm, s.mul_symm p, s.symm_mul p⟩

def forward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct x (toU A w))

def backward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct (toU A w) x)

theorem forward_mul_backward (x : U A) (w : ℂ) :
    s.forward x w * s.backward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.mul_symm (direct x (toU A w))

theorem backward_mul_forward (x : U A) (w : ℂ) :
    s.backward x w * s.forward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.symm_mul (direct x (toU A w))

@[simp] theorem forward_coe (x y : U A) : s.forward x y = s.T (direct x y) := by
  rw [forward, toU_coe]

@[simp] theorem backward_coe (x y : U A) : s.backward x y = s.T (direct y x) := by
  rw [backward, toU_coe]

theorem forward_center (x : U A) : AnalyticAt ℂ (s.forward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic x)

theorem backward_center (x : U A) : AnalyticAt ℂ (s.backward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic_rev x)

theorem analytic_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => s.T (direct (toU A p.1) (toU A p.2))) (x,y) := by
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      s.forward y p.2 * s.T (direct x y) * s.backward x p.1) (x,y) :=
    (((s.forward_center y).comp_of_eq analyticAt_snd rfl).op_mul analyticAt_const).op_mul
      ((s.backward_center x).comp_of_eq analyticAt_fst rfl)
  refine ha.congr ?_
  have ht : Tendsto (fun p : ℂ × ℂ => (toU A p.1, toU A p.2)) (𝓝 (x,y)) (𝓝 (x,y)) :=
    ((tendsto_toU x).comp (continuous_fst.continuousAt (x := ((x:ℂ),(y:ℂ))))).prodMk_nhds
      ((tendsto_toU y).comp (continuous_snd.continuousAt (x := ((x:ℂ),(y:ℂ)))))
  filter_upwards [ht.eventually (eventually_direct_square h)] with p hp
  rw [forward, ← s.trans, hp, s.trans, Matrix.mul_assoc,
    show s.T (direct x (toU A p.1)) * _ = 1 from s.forward_mul_backward x p.1, Matrix.mul_one]

theorem continuous_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ContinuousAt (fun p : U A × U A => s.T (direct p.1 p.2)) (x,y) := by
  have ht : ContinuousAt (fun p : U A × U A => ((p.1 : ℂ), (p.2 : ℂ))) (x,y) :=
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousAt
  refine ((s.analytic_direct h).continuousAt.comp_of_eq ht rfl).congr ?_
  exact .of_forall fun p => by simp only [Function.comp_apply]; rw [toU_coe, toU_coe]

theorem forward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.forward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.forward y w * s.T (direct x y)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans h)] with w hw
  rw [forward, forward, ← s.trans, hw]

theorem backward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.backward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.T (direct y x) * s.backward y w) := by
  rw [segment_symm] at h
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans_left h)] with w hw
  rw [backward, backward, ← s.trans, hw]

theorem analytic_forward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.forward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact ((s.forward_center y).op_mul analyticAt_const).congr (s.forward_germ (y := y) h).symm

theorem analytic_backward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.backward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact (analyticAt_const.op_mul (s.backward_center y)).congr (s.backward_germ (y := y) h).symm

def Control (R b : ℝ) : Prop :=
  ∀ ⦃x y : U A⦄, Edge R x y → ‖s.T (direct x y)‖ ≤ exp b

theorem exists_control (hR : 0 < R) : ∃ b : ℝ, 1 ≤ b ∧ s.Control R b := by
  have hc : ContinuousOn (fun p : U A × U A => s.T (direct p.1 p.2))
      {p | Edge R p.1 p.2} := by
    rintro ⟨x,y⟩ hp
    exact (s.continuous_direct (Edge.segment_subset hp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_edges A hR).bddAbove_image hc.norm
  refine ⟨max C 1, le_max_right .., fun x y h => ?_⟩
  exact (hC ⟨(x,y),h,rfl⟩).trans
    ((le_max_left ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

variable {s} {b : ℝ}

theorem Control.short (h : s.Control R b) {p : πpath x y} {n : ℕ}
    (hp : Short R n p) : ‖s.T p‖ ≤ exp (n * b) := by
  induction hp with
  | refl => simpa [s.refl] using opNorm_one_le
  | step _ he ih =>
    rw [s.trans, Nat.cast_add, add_mul, Nat.cast_one, one_mul,
      add_comm, Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h he) ih (norm_nonneg _) (Real.exp_nonneg _))

theorem Control.weaken (h : s.Control R b) {b' : ℝ} (hb : b ≤ b') :
    s.Control R b' :=
  fun _ _ he => (h he).trans (Real.exp_le_exp.mpr hb)

theorem Control.restrict (h : s.Control R b) {S : ℝ} (hS : 0 < S) (hle : S ≤ R) :
    s.Control S b :=
  fun _ _ he => h (he.mono hS hle)

end System

variable {z : ℕ → U A} {R δ : ℝ} {t i : ℕ}

open Path.Homotopic.Quotient

theorem path_step (z : ℕ → U A) (i : ℕ) :
    path (i+1) z = (path i z).trans (direct (z i) (z (i+1))) := by
  induction i generalizing z with
  | zero => simp [path]
  | succ i ih =>
    rw [path, ih, ← trans_assoc]
    rfl

theorem Chain.edge (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    Edge R (z i) (z (i+1)) :=
  .of_dist (hz.inCore hi.le) (hz.inCore hi) ((hz.dist_le hi).trans hδ)

theorem Chain.short (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i ≤ t) :
    Short R i (path i z) := by
  induction i with
  | zero => exact Short.refl (hz.inCore hi)
  | succ i ih =>
    rw [path_step]
    exact (ih (Nat.le_of_succ_le hi)).step (hz.edge hδ hi)

namespace System

variable (s : System A ι)

def along (z : ℕ → U A) (i : ℕ) (w : ℂ) : Matrix ι ι ℂ :=
  s.forward (z i) w * s.T (path i z)

theorem along_zero : s.along z 0 = s.forward (z 0) := by
  ext w
  simp [along, path, s.refl]

theorem along_germ (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    s.along z i =ᶠ[𝓝 (z (i+1) : ℂ)] s.along z (i+1) := by
  filter_upwards [s.forward_germ (hz.edge hδ hi).segment_subset] with w hw
  rw [along, along, hw, path_step, s.trans, Matrix.mul_assoc]

theorem analytic_along {w : ℂ} (h : segment ℝ (z i : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.along z i) w :=
  (s.analytic_forward h).op_mul analyticAt_const

end System

end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_System

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Parameters
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

def pathLen (D Y : ℝ) (t : ℕ) : ℕ :=
  t + 1 + ⌈D * Y^2⌉₊

structure Room (D X Y : ℝ) (t m h : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_X : 1 ≤ X
  Ylarge : 100 * D ≤ Y
  hlarge : 4 ≤ h
  cost : 4 * D * h ≤ m
  prec : 4 * X * m ≤ Y * h / 4
  degree : (t : ℝ) * ⌈D * h⌉₊ ≤ m / X
  testing : D * Y ≤ X^20
  charge : pathLen D Y t * (2 * (m / X^20)) ≤ h / 100
  length : pathLen D Y t + ⌈Y⌉₊ * pathLen D Y t ≤ ⌈X^20⌉₊

namespace Room
variable {D X Y : ℝ} {t m h : ℕ} (r : Room D X Y t m h)

section
include r

lemma one_le_Y : 1 ≤ Y := by linarith [r.one_le_D, r.Ylarge]
lemma Ypos : 0 < Y := one_pos.trans_le r.one_le_Y
lemma Dpos : 0 < D := one_pos.trans_le r.one_le_D
lemma Xpos : 0 < X := one_pos.trans_le r.one_le_X

lemma h_le_m : (h : ℝ) ≤ m :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show 1 ≤ 4 * D by linarith [r.one_le_D])).trans r.cost

lemma slope : 2 * (m / X^20) ≤ h / (D * Y) := by
  rw [le_div_iff₀' (mul_pos r.Dpos r.Ypos)]
  have hX := r.Xpos
  have hl : D * Y ≤ pathLen D Y t := calc
    _ ≤ D * Y^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ r.one_le_Y (by decide)) r.Dpos.le
    _ ≤ ⌈D * Y^2⌉₊ := Nat.le_ceil _
    _ ≤ _ := by unfold pathLen; exact_mod_cast Nat.le_add_left ..
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    (r.charge.trans (div_le_self (by positivity) (by norm_num)))

end

private lemma ceil2 {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)

lemma exists_room (hd : 1 ≤ D)
    (hx : 1000 * D * (t + 1) ≤ X) (hm : X^20 ≤ m) :
    ∃ Y h, Room D X Y t m h := by
  have hd' := zero_le_one.trans hd
  have hdx : 1000 * D ≤ X :=
    (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans hx
  have ht : (t : ℝ) + 1 ≤ X :=
    (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1000 * D by linarith only [hd])).trans hx
  have hx' : 1000 ≤ X := by linarith only [hdx, hd]
  have hx1 : 1 ≤ X := by linarith only [hx']
  have hx0 : 0 < X := one_pos.trans_le hx1
  have hxs : X ≤ m / X^2 := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ hx1 (by decide : 3 ≤ 20)).trans hm
  let h := ⌈m / X^2⌉₊
  have hl : m / X^2 ≤ h := Nat.le_ceil _
  have hh : 1000 ≤ (h : ℝ) := hx'.trans (hxs.trans hl)
  have maxcost : (t+1) * (4 * D * h) ≤ m / X := calc
    _ = (8 * D * (t+1)) * (h / 2) := by ring
    _ ≤ X * (m / X^2) := by
      have hh' : (h : ℝ) / 2 ≤ m / X^2 :=
        (div_le_iff₀' (by norm_num)).mpr (ceil2 (hx1.trans hxs))
      gcongr
      refine le_trans ?_ hx
      gcongr; norm_num
    _ = _ := by field_simp
  have hpow (k : ℕ) (hk : k ≠ 0) : 1000 ≤ X^k :=
    hx'.trans (le_self_pow₀ hx1 hk)
  have hdX : D ≤ X := by linarith only [hdx, hd]
  have hlen : (pathLen D (X^4) t : ℝ) ≤ X^10 := by
    rw [pathLen, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ X + (D * (X^4)^2 + 1) :=
        add_le_add ht (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ X^9 + (X * (X^4)^2 + X^9) := by
        exact add_le_add (le_self_pow₀ hx1 (by decide))
          (add_le_add (mul_le_mul_of_nonneg_right hdX (by positivity)) (one_le_pow₀ hx1))
      _ = 3 * X^9 := by ring
      _ ≤ X * X^9 := by gcongr; linarith only [hx']
      _ = X^10 := (pow_succ' ..).symm
  refine ⟨X^4, h, hd, hx1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show 100 * D ≤ X by linarith only [hdx, hd]).trans
      (le_self_pow₀ hx1 (by decide))
  · exact_mod_cast (by linarith only [hh] : 4 ≤ (h : ℝ))
  · exact (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
        (maxcost.trans (div_le_self (by positivity) hx1))
  · calc
      _ ≤ (X / 4) * X * m := by gcongr; linarith only [hx']
      _ = X^4 * (m / X^2) / 4 := by field_simp
      _ ≤ _ := by gcongr
  · have : (⌈D * h⌉₊ : ℝ) ≤ 4 * D * h :=
      (ceil2 (one_le_mul_of_one_le_of_one_le hd (by linarith only [hh]))).trans
        (by rw [mul_assoc]; gcongr; norm_num)
    refine le_trans ?_ maxcost
    gcongr; exact le_add_of_nonneg_right zero_le_one
  · calc
      _ ≤ X * X^4 := by gcongr
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by decide)
  · calc
      _ ≤ X^10 * ((X^8 / 100) * (m / X^20)) := by
        gcongr
        linarith only [hpow 8 (by decide)]
      _ = (m / X^2) / 100 := by field_simp
      _ ≤ _ := by gcongr
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul, ← one_add_mul]
    calc
      _ ≤ (1 + 2 * X^4) * X^10 := by
        gcongr
        exact ceil2 (one_le_pow₀ hx1)
      _ ≤ (X^6 * X^4) * X^10 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 3 * X^4 ≤ X^6 * X^4 := by
          gcongr; linarith only [hpow 6 (by decide)]
        linarith only [this, hpow 4 (by decide)]
      _ = X^20 := by ring
      _ ≤ _ := Nat.le_ceil _

end Room
end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Parameters

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Poly
noncomputable section

open Set

namespace OAI511378H1.Curves.Kernel

variable {M N T ι : Type*} {n m : ℕ}

namespace Poly

section

variable [AddCommGroup M] [Module ℂ M] {P Q : ℂ → M}
variable [AddCommGroup N] [Module ℂ N]
variable [AddCommGroup T] [Module ℂ T]

lemma congr (hP : Poly n P) (h : ∀ z, P z = Q z) : Poly n Q :=
  funext h ▸ hP

lemma zero : Poly n (fun _ => (0 : M)) :=
  ⟨fun _ => 0, by simp⟩

lemma add (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z + Q z) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  exact ⟨fun i => f i + g i, by simp_rw [hf, hg, smul_add, Finset.sum_add_distrib]; simp⟩

lemma map (hP : Poly n P) (f : M →ₗ[ℂ] N) :
    Poly n (fun z => f (P z)) := by
  obtain ⟨g, hg⟩ := hP
  exact ⟨fun i => f (g i), by simp [hg]⟩

lemma neg (hP : Poly n P) : Poly n (fun z => -P z) :=
  hP.map (-LinearMap.id)

lemma sub (hP : Poly n P) (hQ : Poly n Q) :
    Poly n (fun z => P z - Q z) := by
  simpa only [sub_eq_add_neg] using hP.add hQ.neg

lemma const_smul (a : ℂ) (hP : Poly n P) : Poly n (fun z => a • P z) :=
  hP.map (a • LinearMap.id)

lemma smul_const {p : ℂ → ℂ} (hp : Poly n p) (x : M) :
    Poly n (fun z => p z • x) :=
  hp.map (LinearMap.id.smulRight x)

lemma sum (s : Finset ι) {P : ι → ℂ → M}
    (h : ∀ i ∈ s, Poly n (P i)) : Poly n (fun z => ∑ i ∈ s, P i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (n := n) (M := M))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

lemma monomial {i : ℕ} (hi : i ≤ n) (x : M) :
    Poly n (fun z => z ^ i • x) :=
  ⟨fun j => if j = i then x else 0, by simp [smul_ite, hi]⟩

lemma const (x : M) : Poly n (fun _ => x) := by
  simpa using monomial (Nat.zero_le n) x

lemma zero_iff (P : ℂ → M) : Poly 0 P ↔ ∃ x, P = fun _ => x := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, funext (by simpa using hf)⟩
  · rintro ⟨x, rfl⟩; exact const x

lemma pow_id (n : ℕ) : Poly n (fun z => z ^ n) := by
  simpa using monomial (le_refl n) (1 : ℂ)

protected lemma id : Poly 1 (fun z => z) := by simpa using pow_id 1

lemma mono (hP : Poly n P) (hn : n ≤ m) : Poly m P := by
  obtain ⟨f, hf⟩ := hP
  exact (sum _ (fun i hi =>
    monomial ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn) (f i))).congr
    (fun z => (hf z).symm)

lemma bilinear {Q : ℂ → N} (hP : Poly n P) (hQ : Poly m Q)
    (b : M →ₗ[ℂ] N →ₗ[ℂ] T) :
    Poly (n + m) (fun z => b (P z) (Q z)) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  simp only [hf, hg, map_sum, LinearMap.sum_apply]
  refine sum _ fun j hj => sum _ fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  exact (monomial (Nat.add_le_add hi hj) (b (f i) (g j))).congr (by
    intro z; simp [pow_add, mul_smul]; exact smul_comm _ _ _)

lemma smul {p : ℂ → ℂ} (hp : Poly n p) (hP : Poly m P) :
    Poly (n + m) (fun z => p z • P z) :=
  hp.bilinear hP (LinearMap.lsmul ℂ M)

end

section

variable [Ring M] [Algebra ℂ M] {P Q : ℂ → M}

lemma mul (hP : Poly n P) (hQ : Poly m Q) :
    Poly (n + m) (fun z => P z * Q z) :=
  hP.bilinear hQ (LinearMap.mul ℂ M)

lemma const_mul (a : M) (hP : Poly n P) :
    Poly n (fun z => a * P z) :=
  hP.map (LinearMap.mul ℂ M a)

lemma mul_const (hP : Poly n P) (a : M) :
    Poly n (fun z => P z * a) :=
  hP.map ((LinearMap.mul ℂ M).flip a)

lemma pow (hP : Poly n P) (k : ℕ) :
    Poly (n * k) (fun z => P z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hP

end

section

variable [AddCommGroup M] [Module ℂ M] {P : ℂ → M}

lemma comp {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly m p) :
    Poly (n * m) (fun z => P (p z)) := by
  obtain ⟨f, hf⟩ := hP
  simp only [hf]
  refine sum _ fun i hi => ((hp.pow i).smul_const (f i)).mono ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [Nat.mul_comm n]
  gcongr

lemma comp_linear {p : ℂ → ℂ} (hP : Poly n P) (hp : Poly 1 p) :
    Poly n (fun z => P (p z)) := by
  simpa using hP.comp hp

lemma split (hP : Poly (n + 1) P) :
    ∃ Q, Poly n Q ∧ ∀ z : ℂ, z • Q z = P z - P 0 := by
  obtain ⟨f, hf⟩ := hP
  let Q (z : ℂ) := ∑ i ∈ Finset.range (n + 1), z ^ i • f (i + 1)
  have hd (z) : P z = z • Q z + f 0 := by
    rw [hf, Finset.sum_range_succ']
    simp [Q, pow_succ', Finset.smul_sum, mul_smul]
  exact ⟨Q, ⟨_, fun _ => rfl⟩, by simp [hd]⟩

lemma divide (hP : Poly n P) (a : ℂ) :
    ∃ Q, Poly (n - 1) Q ∧ ∀ z, (z - a) • Q z = P z - P a := by
  obtain ⟨Q, hQ, h⟩ := ((hP.comp_linear (Poly.id.add (const a))).mono
    (show n ≤ n - 1 + 1 by omega)).split
  exact ⟨_, hQ.comp_linear (Poly.id.sub (const a)), fun z => by simpa using h (z - a)⟩

end

open Polynomial

section

variable [Ring M] [Algebra ℂ M]

lemma eval_alg (p : M[X]) (hp : p.natDegree ≤ n) :
    Poly n (fun z => p.eval (algebraMap ℂ M z)) := by
  refine ⟨p.coeff, fun z => ?_⟩
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hp)]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, Algebra.commutes, map_pow]

lemma iff_eval_alg {P : ℂ → M} :
    Poly n P ↔ ∃ p : M[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval (algebraMap ℂ M z) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (f i),
      natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
    · exact fun i hi =>
        (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · intro z
      rw [hf, eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_monomial, Algebra.smul_def, Algebra.commutes, map_pow]
  · rintro ⟨p, hp, h⟩
    exact (eval_alg p hp).congr (fun z => (h z).symm)

end

lemma eval (p : ℂ[X]) (hp : p.natDegree ≤ n) : Poly n (fun z => p.eval z) :=
  eval_alg p hp

lemma iff_eval {P : ℂ → ℂ} :
    Poly n P ↔ ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, P z = p.eval z :=
  iff_eval_alg

section

variable [AddCommGroup M] [Module ℂ M]
variable [AddCommGroup N] [Module ℂ N]
variable {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]

lemma map_iff (f : M →ₗ[ℂ] N) (hf : Function.Injective f) (P : ℂ → M) :
    Poly n (fun z => f (P z)) ↔ Poly n P := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨fun h => (h.map g).congr (fun z => DFunLike.congr_fun hg (P z)), fun h => h.map f⟩

lemma pi_iff {P : ℂ → ∀ i, F i} :
    Poly n P ↔ ∀ i, Poly n (fun z => P z i) := by
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  choose f hf using h
  refine ⟨fun k i => f i k, fun z => funext fun i => ?_⟩
  simpa using hf i z

lemma separating_iff (f : ∀ i, M →ₗ[ℂ] F i)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y) {P : ℂ → M} :
    Poly n P ↔ ∀ i, Poly n (fun z => f i (P z)) := by
  rw [← map_iff (LinearMap.pi f) (fun x y h => hf x y (congrFun h)), pi_iff]
  rfl

lemma basis_iff (b : Module.Basis ι ℂ M) {P : ℂ → M} :
    Poly n P ↔ ∀ i, ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ z, b.repr (P z) i = p.eval z := by
  rw [separating_iff b.coord (fun _ _ h => b.repr.injective (Finsupp.ext h))]
  exact forall_congr' fun _ => iff_eval

lemma matrix_iff {κ : Type*} {P : ℂ → Matrix ι κ M} :
    Poly n P ↔ ∀ i j, Poly n (fun z => P z i j) := by
  refine (separating_iff
    (fun a : ι × κ => Matrix.entryLinearMap ℂ M a.1 a.2)
    (fun _ _ h => Matrix.ext fun i j => h (i,j))).trans ?_
  exact Prod.forall

lemma entry {κ : Type*} {P : ℂ → Matrix ι κ M}
    (hp : Poly n P) (i j) : Poly n (fun z => P z i j) :=
  matrix_iff.mp hp i j

end

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] {P : ℂ → M}

lemma mapCLM [NormedAddCommGroup N] [NormedSpace ℂ N] (hP : Poly n P)
    (f : M →L[ℂ] N) : Poly n (fun z => f (P z)) :=
  hP.map f.toLinearMap

lemma analyticAt (hP : Poly n P) (z : ℂ) : AnalyticAt ℂ P z := by
  obtain ⟨f, hf⟩ := hP
  rw [funext hf]
  exact Finset.analyticAt_fun_sum _ (fun _ _ => (analyticAt_id.pow _).smul analyticAt_const)

lemma analyticOnNhd (hP : Poly n P) (s : Set ℂ) :
    AnalyticOnNhd ℂ P s :=
  fun z _ => hP.analyticAt z

lemma differentiable (hP : Poly n P) : Differentiable ℂ P :=
  fun z => (hP.analyticAt z).differentiableAt

lemma continuous (hP : Poly n P) : Continuous P :=
  hP.differentiable.continuous

protected lemma deriv (hP : Poly n P) : Poly (n - 1) (deriv P) := by
  obtain ⟨f, hf⟩ := hP
  have h (z) : deriv P z =
      ∑ i ∈ Finset.range (n + 1), (↑i * z ^ (i - 1)) • f i := by
    rw [funext hf]
    exact (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i z).smul_const (f i))).deriv
  rw [funext h]
  refine sum _ fun i hi => ?_
  exact (((pow_id _).mono (Nat.sub_le_sub_right
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)).const_mul _).smul_const _

protected lemma iteratedDeriv (hP : Poly n P) (m : ℕ) :
    Poly (n - m) (iteratedDeriv m P) := by
  induction m with
  | zero => simpa
  | succ m ih => simpa only [iteratedDeriv_succ, Nat.sub_sub] using ih.deriv

lemma iteratedDeriv_eq_zero (hP : Poly n P) (hm : n < m) :
    iteratedDeriv m P = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have h := hP.iteratedDeriv m
    rw [Nat.sub_eq_zero_of_le (by omega), zero_iff] at h
    obtain ⟨x, hx⟩ := h
    rw [iteratedDeriv_succ, hx]
    ext z; simp

open Metric

lemma of_growth_exterior [CompleteSpace M] (hP : Differentiable ℂ P)
    {R C : ℝ} (h : ∀ z, R ≤ ‖z‖ → ‖P z‖ ≤ C * ‖z‖ ^ n) :
    Poly n P := by
  induction n generalizing P R C with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hP.continuous.norm.continuousOn
    have hb (z) : ‖P z‖ ≤ max C B := by
      rcases le_total R ‖z‖ with hz | hz
      · exact le_max_of_le_left (by simpa using h z hz)
      · exact le_max_of_le_right (hB ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩)
    rw [zero_iff]
    exact hP.exists_eq_const_of_bounded
      ((isBounded_closedBall (x := (0 : M))).subset
        (range_subset_iff.mpr fun z => mem_closedBall_zero_iff.mpr (hb z)))
  | succ n ih =>
    let Q := dslope P 0
    have hQ : Differentiable ℂ Q :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
    have he (z) : z • Q z = P z - P 0 := by simpa using sub_smul_dslope P 0 z
    have hp : Poly n Q := by
      refine ih hQ (R := max R 1) (C := C + ‖P 0‖) ?_
      intro z hz
      obtain ⟨hz, hz'⟩ := max_le_iff.mp hz
      apply le_of_mul_le_mul_left _ (one_pos.trans_le hz')
      rw [← norm_smul, he, mul_left_comm, ← pow_succ', add_mul]
      exact (norm_sub_le ..).trans (add_le_add (h z hz)
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')))
    rw [Nat.add_comm]
    exact ((Poly.id.smul hp).add (const (P 0))).congr fun z => by rw [he, sub_add_cancel]

lemma of_growth [CompleteSpace M] (hP : Differentiable ℂ P)
    {C : ℝ} (h : ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n) :
    Poly n P :=
  let hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  of_growth_exterior hP (R := 1) (C := C * 2 ^ n) fun z hz =>
    (h z).trans (by rw [mul_assoc, ← mul_pow]; gcongr; linarith)

lemma growth (hP : Poly n P) :
    ∃ C : ℝ, ∀ z, ‖P z‖ ≤ C * (1 + ‖z‖) ^ n := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖f i‖, fun z => ?_⟩
  rw [hf, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul, norm_pow, mul_comm]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

end

section

variable [AddCommGroup M] [Module ℂ M]

lemma iff_fin {P : ℂ → M} :
    Poly n P ↔ ∃ f : Fin (n + 1) → M, ∀ z, P z = ∑ i, z ^ i.val • f i := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f i, fun z => (hf z).trans
      (Fin.sum_univ_eq_sum_range (fun i => z ^ i • f i) (n + 1)).symm⟩
  · rintro ⟨f, hf⟩
    rw [funext hf]
    exact sum _ fun i _ => monomial (Nat.lt_succ_iff.mp i.isLt) (f i)

private def synth (n : ℕ) (g : ι → ℂ) : (Fin (n + 1) → M) →ₗ[ℂ] (ι → M) where
  toFun f i := ∑ j, (g i) ^ j.val • f j
  map_add' f f' := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable (M) in

def space (n : ℕ) (g : ι → ℂ) : Submodule ℂ (ι → M) :=
  (synth n g).range

instance [FiniteDimensional ℂ M] (n : ℕ) (g : ι → ℂ) :
    FiniteDimensional ℂ (space M n g) := by
  unfold space; infer_instance

lemma mem_space {g : ι → ℂ} {q : ι → M} :
    q ∈ space M n g ↔ ∃ P, Poly n P ∧ ∀ i, P (g i) = q i := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun z => ∑ j, z ^ j.val • f j, iff_fin.mpr ⟨f, fun _ => rfl⟩, fun _ => rfl⟩
  · rintro ⟨P, hp, h⟩
    obtain ⟨f, hf⟩ := iff_fin.mp hp
    exact ⟨f, funext fun i => (hf (g i)).symm.trans (h i)⟩

end

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma closed_space (n : ℕ) (g : ι → ℂ) :
    IsClosed (space M n g : Set (ι → M)) :=
  (space M n g).closed_of_finiteDimensional

lemma continuous_eval_space [TopologicalSpace ι] (n : ℕ) {g : ι → ℂ} (hg : Continuous g) :
    Continuous (fun p : space M n g × ι => p.1.val p.2) := by
  
  let L : (Fin (n + 1) → M) →ₗ[ℂ] space M n g := (synth n g).rangeRestrict
  obtain ⟨F, hF⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have he (q : space M n g) (i) :
      q.val i = ∑ j, g i ^ j.val • F q j :=
    congrArg (fun p : space M n g => p.val i) (DFunLike.congr_fun hF q).symm
  simp_rw [he]
  exact continuous_finsetSum _ (fun j _ =>
    ((hg.comp continuous_snd).pow _).smul
      ((continuous_apply j).comp (F.continuous_of_finiteDimensional.comp continuous_fst)))

end

end Poly

lemma seminorm_sum_le [AddCommGroup M] [Module ℂ M] (p : Seminorm ℂ M)
    (s : Finset ι) (f : ι → M) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (by gcongr)

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma continuous_seminorm (p : Seminorm ℂ M) : Continuous p := by
  let b := Module.finBasis ℂ M
  let g x := ∑ i, ‖b.coord i x‖ * p (b i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  have he : g 0 = 0 := by simp [g]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he ▸ hg.tendsto 0) (apply_nonneg p) (fun x => calc
      p x = p (∑ i, b.repr x i • b i) := congrArg p (b.sum_repr x).symm
      _ ≤ _ := (seminorm_sum_le p _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => map_smul_eq_mul ..))

lemma lower_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ p x := by
  let := FiniteDimensional.proper ℂ M
  have hpos (x : M) (hx : x ∈ Metric.sphere 0 1) : 0 < p x :=
    (apply_nonneg p x).lt_of_ne' (fun h => by simp [hp x h] at hx)
  obtain ⟨c, hc, h⟩ := (isCompact_sphere _ _).exists_forall_le'
    (continuous_seminorm p).continuousOn hpos
  refine ⟨c, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have h' := h ((‖x‖ : ℂ)⁻¹ • x) (by simp [norm_smul, hx'.ne'])
  rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx'.le] at h'
  exact (le_inv_mul_iff₀' hx').mp h'

lemma compact_seminorm {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (B : ℝ) :
    IsCompact {x | p x ≤ B} := by
  let := FiniteDimensional.proper ℂ M
  obtain ⟨c, hc, h⟩ := lower_seminorm hp
  exact (isCompact_closedBall 0 (B / c)).of_isClosed_subset
    (isClosed_le (continuous_seminorm p) continuous_const) fun x hx =>
      mem_closedBall_zero_iff.mpr ((le_div_iff₀' hc).mpr ((h x).trans hx))

end

namespace Extends

variable {A : Finset ℂ} {K K' : Set (U A)} {B B' : ℝ}

section
variable [AddCommGroup M] [Module ℂ M]

lemma mono {p : U A → Seminorm ℂ M} (h : Extends K p n B)
    (hK : K' ⊆ K) (hn : n ≤ m) (hB : B ≤ B') :
    Extends K' p m B' where
  sep hy := h.sep (hK hy)
  poly hy x :=
    let ⟨P, hp, he, hz⟩ := h.poly (hK hy) x
    ⟨P, hp.mono hn, he, fun z hz' =>
      (hz z (hK hz')).trans (mul_le_mul_of_nonneg_right hB (apply_nonneg _ _))⟩

lemma of_direct_bound {p : U A → Seminorm ℂ M}
    (hsep : ∀ y ∈ K, ∀ x, p y x = 0 → x = 0)
    (h : ∀ y ∈ K, ∀ z ∈ K, ∀ x, p z x ≤ B * p y x) :
    Extends K p n B where
  sep := hsep _
  poly hy x := ⟨_, Poly.const x, rfl, fun z hz => h _ hy z hz x⟩

lemma const {p : Seminorm ℂ M} (hp : ∀ x, p x = 0 → x = 0) (hB : 1 ≤ B) :
    Extends K (fun _ => p) n B :=
  of_direct_bound (fun _ _ => hp) fun _ _ _ _ x =>
    le_mul_of_one_le_left (apply_nonneg p x) hB

end

variable [NormedAddCommGroup M] [NormedSpace ℂ M]

lemma norm (hB : 1 ≤ B) :
    Extends K (fun _ => normSeminorm ℂ M) n B :=
  const (fun x (hx : ‖x‖ = 0) => norm_eq_zero.mp hx) hB

lemma uniform [FiniteDimensional ℂ M] {p : U A → Seminorm ℂ M}
    (h : Extends K p n B) (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ y ∈ K, ∀ x, ‖x‖ ≤ D * p y x := by
  let := isCompact_iff_compactSpace.mp hK
  let g : K → ℂ := fun y => y.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  let S := Poly.space M n g
  let T := {q : K → M | ∀ y, p y.val (q y) ≤ B}
  have hT : IsCompact T :=
    isCompact_pi_infinite fun y => compact_seminorm (h.sep y.prop) B
  have hST : IsCompact ((Subtype.val : S → K → M) ⁻¹' T) :=
    (Poly.closed_space _ _).isClosedEmbedding_subtypeVal.isCompact_preimage hT
  obtain ⟨D, hD⟩ := (hST.prod isCompact_univ).bddAbove_image
    (Poly.continuous_eval_space n hg).norm.continuousOn
  have hu (y) (hy : y ∈ K) (x : M) (hx : p y x = 1) : ‖x‖ ≤ D := by
    obtain ⟨P, hp, he, hP⟩ := h.poly hy x
    let q : S := ⟨_, Poly.mem_space.mpr ⟨P, hp, fun _ => rfl⟩⟩
    have hq : q.val ∈ T := fun z => (hP z z.prop).trans_eq (by rw [hx, mul_one])
    exact hD ⟨(q, ⟨y, hy⟩), ⟨hq, trivial⟩, congrArg (‖·‖) he⟩
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun y hy x => ?_⟩
  rcases (apply_nonneg (p y) x).eq_or_lt with hx | hx
  · simp [h.sep hy x hx.symm]
  have h' := hu y hy ((p y x : ℂ)⁻¹ • x) (by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne'])
  rw [norm_smul, norm_inv, Complex.norm_of_nonneg hx.le] at h'
  exact (inv_mul_le_iff₀' hx).mp (h'.trans (le_max_left ..))

end Extends

def PolyApprox [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d : ι → ℝ) (q : ι → M) : Prop :=
  ∃ P, Poly n P ∧ ∀ i, p i (q i - P (g i)) ≤ d i

namespace PolyApprox

section
variable [AddCommGroup M] [Module ℂ M]
variable {g : ι → ℂ} {p : ι → Seminorm ℂ M}
variable {d d' : ι → ℝ} {q q' : ι → M}

lemma mono (h : PolyApprox n g p d q) (hn : n ≤ m) (hd : d ≤ d') :
    PolyApprox m g p d' q :=
  let ⟨P, hp, hq⟩ := h
  ⟨P, hp.mono hn, fun i => (hq i).trans (hd i)⟩

lemma zero : PolyApprox n g p (fun _ => 0) (fun _ => 0) :=
  ⟨_, Poly.zero, fun _ => by simp⟩

lemma neg (h : PolyApprox n g p d q) :
    PolyApprox n g p d (fun i => -q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.neg, fun i => ?_⟩
  dsimp only
  rw [← neg_sub', map_neg_eq_map]
  exact hq i

lemma add (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i + q' i) := by
  obtain ⟨P, hp, hq⟩ := h
  obtain ⟨P', hp', hq'⟩ := h'
  refine ⟨_, hp.add hp', fun i => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (map_add_le_add ..).trans (add_le_add (hq i) (hq' i))

lemma sub (h : PolyApprox n g p d q) (h' : PolyApprox n g p d' q') :
    PolyApprox n g p (fun i => d i + d' i) (fun i => q i - q' i) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma smul (c : ℂ) (h : PolyApprox n g p d q) :
    PolyApprox n g p (fun i => ‖c‖ * d i) (fun i => c • q i) := by
  obtain ⟨P, hp, hq⟩ := h
  refine ⟨_, hp.const_smul c, fun i => ?_⟩
  dsimp only
  rw [← smul_sub, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)

lemma sum {κ : Type*} (s : Finset κ) {d : κ → ι → ℝ} {q : κ → ι → M}
    (h : ∀ k ∈ s, PolyApprox n g p (d k) (q k)) :
    PolyApprox n g p (fun i => ∑ k ∈ s, d k i) (fun i => ∑ k ∈ s, q k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

lemma convex [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (n) (g : ι → ℂ) (p : ι → Seminorm ℂ M) (d) :
    Convex ℝ {q | PolyApprox n g p d q} := by
  intro q hq q' hq' a b ha hb hab
  have h := (smul (a : ℂ) (show PolyApprox n g p d q from hq)).add (smul (b : ℂ) hq')
  have he (r : ℝ) (x : M) : (r : ℂ) • x = r • x := IsScalarTower.algebraMap_smul ℂ r x
  simp only [Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb, he,
    ← add_mul, hab, one_mul] at h
  exact h

end

open scoped Pointwise in
lemma isClosed [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    (n) (g : ι → ℂ) {p : ι → Seminorm ℂ M}
    (hp : ∀ i x, p i x = 0 → x = 0) (d) :
    IsClosed {q | PolyApprox n g p d q} := by
  let T := {q : ι → M | ∀ i, p i (q i) ≤ d i}
  have hT : IsCompact T := isCompact_pi_infinite fun i => compact_seminorm (hp i) _
  have he : {q | PolyApprox n g p d q} = T + (Poly.space M n g : Set (ι → M)) := by
    ext q
    constructor
    · rintro ⟨P, hP, h⟩
      let f (i) := P (g i)
      exact ⟨q - f, h, f, Poly.mem_space.mpr ⟨P, hP, fun _ => rfl⟩, sub_add_cancel ..⟩
    · rintro ⟨e, he, f, hf, rfl⟩
      obtain ⟨P, hP, h⟩ := Poly.mem_space.mp hf
      exact ⟨P, hP, fun i => by simpa [h] using he i⟩
  rw [he]
  exact (Poly.closed_space n g).add_left_of_isCompact hT

end PolyApprox

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Poly

section Mod_OAI_NumberTheory_Transcendence_Shared_InHull
section

namespace OAI511378H1
variable {E F G : Type*}

section
variable [AddCommGroup E] [Module ℂ E]

inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x

namespace InHull
variable {S S' : Set E} {s t : ℝ} {x : E}

theorem of_mem (hx : x ∈ S) : InHull S 1 x := by simpa using atom hx 1

theorem nonneg (h : InHull S s x) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | atom => exact norm_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
  | mono _ le ih => exact ih.trans le

theorem widen (h : InHull S s x) (hS : S ⊆ S') : InHull S' s x := by
  induction h with
  | zero => exact zero
  | atom hx a => exact atom (hS hx) a
  | add _ _ ih jh => exact ih.add jh
  | mono _ le ih => exact ih.mono le

theorem smul (h : InHull S s x) (a : ℂ) : InHull S (‖a‖ * s) (a • x) := by
  induction h with
  | zero => rw [mul_zero, smul_zero]; exact zero
  | atom hx b => rw [← norm_mul, smul_smul]; exact atom hx _
  | add _ _ ih jh => rw [mul_add, smul_add]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_left le (norm_nonneg _))

theorem neg (h : InHull S s x) : InHull S s (-x) := by simpa using h.smul (-1)

theorem smul_real [SMul ℝ E] [IsScalarTower ℝ ℂ E]
    (h : InHull S s x) (ht : 0 ≤ t) : InHull S (t * s) (t • x) := by
  rw [← IsScalarTower.algebraMap_smul ℂ t x]
  have := h.smul (t : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg ht] at this
  exact this

theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (s : ℝ) :
    Convex ℝ {x | InHull S s x} := by
  intro x hx y hy a b ha hb hab
  have := (smul_real hx ha).add (smul_real hy hb)
  rw [← add_mul, hab, one_mul] at this
  exact this

theorem sum {ι : Type*} {w : Finset ι} {r : ι → ℝ} {f : ι → E}
    (h : ∀ i ∈ w, InHull S (r i) (f i)) :
    InHull S (∑ i ∈ w, r i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i w hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mem_span (h : InHull S s x) : x ∈ Submodule.span ℂ S := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | atom hx a => exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | add _ _ ih jh => exact Submodule.add_mem _ ih jh
  | mono _ _ ih => exact ih

variable [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
  {T : Set F} {U : Set G}

theorem map_mul (h : InHull S s x) (f : E →ₗ[ℂ] F) (ht : 0 ≤ t)
    (hf : ∀ z ∈ S, InHull T t (f z)) :
    InHull T (s * t) (f x) := by
  induction h with
  | zero => rw [zero_mul, map_zero]; exact zero
  | atom hx a => rw [map_smul]; exact (hf _ hx).smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mono _ le ih => exact ih.mono (mul_le_mul_of_nonneg_right le ht)

theorem map (h : InHull S s x) (f : E →ₗ[ℂ] F)
    (hf : ∀ z ∈ S, f z ∈ T) : InHull T s (f x) := by
  simpa only [mul_one] using h.map_mul f zero_le_one (fun z hz => of_mem (hf z hz))

theorem map₂ {y : F} (h : InHull S s x) (k : InHull T t y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) : InHull U (s * t) (f x y) :=
  h.map_mul (f.flip y) k.nonneg (fun z hz => k.map (f z) (hf z hz))

theorem coefficients {ι : Type*} [Fintype ι] (h : InHull S s x)
    (v : ι → E) (hv : S ⊆ Set.range v) :
    ∃ c : ι → ℂ, ∑ i, ‖c i‖ ≤ s ∧ ∑ i, c i • v i = x := by
  classical
  induction h with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | atom hx a =>
    obtain ⟨i, rfl⟩ := hv hx
    exact ⟨fun j => if j = i then a else 0, by simp [apply_ite], by simp [ite_smul]⟩
  | add _ _ ih jh =>
    obtain ⟨c, hc, he⟩ := ih
    obtain ⟨d, hd, hf⟩ := jh
    refine ⟨fun i => c i + d i, ?_, by simp only [add_smul, Finset.sum_add_distrib, he, hf]⟩
    exact (Finset.sum_le_sum fun i _ => norm_add_le (c i) (d i)).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hc hd)
  | mono _ le ih =>
    obtain ⟨c, hc, he⟩ := ih
    exact ⟨c, hc.trans le, he⟩

end InHull
end

theorem InHull.norm_le [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {s t : ℝ} {x : E} (h : InHull S s x) (ht : 0 ≤ t)
    (hS : ∀ z ∈ S, ‖z‖ ≤ t) : ‖x‖ ≤ s * t := by
  induction h with
  | zero => simp
  | atom hx a =>
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hS _ hx) (norm_nonneg _)
  | add _ _ ih jh =>
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add ih jh)
  | mono _ le ih => exact ih.trans (mul_le_mul_of_nonneg_right le ht)

end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_Shared_InHull

section Mod_OAI_NumberTheory_Transcendence_Shared_HullApprox
section
namespace OAI511378H1

open Real (exp log)

variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)

namespace HullApprox
variable {S : Set E} {h p : ℝ} {x : E}

theorem norm_le (hx : HullApprox S h p x) : ‖x‖ ≤ exp h := hx.1

theorem mono (hx : HullApprox S h p x) {g q : ℝ} (hg : h ≤ g) (hq : q ≤ p) :
    HullApprox S g q x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  have hg' := Real.exp_le_exp.mpr hg
  exact ⟨hn.trans hg', y, hy.mono hg', hb.trans hg',
    he.trans (Real.exp_le_exp.mpr (sub_le_sub hg hq))⟩

theorem weaken (hx : HullApprox S h p x) {g : ℝ} (hg : h ≤ g) : HullApprox S g p x :=
  hx.mono hg le_rfl

theorem widen (hx : HullApprox S h p x) {T : Set E} (hst : S ⊆ T) :
    HullApprox T h p x := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨hn, y, hy.widen hst, hb, he⟩

theorem of_hull (hx : InHull S (exp h) x) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  ⟨hb, x, hx, hb, by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩

theorem zero : HullApprox S h p 0 :=
  of_hull (.mono .zero (Real.exp_pos _).le) (by rw [norm_zero]; exact (Real.exp_pos _).le)

theorem of_mem (hx : x ∈ S) (hh : 0 ≤ h) (hb : ‖x‖ ≤ exp h) :
    HullApprox S h p x :=
  of_hull ((InHull.of_mem hx).mono (Real.one_le_exp_iff.mpr hh)) hb

theorem sum_smul {ι : Type*} {s : Finset ι} {g : ι → ℝ} {f : ι → E} {c : ι → ℂ}
    (hf : ∀ i ∈ s, HullApprox S (g i) p (f i))
    (hc : ∑ i ∈ s, ‖c i‖ * exp (g i) ≤ exp h) :
    HullApprox S h p (∑ i ∈ s, c i • f i) := by
  choose! y hy hyb hye using fun i hi => (hf i hi).2
  have bd (z : ι → E) (b : ι → ℝ) (hz : ∀ i ∈ s, ‖z i‖ ≤ b i) :
      ‖∑ i ∈ s, c i • z i‖ ≤ ∑ i ∈ s, ‖c i‖ * b i := by
    exact norm_sum_le_of_le s fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hz i hi) (norm_nonneg _))
  refine ⟨(bd _ _ fun i hi => (hf i hi).1).trans hc, ∑ i ∈ s, c i • y i,
    (InHull.sum fun i hi => (hy i hi).smul _).mono hc, (bd _ _ hyb).trans hc, ?_⟩
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  refine (bd _ _ hye).trans ?_
  simp only [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

theorem smul (hx : HullApprox S h p x) {a : ℂ} {g : ℝ} (ha : ‖a‖ ≤ exp g) :
    HullApprox S (g + h) p (a • x) := by
  have hd : ∑ _ : Unit, ‖a‖ * exp h ≤ exp (g + h) := by
    rw [Real.exp_add]
    simpa using mul_le_mul_of_nonneg_right ha (Real.exp_pos h).le
  simpa using sum_smul (fun (_ : Unit) _ => hx) hd

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, HullApprox S h p (f i)) :
    HullApprox S (h + log s.card) p (∑ i ∈ s, f i) := by
  have hd : ∑ _ ∈ s, ‖(1 : ℂ)‖ * exp h ≤ exp (h + log s.card) := by
    rw [Real.exp_add, mul_comm (exp h)]
    simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_pos h).le
  simpa using sum_smul hf hd

theorem convex [SMul ℝ E] [IsScalarTower ℝ ℂ E] (S : Set E) (h p : ℝ) :
    Convex ℝ {x | HullApprox S h p x} := by
  intro x hx y hy a b ha hb hab
  have hz : ∀ i ∈ Finset.univ, HullApprox S h p (cond i x y) := by
    rintro (_|_) <;> intro <;> assumption
  have hd : ∑ i, ‖cond i (a : ℂ) (b : ℂ)‖ * exp h ≤ exp h := by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← add_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab, one_mul]
  have := sum_smul hz hd
  rw [Fintype.sum_bool] at this
  rw [← IsScalarTower.algebraMap_smul ℂ a x, ← IsScalarTower.algebraMap_smul ℂ b y]
  exact this

variable [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G]
  [NormedSpace ℂ G] {T : Set F} {U : Set G}

theorem map (hx : HullApprox S h p x) (f : E →ₗ[ℂ] F)
    (hle : ∀ z, ‖f z‖ ≤ ‖z‖) (hf : ∀ z ∈ S, f z ∈ T) :
    HullApprox T h p (f x) := by
  obtain ⟨hn, y, hy, hb, he⟩ := hx
  exact ⟨(hle _).trans hn, _, hy.map f hf, (hle _).trans hb,
    by rw [← map_sub]; exact (hle _).trans he⟩

theorem map₂ (hx : HullApprox S h p x) {g : ℝ} {y : F}
    (hy : HullApprox T g p y) (f : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hle : ∀ z w, ‖f z w‖ ≤ ‖z‖ * ‖w‖)
    (hf : ∀ z ∈ S, ∀ w ∈ T, f z w ∈ U) :
    HullApprox U (h + g + 1) p (f x y) := by
  obtain ⟨hn, a, ha, ha', he⟩ := hx
  obtain ⟨hm, b, hb, hb', hd⟩ := hy
  have hle' := Real.exp_le_exp.mpr (le_add_of_nonneg_right (a := h + g) zero_le_one)
  have bound {z w r t} (hz : ‖z‖ ≤ exp r) (hw : ‖w‖ ≤ exp t) :
      ‖f z w‖ ≤ exp (r + t) := by
    rw [Real.exp_add]
    exact (hle ..).trans (mul_le_mul hz hw (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨(bound hn hm).trans hle', _, (ha.map₂ hb f hf).mono
    (by rw [← Real.exp_add]; exact hle'), (bound ha' hb').trans hle', ?_⟩
  rw [← sub_add_sub_cancel (f x y) (f x b), ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  refine (norm_add_le ..).trans ((add_le_add (bound hn hd) (bound he hb')).trans ?_)
  rw [← add_sub_assoc, sub_add_eq_add_sub, add_sub_right_comm _ 1, Real.exp_add _ 1]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp 1) (Real.exp_pos (h + g - p)).le

end HullApprox
end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_Shared_HullApprox

section Mod_OAI_NumberTheory_Transcendence_Shared_HullInverse
section
namespace OAI511378H1

open Real (exp)
open scoped Pointwise

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {S : Set A} {x : A} {δ p : ℝ}

theorem HullApprox.inverse_one_sub [CompleteSpace A] (hx : HullApprox S (-δ) p x)
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit (1 - x) ∧ HullApprox (S ^ N) 4 p (Ring.inverse (1 - x)) := by
  have he : exp (-δ) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num)
      ((show (2 : ℝ) ≤ δ + 1 by linarith).trans (Real.add_one_le_exp _))
  obtain ⟨hx, y, hy, hn, hxy⟩ := hx
  have hu : IsUnit (1 - x) :=
    isUnit_one_sub_of_norm_lt_one ((hx.trans he).trans_lt (by norm_num))
  let a := Ring.inverse (1 - x)
  have ha : a = 1 + x * a := by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul]
    exact Ring.mul_inverse_cancel _ hu
  have hna : ‖a‖ ≤ 2 := by
    have hh : ‖a‖ ≤ 1 + 1/2 * ‖a‖ :=
      (congrArg norm ha).le.trans ((norm_add_le ..).trans (add_le_add hone
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hx.trans he) (norm_nonneg _)))))
    linarith
  have aux (n : ℕ) :
      ∃ z, InHull (S ^ n) 2 z ∧ ‖z‖ ≤ 2 ∧
        ‖a - z‖ ≤ 2 * exp (-p) + 2 * exp (n * -δ) := by
    induction n with
    | zero =>
      refine ⟨0, .mono .zero (by norm_num), by simp, ?_⟩
      simpa using hna.trans (le_add_of_nonneg_left (show 0 ≤ 2 * exp (-p) by positivity))
    | succ n ih =>
      obtain ⟨z, hz, hb, herr⟩ := ih
      have hyz : InHull (S ^ (n + 1)) (exp (-δ) * 2) (y * z) := by
        rw [pow_succ']
        exact hy.map₂ hz (LinearMap.mul ℂ A) (fun _ h _ k => Set.mul_mem_mul h k)
      have m1 : 1 + exp (-δ) * 2 ≤ 2 := by linarith only [he]
      refine ⟨1 + y * z,
        ((InHull.of_mem (Set.one_mem_pow hS)).add hyz).mono m1,
        (norm_add_le ..).trans ((add_le_add hone ((norm_mul_le ..).trans
          (mul_le_mul hn hb (norm_nonneg _) (Real.exp_pos _).le))).trans m1), ?_⟩
      rw [ha, add_sub_add_left_eq_sub, ← sub_add_sub_cancel (x * a) (y * a),
        ← sub_mul, ← mul_sub]
      have herr1 : ‖(x - y) * a‖ ≤ exp (-δ - p) * 2 :=
        (norm_mul_le ..).trans (mul_le_mul hxy hna (norm_nonneg _) (Real.exp_pos _).le)
      refine (norm_add_le ..).trans ((add_le_add herr1 ((norm_mul_le ..).trans
        (mul_le_mul hn herr (norm_nonneg _) (Real.exp_pos _).le))).trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-p)).le]
  obtain ⟨z, hz, hb, hez⟩ := aux N
  have big : 2 ≤ exp 4 := by linarith only [Real.add_one_le_exp 4]
  refine ⟨hu, hna.trans big, z, hz.mono big, hb.trans big, hez.trans ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, mul_neg]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 4) (Real.exp_pos (-p)).le,
    Real.exp_le_exp.mpr (neg_le_neg hN), Real.exp_pos (-p)]

theorem HullApprox.inverse_of_scaled [CompleteSpace A] {c : ℂ} (hc : c ≠ 0)
    {g : ℝ} (hb : ‖c‖ ≤ exp g) (hx : HullApprox S (-δ) p (1 - c • x))
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit x ∧ HullApprox (S ^ N) (g + 4) p (Ring.inverse x) := by
  have hh := hx.inverse_one_sub hδ hone hS hN
  rw [sub_sub_cancel] at hh
  have hu : IsUnit x := by
    have hc' := isUnit_iff_ne_zero.mpr hc
    rw [← inv_smul_smul₀ hc x, Algebra.smul_def]
    exact (hc'.inv.map _).mul hh.1
  have he : Ring.inverse x = c • Ring.inverse (c • x) := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu, mul_smul_comm, ← smul_mul_assoc,
      Ring.mul_inverse_cancel _ hh.1]
  exact ⟨hu, he.symm ▸ hh.2.smul hb⟩

end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_Shared_HullInverse

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Dominance
section

namespace OAI511378H1.Curves.Kernel.Packet
open Real (exp)
open scoped Pointwise

variable {A : Finset ℂ} {R X : ℝ} {h : ℕ} (P : Packet A R X h)
  {x y : U A}

structure Matches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : πpath x y → E) (z : E) : Prop where
  bound : ∀ p ∈ (P.w x y).support, ‖F p‖ ≤ exp (h / 100)
  error : ‖z - ∑ p ∈ (P.w x y).support, P.w x y p • F p‖ ≤ exp (-X * h / 2)

private theorem approx_of_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {ι : Type*} {s : Finset ι} {f : ι → E} {c : ι → ℂ} {z : E} {a b d p : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ exp a)
    (hS : ∀ i ∈ s, f i ∈ S)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (hz : ‖z - ∑ i ∈ s, c i • f i‖ ≤ exp (d - p))
    (hp : 1 ≤ p) (hb : b ≤ d) (hd : b + a ≤ d - 1) :
    HullApprox S d p z := by
  have hnorm : ‖∑ i ∈ s, c i • f i‖ ≤ exp (d - 1) := by
    refine (norm_sum_le_of_le s (fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)))).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hd
  refine ⟨?_, _, (InHull.sum fun i hi => InHull.atom (hS i hi) (c i)).mono
    (hc.trans (Real.exp_le_exp.mpr hb)), hnorm.trans (Real.exp_le_exp.mpr (by linarith)), hz⟩
  have diff := hz.trans (Real.exp_le_exp.mpr (sub_le_sub_left hp d))
  rw [← sub_add_cancel z (∑ i ∈ s, c i • f i)]
  refine (norm_add_le ..).trans ((add_le_add diff hnorm).trans ?_)
  calc
    _ ≤ exp (d - 1) * exp 1 := by
      simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp 1) (Real.exp_pos (d - 1)).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

variable {P}

theorem Matches.approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S) :
    HullApprox S (4 * overhead R * h) (X * h / 4) z := by
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  apply approx_of_sum hz.bound hS (P.mass x y)
  · exact hz.error.trans (Real.exp_le_exp.mpr (by linarith))
  all_goals linarith

theorem Matches.approx_off
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    HullApprox S (-(h / 2 : ℝ)) (X * h / 4)
      (F (direct x y) - (P.w x y (direct x y))⁻¹ • z) := by
  classical
  let d := direct x y
  let w := P.w x y
  let c := (w d)⁻¹
  let s := w.support.erase d
  have hwd : exp (-overhead R * h) ≤ ‖w d‖ := P.direct_lower hx hy hxy
  have hp := (Real.exp_pos _).trans_le hwd
  have hne : w d ≠ 0 := norm_pos_iff.mp hp
  have hc : ‖c‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  refine approx_of_sum (s := s) (c := fun p => -(c * w p)) (b := -(h : ℝ))
    (fun p hp => hz.bound p (Finset.mem_of_mem_erase hp))
    (fun p hp => hS p (Finset.mem_of_mem_erase hp)) ?_ ?_ (by linarith) (by linarith) (by linarith)
  · simp only [norm_neg, norm_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (P.off_direct hx hy hxy s (Finset.notMem_erase _ _)) (norm_nonneg _)).trans ?_
    apply le_of_eq
    rw [mul_comm, mul_assoc, ← norm_mul]
    change _ * ‖w d * (w d)⁻¹‖ = _
    rw [mul_inv_cancel₀ hne, norm_one, mul_one]
  · have hd : d ∈ w.support := Finsupp.mem_support_iff.mpr hne
    have e :
        c • (∑ p ∈ w.support, w p • F p) =
          F d + c • (∑ p ∈ s, w p • F p) := by
      rw [← Finset.add_sum_erase _ _ hd, smul_add, smul_smul]
      dsimp only [c]
      rw [inv_mul_cancel₀ hne, one_smul]
    change ‖F d - c • z - _‖ ≤ _
    simp only [neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum]
    rw [sub_neg_eq_add, sub_add_eq_add_sub, ← e, ← smul_sub]
    refine (norm_smul_le ..).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul hc hz.error (norm_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))

theorem Matches.approx_inv
    {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R)
    (hone : ‖(1 : E)‖ ≤ 1) (hd : F (direct x y) = 1) :
    IsUnit z ∧ HullApprox (S ^ ⌈X⌉₊) (4 * overhead R * h) (X * h / 4)
      (Ring.inverse z) := by
  have hwd := P.direct_lower hx hy hxy
  have hne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hwd)
  have h1 : 1 ∈ S := hd ▸ hS _ (Finsupp.mem_support_iff.mpr hne)
  have hc : ‖(P.w x y (direct x y))⁻¹‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : X * h / 4 ≤ ⌈X⌉₊ * (h / 2 : ℝ) := by
    have hx : 0 ≤ X := by linarith
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil X) (Nat.cast_nonneg' (α := ℝ) h)
    linarith [mul_nonneg hx (Nat.cast_nonneg' (α := ℝ) h)]
  have off := hz.approx_off hR hX hh hS hx hy hxy
  rw [hd] at off
  obtain ⟨hu, hm⟩ := off.inverse_of_scaled (inv_ne_zero hne) hc (by linarith) hone h1 hn
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  exact ⟨hu, hm.weaken (by linarith)⟩

end OAI511378H1.Curves.Kernel.Packet
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Dominance

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Localization
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open scoped Pointwise

variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z w : U A} {R X Y : ℝ} {t m h : ℕ}

namespace System
variable (s : System A ι)

def atoms (R : ℝ) (n : ℕ) (x y : U A) : Set (Matrix ι ι ℂ) :=
  {g | ∃ p : πpath x y, Short R n p ∧ g = s.T p}

lemma mul_atoms {i j k : ℕ} (hk : i + j ≤ k) :
    ∀ a ∈ s.atoms R j y z, ∀ b ∈ s.atoms R i x y, a * b ∈ s.atoms R k x z := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  exact ⟨_, (hp.trans hq).mono_length hk, (s.trans ..).symm⟩

lemma atoms_pow (hx : InCore R x) (i k : ℕ) :
    s.atoms R i x x ^ k ⊆ s.atoms R (k*i) x x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact fun a ha => ⟨_, .refl hx, (show a = 1 from ha).trans (s.refl _).symm⟩
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul]
    exact Set.mul_subset_iff.mpr fun a ha b hb => s.mul_atoms le_rfl a ha b (ih hb)

lemma backward_test (x : U A) (hY : 0 ≤ Y)
    (hs : s.Control (testRadius R Y) (h / (overhead R * Y))) :
    Test R Y h (fun _ => normSeminorm ℂ _) (fun y (p : πpath x y) => s.T p.symm) where
  extn := .norm (Real.one_le_exp (by positivity))
  analytic {y} p := by
    simp only [πpath.symm_of_trans, direct_symm, s.trans]
    exact analyticAt_const.op_mul (s.backward_center y)
  growth hp := (hs.short hp.symm).trans <| Real.exp_le_exp.mpr (by
    rw [← mul_div_assoc]; exact le_add_of_nonneg_left (by positivity))

structure BackwardGauge (R X : ℝ) (t m : ℕ) (x : U A) where
  
  P : ℂ → Matrix ι ι ℂ
  d : ℕ
  poly : Poly d P
  degree : (t : ℝ) * d ≤ m / X
  
  L : ℕ
  J : ℕ
  length : L + J ≤ ⌈X^20⌉₊
  raw {y w : U A} {p : πpath y w} :
    Short R (t+1) p → ‖s.T p‖ ≤ exp m
  localize {y w : U A} {p : πpath y w} :
    Short R (t+1) p →
      HullApprox (s.atoms R L y x) m (4 * X * m) (P w * s.T p)
  invert {w : U A} :
    Edge R x w → dist x w ≤ 1 / overhead R →
      IsUnit (P w * s.forward x w) ∧
      HullApprox (s.atoms R J x x) m (4 * X * m) (P w * s.forward x w)⁻¹

lemma exists_backwardGauge [KernelClaim]
    (hg : Geometry A R)
    (hx : InCore R x)
    (hl : 1000 * overhead R * (t + 1) ≤ X)
    (hm : X^20 ≤ m)
    (hs : s.Control (exp (X^20)) (2 * (m / X^20))) :
    Nonempty (s.BackwardGauge R X t m x) := by
  obtain ⟨Y,h,r⟩ := Room.exists_room (hg.one_le.trans (overhead_ge hg.one_le)) hl hm
  obtain ⟨K⟩ := KernelClaim.packet hg r.one_le_Y r.hlarge
  have ht := hs.restrict (testRadius_pos R Y) (Real.exp_le_exp.mpr r.testing)
  obtain ⟨P,hp,_,herr⟩ :=
    K.localize hx (s.backward_test x r.Ypos.le (ht.weaken r.slope))
  let L := pathLen (overhead R) Y t
  have bound {y w : U A} {p : πpath y w} (hshort : Short R L p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    ((ht.restrict hg.pos (testRadius_ge hg.one_le r.one_le_Y)).short hshort).trans
      (Real.exp_le_exp.mpr r.charge)
  have lite {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    bound (hshort.mono_length (Nat.le_add_right ..))
  have short {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      Short R L (p.trans q.symm) :=
    hshort.trans (K.short hq).symm
  have atom {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      s.T (p.trans q.symm) ∈ s.atoms R L y x :=
    ⟨_, short hshort q hq, rfl⟩
  have packet {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      K.Matches (fun q : πpath x w => s.T (p.trans q.symm)) (P w * s.T p) := by
    refine ⟨fun q hq => bound (short hshort q hq), ?_⟩
    simp only [s.trans, ← Matrix.smul_mul, ← Matrix.sum_mul, ← Matrix.sub_mul]
    refine (norm_mul_le ..).trans ((mul_le_mul (herr w hshort.target)
      (lite hshort) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith only [hh, mul_le_mul_of_nonneg_right r.one_le_Y hh]
  refine ⟨P, _, hp, r.degree, L, _, r.length, ?_, ?_, ?_⟩
  · exact fun hshort => (lite hshort).trans (Real.exp_le_exp.mpr
      ((div_le_self (by positivity) (by norm_num)).trans r.h_le_m))
  · exact fun hshort => ((packet hshort).approx r.one_le_D r.Ylarge r.hlarge
      (atom hshort)).mono r.cost r.prec
  · intro w hw hd
    have hshort := hw.short.mono_length (Nat.le_add_left _ t)
    obtain ⟨hu, ha⟩ := (packet hshort).approx_inv r.one_le_D r.Ylarge r.hlarge
      (atom hshort) hx hw.target hd opNorm_one_le
      (by rw [Path.Homotopic.Quotient.trans_symm, s.refl])
    rw [s.forward_coe, nonsing_inv_eq_ringInverse]
    exact ⟨hu, (ha.widen (s.atoms_pow hx L _)).mono r.cost r.prec⟩

end System
end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Localization

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Tau
noncomputable section

namespace OAI511378H1

open Real (exp log)
open MatrixApprox

theorem norm_natCast_choose_le {R : Type*} [NormedField R] (j i : ℕ) :
    ‖(j.choose i : R)‖ ≤ exp j := by
  calc
    _ ≤ (j.choose i : ℝ) := by simpa using (norm_nsmul_le (a := (1 : R)) (n := j.choose i))
    _ ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j := by
      rw [← mul_one (j : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _

theorem translateMat_small {R : Type*} [NormedField R] {a : R} {h : ℝ}
    (m n : ℕ) (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    MatSmall ((1 + h) * n) (translateMat m n a) := by
  intro i j
  rw [translateMat_apply, norm_mul, norm_pow]
  have hj := j.isLt.le
  refine (mul_le_mul (norm_natCast_choose_le ..) (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, add_mul, one_mul, mul_comm h]
  exact add_le_add (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans hj)) hh)

namespace Curves.Continuation

theorem le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)

theorem tau_zero {R : Type*} [CommRing R] (m : ℕ) (z : ℕ → R) :
    tau m 0 z = (1 : Matrix (Fin m) (Fin m) R) := rfl

theorem tau_succ {R : Type*} [CommRing R] (m t : ℕ) (z : ℕ → R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0) := rfl

theorem map_tau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m t : ℕ) (z : ℕ → R) :
    (tau m t z).map f = tau m t (fun i => f (z i)) := by
  induction t generalizing z with
  | zero => rw [tau_zero, tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ, tau_succ, Matrix.map_mul, ih, ← translateMat_map, map_sub]

theorem tau_small {R : Type*} [NormedField R] (m t : ℕ) (z : ℕ → R)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    MatSmall ((4 + 2*h) * len m t) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    rw [tau_zero]
    exact MatSmall.one.mono (by positivity)
  | succ t ih =>
    rw [tau_succ]
    refine ((ih (fun i => z (i+1)) (fun i hi => hz _ (Nat.succ_lt_succ hi))).mul
      (translateMat_small _ _ hh (hz 0 (Nat.zero_lt_succ _)))).mono ?_
    rw [Fintype.card_fin, len, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [Real.log_le_self (Nat.cast_nonneg (len m t))]

end Curves.Continuation
end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Tau

section Mod_OAI_NumberTheory_Transcendence_Shared_TaylorShift
noncomputable section
namespace OAI511378H1

open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {x y : ℂ} {r : ℝ}

def tcoeff (f : ℂ → E) (x : ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f x

open Filter Topology

theorem tcoeff_congr {g : ℂ → E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    tcoeff f x n = tcoeff g x n := by
  rw [tcoeff, tcoeff, h.iteratedDeriv_eq]

variable [CompleteSpace E]

theorem hasSum_tcoeff_shift (hf : DifferentiableOn ℂ f (ball x r))
    (hy : y ∈ ball x r) (i : ℕ) :
    HasSum (fun j => ((j.choose i : ℂ) * (y - x) ^ (j - i)) • tcoeff f x j)
      (tcoeff f y i) := by
  have hd : DifferentiableOn ℂ (iteratedDeriv i f) (ball x r) := by
    intro z hz
    refine AnalyticAt.differentiableAt ?_ |>.differentiableWithinAt
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hf.analyticAt (isOpen_ball.mem_nhds hz)
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine (hasSum_nat_add_iff' i).mp ?_
  rw [Finset.sum_eq_zero (by
    intro j hj; rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero,
      zero_mul, zero_smul]), sub_zero]
  refine ((Complex.hasSum_taylorSeries_on_ball hd hy).const_smul (i.factorial : ℂ)⁻¹).congr_fun ?_
  intro j
  simp only [Nat.add_sub_cancel, tcoeff, iteratedDeriv_eq_iterate, smul_smul,
    Function.iterate_add_apply]
  congr 1
  have hn (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hn]
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  simp only [Nat.cast_mul]
  ring

theorem norm_tcoeff_le (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball x r))
    {C : ℝ} (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖tcoeff f x n‖ ≤ C / r ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  rw [tcoeff, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀]
  · rwa [← mul_div_assoc]
  exact_mod_cast n.factorial_pos

end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_Shared_TaylorShift

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Accuracy
section

namespace OAI511378H1.Curves.Continuation
open Real (exp)
open Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}

structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h

theorem OnDisk.tcoeff {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f) (i : ℕ) :
    ‖tcoeff f x i‖ ≤ exp (h + i*k) := by
  have := norm_tcoeff_le (Real.exp_pos _) hf.diff hf.bound i
  rwa [← Real.exp_nat_mul, mul_neg, ← Real.exp_sub, sub_neg_eq_add] at this

private theorem shift_error (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • tcoeff f x j‖ ≤
      exp (h - 500*k*n) * 2 := by
  have hy : y ∈ ball x (exp (-k)) := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hs := (hasSum_nat_add_iff' (2*n)).mpr
    (hasSum_tcoeff_shift hf.diff.differentiableOn hy i)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [translateMat_apply]
  have hneg : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (hneg.trans_lt (by norm_num))
  have hg' : (1 - exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine le_trans (hs.norm_le_of_bounded (hg.mul_left (exp (h - 500*k*n))) ?_)
    (mul_le_mul_of_nonneg_left hg' (Real.exp_pos _).le)
  intro j
  have hi := i.isLt
  have hw : ‖y - x‖ ^ (j + 2*n - i) ≤ exp (-1000*k) ^ (j+n) :=
    (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith)) (by omega))
  rw [norm_smul, norm_mul, norm_pow]
  refine le_trans (mul_le_mul
    (mul_le_mul (norm_natCast_choose_le ..) hw (by positivity) (Real.exp_pos _).le)
    (hf.tcoeff _) (norm_nonneg _) (by positivity)) ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  have hj := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)
  have hn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  linarith

private theorem shift_step (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) {v : Fin (2*n) → E}
    (hv : ∀ j, ‖tcoeff f x j.val - v j‖ ≤ exp (h - 100*k*(2*n : ℕ)))
    (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • v j‖ ≤
      exp (h - 100*k*n) := by
  have hmat := translateMat_small n (2*n) le_rfl
    (hd.trans (Real.exp_le_exp.mpr (show -1000*k ≤ 0 by linarith)))
  rw [add_zero, one_mul] at hmat
  let f₀ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • tcoeff f x j
  let f₁ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • v j
  have hh :
      ‖∑ j, f₀ j - ∑ j, f₁ j‖ ≤
        (2*n : ℕ) * (exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ))) := by
    have hj (j) : ‖f₀ j - f₁ j‖ ≤ exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ)) := by
      dsimp only [f₀, f₁]
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hmat i j) (hv j) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Finset.sum_sub_distrib]
    simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
  rw [← sub_add_sub_cancel (tcoeff f y i) (∑ j, f₀ j)]
  refine (norm_add_le ..).trans ((add_le_add (shift_error hk hf hd i) hh).trans ?_)
  push_cast
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  have hkn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  have ht : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (h - 100*k*n - 1) + exp (h - 100*k*n - 1) := by
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
      · have hn' : (2 * n : ℝ) ≤ exp (2 * n) := by
          linarith only [Real.add_one_le_exp (2 * n)]
        refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
    _ ≤ _ := by
      rw [← mul_two]
      refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, sub_add_cancel]

structure Trail (k h : ℝ) (t : ℕ) (z : ℕ → ℂ) (f : ℕ → ℂ → E) : Prop where
  disk : ∀ i ≤ t, OnDisk k h (z i) (f i)
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)

variable {h : ℝ} {t : ℕ} {z : ℕ → ℂ} {f : ℕ → ℂ → E}

theorem Trail.acc_of_input (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) {v : Fin (len m t) → E}
    (hv : ∀ j, ‖tcoeff (f 0) (z 0) j.val - v j‖ ≤ exp (h - 100*k*len m t))
    (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • v j‖ ≤
      exp (h - 100*k*m) := by
  induction t generalizing z f with
  | zero =>
    change ‖tcoeff (f 0) (z 0) i -
      ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j‖ ≤ _
    have hsum : (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j) = v i := by
      rw [Finset.sum_eq_single i]
      · simp [Matrix.one_apply]
      · intro j _ hji; simp [Matrix.one_apply, Ne.symm hji]
      · simp
    rw [hsum]; simpa [len] using hv i
  | succ t ih =>
    have hF : Trail k h t (fun j => z (j+1)) (fun j => f (j+1)) :=
      ⟨fun j hj => hf.disk _ (by omega), fun j hj => hf.step _ (by omega),
        fun j hj => hf.germ _ (by omega)⟩
    let w := fun j => ∑ l, translateMat (len m t) (len m (t+1)) (z 1-z 0) j l • v l
    have hw (j) : ‖tcoeff (f 1) (z 1) j.val - w j‖ ≤ exp (h - 100*k*len m t) := by
      rw [← tcoeff_congr (hf.germ 0 (by omega))]
      exact shift_step hk (hf.disk 0 (by omega)) (hf.step 0 (by omega)) hv j
    simp only [tau_succ, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    exact ih hF hw

theorem Trail.acc (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • tcoeff (f 0) (z 0) j‖ ≤
      exp (h - 100*k*m) :=
  hf.acc_of_input hk m (fun _ => by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) _

omit [CompleteSpace E] in
theorem Trail.monomial (hf : Trail k h t z f) (hk : 1 ≤ k)
    (a : ℂ) (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (j : ℕ) :
    Trail k (j * (k+1) + h) t z (fun i w => (w-a)^j • f i w) := by
  refine ⟨fun i hi => ⟨?_, ?_⟩, hf.step,
    fun i hi => (hf.germ i hi).mono fun _ he => congrArg (_ • ·) he⟩
  · exact ((differentiable_id.sub_const a).pow j).diffContOnCl.smul (hf.disk i hi).diff
  intro w hw
  have hwa : ‖w - a‖ ≤ exp (k+1) := by
    rw [← sub_add_sub_cancel w (z i) a]
    rw [mem_sphere, dist_eq_norm] at hw
    refine (norm_add_le ..).trans ((add_le_add
      (hw.le.trans (Real.exp_le_exp.mpr (show -k ≤ k by linarith))) (ha i hi)).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  rw [norm_smul, norm_pow, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwa _) ((hf.disk i hi).bound w hw)
    (norm_nonneg _) (by positivity)

end OAI511378H1.Curves.Continuation
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Accuracy

section Mod_OAI_NumberTheory_Transcendence_Basic
namespace OAI511378H1

noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI511378H1
end Mod_OAI_NumberTheory_Transcendence_Basic

section Mod_OAI_NumberTheory_Transcendence_AffineSol
section

namespace OAI511378H1

variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]

structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r

namespace Sol

variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl

instance : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom

@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r

theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]

theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h

@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl

@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl

def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩

@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl

def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl

@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl

def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩

@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl

def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩

@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl

def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩

@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl

section Topology
open Topology
variable [TopologicalSpace L]

instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance

theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space

theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _

end Topology

open TensorProduct

section Tensor

variable [Algebra R S] {σ : S →+* L}

def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight

@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl

noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)

@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a

noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext; intro v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro v; simp

noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | zero => simp only [map_zero]; exact continuous_const
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)

end Tensor

end Sol
end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_AffineSol

section Mod_OAI_NumberTheory_Transcendence_Curves_Cover_Defs
section
noncomputable section

namespace OAI511378H1.Curves

open Polynomial

structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

def R : Type := Localization.Away L.d

instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))

instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d

instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance

def t : L.R := algebraMap k[X] L.R X

variable {M : Type*} [CommRing M] (ι : k →+* M)

def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩

@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp

variable {ι}

theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f

theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this

theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p

def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset

theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]

def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩

def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩

end Line

structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]

namespace Cover
variable {L : Line k}

instance (A : Cover L) : CommRing A.carrier := A.ring
instance (A : Cover L) : Algebra L.R A.carrier := A.alg
instance (A : Cover L) : Algebra k[X] A.carrier := A.poly
instance (A : Cover L) : Algebra k A.carrier := A.base
instance (A : Cover L) : IsScalarTower k[X] L.R A.carrier := A.towerPoly
instance (A : Cover L) : IsScalarTower k L.R A.carrier := A.tower
instance (A : Cover L) : Module.Finite L.R A.carrier := A.finite
instance (A : Cover L) : Algebra.Etale L.R A.carrier := A.etale
instance : CoeSort (Cover L) Type := ⟨carrier⟩

variable (A : Cover L)

instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]

instance : Module.Free L.R A := by infer_instance

def deg : ℕ := Module.finrank L.R A

def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _

def t : A := algebraMap L.R A L.t

theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm

variable {M : Type*} [CommRing M]

abbrev Pt (ι : k →+* M) := Sol ι A

def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t

abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}

def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)

theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)

theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero

theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _

variable {A} {B : Cover L}

def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)

@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl

@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]

theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _

def unit (L : Line k) : Cover L where carrier := L.R

def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz

def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }

variable (A) {ι : k →+* M}

def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cover

end OAI511378H1.Curves
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Cover_Defs

section Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_Space
section
noncomputable section

namespace OAI511378H1.MumfordTate.L

open Curves
open Matrix
open Path.Homotopic.Quotient

open Polynomial in

structure Base where
  line : Line ℚ
  sep : line.d.Separable
  shape : ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ line.d = X * Q.map (algebraMap ℤ ℚ)
  card : 2 ≤ (line.poles (algebraMap ℚ ℂ)).card
  a : ℚ
  pos : 0 < a
  small : 10 * a ≤ 1
  clear : ∀ z ∈ line.poles (algebraMap ℚ ℂ), z ≠ 0 → 10 * (a:ℝ) < ‖z‖

namespace Base

variable (B : Base)

abbrev poles : Finset ℂ := B.line.poles (algebraMap ℚ ℂ)

abbrev plane : Set ℂ := U B.poles

lemma pos_real : 0 < (B.a:ℝ) := by exact_mod_cast B.pos

lemma norm_a : ‖(B.a:ℂ)‖ = (B.a:ℝ) := by
  simp [abs_of_pos B.pos_real]

lemma zero_mem : (0:ℂ) ∈ B.poles := by
  obtain ⟨Q, -, hd⟩ := B.shape
  rw [poles, B.line.mem_poles, hd, Polynomial.eval₂_mul, Polynomial.eval₂_X, zero_mul]

lemma ne_zero (z : B.plane) : (z:ℂ) ≠ 0 :=
  fun h => z.prop (h.symm ▸ B.zero_mem)

lemma mem_plane {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 10 * (B.a:ℝ)) :
    z ∈ B.plane :=
  fun h => (B.clear z h hz).not_ge hz'

abbrev anchor : B.plane :=
  ⟨B.a, B.mem_plane (by exact_mod_cast B.pos.ne') (by rw [B.norm_a]; linarith [B.pos_real])⟩

abbrev Loop := πpath B.anchor B.anchor

def InCusp {x y : B.plane} (p : Path x y) : Prop :=
  ∀ t, ‖(p t : ℂ)‖ < 2 * (B.a:ℝ)

end Base

structure FlatData (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends Base where
  
  M : toBase.Loop → GL (F ⊕ T) ℤ
  
  R : F ⊕ T → ℤ
  
  W : F → ℂ

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

namespace FlatData
variable (C : FlatData T F)

abbrev MC (p : C.Loop) : GL (F ⊕ T) ℂ :=
  GeneralLinearGroup.map (algebraMap ℤ ℂ) (C.M p)

def readRow (p : C.Loop) : F ⊕ T → ℤ := C.R ᵥ* (C.M p)⁻¹.val

def readC (p : C.Loop) : F ⊕ T → ℂ := fun i => ↑(C.readRow p i)

def writeCol (p : C.Loop) : F → ℂ :=
  (C.MC p).val.toBlocks₁₁ *ᵥ C.W

end FlatData

def PSDenom (s : PowerSeries ℚ) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ ((d:ℚ) * PowerSeries.coeff j s)

structure Core (T F : Type) [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    extends FlatData T F where
  reader_ne : ∃ i : F, R (.inl i) ≠ 0
  reader_span : Submodule.span ℂ (Set.range toFlatData.readC) = ⊤
  writer_span : Submodule.span ℂ (Set.range toFlatData.writeCol) = ⊤
  P : GL T ℂ
  
  A : {x : toFlatData.plane} → πpath toFlatData.anchor x → GL (F ⊕ T) ℂ
  A_mon (p : toFlatData.Loop) {x} (q : πpath toFlatData.anchor x) :
    A (p.trans q) = A q * toFlatData.MC p
  A₂₁ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₁ = 0
  A₂₂ {x} (p : πpath toFlatData.anchor x) : (A p).val.toBlocks₂₂ = P.val
  A_analytic {x} (p : πpath toFlatData.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (A (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)
  rd : F ⊕ T → PowerSeries ℚ
  wd : F → PowerSeries ℚ
  rd_denom (i) : PSDenom (rd i)
  wd_denom (i) : PSDenom (wd i)
  matches_cusp : ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : toFlatData.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path toFlatData.anchor x, toFlatData.InCusp p →
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (rd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((fun i => (R i : ℂ)) ᵥ* (A (mk p))⁻¹.val) i)) ∧
      (∀ i, HasSum (fun j => ((PowerSeries.coeff j (wd i):ℚ) : ℂ) * (x:ℂ)^j)
        (((A (mk p)).val.toBlocks₁₁ *ᵥ W) i))

end OAI511378H1.MumfordTate.L
end
end
end Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_Space

section Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_Tape
section
noncomputable section

namespace OAI511378H1.MumfordTate.L

open scoped Kronecker

variable {K L X Y : Type}

def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i

def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)

def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x

def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0

structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K

namespace Tape

variable (t : Tape K)

def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩

abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)

@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl

variable [Ring K]

def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)

def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F

def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages

end Tape

def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K

def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)

variable [Ring K] [Ring L] (f : K →+* L)

theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]

theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _

theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f

theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]

theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]

namespace Tape

variable (t : Tape K)

theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl

theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl

theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]

theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)

end Tape
end OAI511378H1.MumfordTate.L
end
end
end Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_Tape

section Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_Payload
section
noncomputable section

namespace OAI511378H1.MumfordTate.L
open Curves Curves.Kernel MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator

variable {K X X' Y Y' : Type}

def warped [Semiring K]
    [Fintype Y] [Fintype X]
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
    (C : Matrix Y' Y K) (A : Matrix (Y × T) (X × U) K) (D : Matrix X X' K) :
    Matrix (Y' × T) (X' × U) K :=
  (C ⊗ₖ (1 : Matrix T T K)) * A * (D ⊗ₖ (1 : Matrix U U K))

def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)

variable {B : Base}

def intoJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  conv m m (matSeries B.a (fun z => (g (toU B.poles z)).val)) *
    (shiftMatrix m m (B.a : ℂ) ⊗ₖ 1)

def fromJet [Fintype X] [DecidableEq X] (m : ℕ)
    (g : B.plane → GL X ℂ) : Matrix (Fin m × X) (Fin m × X) ℂ :=
  (shiftMatrix m m (-(B.a : ℂ)) ⊗ₖ 1) *
    conv m m (matSeries B.a (fun z => (g (toU B.poles z))⁻¹.val))

abbrev GateMat (S M : ℕ → Type) (K : Type) (m q : ℕ) :=
  Matrix ((Fin m × S q) × M q) ((Fin m × S 0) × M 0) K

abbrev Meters (B : Base) (S : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :=
  ∀ i, B.plane → GL (S i) ℂ

variable {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

def Tape.view (t : Tape ℂ) (m q : ℕ) (H : Meters B S)
    (F : Steps S M (PowerSeries ℂ)) :
    GateMat S M ℂ m q :=
  warped (intoJet m (H q)) (t.gate m q F) (fromJet m (H 0))

open Path.Homotopic.Quotient

structure Stage (B : Base) (X : Type) [Fintype X] [DecidableEq X] where
  mon : B.Loop → GL X ℂ
  chart : {x : B.plane} → πpath B.anchor x → GL X ℂ

structure Stage.Valid [Fintype X] [DecidableEq X] (s : Stage B X) : Prop where
  trans (p : B.Loop) {x : B.plane} (q : πpath B.anchor x) :
    s.chart (p.trans q) = s.chart q * s.mon p
  analytic {x} (p : πpath B.anchor x) (i j) :
    AnalyticAt ℂ (fun y => (s.chart (p.trans (direct x (toU _ y)))).val i j) (x : ℂ)

structure Payload (B : Base) (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] where
  stage : ∀ i, Stage B (S i)
  model : Steps S M ℂ
  station : Steps S M (PowerSeries ℂ)

namespace Payload

variable (P : Payload B S M)

def along (i : ℕ) {x : B.plane} (p : πpath B.anchor x) :=
  warped ((P.stage (i+1)).chart p).val (P.model i) ((P.stage i).chart p)⁻¹.val

structure Valid (q : ℕ) : Prop where
  stage (i) : i ≤ q → (P.stage i).Valid
  cusp (i) : i < q → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : B.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path B.anchor x, B.InCusp p → ∀ j k,
      HasSum (fun n => PowerSeries.coeff n (P.station i j k) * (x:ℂ)^n)
        (P.along i (Path.Homotopic.Quotient.mk p) j k)

abbrev flat : Meters B S := fun i x => ((P.stage i).chart (direct B.anchor x))⁻¹

def flatGate (t : Tape ℂ) (m q : ℕ) : GateMat S M ℂ m q :=
  t.view m q P.flat P.station

end Payload

def BothLE [Fintype X] [DecidableEq X] (r : ℝ) (g : GL X ℂ) : Prop :=
  ‖g.val‖ ≤ r ∧ ‖g⁻¹.val‖ ≤ r

def Moderate [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (d : ℕ) : Prop :=
  (∃ C : ℝ, ∀ x : B.plane, BothLE
    (C * (max 1 ‖(x:ℂ)‖)^d / ‖B.line.d.eval₂ (algebraMap ℚ ℂ) x‖)
    (g x)) ∧
  (∃ v : (x : B.plane) → πpath B.anchor x → GL X ℂ,
    (∀ x p, BothLE 1 (v x p * (g x)⁻¹)) ∧
    ∀ x (p : πpath B.anchor x) (i j),
      AnalyticAt ℂ (fun y => (v _ (p.trans (direct x (toU _ y)))).val i j) (x : ℂ))

def Around [Fintype X] [DecidableEq X] (g : B.plane → GL X ℂ) (R : ℝ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun z => (g (toU _ z)).val i j) (Metric.ball B.a (1/R))

structure Payload.Mild (P : Payload B S M) (q m d : ℕ) (R L : ℝ) (g : Meters B S) :
    Prop extends P.Valid q where
  regular : g = 1 ∨ ∀ i, i ≤ q → Moderate (g i) d ∧ Around (g i) R
  growth (i) : i ≤ q → ∀ x (p : πpath B.anchor x),
    Short L ⌈L⌉₊ p → BothLE (Real.exp (m / L)) (g i x * (P.stage i).chart p)
  size (i) : i < q → ‖P.model i‖ ≤ Real.exp (m / L)

def Cap (S M : ℕ → Type)
    [∀ i, Fintype (S i)] [∀ i, Fintype (M i)] (q : ℕ) (D : ℝ) : Prop :=
  ∀ i, i ≤ q → (Fintype.card (S i × M i) : ℝ) ≤ D

namespace Payload
variable (P : Payload B S M)

def letter (i : ℕ) (u v : B.Loop) :=
  warped ((P.stage (i+1)).mon u).val (P.model i) ((P.stage i).mon v)⁻¹.val

def word (q : ℕ) (u v : ℕ → B.Loop) :=
  msteps (V := fun i => S i × M i)
    (fun i => P.letter i (u i) (v i)) q

def ideal (m q : ℕ) (u : ℕ → B.Loop) : GateMat S M ℂ m q :=
  layout (1 ⊗ₖ P.word q u u)

end Payload

structure Alphabet (B : Base) where
  Tag : Type
  [finite : Fintype Tag]
  out : Tag → ℕ → B.Loop
  inp : Tag → ℕ → B.Loop

instance (A : Alphabet B) : Fintype A.Tag := A.finite

def Payload.expansion (P : Payload B S M) (m q : ℕ) (A : Alphabet B)
    (f : A.Tag → Matrix (Fin m) (Fin m) ℂ) :
    GateMat S M ℂ m q :=
  layout (∑ a, f a ⊗ₖ P.word q (A.out a) (A.inp a))

def Quick (N : ℝ) (p : B.Loop) : Prop :=
  Short N ⌈N⌉₊ p

namespace Payload

def via (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ) (i : ℕ) (p : B.Loop) :=
  (P'.stage i).mon p * W i * ((P.stage i).mon p)⁻¹

def defect (P P' : Payload B S M) (W : ∀ i, GL (S i) ℂ)
    (i : ℕ) (p : B.Loop) :
    Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ :=
  ((via P P' W (i+1) p).val ⊗ₖ 1) * P.model i -
  P'.model i * ((via P P' W i p).val ⊗ₖ 1)

def Linked (P P' : Payload B S M) (q : ℕ) (D N h : ℝ) : Prop :=
  ∃ W : ∀ i, GL (S i) ℂ,
    (∀ i, i ≤ q → BothLE (Real.exp h) (W i)) ∧
    ∀ i, i < q → ∃ E : Matrix (S i × M i) (S i × M i) ℂ,
      LowRank (D / N) E ∧
      ∀ p, Quick N p → P.defect P' W i p * E = P.defect P' W i p

end Payload

structure JetGeometry (B : Base) (R : ℝ) : Prop extends Geometry B.poles R where
  clear : 10 ≤ R * (B.a:ℝ)
  denom : (B.a.den:ℝ) ≤ R

structure Tape.Special (t : Tape qbar) (a : ℚ) (H : ℝ) : Prop where
  depth_pos : 0 < t.depth
  depth_le : (t.depth:ℝ) ≤ H
  size_pos (j) : 0 < t.size j
  size_le (j) : (t.size j:ℝ) ≤ H
  size_mono : Monotone t.size
  start (i) : t.center i 0 = a
  arch (σ : qbar →+* ℂ) (i j) : ‖σ (t.center i j)‖ ≤ H
  cleared : ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ H ∧ ∀ i j, ∃ s t' : ℤ,
    (n:ℂ) * (t.center i j:ℂ) = s + t' * Complex.I

def reach (H K ρ : ℝ) : ℝ := (H * K / ρ) ^ 100

def StateFrom {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (h : ℝ)
    (A B : Matrix (Y × V) (X × U) ℂ) : Prop :=
  ∃ (C : Matrix Y Y ℂ) (D : Matrix X X ℂ),
    MatSmall h C ∧ MatSmall h D ∧ A = warped C B D

abbrev Tape.here (t : Tape qbar) : Tape ℂ := t.map (algebraMap qbar ℂ)

structure Guarantees (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B)
    (P : Payload B S M) (g : Meters B S) (m : ℕ) (D : ℝ) : Prop where
  good :
    Near (ρ * m * D) (-(R*m)) (P.flatGate t.here m q) (P.ideal m q u)
  ideal : MatSmall m (P.ideal m q u)
  terminal (σ : qbar →+* ℂ) :
    ∃ f, (∀ a, MatSmall (H*m) (f a)) ∧ MatSmall (H*m) (P.expansion m q A f) ∧
      Near (ρ * m * D) (-(K*m)) (P.flatGate (t.map σ) m q) (P.expansion m q A f)
  physical (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.view m q g P.station) ∧
    StateFrom (H*m) (t'.view m q g P.station) (P.flatGate t' m q)

  ordinary (hg : g = 1) (t' : Tape ℂ) :
    StateFrom (H*m) (P.flatGate t' m q) (t'.gate m q P.station) ∧
    StateFrom (H*m) (t'.gate m q P.station) (P.flatGate t' m q)
  ordinary_small (hg : g = 1) (σ : qbar →+* ℂ) :
    MatSmall (H*m) ((t.map σ).gate m q P.station)
  bridge (hg : g = 1) (P' : Payload B S M)
      (h' : P'.Mild q m d R L 1)
      (h : P.Linked P' q D N (m / L))
      (σ : qbar →+* ℂ) :
    ∃ C F, MatSmall (H*m) C ∧ MatSmall (H*m) F ∧
      Near (ρ * m * D) (-(K*m)) ((t.map σ).gate m q P.station)
        (warped C ((t.map σ).gate m q P'.station) F)

structure GuaranteesAll (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar)
    (d : ℕ) (R H K ρ N L : ℝ) (A : Alphabet B) : Prop where
  le : N ≤ L
  count : (Fintype.card A.Tag:ℝ) ≤ Real.exp N
  quick (a i) : Quick N (A.out a i) ∧ Quick N (A.inp a i)
  run {S M : ℕ → Type}
      [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
      [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
      {P : Payload B S M} {g : Meters B S} {m : ℕ} {D : ℝ} :
    L ≤ m → Cap S M q D → P.Mild q m d R L g →
    Guarantees q u t d R H K ρ N L A P g m D

structure Runs (R H : ℝ) (q : ℕ) (u : ℕ → B.Loop) (t : Tape qbar) :
    Prop extends t.Special B.a H where
  guarantees (d : ℕ) {K ρ : ℝ} : 1 ≤ K → 0 < ρ → ρ ≤ 1 →
    ∃ L A, GuaranteesAll q u t d R H K ρ (reach H K ρ) L A

def jetCost (R : ℝ) : ℝ := Real.exp^[100] R

class JetTheorem : Prop where
  program {B : Base} {R : ℝ} (geom : JetGeometry B R)
      (q : ℕ) (u : ℕ → B.Loop) (hq : q ≤ R) (hu : ∀ i, i < q → Quick R (u i)) :
    ∃ t, Runs R (jetCost R) q u t

end OAI511378H1.MumfordTate.L
end
end
end Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_Payload

section Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_TapeAlgebra
section
noncomputable section

namespace OAI511378H1.MumfordTate.L

open scoped Kronecker Polynomial PowerSeries

variable {K I J S T : Type}

section Pack
variable [CommSemiring K]

def pack (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix (Fin n × I) J K :=
  Matrix.of fun i j => PowerSeries.coeff i.1 (A i.2 j)

theorem pack_apply (n : ℕ) (A : Matrix I J K⟦X⟧) (i j) :
    pack n A i j = PowerSeries.coeff i.1 (A i.2 j) := rfl

def asSeries (A : Matrix I J K[X]) : Matrix I J K⟦X⟧ :=
  A.map Polynomial.coeToPowerSeries.ringHom

def packPoly (n : ℕ) (A : Matrix I J K[X]) : Matrix (Fin n × I) J K :=
  pack n (asSeries A)

theorem packPoly_apply (n : ℕ) (A : Matrix I J K[X]) (i j) :
    packPoly n A i j = (A i.2 j).coeff i.1 :=
  Polynomial.coeff_coe ..

@[simp] theorem asSeries_apply (A : Matrix I J K[X]) (i j) :
    asSeries A i j = A i j := rfl

theorem asSeries_mul [Fintype S] (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    asSeries (A * B) = asSeries A * asSeries B :=
  Matrix.map_mul (f := Polynomial.coeToPowerSeries.ringHom) ..

variable {n : ℕ}

def unpack (M : Matrix (Fin n × I) J K) : Matrix I J K[X] :=
  Matrix.of fun i j => ∑ k, Polynomial.monomial (k : Fin n) (M (k,i) j)

theorem coeff_unpack (M : Matrix (Fin n × I) J K) (i j) (k : ℕ) :
    (unpack M i j).coeff k = if h : k < n then M (⟨k,h⟩, i) j else 0 := by
  simp only [unpack, Matrix.of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split
  · next h =>
      have (x : Fin n) : x.val = k ↔ x = ⟨k,h⟩ := by rw [Fin.ext_iff]
      simp [this]
  · exact Finset.sum_eq_zero fun _ _ => if_neg (by omega)

theorem degree_unpack (M : Matrix (Fin n × I) J K) (i j) :
    (unpack M i j).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun k hk => by rw [coeff_unpack, dif_neg (not_lt.mpr hk)]

@[simp] theorem packPoly_unpack (M : Matrix (Fin n × I) J K) :
    packPoly n (unpack M) = M := by
  ext ⟨k,i⟩ j
  simp [packPoly_apply, coeff_unpack]

theorem unpack_packPoly (A : Matrix I J K[X]) (h : ∀ i j, (A i j).degree < n) :
    unpack (packPoly n A) = A := by
  ext i j k
  rw [coeff_unpack]
  split
  · exact packPoly_apply ..
  · exact ((Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k (by omega)).symm

end Pack

section Conv
open PowerSeries

variable [CommSemiring K] {n m l : ℕ}

theorem coeff_mul_range (d n : ℕ) (a b : K⟦X⟧)
    (h : ∀ k, n ≤ k → k ≤ d → coeff k b = 0) :
    (∑ k : Fin n, (if k.val ≤ d then coeff (d-k) a else 0) * coeff k b)
      = coeff d (a*b) := by
  rw [mul_comm a, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr_of_eq_on_inter <;>
    simp only [Finset.mem_range] <;> intro k hk hk'
  · simp [hk, show ¬k ≤ d by omega]
  · rw [h k (by omega) (by omega), zero_mul]
  · simp only [hk, ↓reduceDIte, show k ≤ d by omega, ↓reduceIte, mul_comm]

theorem conv_mul_pack_of_vanish [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧)
    (h : ∀ i j k, n ≤ k → k < m → coeff k (B i j) = 0) :
    conv m n A * pack n B = pack m (A*B) := by
  ext ⟨d,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, pack_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ =>
    coeff_mul_range d n (A i s) (B s j) (fun k hk hkd => h s j k hk (by omega))

theorem conv_mul_pack [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * pack n B = pack m (A*B) :=
  conv_mul_pack_of_vanish A B (by intros; omega)

theorem conv_mul_packPoly [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K[X]) (h : ∀ i j, (B i j).degree < n) :
    conv m n A * packPoly n B = pack m (A * asSeries B) :=
  conv_mul_pack_of_vanish A (asSeries B) fun i j k hk _ => by
    simpa using (Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k hk

theorem conv_mul [Fintype S] (A : Matrix I S K⟦X⟧) (M : Matrix (Fin n × S) J K) :
    conv m n A * M = pack m (A * asSeries (unpack M)) := by
  simpa using conv_mul_packPoly (m := m) A (unpack M) (degree_unpack M)

theorem conv_eq_pack (A : Matrix I J K⟦X⟧) :
    conv m n A = pack m (Matrix.of fun i j => A i j.2 * X^j.1.val) := by
  ext ⟨d,i⟩ ⟨e,j⟩
  simp [conv, pack_apply, coeff_mul_X_pow']

theorem conv_mul_conv [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * conv n l B = conv m l (A*B) := by
  

  rw [conv_eq_pack B, conv_eq_pack (A*B), conv_mul_pack hm]
  congr 1
  ext i j : 1
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

theorem conv_map_C (A : Matrix I J K) :
    conv n n (A.map C) = (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ A := by
  ext ⟨d,i⟩ ⟨e,j⟩
  by_cases h : d = e
  · simp [h, conv]
  · simp only [conv, Matrix.of_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, ↓reduceIte, zero_mul]
    split
    · rw [coeff_C, if_neg (by omega)]
    · rfl

@[simp] theorem conv_one [DecidableEq I] :
    conv n n (1 : Matrix I I K⟦X⟧) = 1 := by
  simpa using conv_map_C (n := n) (1 : Matrix I I K)

theorem conv_add (A B : Matrix I J K⟦X⟧) :
    conv m n (A + B) = conv m n A + conv m n B := by
  ext; simp only [conv, Matrix.of_apply, Matrix.add_apply, map_add]
  split <;> simp

@[simp] theorem conv_zero : conv m n (0 : Matrix I J K⟦X⟧) = 0 := by
  ext; simp [conv]

theorem conv_smul (a : K) (A : Matrix I J K⟦X⟧) :
    conv m n (a • A) = a • conv m n A := by
  ext
  simp only [conv, Matrix.of_apply, Matrix.smul_apply, map_smul]
  split <;> simp

def convLinear (m n : ℕ) :
    Matrix I J K⟦X⟧ →ₗ[K] Matrix (Fin m × I) (Fin n × J) K where
  toFun := conv m n
  map_add' := conv_add
  map_smul' := conv_smul

theorem conv_sum {α : Type*} (s : Finset α) (A : α → Matrix I J K⟦X⟧) :
    conv m n (∑ i ∈ s, A i) = ∑ i ∈ s, conv m n (A i) :=
  map_sum (convLinear m n) ..

def probe (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix I (Fin n × J) K :=
  Matrix.of fun i j => coeff j.1.rev (A i j.2)

theorem probe_apply (A : Matrix I J K⟦X⟧) (i j) :
    probe n A i j = coeff j.1.rev (A i j.2) := rfl

theorem probe_transpose (A : Matrix I J K⟦X⟧) :
    (probe n A).transpose =
      (pack n A.transpose).submatrix (Fin.revPerm.prodCongr (Equiv.refl J)) id := rfl

theorem probe_eq_submatrix (hn : 0 < n) (A : Matrix I J K⟦X⟧) :
    probe n A = (conv n n A).submatrix (fun i => (⟨n-1, by omega⟩, i)) id := by
  ext i ⟨j,k⟩
  simp only [probe_apply, conv, Fin.val_rev, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    show j.val ≤ n-1 by omega, ↓reduceIte]
  rw [show n - (j.val + 1) = n - 1 - j.val by omega]

theorem probe_mul_pack [Fintype S] (hn : 0 < n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) (i j) :
    (probe n A * pack n B) i j = coeff (n-1) ((A*B) i j) := by
  rw [probe_eq_submatrix hn]
  exact Matrix.ext_iff.mpr (conv_mul_pack (le_refl n) A B) (⟨n-1, by omega⟩,i) j

theorem probe_mul_conv [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    probe n A * conv n n B = probe n (A*B) := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j.1)
  rw [probe_eq_submatrix hn, probe_eq_submatrix hn, ← conv_mul_conv (le_refl n)]
  rfl

end Conv

section Shift
open Polynomial

variable [CommSemiring K] {n m : ℕ}

def move (x : K) (A : Matrix I J K[X]) := A.map (taylor x)

@[simp] theorem move_apply (x : K) (A : Matrix I J K[X]) (i j) :
    move x A i j = taylor x (A i j) := rfl

@[simp] theorem move_zero (A : Matrix I J K[X]) : move 0 A = A := by ext; simp

theorem move_move (x y : K) (A : Matrix I J K[X]) :
    move x (move y A) = move (x + y) A := by
  ext; simp [taylor_taylor]

theorem move_mul [Fintype S] (x : K) (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    move x (A * B) = move x A * move x B :=
  Matrix.map_mul (f := taylorAlgHom x) ..

theorem shiftMatrix_mulVec_monomials (m : ℕ) (x : K) (a : Fin n → K) (i : Fin m) :
    (shiftMatrix m n x).mulVec a i =
      (taylor x (∑ j : Fin n, monomial j (a j))).coeff i := by
  rw [Matrix.mulVec, dotProduct, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, shiftMatrix, Matrix.of_apply]
  ac_rfl

theorem shiftMatrix_mulVec (m : ℕ) (x : K) (p : K[X]) (h : p.degree < n)
    (i : Fin m) :
    (shiftMatrix m n x).mulVec (fun j => p.coeff j) i = (taylor x p).coeff i := by
  rw [shiftMatrix_mulVec_monomials]
  suffices (∑ j : Fin n, monomial j (p.coeff j)) = p by rw [this]
  simpa [unpack, packPoly_apply] using Matrix.ext_iff.mpr
    (unpack_packPoly (Matrix.of (fun _ _ => p)) (fun _ _ => h)) () ()

theorem shiftMatrix_mul_shiftMatrix {l : ℕ} (m : ℕ) (hn : l ≤ n) (x y : K) :
    shiftMatrix m n x * shiftMatrix n l y = shiftMatrix m l (x+y) := by
  ext i j
  rw [Matrix.mul_apply]
  have hm (x : K) {n : ℕ} (i : Fin n) :
      shiftMatrix n l x i j = (taylor x (X^j.val)).coeff i := by
    simp [shiftMatrix, coeff_X_add_C_pow, mul_comm]
  simp_rw [hm]
  rw [← taylor_taylor]
  refine shiftMatrix_mulVec m x (taylor y (X^j.val)) ?_ i
  rw [degree_taylor]
  exact lt_of_le_of_lt (degree_X_pow_le _) (Nat.cast_lt.mpr (by omega))

theorem shiftMatrix_zero_apply (i : Fin m) (j : Fin n) :
    shiftMatrix m n (0:K) i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [shiftMatrix, h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [shiftMatrix, h]
  · simp [shiftMatrix, h.ne', Nat.choose_eq_zero_of_lt h]

@[simp] theorem shiftMatrix_zero : shiftMatrix n n (0:K) = 1 := by
  ext
  simp [shiftMatrix_zero_apply, Matrix.one_apply, Fin.ext_iff]

variable [Fintype I] [DecidableEq I]

theorem shiftMatrix_mul_packPoly (m : ℕ) (x : K) (A : Matrix I J K[X])
    (h : ∀ i j, (A i j).degree < n) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * packPoly n A = packPoly m (move x A) := by
  ext ⟨k,i⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, packPoly_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simpa [Matrix.mulVec, dotProduct] using shiftMatrix_mulVec m x (A i j) (h i j) k

theorem shiftMatrix_mul (m : ℕ) (x : K) (M : Matrix (Fin n × I) J K) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * M = packPoly m (move x (unpack M)) := by
  simpa using shiftMatrix_mul_packPoly m x _ (degree_unpack M)

end Shift

section Trim
variable [CommRing K] (m n : ℕ)

@[simp] theorem shiftMatrix_mul_neg (x : K) :
    shiftMatrix m m x * shiftMatrix m m (-x) = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, add_neg_cancel, shiftMatrix_zero]

@[simp] theorem shiftMatrix_neg_mul (x : K) :
    shiftMatrix m m (-x) * shiftMatrix m m x = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, neg_add_cancel, shiftMatrix_zero]

theorem shiftMatrix_mul_trim (x : K) :
    shiftMatrix m m x * trim m n x = shiftMatrix m n x := by
  rw [trim, ← Matrix.mul_assoc, shiftMatrix_mul_neg, Matrix.one_mul]

theorem trim_of_le (h : n ≤ m) (x : K) : trim m n x = shiftMatrix m n 0 := by
  rw [trim, shiftMatrix_mul_shiftMatrix _ h, neg_add_cancel]

@[simp] theorem trim_self (x : K) : trim m m x = 1 := by
  rw [trim_of_le _ _ le_rfl, shiftMatrix_zero]

end Trim

section Layout
variable {X Y P Q U : Type}

theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl

@[simp] theorem layout_one [Zero K] [One K] [DecidableEq I] [DecidableEq X] [DecidableEq P] :
    layout (1 : Matrix (I × X × P) (I × X × P) K) = 1 :=
  Matrix.submatrix_one_equiv _

theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm

theorem layout_tensor [Semigroup K] (A : Matrix I J K)
    (B : Matrix X Y K) (C : Matrix P Q K) :
    layout (A ⊗ₖ (B ⊗ₖ C)) = (A ⊗ₖ B) ⊗ₖ C :=
  Matrix.ext fun _ _ => (mul_assoc ..).symm

theorem layout_tensor_one [Semiring K] [DecidableEq X] [DecidableEq P] (A : Matrix I J K) :
    layout (A ⊗ₖ (1 : Matrix (X × P) (X × P) K)) = (A ⊗ₖ 1) ⊗ₖ 1 := by
  rw [← layout_tensor, Matrix.one_kronecker_one]

theorem layout_conv_tensor [CommSemiring K] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) (B : Matrix P Q K) :
    layout (conv m n (A ⊗ₖ (B.map PowerSeries.C))) = conv m n A ⊗ₖ B := by
  ext
  simp only [layout_apply, conv, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  split <;> simp

theorem layout_conv_tensor_one [CommSemiring K] [DecidableEq P] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) :
    layout (conv m n (A ⊗ₖ (1 : Matrix P P K⟦X⟧))) = conv m n A ⊗ₖ 1 := by
  simpa using layout_conv_tensor m n A (1 : Matrix P P K)

theorem layout_sandwich [Ring K]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (t : Tape K) (m i : ℕ) (F : Matrix (X × P) (Y × Q) K⟦X⟧) :
    layout (t.sandwich m i F) =
      ((t.shifts m i t.depth ⊗ₖ (1 : Matrix X X K)) ⊗ₖ (1 : Matrix P P K)) * layout (conv (t.len m t.depth) m F) := by
  rw [Tape.sandwich, layout_mul, layout_tensor_one]

end Layout

namespace Tape
variable [Ring K] (t : Tape K) (m : ℕ)
variable {V M : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

theorem exec_zero (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m 0 F = 1 := rfl

theorem exec_succ (s : ℕ) (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m (s+1) F = t.sandwich m s (F s) * t.exec m s F := by
  rw [exec, exec, msteps]

theorem gate_zero (F : Steps V M K⟦X⟧) : t.gate m 0 F = 1 := by
  rw [gate, exec_zero, layout_one]

theorem gate_succ (s : ℕ) (F : Steps V M K⟦X⟧) :
    t.gate m (s+1) F = layout (t.sandwich m s (F s)) * t.gate m s F := by
  rw [gate, gate, exec_succ, layout_mul]

end Tape

section Memory
variable {P Q : Type}

def band (A : Matrix (I × P) (J × Q) K) (p : P) (q : Q) : Matrix I J K :=
  Matrix.of fun i j => A (i,p) (j,q)

theorem band_tensor_left [Semiring K] [Fintype S] [Fintype P] [DecidableEq P]
    (A : Matrix I S K) (B : Matrix (S × P) (J × Q) K) (p q) :
    band ((A ⊗ₖ (1 : Matrix P P K)) * B) p q = A * band B p q := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem band_tensor_right [Semiring K] [Fintype S] [Fintype Q] [DecidableEq Q]
    (A : Matrix (I × P) (S × Q) K) (B : Matrix S J K) (p q) :
    band (A * (B ⊗ₖ (1 : Matrix Q Q K))) p q = band A p q * B := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem band_layout_conv [Semiring K]
    (A : Matrix (I × P) (J × Q) K⟦X⟧) (m n : ℕ) (p q) :
    band (layout (conv m n A)) p q = conv m n (band A p q) := rfl

end Memory

section Map
variable [CommSemiring K] {L : Type} [CommSemiring L] (f : K →+* L)

theorem map_pack (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (pack n A).map f = pack n (A.map (PowerSeries.map f)) := by
  ext; simp [pack_apply]

theorem map_packPoly (n : ℕ) (A : Matrix I J K[X]) :
    (packPoly n A).map f = packPoly n (A.map (Polynomial.map f)) := by
  ext; simp [packPoly_apply]

theorem map_probe (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (probe n A).map f = probe n (A.map (PowerSeries.map f)) := by
  ext; simp [probe_apply]

theorem map_asSeries (A : Matrix I J K[X]) :
    (asSeries A).map (PowerSeries.map f) = asSeries (A.map (Polynomial.map f)) := by
  ext; simp

theorem map_move (A : Matrix I J K[X]) (x : K) :
    (move x A).map (Polynomial.map f) = move (f x) (A.map (Polynomial.map f)) := by
  ext i j : 1
  simp [Polynomial.taylor_apply, Polynomial.map_comp]

end Map

end OAI511378H1.MumfordTate.L
end
end
end Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_TapeAlgebra

section Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_TapeBounds
section
noncomputable section

namespace OAI511378H1.MumfordTate.L

open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker

variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}

open Classical in

def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1

theorem fee_free (K : Type) [NormedField K] [IsUltrametricDist K] : fee K = 0 :=
  if_pos ‹_›

theorem fee_nonneg : 0 ≤ fee K := by unfold fee; split <;> norm_num
theorem fee_le : fee K ≤ 1 := by unfold fee; split <;> norm_num

open Classical in
def Paid (b : ℝ) (A : Matrix U V K) : Prop :=
  if IsUltrametricDist K then MatSmall b A else ‖A‖ ≤ exp b

namespace Paid

theorem ultra [h : IsUltrametricDist K] : Paid a A ↔ MatSmall a A := by
  rw [Paid, if_pos h]

theorem arch (h : ¬ IsUltrametricDist K) : Paid a A ↔ ‖A‖ ≤ exp a := by
  rw [Paid, if_neg h]

theorem mono (h : Paid a A) (hab : a ≤ b) : Paid b A := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.mono hab
  · exact h.trans (Real.exp_le_exp.mpr hab)

theorem of_op (h : ‖A‖ ≤ exp a) : Paid a A := by
  unfold Paid
  split
  · exact MatSmall.of_op h
  · exact h

theorem small (h : Paid a A) : MatSmall a A := by
  unfold Paid at h
  split at h
  · exact h
  · exact MatSmall.of_op h

theorem op {A : Matrix U V ℂ} (h : Paid a A) : ‖A‖ ≤ exp a := by
  have hc : ¬ IsUltrametricDist ℂ := by
    intro
    have := IsUltrametricDist.norm_natCast_le_one ℂ 2
    norm_num at this
  exact (arch hc).mp h

theorem zero : Paid a (0 : Matrix U V K) :=
  of_op (by rw [norm_zero]; exact Real.exp_nonneg _)

theorem one [DecidableEq U] : Paid 0 (1 : Matrix U U K) :=
  of_op (by rw [Real.exp_zero]; exact opNorm_one_le)

theorem neg (h : Paid a A) : Paid a (-A) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.neg
  · rwa [norm_neg]

private theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1

theorem add (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A + B) := by
  unfold Paid fee at *
  split_ifs at h k ⊢
  · rw [add_zero]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
      (max_le (h i j) (k i j))
  · refine (norm_add_le ..).trans ((add_le_add h k).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left two_le_exp (Real.exp_nonneg _)

theorem sub (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Paid a A) {B : Matrix V W K} (k : Paid b B) : Paid (a + b) (A * B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · intro i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
      fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron (h : Paid a A) {B : Matrix X Y K} (k : Paid b B) :
    Paid (a + b) (A ⊗ₖ B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · exact fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (opNorm_kronecker_le ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron_one (h : Paid a A) (X : Type) [Fintype X] [DecidableEq X] :
    Paid a (A ⊗ₖ (1 : Matrix X X K)) := by
  simpa only [add_zero] using h.kron (one (U := X))

theorem submatrix (h : Paid a A) (u : X → U) {v : Y → V} (hv : Function.Injective v) :
    Paid a (A.submatrix u v) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.submatrix _ _
  · exact (opNorm_submatrix_le A u hv).trans h

theorem layout {U' : Type} [Fintype U']
    {A : Matrix (U' × U × V) (W × X × Y) K} (h : Paid a A) :
    Paid a (layout A) :=
  h.submatrix _ (Equiv.prodAssoc ..).injective

private theorem blocks_exp (n : ℕ) (a : ℝ) : n * exp a ≤ exp (a + n) := by
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_nonneg _)

theorem blocks {A : Matrix (U × X) (V × Y) K} (h : ∀ i j, Paid a (A.prodBlock i j)) :
    Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee at *
  split_ifs with hu
  · rw [mul_zero, add_zero]
    simp only [hu, ite_true] at h
    exact fun i j => h i.1 j.1 i.2 j.2
  · rw [mul_one]
    simp only [hu, ite_false] at h
    exact (opNorm_le_card_block (Real.exp_nonneg _) h).trans (blocks_exp ..)

theorem entries (h : MatSmall a A) : Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee
  split_ifs
  · rwa [mul_zero, add_zero]
  · rw [mul_one]
    exact h.op.trans (blocks_exp ..)

theorem steps {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
    {A : ∀ i, Matrix (X (i + 1)) (X i) K} {n : ℕ}
    (h : ∀ i < n, Paid a (A i)) :
    Paid (a * n) (msteps A n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, L.msteps]
    exact one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ a, L.msteps]
    exact (h n (by omega)).mul (ih (fun i hi => h i (by omega)))

theorem conv (p q : ℕ) {F : Matrix Y X (PowerSeries K)}
    (h : ∀ i < p, Paid a (F.map (PowerSeries.coeff i))) :
    Paid (a + q * fee K) (conv p q F) := by
  rw [show (q : ℝ) = Fintype.card (Fin q) by rw [Fintype.card_fin]]
  refine blocks (fun i j => ?_)
  by_cases e : j.val ≤ i.val
  · rw [show (L.conv p q F).prodBlock i j = F.map (PowerSeries.coeff (i.val - j.val)) by
      ext; simp [L.conv, e]]
    exact h _ (by omega)
  · rw [show (L.conv p q F).prodBlock i j = 0 by ext; simp [L.conv, e]]
    exact zero

private theorem norm_choose (n k : ℕ) : ‖(n.choose k : K)‖ ≤ exp (n * fee K) := by
  unfold fee
  split
  · rw [mul_zero, Real.exp_zero]
    exact IsUltrametricDist.norm_natCast_le_one ..
  rw [Real.exp_nat_mul]
  have h := Nat.norm_cast_le (α := K) (n.choose k)
  rw [norm_one, mul_one] at h
  exact h.trans <|
    (show (n.choose k : ℝ) ≤ 2 ^ n by exact_mod_cast Nat.choose_le_two_pow ..).trans <|
      pow_le_pow_left₀ (by norm_num) two_le_exp n

theorem shiftMatrix (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid (q * (2 * fee K + a)) (shiftMatrix p q x) := by
  rw [show (q : ℝ) * (2 * fee K + a) =
      q * fee K + q * a + Fintype.card (Fin q) * fee K by rw [Fintype.card_fin]; ring]
  refine entries (fun i j => norm_mul_le_exp ?_ ?_)
  · exact (norm_choose ..).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) fee_nonneg))
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha))

theorem trim (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid ((p + (q : ℝ)) * (2 * fee K + a)) (trim p q x) := by
  rw [add_mul]
  exact (shiftMatrix p p ha (x := -x) (by rwa [norm_neg])).mul (shiftMatrix p q ha hx)

end Paid

namespace Tape

variable {H : ℝ}

theorem shifts_paid (t : Tape K) (m i j : ℕ)
    (h : ∀ k < j, Paid a
      (trim (t.len m k) (t.len m (k + 1)) (t.center i k))) :
    Paid (j * a) (t.shifts m i j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Paid.one
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shifts]
    exact (ih (fun k hk => h k (by omega))).mul (h _ (by omega))

theorem sandwich_paid [DecidableEq Y] (t : Tape K) (m i : ℕ)
    (F : Matrix Y X (PowerSeries K))
    (h : Paid a (t.shifts m i t.depth))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (a + (b + m * fee K)) (t.sandwich m i F) :=
  (h.kron_one Y).mul (Paid.conv _ _ k)

structure Budget (t : Tape K) (q : ℕ) (H a : ℝ) : Prop where
  min : 1 ≤ H
  depth_le : t.depth ≤ H
  size_le : ∀ j < t.depth, t.size j ≤ H
  nonneg : 0 ≤ a
  centers : ∀ i < q, ∀ j < t.depth, ‖t.center i j‖ ≤ exp a

namespace Budget

variable {t : Tape K} {q : ℕ} (h : t.Budget q H a)
include h

theorem len (m : ℕ) {j : ℕ} (hj : j ≤ t.depth) : t.len m j ≤ H * m := by
  cases j with
  | zero => simpa using mul_le_mul_of_nonneg_right h.min (Nat.cast_nonneg m)
  | succ j =>
    rw [len_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.size_le j hj) (Nat.cast_nonneg _)

theorem trim (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j < t.depth) :
    Paid (2 * (H * m) * (2 * fee K + a))
      (trim (t.len m j) (t.len m (j + 1)) (t.center i j)) := by
  refine (Paid.trim _ _ h.nonneg (h.centers i hi j hj)).mono ?_
  rw [two_mul (H * _)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (h.len _ hj.le) (h.len _ hj))
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)

theorem shifts (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j ≤ t.depth) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a))
      (t.shifts m i j) := by
  refine (t.shifts_paid m i j (fun k hk => h.trim m hi (hk.trans_le hj))).mono ?_
  rw [show 2 * H ^ 2 * m * (2 * fee K + a) =
      H * (2 * (H * m) * (2 * fee K + a)) by ring]
  apply mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.depth_le)
  have hH := zero_le_one.trans h.min
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)

theorem sandwich [DecidableEq Y] (m : ℕ) {i : ℕ} (hi : i < q)
    (F : Matrix Y X (PowerSeries K))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) (t.sandwich m i F) :=
  t.sandwich_paid _ _ F (h.shifts m hi le_rfl) k

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (M i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (M i)]

theorem gate (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ j < t.len m t.depth, Paid b ((F i).map (PowerSeries.coeff j))) :
    Paid ((2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) * q)
      (t.gate m q F) :=
  Paid.layout (A := t.exec m q (V := fun i => S i × M i) F)
    (Paid.steps (X := fun i => Fin m × S i × M i)
      (fun i hi => h.sandwich m hi (F i) (k i hi)))

theorem finite_gate [IsUltrametricDist K]
    (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ a b' j, ‖PowerSeries.coeff j (F i a b')‖ ≤ exp b) :
    MatSmall ((2 * H ^ 2 * m * a + b) * q) (t.gate m q F) := by
  simpa [fee_free] using
    (h.gate m F (b := b)
      (fun i hi j _ => Paid.ultra.mpr (fun a b => k i hi a b j))).small

end Budget
end Tape

end OAI511378H1.MumfordTate.L
end
end
end Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_TapeBounds

section Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_MatSeries
section

noncomputable section

namespace OAI511378H1.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric

section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}

theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl

theorem matSeries_congr (h : f =ᶠ[𝓝 x] f') :
    matSeries x f = matSeries x f' := by
  refine Matrix.ext fun i j => taylorSeries_congr ?_
  filter_upwards [h] with z hz using congrArg (· i j) hz

theorem matSeries_const (x : ℂ) (C : Matrix I J ℂ) :
    matSeries x (fun _ => C) = C.map PowerSeries.C :=
  Matrix.ext fun _ _ => taylorSeries_const ..

@[simp] theorem matSeries_zero (x : ℂ) : matSeries x (fun _ => (0 : Matrix I J ℂ)) = 0 := by
  rw [matSeries_const]; simp

@[simp] theorem matSeries_one [DecidableEq I] (x : ℂ) :
    matSeries x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [matSeries_const]; simp

theorem matSeries_kronecker_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    matSeries x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ)) = matSeries x f ⊗ₖ 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j.2 <;>
    simp [matSeries_apply, Matrix.one_apply, h]

@[simp] theorem matSeries_constantCoeff (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    (matSeries x f).map PowerSeries.constantCoeff = f x :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..

theorem matSeries_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    matSeries x (fun z => A.map (Polynomial.eval z)) = asSeries (move x A) :=
  Matrix.ext fun _ _ => taylorSeries_polynomial ..

theorem matSeries_poly_zero (A : Matrix I J ℂ[X]) :
    matSeries 0 (fun z => A.map (Polynomial.eval z)) = asSeries A := by
  rw [matSeries_poly, move_zero]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]

theorem analyticAt_op_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    AnalyticAt ℂ (fun z => A.map (Polynomial.eval z)) x :=
  analyticAt_op_iff.mpr fun i j => AnalyticOnNhd.eval_polynomial (A i j) _ trivial

theorem matSeries_add (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z + f' z) = matSeries x f + matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_add (h.op_apply i j) (h'.op_apply i j)

theorem matSeries_sub (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z - f' z) = matSeries x f - matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_sub (h.op_apply i j) (h'.op_apply i j)

theorem matSeries_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    matSeries x (fun z => f z * g z) = matSeries x f * matSeries x g := by
  refine Matrix.ext fun i j => ?_
  simp only [matSeries_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)

theorem _root_.AnalyticAt.op_kron {k : ℂ → Matrix S T ℂ}
    (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ k x) :
    AnalyticAt ℂ (fun z => f z ⊗ₖ k z) x :=
  analyticAt_op_iff.mpr fun i j => (h.op_apply i.1 j.1).mul (h'.op_apply i.2 j.2)

theorem _root_.Matrix.hasSum_iff_entry {I J R α : Type*} [AddCommMonoid R]
    [TopologicalSpace R] {f : α → Matrix I J R} {A : Matrix I J R} {L : SummationFilter α} :
    HasSum f A L ↔ ∀ i j, HasSum (fun n => f n i j) (A i j) L := by
  unfold HasSum
  change Tendsto (fun s i j => (∑ n ∈ s, f n) i j) _ (𝓝 (fun i j => A i j)) ↔ _
  simp only [Matrix.sum_apply]
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem matSeries_coeff (h : AnalyticAt ℂ f x) (n : ℕ) :
    (matSeries x f).map (PowerSeries.coeff n) = tcoeff f x n := by
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball x r) := AnalyticOnNhd.differentiableOn hb
  refine Matrix.ext fun i j => coeff_taylorSeries_of_eventually_hasSum
    (a := fun n => tcoeff f x n i j) ?_ n
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine (Matrix.hasSum_iff_entry.mp
    (Complex.hasSum_taylorSeries_on_ball hd hz) i j).congr_fun ?_
  intro k
  simp only [tcoeff, Matrix.smul_apply, smul_eq_mul]
  ring

theorem hasSum_matSeries (hf : DifferentiableOn ℂ f (ball x r)) {z} (hz : z ∈ ball x r) :
    HasSum (fun n => (z-x)^n • (matSeries x f).map (PowerSeries.coeff n)) (f z) := by
  have ha := hf.analyticAt (ball_mem_nhds x (pos_of_mem_ball hz))
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun ?_
  intro n
  rw [matSeries_coeff ha, tcoeff, smul_comm]

theorem norm_matSeries_coeff_le (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) {C : ℝ}
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(matSeries x f).map (PowerSeries.coeff n)‖ ≤ C / r ^ n := by
  rw [matSeries_coeff (hf x (mem_closedBall_self hr.le))]
  exact norm_tcoeff_le hr (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb n

open Real

theorem paid_matSeries_coeff {a b : ℝ} (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) (n : ℕ) :
    Paid (b + n * a) ((matSeries x f).map (PowerSeries.coeff n)) := by
  refine Paid.of_op ((norm_matSeries_coeff_le ((exp_pos _).trans_le hr) hf hb n).trans ?_)
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, ← mul_neg, exp_nat_mul]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hr n)

theorem paid_conv_matSeries (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) :
    Paid (b + p * a + q) (conv p q (matSeries x f)) := by
  refine (Paid.conv (a := b + p * a) p q (fun i hi => (paid_matSeries_coeff hr hf hb i).mono
      (by gcongr))).mono ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)

abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)

variable (m : ℕ)

section
omit [Fintype I] [Fintype J]
theorem germJet_congr (h : f =ᶠ[𝓝 x] f') :
    germJet m x f = germJet m x f' := by rw [germJet, matSeries_congr h]

theorem germJet_const (x : ℂ) (A : Matrix I J ℂ) :
    germJet m x (fun _ => A) = 1 ⊗ₖ A := by rw [germJet, matSeries_const, conv_map_C]

@[simp] theorem germJet_one [DecidableEq I] (x : ℂ) :
    germJet m x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [germJet_const, one_kronecker_one]

omit [Fintype S] in
theorem layout_germJet_kron_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    layout (germJet m x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ))) =
      germJet m x f ⊗ₖ 1 := by rw [germJet, matSeries_kronecker_one, layout_conv_tensor_one]
end

theorem germJet_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    germJet m x (fun z => f z * g z) = germJet m x f * germJet m x g := by
  unfold germJet
  rw [matSeries_mul h k, conv_mul_conv le_rfl]

variable [DecidableEq I]

theorem _root_.AnalyticAt.op_unit_inv {u : ℂ → GL I ℂ}
    (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    AnalyticAt ℂ (fun z => (u z)⁻¹.val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact h.op_inv (u x).isUnit

theorem germJet_mul_inv {u : ℂ → GL I ℂ} (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    germJet m x (fun z => (u z).val) * germJet m x (fun z => (u z)⁻¹.val) = 1 := by
  rw [← germJet_mul m h h.op_unit_inv]
  simp only [Units.mul_inv, germJet_one]

variable {B : Base} {u v : B.plane → GL I ℂ}

abbrev localMat (u : B.plane → GL I ℂ) (z : ℂ) :=
  (u (toU B.poles z)).val

theorem intoJet_mul_fromJet_aux (u v : B.plane → GL I ℂ) :
    intoJet m u * fromJet m v =
      germJet m B.a (localMat u) * germJet m B.a (localMat v⁻¹) := by
  rw [intoJet, fromJet, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
    ← mul_kronecker_mul, shiftMatrix_mul_neg, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  rfl

theorem intoJet_mul_fromJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    intoJet m u * fromJet m u = 1 :=
  (intoJet_mul_fromJet_aux m u u).trans (germJet_mul_inv m
    (u := fun z => u (toU _ z)) h)

theorem fromJet_mul_intoJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    fromJet m u * intoJet m u = 1 :=
  _root_.mul_eq_one_comm.mp (intoJet_mul_fromJet_self m h)

theorem _root_.AnalyticAt.localMat_inv (h : AnalyticAt ℂ (localMat u) x) :
    AnalyticAt ℂ (localMat u⁻¹) x :=
  AnalyticAt.op_unit_inv (u := fun z => u (toU _ z)) h

theorem intoJet_mul_fromJet (h : AnalyticAt ℂ (localMat u) B.a)
    (k : AnalyticAt ℂ (localMat v) B.a) :
    intoJet m u * fromJet m v = germJet m B.a (localMat (u * v⁻¹)) :=
  (intoJet_mul_fromJet_aux m u v).trans (germJet_mul m h k.localMat_inv).symm

theorem intoJet_one :
    intoJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (B.a:ℂ) ⊗ₖ 1 := by
  unfold intoJet
  change germJet m B.a (fun _ => 1) * _ = _
  rw [germJet_one, Matrix.one_mul]

theorem fromJet_one :
    fromJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (-(B.a:ℂ)) ⊗ₖ 1 := by
  unfold fromJet
  change _ * germJet m B.a (fun _ => 1) = _
  rw [germJet_one, Matrix.mul_one]

end

variable {K X X' X'' Y Y' Y'' U V : Type}
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]

theorem warped_id [Semiring K] [DecidableEq X] [DecidableEq Y]
    (A : Matrix (Y × V) (X × U) K) :
    warped 1 A 1 = A := by
  rw [warped, one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

theorem warped_warped [CommSemiring K] (D : Matrix Y'' Y' K) (C : Matrix Y' Y K)
    (A : Matrix (Y × V) (X × U) K) (E : Matrix X X' K) (F : Matrix X' X'' K) :
    warped D (warped C A E) F = warped (D * C) A (E * F) := by
  unfold warped
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

theorem Paid.warped [NormedField K] {a b c : ℝ} {C : Matrix Y' Y K}
    {A : Matrix (Y × V) (X × U) K} {E : Matrix X X' K}
    (ha : Paid a C) (hb : Paid b A) (hc : Paid c E) :
    Paid (a + b + c) (warped C A E) :=
  ((ha.kron_one V).mul hb).mul (hc.kron_one U)

theorem warped_mul [CommSemiring K] {Z W : Type} [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (C : Matrix Y'' Y K) (A : Matrix (Y × V) (X × U) K)
    {E : Matrix X X' K} {F : Matrix X' X K} (h : E * F = 1)
    (B : Matrix (X × U) (Z × W) K) (G : Matrix Z X'' K) :
    warped C A E * warped F B G = warped C (A * B) G := by
  unfold warped
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ _), ← Matrix.mul_assoc (E ⊗ₖ _),
    ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

variable {B : Base} {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

namespace Tape

variable (t : Tape ℂ) (m q : ℕ) (H : Meters B S) (F : Steps S M (PowerSeries ℂ))

theorem gate_eq_warped_view
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.gate m q F =
      warped (fromJet m (H q)) (t.view m q H F) (intoJet m (H 0)) := by
  rw [view, warped_warped, fromJet_mul_intoJet_self m h, fromJet_mul_intoJet_self m k,
    warped_id]

theorem view_eq_warped (H' : Meters B S)
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a)
    (h' : AnalyticAt ℂ (localMat (H' 0)) B.a)
    (k' : AnalyticAt ℂ (localMat (H' q)) B.a) :
    t.view m q H F =
      warped (germJet m B.a (localMat (H q * (H' q)⁻¹))) (t.view m q H' F)
        (germJet m B.a (localMat (H' 0 * (H 0)⁻¹))) := by
  rw [view, gate_eq_warped_view t m q H' F h' k', warped_warped,
    intoJet_mul_fromJet m k k', intoJet_mul_fromJet m h' h]

theorem view_zero (h : AnalyticAt ℂ (localMat (H 0)) B.a) : t.view m 0 H F = 1 := by
  rw [view, warped, gate_zero, Matrix.mul_one, ← mul_kronecker_mul,
    intoJet_mul_fromJet_self m h, Matrix.one_mul, one_kronecker_one]

theorem view_succ (h : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.view m (q+1) H F =
      warped (intoJet m (H (q+1))) (layout (t.sandwich m q (F q))) (fromJet m (H q))
        * t.view m q H F := by
  rw [view, gate_succ, view, warped_mul _ _ (fromJet_mul_intoJet_self m h)]

end Tape
end OAI511378H1.MumfordTate.L
end
end
end Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_MatSeries

section Mod_OAI_NumberTheory_Transcendence_Shared_BlockHull
section

namespace OAI511378H1

open Real (exp log)
open Matrix
open scoped Matrix.Norms.Operator Kronecker

variable {m n k X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def BlockHull (S : Set (Matrix X Y ℂ)) (h p : ℝ)
    (A : Matrix (m × X) (n × Y) ℂ) : Prop :=
  ∀ i j, HullApprox S h p (A.prodBlock i j)

namespace BlockHull
variable {S : Set (Matrix X Y ℂ)} {A : Matrix (m × X) (n × Y) ℂ}
  {h p : ℝ}

theorem mono (ha : BlockHull S h p A) {g q : ℝ}
    (hg : h ≤ g) (hq : q ≤ p) : BlockHull S g q A :=
  fun i j => (ha i j).mono hg hq

theorem weaken (ha : BlockHull S h p A) {g : ℝ}
    (hg : h ≤ g) : BlockHull S g p A :=
  ha.mono hg le_rfl

theorem widen (ha : BlockHull S h p A) {S' : Set (Matrix X Y ℂ)}
    (hle : S ⊆ S') : BlockHull S' h p A :=
  fun i j => (ha i j).widen hle

theorem zero : BlockHull S h p (0 : Matrix (m × X) (n × Y) ℂ) :=
  fun _ _ => HullApprox.zero

theorem kron_of_small {a : Matrix m n ℂ} {b : Matrix X Y ℂ} {g : ℝ}
    (ha : MatrixApprox.MatSmall h a)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) := by
  intro i j
  rw [prodBlock_kronecker]
  exact hb.smul (ha i j)

theorem kron [Fintype m] [Fintype n] {a : Matrix m n ℂ}
    {b : Matrix X Y ℂ} {g : ℝ}
    (ha : ‖a‖ ≤ exp h)
    (hb : HullApprox S g p b) :
    BlockHull S (h + g) p (a ⊗ₖ b) :=
  kron_of_small (.of_op ha) hb

theorem one [DecidableEq m] [DecidableEq X] {S : Set (Matrix X X ℂ)}
    (hS : 1 ∈ S) : BlockHull S 0 p (1 : Matrix (m × X) (m × X) ℂ) := by
  intro i j
  rw [prodBlock_one]
  split
  · exact .of_mem hS le_rfl (by rw [Real.exp_zero]; exact opNorm_one_le)
  · exact .zero

variable [Fintype n]

theorem mul (ha : BlockHull S h p A) {T : Set (Matrix Y Z ℂ)}
    {U : Set (Matrix X Z ℂ)} {B : Matrix (n × Y) (k × Z) ℂ} {g : ℝ}
    (hb : BlockHull T g p B)
    (hle : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ U) :
    BlockHull U (h + g + 1 + log (Fintype.card n)) p (A * B) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  exact (ha i t).map₂ (hb t j) (mulLinearMap ℂ) linfty_opNorm_mul hle

theorem right [DecidableEq Y] (ha : BlockHull S h p A)
    {b : Matrix n k ℂ} {g : ℝ} (hb : MatrixApprox.MatSmall g b) :
    BlockHull S (g + h + log (Fintype.card n)) p (A * (b ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  intro i j
  rw [prodBlock_mul, ← Finset.card_univ]
  apply HullApprox.sum
  intro t _
  rw [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  exact (ha i t).smul (hb t j)

omit [Fintype n] in
theorem left [DecidableEq X] [Fintype m] [Fintype k]
    (ha : BlockHull S h p A)
    {b : Matrix k m ℂ} {g : ℝ} (hb : ‖b‖ ≤ exp g) :
    BlockHull S (g + h) p ((b ⊗ₖ (1 : Matrix X X ℂ)) * A) := by
  intro i j
  rw [prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul]
  refine HullApprox.sum_smul (fun t _ => ha t j) ?_
  rw [Real.exp_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((b.row_le_opNorm i).trans hb) (Real.exp_nonneg _)

variable [Fintype m]

private theorem bound
    (hb : ∀ i j, ‖A.prodBlock i j‖ ≤ exp h) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) := by
  rw [Real.exp_add, mul_comm]
  exact (opNorm_le_card_block (Real.exp_nonneg _) hb).trans
    (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (Real.exp_nonneg _))

theorem norm_le (ha : BlockHull S h p A) :
    ‖A‖ ≤ exp (h + log (Fintype.card n)) :=
  bound fun i j => (ha i j).1

theorem approx (ha : BlockHull S h p A) :
    ∃ B : Matrix (m × X) (n × Y) ℂ,
      (∀ i j, InHull S (exp h) (B.prodBlock i j)) ∧
      ‖B‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - B‖ ≤ exp (h + log (Fintype.card n) - p) := by
  choose b hb hn he using fun i j => (ha i j).2
  refine ⟨comp m n X Y ℂ (Matrix.of b), hb, bound hn, ?_⟩
  rw [add_sub_right_comm]
  exact bound he

theorem extract {ι : Type*} [Fintype ι]
    (ha : BlockHull S h p A) (v : ι → Matrix X Y ℂ)
    (hv : S ⊆ Set.range v) :
    ∃ c : ι → Matrix m n ℂ,
      (∀ a, MatrixApprox.MatSmall h (c a)) ∧
      ‖∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n)) ∧
      ‖A - ∑ a, c a ⊗ₖ v a‖ ≤ exp (h + log (Fintype.card n) - p) := by
  obtain ⟨B, hb, hB⟩ := ha.approx
  choose d hd he using fun i j => (hb i j).coefficients v hv
  let c (a) := Matrix.of (fun i j => d i j a)
  have eqn : ∑ a, c a ⊗ₖ v a = B := by
    refine prodBlock_ext fun i j => ?_
    simp only [prodBlock_sum, prodBlock_kronecker]
    exact he i j
  exact ⟨c, fun a i j => (Finset.single_le_sum
    (fun k _ => norm_nonneg (d i j k)) (Finset.mem_univ a)).trans (hd i j), eqn.symm ▸ hB⟩

end BlockHull
end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_Shared_BlockHull

section Mod_OAI_NumberTheory_Transcendence_Shared_HullCauchy
section
namespace OAI511378H1

open Real (exp)
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {z : ℂ} {f : ℂ → E}

theorem circleAverage_mem_closure [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere z r)) (hm : ∀ w ∈ sphere z r, f w ∈ s) :
    Real.circleAverage f z r ∈ closure s := by
  rw [Real.circleAverage_eq_intervalAverage]
  apply hs.set_average_mem_closure
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact .of_forall fun θ => hm _ (circleMap_mem_sphere _ hr θ)
  · rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hf.circleIntegrable hr).1

variable [NormedSpace ℂ E]
  {S : Set E} {h p : ℝ}

theorem HullApprox.of_mem_closure {x : E}
    (hx : x ∈ closure {z | HullApprox S h p z}) {h' : ℝ} (hh : h < h') :
    HullApprox S h' p x := by
  have hb := Real.exp_lt_exp.mpr hh
  have he := Real.exp_lt_exp.mpr (sub_lt_sub_right hh p)
  obtain ⟨z, ⟨hz, y, hy, hy', herr⟩, hdist⟩ := Metric.mem_closure_iff.mp hx _
    (lt_min (sub_pos.mpr hb) (sub_pos.mpr he))
  rw [dist_eq_norm, lt_min_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt] at hdist
  exact ⟨by
    rw [← sub_add_cancel x z]
    exact (norm_add_le ..).trans ((add_le_add le_rfl hz).trans hdist.1.le),
    y, hy.mono hb.le, hy'.trans hb.le, by
      rw [← sub_add_sub_cancel x z y]
      exact (norm_add_le ..).trans ((add_le_add le_rfl herr).trans hdist.2.le)⟩

variable [CompleteSpace E]

theorem iteratedDeriv_coeff_eq_circleAverage (hr : 0 < r) (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball z r)) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z =
      Real.circleAverage (fun w => ((w-z)^n)⁻¹ • f w) z r := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [one_div, pow_succ, mul_inv_rev] at hh
  simp only [smul_smul]
  rw [hh, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

theorem hullApprox_iteratedDeriv (n : ℕ) {k : ℝ} (hr : exp (-k) ≤ r)
    (hf : DiffContOnCl ℂ f (ball z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) :
    HullApprox S (n * k + h + 1) p ((n.factorial : ℂ)⁻¹ • iteratedDeriv n f z) := by
  have hr' := (Real.exp_pos _).trans_le hr
  have hw {w} (h : w ∈ sphere z r) : ‖w - z‖ = r := by
    rw [← dist_eq_norm]; exact h
  rw [iteratedDeriv_coeff_eq_circleAverage hr' _ hf]
  refine HullApprox.of_mem_closure ?_ (lt_add_of_pos_right _ zero_lt_one)
  refine circleAverage_mem_closure (HullApprox.convex S _ _) hr'.le ?_ ?_
  · exact ContinuousOn.smul
      (((continuousOn_id.sub continuousOn_const).pow n).inv₀ fun _ h =>
        pow_ne_zero _ (norm_pos_iff.mp (hr'.trans_eq (hw h).symm)))
      (hf.continuousOn_ball.mono sphere_subset_closedBall)
  · intro w hm
    refine (hb w hm).smul ?_
    rw [norm_inv, norm_pow, hw hm, ← inv_pow, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) ?_ n
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hr

end OAI511378H1
end
end Mod_OAI_NumberTheory_Transcendence_Shared_HullCauchy

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Matrix
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MumfordTate.L
variable {Y X : Type} {n m : ℕ} {k h p : ℝ} {z : ℂ}

variable [Fintype X] [Fintype Y]

theorem translateMat_taylor (a z : ℂ) (i : Fin n) (j : Fin m) :
    translateMat n m (z-a) i j =
      PowerSeries.coeff i.val (taylorSeries z (fun w => (w-a)^j.val)) := by
  have hid : AnalyticAt ℂ (fun w => w) z := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ => a) z := analyticAt_const
  rw [taylorSeries_fun_pow (hid.fun_sub hc), taylorSeries_fun_sub hid hc,
    taylorSeries_const, translateMat, of_apply, Polynomial.taylor_pow,
    Polynomial.taylor_X, ← Polynomial.coeff_coe]
  simp [add_sub_assoc]

variable {f : ℂ → Matrix Y X ℂ} {S : Set (Matrix Y X ℂ)}

theorem blockHull_conv {r : ℝ}
    (hk : 0 ≤ k) (hr : exp (-k) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) (m n : ℕ) :
    BlockHull S (m * k + h + 1) p (conv m n (matSeries z f)) := by
  have ha := hf z (mem_closedBall_self ((Real.exp_nonneg _).trans hr))
  intro i j
  by_cases hl : j.val ≤ i.val
  · have eqn : (conv m n (matSeries z f)).prodBlock i j =
        (matSeries z f).map (PowerSeries.coeff (i.val - j.val)) := by
      ext; simp [conv, hl]
    rw [eqn, matSeries_coeff ha, tcoeff]
    exact (hullApprox_iteratedDeriv _ hr
      (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb).weaken
        (by gcongr; omega)
  · have eqn : (conv m n (matSeries z f)).prodBlock i j = 0 := by
      ext; simp [conv, hl]
    rw [eqn]
    exact .zero

variable [DecidableEq X]

theorem germJet_translate_block (hf : AnalyticAt ℂ f z) (a : ℂ)
    (i : Fin n) (j : Fin m) :
    (germJet n z f *
        (translateMat n m (z-a) ⊗ₖ (1 : Matrix X X ℂ))).prodBlock i j =
      tcoeff (fun w => (w-a)^j.val • f w) z i := by
  have hu : AnalyticAt ℂ (fun w => (w-a)^j.val) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_pow _
  rw [← matSeries_coeff (hu.fun_smul hf), prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  ext l x
  simp only [Matrix.sum_apply, Matrix.smul_apply, prodBlock_apply, germJet, conv,
    of_apply, translateMat_taylor, smul_eq_mul, map_apply, matSeries_apply]
  rw [taylorSeries_fun_mul hu (hf.op_apply l x), mul_comm,
    ← coeff_mul_range i n _ _ (by intros; omega)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem OnDisk.analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : OnDisk k h z f) : AnalyticAt ℂ f z :=
  hf.diff.differentiableOn.analyticAt (ball_mem_nhds _ (Real.exp_pos _))

variable [DecidableEq Y] {t : ℕ}

theorem Trail.matrix {z : ℕ → ℂ} {f : ℕ → ℂ → Matrix Y X ℂ}
    (hf : Trail k h t z f) (hk : 1 ≤ k) (a : ℂ)
    (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (m : ℕ) :
    Paid (h - 90*k*m)
      ((tau m t z ⊗ₖ (1 : Matrix Y Y ℂ)) * germJet (len m t) (z 0) (f 0) *
          (translateMat (len m t) m (z 0 - a) ⊗ₖ (1 : Matrix X X ℂ)) -
        germJet m (z t) (f t) * (translateMat m m (z t - a) ⊗ₖ (1 : Matrix X X ℂ))) := by
  have hk0 := zero_le_one.trans hk
  rw [Matrix.mul_assoc]
  refine (Paid.blocks (a := h - 91*k*m) ?_).mono ?_
  · intro i j
    rw [prodBlock_sub, prodBlock_mul]
    simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul,
      germJet_translate_block (hf.disk 0 (Nat.zero_le _)).analytic,
      germJet_translate_block (hf.disk _ le_rfl).analytic]
    refine Paid.of_op ?_
    rw [norm_sub_rev]
    refine ((hf.monomial hk a ha j).acc hk m i).trans ?_
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    rw [Real.exp_le_exp]
    nlinarith
  · rw [Fintype.card_fin]
    nlinarith [fee_le (K := ℂ)]

theorem paid_tau {K : Type} [NormedField K] (m t : ℕ) (z : ℕ → K)
    (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    Paid ((5 + 2*h) * len m t) (tau m t z) := by
  refine (Paid.entries (tau_small m t z hh hz)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]

theorem paid_translate {K : Type} [NormedField K] (m n : ℕ)
    {a : K} (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    Paid ((2 + h) * n) (translateMat m n a) := by
  refine (Paid.entries (translateMat_small m n hh ha)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]

end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Matrix

section Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_TapeRank
section

noncomputable section

namespace OAI511378H1
open Matrix
open scoped Kronecker Polynomial PowerSeries

namespace MatrixApprox.LowRank

variable {K S T U X Y Z : Type*} [Field K] {a b : ℝ}

section
variable [Fintype T] {A B C : Matrix S T K}

theorem sub_symm (h : LowRank a (A - B)) : LowRank a (B - A) := by
  simpa using h.neg

theorem sub_trans (h : LowRank a (A - B)) (k : LowRank b (B - C)) :
    LowRank (a + b) (A - C) := by simpa only [sub_add_sub_cancel] using h.add k

theorem sub_right [Fintype U] (h : LowRank a (A - B)) (C : Matrix T U K) :
    LowRank a (A * C - B * C) := by rw [← Matrix.sub_mul]; exact h.mul_right C

theorem sub_left [Fintype S] (h : LowRank a (A - B)) (C : Matrix X S K) :
    LowRank a (C * A - C * B) := by rw [← Matrix.mul_sub]; exact h.mul_left C
end

theorem squares [Fintype T] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {A : Matrix S T K} {B : Matrix T U K}
    {A' : Matrix X Y K} {B' : Matrix Y Z K}
    {P : Matrix S X K} {Q : Matrix T Y K} {R : Matrix U Z K}
    (h : LowRank a (A * Q - P * A')) (k : LowRank b (B * R - Q * B')) :
    LowRank (a + b) ((A * B) * R - P * (A' * B')) := by
  rw [add_comm a, Matrix.mul_assoc]
  refine (k.sub_left A).sub_trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact h.sub_right B'

variable [Fintype T] {n d : ℕ}

theorem high_cols {A : Matrix S (Fin n × T) K}
    (h : ∀ i j, j.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A := by
  let P := fun j : Fin n × T => ¬(j.1.val + d < n)
  refine (of_cols P (fun i j hj => h i j (not_not.mp hj))).mono ?_
  let f : {j // P j} → Fin d × T := fun j => (⟨j.val.1.rev.val, by
    have := j.property
    dsimp only [P] at this
    rw [Fin.val_rev]
    omega⟩, j.val.2)
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Prod.ext
    (Fin.rev_injective (Fin.ext (congrArg (fun x => x.1.val) e))) (by have := congrArg Prod.snd e; exact this))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin] at this
  exact_mod_cast this

theorem high_rows [Fintype S] {A : Matrix (Fin n × T) S K}
    (h : ∀ i j, i.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A :=
  (high_cols (A := Aᵀ) (fun i j => h j i)).transpose

end MatrixApprox.LowRank
namespace MumfordTate.L
open MatrixApprox

theorem translateMat_eq_shiftMatrix {K : Type} [CommSemiring K] (m n : ℕ) (x : K) :
    translateMat m n x = shiftMatrix m n x :=
  Matrix.ext fun _ _ => translateMat_apply ..

variable {K I J S T : Type} [Field K] [Fintype J] {d : ℕ}

open Polynomial in

theorem lowRank_testPoly {n : ℕ} (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) {M N : Matrix S (Fin n × J) K}
    (h : ∀ U : Matrix J Unit K[X], (∀ i j, (U i j).degree < n) →
      (∀ i j, ((A * U) i j).degree < n) →
      M * packPoly n U = N * packPoly n U) :
    LowRank (d * Fintype.card J) (M - N) := by
  classical
  refine LowRank.high_cols fun i j hj => ?_
  let U : Matrix J Unit K[X] := of fun k _ => if k = j.2 then X^j.1.val else 0
  have col (L : Matrix S (Fin n × J) K) : (L * packPoly n U) i () = L i j := by
    have hw (k : Fin n × J) : packPoly n U k () = if k = j then 1 else 0 := by
      by_cases e : k.2 = j.2 <;>
        simp [packPoly_apply, U, e, Prod.ext_iff, coeff_X_pow, Fin.ext_iff]
    simp [Matrix.mul_apply, hw]
  rw [Matrix.sub_apply, ← col M, ← col N, sub_eq_zero, h U]
  · intro k t
    simp only [U, of_apply]
    split
    · rw [degree_X_pow]; exact Nat.cast_lt.mpr j.1.isLt
    · simp
  intro k t
  simp only [Matrix.mul_apply, U, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_X_pow, add_comm]
  exact (Nat.add_le_add_left (ha k _) _).trans_lt hj

variable [Fintype I]

theorem lowRank_conv_poly (m n : ℕ) (B : Matrix S I K⟦X⟧) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      (conv m n B * conv n n (asSeries A) - conv m n (B * asSeries A)) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, conv_mul_packPoly _ _ hu, conv_mul_packPoly _ _ hu,
    Matrix.mul_assoc, ← asSeries_mul]
  exact conv_mul_packPoly B _ hau

variable [DecidableEq I] [DecidableEq J]

theorem lowRank_shift_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries A) -
        conv m m (asSeries (move x A)) * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K))) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_packPoly _ _ hu, ← asSeries_mul,
    ← packPoly, shiftMatrix_mul_packPoly _ _ _ hau, shiftMatrix_mul_packPoly _ _ _ hu,
    move_mul, packPoly, packPoly, asSeries_mul, conv_mul_pack le_rfl]

theorem lowRank_shift_poly' (m n : ℕ) (x y : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix I I K)) * conv n n (asSeries (move x A)) -
        conv m m (asSeries (move y A)) * (shiftMatrix m n (y - x) ⊗ₖ (1 : Matrix J J K))) := by
  simpa only [move_move, sub_add_cancel] using lowRank_shift_poly (d := d) m n (y - x)
    (move x A) (fun i j => by rw [move_apply, Polynomial.natDegree_taylor]; exact ha i j)

open Curves.Continuation

private theorem lowRank_zeroSteps (m : ℕ) (C : Matrix (Fin m × I) (Fin m × J) K) :
    LowRank 0 (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix I I K)) * C -
      C * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix J J K))) := by
  simp [LowRank.zero]

theorem kronMulOne {R α β γ δ : Type*} [CommSemiring R] [Fintype β]
    [Fintype δ] [DecidableEq δ]
    (A : Matrix α β R) (B : Matrix β γ R) :
    (A * B) ⊗ₖ (1 : Matrix δ δ R) =
      (A ⊗ₖ (1 : Matrix δ δ R)) * (B ⊗ₖ (1 : Matrix δ δ R)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem lowRank_tau_poly (m t : ℕ) (z : ℕ → K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (t * d * (Fintype.card J : ℝ))
      ((tau m t z ⊗ₖ 1) * conv (len m t) (len m t) (asSeries (move (z 0) A)) -
        conv m m (asSeries (move (z t) A)) * (tau m t z ⊗ₖ 1)) := by
  induction t generalizing z with
  | zero =>
    rw [tau, Nat.cast_zero, zero_mul, zero_mul]
    exact lowRank_zeroSteps m _
  | succ t ih =>
    rw [tau, translateMat_eq_shiftMatrix, kronMulOne, kronMulOne, Nat.cast_succ, add_mul,
      one_mul, add_mul]
    exact (ih (fun i => z (i+1))).squares (lowRank_shift_poly' _ _ _ _ _ ha)

theorem lowRank_trim_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      ((trim m n x ⊗ₖ 1) * conv n n (asSeries A) -
        conv m m (asSeries A) * (trim m n x ⊗ₖ 1)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  rw [trim, kronMulOne, kronMulOne, two_mul]
  exact h.squares (lowRank_shift_poly m n x A ha)

namespace Tape

variable (t : Tape K) (m i : ℕ)

theorem lowRank_shifts_poly (j : ℕ) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (j * (2 * (d * (Fintype.card J : ℝ))))
      ((t.shifts m i j ⊗ₖ 1) * conv (t.len m j) (t.len m j) (asSeries A) -
        conv m m (asSeries A) * (t.shifts m i j ⊗ₖ 1)) := by
  induction j with
  | zero =>
    rw [shifts, Nat.cast_zero, zero_mul]
    exact lowRank_zeroSteps m _
  | succ j ih =>
    rw [shifts, kronMulOne, kronMulOne, Nat.cast_succ, add_mul, one_mul]
    exact ih.squares (lowRank_trim_poly _ _ _ _ ha)

variable [Fintype S]

theorem lowRank_sandwich_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank (t.depth * (2 * (d * (Fintype.card J : ℝ))))
      (conv m m (asSeries A) * t.sandwich m i F - t.sandwich m i (asSeries A * F)) := by
  unfold sandwich
  rw [← conv_mul_conv le_rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (t.lowRank_shifts_poly m i _ A ha).sub_symm.sub_right _

omit [DecidableEq I] [DecidableEq J] in
theorem lowRank_sandwich_right [DecidableEq S] (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * (Fintype.card J : ℝ))
      (t.sandwich m i F * conv m m (asSeries A) - t.sandwich m i (F * asSeries A)) := by
  unfold sandwich
  rw [Matrix.mul_assoc]
  exact (lowRank_conv_poly _ _ F A ha).sub_left _

def sandwichAt (x : K) (F : Matrix I J K⟦X⟧) : Matrix (Fin m × I) (Fin m × J) K :=
  (shiftMatrix m m x ⊗ₖ (1 : Matrix I I K)) * t.sandwich m i F * (shiftMatrix m m (-x) ⊗ₖ (1 : Matrix J J K))

variable [DecidableEq S] (x : K)

theorem lowRank_sandwichAt_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank ((1 + t.depth * 2) * (d * (Fintype.card J : ℝ)))
      (conv m m (asSeries (move x A)) * t.sandwichAt m i x F -
        t.sandwichAt m i x (asSeries A * F)) := by
  unfold sandwichAt
  rw [add_mul, one_mul, mul_assoc (t.depth : ℝ), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply LowRank.sub_right
  refine ((lowRank_shift_poly m m x A ha).sub_symm.sub_right _).sub_trans ?_
  rw [Matrix.mul_assoc]
  exact (t.lowRank_sandwich_left m i A ha F).sub_left _

theorem lowRank_sandwichAt_right (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      (t.sandwichAt m i x F * conv m m (asSeries (move x A)) -
        t.sandwichAt m i x (F * asSeries A)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  simp only [sandwichAt, Matrix.mul_assoc]
  rw [two_mul]
  apply LowRank.sub_left
  refine (h.sub_left _).sub_trans ?_
  rw [← Matrix.mul_assoc]
  exact (t.lowRank_sandwich_right m i F A ha).sub_right _

theorem shifts_eq_tau (j : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ j, t.len m k = Curves.Continuation.len m k)
    (hz : ∀ k < j, t.center i k = z (j - k)) :
    shiftMatrix m m (z j) * t.shifts m i j =
      tau m j z * shiftMatrix (Curves.Continuation.len m j) (t.len m j) (z 0) := by
  induction j generalizing z with
  | zero =>
    rw [shifts, tau]
    change shiftMatrix m m (z 0) * (1 : Matrix (Fin m) (Fin m) K) =
      (1 : Matrix (Fin m) (Fin m) K) * shiftMatrix m m (z 0)
    rw [Matrix.mul_one, Matrix.one_mul]
  | succ j ih =>
    have e := ih (fun k => z (k+1)) (fun k hk => hlen k (by omega))
      (fun k hk => by rw [hz k (by omega), show j+1-k = j-k+1 by omega])
    rw [shifts, ← Matrix.mul_assoc, e, tau, translateMat_eq_shiftMatrix, hz j (by omega),
      Nat.add_sub_cancel_left, Matrix.mul_assoc, Matrix.mul_assoc,
      shiftMatrix_mul_shiftMatrix _ (hlen (j+1) le_rfl).le, sub_add_cancel,
      hlen j (by omega), shiftMatrix_mul_trim]

end Tape

theorem conv_const_shift_zero {R I J : Type} [CommSemiring R] (m n : ℕ)
    (A : Matrix I J R) :
    conv m n (A.map PowerSeries.C) = shiftMatrix m n (0 : R) ⊗ₖ A := by
  ext i j
  simp only [conv, of_apply, map_apply, kroneckerMap_apply, PowerSeries.coeff_C,
    shiftMatrix_zero_apply]
  split_ifs <;> first | omega | simp

theorem conv_one_shift_zero {R I : Type} [CommSemiring R] [DecidableEq I] (m n : ℕ) :
    conv m n (1 : Matrix I I R⟦X⟧) = shiftMatrix m n (0 : R) ⊗ₖ 1 := by
  simpa using conv_const_shift_zero m n (1 : Matrix I I R)

omit [Fintype I] [DecidableEq I] in
theorem conv_mul_shiftMatrix (m n : ℕ) (x : K) (F : Matrix I J K⟦X⟧) :
    conv m m F * (shiftMatrix m n x ⊗ₖ (1 : Matrix J J K)) =
      conv m n F * (shiftMatrix n n x ⊗ₖ (1 : Matrix J J K)) := by
  have hs : shiftMatrix m n x = shiftMatrix m n (0 : K) * shiftMatrix n n x := by
    rw [shiftMatrix_mul_shiftMatrix _ le_rfl, zero_add]
  rw [hs, kronMulOne, ← conv_one_shift_zero, ← Matrix.mul_assoc, conv_mul_conv le_rfl,
    Matrix.mul_one]

open Curves in
theorem Tape.sandwichAt_eq_tau (t : Tape K) (m i : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ t.depth, t.len m k = Continuation.len m k)
    (hz : ∀ k < t.depth, t.center i k = z (t.depth - k))
    (h0 : z 0 = 0) (F : Matrix I J K⟦X⟧) :
    t.sandwichAt m i (z t.depth) F =
      (tau m t.depth z ⊗ₖ (1 : Matrix I I K)) * conv (Continuation.len m t.depth) (Continuation.len m t.depth) F *
        (shiftMatrix (Continuation.len m t.depth) m (-z t.depth) ⊗ₖ (1 : Matrix J J K)) := by
  rw [sandwichAt, sandwich, ← Matrix.mul_assoc, ← kronMulOne,
    t.shifts_eq_tau m i _ z hlen hz, h0, hlen _ le_rfl, shiftMatrix_zero, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_shiftMatrix (Continuation.len m t.depth) m]

end MumfordTate.L
end OAI511378H1
end
end
end Mod_OAI_NumberTheory_Transcendence_MumfordTate_L_TapeRank

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Passage
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MumfordTate.L MatrixApprox
open Real (log)

variable {ι : Type} [Fintype ι] {k p : ℝ} {t m : ℕ}

def disk (k : ℝ) (z : ℂ) : Set ℂ := closedBall z (exp (-k))

lemma mem_disk (z : ℂ) : z ∈ disk k z := mem_closedBall_self (Real.exp_nonneg _)

lemma disk_mem (z : ℂ) : disk k z ∈ 𝓝 z := closedBall_mem_nhds _ (Real.exp_pos _)

def DiskHull (k : ℝ) (m : ℕ) (p : ℝ) (S : Set (Matrix ι ι ℂ))
    (z : ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ w ∈ disk k z, AnalyticAt ℂ f w ∧ HullApprox S m p (f w)

structure Journey (k : ℝ) (t : ℕ) (z : ℕ → ℂ) : Prop where
  large : 1 ≤ k
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  size : ∀ i ≤ t, ‖z i - z t‖ ≤ exp k

structure Passage (k : ℝ) (t m : ℕ) (p : ℝ) (z : ℕ → ℂ)
    (S : Set (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) where
  f : ℕ → ℂ → Matrix ι ι ℂ
  g : ℂ → Matrix ι ι ℂ
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
  last : ∀ᶠ w in 𝓝 (z t), g w * f t w = T
  Sf : Set (Matrix ι ι ℂ)
  Sg : Set (Matrix ι ι ℂ)
  mul : ∀ a ∈ Sg, ∀ b ∈ Sf, a * b ∈ S
  disk_f : ∀ i ≤ t, DiskHull k m p Sf (z i) (f i)
  disk_g : DiskHull k m p Sg (z t) g

variable {S S' : Set (Matrix ι ι ℂ)}

namespace DiskHull

variable {z : ℂ} {f : ℂ → Matrix ι ι ℂ} (hf : DiskHull k m p S z f)
include hf

lemma analytic : AnalyticAt ℂ f z := (hf z (mem_disk _)).1

lemma analyticOnNhd : AnalyticOnNhd ℂ f (closedBall z (exp (-k))) :=
  fun w hw => (hf w hw).1

lemma onDisk : OnDisk k m z f where
  diff := hf.analyticOnNhd.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  bound w hw := (hf w (sphere_subset_closedBall hw)).2.norm_le

lemma paid (hk : 0 ≤ k) (n : ℕ) :
    Paid (m + n*k + n) (germJet n z f) :=
  paid_conv_matSeries n n hk le_rfl hf.analyticOnNhd hf.onDisk.bound

lemma hull (hk : 0 ≤ k) (n : ℕ) :
    BlockHull S (n*k + m + 1) p (germJet n z f) :=
  blockHull_conv hk le_rfl hf.analyticOnNhd (fun w hw =>
    (hf w (sphere_subset_closedBall hw)).2) n n

end DiskHull

variable {z : ℕ → ℂ}

lemma Journey.nonneg (j : Journey k t z) : 0 ≤ k := zero_le_one.trans j.large

lemma Journey.toll (j : Journey k t z) (m : ℕ) :
    Paid (5 * len m t) (tau m t z) := by
  simpa only [mul_zero, add_zero] using paid_tau m t z le_rfl
    (fun i hi => (j.step i hi).trans (Real.exp_le_exp.mpr (by linarith only [j.large])))

namespace Passage
variable {T : Matrix ι ι ℂ} (a : Passage k t m p z S T)

lemma trail (j : Journey k t z) : Trail k m t z a.f where
  disk i hi := (a.disk_f i hi).onDisk
  step := j.step
  germ := a.germ

lemma finish :
    germJet m (z t) a.g * germJet m (z t) (a.f t) =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T := by
  rw [← germJet_mul m a.disk_g.analytic (a.disk_f t le_rfl).analytic,
    germJet_congr m (f' := fun _ => T) a.last, germJet_const]

variable [DecidableEq ι]

def eval : Matrix (Fin m × ι) (Fin (len m t) × ι) ℂ :=
  germJet m (z t) a.g *
    (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) *
    germJet (len m t) (z 0) (a.f 0)

lemma low (j : Journey k t z) :
    Paid (-80*k*m)
      (a.eval * (translateMat (len m t) m (z 0 - z t) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) := by
  have h := (a.trail j).matrix j.large (z t) j.size m
  rw [sub_self, translateMat_zero, one_kronecker_one, Matrix.mul_one] at h
  have h' := (a.disk_g.paid j.nonneg m).mul h
  rw [Matrix.mul_sub, a.finish, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h'
  exact h'.mono (by nlinarith [j.large])

lemma hull (j : Journey k t z) (hm : 1 ≤ (m : ℝ)) :
    BlockHull S (16*k*len m t) p a.eval := by
  rw [eval, Matrix.mul_assoc]
  refine ((a.disk_g.hull j.nonneg m).mul
    (((a.disk_f 0 (Nat.zero_le _)).hull j.nonneg _).left (j.toll m).op)
    a.mul).weaken ?_
  have hl : (m : ℝ) ≤ len m t := Nat.cast_le.mpr (le_len ..)
  rw [Fintype.card_fin]
  nlinarith [j.large, Real.log_le_self (Nat.cast_nonneg m)]

lemma lowRank {p' : ℝ} (b : Passage k t m p' z S' T)
    {P : ℂ → Matrix ι ι ℂ} {d : ℕ} (hp : Poly d P)
    (hf : b.f 0 =ᶠ[𝓝 (z 0)] fun w => P w * a.f 0 w)
    (hg : a.g =ᶠ[𝓝 (z t)] fun w => b.g w * P w) :
    LowRank (t * (d : ℝ) * Fintype.card ι) (a.eval - b.eval) := by
  have commute :
      LowRank (t * (d : ℝ) * Fintype.card ι)
        ((tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) * germJet (len m t) (z 0) P -
          germJet m (z t) P * (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    choose c hc heq using fun i j => Poly.iff_eval.mp (hp.entry i j)
    have he : P = fun w => (Matrix.of c).map (Polynomial.eval w) :=
      funext fun w => Matrix.ext fun i j => heq i j w
    rw [he, germJet, germJet, matSeries_poly, matSeries_poly]
    exact lowRank_tau_poly m t z (Matrix.of c) hc
  rw [eval, eval, germJet_congr m hg, germJet_congr _ hf,
    germJet_mul m b.disk_g.analytic (hp.analyticAt _),
    germJet_mul _ (hp.analyticAt _) (a.disk_f 0 (Nat.zero_le _)).analytic]
  simpa only [Matrix.mul_assoc] using
    (commute.sub_symm.sub_left (germJet m (z t) b.g)).sub_right
      (germJet (len m t) (z 0) (a.f 0))

end Passage
end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Passage

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Course
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MatrixApprox

variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}

structure Course (R k : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  radius : 1 ≤ R
  large : overhead (4 * R) ≤ k
  chain : Chain R (exp (-1000*k)) t z

namespace Course
variable (c : Course R k t z) {i : ℕ}
include c

lemma pos : 0 < R := one_pos.trans_le c.radius

lemma four : 4 * R ≤ overhead (4 * R) := overhead_ge (by linarith [c.radius])

lemma large' : 1 ≤ k := by linarith [c.radius, c.four, c.large]

lemma small : exp (-k) ≤ 1 / overhead (4 * R) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith [c.four, c.pos]) (by linarith [Real.add_one_le_exp k, c.large])

lemma close : exp (-k) ≤ 1 / R / 4 :=
  c.small.trans (by
    rw [div_div, mul_comm R]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) c.pos) c.four)

lemma spacing : exp (-1000*k) ≤ 1 / R / 2 :=
  (Real.exp_le_exp.mpr (show -1000*k ≤ -k by linarith [c.large'])).trans
    (c.close.trans (by linarith [Real.exp_pos (-k), c.close]))

lemma journey : Journey k t (fun i => (z i : ℂ)) where
  large := c.large'
  step i hi := by
    rw [← dist_eq_norm, dist_comm]
    exact c.chain.dist_le hi
  size i hi :=
    (norm_sub_le ..).trans ((add_le_add (c.chain.inCore hi).norm_le
      (c.chain.inCore le_rfl).norm_le).trans
        (by linarith [Real.add_one_le_exp k, c.large, c.four, c.pos]))

lemma disk_edge (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4 * R) (z i) y ∧ dist (z i) y ≤ 1 / overhead (4 * R) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by
    linarith [Real.exp_pos (-k), c.close]))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz c.radius (h.trans c.close)).mono
    (by linarith [c.pos]) (by linarith [c.pos]), h.trans c.small⟩

variable {s : System A ι}

lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * R) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * R) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step hw,
    by rw [System.along, s.forward_coe, s.trans]⟩

def raw (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain c.spacing hi
  last := .of_forall fun w => by
    rw [System.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))

lemma gauge_end (g : s.BackwardGauge (4 * R) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := k) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he hd).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]

def localized (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * R) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain c.spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, System.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * R) g.L (z 0) (z t)
  Sg := s.atoms (4 * R) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he hd
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩

lemma rank (g : s.BackwardGauge (4 * R) X t m (z t)) :
    LowRank (Fintype.card ι * (m : ℝ) / X) ((c.raw g).eval - (c.localized g).eval) := by
  refine ((c.raw g).lowRank (c.localized g) g.poly .rfl (c.gauge_end g)).mono ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g.degree (Nat.cast_nonneg _)

end Course
end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Course

section Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Conclusion
section
noncomputable section

namespace OAI511378H1.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MatrixApprox MumfordTate.L
open Real (log)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m t n : ℕ}

theorem cut_small {d : ℂ} {F : Matrix (Fin m × ι) (Fin n × ι) ℂ}
    {T : Matrix ι ι ℂ} {j : ℝ}
    (h : Paid j (F * (translateMat n m d ⊗ₖ (1 : Matrix ι ι ℂ)) -
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T)) :
    MatSmall j (cut d F.prodSwap - T ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  rw [← MatSmall.prodSwap_iff, cut, prodSwap_sub, prodSwap_mul,
    prodSwap_prodSwap, prodSwap_kron, prodSwap_kron]
  exact h.small

variable {R k X : ℝ}

theorem Passage.model {z : ℕ → ℂ} {S S' : Set (Matrix ι ι ℂ)}
    {T : Matrix ι ι ℂ} {r : ℝ}
    (a : Passage k t m (4*X*m) z S' T)
    (b : Passage k t m (4*X*m) z S T)
    (j : Journey k t z) (hm : 1 ≤ (m : ℝ))
    (hx : 1000*k*len m t ≤ X*m)
    (hr : LowRank r (a.eval - b.eval)) :
    HasModel (20*k*len m t) (-2*X*m) r (-40*k*m) S (z 0 - z t) T a.eval.prodSwap := by
  have h1 : (m : ℝ) ≤ k*m := le_mul_of_one_le_left (by positivity) j.large
  have h2 : k*m ≤ k*len m t := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_len ..)) j.nonneg
  have bound :
      16*k*len m t + log (Fintype.card (Fin (len m t))) ≤ 20*k*len m t := by
    rw [Fintype.card_fin]
    nlinarith only [j.large, Real.log_le_self (Nat.cast_nonneg (len m t))]
  obtain ⟨M, hb, hn, he⟩ := (b.hull j hm).approx
  have err : Paid (-2*X*m) (M - b.eval) := by
    rw [norm_sub_rev] at he
    exact (Paid.of_op he).mono (by linarith only [bound, hx, h2, h1, hm])
  have hr' : LowRank r (b.eval - a.eval) := neg_sub a.eval b.eval ▸ hr.neg
  refine ⟨((MatSmall.of_op (a.hull j hm).norm_le).mono bound).prodSwap,
    (cut_small (a.low j)).mono (by linarith only [h1, hm]),
    M.prodSwap, mem_allowed_iff.mpr (fun i l => (hb i l).mem_span),
    ((MatSmall.of_op hn).mono bound).prodSwap, ?_,
    (Near.of_corrected err.small hr').symm.prodSwap⟩
  have test := paid_translate (len m t) m j.nonneg (j.size _ (Nat.zero_le _))
  have htest : -2*X*m + (2+k)*m ≤ -80*k*m := by linarith only [hx, h2, h1, hm]
  have acc := ((err.mul (test.kron_one ι)).mono htest).add (b.low j)
  rw [Matrix.sub_mul, sub_add_sub_cancel] at acc
  exact (cut_small acc).mono (by linarith only [h1, hm, fee_le (K := ℂ)])

theorem prodSwap_conv {K I J : Type} [Semiring K] (m : ℕ) (F : Matrix I J (PowerSeries K)) :
    (conv m m F).prodSwap = jetMat m F :=
  Matrix.ext fun i j => (jetMat_apply m F i j).symm

variable {A : Finset ℂ} {s : System A ι} {z : ℕ → U A}

theorem Course.raw_eval (c : Course R k t z)
    (g : s.BackwardGauge (4 * R) X t m (z t)) :
    (c.raw g).eval.prodSwap = s.full m t z := by
  simp only [Passage.eval, raw, s.along_zero, germJet, prodSwap_mul, prodSwap_kron, prodSwap_conv]
  rfl

end

theorem ContinuationClaim.assemblyStep [KernelClaim] : ContinuationClaim := by
  intro R k0 hR hk0
  let k := max k0 (overhead (4 * R))
  have hk : 1 ≤ k := hk0.trans (le_max_left ..)
  refine ⟨exp (-1000*k), Real.exp_pos _, fun t => ?_⟩
  have ht : 1 ≤ (2 : ℝ)^t := one_le_pow₀ (by norm_num)
  refine ⟨20*k*2^t + 4, by nlinarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * overhead (4 * R) * (t + 1)),
    eventually_ge_atTop (1000*k*2^t), eventually_ge_atTop (4 : ℝ)]
      with X hlarge hprec hx
  intro m hm A hg ι ι' ι'' _ _ _ _ s z hz a b hd hs ha hb
  have huge : 1 ≤ X^20 := one_le_pow₀ (by linarith only [hx])
  have control : s.Control (exp (X^20)) (2 * (m / X^20)) := by
    intro x y h
    rw [two_mul, Real.exp_add]
    exact (hs h).op.trans (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))
  have hle : R ≤ 4 * R := by linarith only [hR]
  obtain ⟨g⟩ := s.exists_backwardGauge (hg.mono hle)
    ((hz.inCore le_rfl).mono hg.pos hle) hlarge hm control
  have c : Course R k t z := ⟨hg.one_le, le_max_right .., hz⟩
  have hl : (len m t : ℝ) = 2^t * m := by rw [len_eq]; push_cast; rfl
  have modeled := (c.raw g).model (c.localized g) c.journey (huge.trans hm)
    (by rw [hl, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hprec (by positivity))
    (c.rank g)
  rw [c.raw_eval] at modeled
  have overhead_le :
      m / X^20 + m / X^20 + log (Fintype.card ι) + log (Fintype.card ι) ≤ 4 * m := by
    have hf : m / X^20 ≤ m := div_le_self (by positivity) huge
    have hlog : log (Fintype.card ι) ≤ m := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h|h
      · rw [← h, Real.log_zero]; exact Nat.cast_nonneg _
      exact ((Real.log_le_iff_le_exp h).mpr hd).trans hf
    linarith only [hf, hlog]
  refine (modeled.transform ha hb overhead_le ?_).mono ?_ ?_ le_rfl ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rw [hl, add_mul, ← mul_assoc]
  · linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m)]
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hk, show k0 ≤ k from le_max_left ..]

end OAI511378H1.Curves.Continuation
end
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Continuation_Conclusion

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_CarrierSpec
noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI511378H1.Curves.Kernel

variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y} {n m : ℕ}

def polygon (v : Fin (n + 1) → U A) : πpath (v 0) (v (Fin.last n)) :=
  Fin.dfoldl n (fun i => πpath (v 0) (v i))
    (fun i q => q.trans (direct (v i.castSucc) (v i.succ))) (.refl (v 0))

lemma polygon_zero (v : Fin 1 → U A) : polygon v = refl (v 0) := by
  rw [polygon, Fin.dfoldl_zero]

lemma polygon_succ (v : Fin (n + 2) → U A) :
    polygon v =
      (polygon (v ∘ Fin.castSucc)).trans
        (direct (v (Fin.last n).castSucc) (v (Fin.last (n + 1)))) := by
  rw [polygon, Fin.dfoldl_succ_last]
  rfl

lemma concat_eq_polygon (v : Fin (n + 1) → U A)
    (F : (i : Fin n) → Path (v i.castSucc) (v i.succ))
    (h : ∀ i, mk (F i) = direct _ _) :
    mk (Path.concat v F) = polygon v := by
  induction n with
  | zero => erw [Path.concat_zero, mk_refl, polygon_zero]
  | succ n ih =>
    erw [Path.concat_succ, mk_trans, polygon_succ, h, ih _ _ (fun i => h _)]
    rfl

lemma polygon_eq_concat (v : Fin (n + 1) → U A)
    (h : ∀ i : Fin n,
      segment ℝ (v i.castSucc : ℂ) (v i.succ) ⊆ U A) :
    polygon v = mk (Path.concat v fun i => segPathRep _ _ (h i)) :=
  (concat_eq_polygon v _ fun i => (direct_eq (h i)).symm).symm

lemma polygon_congr {v w : Fin (n + 1) → U A} (h : v = w) :
    (polygon v).cast (congrFun h.symm 0) (congrFun h.symm _) = polygon w := by
  subst v; simp

inductive Link (V : U A → Prop) (E : U A → U A → Prop) {x : U A} :
    ℕ → {y : U A} → πpath x y → Prop where
| refl : Link V E 0 (.refl x)
| step {n : ℕ} {y z : U A} {p : πpath x y} (hp : Link V E n p)
    (hy : 0 < n → V y) (e : E y z) :
    Link V E (n + 1) (p.trans (direct y z))

namespace Link

variable {V : U A → Prop} {E : U A → U A → Prop}

lemma cast (hp : Link V E n p) {x' y' : U A} (hx : x' = x) (hy : y' = y) :
    Link V E n (p.cast hx hy) := by
  subst x' y'
  simpa using hp

lemma one (e : E x y) : Link V E 1 (direct x y) := by
  simpa only [refl_trans] using (refl (V := V)).step (by simp) e

lemma mono (hp : Link V E n p) {W : U A → Prop} {F : U A → U A → Prop}
    (hw : ∀ x, V x → W x) (hf : ∀ x y, E x y → F x y) :
    Link W F n p := by
  induction hp with
  | refl => exact .refl
  | step _ hy e ih => exact ih.step (fun hn => hw _ (hy hn)) (hf _ _ e)

lemma trans' (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : 0 < n → 0 < m → V y) : Link V E (n + m) (p.trans q) := by
  induction hq with
  | refl => simpa only [Nat.add_zero, trans_refl] using hp
  | @step m z _ _ hq hz e ih =>
    rw [← Nat.add_assoc, ← trans_assoc]
    have hy' : 0 < n → V y := fun hn => hy hn (Nat.zero_lt_succ _)
    refine (ih fun hn _ => hy' hn).step ?_ e
    intro hnm
    cases m with
    | zero =>
      cases hq
      exact hy' hnm
    | succ => exact hz (Nat.zero_lt_succ _)

lemma trans (hp : Link V E n p) {q : πpath y z} (hq : Link V E m q)
    (hy : V y) : Link V E (n + m) (p.trans q) := hp.trans' hq fun _ _ => hy

lemma symm (hp : Link V E n p) (h : ∀ x y, E x y → E y x) :
    Link V E n p.symm := by
  induction hp with
  | refl => exact .refl
  | step _ hy e ih =>
    rw [Nat.add_comm, πpath.symm_of_trans, direct_symm]
    exact (one (h _ _ e)).trans' ih fun _ => hy

lemma mono_length (hp : Link V E n p) (hnm : n ≤ m) (hy : V y) (e : E y y) :
    Link V E m p := by
  induction m, hnm using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => simpa only [direct_refl, trans_refl] using ih.step (fun _ => hy) e

lemma short {R : ℝ} (hp : Link V (Edge R) n p) (hx : InCore R x) :
    Short R n p := by
  induction hp with
  | refl => exact .refl hx
  | step _ _ e ih => exact ih.step e

lemma of_polygon (v : Fin (n + 1) → U A)
    (hV : ∀ i, 0 < i.val → i.val < n → V (v i))
    (hE : ∀ i : Fin n, E (v i.castSucc) (v i.succ)) :
    Link V E n (polygon v) := by
  induction n with
  | zero => rw [polygon_zero]; exact .refl
  | succ n ih =>
    rw [polygon_succ]
    exact step
      (ih _ (fun i hi hi' => hV i.castSucc hi (Nat.lt_succ_of_lt hi'))
        (fun i => hE i.castSucc))
      (fun hn => hV (Fin.last n).castSucc hn (Nat.lt_succ_self n))
      (hE (Fin.last n))

lemma polygon (hp : Link V E n p) :
    ∃ (v : Fin (n + 1) → U A) (hx : x = v 0) (hy : y = v (Fin.last n)),
      (polygon v).cast hx hy = p ∧
      (∀ i, 0 < i.val → i.val < n → V (v i)) ∧
      ∀ i : Fin n, E (v i.castSucc) (v i.succ) := by
  induction hp with
  | refl =>
    refine ⟨fun _ => x, rfl, rfl, ?_, by simp, Fin.elim0⟩
    simp [polygon_zero]
  | @step n y z p _ hy e ih =>
    obtain ⟨v, rfl, rfl, rfl, hv, hE⟩ := ih
    let w : Fin (n + 2) → U A := Fin.snoc v z
    have hc (i) : w i.castSucc = v i := Fin.snoc_castSucc ..
    have hl : w (Fin.last _) = z := Fin.snoc_last ..
    have eqn : w ∘ Fin.castSucc = v := funext hc
    refine ⟨w, (hc 0).symm, hl.symm, ?_, ?_, ?_⟩
    · erw [polygon_succ, πpath.cast_trans _ _ _ (hc (Fin.last n)).symm, direct_cast,
        polygon_congr eqn, cast_rfl_rfl]
    · refine Fin.lastCases (by simp) ?_
      intro i hi hi'
      rw [hc]
      by_cases h : i.val < n
      · exact hv i hi h
      · have he : i = Fin.last n := Fin.ext (show i.val = n by omega)
        subst i
        exact hy hi
    · refine Fin.lastCases ?_ ?_
      · change E _ (w (Fin.last _))
        rwa [hc, hl]
      · intro i
        change E _ (w i.succ.castSucc)
        rw [hc, hc]
        exact hE i

end Link

lemma Short.link {R : ℝ} (hp : Short R n p) :
    Link (InCore R) (Edge R) n p := by
  induction hp with
  | refl => exact .refl
  | step _ e ih => exact ih.step (fun _ => e.source) e

section

variable {X : Type*} [TopologicalSpace X] {a : X}
variable {L : Finset (πpath a a)} {p q : πpath a a}

open Classical in

def words (L : Finset (πpath a a)) : ℕ → Finset (πpath a a)
| 0 => {refl a}
| n + 1 => (words L n ×ˢ L).image (fun t => t.1.trans t.2)

@[simp] lemma mem_words_zero : p ∈ words L 0 ↔ p = refl a := by simp [words]

lemma mem_words_succ :
    p ∈ words L (n + 1) ↔ ∃ r ∈ words L n, ∃ q ∈ L, r.trans q = p := by
  simp [words, and_assoc]

lemma words_step (hp : p ∈ words L n) (hq : q ∈ L) :
    p.trans q ∈ words L (n + 1) :=
  mem_words_succ.mpr ⟨p, hp, q, hq, rfl⟩

@[simp] lemma words_one (L : Finset (πpath a a)) : words L 1 = L := by
  ext; simp [mem_words_succ]

lemma words_induction {P : ℕ → πpath a a → Prop}
    (h₀ : P 0 (refl a))
    (hstep : ∀ n p, P n p → ∀ q ∈ L, P (n + 1) (p.trans q))
    {n p} (hp : p ∈ words L n) : P n p := by
  induction n generalizing p with
  | zero => rw [mem_words_zero.mp hp]; exact h₀
  | succ n ih =>
    obtain ⟨r, hr, q, hq, rfl⟩ := mem_words_succ.mp hp
    exact hstep n r (ih hr) q hq

lemma words_trans (hp : p ∈ words L n) (hq : q ∈ words L m) :
    p.trans q ∈ words L (n + m) := by
  refine words_induction (P := fun m q => p.trans q ∈ words L (n + m)) ?_ ?_ hq
  · simpa
  · intro m q h r hr
    rw [← trans_assoc, ← Nat.add_assoc]
    exact words_step h hr

lemma words_symm (hL : ∀ p ∈ L, p.symm ∈ L) (hp : p ∈ words L n) :
    p.symm ∈ words L n := by
  refine words_induction (P := fun n p => p.symm ∈ words L n) (by simp) ?_ hp
  intro n p h q hq
  rw [πpath.symm_of_trans, Nat.add_comm]
  exact words_trans (by rw [words_one]; exact hL q hq) h

lemma card_words (L : Finset (πpath a a)) (n : ℕ) :
    (words L n).card ≤ L.card ^ n := by
  classical
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ]
    gcongr

end

section

variable {X : Type*} [TopologicalSpace X] {b x y z : X}
variable (j : ∀ x, πpath b x)

def rebase (p : πpath x y) : πpath b b :=
  (j x).trans (p.trans (j y).symm)

@[simp] lemma rebase_refl (x : X) : rebase j (refl x) = refl b := by simp [rebase]

lemma rebase_trans (p : πpath x y) (q : πpath y z) :
    rebase j (p.trans q) = (rebase j p).trans (rebase j q) := by
  simp [rebase]

lemma rebase_symm (p : πpath x y) :
    rebase j p.symm = (rebase j p).symm := by simp [rebase]

lemma rebase_through (p : πpath x y) :
    (j x).symm.trans ((rebase j p).trans (j y)) = p := by simp [rebase]

lemma rebase_injective : Function.Injective (rebase (x := x) (y := y) j) := by
  intro p q h
  rw [← rebase_through j p, ← rebase_through j q, h]

end

lemma Link.rebase_words {V : U A → Prop} {E : U A → U A → Prop} {b : U A}
    (hp : Link V E n p) (j : ∀ x, πpath b x) {L : Finset (πpath b b)}
    (h : ∀ x y, E x y → rebase j (direct x y) ∈ L) :
    rebase j p ∈ words L n := by
  induction hp with
  | refl => simp
  | step _ _ e ih =>
    rw [rebase_trans]
    exact words_step ih (h _ _ e)

def GridPoint (D H : ℕ) (z : ℂ) : Prop :=
  ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧ z = (↑u + ↑v * Complex.I) / ↑D

def Vertex (R : ℝ) (b x : U A) : Prop :=
  x = b ∨ GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ x

structure Carrier (R : ℝ) (b : U A) where
  geometry : Geometry A R
  base : InCore R b
  letters : Finset (πpath b b)
  card_letters : (letters.card : ℝ) ≤ R ^ 2000
  letter_grid {p : πpath b b} : p ∈ letters → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ p
  symm_mem {p : πpath b b} : p ∈ letters → p.symm ∈ letters
  spoke : ∀ y, πpath b y
  spoke_grid {y : U A} : InCore R y → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (spoke y)
  spoke_base : spoke b = .refl b
  edge {S : ℝ} {x y : U A} : Edge S x y → rebase spoke (direct x y) ∈ letters

class CarrierClaim : Prop where
  carrier {A : Finset ℂ} {R : ℝ} {b : U A} :
    Geometry A R → InCore R b → Nonempty (Carrier R b)

variable {R S : ℝ}

namespace Carrier

variable {b : U A} (C : Carrier R b)

lemma letter_short {p : πpath b b} (hp : p ∈ C.letters) :
    Short R ⌈R ^ 30⌉₊ p :=
  (C.letter_grid hp).short C.base

lemma spoke_short (hy : InCore R y) :
    Short R ⌈R ^ 30⌉₊ (C.spoke y) :=
  (C.spoke_grid hy).short C.base

lemma refl_mem : refl b ∈ C.letters := by
  simpa using C.edge (Edge.refl C.base)

@[simp] lemma rebase_loop (p : πpath b b) : rebase C.spoke p = p := by
  simp [rebase, C.spoke_base]

lemma rebase_short (hp : Short S n p) :
    rebase C.spoke p ∈ words C.letters n :=
  hp.link.rebase_words C.spoke fun _ _ => C.edge

lemma loop_short {p : πpath b b} (hp : Short S n p) :
    p ∈ words C.letters n := by
  simpa using C.rebase_short hp

lemma word_exists (p : πpath b b) : ∃ n, p ∈ words C.letters n := by
  obtain ⟨S, _, n, h⟩ := exists_short p
  exact ⟨n, C.loop_short h⟩

lemma word_short {p : πpath b b} (hp : p ∈ words C.letters n) :
    Short R (n * ⌈R ^ 30⌉₊) p := by
  refine words_induction (P := fun n => Short R (n * ⌈R ^ 30⌉₊)) ?_ ?_ hp
  · rw [zero_mul]; exact .refl C.base
  · intro n p h q hq
    rw [Nat.succ_mul]
    exact h.trans (C.letter_short hq)

include C

lemma shrink (hp : Short S n p) (hx : InCore R x) (hy : InCore R y) :
    Short R ((n + 2) * ⌈R ^ 30⌉₊) p := by
  have h := C.word_short (C.rebase_short hp)
  rw [← rebase_through C.spoke p, Nat.succ_mul, Nat.succ_mul, Nat.add_comm]
  exact (C.spoke_short hx).symm.trans (h.trans (C.spoke_short hy))

lemma finite_count {s : Set (πpath x y)}
    (hs : ∀ p ∈ s, ∃ S, Short S n p) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (R ^ 2000) ^ n := by
  have hm : MapsTo (rebase C.spoke) s (words C.letters n) := by
    intro p hp
    obtain ⟨S, h⟩ := hs p hp
    exact C.rebase_short h
  have hi := (rebase_injective C.spoke).injOn (s := s)
  have ht := (words C.letters n).finite_toSet
  refine ⟨ht.of_injOn hm hi, ?_⟩
  have h : s.ncard ≤ (words C.letters n).card := by
    simpa using Set.ncard_le_ncard_of_injOn _ (fun _ hx => hm hx) hi ht
  have h' := h.trans (card_words _ _)
  exact (Nat.cast_le.mpr h').trans (by
    rw [Nat.cast_pow]
    gcongr
    exact C.card_letters)

end Carrier

lemma Geometry.core_nonempty (h : Geometry A R) : (core A R).Nonempty := by
  have he : ‖(R : ℂ)‖ = R := by simp [abs_of_pos h.pos]
  have hd : ∀ a ∈ A, 1 / R ≤ dist (R : ℂ) a := by
    intro a ha
    rw [dist_eq_norm]
    linarith [norm_le_norm_sub_add (R : ℂ) a, h.norm_le ha, h.large,
      one_div_le_one_div_of_le one_pos h.one_le]
  exact ⟨⟨_, mem_U_of_separated h.pos hd⟩, he.le, fun {_} => hd _⟩

section

variable [CarrierClaim]

lemma Short.shrink (hp : Short S n p) (h : Geometry A R) (hx : InCore R x)
    (hy : InCore R y) : Short R ((n + 2) * ⌈R ^ 30⌉₊) p :=
  let ⟨C⟩ := CarrierClaim.carrier h hx
  C.shrink hp hx hy

lemma exists_short_core (h : Geometry A R) (hx : InCore R x) (hy : InCore R y)
    (p : πpath x y) : ∃ n, Short R n p := by
  obtain ⟨_, _, _, hp⟩ := exists_short p
  exact ⟨_, hp.shrink h hx hy⟩

lemma exists_path_short (h : Geometry A R) (hx : InCore R x) (hy : InCore R y) :
    ∃ p : πpath x y, Short R ⌈R ^ 30⌉₊ p :=
  let ⟨C⟩ := CarrierClaim.carrier h hx
  ⟨_, C.spoke_short hy⟩

lemma finite_short (S : ℝ) (x y : U A) (n : ℕ) :
    {p : πpath x y | Short S n p}.Finite := by
  obtain ⟨_, h, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨C⟩ := CarrierClaim.carrier h hx
  exact (C.finite_count (n := n) (fun _ hp => ⟨S, hp⟩)).1

lemma ncard_short (h : Geometry A R) (S : ℝ) (x y : U A) (n : ℕ) :
    ({p : πpath x y | Short S n p}.ncard : ℝ) ≤ (R ^ 2000) ^ n := by
  obtain ⟨b, hb⟩ := h.core_nonempty
  obtain ⟨C⟩ := CarrierClaim.carrier h hb
  exact (C.finite_count (n := n) (fun _ hp => ⟨S, hp⟩)).2

lemma card_le_of_short (h : Geometry A R) {s : Finset (πpath x y)}
    (hs : ∀ p ∈ s, Short S n p) : (s.card : ℝ) ≤ (R ^ 2000) ^ n := by
  obtain ⟨b, hb⟩ := h.core_nonempty
  obtain ⟨C⟩ := CarrierClaim.carrier h hb
  simpa using (C.finite_count (s := ↑s) fun p hp => ⟨_, hs p hp⟩).2

end

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_CarrierSpec

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Schottky
open Filter Metric Set
open scoped Topology

namespace OAI511378H1.Curves.Kernel.Disc

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

theorem exists_log (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, Complex.exp (g z) = f z) ∧ g c = Complex.log (f c) := by
  have hc := mem_ball_self (x := c) hr
  have hsc : IsSimplyConnected (ball c r) := by
    have := (convex_ball c r).contractibleSpace ⟨_, hc⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball c r))
  obtain ⟨h, hh, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hf.continuousOn (by rintro ⟨x, hx, h0⟩; exact hn x hx h0)
  have hd : DifferentiableOn ℂ h (ball c r) := by
    intro z hz
    have hU := isOpen_ball.mem_nhds hz
    exact (HasDerivAt.of_comp_left (hh.continuousAt hU) (Complex.hasDerivAt_exp _)
      (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _)
      (he.eventuallyEq_of_mem hU)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => h z + (Complex.log (f c) - h c), hd.add_const _, ?_, by ring⟩
  intro z hz
  simp only [EqOn, Function.comp_apply] at he
  rw [Complex.exp_add, he hz, Complex.exp_sub, he hc, Complex.exp_log (hn c hc),
    div_self (hn c hc), mul_one]

private theorem exists_sqrt (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      ∀ z ∈ ball c r, g z ^ 2 = f z := by
  obtain ⟨h, hd, he, -⟩ := exists_log hr hf hn
  refine ⟨fun z => Complex.exp (h z / 2), (hd.div_const _).cexp, fun z hz => ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, he z hz]

theorem exists_based_sqrt (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0)
    {x a : ℂ} (hx : x ∈ ball c r) (ha : a ^ 2 = f x) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, g z ^ 2 = f z) ∧ g x = a := by
  obtain ⟨g, hd, he⟩ := exists_sqrt (pos_of_mem_ball hx) hf hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he _ hx).trans ha.symm) with h | h
  · exact ⟨g, hd, he, h⟩
  · exact ⟨fun z => -g z, hd.neg, fun z hz => by rw [neg_sq, he z hz], neg_eq_iff_eq_neg.mpr h⟩

private theorem local_bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    {x : ℂ} {M s : ℝ} (hs : 0 < s) (hsub : closedBall x s ⊆ ball c r)
    (hx : ‖deriv f x‖ = M)
    (hM : ∀ z ∈ closedBall x s, ‖deriv f z‖ ≤ 2 * M) :
    ball (f x) (M * s / 10) ⊆ f '' ball c r := by
  intro a ha
  rw [mem_ball, dist_comm, dist_eq_norm] at ha
  have mp : 0 < M * s := by linarith [norm_nonneg (f x - a)]
  by_contra ha'
  obtain ⟨g, gd, ge⟩ := exists_sqrt hr (hf.sub_const a)
    (fun z hz => sub_ne_zero.mpr (fun e => ha' ⟨_, hz, e⟩))
  have hxc := mem_closedBall_self (x := x) hs.le
  have hU := isOpen_ball.mem_nhds (hsub hxc)
  have de : 2 * g x * deriv g x = deriv f x := by
    have hfg : (fun z => f z - a) =ᶠ[𝓝 x] g ^ 2 :=
      eventually_of_mem hU fun z hz => (ge z hz).symm
    simpa using (((gd.differentiableAt hU).hasDerivAt.pow 2).congr_of_eventuallyEq hfg).unique
      ((hf.differentiableAt hU).hasDerivAt.sub_const a)
  have hbound : ‖deriv g x‖ * s ≤ √((21 / 10) * (M * s)) := by
    rw [← le_div_iff₀ hs]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      (gd.diffContOnCl_ball hsub) fun z hz => Real.le_sqrt_of_sq_le ?_
    have hz' := sphere_subset_closedBall hz
    rw [← norm_pow, ge z (hsub hz')]
    have var := (convex_closedBall x s).norm_image_sub_le_of_norm_deriv_le
      (fun z' hz' => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz'))) hM hxc hz'
    rw [← dist_eq_norm_sub z x, mem_sphere.mp hz] at var
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (f x) a]
  have bad : (M * s)^2 ≤ 4 * (M * s / 10) * (21/10 * (M * s)) := calc
    _ = 4 * ‖g x‖ ^ 2 * (‖deriv g x‖ * s)^2 := by
        rw [← hx, ← de, norm_mul, norm_mul, Complex.norm_ofNat]
        ring
    _ ≤ _ := by
        have hxg : ‖g x‖ ^ 2 ≤ M * s / 10 := by
          rw [← norm_pow, ge x (hsub hxc)]
          exact ha.le
        gcongr
        exact (Real.le_sqrt (by positivity) (by positivity)).mp hbound
  linarith [sq_pos_of_pos mp]

theorem bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ a : ℂ, ball a (‖deriv f c‖ * r / 40) ⊆ f '' ball c r := by
  rcases (norm_nonneg (deriv f c)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have hsub := closedBall_subset_ball (x := c) (half_lt_self hr)
  have hc := mem_closedBall_self (x := c) (half_pos hr).le
  have co : ContinuousOn (fun z => ‖deriv f z‖ * (r/2 - dist z c)) (closedBall c (r/2)) :=
    (((hf.deriv isOpen_ball).continuousOn.mono hsub).norm).mul
      (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨x, _, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_, hc⟩ co
  have base : ‖deriv f c‖ * (r/2) ≤ ‖deriv f x‖ * (r/2 - dist x c) := by
    simpa using hmax hc
  let s := (r/2 - dist x c) / 2
  have hs : 0 < s := half_pos (pos_of_mul_pos_right ((mul_pos h (half_pos hr)).trans_le base)
    (norm_nonneg _))
  have hds : ∀ z ∈ closedBall x s, s ≤ r/2 - dist z c := by
    intro z hz
    rw [mem_closedBall] at hz
    unfold s at *
    linarith [dist_triangle z x c]
  have hss : closedBall x s ⊆ closedBall c (r/2) :=
    fun z hz => mem_closedBall.mpr (by linarith [hds z hz])
  refine ⟨f x, (ball_subset_ball ?_).trans (local_bloch hr hf hs (hss.trans hsub) rfl ?_)⟩
  · dsimp [s]; linarith
  · intro z hz
    refine le_of_mul_le_mul_right ?_ hs
    calc
      ‖deriv f z‖ * s ≤ ‖deriv f z‖ * (r/2 - dist z c) := by gcongr; exact hds z hz
      _ ≤ ‖deriv f x‖ * (r/2 - dist x c) := hmax (hss hz)
      _ = _ := by dsimp [s]; ring

private theorem real_cosh_net (x : ℝ) :
    ∃ y : ℝ, ∃ m : ℤ, |y - x| ≤ 4 ∧ Real.cosh y = m := by
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨y, m, hy, he⟩ := this (-x) (by linarith)
    exact ⟨-y, m, by rwa [show -y - x = -(y - -x) by ring, abs_neg], by rwa [Real.cosh_neg]⟩
  have hgap : Real.cosh x + 1 ≤ Real.cosh (x + 4) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos x).le,
      Real.exp_pos (-(x+4)), Real.add_one_le_exp x,
      Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  obtain ⟨y, ⟨h₁, h₂⟩, he⟩ := intermediate_value_Icc (show x ≤ x + 4 by linarith)
    Real.continuous_cosh.continuousOn ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans hgap⟩
  exact ⟨y, _, abs_le.mpr ⟨by linarith, by linarith⟩, he⟩

private noncomputable abbrev τ : ℂ := 2 * Real.pi * Complex.I

private theorem cosh_net (z : ℂ) :
    ∃ w : ℂ, ∃ m : ℤ, dist w z ≤ 12 ∧ Complex.cosh w = m := by
  obtain ⟨y, m, hy, he⟩ := real_cosh_net z.re
  obtain ⟨n, ⟨hl, hr⟩⟩ := (existsUnique_add_zsmul_mem_Ico
    (by positivity : (0:ℝ) < 2 * Real.pi) 0 z.im).exists
  refine ⟨↑y + n • τ, m, ?_, ?_⟩
  · rw [dist_eq_norm]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [show (12:ℝ) = 4 + 8 by norm_num]
    apply add_le_add
    · simpa
    · simp [zsmul_eq_mul] at hl hr ⊢
      exact abs_le.mpr ⟨by linarith, by linarith [Real.pi_le_four]⟩
  · rw [Complex.cosh_periodic.zsmul n _, ← Complex.ofReal_cosh, he]
    push_cast
    rfl

private theorem hexp (w : ℂ) :
    ‖Complex.exp w‖ ≤ 2 * ‖Complex.cosh w‖ + 1 := by
  rcases le_total ‖Complex.exp w‖ 1 with h | h
  · exact h.trans (by linarith [norm_nonneg (Complex.cosh w)])
  calc
    ‖Complex.exp w‖ = ‖2 * Complex.cosh w - Complex.exp (-w)‖ := by
      congr 1; unfold Complex.cosh; ring
    _ ≤ _ := (norm_sub_le ..).trans (by
      rw [norm_mul, Complex.norm_ofNat, Complex.exp_neg, norm_inv]
      exact add_le_add le_rfl (inv_le_one_of_one_le₀ h))

private theorem hcosh (w v : ℂ) :
    ‖Complex.cosh v‖ ≤ Real.exp ‖v - w‖ * (2 * ‖Complex.cosh w‖ + 1) := by
  have aux (a b : ℂ) : ‖Complex.exp a‖ ≤ Real.exp ‖a - b‖ * (2 * ‖Complex.cosh b‖ + 1) := by
    calc
      ‖Complex.exp a‖ = Real.exp (a - b).re * ‖Complex.exp b‖ := by
        rw [← Complex.norm_exp, ← norm_mul, ← Complex.exp_add, sub_add_cancel]
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (hexp _)
        (norm_nonneg _) (Real.exp_pos _).le
  have h := aux (-v) (-w)
  rw [← neg_sub', norm_neg, Complex.cosh_neg] at h
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp v) (Complex.exp (-v)), aux v w]

private theorem exists_acosh (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧
      ∀ z ∈ ball c r, Complex.cosh (h z) = f z := by
  have harg : ∀ z ∈ ball c r, f z ^ 2 - 1 ≠ 0 := by
    intro z hz
    rw [← one_pow (n := 2), sq_sub_sq]
    exact mul_ne_zero
      (mt eq_neg_of_add_eq_zero_left (by simpa using hn z hz (-1)))
      (sub_ne_zero.mpr (by simpa using hn z hz 1))
  obtain ⟨w, wd, we⟩ := exists_sqrt hr ((hf.pow 2).sub_const 1) harg
  have hid (z) (hz : z ∈ ball c r) : (f z + w z) * (f z - w z) = 1 := by
    rw [← sq_sub_sq, we z hz]
    change _ - (f z ^ 2 - 1) = _
    ring
  obtain ⟨h, hd, he, -⟩ := exists_log hr (hf.add wd)
    (fun z hz => left_ne_zero_of_mul_eq_one (hid z hz))
  refine ⟨h, hd, fun z hz => ?_⟩
  rw [Complex.cosh, Complex.exp_neg, he z hz]
  change (_ + (f z + w z)⁻¹) / _ = _
  rw [inv_eq_of_mul_eq_one_right (hid z hz)]
  simp

private theorem omit_int_bound {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    ‖f z‖ ≤ Real.exp (480 / (r - s) * s) * (2 * ‖f c‖ + 1) := by
  obtain ⟨h, hd, he⟩ := exists_acosh (hs.trans_lt hsr) hf hn
  have hs' : 0 < r - s := sub_pos.mpr hsr
  have sub := closedBall_subset_ball (x := c) hsr
  have hd' : ∀ x ∈ closedBall c s, ‖deriv h x‖ ≤ 480 / (r - s) := by
    intro x hx
    have sub' : ball x (r - s) ⊆ ball c r :=
      ball_subset_ball' (by linarith [mem_closedBall.mp hx])
    rw [le_div_iff₀ hs']
    by_contra! bad
    obtain ⟨a, ha⟩ := bloch hs' (hd.mono sub')
    obtain ⟨w, m, hw, hew⟩ := cosh_net a
    obtain ⟨y, hy, rfl⟩ := ha (mem_ball.mpr (hw.trans_lt (by linarith)))
    exact hn y (sub' hy) m ((he y (sub' hy)).symm.trans hew)
  have hc := mem_closedBall_self (x := c) hs
  have var := (convex_closedBall c s).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds (sub hx))) hd' hc hz
  rw [← he c (sub hc), ← he z (sub hz)]
  refine (hcosh (h c) (h z)).trans ?_
  gcongr
  refine var.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rwa [← dist_eq_norm]

theorem schottky {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (h0 : ∀ z ∈ ball c r, f z ≠ 0)
    (h1 : ∀ z ∈ ball c r, f z ≠ 1)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    |Real.log ‖f z‖| ≤ Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log (f c)‖ + 8) := by
  have ht : τ ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero) Complex.I_ne_zero
  obtain ⟨g, gd, ge, gc⟩ := exists_log (hs.trans_lt hsr) hf h0
  have hn : ∀ x ∈ ball c r, ∀ m : ℤ, g x / τ ≠ m := by
    intro x hx m e
    apply h1 x hx
    rw [← ge x hx, (div_eq_iff ht).mp e, Complex.exp_int_mul_two_pi_mul_I]
  rw [← ge z (closedBall_subset_ball hsr hz), Complex.norm_exp, Real.log_exp, ← gc]
  refine (Complex.abs_re_le_norm _).trans ?_
  have bd := omit_int_bound hs hsr (gd.div_const τ) hn hz
  change ‖g z / τ‖ ≤ _ * (2 * ‖g c / τ‖ + 1) at bd
  rw [norm_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr ht), mul_assoc,
    add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht)] at bd
  refine bd.trans ?_
  gcongr
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  linarith [Real.pi_le_four]

private theorem schottky' {s : ℝ} {a b : ℂ} {B : ℝ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (ha : ∀ z ∈ ball c r, f z ≠ a)
    (hb : ∀ z ∈ ball c r, f z ≠ b)
    (hB : Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((f c - a) / (b - a))‖ + 8) ≤ B)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    Real.exp (-B) * ‖b - a‖ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ Real.exp B * ‖b - a‖ + ‖a‖ := by
  have hba := sub_ne_zero.mpr hab.symm
  have h0 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 0 :=
    fun x hx => div_ne_zero (sub_ne_zero.mpr (ha x hx)) hba
  have h1 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 1 := by
    intro x hx
    simpa [div_eq_one_iff_eq hba] using hb x hx
  obtain ⟨l, u⟩ := abs_le.mp ((schottky hs hsr
    ((hf.sub_const _).div_const _) h0 h1 hz).trans hB)
  have hp := norm_pos_iff.mpr (h0 z (closedBall_subset_ball hsr hz))
  have hpl := (Real.le_log_iff_exp_le hp).mp l
  have hpu := (Real.log_le_iff_le_exp hp).mp u
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hba)] at hpl
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hba)] at hpu
  exact ⟨hpl, (norm_le_norm_sub_add (f z) a).trans (by gcongr)⟩

theorem schottky_uniform {s : ℝ} {a b : ℂ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r) (c w : ℂ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball c r) → f c = w →
      (∀ z ∈ ball c r, f z ≠ a) →
      (∀ z ∈ ball c r, f z ≠ b) →
      ∀ z ∈ closedBall c s, δ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ C := by
  let B := Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((w - a) / (b - a))‖ + 8)
  refine ⟨Real.exp (-B) * ‖b - a‖, mul_pos (Real.exp_pos _)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)), Real.exp B * ‖b - a‖ + ‖a‖,
    fun f hf he ha hb z hz => schottky' hab hs hsr hf ha hb ?_ hz⟩
  rw [he]

private theorem log_bound {z : ℂ} (l : 1/4 ≤ ‖z‖) (u : ‖z‖ ≤ 1) :
    ‖Complex.log z‖ ≤ 7 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  rw [abs_of_nonpos (Real.log_nonpos (by linarith) u)]
  have hl : -3 ≤ Real.log ‖z‖ := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    exact (show (Real.exp 3)⁻¹ ≤ 1/4 by
      rw [← one_div]
      gcongr; linarith [Real.add_one_le_exp 3]).trans l
  linarith [(Complex.abs_arg_le_pi z).trans Real.pi_le_four]

theorem schottky_small {R : ℝ} (hR : 100 ≤ R)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : ‖f 0‖ ≤ R)
    (ha : ∀ z ∈ ball 0 1, f z ≠ -(2 * R : ℂ))
    (hb : ∀ z ∈ ball 0 1, f z ≠ 2 * R)
    {z : ℂ} (hz : ‖z‖ ≤ 1/1000) :
    ‖f z‖ ≤ R^20 := by
  let a := -(2 * R : ℂ)
  let b := (2 * R : ℂ)
  have hp : 0 < R := by linarith
  have ha' : ‖a‖ = 2 * R := by simp [a, abs_of_pos hp]
  have hb' : ‖b - a‖ = 4 * R := by
    rw [show b - a = 4 * R by unfold a b; ring]
    simp [abs_of_pos hp]
  have hab := sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖b - a‖ by rw [hb']; positivity))
  have hlog : ‖Complex.log ((f 0 - a) / (b - a))‖ ≤ 7 := by
    apply log_bound
    · rw [norm_div, hb', le_div_iff₀ (by positivity), norm_sub_rev]
      linarith [norm_le_norm_sub_add a (f 0)]
    · rw [norm_div, hb', div_le_iff₀ (by positivity)]
      linarith [norm_sub_le (f 0) a]
  have half : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have B : Real.exp (480 / (1 - 1/1000) * (1/1000)) *
      (2 * ‖Complex.log ((f 0 - a) / (b - a))‖ + 8) ≤ 44 := by
    rw [show (44:ℝ) = 2 * (2 * 7 + 8) by norm_num]
    gcongr
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) half
  have be : Real.exp 44 ≤ R^15 := calc
    _ = Real.exp (1/2) ^ 88 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 88 := by gcongr
    _ ≤ 100 ^ 15 := by norm_num
    _ ≤ _ := by gcongr
  refine (schottky' hab.symm (by norm_num) (by norm_num) hf ha hb B (by simpa using hz)).2.trans ?_
  rw [ha', hb']
  have hr1 : 1 ≤ R := by linarith
  calc
    _ ≤ R^15 * (4 * R) + R^15 * (2 * R) := add_le_add
      (by gcongr)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1))
    _ = R^16 * 6 := by ring
    _ ≤ R^16 * R^4 := by
      gcongr
      exact le_trans (by linarith) (le_self_pow₀ hr1 (by decide))
    _ = _ := by ring

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set ℂ} {L : Filter ι} {F : ι → ℂ → E} {g : ℂ → E}

theorem locallyUniform_of_bounded [L.NeBot] {C : ℝ} (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let k := (C + C) / s
  have lip : ∀ᶠ i in L, ∀ y ∈ ball x s, dist (F i y) (F i x) ≤ k * dist y x := by
    filter_upwards [hF] with i hi y hy
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hi.1.mono hsub)
      (fun z hz => mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
        (add_le_add (hi.2 z (hsub hz)) (hi.2 x hx)))) hy
  refine ⟨ball x s ∩ {y | k * dist y x < ε/3}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · refine inter_mem (ball_mem_nhds _ hs)
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
    simpa using hε
  · filter_upwards [lip, Metric.tendsto_nhds.mp (hpt x hx) (ε/3) (by positivity)]
      with i hi hix y hy
    refine (dist_triangle4 _ (g x) (F i x) _).trans_lt ?_
    have hgy : dist (g y) (g x) ≤ k * dist y x :=
      le_of_tendsto ((hpt y (hsub hy.1)).dist (hpt x hx)) (lip.mono fun _ h => h y hy.1)
    rw [dist_comm (g x), dist_comm (F i x) (F i y)]
    linarith [hi y hy.1, (show k * dist y x < ε/3 from hy.2)]

theorem holomorphic_of_bounded [L.NeBot] [CompleteSpace E] {C : ℝ}
    (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    DifferentiableOn ℂ g U :=
  (locallyUniform_of_bounded hU hF hpt).differentiableOn (hF.mono fun _ h => h.1) hU

theorem normal_limit [ProperSpace E] (p : Ultrafilter ι)
    (hF : ∀ x ∈ U, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ C : ℝ, ∀ᶠ i in (p : Filter ι), DifferentiableOn ℂ (F i) V ∧ ∀ y ∈ V, ‖F i y‖ ≤ C) :
    ∃ g : ℂ → E, DifferentiableOn ℂ g U ∧
      ∀ x ∈ U, ∀ a : ι → ℂ, Tendsto a p (𝓝 x) → Tendsto (fun i => F i (a i)) p (𝓝 (g x)) := by
  have hpt : ∀ x : ℂ, ∃ y : E, x ∈ U → Tendsto (fun i => F i x) p (𝓝 y) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨_, -, -, hxV, C, hb⟩ := hF x hx
      have he : ∀ᶠ i in (p : Filter ι), F i x ∈ closedBall 0 C :=
        hb.mono fun i h => mem_closedBall_zero_iff.mpr (h.2 x hxV)
      obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds
        (p.map fun i => F i x) (le_principal_iff.mpr he)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose g hg using hpt
  have gd : DifferentiableOn ℂ g U := by
    intro x hx
    obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
    exact ((holomorphic_of_bounded ho hb (fun y hy => hg y (sub hy))).differentiableAt
      (ho.mem_nhds hxV)).differentiableWithinAt
  refine ⟨g, gd, fun x hx a ha => ?_⟩
  obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
  exact (locallyUniform_of_bounded ho hb (fun y hy => hg y (sub hy))).tendsto_comp
    ((gd.continuousOn x hx).mono sub) hxV (by rwa [ho.nhdsWithin_eq hxV])

end OAI511378H1.Curves.Kernel.Disc
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Schottky

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Uniformization
open Filter Metric Set
open scoped Topology ComplexConjugate

noncomputable section

namespace OAI511378H1.Curves.Kernel.Disc

def D : Set ℂ := ball 0 1

theorem open_D : IsOpen D := isOpen_ball

theorem zero_D : (0 : ℂ) ∈ D := mem_ball_self one_pos

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

structure Branch (f : ℂ → ℂ) (V B : Set ℂ) (s : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ s B
  maps : MapsTo s B V
  rightInv : ∀ ⦃y : ℂ⦄, y ∈ B → f (s y) = y

structure Cover (U : Set ℂ) (x : ℂ) (V : Set ℂ) (f : ℂ → ℂ) : Prop where
  open_target : IsOpen U
  open_source : IsOpen V
  sub : V ⊆ D
  zero : 0 ∈ V
  base : f 0 = x
  diff : DifferentiableOn ℂ f V
  maps : MapsTo f V U
  branch {c : ℂ} {r : ℝ} : ball c r ⊆ U →
    ∀ ⦃z : ℂ⦄, z ∈ V → f z ∈ ball c r →
    ∃ s : ℂ → ℂ, Branch f V (ball c r) s ∧ s (f z) = z

variable {U V : Set ℂ} {x z a : ℂ} {f : ℂ → ℂ}

private def T (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

private theorem T_zero (a : ℂ) : T a 0 = a := by simp [T]

private theorem T_self (a : ℂ) : T a a = 0 := by simp [T]

private theorem gap_pos (hz : z ∈ D) : 0 < 1 - ‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp hz) (by decide))

private theorem T_den_lt (ha : a ∈ D) (hz : z ∈ D) : ‖a - z‖ < ‖1 - conj a * z‖ := by
  have h : ‖1 - conj a * z‖^2 - ‖a - z‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
      Complex.normSq_conj, starRingEnd_self_apply, one_mul]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp (h.symm ▸ mul_pos
    (gap_pos ha) (gap_pos hz)))

private theorem T_den (ha : a ∈ D) (hz : z ∈ D) : 1 - conj a * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (T_den_lt ha hz))

private theorem T_maps (ha : a ∈ D) : MapsTo (T a) D D := by
  intro z hz
  rw [mem_D, T, norm_div, div_lt_one (norm_pos_iff.mpr (T_den ha hz))]
  exact T_den_lt ha hz

private theorem T_twice (ha : a ∈ D) (hz : z ∈ D) : T a (T a z) = z := by
  rw [T, div_eq_iff (T_den ha (T_maps ha hz))]
  have h : a - z = T a z * (1 - conj a * z) := (div_eq_iff (T_den ha hz)).mp rfl
  linear_combination h

private theorem T_deriv (ha : a ∈ D) (hz : z ∈ D) :
    HasDerivAt (T a) ((-(1 - ‖a‖ ^ 2) : ℝ) / (1 - conj a * z)^2) z := by
  convert! ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (T_den ha hz) using 1
  rw [Complex.sq_norm, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.mul_conj]
  ring

private theorem T_diff (ha : a ∈ D) : DifferentiableOn ℂ (T a) D :=
  fun _ hz => (T_deriv ha hz).differentiableAt.differentiableWithinAt

private theorem T_deriv_zero (ha : a ∈ D) :
    ‖deriv (T a) 0‖ = 1 - ‖a‖^2 := by
  rw [(T_deriv ha zero_D).deriv, mul_zero, sub_zero, one_pow, div_one,
    Complex.norm_real, norm_neg, Real.norm_of_nonneg (gap_pos ha).le]

private theorem T_deriv_self (ha : a ∈ D) :
    ‖deriv (T a) a‖ = (1 - ‖a‖^2)⁻¹ := by
  have e : 1 - conj a * a = (↑(1 - ‖a‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sub, Complex.ofReal_one]
  rw [(T_deriv ha ha).deriv, norm_div, norm_pow, e, Complex.norm_real,
    norm_neg, Complex.norm_real, Real.norm_of_nonneg (gap_pos ha).le]
  field_simp [(gap_pos ha).ne']

theorem schwarz_pick {s : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (sd : DifferentiableOn ℂ s (ball z r)) (sm : MapsTo s (ball z r) D) :
    ‖deriv s z‖ * r ≤ 1 - ‖s z‖^2 := by
  have hz := mem_ball_self (x := z) hr
  have ha := sm hz
  have cd := (T_diff ha).comp sd sm
  have cm : MapsTo (T (s z) ∘ s) (ball z r) (closedBall ((T (s z) ∘ s) z) 1) := by
    rw [Function.comp_apply, T_self]
    exact ((T_maps ha).comp sm).mono_right ball_subset_closedBall
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball cd cm hr
  rw [deriv_comp z (T_deriv ha ha).differentiableAt (sd.differentiableAt (ball_mem_nhds _ hr)),
    norm_mul, T_deriv_self ha, le_div_iff₀ hr, mul_assoc, inv_mul_le_iff₀ (gap_pos ha), mul_one] at h
  exact h

theorem Cover.diffAt (h : Cover U x V f) (hz : z ∈ V) :
    DifferentiableAt ℂ f z :=
  h.diff.differentiableAt (h.open_source.mem_nhds hz)

theorem Cover.deriv_branch (h : Cover U x V f) {B : Set ℂ} (hB : IsOpen B)
    {s : ℂ → ℂ} (hs : Branch f V B s) {y : ℂ} (hy : y ∈ B) :
    deriv f (s y) * deriv s y = 1 := by
  have e : f ∘ s =ᶠ[𝓝 y] id := eventually_of_mem (hB.mem_nhds hy) fun _ h' => hs.rightInv h'
  rw [← deriv_comp y (h.diffAt (hs.maps hy)) (hs.diff.differentiableAt (hB.mem_nhds hy)),
    e.deriv_eq, deriv_id]

theorem Cover.lower_deriv_gap (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ * (1 - ‖z‖^2) := by
  have hy := mem_ball_self (x := f z) hr
  obtain ⟨s, hs, e⟩ := h.branch sub hz hy
  have d := h.deriv_branch isOpen_ball hs hy
  have b := schwarz_pick hr hs.diff (hs.maps.mono_right h.sub)
  rw [e] at b d
  calc
    r = ‖deriv f z‖ * (‖deriv s (f z)‖ * r) := by
        rw [← mul_assoc, ← norm_mul, d, norm_one, one_mul]
    _ ≤ _ := by gcongr

theorem Cover.lower_deriv (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ :=
  (h.lower_deriv_gap hz hr sub).trans (mul_le_of_le_one_right (norm_nonneg _)
    (sub_le_self _ (sq_nonneg _)))

theorem Cover.deriv_ne_zero (h : Cover U x V f) (hz : z ∈ V) : deriv f z ≠ 0 := by
  obtain ⟨_, hr, sub⟩ := Metric.isOpen_iff.mp h.open_target (f z) (h.maps hz)
  exact norm_pos_iff.mp (hr.trans_le (h.lower_deriv hz hr sub))

variable {b : ℂ}

private theorem sq_mem_D : z^2 ∈ D ↔ z ∈ D := by
  rw [mem_D, mem_D, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide)]

private def ψ (b : ℂ) : ℂ → ℂ := T (b^2) ∘ (T b ^ 2)

private theorem ψ_zero (b : ℂ) : ψ b 0 = 0 := by
  simp [ψ, T_zero, T_self]

private theorem ψ_diff (hb : b ∈ D) : DifferentiableOn ℂ (ψ b) D :=
  (T_diff (sq_mem_D.mpr hb)).comp ((T_diff hb).pow _) fun _ hz =>
    sq_mem_D.mpr (T_maps hb hz)

private theorem ψ_deriv (hb : b ∈ D) :
    ‖deriv (ψ b) 0‖ = 2 * ‖b‖ / (1 + ‖b‖^2) := by
  have ha := sq_mem_D.mpr hb
  have d := ((T_diff hb).differentiableAt (open_D.mem_nhds zero_D)).hasDerivAt.pow 2
  have e : (T b ^ 2) 0 = b^2 := by simp [T_zero]
  rw [ψ, deriv_comp _ ((T_diff ha).differentiableAt (open_D.mem_nhds (e.symm ▸ ha))) d.differentiableAt,
    d.deriv, e, T_zero, norm_mul, T_deriv_self ha, norm_pow, norm_mul, T_deriv_zero hb]
  norm_num
  rw [show 1 - (‖b‖^2)^2 = (1 - ‖b‖^2) * (1 + ‖b‖^2) by ring]
  field_simp [(gap_pos hb).ne']

private theorem ψ_lift (hb : b ∈ D) {c : ℂ} {r : ℝ} {s : ℂ → ℂ}
    (sd : DifferentiableOn ℂ s (ball c r))
    (sm : MapsTo s (ball c r) D) (sn : ∀ y ∈ ball c r, s y ≠ b^2)
    {y : ℂ} (hy : y ∈ ball c r) (hz : z ∈ D) (sy : s y = ψ b z) :
    ∃ t : ℂ → ℂ, DifferentiableOn ℂ t (ball c r) ∧ MapsTo t (ball c r) D ∧
      (∀ w ∈ ball c r, ψ b (t w) = s w) ∧ t y = z := by
  have ha := sq_mem_D.mpr hb
  have ne : ∀ w ∈ ball c r, T (b^2) (s w) ≠ 0 :=
    fun w hw => div_ne_zero (sub_ne_zero.mpr (sn w hw).symm) (T_den ha (sm hw))
  have base : T b z ^ 2 = T (b^2) (s y) := by
    rw [sy]
    exact (T_twice ha (sq_mem_D.mpr (T_maps hb hz))).symm
  obtain ⟨q, qd, qe, qy⟩ := exists_based_sqrt ((T_diff ha).comp sd sm) ne hy base
  have qm : MapsTo q (ball c r) D := by
    intro w hw
    rw [← sq_mem_D, qe w hw]
    exact T_maps ha (sm hw)
  refine ⟨T b ∘ q, (T_diff hb).comp qd qm, (T_maps hb).comp qm, fun w hw => ?_, ?_⟩
  · change T _ ((T b (T b (q w)))^2) = s w
    rw [T_twice hb (qm hw), qe w hw]
    exact T_twice ha (sm hw)
  · rw [Function.comp_apply, qy, T_twice hb hz]

private theorem ψ_cover (h : Cover U x V f) (hb : b ∈ D) (hn : b^2 ∉ V) :
    Cover U x (D ∩ ψ b ⁻¹' V) (f ∘ ψ b) where
  open_target := h.open_target
  open_source := (ψ_diff hb).continuousOn.isOpen_inter_preimage open_D h.open_source
  sub := inter_subset_left
  zero := ⟨zero_D, by rw [mem_preimage, ψ_zero]; exact h.zero⟩
  base := by rw [Function.comp_apply, ψ_zero, h.base]
  diff := h.diff.comp ((ψ_diff hb).mono inter_subset_left) (fun _ hz => hz.2)
  maps _ hz := h.maps hz.2
  branch sub z hz hy := by
    obtain ⟨s, hs, e⟩ := h.branch sub hz.2 hy
    obtain ⟨t, td, tm, te, ty⟩ := ψ_lift hb hs.diff (hs.maps.mono_right h.sub)
      (fun _ hw => ne_of_mem_of_not_mem (hs.maps hw) hn) hy hz.1 e
    refine ⟨t, ⟨td, fun w hw => ⟨tm hw, ?_⟩, fun w hw => ?_⟩, ty⟩
    · rw [mem_preimage, te w hw]; exact hs.maps hw
    · rw [Function.comp_apply, te w hw]; exact hs.rightInv hw

private theorem initial_cover (ho : IsOpen U) (hx : x ∈ U) {R : ℝ} (hR : 0 < R)
    (hbound : U ⊆ ball x R) :
    ∃ V f, Cover U x V f := by
  let F (z : ℂ) := z * R + x
  have Fd : Differentiable ℂ F := by unfold F; fun_prop
  let G (w : ℂ) := (w - x) / R
  have Gd : Differentiable ℂ G := by unfold G; fun_prop
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have F0 : F 0 = x := by simp [F]
  have FG (w : ℂ) : F (G w) = w := by simp [F, G, hr]
  have GF (z : ℂ) : G (F z) = z := by simp [F, G, hr]
  have Gm : MapsTo G U D := by
    intro w hw
    unfold G
    rw [mem_D, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR,
      ← dist_eq_norm]
    exact hbound hw
  refine ⟨F ⁻¹' U, F, ⟨ho, ho.preimage Fd.continuous, ?_, ?_, F0, Fd.differentiableOn,
    mapsTo_preimage .., ?_⟩⟩
  · exact fun z hz => GF z ▸ Gm (show F z ∈ U from hz)
  · rwa [mem_preimage, F0]
  · intro c r sub z _ _
    refine ⟨G, ⟨Gd.differentiableOn, fun w hw => ?_, fun _ _ => FG _⟩, GF z⟩
    rw [mem_preimage, FG]; exact sub hw

private theorem approximate_cover (ho : IsOpen U) (hx : x ∈ U)
    {R : ℝ} (hR : 0 < R) (hbound : U ⊆ ball x R)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ V f, Cover U x V f ∧ ball 0 s ⊆ V := by
  let S := {d : ℝ | ∃ V f, Cover U x V f ∧ ‖deriv f 0‖ = d}
  have hne : S.Nonempty := by
    obtain ⟨_, _, h⟩ := initial_cover ho hx hR hbound
    exact ⟨_, _, _, h, rfl⟩
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho x hx
  have hlr : ∀ d ∈ S, r ≤ d := by
    rintro _ ⟨_, _, h, rfl⟩
    exact h.lower_deriv h.zero hr (by rwa [h.base])
  have hpos : 0 < sInf S := hr.trans_le (le_csInf hne hlr)
  have hbb : BddBelow S := ⟨r, fun {d} => hlr d⟩
  let q := 2 * √s / (1 + √s ^ 2)
  have hs1 : √s < 1 := by simpa using Real.sqrt_lt_sqrt hs.le hs'
  have qp : 0 < q := by unfold q; positivity
  have ql : q < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [sq_pos_of_pos (sub_pos.mpr hs1)])
  obtain ⟨_, ⟨V, F, h, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt hne
    ((lt_div_iff₀ qp).mpr (mul_lt_of_lt_one_right hpos ql))
  refine ⟨V, F, h, fun w hw => ?_⟩
  by_contra hn
  have hn0 : w ≠ 0 := ne_of_mem_of_not_mem h.zero hn |>.symm
  obtain ⟨b, rfl⟩ : ∃ b : ℂ, b^2 = w :=
    ⟨Complex.exp (Complex.log w / 2),
      by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hn0]⟩
  rw [mem_ball_zero_iff, norm_pow] at hw
  have hbs : ‖b‖ ≤ √s := Real.le_sqrt_of_sq_le hw.le
  have hb := mem_D.mpr (hbs.trans_lt hs1)
  apply not_lt_of_ge (csInf_le hbb ⟨_, _, ψ_cover h hb hn, rfl⟩)
  rw [deriv_comp _ (h.diffAt (by rw [ψ_zero]; exact h.zero))
    ((ψ_diff hb).differentiableAt (open_D.mem_nhds zero_D)),
    norm_mul, ψ_zero, ψ_deriv hb]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    ((lt_div_iff₀ qp).mp hsmall)
  unfold q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖b‖ * √s ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hs1.le).trans (mem_D.mp hb).le
  linarith [mul_nonneg (sub_nonneg.mpr hbs) (sub_nonneg.mpr this)]

private structure Approx (U : Set ℂ) (x : ℂ) (p : Ultrafilter ℕ) (W S : ℕ → Set ℂ)
    (F : ℕ → ℂ → ℂ) : Prop where
  cov (n : ℕ) : Cover (W n) x (S n) (F n)
  sub (n : ℕ) : W n ⊆ U
  source {r : ℝ} : r < 1 → ∀ᶠ n in (p : Filter ℕ), ball 0 r ⊆ S n
  target {c : ℂ} {r : ℝ} : ball c r ⊆ U → ∀ᶠ n in (p : Filter ℕ), ball c r ⊆ W n

private theorem exists_approx (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p W S F, Approx U x p W S F := by
  obtain ⟨s, -, hs, ht⟩ := exists_seq_strictMono_tendsto' (by exact one_pos : (0:ℝ) < 1)
  let W (n : ℕ) := U ∩ ball x (n + 1)
  have step (n : ℕ) : ∃ V f, Cover (W n) x V f ∧ ball 0 (s n) ⊆ V :=
    approximate_cover (ho.inter isOpen_ball) ⟨hx, mem_ball_self (by positivity)⟩
      (by positivity) inter_subset_right (hs n).1 (hs n).2
  choose S F h using step
  refine ⟨Ultrafilter.of atTop, W, S, F, ⟨fun n => (h n).1, fun _ => inter_subset_left,
    ?_, ?_⟩⟩
  · intro r hr
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [ht.eventually (le_mem_nhds hr)] with n hn
    exact (ball_subset_ball hn).trans (h n).2
  · intro c r sub
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + dist c x)] with n hn
    exact subset_inter sub (ball_subset_ball' (by linarith))

variable {p : Ultrafilter ℕ} {W S : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}

private theorem Approx.bounds (h : Approx U x p W S F) (ha : a ∉ U) (hb : b ∉ U)
    (hab : a ≠ b) (hz : z ∈ D) :
    ∃ V ⊆ D, IsOpen V ∧ z ∈ V ∧ ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (F n) V ∧ ∀ y ∈ V, δ ≤ ‖F n y - a‖ ∧ ‖F n y‖ ≤ C := by
  obtain ⟨s, hs, hs'⟩ := exists_between (mem_D.mp hz)
  obtain ⟨r, hsr, hr⟩ := exists_between hs'
  obtain ⟨δ, hδ, C, hc⟩ := schottky_uniform hab ((norm_nonneg _).trans hs.le) hsr 0 x
  refine ⟨ball 0 s, ball_subset_ball hs'.le, isOpen_ball, mem_ball_zero_iff.mpr hs, δ, hδ, C, ?_⟩
  filter_upwards [h.source hr] with n hn
  have fd := (h.cov n).diff.mono hn
  have fm := (h.cov n).maps.mono hn (h.sub n)
  exact ⟨fd.mono (ball_subset_ball hsr.le), fun y hy => hc fd (h.cov n).base
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) ha)
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) hb) y (ball_subset_closedBall hy)⟩

private theorem Approx.limit_branch (h : Approx U x p W S F)
    (lim : ∀ w ∈ D, ∀ a : ℕ → ℂ, Tendsto a p (𝓝 w) →
      Tendsto (fun n => F n (a n)) p (𝓝 (f w)))
    {c : ℂ} {r : ℝ} (sub : ball c r ⊆ U) (hz : z ∈ D) (hy : f z ∈ ball c r) :
    ∃ s : ℂ → ℂ, Branch f D (ball c r) s ∧ s (f z) = z := by
  have lz := lim z hz _ tendsto_const_nhds
  have aux : ∀ᶠ n in (p : Filter ℕ),
      ∃ s, Branch (F n) (S n) (ball c r) s ∧ s (F n z) = z := by
    obtain ⟨_, hz', hr⟩ := exists_between (mem_D.mp hz)
    filter_upwards [h.source hr, h.target sub, lz.eventually (isOpen_ball.mem_nhds hy)]
      with n hs hw hzn
    exact (h.cov n).branch hw (hs (mem_ball_zero_iff.mpr hz')) hzn
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ → ℂ, ∀ᶠ n in (p : Filter ℕ),
      Branch (F n) (S n) (ball c r) (t n) ∧ t n (F n z) = z := by
    obtain ⟨v, hv, haux⟩ := eventually_iff_exists_mem.mp aux
    choose! t ht using haux
    exact ⟨t, eventually_of_mem hv ht⟩
  have hbounded : ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (t n) (ball c r) ∧ ∀ w ∈ ball c r, ‖t n w‖ ≤ 1 :=
    ht.mono fun n hn => ⟨hn.1.diff, fun _ hw => (mem_D.mp ((h.cov n).sub (hn.1.maps hw))).le⟩
  obtain ⟨s, sd, sl⟩ := normal_limit p (fun _ hw =>
    ⟨_, subset_rfl, isOpen_ball, hw, _, hbounded⟩)
  have sy : s (f z) = z :=
    tendsto_nhds_unique_of_eventuallyEq (sl _ hy _ lz) tendsto_const_nhds (ht.mono fun _ hn => hn.2)
  have sb (w) (hw : w ∈ ball c r) : ‖s w‖ ≤ 1 :=
    le_of_tendsto (sl w hw _ tendsto_const_nhds).norm
      (hbounded.mono fun _ hn => hn.2 w hw)
  have sm : MapsTo s (ball c r) D := by
    intro w hw
    rw [mem_D]
    by_contra! bad
    have ee : s (f z) = s w := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball c r).isPreconnected isOpen_ball sd hw
      (fun {v} hv => (sb v hv).trans bad) hy
    rw [← ee, sy] at bad
    exact bad.not_gt (mem_D.mp hz)
  refine ⟨s, ⟨sd, sm, fun w hw => ?_⟩, sy⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (lim _ (sm hw) _ (sl w hw _ tendsto_const_nhds)) tendsto_const_nhds
    (ht.mono fun _ hn => hn.1.rightInv hw)

theorem exists_cover (ho : IsOpen U) (hx : x ∈ U)
    (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b) :
    ∃ f : ℂ → ℂ, Cover U x D f := by
  obtain ⟨p, W, S, F, h⟩ := exists_approx ho hx
  obtain ⟨f, fd, lim⟩ := normal_limit (U := D) (F := F) p (by
    intro z hz
    obtain ⟨_, sub, hv, hz', _, -, _, hbd⟩ := h.bounds ha hb hab hz
    exact ⟨_, sub, hv, hz', _, hbd.mono fun _ hn =>
      ⟨hn.1, fun y hy => (hn.2 y hy).2⟩⟩)
  have base := tendsto_nhds_unique_of_eventuallyEq (lim 0 zero_D _ tendsto_const_nhds)
    tendsto_const_nhds (Eventually.of_forall fun n => (h.cov n).base)
  refine ⟨f, ⟨ho, open_D, subset_rfl, zero_D, base, fd, ?_, fun sub _ => h.limit_branch lim sub⟩⟩
  intro z hz
  by_contra bad
  obtain ⟨d, hd, hne⟩ : ∃ d ∉ U, f z ≠ d := by
    by_cases e : f z = a
    · exact ⟨b, hb, e.symm ▸ hab⟩
    · exact ⟨a, ha, e⟩
  obtain ⟨_, -, -, hz', δ, hδ, _, hbd⟩ := h.bounds bad hd hne hz
  have contra : δ ≤ ‖f z - f z‖ :=
    ge_of_tendsto ((lim z hz _ tendsto_const_nhds).sub_const _).norm
      (hbd.mono fun _ hn => (hn.2 z hz').1)
  simpa using hδ.trans_le contra

variable {c y : ℂ} {r : ℝ} {s t : ℂ → ℂ}

theorem Cover.lift_unique (h : Cover U x V f)
    (sd : DifferentiableOn ℂ s (ball c r)) (td : DifferentiableOn ℂ t (ball c r))
    (e : EqOn (f ∘ s) (f ∘ t) (ball c r))
    (hy : y ∈ ball c r) (sy : s y ∈ V) (eq : s y = t y) :
    EqOn s t (ball c r) := by
  refine (sd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (td.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hy ?_
  have li := (h.diff.analyticOnNhd h.open_source _ sy).hasStrictDerivAt.eventually_left_inverse
    (h.deriv_ne_zero sy)
  have nh := isOpen_ball.mem_nhds hy
  have ts : Tendsto t (𝓝 y) (𝓝 (s y)) := eq.symm ▸ td.continuousOn.continuousAt nh
  filter_upwards [nh, (sd.continuousOn.continuousAt nh).eventually li, ts.eventually li]
    with w hw hws hwt
  exact hws.symm.trans ((congrArg _ (e hw)).trans hwt)

private theorem Cover.branch_unique (h : Cover U x V f)
    (hs : Branch f V (ball c r) s) (ht : Branch f V (ball c r) t)
    (hy : y ∈ ball c r) (eq : s y = t y) :
    EqOn s t (ball c r) :=
  h.lift_unique hs.diff ht.diff
    (fun _ hw => (hs.rightInv hw).trans (ht.rightInv hw).symm) hy (hs.maps hy) eq

structure Fiber (f : ℂ → ℂ) (y : ℂ) where
  z : ℂ
  mem : z ∈ D
  over_eq : f z = y

lemma Fiber.ext {f : ℂ → ℂ} {y : ℂ} {a b : Fiber f y} (h : a.z = b.z) : a = b := by
  cases a; cases b; cases h; rfl

theorem Cover.branch_at (h : Cover U x D f)
    (sub : ball c r ⊆ U) (hy : y ∈ ball c r) (i : Fiber f y) :
    ∃ s, Branch f D (ball c r) s ∧ s y = i.z := by
  simpa only [i.over_eq] using h.branch sub i.mem (by rwa [i.over_eq])

theorem Cover.branches (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) :
    ∃ s : Fiber f c → ℂ → ℂ,
      (∀ i, Branch f D (ball c r) (s i)) ∧ (∀ i, s i c = i.z) ∧
      ∀ y ∈ ball c r, ∃ e : Fiber f c ≃ Fiber f y, ∀ i, (e i).z = s i y := by
  have hc := mem_ball_self (x := c) hr
  choose s hs base using h.branch_at sub hc
  refine ⟨s, hs, base, fun w hw => ?_⟩
  let g (i : Fiber f c) : Fiber f w := ⟨s i w, (hs i).maps hw, (hs i).rightInv hw⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eqij
      apply Fiber.ext
      rw [← base, ← base]
      exact h.branch_unique (hs i) (hs j) hw (congrArg Fiber.z eqij) hc
    · intro j
      obtain ⟨t, ht, tj⟩ := h.branch_at sub hw j
      let i : Fiber f c := ⟨t c, ht.maps hc, ht.rightInv hc⟩
      exact ⟨i, Fiber.ext ((h.branch_unique (hs i) ht hc (base i) hw).trans tj)⟩
  exact ⟨.ofBijective g bij, fun _ => rfl⟩

open MeasureTheory

private theorem pack {ι : Type*} (p : ι → ℂ) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (sub : ∀ i, ball (p i) (ρ i) ⊆ D)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (p i) (ρ i)) (ball (p j) (ρ j)))
    (S : Finset ι) :
    ∑ i ∈ S, ρ i ^ 2 ≤ 1 := by
  have hp : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [← mul_le_mul_iff_left₀ hp, one_mul, Finset.sum_mul]
  calc
    _ = ∑ i ∈ S, volume.real (ball (p i) (ρ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [measureReal_def]
        rw [Measure.addHaar_ball _ _ (hρ i), Complex.finrank_real_complex,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        rfl
    _ = volume.real (⋃ i ∈ S, ball (p i) (ρ i)) :=
        (measureReal_biUnion_finset (fun i _ j _ => disj i j)
          (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)).symm
    _ ≤ _ := measureReal_mono (iUnion₂_subset fun i _ => sub i) measure_ball_lt_top.ne

theorem Cover.packing (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) (S : Finset (Fiber f c)) :
    ∑ i ∈ S, (r / ‖deriv f i.z‖ / 40)^2 ≤ 1 := by
  obtain ⟨g, hg, base, -⟩ := h.branches hr sub
  have hc := mem_ball_self (x := c) hr
  have aux (i : Fiber f c) : ∃ a, ball a (r / ‖deriv f i.z‖ / 40) ⊆ g i '' ball c r := by
    have de := h.deriv_branch isOpen_ball (hg i) hc
    rw [base] at de
    rw [div_eq_inv_mul r, ← norm_inv, inv_eq_of_mul_eq_one_right de]
    exact bloch hr (hg i).diff
  choose p hp using aux
  refine pack p _ (fun i => by positivity)
    (fun i => (hp i).trans (hg i).maps.image_subset) ?_ S
  intro i j hij
  refine disjoint_left.mpr fun w hwi hwj => hij ?_
  obtain ⟨u, hu, rfl⟩ := hp i hwi
  obtain ⟨v, hv, eq⟩ := hp j hwj
  have : v = u := ((hg j).rightInv hv).symm.trans ((congrArg f eq).trans ((hg i).rightInv hu))
  subst v
  apply Fiber.ext
  rw [← base, ← base]
  exact h.branch_unique (hg i) (hg j) hu eq.symm hc

end OAI511378H1.Curves.Kernel.Disc
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Uniformization

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Weight
open Filter Metric Set
open scoped Topology

noncomputable section

namespace OAI511378H1.Curves.Kernel.Poincare

open Disc

variable {A : Finset ℂ} {R : ℝ}

def holes (A : Finset ℂ) (R : ℝ) : Finset ℂ :=
  insert (-(2 * R : ℂ)) (insert (2 * R : ℂ) A)

lemma holes_left (A : Finset ℂ) (R : ℝ) : -(2 * R : ℂ) ∈ holes A R := by
  simp [holes]

lemma holes_right (A : Finset ℂ) (R : ℝ) : (2 * R : ℂ) ∈ holes A R := by
  simp [holes]

lemma holes_sub (A : Finset ℂ) (R : ℝ) : A ⊆ holes A R := by
  intro a ha; simp [holes, ha]

lemma holes_card (A : Finset ℂ) (R : ℝ) :
    (holes A R).card ≤ A.card + 2 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)

private lemma holes_cases (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    (a ∈ A) ∨ (‖a‖ = 2 * R ∧ (a = -(2 * R : ℂ) ∨ a = 2 * R)) := by
  simp only [holes, Finset.mem_insert] at ha
  rcases ha with rfl | rfl | ha
  · simp [abs_of_pos hg.pos]
  · simp [abs_of_pos hg.pos]
  · exact .inl ha

lemma holes_norm (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    ‖a‖ ≤ 2 * R := by
  rcases holes_cases hg ha with ha' | ha'
  · exact (hg.norm_le ha').trans (by linarith [hg.pos])
  · exact ha'.1.le

private lemma holes_gap (hg : Geometry A R) {a b : ℂ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ = 2 * R) :
    4 / R ≤ dist a b := by
  calc
    _ ≤ 1 := (div_le_one hg.pos).mpr (by linarith [hg.large])
    _ ≤ dist a b := by
      linarith [dist_triangle 0 a b, dist_zero_left a, dist_zero_left b, hg.large]

lemma holes_sep (hg : Geometry A R) {a b : ℂ}
    (ha : a ∈ holes A R) (hb : b ∈ holes A R) (hne : a ≠ b) :
    4 / R ≤ dist a b := by
  rcases holes_cases hg ha with ha' | ha' <;> rcases holes_cases hg hb with hb' | hb'
  · exact hg.sep ha' hb' hne
  · exact holes_gap hg (by linarith [hg.norm_le ha', hg.pos]) hb'.1
  · rw [dist_comm]; exact holes_gap hg (by linarith [hg.norm_le hb', hg.pos]) ha'.1
  · have he : b = -a := by
      rcases ha'.2 with rfl | rfl <;> rcases hb'.2 with rfl | rfl <;> first | contradiction | simp
    rw [he, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, ha'.1]
    exact (div_le_one hg.pos |>.mpr (by linarith [hg.large])).trans (by linarith [hg.large])

lemma core_sep (hg : Geometry A R) {x : U A} (hx : InCore R x)
    {a : ℂ} (ha : a ∈ holes A R) :
    1 / R ≤ dist (x : ℂ) a := by
  rcases holes_cases hg ha with ha' | ha'
  · exact hx.le_dist ha'
  · exact (div_le_div_of_nonneg_right (by norm_num) hg.pos.le).trans
      (holes_gap hg hx.norm_le ha'.1)

structure Region (A : Finset ℂ) (R : ℝ) (Ω : Set ℂ) : Prop where
  geo : Geometry A R
  open_target : IsOpen Ω
  sub : Ω ⊆ U (holes A R)
  margin {y : U A} : InCore R y → ball (y : ℂ) (1 / R^2) ⊆ Ω

variable {Ω : Set ℂ}

lemma full_region (hg : Geometry A R) : Region A R (U (holes A R)) where
  geo := hg
  open_target := isOpen_U _
  sub := subset_rfl
  margin hy a ha ha' := by
    rw [mem_ball, dist_comm] at ha
    exact ha.not_ge ((one_div_le_one_div_of_le hg.pos (le_self_pow₀ hg.one_le (by decide))).trans
      (core_sep hg hy ha'))

lemma Region.core_mem (h : Region A R Ω) {y : U A} (hy : InCore R y) :
    (y : ℂ) ∈ Ω :=
  h.margin hy (mem_ball_self (one_div_pos.mpr (pow_pos h.geo.pos _)))

lemma Region.subU (h : Region A R Ω) : Ω ⊆ U A :=
  fun _ hz ha => h.sub hz (holes_sub _ _ ha)

structure Model (Ω : Set ℂ) (R : ℝ) (h : ℕ) (x : U A) where
  region : Region A R Ω
  four : 4 ≤ h
  core_x : InCore R x
  f : ℂ → ℂ
  cov : Disc.Cover Ω x D f

variable {x : U A} {h : ℕ}

lemma exists_model (hregion : Region A R Ω) (hh : 4 ≤ h) (hx : InCore R x) :
    Nonempty (Model Ω R h x) := by
  have hne : -(2 * R : ℂ) ≠ 2 * R := by
    exact_mod_cast show -(2 * R) ≠ 2 * R by linarith [hregion.geo.pos]
  obtain ⟨f, hf⟩ := exists_cover hregion.open_target (hregion.core_mem hx)
    (fun ha => hregion.sub ha (holes_left _ _)) (fun hb => hregion.sub hb (holes_right _ _)) hne
  exact ⟨⟨hregion, hh, hx, f, hf⟩⟩

def depth (z : ℂ) : ℝ := -Real.log (1 - ‖z‖)

lemma exp_depth {z : ℂ} (hz : z ∈ D) :
    Real.exp (-depth z) = 1 - ‖z‖ := by
  rw [depth, neg_neg, Real.exp_log (sub_pos.mpr (mem_D.mp hz))]

lemma depth_nonneg {z : ℂ} (hz : z ∈ D) : 0 ≤ depth z :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (mem_D.mp hz).le)
    (sub_le_self _ (norm_nonneg _)))

@[simp] public lemma depth_zero : depth 0 = 0 := by simp [depth]

def ratio (A : Finset ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  ∏ a ∈ holes A R, ((y - a) / (x - a))

private lemma ratio_self {u : ℂ} (hu : u ∈ U (holes A R)) :
    ratio A R u u = 1 :=
  Finset.prod_eq_one fun _ ha =>
    div_self (sub_ne_zero.mpr (fun e => hu (e.symm ▸ ha)))

private lemma ratio_mul {u v : ℂ} (hu : u ∈ U (holes A R)) (hv : v ∈ U (holes A R)) :
    ratio A R u v * ratio A R v u = 1 := by
  rw [ratio, ratio, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha => ?_
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr (fun e : u = a => hu (e.symm ▸ ha))) |>.trans
    (div_self (sub_ne_zero.mpr (fun e => hv (e.symm ▸ ha))))

def Decay (A : Finset ℂ) (R : ℝ) (y : ℂ) (δ : ℝ) : Prop :=
  δ = 1 ∨ ∃ a ∈ holes A R, δ = dist y a

lemma Decay.nonneg {y : ℂ} {δ : ℝ} (hd : Decay A R y δ) : 0 ≤ δ := by
  rcases hd with rfl | ⟨_, -, rfl⟩
  · exact zero_le_one
  · exact dist_nonneg

variable {y : ℂ} {Z δ : ℝ}

private lemma ratio_bound (hg : Geometry A R) (hx : InCore R x)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    ‖ratio A R x y‖ ≤ Z ^ (3 * (A.card + 2)) * δ := by
  have Z1 := hg.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  have fac (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z * dist y a := by
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
    calc
      _ ≤ dist y a / (1/R) :=
        div_le_div_of_nonneg_left dist_nonneg (one_div_pos.mpr hg.pos) (core_sep hg hx ha)
      _ ≤ _ := by rw [one_div, div_inv_eq_mul, mul_comm]; gcongr
  have fac' (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 := by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]
    refine (fac a ha).trans (mul_le_mul_of_nonneg_left ?_ Zp.le)
    calc
      dist y a ≤ 3 * Z := by linarith [dist_le_norm_add_norm y a, holes_norm hg ha]
      _ ≤ Z^2 := by rw [sq]; gcongr; linarith [hg.large]
  obtain ⟨a, ha, he⟩ : ∃ a ∈ holes A R, ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 * δ := by
    rcases hd with rfl | ⟨a, ha, rfl⟩
    · exact ⟨_, holes_left A R, by rw [mul_one]; exact fac' _ (holes_left ..)⟩
    · exact ⟨a, ha, (fac a ha).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ Z1 (by decide)) dist_nonneg)⟩
  rw [ratio, norm_prod, ← Finset.prod_erase_mul _ _ ha]
  calc
    _ ≤ (∏ _b ∈ (holes A R).erase a, Z^3) * (Z^3 * δ) := by
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun _ hb => fac' _ (Finset.mem_of_mem_erase hb))) he (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, Finset.prod_erase_mul _ (fun _ => Z^3) ha, Finset.prod_const, ← pow_mul]
      have := hd.nonneg
      gcongr; exact holes_card ..

lemma ratio_lower (hg : Geometry A R) (hx : InCore R x)
    {w : U A} (hw : InCore R w) :
    1 ≤ ‖ratio A R x w‖ * R ^ (3 * (A.card + 2)) := by
  have hu := (full_region hg).core_mem hx
  have hv := (full_region hg).core_mem hw
  calc
    _ = ‖ratio A R x w‖ * ‖ratio A R w x‖ := by rw [← norm_mul, ratio_mul hu hv, norm_one]
    _ ≤ _ := by
      gcongr
      simpa using ratio_bound hg hw le_rfl hx.norm_le (.inl rfl)

namespace Model

variable (m : Model Ω R h x)

def weight (z : ℂ) : ℂ :=
  (ratio A R x (m.f z) ^ 20 * dslope m.f 0 z / deriv m.f z) ^ h

lemma weight_zero : m.weight 0 = 1 := by
  rw [weight, m.cov.base, ratio_self (m.region.sub (m.region.core_mem m.core_x)), one_pow,
    dslope_same, one_mul, div_self (m.cov.deriv_ne_zero zero_D), one_pow]

lemma weight_diag {z : ℂ} (hz : z ≠ 0) (he : m.f z = x) : m.weight z = 0 := by
  rw [weight, dslope_of_ne _ hz, slope_def_field, he, m.cov.base, sub_self, zero_div,
    mul_zero, zero_div, zero_pow (by have := m.four; omega)]

lemma weight_diff : DifferentiableOn ℂ m.weight D := by
  have ratio_d : DifferentiableOn ℂ (fun z => ratio A R x (m.f z)) D := by
    unfold ratio
    exact DifferentiableOn.fun_finsetProd (fun a _ => (m.cov.diff.sub_const _).div_const _)
  exact (((ratio_d.pow _).mul
    ((Complex.differentiableOn_dslope (open_D.mem_nhds zero_D)).mpr m.cov.diff)).div
    (m.cov.diff.deriv open_D) (fun _ => m.cov.deriv_ne_zero)).pow _

variable {z : ℂ}

lemma local_dslope {w : ℂ} (hw : ‖w‖ ≤ 1/2000) (hz : z ∈ ball w (1/2000)) :
    ‖dslope m.f w z‖ ≤ R^22 := by
  have hg := m.region.geo
  have sub : ball w (1/2000) ⊆ ball 0 (1/1000) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have bound (v : ℂ) (hv : v ∈ ball w (1/2000)) : ‖m.f v‖ ≤ R^20 := by
    refine schottky_small hg.large m.cov.diff (by rw [m.cov.base]; exact m.core_x.norm_le)
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_left A R))
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_right A R))
      (mem_ball_zero_iff.mp (sub hv)).le
  have map : MapsTo m.f (ball w (1/2000)) (closedBall (m.f w) (2 * R^20)) :=
    fun v hv => (dist_le_norm_add_norm _ _).trans
      (by linarith [bound v hv, bound w (mem_ball_self (by norm_num))])
  refine (Complex.norm_dslope_le_div_of_mapsTo_ball
    (m.cov.diff.mono (sub.trans (ball_subset_ball (by norm_num)))) map hz).trans ?_
  have hs : (4000 : ℝ) ≤ R^2 := (show (4000:ℝ) ≤ 100^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hg.large _)
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hg.pos.le 20)]

lemma dslope_bound (hZ : R ≤ Z) (hz : ‖m.f z‖ ≤ Z) :
    ‖dslope m.f 0 z‖ ≤ Z ^ 22 := by
  have g := m.region.geo
  rcases lt_or_ge ‖z‖ (1/2000) with h | h
  · exact (m.local_dslope (by norm_num) (mem_ball_zero_iff.mpr h)).trans
      (pow_le_pow_left₀ g.pos.le hZ _)
  · rw [dslope_of_ne _ (norm_pos_iff.mp (by linarith)), slope_def_field, norm_div, sub_zero,
      m.cov.base]
    have Zl := g.large.trans hZ
    calc
      _ ≤ (Z + Z) / (1/2000) := by
          gcongr
          exact (norm_sub_le ..).trans (add_le_add hz (m.core_x.norm_le.trans hZ))
      _ = Z * 4000 := by ring
      _ ≤ Z * Z^21 := mul_le_mul_of_nonneg_left (calc
          (4000:ℝ) ≤ 100^2 := by norm_num
          _ ≤ Z^2 := by gcongr
          _ ≤ Z^21 := by gcongr <;> linarith) (by linarith)
      _ = _ := by ring

def mass (z : ℂ) : ℝ :=
  ‖m.weight z‖ * Real.exp (depth z * h / 2)

lemma mass_nonneg (z : ℂ) : 0 ≤ m.mass z := by
  unfold mass; positivity

lemma norm_weight_le (hz : z ∈ D) : ‖m.weight z‖ ≤ m.mass z :=
  le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by have := depth_nonneg hz; positivity))

variable {ρ : ℝ}

private lemma decay_factor (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω) (i : Fiber m.f y) :
    (ρ / ‖deriv m.f i.z‖ / 40 * Real.exp (depth i.z / 2)) ^ h ≤
      (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
  set b := ρ / ‖deriv m.f i.z‖ / 40
  have bp : 0 ≤ b := by unfold b; positivity
  have bd : b ≤ Real.exp (-depth i.z) := by
    have hy := m.cov.lower_deriv_gap i.mem hp (by rwa [i.over_eq])
    have dd := (div_le_iff₀' (norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem))).mpr hy
    rw [exp_depth i.mem]
    unfold b
    linarith [sq_nonneg (1 - ‖i.z‖), mem_D.mp i.mem]
  have ble (u : ℝ) (hu : u ≤ depth i.z) : b * Real.exp u ≤ 1 := by
    calc
      _ ≤ Real.exp (-depth i.z) * Real.exp (depth i.z) := by gcongr
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ ≤ (b * Real.exp (depth i.z / 2)) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (ble _ (by linarith [depth_nonneg i.mem])) m.four
    _ = (b * (b * Real.exp (depth i.z))) ^ 2 := by
      have eq : Real.exp (depth i.z / 2) ^ 2 = Real.exp (depth i.z) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [← eq]; ring
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right bp (ble _ le_rfl)

lemma sum_mass_of_dslope (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M)
    {S : Finset (Fiber m.f y)} (hs : ∀ i ∈ S, ‖dslope m.f 0 i.z‖ ≤ M) :
    ∑ i ∈ S, m.mass i.z ≤ (‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)) ^ h := by
  let C := ‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)
  have Cp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ S, C ^ h * (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.decay_factor hp sub i) (pow_nonneg Cp h))
      rw [mass, weight, norm_pow, norm_div, norm_mul, norm_pow, i.over_eq,
        show depth i.z * h / 2 = h * (depth i.z / 2) by ring, Real.exp_nat_mul,
        ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ ≤ ‖ratio A R x y‖ ^ 20 * M / ‖deriv m.f i.z‖ * Real.exp (depth i.z / 2) := by
          gcongr; exact hs i hi
        _ = _ := by unfold C; field_simp
    _ ≤ C ^ h := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg Cp h) (m.cov.packing hp sub S)

private lemma sum_mass (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ)
    (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤
      (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h := by
  have g := m.region.geo
  have Z1 := g.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  refine le_trans (m.sum_mass_of_dslope hp sub (by positivity)
    (fun i _ => m.dslope_bound hZ (by rwa [i.over_eq]))) ?_
  have dp := hd.nonneg
  gcongr
  calc
    _ ≤ (Z ^ (3 * (A.card + 2)) * δ) ^ 20 * (Z ^ 22 * Z / ρ) := by
      gcongr
      · exact ratio_bound g m.core_x hZ hy hd
      · linarith [g.large]
    _ = Z ^ (3 * (A.card + 2) * 20 + 23) * δ ^ 20 / ρ := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by gcongr; omega

def total (y : ℂ) : ℝ :=
  ∑' i : Fiber m.f y, m.mass i.z

lemma total_nonneg (y : ℂ) : 0 ≤ m.total y :=
  tsum_nonneg (fun _ => m.mass_nonneg _)

lemma fiber_empty (hy : y ∉ Ω) : IsEmpty (Fiber m.f y) :=
  ⟨fun i => hy (i.over_eq ▸ m.cov.maps i.mem)⟩

lemma total_out (hy : y ∉ Ω) : m.total y = 0 := by
  have := m.fiber_empty hy
  simp [total]

lemma summable_mass (y : ℂ) : Summable (fun i : Fiber m.f y => m.mass i.z) := by
  by_cases hy : y ∈ Ω
  · obtain ⟨_, hp, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
    exact summable_of_sum_le (fun _ => m.mass_nonneg _)
      (m.sum_mass hp sub (le_max_left ..) (le_max_right ..) (.inl rfl))
  · have := m.fiber_empty hy
    let : Fintype (Fiber m.f y) := Fintype.ofIsEmpty
    exact (hasSum_fintype _).summable

lemma sum_mass_le_total (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤ m.total y :=
  (m.summable_mass y).sum_le_tsum _ (fun _ _ => m.mass_nonneg _)

lemma total_bound (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h :=
  (m.summable_mass y).tsum_le_of_sum_le (m.sum_mass hp sub hZ hy hd)

lemma locally_bounded_total (hy : y ∈ Ω) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 y, m.total w ≤ C := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  let Z := max R (‖y‖ + r)
  refine ⟨(Z ^ (100 * (A.card + 2)) * 1 ^ 20 / (r/2)) ^ h, ?_⟩
  filter_upwards [ball_mem_nhds y (half_pos hr)] with w hw
  rw [mem_ball] at hw
  exact m.total_bound (half_pos hr) ((ball_subset_ball' (by linarith)).trans sub)
    (le_max_left ..)
    (le_trans (by rw [dist_eq_norm] at hw; linarith [norm_le_norm_sub_add w y]) (le_max_right ..))
    (.inl rfl)

lemma total_core {w : U A} (hw : InCore R w) :
    m.total w ≤ (R ^ (110 * (A.card + 2))) ^ h := by
  have R1 := m.region.geo.one_le
  have Rp := one_pos.trans_le R1
  refine (m.total_bound (by positivity) (m.region.margin hw) le_rfl hw.norm_le (.inl rfl)).trans ?_
  rw [one_pow, mul_one, one_div, div_inv_eq_mul, ← pow_add]
  gcongr; omega

lemma total_full (full : U (holes A R) ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ Z ^ (100 * (A.card + 2) * h) * δ ^ 2 := by
  have Zp := m.region.geo.pos.trans_le hZ
  by_cases hy' : y ∈ Ω
  case neg => rw [m.total_out hy']; positivity
  obtain ⟨a, ha, hmin⟩ := (holes A R).exists_min_image (dist y) ⟨_, holes_left A R⟩
  let d := min 1 (dist y a)
  have dp : 0 < d := lt_min one_pos (dist_pos.mpr (fun he => m.region.sub hy' (he.symm ▸ ha)))
  have d1 : d ≤ 1 := min_le_left ..
  have sd (b) (hb : b ∈ holes A R) : d ≤ dist y b :=
    (min_le_right ..).trans (hmin b hb)
  have sub : ball y d ⊆ Ω := by
    intro z hz
    rw [mem_ball, dist_comm] at hz
    exact full (fun he => hz.not_ge (sd z he))
  have ddec : Decay A R y d := by
    rcases min_choice 1 (dist y a) with e | e
    · exact .inl e
    · exact .inr ⟨a, ha, e⟩
  have dd : d ≤ δ := by
    rcases hd with rfl | ⟨_, hb, rfl⟩
    · exact d1
    · exact sd _ hb
  refine (m.total_bound dp sub hZ hy ddec).trans ?_
  rw [mul_div_assoc, show d^20 / d = d^19 by field_simp, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one dp.le d1 (show 2 ≤ 19 * h by have := m.four; omega)).trans
      (pow_le_pow_left₀ dp.le dd _)) (by positivity)

private lemma dist_dslope (z : ℂ) :
    dist (m.f z) x = ‖z‖ * ‖dslope m.f 0 z‖ := by
  rw [dist_eq_norm, ← m.cov.base, ← sub_smul_dslope, norm_smul, sub_zero]

private lemma small_two (g : Geometry A R) : 1 / R^2 < 1/2000 :=
  one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (show (2000:ℝ) < 100^2 by norm_num)
      (pow_le_pow_left₀ (by norm_num) g.large _))

variable {s : ℂ → ℂ}

private lemma small_branch (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hz : ‖z‖ < 1 / R^24) :
    s (m.f z) = z := by
  have g := m.region.geo
  have Rp := g.pos
  have lt : 1 / R^24 < 1/2000 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one_le (by decide))) (small_two g)
  have sub : ball 0 (1 / R^24) ⊆ D := ball_subset_ball (by linarith)
  have map : MapsTo m.f (ball 0 (1 / R^24)) (ball (x : ℂ) (1 / R^2)) := by
    intro w hw
    rw [mem_ball, m.dist_dslope]
    have le := m.local_dslope (by norm_num : ‖(0 : ℂ)‖ ≤ _) (ball_subset_ball lt.le hw)
    calc
      _ ≤ ‖w‖ * R^22 := by gcongr
      _ < 1 / R^24 * R^22 := by gcongr; exact mem_ball_zero_iff.mp hw
      _ = _ := by field_simp
  exact (m.cov.lift_unique differentiableOn_id (hs.diff.comp (m.cov.diff.mono sub) map)
    (fun _ hw => (hs.rightInv (map hw)).symm) (mem_ball_self (by positivity)) zero_D
    (by rw [Function.comp_apply, m.cov.base, sx]; rfl) (mem_ball_zero_iff.mpr hz)).symm

private lemma off_dslope (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R)
    (i : Fiber m.f y) (hne : i.z ≠ s y) :
    ‖dslope m.f 0 i.z‖ ≤ 1 / R^176 := by
  have lo : 1 / R^24 ≤ ‖i.z‖ := by
    by_contra! bad
    exact hne ((m.small_branch hs sx bad).symm.trans (congrArg _ i.over_eq))
  have Rp := m.region.geo.pos
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 1 / R^24)]
  calc
    _ ≤ ‖i.z‖ * ‖dslope m.f 0 i.z‖ := by gcongr
    _ ≤ 1 / overhead R := by rw [← m.dist_dslope, i.over_eq]; exact hy
    _ = _ := by rw [one_div_mul_one_div, ← pow_add]; rfl

private lemma direct_lower (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R) (hy' : y ∈ ball (x : ℂ) (1 / R^2)) :
    depth (s y) ≤ 1 ∧
      (‖ratio A R x y‖ ^ 20 / R^24) ^ h ≤ ‖m.weight (s y)‖ := by
  have g := m.region.geo
  have Rp := g.pos
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball hs.diff
    (R₂ := 1) (by rw [sx]; exact hs.maps.mono_right ball_subset_closedBall) hy'
  rw [sx, dist_zero_right, one_div_one_div] at d
  have ly : ‖s y‖ ≤ 1/2000 := by
    refine d.trans (le_trans ?_ (small_two g).le)
    calc
      _ ≤ R^2 * (1 / overhead R) := by gcongr
      _ ≤ R^2 * (1 / R^4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ g.one_le (by decide))) (by positivity)
      _ = _ := by field_simp
  constructor
  · rw [← neg_le_neg_iff, ← Real.exp_le_exp, exp_depth (hs.maps hy'), Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num) |>.mpr (Real.add_one_le_exp 1)).trans
      (by linarith)
  have hi : ‖deriv m.f (s y)‖ ≤ R^22 := by
    rw [← dslope_same]
    exact m.local_dslope ly (mem_ball_self (by norm_num))
  have lo : 1 / R^2 ≤ ‖dslope m.f 0 (s y)‖ := by
    by_cases e : s y = 0
    · rw [e, dslope_same]
      exact m.cov.lower_deriv zero_D (by positivity)
        (by rw [m.cov.base]; exact m.region.margin m.core_x)
    rw [div_le_iff₀' (by positivity)]
    have ds := m.dist_dslope (s y)
    rw [hs.rightInv hy'] at ds
    rw [ds] at d
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr e)
  rw [weight, norm_pow, norm_div, norm_mul, norm_pow, hs.rightInv hy']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have dp := norm_pos_iff.mpr (m.cov.deriv_ne_zero (hs.maps hy'))
  calc
    _ = ‖ratio A R x y‖ ^ 20 * (1 / R^2) / R^22 := by field_simp
    _ ≤ _ := by gcongr

theorem dominant {w : U A} (hw : InCore R w) (hy : dist x w ≤ 1 / overhead R) :
    (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) ∧
    ∃ (s : ℂ → ℂ) (i : Fiber m.f w),
      Branch m.f D (ball (x : ℂ) (1 / R^2)) s ∧ s x = 0 ∧ s w = i.z ∧ depth i.z ≤ 1 ∧
      1 ≤ ‖m.weight i.z‖ * (R ^ (110 * (A.card + 2))) ^ h ∧
      ∀ S : Finset (Fiber m.f w), i ∉ S →
        ∑ j ∈ S, ‖m.weight j.z‖ ≤ (1/10 : ℝ) ^ h * ‖m.weight i.z‖ := by
  have g := m.region.geo
  have Rp := g.pos
  rw [dist_comm] at hy
  have hy' : (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) :=
    hy.trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by linarith [g.large]) (by decide)))
  obtain ⟨s, hs, sx⟩ := m.cov.branch_at (m.region.margin m.core_x)
    (mem_ball_self (by positivity)) ⟨0, zero_D, m.cov.base⟩
  let i : Fiber m.f w := ⟨s w, hs.maps hy', hs.rightInv hy'⟩
  obtain ⟨l, lo⟩ := m.direct_lower hs sx hy hy'
  refine ⟨hy', s, i, hs, sx, rfl, l, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← mul_pow]
    apply one_le_pow₀
    calc
      1 ≤ (‖ratio A R x w‖ * R ^ (3 * (A.card + 2))) ^ 20 :=
        one_le_pow₀ (ratio_lower g m.core_x hw)
      _ = ‖ratio A R x w‖ ^ 20 / R^24 * R ^ (24 + 3 * (A.card + 2) * 20) := by
        rw [mul_pow, pow_add, pow_mul R (3 * (A.card + 2)), ← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one_le (by omega)) (by positivity)
  · intro S hS
    have ds (j) (hj : j ∈ S) := m.off_dslope hs sx hy j
      (fun e => hS ((Fiber.ext e : j = i) ▸ hj))
    refine le_trans (Finset.sum_le_sum fun j _ => m.norm_weight_le j.mem) ?_
    refine (m.sum_mass_of_dslope (by positivity) (m.region.margin hw) (by positivity) ds).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [← mul_pow, mul_comm (1 / 10 : ℝ), div_eq_mul_one_div (‖ratio A R x w‖ ^ 20),
      mul_assoc]
    refine pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    field_simp
    exact le_trans (by norm_num : (40:ℝ)*10 ≤ 100^2)
      ((pow_le_pow_left₀ (by norm_num) g.large _).trans (pow_le_pow_right₀ g.one_le (by decide)))

private lemma finite_cut (y : ℂ) (T : ℝ) :
    {i : Fiber m.f y | depth i.z ≤ T}.Finite := by
  by_cases hy : y ∈ Ω
  case neg =>
    have := m.fiber_empty hy
    exact toFinite _
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  have sub' : closedBall 0 (1 - Real.exp (-T)) ⊆ D :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-T)])
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((m.cov.diff.deriv open_D).continuousOn.mono sub')
  have summ := summable_of_sum_le (fun i => by positivity) (m.cov.packing hr sub)
  have ev : ∀ᶠ i : Fiber m.f y in cofinite, ¬ depth i.z ≤ T := by
    filter_upwards [summ.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : 0 < (r / max 1 C / 40)^2))]
      with i hi he
    have b := hC i.z (mem_closedBall_zero_iff.mpr (by
      linarith [exp_depth i.mem, Real.exp_le_exp.mpr (neg_le_neg he)]))
    have := norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem)
    apply not_le_of_gt hi
    gcongr
    exact b.trans (le_max_right ..)
  exact (mem_cofinite.mp ev).subset fun _ he hn => hn he

def cut (y : ℂ) (T : ℝ) : Finset (Fiber m.f y) :=
  (m.finite_cut y T).toFinset

lemma mem_cut {T : ℝ} {i : Fiber m.f y} :
    i ∈ m.cut y T ↔ depth i.z ≤ T := by simp [cut]

end Model

end OAI511378H1.Curves.Kernel.Poincare
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Weight

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_ModerateSpec
noncomputable section

open Path.Homotopic.Quotient

namespace OAI511378H1.Curves.Kernel

def extra (A : Finset ℂ) : ℕ := 1000 * (A.card + 2)

section
variable {A : Finset ℂ} {x : U A} {M : Type*}

def Hol [NormedAddCommGroup M] [NormedSpace ℂ M] (q : ∀ y, πpath x y → M) : Prop :=
  ∀ {y} (p : πpath x y),
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)

end

class ModerateClaim : Prop where
  extend {A : Finset ℂ} {R : ℝ}
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {q : ∀ y, πpath x y → M} {d : ℕ} :
    Geometry A R → InCore R x → Hol q →
    (∃ C : ℝ, ∀ y p, ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) →
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * B

variable {A : Finset ℂ} {x : U A}

lemma Hol.smul {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) :
    Hol (x := x) (fun y p => D y • q y p) := by
  intro y p
  refine AnalyticAt.smul ?_ (hq p)
  exact (hD y).congr ((eventually_coe_toU y).mono fun z hz => congrArg D hz.symm)

variable [ModerateClaim] {R : ℝ}
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma ModerateClaim.with_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) (hxD : D x ≠ 0)
    (hg : Geometry A R) (hx : InCore R x)
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {d : ℕ} (hgr : ∃ C : ℝ, ∀ (y : U A) p, ‖D y‖ * ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * (‖D y‖ / ‖D x‖) * B := by
  let f (y : U A) (p : πpath x y) := (D y / D x) • q y p
  have hf : Hol f := hq.smul (D := fun z => D z / D x) fun y =>
    (hD y).div analyticAt_const hxD
  have hfgr : ∃ C : ℝ, ∀ y p, ‖f y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d := by
    obtain ⟨C, hC⟩ := hgr
    refine ⟨C / ‖D x‖, fun y p => ?_⟩
    dsimp only [f]
    rw [norm_smul, norm_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC y p) (norm_nonneg _)
  obtain ⟨P, hpoly, hPx, hP⟩ := ModerateClaim.extend hg hx hf hfgr
  refine ⟨P, hpoly, ?_, ?_⟩
  · simpa [f, hxD] using hPx
  · intro y hy N B hB
    rw [mul_assoc]
    apply hP y hy N
    intro p
    dsimp only [f]
    rw [map_smul_eq_mul, norm_div]
    exact mul_le_mul_of_nonneg_left (hB p) (by positivity)

omit [ModerateClaim] in

lemma exists_bound_moderate_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, ContinuousAt D (y : ℂ))
    (hne : ∀ y : U A, D y ≠ 0)
    (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : U A, InCore R x → InCore R y →
      R ^ extra A * (‖D y‖ / ‖D x‖) ≤ L := by
  have hd : Continuous (fun y : U A => D y) := continuous_iff_continuousAt.mpr fun y =>
    (hD y).comp continuous_subtype_val.continuousAt
  have hc : Continuous (fun p : U A × U A => R ^ extra A * (‖D p.2‖ / ‖D p.1‖)) :=
    continuous_const.mul ((hd.comp continuous_snd).norm.div (hd.comp continuous_fst).norm
      (fun _ => norm_ne_zero_iff.mpr (hne _)))
  obtain ⟨L, hL⟩ := ((isCompact_core A hR).prod (isCompact_core A hR)).bddAbove_image hc.continuousOn
  exact ⟨max L 1, lt_max_of_lt_right one_pos, fun x y hx hy =>
    (hL ⟨(x,y), ⟨hx,hy⟩, rfl⟩).trans (le_max_left ..)⟩

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_ModerateSpec

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Trace
noncomputable section

open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology

namespace OAI511378H1.Curves.Kernel.Poincare.Model

open Disc

variable {A : Finset ℂ} {R : ℝ} {Ω : Set ℂ} {x : U A} {h : ℕ}
  (m : Model Ω R h x)

private abbrev pt {y : U A} (i : Fiber m.f y) : D := ⟨i.z, i.mem⟩

private def discMap : C(D, U A) where
  toFun z := ⟨m.f z, m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun := m.cov.diff.continuousOn.domRestrict.subtype_mk _

variable {y w v : U A}

private lemma pt_eq (i : Fiber m.f y) : y = m.discMap (m.pt i) := Subtype.ext i.over_eq.symm

private lemma convex_D : Convex ℝ D := convex_ball ..

private def link (i : Fiber m.f y) (j : Fiber m.f w) : πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)

def origin : Fiber m.f x :=
  ⟨0, zero_D, m.cov.base⟩

def path (i : Fiber m.f y) : πpath x y :=
  m.link m.origin i

private lemma link_eq (i : Fiber m.f y) (j : Fiber m.f w) (p : Path (m.pt i) (m.pt j)) :
    m.link i j = .mk ((p.map m.discMap.continuous).cast (m.pt_eq i) (m.pt_eq j)) := by
  rw [link, mk_cast, mk_map]
  exact congrArg (fun q => (q.map m.discMap).cast (m.pt_eq i) (m.pt_eq j))
    (πpath.allEq_of_convex convex_D _ (.mk p))

private lemma link_trans (i : Fiber m.f y) (j : Fiber m.f w) (k : Fiber m.f v) :
    (m.link i j).trans (m.link j k) = m.link i k := by
  rw [link, link, link, ← πpath.cast_trans, ← πpath.map_trans]
  rw [segPath_trans convex_D subset_rfl (m.pt i).prop (m.pt j).prop (m.pt k).prop]

lemma path_origin : m.path m.origin = refl x := by
  have e := m.link_trans m.origin m.origin m.origin
  exact πpath.trans_left_cancel _ (e.trans (trans_refl _).symm)

lemma path_trans {B : Set ℂ} (hc : Convex ℝ B) (sub : B ⊆ Ω)
    (hy : (y : ℂ) ∈ B) (hw : (w : ℂ) ∈ B)
    {s : ℂ → ℂ} (hs : Branch m.f D B s)
    {i : Fiber m.f y} {j : Fiber m.f w} (hi : s y = i.z) (hj : s w = j.z) :
    (m.path i).trans (direct y w) = m.path j := by
  suffices e : m.link i j = direct y w by
    rw [← e]
    exact m.link_trans m.origin i j
  let S (z : B) : D := ⟨s z, hs.maps z.2⟩
  have cs : Continuous S := hs.diff.continuousOn.domRestrict.subtype_mk _
  let p := segPathRep (s := B) ⟨y, hy⟩ ⟨w, hw⟩ (hc.segment_subset hy hw)
  let q : Path (m.pt i) (m.pt j) :=
    (p.map cs).cast (Subtype.ext hi.symm) (Subtype.ext hj.symm)
  rw [m.link_eq i j q]
  refine eq_direct hc (sub.trans m.region.subU) fun b => ?_
  change m.f (s (p b)) ∈ B
  rw [hs.rightInv (p b).2]
  exact (p b).2

lemma short_of_lift (i : Fiber m.f y)
    {g : unitInterval → ℂ} (g0 : g 0 = 0) (g1 : g 1 = i.z)
    (cg : Continuous g) (hg : ∀ t, g t ∈ D)
    {n : ℕ} (hn : 0 < n) {S : ℝ}
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) →
      ∀ a b : U A, m.f (g s) = a → m.f (g t) = b → Edge S a b) :
    Short S n (m.path i) := by
  let p : Path (m.pt m.origin) (m.pt i) :=
    { toFun := fun t => ⟨g t, hg t⟩
      continuous_toFun := cg.subtype_mk _
      source' := Subtype.ext g0
      target' := Subtype.ext g1 }
  rw [path, m.link_eq _ _ p]
  exact short_of_motion hn fun s t d => h s t d _ _ rfl rfl

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

def term (q : πpath x y → M) (i : Fiber m.f y) : M :=
  m.weight i.z • q (m.path i)

def fiberSum (q : πpath x y → M) : M :=
  ∑' i, m.term q i

lemma term_origin (q : πpath x x → M) :
    m.term q m.origin = q (refl x) := by
  rw [term, path_origin]
  simp [origin, m.weight_zero]

lemma term_off_origin (q : πpath x x → M) (i : Fiber m.f x) (hi : i ≠ m.origin) :
    m.term q i = 0 := by
  rw [term, m.weight_diag (fun e => hi (Fiber.ext e)) i.over_eq, zero_smul]

lemma fiberSum_diag (q : πpath x x → M) :
    m.fiberSum q = q (refl x) := by
  rw [fiberSum, tsum_eq_single _ (m.term_off_origin q), m.term_origin]

variable {q : πpath x y → M} {C : ℝ}

private lemma seminorm_sum {N : Seminorm ℂ M} (hC : 0 ≤ C) (s : Finset (Fiber m.f y))
    (hq : ∀ i ∈ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  refine (seminorm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (m.sum_mass_le_total s) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term, map_smul_eq_mul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (norm_nonneg _)

lemma seminorm_fiberSum [FiniteDimensional ℂ M]
    (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (hq : ∀ i, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q) ≤ m.total y * C := by
  by_cases h : Summable (m.term q)
  · exact le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp h.hasSum)
      (.of_forall fun s => m.seminorm_sum hC s (fun i _ => hq i))
  rw [fiberSum, tsum_eq_zero_of_not_summable h, map_zero]
  exact mul_nonneg (m.total_nonneg y) hC

lemma tail [FiniteDimensional ℂ M]
    (hsum : Summable (m.term q)) (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (s : Finset (Fiber m.f y))
    (hq : ∀ i ∉ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q - ∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  classical
  refine le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp
    (hsum.hasSum.sub_const _)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Function.comp_apply, ← Finset.sum_sdiff_eq_sub ht]
  exact m.seminorm_sum hC _ fun i hi => hq i (Finset.mem_sdiff.mp hi).2

def Growth (q : πpath x y → M) (C : ℝ) : Prop :=
  ∀ i, ‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C

omit [NormedSpace ℂ M] in
lemma growth_of_bounded (hC : 0 ≤ C) (hq : ∀ p, ‖q p‖ ≤ C) :
    m.Growth q C :=
  fun i => (hq _).trans (le_mul_of_one_le_left hC
    (Real.one_le_exp (by have := depth_nonneg i.mem; positivity)))

lemma summable_term [CompleteSpace M] (hq : m.Growth q C) :
    Summable (m.term q) := by
  refine ((m.summable_mass y).mul_right C).of_norm_bounded fun i => ?_
  rw [term, norm_smul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)

lemma norm_fiberSum [FiniteDimensional ℂ M] (hC : 0 ≤ C) (hq : m.Growth q C) :
    ‖m.fiberSum q‖ ≤ m.total y * C :=
  m.seminorm_fiberSum (normSeminorm ℂ M) hC hq

open Classical in

def push (q : ∀ y, πpath x y → M) (z : ℂ) : M :=
  if h : z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0

variable {u : ∀ y, πpath x y → M}

lemma push_at (u : ∀ y, πpath x y → M) (v : U A) :
    m.push u v = m.fiberSum (u v) :=
  dif_pos v.prop

lemma push_diag (u : ∀ y, πpath x y → M) :
    m.push u x = u x (refl x) := by
  rw [push_at, fiberSum_diag]

lemma norm_push [FiniteDimensional ℂ M] {z : ℂ}
    (hC : 0 ≤ C) (hq : ∀ hz : z ∈ U A, m.Growth (u ⟨z,hz⟩) C) :
    ‖m.push u z‖ ≤ m.total z * C := by
  unfold push
  split
  · exact m.norm_fiberSum hC (hq _)
  · rw [norm_zero]; exact mul_nonneg (m.total_nonneg _) hC

def Continues (u : ∀ y, πpath x y → M) (V : Set ℂ) : Prop :=
  ∀ (y : U A), (y : ℂ) ∈ V → ∀ p : πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y : ℂ)

variable {V : Set ℂ}

private lemma continuesOn {B : Set ℂ} (hu : Continues u V)
    (hc : Convex ℝ B) (sub : B ⊆ U A) (sub' : B ⊆ V)
    (hy : (y : ℂ) ∈ B) (p : πpath x y) :
    DifferentiableOn ℂ (fun z => u _ (p.trans (direct y (toU A z)))) B := by
  intro z hz
  let w : U A := ⟨z,sub hz⟩
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  refine (hu w (sub' hz) (p.trans (direct y w))).congr ?_
  have seg : segment ℝ (y : ℂ) w ⊆ U A := (hc.segment_subset hy hz).trans sub
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
  rw [trans_assoc, hb]

theorem push_diff [CompleteSpace M] {z : ℂ} (hz : z ∈ Ω)
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, m.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (m.push u) z := by
  obtain ⟨B, hB⟩ := m.locally_bounded_total hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (m.region.open_target.mem_nhds hz) hV) (hB.and hgr))
  have sub : ball z r ⊆ Ω := fun _ hb => (hball hb).1.1
  have subU := sub.trans m.region.subU
  let y : U A := ⟨z,m.region.subU hz⟩
  have hy : (y : ℂ) ∈ ball z r := mem_ball_self hr
  obtain ⟨s, hs, hsi, equiv⟩ := m.cov.branches hr sub
  let g (i : Fiber m.f y) (b : ℂ) :=
    m.weight (s i b) • u _ ((m.path i).trans (direct y (toU A b)))
  have gd (i) : DifferentiableOn ℂ (g i) (ball z r) :=
    (m.weight_diff.comp (hs i).diff (hs i).maps).smul
      (continuesOn hu (convex_ball ..) subU (fun _ hb => (hball hb).1.2) hy (m.path i))
  let F (S : Finset (Fiber m.f y)) (b : ℂ) := ∑ i ∈ S, g i b
  have pt (b : ℂ) (hb : b ∈ ball z r) :
      Tendsto (fun S => F S b) atTop (𝓝 (m.push u b)) ∧
      ∀ S, ‖F S b‖ ≤ B * C := by
    let w : U A := ⟨b,subU hb⟩
    have gr : m.Growth (u w) C := (hball hb).2.2 _
    obtain ⟨e, he⟩ : ∃ e : Fiber m.f y ≃ Fiber m.f w, ∀ i, (e i).z = s i w := equiv w hb
    have eq (i : Fiber m.f y) : g i b = m.term (u w) (e i) := by
      change g i w = _
      rw [term, he, ← m.path_trans (convex_ball ..) sub hy
        (show (w : ℂ) ∈ _ from hb) (hs i) (hsi i) (he i).symm]
      unfold g
      rw [toU_coe]
    constructor
    · change HasSum (fun i => g i b) (m.push u w)
      simp only [eq, push_at]
      exact e.hasSum_iff.mpr (m.summable_term gr).hasSum
    · intro S
      calc
        ‖F S b‖ = ‖∑ j ∈ S.map e.toEmbedding, m.term (u w) j‖ := by simp [F, eq]
        _ ≤ m.total w * C := m.seminorm_sum (N := normSeminorm ℂ M) hC _ (fun _ _ => gr _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hball hb).2.1 hC
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds z hr)
  refine holomorphic_of_bounded (C := B * C) isOpen_ball ?_ (fun b hb => (pt b hb).1)
  exact .of_forall fun S =>
    ⟨DifferentiableOn.fun_sum (fun i _ => gd i), fun b hb => (pt b hb).2 S⟩

variable (M₀ : Model (U (holes A R)) R 4 x)

private lemma moderate_mass {z : ℂ} {δ : ℝ} (hd : Decay A R z δ) :
    M₀.total z ≤ R ^ extra A * (1 + ‖z‖) ^ extra A * δ ^ 2 := by
  have g := M₀.region.geo
  rw [← mul_pow]
  have hz : 1 ≤ 1 + ‖z‖ := by simp
  have hZ : R ≤ R * (1 + ‖z‖) := le_mul_of_one_le_right g.pos.le hz
  have hZ' : ‖z‖ ≤ R * (1 + ‖z‖) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) g.one_le)
  refine (M₀.total_full subset_rfl hZ hZ' hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (g.one_le.trans hZ) (by unfold extra; omega)) (sq_nonneg _)

variable [FiniteDimensional ℂ M]

private lemma moderate_diff {z : ℂ}
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, M₀.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (M₀.push u) z := by
  by_cases hz : z ∈ holes A R
  case neg => exact M₀.push_diff hz hV hu hC hgr
  have vz : M₀.push u z = 0 := by
    have h := M₀.norm_push hC hgr.self_of_nhds
    rw [M₀.total_out (fun hn => hn hz), zero_mul, norm_le_zero_iff] at h
    exact h
  let g (b : ℂ) := R ^ extra A * (1 + ‖b‖) ^ extra A * dist b z * C
  have cg : Continuous g := by unfold g; fun_prop
  have gz : g z = 0 := by simp [g]
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (squeeze_zero_norm' ?_ (gz ▸ cg.continuousWithinAt.tendsto))).differentiableAt
  filter_upwards [hgr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hne
  rw [slope_def_module, vz, sub_zero, norm_smul, norm_inv, ← dist_eq_norm,
    inv_mul_le_iff₀ (dist_pos.mpr hne)]
  refine (M₀.norm_push hC hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (M₀.moderate_mass (.inr ⟨z,hz,rfl⟩)) hC).trans ?_
  unfold g
  exact le_of_eq (by ring)

private lemma moderate_poly {d : ℕ} (hu : Hol u) (hC : 0 ≤ C)
    (hg : ∀ y p, ‖u y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    Poly (d + extra A) (M₀.push u) := by
  have diff : Differentiable ℂ (M₀.push u) := by
    intro z
    refine M₀.moderate_diff univ_mem (fun _ _ => hu)
      (by positivity : 0 ≤ C * (1 + (‖z‖ + 1)) ^ d) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z‖ < ‖z‖ + 1 by simp))] with b hb hb'
    exact M₀.growth_of_bounded (by positivity) fun p => (hg _ p).trans (by gcongr)
  refine Poly.of_growth diff (C := R ^ extra A * C) (fun z => ?_)
  have ub := M₀.moderate_mass (z := z) (.inl rfl)
  refine le_trans (M₀.norm_push (by positivity : 0 ≤ C * (1 + ‖z‖) ^ d)
    (fun _ => M₀.growth_of_bounded (by positivity) (hg _))) ?_
  refine (mul_le_mul_of_nonneg_right ub (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

end OAI511378H1.Curves.Kernel.Poincare.Model

namespace OAI511378H1.Curves.Kernel

open Poincare

theorem ModerateClaim.assemblyStep : ModerateClaim := by
  constructor
  intro A R M _ _ _ x q d hg hx hq hgr
  obtain ⟨C, hC⟩ := hgr
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  refine ⟨m.push q, ?_, m.push_diag q, ?_⟩
  · exact m.moderate_poly hq (le_max_right C 0) (fun y p =>
      (hC y p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  · intro y hy N B hB
    have hB0 : 0 ≤ B := (apply_nonneg N _).trans (hB (direct x y))
    rw [m.push_at]
    refine (m.seminorm_fiberSum N hB0 (fun i => (hB _).trans
      (le_mul_of_one_le_left hB0 (Real.one_le_exp (by have := depth_nonneg i.mem; positivity))))).trans ?_
    refine mul_le_mul_of_nonneg_right ((m.total_core hy).trans ?_) hB0
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg.one_le (by unfold extra; omega)

theorem SeparatorClaim.assemblyStep.{u} : SeparatorClaim.{u} := by
  intro A S T hrefl htrans x s
  classical
  obtain ⟨R, hg, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  
  let q (y) (i : S y) (p : πpath x y) : ℂ := if i = T p s then 1 else 0
  have growth (y i) : m.Growth (q y i) 1 :=
    m.growth_of_bounded zero_le_one fun p => by unfold q; split <;> simp
  refine ⟨fun y i => m.fiberSum (q y i), ?_, ?_, ?_, ?_⟩
  · simp [m.fiberSum_diag, q, hrefl]
  · intro i hi
    simp [m.fiberSum_diag, q, hrefl, hi]
  · intro y i
    
    let u (w) := q w (T (direct y w) i)
    have hu : Model.Continues u (bubble y) := by
      intro w hw p
      refine (analyticAt_const (v := u w p)).congr ?_
      have seg := ((convex_bubble y).segment_subset (self_mem_bubble y) hw).trans
        (bubble_subset y)
      filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
      unfold u q
      rw [← hb, htrans, htrans]
      simp
    have diff : DifferentiableOn ℂ (m.push u) (bubble y) := fun _ hz =>
      (m.moderate_diff ((isOpen_bubble y).mem_nhds hz) hu zero_le_one
        (.of_forall fun _ _ => growth _ _)).differentiableWithinAt
    refine (diff.analyticAt ((isOpen_bubble y).mem_nhds (self_mem_bubble y))).congr ?_
    filter_upwards [eventually_coe_toU y] with b hb
    exact (congrArg (m.push u) hb.symm).trans (m.push_at u _)
  · refine ⟨extra A, R ^ extra A, pow_pos hg.pos _, fun y i => ?_⟩
    refine (m.norm_fiberSum zero_le_one (growth y i)).trans ?_
    simpa using m.moderate_mass (z := y) (.inl rfl)

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Trace

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Cauchy
noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI511378H1.Curves.Kernel.CircleCycle

variable {c : ℂ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E] [CompleteSpace E]

theorem average_closure {ι : Type*} {s : Set (ι → E)} (hs : Convex ℝ s)
    {f : ι → ℂ → E} (hr : 0 ≤ r)
    (hf : ∀ i, ContinuousOn (f i) (sphere c r))
    (hm : ∀ b ∈ sphere c r, (fun i => f i b) ∈ s) :
    (fun i => Real.circleAverage (f i) c r) ∈ closure s := by
  refine mem_closure_iff.mpr fun V ho hV => ?_
  obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp ho _ hV
  let R : (ι → E) →ₗ[ℝ] (I → E) :=
    { toFun := fun a i => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (b : ℂ) := R (fun i => f i b)
  have cg : ContinuousOn g (sphere c r) := continuousOn_pi.mpr fun i => hf i
  have avg := circleAverage_mem_closure (hs.linear_image R) hr cg
    (fun b hb => ⟨_, hm b hb, rfl⟩)
  have op : IsOpen (univ.pi (fun i : I => u i)) :=
    isOpen_set_pi finite_univ (fun i _ => (hu i i.2).1)
  have mem : Real.circleAverage g c r ∈ univ.pi (fun i : I => u i) := by
    intro i _
    change ContinuousLinearMap.proj (R := ℝ) i (Real.circleAverage g c r) ∈ _
    rw [← ContinuousLinearMap.circleAverage_comp_comm _ (cg.circleIntegrable hr)]
    exact (hu i i.2).2
  obtain ⟨_, ha, a, ha', rfl⟩ := mem_closure_iff.mp avg _ op mem
  exact ⟨a, sub (fun i hi => ha ⟨i,hi⟩ trivial), ha'⟩

end

variable [NormedSpace ℂ E] {V : Set ℂ}

theorem average_diff [CompleteSpace E]
    (ho : IsOpen V) (hr : 0 ≤ r) {f : ℂ → ℂ → E}
    (hf : ∀ z ∈ V, ContinuousOn (f z) (sphere c r))
    (hd : ∀ b ∈ sphere c r, DifferentiableOn ℂ (fun z => f z b) V)
    {M : ℝ} (hM : ∀ z ∈ V, ∀ b ∈ sphere c r, ‖f z b‖ ≤ M) :
    DifferentiableOn ℂ (fun z => Real.circleAverage (f z) c r) V := by
  classical
  let g (z : ℂ) := if z ∈ V then f z else fun _ => 0
  have cg (z) : ContinuousOn (g z) (sphere c r) := by
    unfold g; split
    · exact hf z ‹_›
    · exact continuousOn_const
  let G (z : ℂ) := Real.circleAverage (g z) c r
  let s := {u : ℂ → E | DifferentiableOn ℂ u V ∧ ∀ z ∈ V, ‖u z‖ ≤ M}
  have hs : Convex ℝ s := by
    rintro u ⟨du,bu⟩ v ⟨dv,bv⟩ a b ha hb hab
    refine ⟨(du.const_smul a).add (dv.const_smul b), fun z hz => ?_⟩
    exact mem_closedBall_zero_iff.mp (convex_closedBall (0:E) M
      (mem_closedBall_zero_iff.mpr (bu z hz))
      (mem_closedBall_zero_iff.mpr (bv z hz)) ha hb hab)
  have : (𝓝[s] G).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (average_closure hs hr cg (fun b hb => ?_))
    exact ⟨(hd b hb).congr (fun z hz => by simp [g,hz]),
      fun z hz => by simpa [g,hz] using hM z hz b hb⟩
  have diff : DifferentiableOn ℂ G V :=
    Disc.holomorphic_of_bounded ho (L := 𝓝[s] G) (F := id) (C := M) self_mem_nhdsWithin
      (fun z _ => (continuous_apply z).continuousWithinAt)
  exact diff.congr fun z hz => by simp [G,g,hz]

structure Loop where
  c : ℂ
  r : ℝ
  pos : 0 < r

namespace Loop

variable (L : Loop)

def rim : Set ℂ := sphere L.c L.r

def ind (z : ℂ) : ℂ := if dist z L.c < L.r then 1 else 0

def cauchy (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => ((b - L.c) / (b - z)) • f b) L.c L.r

private def regular (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => (b - L.c) • dslope f z b) L.c L.r

variable {f : ℂ → E} {z : ℂ}

private lemma ne (hz : z ∉ L.rim) {b} (hb : b ∈ L.rim) : b ≠ z :=
  fun e => hz (e ▸ hb)

private lemma kernel_cont (hz : z ∉ L.rim) :
    ContinuousOn (fun b => (b - L.c) / (b - z)) L.rim :=
  (continuousOn_id.sub continuousOn_const).div
    (continuousOn_id.sub continuousOn_const)
    (fun _ hb => sub_ne_zero.mpr (L.ne hz hb))

private lemma ind_local (hz : z ∉ L.rim) :
    ∀ᶠ w in 𝓝 z, w ∉ L.rim ∧ L.ind w = L.ind z := by
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr h)] with w hw
    exact ⟨(mem_ball.mp hw).ne, by simp [ind, h, mem_ball.mp hw]⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist
      (continuous_const (y := L.c)))).eventually_mem h] with w hw
    change L.r < dist w L.c at hw
    exact ⟨hw.ne', by simp [ind, h.not_gt, hw.not_gt]⟩

variable [CompleteSpace E]

private lemma avg_kernel (hz : z ∉ L.rim) (a : E) :
    Real.circleAverage (fun b => ((b - L.c) / (b - z)) • a) L.c L.r =
      L.ind z • a := by
  unfold ind
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · rw [if_pos h, one_smul]
    exact DiffContOnCl.circleAverage_smul_div (f := fun _ => a)
      ⟨differentiableOn_const _, continuousOn_const⟩ (by rwa [abs_of_pos L.pos])
  · rw [if_neg h.not_gt, zero_smul]
    rw [DiffContOnCl.circleAverage]
    · simp
    rw [abs_of_pos L.pos]
    apply DifferentiableOn.diffContOnCl
    refine ((differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _)
      (fun b hb => sub_ne_zero.mpr (fun e => ?_))).smul (differentiableOn_const _)
    subst b
    exact h.not_ge (closure_ball_subset_closedBall hb)

private lemma regular_eq (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    L.regular f z = L.cauchy f z - L.ind z • f z := by
  have kc := L.kernel_cont hz
  rw [regular, cauchy, ← L.avg_kernel hz,
    ← Real.circleAverage_fun_sub]
  swap
  · exact (kc.smul hf).circleIntegrable L.pos.le
  swap
  · exact (kc.smul continuousOn_const).circleIntegrable L.pos.le
  apply Real.circleAverage_congr_sphere
  rw [abs_of_pos L.pos]
  intro b hb
  dsimp only
  rw [dslope_of_ne _ (L.ne hz hb), slope_def_module, smul_smul, ← smul_sub, div_eq_mul_inv]

private lemma cauchy_diff (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    DifferentiableAt ℂ (L.cauchy f) z := by
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (isClosed_sphere.isOpen_compl.mem_nhds hz)
  have cont : ContinuousOn (fun p : ℂ × ℂ => ((p.2 - L.c) / (p.2 - p.1)) • f p.2)
      (closedBall z r ×ˢ L.rim) := by
    exact ((continuousOn_snd.sub continuousOn_const).div
      (continuousOn_snd.sub continuousOn_fst)
      (fun _ hp => sub_ne_zero.mpr (L.ne (sub hp.1) hp.2))).smul
      (hf.comp continuousOn_snd fun _ hp => hp.2)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall ..).prod
    (isCompact_sphere ..)).exists_bound_of_continuousOn cont
  unfold cauchy
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le
    (fun w hw => (L.kernel_cont (sub (ball_subset_closedBall hw))).smul hf) ?_
    (fun _ hw _ hb => hM (_,_) ⟨ball_subset_closedBall hw, hb⟩)
  intro b hb
  exact ((differentiableOn_const _).div (differentiableOn_id.const_sub _)
    (fun _ hw => sub_ne_zero.mpr (L.ne (sub (ball_subset_closedBall hw)) hb))).smul
    (differentiableOn_const _)

private lemma regular_diff (ho : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (sub : L.rim ⊆ V) (hz : z ∈ V) :
    DifferentiableAt ℂ (L.regular f) z := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let K := closedBall z r ∪ L.rim
  have hc : IsCompact K := (isCompact_closedBall ..).union (isCompact_sphere ..)
  have hK : K ⊆ V := union_subset hball sub
  have inc : ball z r ⊆ K := subset_union_of_subset_left ball_subset_closedBall _
  have ll : LocallyLipschitzOn K f := by
    intro w hw
    obtain ⟨C,s,hs,h⟩ :=
      (hf.analyticAt (ho.mem_nhds (hK hw))).contDiffAt.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨C,hC⟩ := ll.exists_lipschitzOnWith_of_compact hc
  have d (w) (hw : w ∈ V) : DifferentiableOn ℂ (dslope f w) V :=
    (Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr hf
  unfold regular
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le (fun w hw =>
    (continuousOn_id.sub continuousOn_const).smul
      ((d w (hK (inc hw))).continuousOn.mono sub)) ?_ (M := L.r * C) ?_
  · intro b hb
    apply DifferentiableOn.const_smul
    refine ((d b (sub hb)).mono (inc.trans hK)).congr ?_
    intro w _
    rcases eq_or_ne b w with rfl | hne
    · rfl
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_comm]
  · intro w hw b hb
    rw [norm_smul, ← dist_eq_norm, mem_sphere.mp hb]
    apply mul_le_mul_of_nonneg_left _ L.pos.le
    rcases eq_or_ne b w with rfl | hne
    · rw [dslope_same]
      exact norm_deriv_le_of_lipschitzOn (mem_of_superset (isOpen_ball.mem_nhds hw) inc) hC
    · rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv,
        ← dist_eq_norm, inv_mul_le_iff₀ (dist_pos.mpr hne), ← dist_eq_norm, mul_comm]
      exact hC.dist_le_mul b (.inr hb) w (inc hw)

private lemma tendsto_regular (hf : ContinuousOn f L.rim) :
    Tendsto (L.regular f) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨M,hM⟩ := (isCompact_sphere ..).exists_bound_of_continuousOn hf
  have lim := tendsto_dist_right_cocompact_atTop L.c
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop (a := L.r * M)
      (tendsto_atTop_add_const_right _ (-L.r) lim))
  filter_upwards [lim.eventually (eventually_gt_atTop L.r)] with z hz
  have hn : z ∉ L.rim := hz.ne'
  rw [L.regular_eq hf hn, ind, if_neg hz.not_gt, zero_smul, sub_zero, cauchy,
    ← mem_closedBall_zero_iff, ← isClosed_closedBall.closure_eq]
  refine circleAverage_mem_closure (convex_closedBall ..) L.pos.le
    ((L.kernel_cont hn).smul hf) ?_
  intro b hb
  rw [mem_closedBall_zero_iff, norm_smul, norm_div, ← dist_eq_norm, ← dist_eq_norm,
    mem_sphere.mp hb, div_mul_eq_mul_div]
  have den : dist z L.c + -L.r ≤ dist b z := by
    rw [dist_comm b]
    linarith [dist_triangle z b L.c, mem_sphere.mp hb]
  exact div_le_div₀ (mul_nonneg L.pos.le ((norm_nonneg _).trans (hM _ hb)))
    (mul_le_mul_of_nonneg_left (hM _ hb) L.pos.le) (sub_pos.mpr hz) den

end Loop

variable {ι : Type*} [Fintype ι]

theorem formula [CompleteSpace E] {f : ℂ → E} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ f V)
    (L : ι → Loop) (a : ι → ℂ) (sub : ∀ i, (L i).rim ⊆ V)
    (cycle : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0)
    {w : ℂ} (hw : ∀ i, w ∉ (L i).rim) :
    (∑ i, a i • (L i).cauchy f w) = (∑ i, a i * (L i).ind w) • f w := by
  have cont (i) := hf.continuousOn.mono (sub i)
  let G (z) := ∑ i, a i • (L i).regular f z
  have eq (z) (hz : ∀ i, z ∉ (L i).rim) :
      G z = (∑ i, a i • (L i).cauchy f z) - (∑ i, a i * (L i).ind z) • f z := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(L i).regular_eq (cont i) (hz i), smul_sub, smul_smul]
  have lim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ => ((L i).tendsto_regular (cont i)).const_smul (a i))
  have diff : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ V
    · exact DifferentiableAt.fun_sum fun i _ =>
        ((L i).regular_diff ho hf (sub i) hz).const_smul _
    · have hn (i) : z ∉ (L i).rim := fun hb => hz (sub i hb)
      have d : DifferentiableAt ℂ (fun b => ∑ i, a i • (L i).cauchy f b) z :=
        DifferentiableAt.fun_sum fun i _ => ((L i).cauchy_diff (cont i) (hn i)).const_smul _
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_all.mpr (fun i => (L i).ind_local (hn i))] with b hb
      rw [eq b (fun i => (hb i).1)]
      simp only [fun i => (hb i).2, cycle z hz, zero_smul, sub_zero]
  exact sub_eq_zero.mp ((eq w hw).symm.trans (diff.apply_eq_of_tendsto_cocompact w lim))

variable {κ : Type*} {g : κ → ℂ} {p : κ → Seminorm ℂ E} {d : κ → ℝ} {n : ℕ}

def TestContour (n : ℕ) (g : κ → ℂ) (p : κ → Seminorm ℂ E)
    (d : κ → ℝ) (f : ℂ → E) (L : Loop) : Prop :=
  ∀ b ∈ L.rim, ∃ Q, Poly n Q ∧ Q b = f b ∧
    ∀ y, L.r / dist b (g y) * p y (Q (g y)) ≤ d y

variable [FiniteDimensional ℂ E] {f : ℂ → E}

private lemma loop_approx (L : Loop) (hf : ContinuousOn f L.rim)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, g y ∉ L.rim)
    (extn : TestContour n g p d f L) :
    PolyApprox (n-1) g p d (fun y => L.cauchy f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  change _ ∈ {q | PolyApprox (n-1) g p d q}
  rw [← (PolyApprox.isClosed _ g hp d).closure_eq]
  unfold Loop.cauchy
  refine average_closure (PolyApprox.convex ..) L.pos.le
    (fun y => (L.kernel_cont (hg y)).smul hf) ?_
  intro b hb
  obtain ⟨Q, hQ, hQb, hcost⟩ := extn b hb
  obtain ⟨P, hP, hdiv⟩ := hQ.divide b
  refine ⟨_, hP.const_smul (b - L.c), fun y => ?_⟩
  have ne : b - g y ≠ 0 := sub_ne_zero.mpr (L.ne (hg y) hb)
  have eq :
      ((b - L.c) / (b - g y)) • f b - (b - L.c) • P (g y) =
        ((b - L.c) / (b - g y)) • Q (g y) := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← smul_sub, ← hQb,
      ← neg_sub (Q (g y)) (Q b), ← hdiv, ← neg_smul, neg_sub, smul_smul, div_mul_cancel₀ _ ne]
  rw [eq, map_smul_eq_mul, norm_div, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hb]
  exact hcost y

structure Cycle (V : Set ℂ) (L : ι → Loop) (a : ι → ℂ) : Prop where
  op : IsOpen V
  sub : ∀ i, (L i).rim ⊆ V
  norm : ∀ i, ‖a i‖ = 1
  vanishing : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0

structure Inside (L : ι → Loop) (a : ι → ℂ) (z : ℂ) : Prop where
  off : ∀ i, z ∉ (L i).rim
  ind : ∑ i, a i * (L i).ind z = 1

variable {L : ι → Loop} {a : ι → ℂ}

theorem Cycle.approx (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, Inside L a (g y))
    (extn : ∀ i, TestContour n g p d f (L i)) :
    PolyApprox (n-1) g p (fun y => Fintype.card ι * d y) (fun y => f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  have eq (y) : ∑ i, a i • (L i).cauchy f (g y) = f (g y) := by
    rw [formula hc.op hf L a hc.sub hc.vanishing (hg y).off, (hg y).ind, one_smul]
  have approx (i) := (loop_approx (L i) (hf.continuousOn.mono (hc.sub i)) hp
    (fun y => (hg y).off i) (extn i)).smul (a i)
  simpa [eq, hc.norm] using PolyApprox.sum Finset.univ (fun i _ => approx i)

variable {A : Finset ℂ} {J K : Set (U A)} {N : U A → Seminorm ℂ E} {x : U A}

theorem Cycle.interpolate (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    {m : ℕ} (hm : 0 < m) {B e : ℝ} (he : 0 ≤ e)
    (extn : Extends J N n B)
    (sub : K ⊆ J) (hx : x ∈ K)
    (subJ : V ⊆ (fun z : U A => (z : ℂ)) '' J)
    (enclosed : ∀ y ∈ K, Inside L a y)
    (cost : ∀ i (b : U A), (b : ℂ) ∈ (L i).rim → ∀ y ∈ K,
      (L i).r / dist b y * ((dist y x / dist b x) ^ m * (B * N b (f b))) ≤ e) :
    ∃ P, Poly (m + n - 1) P ∧ P x = f x ∧
      ∀ y ∈ K, N y (f y - P y) ≤ Fintype.card ι * e := by
  classical
  let d (y : K) := if y.val = x then 0 else e
  let g (y : K) := (y.val : ℂ)
  have test (i) : TestContour (m + n) g (fun y => N y) d f (L i) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := subJ (hc.sub i hz)
    obtain ⟨Q,hQ,hQb,hQcost⟩ := extn.poly hb (f b)
    have pow : Poly m (fun z : ℂ => ((z - x) / ((b : ℂ) - x)) ^ m) :=
      (Poly.pow_id m).comp_linear
        ((Poly.id.sub (Poly.const _)).mul_const _)
    refine ⟨_, pow.smul hQ, ?_, ?_⟩
    · have ne := (L i).ne ((enclosed x hx).off i) hz
      rw [hQb, div_self (sub_ne_zero.mpr ne), one_pow, one_smul]
    · rintro ⟨y,hy⟩
      rw [map_smul_eq_mul, norm_pow, norm_div, ← dist_eq_norm, ← dist_eq_norm]
      dsimp only [d,g]
      split
      · subst y; simp [hm.ne']
      refine le_trans ?_ (cost i b hz y hy)
      simp only [Subtype.dist_eq]
      gcongr
      · exact div_nonneg (L i).pos.le dist_nonneg
      · exact hQcost y (sub hy)
  obtain ⟨P, hP, hcost⟩ := hc.approx (g := g) (p := fun y => N y) hf (fun y => extn.sep (sub y.prop))
    (fun y => enclosed y y.prop) test
  refine ⟨P,hP,?_,?_⟩
  · refine (sub_eq_zero.mp (extn.sep (sub hx) _ (le_antisymm ?_ (apply_nonneg ..)))).symm
    simpa [d,g] using hcost ⟨x,hx⟩
  · intro y hy
    exact (hcost ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_left (by unfold d; split <;> simp [he]) (by positivity))

end OAI511378H1.Curves.Kernel.CircleCycle
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Cauchy

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Trim
noncomputable section

open Set Metric
open Real (exp)

namespace OAI511378H1.Curves.Kernel.Trim

open CircleCycle Poincare

structure Plan (A : Finset ℂ) (R X : ℝ) (h : ℕ) (B T : ℝ) : Prop where
  geo : Geometry A R
  X1 : 1 ≤ X
  four : 4 ≤ h
  Bdef : B = R ^ 6
  Tdef : T = B ^ 3 * X

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

namespace Plan

variable (P : Plan A R X h B T)

include P

lemma Xp : 0 < X := one_pos.trans_le P.X1

lemma h1 : (1:ℝ) ≤ h := by exact_mod_cast show 1 ≤ h from (by have := P.four; omega)

lemma hp : (0:ℝ) < h := one_pos.trans_le P.h1

lemma B_big : 100000 * R ^ 2 ≤ B := by
  rw [P.Bdef, show R ^ 6 = R ^ 4 * R ^ 2 by ring]
  gcongr
  exact le_trans (by norm_num : (100000:ℝ) ≤ 100 ^ 4)
    (pow_le_pow_left₀ (by norm_num) P.geo.large 4)

lemma B_lin : 100000 * R ≤ B :=
  le_trans (by gcongr; exact le_self_pow₀ P.geo.one_le (by decide)) P.B_big

lemma B_large : 100000 ≤ B := by linarith [P.B_lin, P.geo.one_le]

lemma B1 : 1 ≤ B := by linarith [P.B_large]

lemma Bp : 0 < B := one_pos.trans_le P.B1

lemma T_sq : 100 * B ^ 2 ≤ T := calc
  _ ≤ B * B ^ 2 := by gcongr; linarith [P.B_large]
  _ ≤ T := by
    rw [P.Tdef, ← pow_succ']
    exact le_mul_of_one_le_right (by have := P.Bp; positivity) P.X1

lemma T_lin : 100 * B ≤ T :=
  le_trans (by gcongr; exact le_self_pow₀ P.B1 (by decide)) P.T_sq

lemma T_X : 100 * X ≤ T := by
  rw [P.Tdef]
  have := P.Xp
  gcongr
  exact le_trans (by linarith [P.B_large]) (le_self_pow₀ P.B1 (by decide))

lemma T1 : 1 ≤ T := by linarith [P.T_X, P.X1]

lemma Tp : 0 < T := one_pos.trans_le P.T1

lemma budget (k : ℕ) (hk : k ≤ 30) : B ^ k ≤ overhead R := by
  rw [P.Bdef, ← pow_mul]
  exact pow_le_pow_right₀ P.geo.one_le (by omega)

lemma budget_lin : 2 * B ≤ overhead R :=
  le_trans (by
    rw [sq]
    have := P.Bp
    gcongr; linarith [P.B_large]) (P.budget 2 (by decide))

lemma budget_T : 2 * T ≤ overhead R * X := by
  rw [P.Tdef, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (P.budget 4 (by decide))) P.Xp.le
  rw [pow_succ' B 3]
  have := P.Bp
  gcongr; linarith [P.B_large]

private lemma outer_large : 100 * R ≤ exp T := by
  linarith [Real.add_one_le_exp T, P.T_lin, P.B_lin, P.geo.one_le]

private lemma inner_small : exp (-T) ≤ (1 / R) / 100 := by
  rw [Real.exp_neg, div_div, mul_comm, ← one_div]
  have := P.geo.pos
  exact one_div_le_one_div_of_le (by positivity) P.outer_large

private lemma inner_one : exp (-T) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.Tp.le)

end Plan

def domain (A : Finset ℂ) (R T : ℝ) : Set ℂ :=
  {z | ‖z‖ < 2 * exp T ∧ ∀ a ∈ holes A R, exp (-T) / 2 < dist z a}

namespace Plan

variable (P : Plan A R X h B T) {z : ℂ}

include P

lemma region : Region A R (domain A R T) where
  geo := P.geo
  open_target := by
    unfold domain
    rw [ofPred_and, ofPred_forall]
    
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  sub z hz ha := (hz.2 z ha).not_ge (by rw [dist_self]; positivity)
  margin := by
    intro y hy z hz
    have hz' : dist (y : ℂ) z < (1/R)/2 := by
      rw [dist_comm]
      refine (mem_ball.mp hz).trans_le ?_
      rw [div_div, sq]
      have := P.geo.pos
      gcongr; linarith [P.geo.large]
    constructor
    · have h := (div_le_one P.geo.pos).mpr P.geo.one_le
      rw [dist_comm, dist_eq_norm] at hz'
      linarith [norm_le_norm_sub_add z (y : ℂ), hy.norm_le, P.outer_large, P.geo.one_le]
    · intro a ha
      linarith [P.inner_small, Real.exp_pos (-T), dist_triangle (y : ℂ) z a, core_sep P.geo hy ha]

private lemma margin (hn : ‖z‖ ≤ exp T)
    (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  intro w hw
  rw [mem_ball] at hw
  constructor
  · rw [dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w z, P.inner_one, Real.add_one_le_exp T, P.Tp]
  · intro a ha
    rw [dist_comm] at hw
    linarith [dist_triangle z w a, hd a ha]

private lemma exp_two : 4 * exp T ≤ exp (2 * T) := by
  rw [two_mul, Real.exp_add]
  gcongr
  linarith [P.outer_large, P.geo.one_le]

lemma domain_dist (hz : z ∈ domain A R T) {a : ℂ} (ha : a ∈ A) :
    exp (-(2*T)) ≤ dist z a ∧ dist z a ≤ exp (2*T) := by
  constructor
  · refine le_trans ?_ (hz.2 a (holes_sub _ _ ha)).le
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr
    linarith [P.exp_two, Real.exp_pos T]
  · exact (dist_le_norm_add_norm ..).trans (by
      linarith [hz.1, P.outer_large, P.exp_two, P.geo.norm_le ha, P.geo.one_le])

lemma test_in {y : U A} (hy : (y : ℂ) ∈ domain A R T) :
    InCore (testRadius R X) y where
  norm_le := le_trans (by linarith [P.exp_two, hy.1, Real.exp_pos T])
    (Real.exp_le_exp.mpr P.budget_T)
  le_dist ha := by
    rw [testRadius, one_div, ← Real.exp_neg]
    exact (Real.exp_le_exp.mpr (neg_le_neg P.budget_T)).trans (P.domain_dist hy ha).1

lemma core_sub :
    core A R ⊆ core A (testRadius R X) :=
  core_mono P.geo.pos (testRadius_ge P.geo.one_le P.X1)

end Plan

private abbrev Circles (A : Finset ℂ) (R : ℝ) := Option (holes A R)

private def curve (T : ℝ) : Circles A R → Loop
  | none => ⟨0, exp T, Real.exp_pos _⟩
  | some a => ⟨a, exp (-T), Real.exp_pos _⟩

private def sign : Circles A R → ℂ
  | none => 1
  | some _ => -1

namespace Plan

variable (P : Plan A R X h B T) {z : ℂ} {a : ℂ}

include P

private lemma near_hole_norm (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ ≤ 3 * R := by
  rw [dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z a, P.inner_one, holes_norm P.geo ha, P.geo.one_le]

private lemma near_hole_inside (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ < exp T := by
  linarith [P.near_hole_norm ha hz, P.outer_large, P.geo.one_le]

private lemma near_hole_unique (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T))
    {b : ℂ} (hb : b ∈ holes A R) (hne : b ≠ a) : exp (-T) < dist z b := by
  have sep := holes_sep P.geo hb ha hne
  rw [show (4:ℝ)/R = 4 * (1/R) by ring] at sep
  linarith [P.inner_small, dist_triangle b z a, dist_comm b z, Real.exp_pos (-T)]

private lemma curve_margin (i : Circles A R) (hz : z ∈ (curve T i).rim) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  cases i with
  | none =>
    have eq : ‖z‖ = exp T := mem_sphere_zero_iff_norm.mp hz
    exact P.margin eq.le (fun a ha => le_of_not_gt
      (fun bad => (P.near_hole_inside ha bad.le).ne eq))
  | some a =>
    have eq : dist z a = exp (-T) := hz
    refine P.margin (P.near_hole_inside a.prop eq.le).le (fun b hb => ?_)
    rcases eq_or_ne b a.val with rfl | hne
    · exact eq.ge
    exact (P.near_hole_unique a.prop eq.le hb hne).le

omit P in
private lemma index_far (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ∑ i : Circles A R, sign i * (curve T i).ind z = if ‖z‖ < exp T then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_zero]
  · simp [curve, sign, Loop.ind]
  · intro a _
    simp [curve, Loop.ind, (hd a a.prop).not_gt]

private lemma cycle : Cycle (domain A R T) (curve T : Circles A R → _) sign where
  op := P.region.open_target
  sub i _ hz := P.curve_margin i hz (mem_ball_self (by positivity))
  norm i := by cases i <;> simp [sign]
  vanishing z hz := by
    by_cases hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a
    · rw [index_far hd, if_neg]
      intro bad
      exact hz (P.margin bad.le hd (mem_ball_self (by positivity)))
    push Not at hd
    obtain ⟨a, ha, bad⟩ := hd
    rw [Fintype.sum_option, Finset.sum_eq_single_of_mem (⟨a,ha⟩ : holes A R) (Finset.mem_univ _)]
    · simp [curve, sign, Loop.ind, bad, P.near_hole_inside ha bad.le]
    · intro b _ hne
      have hb := P.near_hole_unique ha bad.le b.prop (fun e => hne (Subtype.ext e))
      simp [curve, Loop.ind, hb.not_gt]

private lemma inside (y : U A) (hy : InCore R y) :
    Inside (curve T : Circles A R → _) sign y := by
  have lt : ‖(y : ℂ)‖ < exp T := by linarith [hy.norm_le, P.outer_large, P.geo.one_le]
  have hd (a) (ha : a ∈ holes A R) : exp (-T) < dist (y : ℂ) a := by
    linarith [P.inner_small, core_sep P.geo hy ha, Real.exp_pos (-T)]
  constructor
  · rintro (_|a) hbad
    · exact lt.ne (mem_sphere_zero_iff_norm.mp hbad)
    · exact (hd a a.prop).ne' hbad
  · rw [index_far (fun a ha => (hd a ha).le), if_pos lt]

private lemma circles_card : (Fintype.card (Circles A R) : ℝ) ≤ exp (T * h) := by
  rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (Real.exp_le_exp.mpr (le_mul_of_one_le_right P.Tp.le P.h1))
  have : ((holes A R).card : ℝ) ≤ A.card + 2 := by exact_mod_cast holes_card A R
  linarith [P.outer_large, P.geo.card_le, P.geo.one_le]

lemma core_cost :
    (R ^ (110 * (A.card + 2))) ^ h ≤ exp (B * h) := by
  have Rp := P.geo.pos
  rw [mul_comm B, Real.exp_nat_mul]
  gcongr
  calc
    _ ≤ exp R ^ (110 * (A.card + 2)) := by gcongr; linarith [Real.add_one_le_exp R]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have : (A.card : ℝ) + 2 ≤ 2 * R := by linarith [P.geo.card_le, P.geo.large]
      linarith [mul_le_mul_of_nonneg_right this Rp.le, P.B_big, sq_nonneg R]

variable {x : U A} (D : Model (domain A R T) R h x)

lemma core_total {y : U A} (hy : InCore R y) : D.total y ≤ exp (B * h) :=
  (D.total_core hy).trans P.core_cost

private lemma curve_total (i : Circles A R) (hz : z ∈ (curve T i).rim)
    {u d C : ℝ} (hu : 0 ≤ u) (hR : R ≤ exp u) (hzu : ‖z‖ ≤ exp u)
    (hd : Decay A R z (exp d))
    (hc : 200 * R * u + 20 * d + 2 * T ≤ C) :
    D.total z ≤ exp (C * h) := by
  have r : exp (-(2*T)) ≤ exp (-T) / 2 := by
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr; linarith [P.exp_two, Real.exp_pos T]
  refine (D.total_bound (Real.exp_pos _)
    ((ball_subset_ball r).trans (P.curve_margin i hz)) hR hzu hd).trans ?_
  rw [mul_comm C, Real.exp_nat_mul, ← Real.exp_nat_mul u, ← Real.exp_nat_mul d,
    ← Real.exp_add, ← Real.exp_sub, sub_neg_eq_add]
  push_cast
  gcongr
  refine le_trans ?_ hc
  gcongr ?_ * _ + _ + _
  linarith [P.geo.card_le, P.geo.large]

private lemma outer_total
    (hz : z ∈ (curve T (none : Circles A R)).rim) :
    D.total z ≤ exp (B / 10 * T * h) := by
  refine P.curve_total D _ hz P.Tp.le (by linarith [P.outer_large, P.geo.pos])
    (mem_sphere_zero_iff_norm.mp hz).le (.inl Real.exp_zero) ?_
  have : 200 * R + 2 ≤ B / 10 := by linarith [P.B_lin, P.geo.one_le]
  linarith [mul_le_mul_of_nonneg_right this P.Tp.le]

private lemma inner_total (a : holes A R) (hz : z ∈ (curve T (some a)).rim) :
    D.total z ≤ exp (-16 * T * h) := by
  have dz : dist z a = exp (-T) := hz
  have hR : 3 * R ≤ exp (3 * R) := by linarith [Real.add_one_le_exp (3*R)]
  refine P.curve_total D _ hz (by linarith [P.geo.pos]) (by linarith [P.geo.pos])
    ((P.near_hole_norm a.prop dz.le).trans hR) (.inr ⟨a,a.prop,dz.symm⟩) ?_
  linarith [P.T_lin, P.B_big, sq_nonneg R]

variable {b y : U A}

private lemma outer_sep (hb : (b : ℂ) ∈ (curve T (none : Circles A R)).rim)
    (hy : InCore R y) :
    exp T / 2 ≤ dist b y := by
  have hn : ‖(b : ℂ)‖ = exp T := mem_sphere_zero_iff_norm.mp hb
  rw [Subtype.dist_eq, dist_eq_norm]
  linarith [norm_le_norm_sub_add (b : ℂ) y, hy.norm_le, P.outer_large, P.geo.pos]

private lemma inner_sep (a : holes A R) (hb : (b : ℂ) ∈ (curve T (some a)).rim)
    (hy : InCore R y) :
    (1 / R) / 2 ≤ dist b y := by
  have hd : dist (b : ℂ) a = exp (-T) := hb
  rw [dist_comm, Subtype.dist_eq]
  linarith [dist_triangle (y : ℂ) b a, core_sep P.geo hy a.prop,
    P.inner_small, Real.exp_pos (-T)]

private lemma radius_cost (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (curve T i).r / dist b y ≤ exp (T * h) := by
  have lo : (curve T i).r / 2 ≤ dist b y := by
    cases i with
    | none => exact P.outer_sep hb hy
    | some a =>
      change exp (-T)/2 ≤ _
      linarith [P.inner_sep a hb hy, P.inner_small, Real.exp_pos (-T)]
  refine le_trans (b := 2) ?_ ?_
  · rw [div_le_iff₀ (lt_of_lt_of_le (half_pos (curve T i).pos) lo)]; linarith
  · linarith [one_le_mul_of_one_le_of_one_le P.T1 P.h1, Real.add_one_le_exp (T * h)]

private lemma ratio_cost {m : ℕ}
    (ml : B * h ≤ m) (mu : (m:ℝ) ≤ 2 * B * h)
    (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (dist y x / dist b x) ^ m * D.total b ≤ exp (-8 * T * h) := by
  have dy : dist y x ≤ 2 * R := by
    rw [Subtype.dist_eq, two_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add hy.norm_le D.core_x.norm_le)
  cases i with
  | none =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp (-(T/2)) := calc
      _ ≤ (2 * R) / (exp T / 2) := by gcongr; exact P.outer_sep hb D.core_x
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), ← mul_div_assoc, ← Real.exp_add]
        linarith [Real.add_one_le_exp (-(T/2) + T), P.T_lin, P.B_lin, P.geo.pos]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.outer_total D hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have b20 : 20 ≤ B := by linarith [P.B_large]
    linarith [mul_le_mul_of_nonneg_right ml P.Tp.le,
      mul_le_mul_of_nonneg_right b20 (mul_nonneg P.Tp.le P.hp.le)]
  | some a =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp B := calc
      _ ≤ (2 * R) / ((1/R) / 2) := by gcongr; exact P.inner_sep a hb D.core_x
      _ = 4 * R ^ 2 := by field_simp; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp B, P.B_big, sq_nonneg R]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.inner_total D a hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right mu P.Bp.le,
      mul_le_mul_of_nonneg_right P.T_sq P.hp.le, mul_nonneg P.Tp.le P.hp.le]

theorem polynomialize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {N : U A → Seminorm ℂ E}
    (extn : Extends (core A (testRadius R X)) N h (exp (X * h)))
    {F : ℂ → E} (hf : DifferentiableOn ℂ F (domain A R T))
    (bound : ∀ y, N y (F y) ≤ D.total y * exp (2 * X * h)) :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = F x ∧
      ∀ y, InCore R y → N y (F y - Q y) ≤ exp (-3 * T * h) := by
  let m := ⌈B * h⌉₊
  have ml : B * h ≤ m := Nat.le_ceil _
  have one := one_le_mul_of_one_le_of_one_le P.B1 P.h1
  have mu : (m:ℝ) ≤ B * h + 1 := Nat.ceil_lt_add_one (zero_le_one.trans one) |>.le
  have mp : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le one_pos (one.trans ml))
  obtain ⟨Q,hQ,hQx,error⟩ := P.cycle.interpolate hf mp (Real.exp_pos (-4 * T * h)).le
    extn P.core_sub D.core_x
    (fun z hz => ⟨⟨z,P.region.subU hz⟩, P.test_in hz, rfl⟩) P.inside (by
      intro i b hb y hy
      let q := (dist y x / dist b x) ^ m
      have qp : 0 ≤ q := by unfold q; positivity
      have rc := P.radius_cost i hb hy
      have pos := apply_nonneg (N b) (F b)
      calc
        _ ≤ exp (T * h) * (q * (exp (X*h) * (D.total b * exp (2 * X * h)))) := by
          gcongr
          exact bound b
        _ = exp (T * h) * exp (X*h) * exp (2 * X * h) * (q * D.total b) := by ring
        _ ≤ exp (T * h) * exp (X*h) * exp (2 * X * h) * exp (-8 * T * h) := by
          gcongr; exact P.ratio_cost D ml (by linarith) i hb hy
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have : X ≤ T := by linarith [P.T_X, P.Xp]
          linarith [mul_le_mul_of_nonneg_right this P.hp.le])
  · refine ⟨Q, hQ.mono ?_, hQx, fun y hy => (error y hy).trans ?_⟩
    · refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le,
        le_mul_of_one_le_left P.hp.le P.B1]
    · refine (mul_le_mul_of_nonneg_right P.circles_card (by positivity)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]; exact le_of_eq (by ring)

end Plan

end OAI511378H1.Curves.Kernel.Trim
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Trim

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Packet
noncomputable section

open Set Metric Filter
open Real (exp)

namespace OAI511378H1.Curves.Kernel

namespace Trim

open Disc Poincare

variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}

private lemma motion_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hT : 1 ≤ T)
    (bound : ∀ z ∈ D, exp (-(2*T)) ≤ ‖f z‖ ∧ ‖f z‖ ≤ exp (2*T))
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) :
    dist (f z) (f w) ≤ ‖f z‖ / 2 := by
  have fn (u) (hu : u ∈ D) : f u ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (bound u hu).1)
  obtain ⟨g, gd, ge, -⟩ := exists_log one_pos hf fn
  let r := 1 - ‖z‖
  have rp : 0 < r := sub_pos.mpr (mem_D.mp hz)
  rw [dist_comm, dist_eq_norm] at near
  have near' : 100 * ‖w - z‖ ≤ r := by
    refine le_trans ?_ near
    gcongr; linarith
  have map : MapsTo (fun v => v + z) (ball 0 r) D := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    exact mem_D.mpr ((norm_add_le v z).trans_lt (lt_sub_iff_add_lt.mp hv))
  have diff : DifferentiableOn ℂ (fun v => g (v + z) - g z) (ball 0 r) :=
    (gd.comp (differentiableOn_id.add_const _) map).sub_const _
  have re (u) (hu : u ∈ D) : -(2*T) ≤ (g u).re ∧ (g u).re ≤ 2*T := by
    simpa [← ge u hu, Complex.norm_exp, Real.exp_le_exp] using bound u hu
  have re' (v) (hv : v ∈ ball 0 r) : (g (v + z) - g z).re ≤ 4*T := by
    rw [Complex.sub_re]
    linarith [(re _ (map hv)).2, (re _ hz).1]
  have lt : ‖w - z‖ < r := by linarith
  have h := Complex.borelCaratheodory_zero (by linarith : 0 < 4*T) diff re' rp
    (mem_ball_zero_iff.mpr lt) (by simp)
  rw [sub_add_cancel] at h
  have le : ‖g w - g z‖ ≤ 1/4 := by
    refine h.trans ((div_le_iff₀ (sub_pos.mpr lt)).mpr ?_)
    change 100 * T * _ ≤ r at near
    linarith
  have expLe := Complex.norm_exp_sub_one_le (x := g w - g z) (by linarith)
  rw [Complex.exp_sub, ge w hw, ge z hz, div_sub_one (fn z hz), norm_div] at expLe
  rw [dist_comm, dist_eq_norm, div_eq_mul_one_div ‖f z‖, ← div_le_iff₀' (norm_pos_iff.mpr (fn z hz))]
  linarith

private lemma radial (hT : 1 ≤ T) {z : ℂ} (hz : z ∈ D) :
    ∃ g : unitInterval → ℂ, g 0 = 0 ∧ g 1 = z ∧ Continuous g ∧
      (∀ t, g t ∈ D) ∧
      ∀ s t : unitInterval, 200 * T * (depth z * dist s t) ≤ 1 →
        100 * T * dist (g s) (g t) ≤ 1 - ‖g s‖ := by
  obtain ⟨u,un,uz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z‖ • u = z := by
    by_cases e : z = 0
    · exact ⟨1, norm_one, by simp [e]⟩
    have h := norm_pos_iff.mpr e
    refine ⟨‖z‖⁻¹ • z, ?_, smul_inv_smul₀ h.ne' z⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_cancel₀ h.ne']
  have dn := depth_nonneg hz
  let e (t : unitInterval) := exp (-(depth z * t))
  let g (t) := (1 - e t) • u
  have ng (t) : ‖g t‖ = 1 - e t := by
    have : e t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg dn (unitInterval.nonneg t)))
    rw [norm_smul, un, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr this)]
  refine ⟨g, by simp [g,e], by
      change (1 - exp (-(depth z * 1))) • u = z
      rw [mul_one, exp_depth hz, sub_sub_cancel, uz], by unfold g e; fun_prop,
    fun t => mem_D.mpr (by rw [ng]; exact sub_lt_self _ (Real.exp_pos _)), ?_⟩
  intro s t h
  let d := depth z * ((s:ℝ) - t)
  have ed : |d| = depth z * dist s t := by
    unfold d
    rw [abs_mul, abs_of_nonneg dn]
    rfl
  rw [← ed] at h
  have h1 : |d| ≤ 1 := le_trans
    (le_mul_of_one_le_left (abs_nonneg d) (by linarith : 1 ≤ 200 * T)) h
  have et : e t = exp d * e s := by unfold e d; rw [← Real.exp_add]; congr 1; ring
  rw [ng, sub_sub_cancel, dist_eq_norm]
  unfold g
  rw [← sub_smul, sub_sub_sub_cancel_left, et, ← sub_one_mul, norm_smul, un, mul_one,
    norm_mul, Real.norm_of_nonneg (show 0 ≤ e s from Real.exp_nonneg _), ← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h1) (by linarith))
    (by linarith)

namespace Plan

variable (P : Plan A R X h B T) {x y : U A} (m : Model (domain A R T) R h x)

include P

private lemma motion {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) {a} (ha : a ∈ A) :
    dist (m.f z) (m.f w) ≤ dist (m.f z) a / 2 := by
  rw [← dist_sub_right _ _ a, dist_eq_norm (m.f z) a]
  exact motion_bound (m.cov.diff.sub_const a) P.T1
    (fun _ hu => by simpa only [dist_eq_norm] using P.domain_dist (m.cov.maps hu) ha) hz hw near

private lemma length (i : Fiber m.f y) :
    ∃ n, Short (testRadius R X) n (m.path i) ∧
      (n : ℝ) + 2 ≤ B * T * (1 + depth i.z) := by
  have tp := P.Tp
  have dn := depth_nonneg i.mem
  let s := T * (1 + depth i.z)
  have s1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le P.T1 (by linarith)
  let n := ⌈200 * s⌉₊
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  obtain ⟨g,g0,g1,gc,gd,near⟩ := radial P.T1 i.mem
  refine ⟨n,m.short_of_lift i g0 g1 gc gd (Nat.cast_pos.mp np) ?_, ?_⟩
  · intro u v huv a b ha hb
    have h : 200 * T * (depth i.z * dist u v) ≤ 1 := by
      rw [← mul_assoc]
      calc
        _ ≤ (n : ℝ) * (1 / n) := by
          gcongr
          exact le_trans (by unfold s; linarith) (Nat.le_ceil _)
        _ = _ := by field_simp
    refine ⟨P.test_in (ha ▸ m.cov.maps (gd u)), P.test_in (hb ▸ m.cov.maps (gd v)), ?_, ?_⟩
    · rw [Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd u) (gd v) (near u v h)
    · rw [dist_comm a, Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd v) (gd u) (near v u (by rwa [dist_comm]))
  · have h : (n:ℝ) < 200 * s + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [mul_assoc]
    change _ ≤ B * s
    linarith [mul_le_mul_of_nonneg_right P.B_large (zero_le_one.trans s1)]

private lemma short [CarrierClaim] (i : Fiber m.f y) (hy : InCore R y)
    (hi : depth i.z ≤ 40 * T) :
    Short R ⌈overhead R * X ^ 2⌉₊ (m.path i) := by
  have bp := P.Bp
  have tp := P.Tp
  have cut : 1 + depth i.z ≤ B * T := by
    linarith [P.T1, mul_le_mul_of_nonneg_right P.B_large tp.le]
  have ceil : (⌈R ^ 30⌉₊ : ℝ) ≤ B ^ 6 := by
    rw [show R ^ 30 = B ^ 5 by rw [P.Bdef, ← pow_mul]]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [pow_succ' B 5]
    linarith [mul_le_mul_of_nonneg_right P.B_large (pow_nonneg bp.le 5),
      one_le_pow₀ (n := 5) P.B1]
  obtain ⟨n,hs,hn⟩ := P.length m i
  refine (hs.shrink P.geo m.core_x hy).mono_length
    (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _)))
  push_cast
  calc
    _ ≤ B * T * (B * T) * B^6 := by
      gcongr
      exact hn.trans (by gcongr)
    _ = B ^ 14 * X ^ 2 := by rw [P.Tdef]; ring
    _ ≤ _ := by gcongr; exact P.budget _ (by decide)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ∀ y, πpath x y → E} {N : U A → Seminorm ℂ E}
    (test : Test R X h N q)

include test

private lemma cost (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 4 + 2 * X * h) := by
  obtain ⟨n,hs,hn⟩ := P.length m i
  have b : 4 * (B * T) ≤ overhead R * X := calc
    _ ≤ B * (B * T) := by
      have := P.Bp; have := P.Tp
      gcongr; linarith [P.B_large]
    _ = B ^ 5 * X := by rw [P.Tdef]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.budget _ (by decide)) P.Xp.le
  have d1 : 0 ≤ 1 + depth i.z := by have := depth_nonneg i.mem; positivity
  have le : (n : ℝ) ≤ (1 + depth i.z) / 4 * (overhead R * X) := by
    linarith [mul_le_mul_of_nonneg_right b d1]
  have fee : (n : ℝ) * h / (overhead R * X) ≤ (1 + depth i.z) / 4 * h := by
    rw [div_le_iff₀ (mul_pos (overhead_pos P.geo.pos) P.Xp), mul_right_comm _ (h : ℝ)]
    gcongr
  refine (test.growth hs).trans (Real.exp_le_exp.mpr ?_)
  linarith [le_mul_of_one_le_left P.hp.le P.X1]

private lemma cost' (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (2 * X * h) := by
  rw [← Real.exp_add]
  exact (P.cost m test i).trans (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg (depth_nonneg i.mem) P.hp.le]))

variable [FiniteDimensional ℂ E]

private lemma growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, m.Growth (q y) C := by
  obtain ⟨D,hD,u⟩ := test.extn.uniform (isCompact_core A (testRadius_pos ..))
  refine ⟨D * exp (2 * X * h), by positivity, fun y i => ?_⟩
  rw [mul_left_comm _ D]
  exact (u y (P.test_in (i.over_eq ▸ m.cov.maps i.mem)) _).trans
    (mul_le_mul_of_nonneg_left (P.cost' m test i) hD.le)

private lemma push_diff :
    DifferentiableOn ℂ (m.push q) (domain A R T) := by
  obtain ⟨C,hC,u⟩ := P.growth m test
  exact fun _ hz =>
    (m.push_diff hz univ_mem (fun _ _ => test.analytic) hC
      (.of_forall fun _ _ => u _)).differentiableWithinAt

private lemma push_bound (y : U A) :
    N y (m.push q y) ≤ m.total y * exp (2 * X * h) := by
  rw [m.push_at]
  exact m.seminorm_fiberSum (N y) (by positivity) (P.cost' m test)

private lemma tail (hy : InCore R y) :
    N y (m.push q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-3 * T * h) := by
  obtain ⟨C,-,u⟩ := P.growth m test
  have sum := m.summable_term (u y)
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  have tb : B ≤ T := by linarith [P.T_lin, P.Bp]
  have small (i) (hi : i ∉ m.cut y (40*T)) :
      N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (-4 * T * h) := by
    have dep := le_of_not_ge (mt (m.mem_cut).mpr hi)
    rw [← Real.exp_add]
    exact (P.cost m test i).trans (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right dep P.hp.le,
        mul_le_mul_of_nonneg_right tx P.hp.le, mul_nonneg P.Tp.le P.hp.le]))
  rw [m.push_at]
  refine (m.tail sum (N y) (by positivity) _ small).trans ?_
  refine (mul_le_mul_of_nonneg_right (P.core_total m hy) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right tb P.hp.le]

private lemma localize :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (Q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-X * h) := by
  obtain ⟨Q,hQ,hQx,herr⟩ := P.polynomialize m test.extn
    (P.push_diff m test) (P.push_bound m test)
  refine ⟨Q,hQ,hQx.trans (m.push_diag q), fun y hy => ?_⟩
  rw [← sub_add_sub_cancel (Q y) (m.push q y)]
  refine (map_add_le_add ..).trans ?_
  rw [← neg_sub (m.push q y) (Q y), map_neg_eq_map]
  refine (add_le_add (herr y hy) (P.tail m test hy)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by
    linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  linarith [mul_le_mul_of_nonneg_right tx P.hp.le, one_le_mul_of_one_le_of_one_le P.T1 P.h1]

end

end Plan

variable {x y : U A} (m : Model (domain A R T) R h x)

private def groupWeights (s : Finset (Fiber m.f y)) : πpath x y →₀ ℂ :=
  ∑ i ∈ s, Finsupp.single (m.path i) (m.weight i.z)

private lemma group_norm (s : Finset (Fiber m.f y)) (u : Finset (πpath x y)) :
    ∑ p ∈ u, ‖groupWeights m s p‖ ≤ ∑ i ∈ s, ‖m.weight i.z‖ := by
  classical
  unfold groupWeights
  simp only [Finsupp.finsetSum_apply]
  refine (Finset.sum_le_sum (fun p _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Finsupp.single_apply, apply_ite (‖·‖), norm_zero, Finset.sum_ite_eq]
  split <;> simp

private def raw (y : U A) := groupWeights m (m.cut y (40*T))

private lemma raw_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : πpath x y → E) :
    ∑ p ∈ (raw m y).support, raw m y p • q p =
      ∑ i ∈ m.cut y (40*T), m.term q i := by
  change Finsupp.linearCombination ℂ q (raw m y) = _
  rw [raw, groupWeights, map_sum]
  simp [Model.term]

namespace Plan

variable (P : Plan A R X h B T)

include P

private lemma raw_short [CarrierClaim] (hy : InCore R y)
    {p} (hp : p ∈ (raw m y).support) :
    Short R ⌈overhead R * X ^ 2⌉₊ p := by
  classical
  rw [Finsupp.mem_support_iff, raw, groupWeights, Finsupp.finsetSum_apply] at hp
  obtain ⟨i,hi,hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Finsupp.single_apply] at hpi
  split at hpi
  · subst p
    exact P.short m i hy (m.mem_cut.mp hi)
  · exact absurd rfl hpi

private lemma raw_mass (hy : InCore R y) (s : Finset (πpath x y)) :
    ∑ p ∈ s, ‖raw m y p‖ ≤ exp (overhead R * h) := by
  refine (group_norm m _ _).trans ((Finset.sum_le_sum
    (fun i _ => m.norm_weight_le i.mem)).trans ((m.sum_mass_le_total _).trans
    ((P.core_total m hy).trans ?_)))
  gcongr; linarith [P.budget_lin, P.B1]

private lemma raw_diag : raw m x = Finsupp.single (.refl x) 1 := by
  rw [raw, groupWeights,
    Finset.sum_eq_single_of_mem m.origin (m.mem_cut.mpr (by simp [Model.origin, P.Tp.le]))]
  · rw [m.path_origin]
    simp [Model.origin, m.weight_zero]
  · intro i _ hi
    rw [m.weight_diag (fun e => hi (Fiber.ext e)) i.over_eq]
    simp

private lemma tiny : (1 / 10 : ℝ)^h * 2 ≤ exp (-(h : ℝ)) := by
  have small : (2:ℝ) * (1 / 10) ≤ exp (-1) := by
    have h := Real.add_one_le_exp (-1/2)
    rw [show (-1:ℝ) = -1/2 + -1/2 by norm_num, Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (Real.exp_nonneg _))
  rw [show -(h : ℝ) = h * (-1 : ℝ) by ring, Real.exp_nat_mul, mul_comm]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) small h)
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (by have := P.four; omega)

private lemma raw_near (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    exp (-overhead R * h) ≤ ‖raw m y (direct x y)‖ ∧
      ∀ u : Finset (πpath x y), direct x y ∉ u →
        ∑ p ∈ u, ‖raw m y p‖ ≤ exp (-(h : ℝ)) * ‖raw m y (direct x y)‖ := by
  classical
  obtain ⟨yball,s,i,hs,sx,sy,di,lo,off⟩ := m.dominant hy hxy
  have dir : m.path i = direct x y := by
    have := P.geo.pos
    have eq := m.path_trans (convex_ball ..) (m.region.margin m.core_x)
      (mem_ball_self (by positivity)) yball hs (i := m.origin) sx sy
    rwa [m.path_origin, Path.Homotopic.Quotient.refl_trans, eq_comm] at eq
  let a := m.weight i.z
  let S := (m.cut y (40*T)).erase i
  let w := groupWeights m S
  have eq : raw m y = Finsupp.single (direct x y) a + w := by
    have mem := m.mem_cut.mpr (di.trans (by linarith [P.T1] : (1:ℝ) ≤ 40*T))
    rw [raw, groupWeights, ← Finset.add_sum_erase _ _ mem, dir]
    rfl
  have cost (u : Finset (πpath x y)) :
      ∑ p ∈ u, ‖w p‖ ≤ (1 / 10 : ℝ)^h * ‖a‖ :=
    (group_norm m S u).trans (off S (Finset.notMem_erase _ _))
  have hdir : ‖a‖ ≤ 2 * ‖raw m y (direct x y)‖ := by
    have at_dir := cost {direct x y}
    rw [Finset.sum_singleton] at at_dir
    have small : (1 / 10 : ℝ)^h * 2 ≤ 1 :=
      P.tiny.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.hp.le))
    have n := norm_sub_le (raw m y (direct x y)) (w (direct x y))
    have val : raw m y (direct x y) - w (direct x y) = a := by simp [eq]
    rw [val] at n
    linarith [mul_le_mul_of_nonneg_right small (norm_nonneg a)]
  constructor
  · rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ ‖a‖ * (R ^ (110 * (A.card + 2))) ^ h := lo
      _ ≤ (2 * ‖raw m y (direct x y)‖) * exp (B*h) :=
        mul_le_mul_of_nonneg hdir P.core_cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_comm 2, mul_assoc]
        gcongr
        have : 2 ≤ exp (B*h) := by
          linarith [Real.add_one_le_exp (B*h), one_le_mul_of_one_le_of_one_le P.B1 P.h1]
        refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le]
  · intro u hu
    calc
      _ = ∑ p ∈ u, ‖w p‖ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ne : direct x y ≠ p := by rintro rfl; exact hu hp
        simp [eq, ne]
      _ ≤ (1 / 10 : ℝ)^h * (2 * ‖raw m y (direct x y)‖) :=
        (cost u).trans (mul_le_mul_of_nonneg_left hdir (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right P.tiny (norm_nonneg _)

private theorem packet [CarrierClaim] : Nonempty (Packet A R X h) := by
  classical
  let m (x : U A) (hx : InCore R x) :=
    Classical.choice (exists_model P.region P.four hx)
  let w (x y : U A) :=
    if h : InCore R x ∧ InCore R y then raw (m x h.1) y else 0
  have val (x y : U A) (hx : InCore R x) (hy : InCore R y) :
      w x y = raw (m x hx) y := dif_pos ⟨hx,hy⟩
  exact ⟨{
    w := w
    short := by
      intro x y p hp
      unfold w at hp
      split at hp
      · rename_i hxy
        exact P.raw_short (m x hxy.1) hxy.2 hp
      · simp at hp
    diag := fun {x} hx => (val x x hx hx).trans (P.raw_diag (m x hx))
    mass := by
      intro x y
      unfold w
      split
      · rename_i hxy
        exact P.raw_mass (m x hxy.1) hxy.2 _
      · simpa using Real.exp_nonneg (overhead R * h)
    direct_lower := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).1
    off_direct := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).2
    localize := by
      intro E _ _ _ x N q hx test
      obtain ⟨Q,hQ,hQx,error⟩ := P.localize (m x hx) test
      refine ⟨Q,hQ,hQx,fun y hy => ?_⟩
      rw [val x y hx hy, raw_eval]
      exact error y hy
  }⟩

end Plan

end Trim

theorem KernelClaim.assemblyStep [CarrierClaim] : KernelClaim := by
  constructor
  intro A R X h hg hX hh
  exact Trim.Plan.packet ⟨hg,hX,hh,rfl,rfl⟩

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Packet

section Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Carrier
noncomputable section

open Set Path.Homotopic.Quotient

namespace OAI511378H1.Curves.Kernel

variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y}
variable {n m : ℕ} {R : ℝ}

section

namespace GridPoint

variable {D H : ℕ}

lemma exists_near (z : ℂ) (hD : 0 < D) (hH : ‖z‖ * D + 1 ≤ (H : ℝ)) :
    ∃ w, GridPoint D H w ∧ dist z w ≤ 1 / D := by
  let t := z * D
  have ht : ‖t‖ + 1 ≤ (H : ℝ) := by simpa [t] using hH
  have hr (a : ℝ) (ha : |a| ≤ ‖t‖) : |round a| ≤ (H : ℤ) := by
    have h := abs_sub_abs_le_abs_sub (round a : ℝ) a
    rw [abs_sub_comm (round a : ℝ)] at h
    have : |(round a : ℝ)| ≤ (H : ℝ) := by linarith [abs_sub_round a]
    exact_mod_cast this
  let w : ℂ := ↑(round t.re) + ↑(round t.im) * Complex.I
  refine ⟨w / D, ⟨_, _, hr _ (Complex.abs_re_le_norm t),
    hr _ (Complex.abs_im_le_norm t), rfl⟩, ?_⟩
  have hne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : z - w / D = (t - w) / D := by rw [sub_div, mul_div_cancel_right₀ z hne]
  rw [dist_eq_norm, he, norm_div, Complex.norm_natCast]
  gcongr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (abs_sub_round t.re) (abs_sub_round t.im)
  rw [add_halves] at h
  simpa [w] using h

def points (D H : ℕ) : Finset ℂ :=
  let s := Finset.Icc (-(H : ℤ)) (H : ℤ)
  (s ×ˢ s).image fun p => (↑p.1 + ↑p.2 * Complex.I) / ↑D

@[simp] lemma mem_points (z : ℂ) : z ∈ points D H ↔ GridPoint D H z := by
  simp only [points, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_Icc, ← abs_le, GridPoint, and_assoc]
  simp_rw [eq_comm (b := z)]

lemma card_points (D H : ℕ) :
    (points D H).card ≤ (2 * H + 1) ^ 2 := by
  have h : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    have h := Int.card_Icc_of_le (-(H : ℤ)) (H : ℤ) (by omega)
    omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, h, pow_two]

end GridPoint

variable {V : U A → Prop} {E : U A → U A → Prop}

lemma Link.subdivide (hn : 0 < n) (hd : segment ℝ (x : ℂ) y ⊆ U A)
    (hv : ∀ u : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y → V u)
    (he : ∀ u v : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y →
      (v : ℂ) ∈ segment ℝ (x : ℂ) y → dist u v ≤ dist x y / n → E u v) :
    Link V E n (direct x y) := by
  let γ := segPathRep x y hd
  have hγ (a) : (γ a : ℂ) ∈ segment ℝ (x : ℂ) y := segPathRep_mem ..
  have h : Link V E n (direct x (γ 1)) := by
    refine iterate_unit (fun k t => Link V E k (direct x (γ t))) hn ?_ ?_
    · rw [γ.source, direct_refl]
      exact Link.refl
    · intro k _ a b _ hab hk
      have h : dist (γ a) (γ b) ≤ dist x y / n := by
        rw [Subtype.dist_eq, segPathRep_apply, segPathRep_apply, Path.segment_apply,
          Path.segment_apply, dist_lineMap_lineMap]
        change dist a b * dist x y ≤ dist x y / n
        exact (mul_le_mul_of_nonneg_right hab dist_nonneg).trans_eq (by ring)
      rw [← direct_trans (convex_segment ..) hd (left_mem_segment ..) (hγ a) (hγ b)]
      exact hk.step (fun _ => hv _ (hγ a)) (he _ _ (hγ a) (hγ b) h)
  rwa [γ.target] at h

lemma Link.snap (hp : Link V E n p) (hx : V x) (hy : V y)
    {W : U A → Prop} {F : U A → U A → Prop} (f : U A → U A)
    (hv : ∀ x, V x → W (f x))
    (he : ∀ x y, E x y →
      F (f x) (f y) ∧ (direct x y).trans (direct y (f y)) =
        (direct x (f x)).trans (direct (f x) (f y)))
    (hx' : F x (f x)) (hy' : F (f y) y) :
    Link W F (n + 2) p := by
  have h : Link W F (n + 1) (p.trans (direct y (f y))) := by
    clear hy hy'
    induction hp with
    | refl => rw [refl_trans]; exact .one hx'
    | @step n y z p hp hy e ih =>
      obtain ⟨h, heq⟩ := he _ _ e
      have hy : V y := by
        cases hp with
        | refl => exact hx
        | step => exact hy (Nat.zero_lt_succ _)
      rw [trans_assoc, heq, ← trans_assoc]
      exact ih.step (fun _ => hv _ hy) h
  have h' := h.step (fun _ => hv _ hy) hy'
  rwa [trans_assoc, ← direct_symm y (f y), trans_symm, trans_refl] at h'

variable {ε : ℝ}

private def narrow (A : Finset ℂ) (R ε : ℝ) (x y : U A) : Prop :=
  InCore (2 * R) x ∧ InCore (2 * R) y ∧ dist x y ≤ ε / 50

private lemma Short.narrowLink (hp : Short R n p) (hR : 0 < R) (hε : 0 < ε) :
    Link (InCore (2 * R)) (narrow A R ε) (n * ⌈100 * R / ε⌉₊) p := by
  let m := ⌈100 * R / ε⌉₊
  have hm : 0 < m := by unfold m; positivity
  have hm' : 100 * R ≤ ε * (m : ℝ) := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  induction hp with
  | refl => rw [zero_mul]; exact .refl
  | @step n y z _ _ e ih =>
    rw [Nat.succ_mul]
    have hd : dist y z ≤ 2 * R := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith [e.source.norm_le, e.target.norm_le])
    have hd' : dist y z / m ≤ ε / 50 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
      linarith
    refine ih.trans (Link.subdivide hm e.segment_subset (fun _ => e.segment_core) ?_)
      (e.segment_core (left_mem_segment ..))
    exact fun _ _ hu hv huv => ⟨e.segment_core hu, e.segment_core hv, huv.trans hd'⟩

lemma Short.refine_net (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R)
    (h : ∀ x : U A, InCore (2 * R) x → ∃ y, V y ∧ dist x y ≤ ε / 100) :
    Link V (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  choose! f hf hfd using h
  have hr : 0 < R := by linarith
  have he (u) (hu : InCore (2 * R) u) : Edge (4 * R) u (f u) := by
    rw [show 4 * R = 2 * (2 * R) by ring]
    apply Edge.of_close hu (by linarith)
    rw [mul_comm 2 R, ← div_div]
    linarith [hfd u hu]
  have hx := hp.source.mono hr (show R ≤ 2 * R by linarith)
  have hy := hp.target.mono hr (show R ≤ 2 * R by linarith)
  refine (hp.narrowLink hr hε).snap hx hy f hf ?_ ⟨he _ hx, by linarith [hfd x hx]⟩
    ⟨(he _ hy).symm, by rw [dist_comm]; linarith [hfd y hy]⟩
  rintro u v ⟨hu, hv, hd⟩
  have hd' : dist (f u) (f v) ≤ ε / 25 := by
    linarith [dist_triangle (f u) u (f v), dist_triangle u v (f v),
      hfd u hu, hfd v hv, dist_comm u (f u)]
  have e : Edge (2 * R) u v := .of_dist hu hv (by
    rw [mul_comm 2 R, ← div_div]; linarith)
  have e' : Edge (4 * R) (f u) (f v) :=
    .of_dist (he _ hu).target (he _ hv).target (by
      rw [mul_comm 4 R, ← div_div]; linarith)
  exact ⟨⟨e', by linarith⟩,
    (e.direct_trans (he _ hv)).trans ((he _ hu).direct_trans e').symm⟩

lemma Short.refine (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R) :
    Link (fun x => GridPoint ⌈100 / ε⌉₊ ⌈500 * R / ε⌉₊ x)
      (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  refine hp.refine_net hR hε hεR ?_
  intro z hz
  let D := ⌈100 / ε⌉₊
  have hD : 0 < D := by unfold D; positivity
  have hε' : ε ≤ 1 := hεR.trans (one_div_le_one_div_of_le one_pos hR |>.trans (by norm_num))
  have hlo : 100 ≤ ε * D := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  have hhi : (D : ℝ) ≤ 200 / ε := calc
    _ ≤ 100 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
  have hz' : ‖(z : ℂ)‖ * D + 1 ≤ 500 * R / ε := calc
    _ ≤ 2 * R * (200 / ε) + 1 := by gcongr; exact hz.norm_le
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
      linarith
  obtain ⟨w, hw, hd⟩ := GridPoint.exists_near z hD (hz'.trans (Nat.le_ceil _))
  have hd' : dist (z : ℂ) w ≤ ε / 100 :=
    hd.trans ((div_le_iff₀ (Nat.cast_pos.mpr hD)).mpr (by linarith))
  have hw' : w ∈ U A := by
    apply hz.ball_subset
    rw [Metric.mem_ball', mul_comm 2 R, ← div_div]
    linarith
  exact ⟨⟨w, hw'⟩, hw, hd'⟩

end

namespace CarrierProof

open AffineMap

private def rad (s : ℝ) (a z : ℂ) : ℂ :=
  lineMap a z (s / dist z a)

variable {s : ℝ} {a u v : ℂ}

private lemma rad_dist (hs : 0 ≤ s) (hu : 0 < dist u a) :
    dist (rad s a u) a = s := by
  rw [rad, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    dist_comm a, div_mul_cancel₀ _ hu.ne']

private lemma abs_mul_of_nonneg_right (b : ℝ) (hs : 0 ≤ s) :
    |b * s| = |b| * s := by rw [abs_mul, abs_of_nonneg hs]

private lemma rad_move (s) (hu : 0 < dist u a) :
    dist u (rad s a u) = |dist u a - s| := by
  rw [rad, dist_right_lineMap, Real.norm_eq_abs, dist_comm a,
    ← abs_mul_of_nonneg_right _ hu.le, sub_mul, one_mul, div_mul_cancel₀ _ hu.ne']

private lemma rad_pair (hs : 0 ≤ s) (hu : 0 < dist u a)
    (h : dist u v ≤ dist u a / 20) :
    dist (rad s a u) (rad s a v) ≤ s / 10 := by
  have hv : 0 < dist v a := by linarith [dist_triangle u v a]
  let t := s / dist u a
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t * dist u a = s := div_mul_cancel₀ _ hu.ne'
  have huv : t * dist u v ≤ s / 20 := by
    simpa only [← mul_div_assoc, ht'] using mul_le_mul_of_nonneg_left h ht
  have h₁ : dist (lineMap a u t) (lineMap a v t) = t * dist u v := by
    rw [lineMap_apply_module, lineMap_apply_module, dist_add_left,
      dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht]
  have h₂ : dist (lineMap a v t) (rad s a v) = t * |dist v a - dist u a| := by
    rw [rad, dist_lineMap_lineMap, Real.dist_eq, dist_comm a,
      ← abs_mul_of_nonneg_right _ hv.le, sub_mul, div_mul_cancel₀ _ hv.ne',
      ← ht', ← mul_sub, abs_mul, abs_of_nonneg ht]
  refine (dist_triangle _ (lineMap a v t) _).trans ?_
  rw [show rad s a u = lineMap a u t from rfl, h₁, h₂, abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (abs_dist_sub_le u v a) ht]

private lemma tr (u v w : ℂ) : dist u w ≤ dist u v + dist v w := dist_triangle u v w
private lemma tl (u v w : ℂ) : dist u w ≤ dist v u + dist v w := dist_triangle_left u w v
private lemma tt (u v w : ℂ) : dist u w ≤ dist u v + dist w v := dist_triangle_right u w v
private lemma gap (u v : ℂ) : ‖u‖ ≤ dist u v + ‖v‖ := by simpa using tr u v 0
private lemma gap' (u v : ℂ) : ‖v‖ ≤ dist u v + ‖u‖ := by rw [dist_comm]; exact gap v u

private structure Clip (R : ℝ) (x : U A) (u : ℂ) : Prop where
  norm : ‖u‖ ≤ ((R) * 19 / 20)
  dist_ge (a : ℂ) : a ∈ A → (1 / (R) * 21 / 20) ≤ dist u a
  hole (a : ℂ) : a ∈ A → dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) →
    u = rad (1 / (R) * 21 / 20) a x
  far : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ → u = rad ((R) * 19 / 20) 0 x
  close : InCore R x → ∀ a ∈ A, dist (x : ℂ) u ≤ dist (x : ℂ) a / 10

private lemma exists_clip (g : Geometry A R) (x : U A) :
    ∃ u, Clip R x u := by
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  by_cases hf : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖
  · have h0 : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
    let u := rad ((R) * 19 / 20) 0 x
    have hu : ‖u‖ = ((R) * 19 / 20) := by rw [← dist_zero_right]; exact rad_dist (by linarith) h0
    refine ⟨u, hu.le, ?_, ?_, fun _ => rfl, ?_⟩
    · intro a ha
      linarith [gap u a, g.norm_le ha]
    · intro a ha hd
      exfalso
      linarith [gap x a, g.norm_le ha]
    · intro hx a ha
      unfold u
      rw [rad_move _ h0, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hf)]
      linarith [gap x a, g.norm_le ha, hx.norm_le]
  by_cases h : ∃ a ∈ A, dist (x : ℂ) a ≤ (1 / (R) * 21 / 20)
  · obtain ⟨a, ha, hd⟩ := h
    have hp := dist_pos_puncture x ha
    let u := rad (1 / (R) * 21 / 20) a x
    have hu : dist u a = (1 / (R) * 21 / 20) := rad_dist (by linarith) hp
    have hu' : ‖u‖ ≤ ((R) * 19 / 20) := by linarith [gap u a, g.norm_le ha]
    have hs (b) (hb : b ∈ A) (hne : a ≠ b) : 4 * (1 / R) ≤ dist a b := by
      rw [← mul_div_assoc, mul_one]
      exact g.sep ha hb hne
    refine ⟨u, hu', ?_, ?_, fun h => (hf h).elim, ?_⟩
    · intro b hb
      by_cases h : a = b
      · subst b; exact hu.ge
      · linarith [hs b hb h, tl a u b]
    · intro b hb hd'
      have he : a = b := by
        by_contra h
        linarith [hs b hb h, tl a x b]
      rw [← he]
    · intro hx b hb
      unfold u
      rw [rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith [hx.le_dist ha, hx.le_dist hb]
  · push Not at h
    refine ⟨x, le_of_not_ge hf, fun a ha => (h a ha).le, ?_, fun h => (hf h).elim, ?_⟩
    · exact fun a ha hd => ((h a ha).not_ge hd).elim
    · intro hx a ha; rw [dist_self]; positivity

private structure Mark (R : ℝ) (x : U A) where
  pt : U A
  grid : GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ pt
  c : ℂ
  clip : Clip R x c
  snap : dist c (pt : ℂ) ≤ 1 / R / 100
  core : InCore R pt

private lemma exists_mark (g : Geometry A R) (x : U A) :
    Nonempty (Mark R x) := by
  obtain ⟨c, hc⟩ := exists_clip g x
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  have h2 : 100 ≤ R ^ 2 := hr.trans (le_self_pow₀ g.one_le (by decide))
  have h3 : (⌈R ^ 3⌉₊ : ℝ) ≤ 2 * (R ^ 3) :=
    (Nat.ceil_lt_add_one (pow_nonneg g.pos.le 3)).le.trans
      (by linarith [one_le_pow₀ (n := 3) g.one_le])
  have h4 : 1 ≤ R ^ 4 := one_le_pow₀ g.one_le
  have hb : ‖c‖ * (⌈R ^ 3⌉₊ : ℝ) + 1 ≤ R ^ 5 := calc
    _ ≤ R * (2 * (R ^ 3)) + 1 := by gcongr; linarith [hc.norm]
    _ ≤ R ^ 4 * 3 := by linarith
    _ ≤ _ := by rw [pow_succ _ 4]; gcongr; linarith
  have hr' := g.pos
  obtain ⟨z, hz, hd⟩ := GridPoint.exists_near c (by positivity) (hb.trans (Nat.le_ceil _))
  have hd' : dist c z ≤ 1 / R / 100 := by
    rw [div_div]
    have h : R * 100 ≤ R ^ 3 := by rw [pow_succ, mul_comm _ R]; gcongr
    exact hd.trans (one_div_le_one_div_of_le (by positivity) (h.trans (Nat.le_ceil _)))
  have hn : ‖z‖ ≤ R := by
    linarith only [hr, hi', gap' c z, hc.norm, hd']
  have hs (a) (ha : a ∈ A) : 1 / R ≤ dist z a := by
    linarith only [tr c z a, hc.dist_ge a ha, hd', hi]
  exact ⟨⟨⟨z, mem_U_of_separated hr' hs⟩, hz, c, hc, hd', hn, fun {_} => hs _⟩⟩

private lemma edge_of_left (hx : InCore R x) (hy : InCore R y)
    (h : ∀ a ∈ A, dist (x : ℂ) y ≤ dist (x : ℂ) a / 3) :
    Edge R x y := by
  refine ⟨hx, hy, ?_, ?_⟩
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, dist_pos_puncture x ha]
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, tr x y a]

private lemma Mark.close (M : Mark R x) (hx : InCore R x) (ha : a ∈ A) :
    dist (x : ℂ) M.pt ≤ dist (x : ℂ) a / 9 := by
  linarith [tr x M.c M.pt, M.clip.close hx a ha, M.snap, hx.le_dist ha, dist_pos_puncture x ha]

private lemma Mark.edge (M : Mark R x) (hx : InCore R x) :
    Edge R x M.pt :=
  edge_of_left hx M.core fun _ ha => by linarith [M.close hx ha, dist_pos_puncture x ha]

private structure Tiny (x y : U A) : Prop where
  left {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (x : ℂ) a / 32
  right {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (y : ℂ) a / 32

private lemma Tiny.symm (h : Tiny x y) : Tiny y x :=
  ⟨fun ha => (dist_comm ..).trans_le (h.right ha),
    fun ha => (dist_comm ..).trans_le (h.left ha)⟩

private structure Square (M : Mark R x) (N : Mark R y) : Prop where
  edge : Edge R M.pt N.pt
  hull : ∃ s : Set ℂ, Convex ℝ s ∧ s ⊆ U A ∧
    (x : ℂ) ∈ s ∧ (y : ℂ) ∈ s ∧ (M.pt : ℂ) ∈ s ∧ (N.pt : ℂ) ∈ s

private lemma Square.symm {M : Mark R x} {N : Mark R y} (h : Square M N) :
    Square N M := by
  obtain ⟨s, hs, hU, hx, hy, hM, hN⟩ := h.hull
  exact ⟨h.edge.symm, s, hs, hU, hy, hx, hN, hM⟩

private lemma Tiny.mem (h : Tiny x y) : (y : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => by linarith [h.left ha, dist_pos_puncture x ha]

private lemma square_core (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (hx : InCore R x) (hy : InCore R y) : Square M N := by
  have hN (a) (ha : a ∈ A) : dist (x : ℂ) N.pt ≤ dist (x : ℂ) a / 6 := by
    linarith [tr x y N.pt, h.left ha, N.close hy ha, tl y x a, dist_pos_puncture x ha]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, (M.edge hx).mem_bubble, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith [tl M.pt x N.pt, M.close hx ha, hN a ha, tr x M.pt a, dist_pos_puncture x ha]
  · intro a ha; linarith [hN a ha, dist_pos_puncture x ha]

private lemma square_hole (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (ha : a ∈ A) (hx : dist (x : ℂ) a < 1 / R) : Square M N := by
  have hp := dist_pos_puncture x ha
  have hx' : dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith
  have hy' : dist (y : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith [h.left ha, tl y x a]
  have hd : dist M.c N.c ≤ (1 / (R) * 21 / 20) / 10 := by
    rw [M.clip.hole a ha hx', N.clip.hole a ha hy']
    exact rad_pair (by linarith) hp (by linarith [h.left ha])
  have hxmov : dist (x : ℂ) M.c = (1 / (R) * 21 / 20) - dist (x : ℂ) a := by
    rw [M.clip.hole a ha hx', rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hx'), neg_sub]
  have hp' := hp.trans hx
  have hN : dist M.c N.pt ≤ (1 / R) / 8 := by
    linarith only [hp', hd, N.snap, tr M.c N.c N.pt]
  have e : Edge R M.pt N.pt := .of_dist M.core N.core (by
    rw [Subtype.dist_eq]
    linarith only [hp', tl M.pt M.c N.pt, M.snap, hN])
  refine ⟨e, _, convex_ball M.c (1 / (R) * 21 / 20), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz h => (M.clip.dist_ge z h).not_gt (Metric.mem_ball'.mp hz)
  · rw [Metric.mem_ball, hxmov]; linarith only [hp]
  · rw [Metric.mem_ball]
    linarith only [tl y x M.c, hxmov, hp, h.left ha]
  · rw [Metric.mem_ball']; linarith only [M.snap, hp']
  · rw [Metric.mem_ball']; linarith only [hN, hp']

private lemma square_far (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (g : Geometry A R) (hne : A.Nonempty) (hx : R < ‖(x : ℂ)‖) :
    Square M N := by
  have hr := g.large
  have hs : (1 / R) / 100 ≤ R / 100 := by
    linarith [one_div_le_one_div_of_le one_pos g.one_le]
  have hp : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
  have hxy : dist (x : ℂ) y ≤ ‖(x : ℂ)‖ / 20 := by
    obtain ⟨a, ha⟩ := hne
    have ht := tt x 0 a
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [h.left ha, g.norm_le ha]
  have hx' : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ := by linarith
  have hy' : ((R) * 19 / 20) ≤ ‖(y : ℂ)‖ := by linarith [gap x y]
  have hd : dist M.c N.c ≤ ((R) * 19 / 20) / 10 := by
    rw [M.clip.far hx', N.clip.far hy']
    exact rad_pair (by linarith) hp (by rwa [dist_zero_right])
  have hxmov : dist (x : ℂ) M.c = ‖(x : ℂ)‖ - ((R) * 19 / 20) := by
    rw [M.clip.far hx', rad_move _ hp, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hx')]
  have he : dist (M.pt : ℂ) N.pt ≤ R / 8 := by
    linarith only [tl M.pt M.c N.pt, tr M.c N.c N.pt, M.snap, N.snap, hr, hs, hd]
  have hM (a) (ha : a ∈ A) : dist (x : ℂ) M.pt ≤ dist (x : ℂ) a - R / 2 := by
    linarith only [tr x M.c M.pt, M.snap, hxmov, gap x a, g.norm_le ha, hr, hs]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, mem_bubble.mpr ?_, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith only [he, tr x M.pt a, hM a ha, hr]
  · intro a ha; linarith only [hM a ha, hr]
  · intro a ha; linarith only [tr x M.pt N.pt, hM a ha, he, hr]

private lemma square (g : Geometry A R) (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
    Square M N := by
  by_cases hne : A.Nonempty
  · have half {x y : U A} (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
        InCore R x ∨ Square M N := by
      by_cases hf : R < ‖(x : ℂ)‖
      · exact .inr (square_far M N h g hne hf)
      by_cases hh : ∃ a ∈ A, dist (x : ℂ) a < 1 / R
      · obtain ⟨_, ha, hx⟩ := hh
        exact .inr (square_hole M N h ha hx)
      exact .inl ⟨not_lt.mp hf, fun ha => not_lt.mp fun hx => hh ⟨_, ha, hx⟩⟩
    exact (half M N h).elim (fun hx =>
      (half N M h.symm).elim (square_core M N h hx) Square.symm) id
  · exact ⟨edge_of_left M.core N.core (fun a ha => (hne ⟨a, ha⟩).elim),
      univ, convex_univ, fun z _ hz => hne ⟨z, hz⟩, trivial, trivial, trivial, trivial⟩

private lemma Square.eq_direct {M : Mark R x} {N : Mark R y} (h : Square M N) :
    (direct M.pt x).trans ((direct x y).trans (direct y N.pt)) = direct M.pt N.pt := by
  obtain ⟨_, hs, hU, hx, hy, hM, hN⟩ := h.hull
  rw [direct_trans hs hU hx hy hN, direct_trans hs hU hM hx hN]

private lemma tiny_link (e : Edge R x y) :
    Link (fun _ => True) Tiny 32 (direct x y) := by
  have hmargin (u : U A) (hu : (u : ℂ) ∈ segment ℝ (x : ℂ) y)
      (a) (ha : a ∈ A) : dist x y ≤ dist (u : ℂ) a := by
    have hd : dist (x : ℂ) u ≤ dist x y :=
      Metric.mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall'.mpr le_rfl) hu)
    linarith [e.left ha, tr x u a]
  refine Link.subdivide (by decide) e.segment_subset (by simp) ?_
  intro u v hu hv hd
  norm_num at hd
  exact ⟨fun ha => hd.trans (by gcongr; exact hmargin u hu _ ha),
    fun ha => hd.trans (by gcongr; exact hmargin v hv _ ha)⟩

private lemma stable {X : Type*} (s : Finset X) (P : ℕ → X → Prop)
    (hstep : ∀ n, ∀ x ∈ s, P n x → P (n + 1) x) :
    ∃ n ≤ s.card, ∀ x ∈ s, P (n + 1) x → P n x := by
  classical
  by_contra! h
  have hlo (n : ℕ) (hn : n ≤ s.card + 1) : n ≤ (s.filter (P n)).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨x, hx, hx', hx''⟩ := h n (by omega)
      refine Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨?_, ?_⟩)
      · intro y hy
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy, hstep n y hy hy'⟩
      · exact fun hh => hx'' (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hx, hx'⟩))).2
  exact Nat.not_succ_le_self _ ((hlo _ le_rfl).trans (Finset.card_filter_le ..))

private lemma tiny_induction (P : U A → Prop) (hx : P x)
    (hstep : ∀ x y, Tiny x y → P x → P y) :
    ∀ y, P y := by
  have hlink {x y : U A} {n : ℕ} {p : πpath x y}
      (h : Link (fun _ => True) Tiny n p) (h₀ : P x) : P y := by
    induction h with
    | refl => exact h₀
    | step _ _ h ih => exact hstep _ _ h ih
  have hshort {y : U A} {p : πpath x y} {R : ℝ} {n : ℕ} (h : Short R n p) : P y := by
    induction h with
    | refl => exact hx
    | step _ e ih => exact hlink (tiny_link e) ih
  intro y
  obtain ⟨_, _, _, h⟩ := exists_short (direct x y)
  exact hshort h

variable {b : U A}

private lemma marker_nodes (g : Geometry A R) (M : ∀ x : U A, Mark R x) :
    ∃ s : Finset (U A), (s.card : ℝ) ≤ R ^ 12 ∧
      ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y := by
  classical
  let t := GridPoint.points ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊
  let s := (t.image (toU A)).filter fun y => ∃ x, (M x).pt = y
  refine ⟨s, ?_, ?_⟩
  · have h : s.card ≤ (2 * ⌈R ^ 5⌉₊ + 1) ^ 2 :=
      (Finset.card_filter_le ..).trans
        (Finset.card_image_le.trans (GridPoint.card_points ..))
    have h' : 2 * (⌈R ^ 5⌉₊ : ℝ) + 1 ≤ R ^ 6 := calc
      _ ≤ R ^ 5 * 5 := by
        linarith [Nat.ceil_lt_add_one (pow_nonneg g.pos.le 5),
          one_le_pow₀ (n := 5) g.one_le]
      _ ≤ _ := by
        rw [pow_succ _ 5]
        exact mul_le_mul_of_nonneg_left (by linarith [g.large]) (pow_nonneg g.pos.le _)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    push_cast
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (pow_mul R 6 2).symm
  · intro y
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨_, (GridPoint.mem_points _).mpr (M x).grid, toU_coe _⟩

private lemma stems (g : Geometry A R) (hb : InCore R b) (M : ∀ x : U A, Mark R x)
    (s : Finset (U A)) (hs : ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y) :
    ∃ n ≤ s.card + 1, ∃ j : ∀ y, πpath b y,
      j (M b).pt = direct b (M b).pt ∧ ∀ y ∈ s, Link (Vertex R b) (Edge R) n (j y) := by
  classical
  let P (n : ℕ) (y : U A) :=
    ∃ p : πpath b y, Link (Vertex R b) (Edge R) (n + 1) p
  have hstep : ∀ n, ∀ y ∈ s, P n y → P (n + 1) y := by
    intro n y hy
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    rintro ⟨_, hp⟩
    exact ⟨_, hp.step (fun _ => .inr (M x).grid) (.refl (M x).core)⟩
  obtain ⟨n, hn, hstab⟩ := stable s P hstep
  have hbase : Link (Vertex R b) (Edge R) (n + 1) (direct b (M b).pt) :=
    (Link.one ((M b).edge hb)).mono_length (Nat.succ_pos n) (.inr (M b).grid) (.refl (M b).core)
  have hreach : ∀ x, P n (M x).pt := by
    refine tiny_induction _ (x := b) ⟨_, hbase⟩ ?_
    rintro x y h ⟨_, hp⟩
    exact hstab _ ((hs _).mpr ⟨y, rfl⟩)
      ⟨_, hp.step (fun _ => .inr (M x).grid) (square g (M x) (M y) h).edge⟩
  have hj (y : U A) : ∃ p : πpath b y, (y = (M b).pt → p = direct b y) ∧
      (y ∈ s → Link (Vertex R b) (Edge R) (n + 1) p) := by
    by_cases he : y = (M b).pt
    · subst y; exact ⟨_, fun _ => rfl, fun _ => hbase⟩
    by_cases hy : y ∈ s
    · obtain ⟨x, rfl⟩ := (hs y).mp hy
      obtain ⟨p, hp⟩ := hreach x
      exact ⟨p, fun h => (he h).elim, fun _ => hp⟩
    exact ⟨direct b y, fun _ => rfl, fun h => (hy h).elim⟩
  choose j h₁ h₂ using hj
  exact ⟨n + 1, by omega, j, h₁ _ rfl, h₂⟩

private lemma reverse {x y : U A} {p : πpath x y}
    (h : Link (Vertex R b) (Edge R) n p) :
    Link (Vertex R b) (Edge R) n p.symm :=
  h.symm (fun _ _ => Edge.symm)

private lemma pad {x : U A} {p : πpath b x}
    (h : Link (Vertex R b) (Edge R) n p) (hb : InCore R b) (hn : n ≤ m) :
    Link (Vertex R b) (Edge R) m p := by
  rw [← πpath.symm_symm p]
  exact reverse ((reverse h).mono_length hn (.inl rfl) (.refl hb))

private lemma of_alphabet (g : Geometry A R) (hb : InCore R b)
    (L : Finset (πpath b b)) (k : ∀ x, πpath b x)
    (hcard : (L.card : ℝ) ≤ R ^ 24) (hsymm : ∀ p ∈ L, p.symm ∈ L)
    (hgrid : ∀ p ∈ L, Link (Vertex R b) (Edge R) n p) (hn : 32 * n ≤ ⌈R ^ 30⌉₊)
    (hk : k b = .refl b)
    (hkgrid : ∀ x, InCore R x → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (k x))
    (ht : ∀ x y, Tiny x y → rebase k (direct x y) ∈ L) :
    Nonempty (Carrier R b) := by
  
  obtain ⟨t, ht'⟩ : ∃ t : ℕ, t = 32 := ⟨_, rfl⟩
  rw [← ht'] at hn
  refine ⟨{
    geometry := g
    base := hb
    letters := words L t
    card_letters := ?_
    letter_grid := ?_
    symm_mem := words_symm (n := t) (L := L) hsymm
    spoke := k
    spoke_grid := hkgrid _
    spoke_base := hk
    edge := fun e =>
      (show Link (fun _ => True) Tiny t (direct _ _) from ht'.symm ▸ tiny_link e).rebase_words k ht
  }⟩
  · calc
      _ ≤ (L.card : ℝ) ^ t := by exact_mod_cast card_words L t
      _ ≤ (R ^ 24) ^ t := pow_le_pow_left₀ (by positivity) hcard t
      _ ≤ _ := by rw [← pow_mul, ht']; exact pow_le_pow_right₀ g.one_le (by decide)
  · intro p hp
    refine pad ?_ hb hn
    refine words_induction (P := fun m => Link (Vertex R b) (Edge R) (m * n)) ?_ ?_ hp
    · rw [zero_mul]; exact Link.refl
    · intro m p hp q hq
      rw [Nat.succ_mul]
      exact hp.trans (hgrid q hq) (.inl rfl)

private lemma exists_carrier (g : Geometry A R) (hb : InCore R b) :
    Nonempty (Carrier R b) := by
  classical
  
  let M (x) := (exists_mark g x).some
  obtain ⟨s, hcard, hs⟩ := marker_nodes g M
  have hM (x) : (M x).pt ∈ s := (hs _).mpr ⟨x, rfl⟩
  have hv (y) (hy : y ∈ s) : Vertex R b y := by
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    exact .inr (M x).grid
  obtain ⟨n, hn, j, hj₀, hj⟩ := stems g hb M s hs
  have hlen : 32 * (n + 1 + n) ≤ ⌈R ^ 30⌉₊ := by
    have h₁ : (n : ℝ) ≤ s.card + 1 := by exact_mod_cast hn
    have h₂ : 160 ≤ R ^ 18 := calc
      _ ≤ (100 : ℝ) ^ 2 := by norm_num
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) g.large _
      _ ≤ _ := pow_le_pow_right₀ g.one_le (by decide)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ R ^ 12 * 160 := by linarith [one_le_pow₀ (n := 12) g.one_le]
      _ ≤ R ^ (12 + 18) := by rw [pow_add]; gcongr
      _ ≤ _ := Nat.le_ceil _
  
  let pairs := (s ×ˢ s).filter (fun p => Edge R p.1 p.2)
  let L := pairs.image (fun p => rebase j (direct p.1 p.2))
  have hL (p) :
      p ∈ L ↔ ∃ x y, (x ∈ s ∧ y ∈ s) ∧ Edge R x y ∧ rebase j (direct x y) = p := by
    simp [L, pairs, and_assoc]
  
  let k (x) := (j (M x).pt).trans (direct (M x).pt x)
  refine of_alphabet g hb L k ?_ ?_ ?_ hlen ?_ ?_ ?_
  · have h : L.card ≤ s.card * s.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (Finset.card_product ..))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul, show 24 = 12 + 12 from rfl, pow_add]
    gcongr
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    refine (hL _).mpr ⟨y, x, ⟨hy, hx⟩, e.symm, ?_⟩
    rw [← rebase_symm, direct_symm]
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    rw [rebase, ← trans_assoc]
    exact ((hj x hx).step (fun _ => hv x hx) e).trans (reverse (hj y hy)) (hv y hy)
  · dsimp [k]
    rw [hj₀, ← direct_symm b _, trans_symm]
  · intro x hx
    exact pad
      ((hj _ (hM x)).step (fun _ => hv _ (hM x)) ((M x).edge hx).symm)
      hb (by omega)
  · intro x y h
    have hsq := square g (M x) (M y) h
    refine (hL _).mpr ⟨_, _, ⟨hM x, hM y⟩, hsq.edge, ?_⟩
    rw [← hsq.eq_direct]
    simp [rebase, k, direct_symm]

end CarrierProof

theorem CarrierClaim.assemblyStep : CarrierClaim :=
  ⟨CarrierProof.exists_carrier⟩

end OAI511378H1.Curves.Kernel
end
end Mod_OAI_NumberTheory_Transcendence_Curves_Localization_Carrier


section BridgeH1
open Filter Function Matrix Path.Homotopic.Quotient
open scoped Classical Kronecker Topology
open OAI511378H1 OAI511378H1.MatrixApprox OAI511378H1.Curves OAI511378H1.Curves.Kernel OAI511378H1.Curves.Continuation

private lemma h1_continuation_assembled : ContinuationClaim :=
  @ContinuationClaim.assemblyStep (@KernelClaim.assemblyStep (@CarrierClaim.assemblyStep))

private lemma h1_separator_assembled : SeparatorClaim.{0} :=
  @SeparatorClaim.assemblyStep.{0}

private lemma h1_part1 (R k : ℝ) (hR : 100 ≤ R) (hk : 1 ≤ k) :
    0 < (OMA.R_mse_511378_c2_R1_H1_R1.bestStep R k).choose := by
  have hspec := (OMA.R_mse_511378_c2_R1_H1_R1.bestStep R k).choose_spec
  rw [hspec.2.1]
  obtain ⟨δ, hδpos, hcont⟩ := h1_continuation_assembled R k hR hk
  refine ⟨min δ (1 / (2 * R)), lt_min hδpos (by positivity), fun t => ?_⟩
  obtain ⟨C, hC, hev⟩ := hcont t
  refine ⟨C, hC, hev.mono fun X hX m hm A hR' hAcard hAnorm hAsep I J K _ _ _ _ => ?_⟩
  dsimp only
  intro T hTrefl hTtrans hTana hTanarev z hzcore hzdist a b hIcard hTedge ha hb
  let hGeo : Geometry A R := ⟨hR', hAcard, fun {x} hx => hAnorm x hx, fun {x y} hx hy hne => hAsep x hx y hy hne⟩
  let _ : PathConnectedSpace (U A) := isPathConnected_iff_pathConnectedSpace.mp
    (A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two))
  let pt (u : ℂ) : U A := if h : u ∈ (A : Set ℂ)ᶜ then ⟨u, h⟩ else Classical.ofNonempty
  let leg (x : U A) : Path.Homotopic.Quotient (pt 0) x :=
    .mk (PathConnectedSpace.somePath (pt 0) x)
  let seg (x y : U A) : Path.Homotopic.Quotient x y :=
    if h : segment ℝ (x : ℂ) (y : ℂ) ⊆ (A : Set ℂ)ᶜ then
      .mk { toFun := fun b => ⟨Path.segment (x : ℂ) (y : ℂ) b,
              h (Path.range_segment (x : ℂ) (y : ℂ) ▸ Set.mem_range_self b)⟩
            continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
            source' := Subtype.ext (Path.source _)
            target' := Subtype.ext (Path.target _) }
    else (leg x).symm.trans (leg y)
  have hseg_eq : ∀ (x y : U A), segment ℝ (x : ℂ) (y : ℂ) ⊆ (A : Set ℂ)ᶜ →
      seg x y = direct x y := by
    intro x y hseg
    change (if h : segment ℝ (x : ℂ) (y : ℂ) ⊆ (A : Set ℂ)ᶜ then _ else _) = direct x y
    rw [dif_pos hseg, direct_eq hseg]
    rfl
  have hseg_edge : ∀ (r : ℝ) (x y : U A), Edge r x y → segment ℝ (x : ℂ) (y : ℂ) ⊆ (A : Set ℂ)ᶜ :=
    fun _ _ _ he => he.segment_subset
  have hseg_fwd_ev : ∀ (x : U A), ∀ᶠ u in 𝓝 (x : ℂ), T (seg x (pt u)) = T (direct x (toU A u)) := by
    intro x
    have h1 := eventually_segment_subset (isOpen_U A) (show segment ℝ (x : ℂ) (x : ℂ) ⊆ U A by
      rw [segment_same]; exact Set.singleton_subset_iff.mpr x.prop)
    filter_upwards [h1, (isOpen_U A).eventually_mem x.prop] with u hu1 hu2
    have hpt : pt u = toU A u := by simp only [pt, dif_pos hu2, toU_of_mem hu2]
    have hseg : segment ℝ (x : ℂ) (toU A u : ℂ) ⊆ (A : Set ℂ)ᶜ := by rwa [coe_toU hu2]
    have heq : (⟨pt u, seg x (pt u)⟩ : Σ w : U A, πpath x w) = ⟨toU A u, direct x (toU A u)⟩ := by
      refine Sigma.ext hpt ?_
      rw [← hseg_eq x (toU A u) hseg]
      cases hpt
      exact HEq.rfl
    exact congrArg (fun (q : Σ w : U A, πpath x w) => T q.2) heq
  have hseg_rev_ev : ∀ (x : U A), ∀ᶠ u in 𝓝 (x : ℂ), T (seg (pt u) x) = T (direct (toU A u) x) := by
    intro x
    have h1 := eventually_segment_subset (isOpen_U A) (show segment ℝ (x : ℂ) (x : ℂ) ⊆ U A by
      rw [segment_same]; exact Set.singleton_subset_iff.mpr x.prop)
    filter_upwards [h1, (isOpen_U A).eventually_mem x.prop] with u hu1 hu2
    have hpt : pt u = toU A u := by simp only [pt, dif_pos hu2, toU_of_mem hu2]
    have hseg : segment ℝ (toU A u : ℂ) (x : ℂ) ⊆ (A : Set ℂ)ᶜ := by rw [coe_toU hu2, segment_symm]; exact hu1
    have heq : (⟨pt u, seg (pt u) x⟩ : Σ w : U A, πpath w x) = ⟨toU A u, direct (toU A u) x⟩ := by
      refine Sigma.ext hpt ?_
      rw [← hseg_eq (toU A u) x hseg]
      cases hpt
      exact HEq.rfl
    exact congrArg (fun (q : Σ w : U A, πpath w x) => T q.2) heq
  let sys : System A I := {
    T := @T
    refl := hTrefl
    trans := @hTtrans
    analytic := fun x i j => (hTana x i j).congr (by
      filter_upwards [hseg_fwd_ev x] with u hu
      exact congrFun (congrFun hu i) j)
    analytic_rev := fun x i j => (hTanarev x i j).congr (by
      filter_upwards [hseg_rev_ev x] with u hu
      exact congrFun (congrFun hu i) j)
  }
  have hchain : Chain R δ t z :=
    ⟨fun hi => ⟨(hzcore _ hi).1, fun ha => (hzcore _ hi).2 _ ha⟩,
     fun hi => (hzdist _ hi).trans (min_le_left _ _)⟩
  have hTedge' : ∀ {x y : U A}, Edge (Real.exp (X^20)) x y → MatSmall (m / X^20) (sys.T (direct x y)) := by
    intro x y he
    rw [← hseg_eq x y (hseg_edge _ x y he)]
    exact hTedge x y ⟨⟨he.source.norm_le, fun a ha => he.source.le_dist ha⟩,
      ⟨he.target.norm_le, fun a ha => he.target.le_dist ha⟩,
      fun a ha => he.left ha, fun a ha => he.right ha⟩
  have hmod := hX m hm hGeo sys z hchain a b hIcard hTedge' ha hb
  have hwalk : ∀ (n : ℕ) (v : ℕ → U A),
      (∀ i ≤ n, InCore R (v i)) → (∀ i < n, dist (v i) (v (i+1)) ≤ 1 / (2 * R)) →
      Nat.rec (motive := fun n => (v : ℕ → U A) → Path.Homotopic.Quotient (v 0) (v n))
        (fun v => .refl (v 0))
        (fun n w v => (seg (v 0) (v 1)).trans (w (fun i => v (i+1)))) n v = path n v := by
    intro n
    induction n with
    | zero => intro v _ _; rfl
    | succ n ih =>
      intro v hv hd
      dsimp only [path]
      have hseg01 : segment ℝ (v 0 : ℂ) (v 1 : ℂ) ⊆ (A : Set ℂ)ᶜ := by
        intro w hw haA
        have hda : 1 / R ≤ dist (v 0 : ℂ) w := (hv 0 (Nat.zero_le _)).le_dist haA
        have hdw : dist (v 0 : ℂ) w ≤ dist (v 0 : ℂ) (v 1 : ℂ) := by
          obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
          rw [dist_eq_norm, dist_eq_norm]
          have : (v 0 : ℂ) - (s • (v 0 : ℂ) + t • (v 1 : ℂ)) = t • ((v 0 : ℂ) - (v 1 : ℂ)) := by
            have hs' : s = 1 - t := by linarith
            rw [hs', sub_smul, one_smul, smul_sub]; abel
          rw [this, norm_smul, Real.norm_of_nonneg ht]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        have hd01 : dist (v 0 : ℂ) (v 1 : ℂ) ≤ 1 / (2 * R) := hd 0 (Nat.zero_lt_succ _)
        linarith [show 1 / (2 * R) < 1 / R by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith]
      rw [hseg_eq (v 0) (v 1) hseg01]
      congr 1
      exact ih (fun i => v (i+1)) (fun i hi => hv (i+1) (Nat.succ_le_succ hi))
        (fun i hi => hd (i+1) (Nat.succ_lt_succ hi))
  have hwalk_eq : Nat.rec (motive := fun n => (v : ℕ → U A) → Path.Homotopic.Quotient (v 0) (v n))
      (fun v => .refl (v 0))
      (fun n w v => (seg (v 0) (v 1)).trans (w (fun i => v (i+1)))) t z = path t z :=
    hwalk t z (fun i hi => hchain.inCore hi) (fun i hi => (hzdist i hi).trans (min_le_right _ _))
  have hjet_fwd : ∀ (n : ℕ) (x : U A),
      (Matrix.of fun (i j : I × Fin n) => PowerSeries.coeff i.2
        ((PowerSeries.mk fun r => iteratedDeriv r (fun u => T (seg x (pt u)) i.1 j.1) (x : ℂ) / r.factorial) *
          PowerSeries.X ^ (j.2 : ℕ))) = jetMat n (sys.H x) := by
    intro n x
    ext i j
    simp only [jetMat, System.H, Matrix.of_apply]
    apply congrArg (PowerSeries.coeff (i.2 : ℕ))
    apply congrArg (· * PowerSeries.X ^ (j.2 : ℕ))
    ext r
    simp only [PowerSeries.coeff_mk, coeff_taylorSeries]
    rw [Filter.EventuallyEq.iteratedDeriv_eq r (by
      filter_upwards [hseg_fwd_ev x] with u hu
      exact congrFun (congrFun hu i.1) j.1)]
  have hjet_rev : ∀ (n : ℕ) (x : U A),
      (Matrix.of fun (i j : I × Fin n) => PowerSeries.coeff i.2
        ((PowerSeries.mk fun r => iteratedDeriv r (fun u => T (seg (pt u) x) i.1 j.1) (x : ℂ) / r.factorial) *
          PowerSeries.X ^ (j.2 : ℕ))) = jetMat n (sys.I x) := by
    intro n x
    ext i j
    simp only [jetMat, System.I, Matrix.of_apply]
    apply congrArg (PowerSeries.coeff (i.2 : ℕ))
    apply congrArg (· * PowerSeries.X ^ (j.2 : ℕ))
    ext r
    simp only [PowerSeries.coeff_mk, coeff_taylorSeries]
    rw [Filter.EventuallyEq.iteratedDeriv_eq r (by
      filter_upwards [hseg_rev_ev x] with u hu
      exact congrFun (congrFun hu i.1) j.1)]
  have hF_eq : (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
      ((Matrix.of fun (i j : I × Fin m) => PowerSeries.coeff i.2
        ((PowerSeries.mk fun r => iteratedDeriv r (fun u => T (seg (pt u) (z t)) i.1 j.1) (z t : ℂ) / r.factorial) *
          PowerSeries.X ^ (j.2 : ℕ))) *
       ((1 : Matrix I I ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
       (Matrix.of fun (i j : I × Fin (len m t)) => PowerSeries.coeff i.2
        ((PowerSeries.mk fun r => iteratedDeriv r (fun u => T (seg (z 0) (pt u)) i.1 j.1) (z 0 : ℂ) / r.factorial) *
          PowerSeries.X ^ (j.2 : ℕ)))) *
      (a ⊗ₖ (1 : Matrix (Fin (len m t)) (Fin (len m t)) ℂ)) = sys.fullG m t z a b := by
    rw [hjet_rev m (z t), hjet_fwd (len m t) (z 0)]
    rfl
  have hshort_imp : ∀ {y : U A} {j : ℕ} {p : πpath (z 0) y}, Short (4 * R) j p →
      ∀ P : ∀ {y : U A}, ℕ → Path.Homotopic.Quotient (z 0) y → Prop,
      ((‖(z 0 : ℂ)‖ ≤ 4 * R ∧ ∀ a ∈ A, 1 / (4 * R) ≤ dist (z 0 : ℂ) a) → P 0 (.refl _)) →
      (∀ {j : ℕ} {x y : U A} {q : Path.Homotopic.Quotient (z 0) x},
        P j q →
        ((‖(x : ℂ)‖ ≤ 4 * R ∧ ∀ a ∈ A, 1 / (4 * R) ≤ dist (x : ℂ) a) ∧
         (‖(y : ℂ)‖ ≤ 4 * R ∧ ∀ a ∈ A, 1 / (4 * R) ≤ dist (y : ℂ) a) ∧
         (∀ a ∈ A, dist x y ≤ dist (x : ℂ) a / 2) ∧
         (∀ a ∈ A, dist x y ≤ dist (y : ℂ) a / 2)) →
        P (j + 1) (q.trans (seg x y))) →
      P j p := by
    intro y j p hp P h0 hstep
    induction hp with
    | refl hx => exact h0 ⟨hx.norm_le, fun a ha => hx.le_dist ha⟩
    | @step n y' z' q hq he ih =>
      rw [← hseg_eq y' z' (hseg_edge _ y' z' he)]
      exact hstep ih ⟨⟨he.source.norm_le, fun a ha => he.source.le_dist ha⟩,
        ⟨he.target.norm_le, fun a ha => he.target.le_dist ha⟩,
        fun a ha => he.left ha, fun a ha => he.right ha⟩
  rcases hmod with ⟨hFsm, hFcut, M, hMmem, hMsm, hMcut, E, hErk, hEsm⟩
  rw [hwalk_eq]
  have hlen_eq : ∀ n, Nat.rec (motive := fun _ => ℕ) m (fun _ v => 2 * v) n = len m n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => exact congrArg (2 * ·) ih
  have hmul_heq : ∀ {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
      (A : Matrix (Fin m) (Fin a) ℂ) (A' : Matrix (Fin m) (Fin a') ℂ)
      (B : Matrix (Fin a) (Fin b) ℂ) (B' : Matrix (Fin a') (Fin b') ℂ),
      HEq A A' → HEq B B' → HEq (A * B) (A' * B') := by
    rintro _ _ _ _ rfl rfl _ _ _ _ hA hB
    cases eq_of_heq hA; cases eq_of_heq hB; exact HEq.rfl
  have hshift_heq : ∀ {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (d : ℂ),
      HEq (Matrix.of fun (i : Fin a) (j : Fin b) => (Polynomial.taylor d (Polynomial.X ^ (j : ℕ))).coeff i)
          (translateMat a' b' d) := by
    rintro _ _ _ _ rfl rfl d; exact HEq.rfl
  have htau_heq : ∀ (n : ℕ) (v : ℕ → ℂ),
      HEq (Nat.rec (motive := fun n => (ℕ → ℂ) → Matrix (Fin m) (Fin (Nat.rec (motive := fun _ => ℕ) m (fun _ v => 2 * v) n)) ℂ)
        (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ))
        (fun n w v => w (fun i => v (i + 1)) *
          (Matrix.of fun (i : Fin (Nat.rec (motive := fun _ => ℕ) m (fun _ v => 2 * v) n))
              (j : Fin (Nat.rec (motive := fun _ => ℕ) m (fun _ v => 2 * v) (n + 1))) =>
            (Polynomial.taylor (v 1 - v 0) (Polynomial.X ^ (j : ℕ))).coeff i))
        n v) (tau m n v) := by
    intro n
    induction n with
    | zero => intro v; exact HEq.rfl
    | succ n ih =>
      intro v
      exact hmul_heq (hlen_eq n) (hlen_eq (n + 1)) _ _ _ _ (ih (fun i => v (i + 1)))
        (hshift_heq (hlen_eq n) (hlen_eq (n + 1)) (v 1 - v 0))
  let shift (l n : ℕ) (d : ℂ) : Matrix (Fin l) (Fin n) ℂ :=
    Matrix.of fun i j => (Polynomial.taylor d (Polynomial.X ^ (j : ℕ))).coeff i
  let jet (n : ℕ) (x : U A) (F : ℂ → Matrix I I ℂ) : Matrix (I × Fin n) (I × Fin n) ℂ :=
    Matrix.of fun i j => PowerSeries.coeff i.2
      ((PowerSeries.mk fun r => iteratedDeriv r (fun u => F u i.1 j.1) (x : ℂ) / r.factorial) *
       PowerSeries.X ^ (j.2 : ℕ))
  let short (p : Path.Homotopic.Quotient (z 0) (z t)) :=
    ∀ P : ∀ {y : U A}, ℕ → Path.Homotopic.Quotient (z 0) y → Prop,
    ((‖(z 0 : ℂ)‖ ≤ 4 * R ∧ ∀ a ∈ A, 1 / (4 * R) ≤ dist (z 0 : ℂ) a) → P 0 (.refl _)) →
    (∀ {j : ℕ} {x y : U A} {q : Path.Homotopic.Quotient (z 0) x},
      P j q →
      ((‖(x : ℂ)‖ ≤ 4 * R ∧ ∀ a ∈ A, 1 / (4 * R) ≤ dist (x : ℂ) a) ∧
       (‖(y : ℂ)‖ ≤ 4 * R ∧ ∀ a ∈ A, 1 / (4 * R) ≤ dist (y : ℂ) a) ∧
       (∀ a ∈ A, dist x y ≤ dist (x : ℂ) a / 2) ∧
       (∀ a ∈ A, dist x y ≤ dist (y : ℂ) a / 2)) →
      P (j + 1) (q.trans (seg x y))) → P ⌈X^20⌉₊ p
  have hbridge : ∀ (n : ℕ) (hn : n = len m t) (Tmat : Matrix (Fin m) (Fin n) ℂ)
      (hTmat : HEq Tmat (tau m t (fun i => (z i : ℂ)))),
      let F : Matrix (K × Fin m) (J × Fin n) ℂ := (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        ((jet m (z t) (fun u => T (seg (pt u) (z t))) *
         ((1 : Matrix I I ℂ) ⊗ₖ Tmat) *
         jet n (z 0) (fun u => T (seg (z 0) (pt u)))) : Matrix (I × Fin m) (I × Fin n) ℂ) *
        (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
      let W := Submodule.span ℂ {M : Matrix (K × Fin m) (J × Fin n) ℂ | ∃ g : Matrix K J ℂ,
        (∃ p, short p ∧ g = b * T p * a) ∧ ∃ h : Matrix (Fin m) (Fin n) ℂ, M = g ⊗ₖ h}
      let good (M : Matrix (K × Fin m) (J × Fin n) ℂ) :=
        (∀ i j, ‖M i j‖ ≤ Real.exp (C * m)) ∧
        (∀ i j, ‖(M * ((1 : Matrix J J ℂ) ⊗ₖ shift n m ((z 0 : ℂ) - z t)) -
          (b * T (path t z) * a) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) i j‖ ≤ Real.exp (-k * m))
      good F ∧ ∃ M ∈ W, good M ∧ ∃ E : Matrix (K × Fin m) (J × Fin n) ℂ,
        (Matrix.rank E : ℝ) ≤ Fintype.card I * (m : ℝ) / X ∧
        (∀ i j, ‖(F - M - E) i j‖ ≤ Real.exp (-X * m)) := by
    rintro _ rfl _ hTmat
    cases eq_of_heq hTmat
    refine ⟨⟨?_, ?_⟩, M, ?_, ⟨hMsm, hMcut⟩, E, hErk, ?_⟩
    · dsimp only [jet]; rw [hF_eq]; exact hFsm
    · dsimp only [jet, shift]; rw [hF_eq]; exact hFcut
    · refine Submodule.span_mono ?_ hMmem
      rintro _ ⟨g, ⟨p, hp, hg⟩, h, rfl⟩
      exact ⟨g, ⟨p, hshort_imp hp, hg⟩, h, rfl⟩
    · dsimp only [jet]; rw [hF_eq]; exact hEsm
  exact hbridge _ (hlen_eq t) _ (htau_heq t (fun i => (z i : ℂ)))

private lemma h1_part2 (A : Finset ℂ) (S : ((A : Set ℂ)ᶜ : Set ℂ) → Type)
    (T : ∀ {x y}, Path.Homotopic.Quotient x y → S x ≃ S y)
    (hTrefl : ∀ x, T (.refl x) = .refl _)
    (hTtrans : ∀ {x y z} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      T (p.trans q) = (T p).trans (T q))
    (x : ((A : Set ℂ)ᶜ : Set ℂ)) (s : S x) :
    (OMA.R_mse_511378_c2_R1_H1_R1.separationDegree A S T x s).choose ≠ ⊤ := by
  have hspec := (OMA.R_mse_511378_c2_R1_H1_R1.separationDegree A S T x s).choose_spec
  obtain ⟨F, hF1, hF0, hFana, d, B, hB, hFbnd⟩ := h1_separator_assembled T hTrefl hTtrans x s
  letI : PathConnectedSpace (U A) := isPathConnected_iff_pathConnectedSpace.mp
    (A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two))
  let pt (u : ℂ) : U A := if h : u ∈ (A : Set ℂ)ᶜ then ⟨u, h⟩ else Classical.ofNonempty
  let leg (y : U A) : Path.Homotopic.Quotient (pt 0) y :=
    .mk (PathConnectedSpace.somePath (pt 0) y)
  let seg (y w : U A) : Path.Homotopic.Quotient y w :=
    if h : segment ℝ (y : ℂ) (w : ℂ) ⊆ (A : Set ℂ)ᶜ then
      .mk { toFun := fun b => ⟨Path.segment (y : ℂ) (w : ℂ) b,
              h (Path.range_segment (y : ℂ) (w : ℂ) ▸ Set.mem_range_self b)⟩
            continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
            source' := Subtype.ext (Path.source _)
            target' := Subtype.ext (Path.target _) }
    else (leg y).symm.trans (leg w)
  have hd : d ∈ {d | ∃ F : ∀ y, S y → ℂ,
      F x s = 1 ∧ (∀ i, i ≠ s → F x i = 0) ∧
      (∀ y i, AnalyticAt ℂ (fun z => F _ (T (seg y (pt z)) i)) (y : ℂ)) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ y i, ‖F y i‖ ≤ B * (1 + ‖(y : ℂ)‖) ^ d} := by
    refine ⟨F, hF1, hF0, fun y i => ?_, B, hB, hFbnd⟩
    refine (hFana y i).congr ?_
    have h1 := eventually_segment_subset (isOpen_U A) (show segment ℝ (y : ℂ) (y : ℂ) ⊆ U A by
      rw [segment_same]; exact Set.singleton_subset_iff.mpr y.prop)
    filter_upwards [h1, (isOpen_U A).eventually_mem y.prop] with z hz1 hz2
    have hpt : pt z = toU A z := by
      simp only [pt, dif_pos hz2, toU_of_mem hz2]
    have hseg : segment ℝ (y : ℂ) (toU A z : ℂ) ⊆ (A : Set ℂ)ᶜ := by
      rwa [coe_toU hz2]
    have hpath : seg y (toU A z) = direct y (toU A z) := by
      change (if h : segment ℝ (y : ℂ) (toU A z : ℂ) ⊆ (A : Set ℂ)ᶜ then _ else _) = _
      rw [dif_pos hseg, direct_eq hseg]
      rfl
    have heq : (⟨toU A z, direct y (toU A z)⟩ : Σ w : U A, πpath y w) = ⟨pt z, seg y (pt z)⟩ := by
      refine Sigma.ext hpt.symm ?_
      rw [← hpath]
      cases hpt
      exact HEq.rfl
    exact congrArg (fun (q : Σ w : U A, πpath y w) => F q.1 (T q.2 i)) heq
  intro htop
  have hle := hspec.1 d hd
  rw [htop] at hle
  exact absurd hle (by simp)

end BridgeH1

theorem OMA.solution : OMA.R_mse_511378_c2_R1_H1_R1.H1 :=
  ⟨h1_part1, fun A S T h1 h2 x s => h1_part2 A S T h1 h2 x s⟩
