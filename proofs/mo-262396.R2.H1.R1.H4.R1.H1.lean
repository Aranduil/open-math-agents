import OMAReductions.R_mo_262396_R2_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm
-- Adapted from OpenAI math (https://github.com/openai/math),
-- commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
-- Copyright OpenAI, licensed under the Apache License, Version 2.0
-- (http://www.apache.org/licenses/LICENSE-2.0).

private lemma ite_eq_left {α : Sort*} {c : Prop} {dec : Decidable c} {a b : α} (h : c) :
    @ite α c dec a b = a := @if_pos c dec h α a b
private lemma ite_eq_right {α : Sort*} {c : Prop} {dec : Decidable c} {a b : α} (h : ¬ c) :
    @ite α c dec a b = b := @if_neg c dec h α a b
private lemma dite_eq_left {α : Sort*} {c : Prop} {dec : Decidable c} {t : c → α} {e : ¬ c → α} (h : c) :
    @dite α c dec t e = t h := @dif_pos c dec h α t e
private lemma dite_eq_right {α : Sort*} {c : Prop} {dec : Decidable c} {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    @dite α c dec t e = e h := @dif_neg c dec h α t e

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic ===
section



section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property

lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)

lemma angular_univ : angular Set.univ = ENNReal.ofReal Real.pi := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe .univ,
    Set.preimage_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_two]
  simp [Plane, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

lemma angular_real_univ : angular.real Set.univ = Real.pi := by
  rw [Measure.real, angular_univ, ENNReal.toReal_ofReal Real.pi_pos.le]

lemma angular_pos {s : Set Plane} (hs : IsOpen s) {x : Plane} (hx : x ∈ s)
    (hx' : ‖x‖ = 1) : 0 < angular s := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs.measurableSet,
    smul_eq_mul]
  exact ENNReal.mul_pos (by simp) ((hs.preimage continuous_subtype_val).measure_pos _
    ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx'⟩, hx⟩).ne'

lemma angular_apply {s : Set Plane} (hs : MeasurableSet s) :
    angular s = volume (Set.Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere 0 1)) := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' volume (measurable_subtype_coe hs), smul_eq_mul,
    Set.image_preimage_eq_inter_range, Subtype.range_val, ← mul_assoc]
  simp [Plane]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

lemma measurePreserving_angular (g : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving g angular angular := by
  have hg := g.measurePreserving.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, angular_apply (hg hs), angular_apply hs,
    ← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • (s ∩ _))]
  congr 1
  ext x
  rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨hy, by simpa using hy'⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨r, hr, y, h, e⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    exact ⟨_, hr, _, by simpa using h, g.injective (by rwa [map_smul])⟩

private lemma angular_real_strip_fst {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |x 0| ≤ a} ≤ 4 * a := by
  rw [Measure.real, angular_apply (measurableSet_le (by fun_prop) measurable_const)]
  let b : Fin 2 → ℝ := ![a, 1]
  have mbox : MeasurableSet (Set.univ.pi fun i => Set.Icc (-b i) (b i)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [show 4 * a = (a - -a) * (1 - -1) by ring]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (by norm_num)) ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Icc (-b i) (b i) : Set Plane) := by
      apply measure_mono
      intro x hx
      obtain ⟨r, ⟨hr, hr'⟩, y, ⟨hy, hy'⟩, rfl⟩ := Set.mem_smul.mp hx
      intro i _
      change -(b i) ≤ (r • y) i ∧ _
      rw [← abs_le, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      refine (mul_le_of_le_one_left (abs_nonneg _) hr'.le).trans ?_
      fin_cases i
      · exact hy
      · exact (y.norm_apply_le _).trans_eq (mem_sphere_zero_iff_norm.mp hy')
    _ = _ := by
      rw [(PiLp.volume_preserving_ofLp _).measure_preimage mbox.nullMeasurableSet, volume_pi_pi,
        Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]
      rfl

lemma angular_real_strip_le {v : Plane} (hv : 1 ≤ ‖v‖) {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |⟪v, x⟫| ≤ a} ≤ 4 * a := by
  let w : Plane := EuclideanSpace.single 0 ‖v‖
  let g := (ℝ ∙ (w - v))ᗮ.reflection
  have hg : g w = v := Submodule.reflection_sub (by simp [w])
  rw [← (measurePreserving_angular g).measureReal_preimage
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet]
  refine le_trans (measureReal_mono ?_) (angular_real_strip_fst ha)
  intro x hx
  change |⟪v, g x⟫| ≤ a at hx
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_
  rw [← hg, LinearIsometryEquiv.inner_map_map] at hx
  simpa [w, EuclideanSpace.inner_single_left, abs_mul] using hx

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Cell ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View

variable {E X : Type} {V : View Plane E} {x : E → X}

lemma holdsOn_hull_iff {s : Finset Plane} :
    V.center.HoldsOn (Cell.hull s) x ↔ V.center.HoldsOn s x :=
  ⟨fun h => h.subset (fun _ => Cell.mem_hull), fun h => h.insert_zero.convexHull⟩

lemma holdsOn_vertices_iff {K : Cell} :
    V.HoldsOn K.vertices x ↔ V.HoldsOn K x := by
  refine ⟨fun h => ?_, fun h => h.subset K.vertices_subset⟩
  simpa only [K.convexHull_vertices] using h.convexHull

lemma holdsOn_seg_iff {s : Plane} :
    V.center.HoldsOn (Cell.seg s) x ↔ V.center.Holds s x := by
  rw [Cell.seg, holdsOn_hull_iff]
  simp [HoldsOn]

lemma holdsOn_sup_iff {K L : Cell} :
    V.HoldsOn (↑(K ⊔ L : Cell)) x ↔ V.HoldsOn K x ∧ V.HoldsOn L x :=
  ⟨fun h => ⟨h.subset (show K ≤ _ from le_sup_left), h.subset (show L ≤ _ from le_sup_right)⟩,
   fun h => (h.1.union h.2).convexHull⟩

lemma holdsOn_zero (V : View Plane E) (x : E → X) : V.center.HoldsOn (0 : Cell) x := by
  rintro s (h : s = 0)
  subst s
  exact V.holds_zero _

lemma holdsOn_of_copies {s : Finset Plane} (h : copies s x ≤ V.center) :
    V.center.HoldsOn (Cell.hull s) x :=
  holdsOn_hull_iff.mpr (fun _ hs => .actual (fun _ _ ht => h ht hs))

lemma holdsOn_copies (s : Finset Plane) (x : E → X) :
    (copies s x).center.HoldsOn (Cell.hull s) x :=
  holdsOn_of_copies le_sup_left

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.ReadEquiv ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Shares

variable {E F G H : Type} [AddCommGroup G] [AddCommGroup H]


def mapBase {ι : Type} (f : F → E) {x : E → G} :
    Shares ι (x ∘ f) → Shares ι x :=
  fun a => ⟨f a.base, a.part, a.sum_part⟩

@[simp] lemma mapBase_base {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).base = f a.base := rfl

@[simp] lemma mapBase_part {ι : Type} (f : F → E) {x : E → G} (a : Shares ι (x ∘ f)) :
    (mapBase f a).part = a.part := rfl

lemma mapBase_surjective {ι : Type} {f : F → E} (hf : Function.Surjective f) (x : E → G) :
    Function.Surjective (mapBase f : _ → Shares ι x) := by
  rintro ⟨e, p, hp⟩
  obtain ⟨a, rfl⟩ := hf e
  exact ⟨⟨a, p, hp⟩, rfl⟩


def swap (ι κ : Type) (x : E → G) (y : E → H) :
    Shares κ (fun a : Shares ι x => y a.base) ≃
      Shares ι (fun a : Shares κ y => x a.base) where
  toFun a := ⟨⟨a.base.base, a.part, a.sum_part⟩, a.base.part, a.base.sum_part⟩
  invFun b := ⟨⟨b.base.base, b.part, b.sum_part⟩, b.base.part, b.base.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl


def prod (ι : Type) (x : E → G) (F : Type) :
    Shares ι (fun e : E × F => x e.1) ≃ Shares ι x × F where
  toFun a := (⟨a.base.1, a.part, a.sum_part⟩, a.base.2)
  invFun b := ⟨(b.1.base, b.2), b.1.part, b.1.sum_part⟩
  left_inv _ := rfl
  right_inv _ := rfl


def subtract {ι : Type} [Finite ι] {x : E → G}
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e) :
    Shares ι x ≃ E × Shares ι (fun _ : Unit => (0 : G)) where
  toFun a := (a.base, ⟨(), fun i => a.part i - u i a.base, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, a.sum_part, hu, sub_self]⟩)
  invFun b := ⟨b.1, fun i => b.2.part i + u i b.1, by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, ← finsum_eq_sum_of_fintype,
      ← finsum_eq_sum_of_fintype, b.2.sum_part, hu, zero_add]⟩
  left_inv a := Shares.ext rfl (funext fun i => sub_add_cancel ..)
  right_inv b := Prod.ext rfl (Shares.ext rfl (funext fun i => add_sub_cancel_right ..))

end Shares

namespace View

variable {ι κ E F G H : Type} [Finite ι] [Finite κ] [AddCommGroup G] [AddCommGroup H]

lemma read_comap (f : F → E) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V.comap f).read (x ∘ f) s = (V.read x s).comap (Shares.mapBase f) := rfl

lemma read_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    (V.read x s).read (fun a => y a.base) t =
      ((V.read y t).read (fun b => x b.base) s).comap (Shares.swap ι κ x y) := by
  apply View.ext; intro _ _ _
  simp only [rel_read, rel_comap]
  exact ⟨fun ⟨⟨h, hx⟩, hy⟩ => ⟨⟨h, hy⟩, hx⟩, fun ⟨⟨h, hy⟩, hx⟩ => ⟨⟨h, hx⟩, hy⟩⟩

lemma read_prod (V : View Plane E) (W : View Plane F) (x : E → G)
    (s : ι → Finset Plane) :
    (V.prod W).read (fun a => x a.1) s =
      ((V.read x s).prod W).comap (Shares.prod ι x F) := by
  apply View.ext; intro _ _ _
  simp only [rel_read, rel_prod, rel_comap]
  exact ⟨fun ⟨⟨h, w⟩, hx⟩ => ⟨⟨h, hx⟩, w⟩, fun ⟨⟨h, hx⟩, w⟩ => ⟨⟨h, w⟩, hx⟩⟩

lemma read_subtract (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    V.read x s =
      (V.prod ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)).comap (Shares.subtract u hu) := by
  apply View.ext; intro t a b
  simp only [rel_read, rel_prod, rel_comap, rel_bot, true_and]
  constructor
  · rintro ⟨hV, ha, ht⟩
    refine ⟨hV, ?_, fun i hi => congrArg₂ (· - ·) (ht i hi) (h i t hi hV)⟩
    rintro rfl
    exact funext fun i => congrArg₂ (· - ·) (congrFun (ha rfl) i) (h₀ i hV)
  · rintro ⟨hV, ha, ht⟩
    change V.rel t a.base b.base at hV
    refine ⟨hV, ?_, ?_⟩
    · rintro rfl
      funext i
      have e : a.part i - u i a.base = b.part i - u i b.base := congrFun (ha rfl) i
      rw [h₀ i hV] at e
      exact sub_left_inj.mp e
    · intro i hi
      have e : a.part i - u i a.base = b.part i - u i b.base := ht i hi
      rw [h i t hi hV] at e
      exact sub_left_inj.mp e

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Kernel ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {I J G X : Type} [Fintype I] [Fintype J] [Fintype X]

open scoped Classical in

structure Kernel (F : Type) [Field F]
    (L : I → X → G) (M : J → X → G) (n m : ℕ) where
  center (t : F) (x : Fin n → X) (y : Fin m → X) (u : Fin n → X) : F
  old (t : F) (lx : Fin n → G) (ly : Fin m → G) (o : Fin n → G) : F
  added (t : F) (my : Fin m → G) (p : Fin n → G) : F
  poly (x u : Fin n → X) (o : I → Fin n → G) (p : J → Fin n → G) : Polynomial F
  eval (x u o p) {t : F} (ht : t ≠ 0) :
    (poly x u o p).eval t = ∑ y, center t x y u *
      ((∏ i, old t (L i ∘ x) (L i ∘ y) (o i)) *
        (∏ j, added t (M j ∘ y) (p j)))
  at_zero (x u o p) :
    (poly x u o p).eval 0 =
      if (∀ i, L i ∘ u = o i) ∧ (∀ j, M j ∘ x = p j) then 1 else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LinearView ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {S : Type}


def observe {X I G : Type} [Finite I] (s : I → S) (L : I → X → G) : View S X :=
  View.join (fun i => View.copy (s i) (L i))


def LinearView {A G : Type} [Fintype A] [AddCommGroup G] (U : View S (A → G)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → S) (L : I → (A → G) → G),
    (∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a) ∧ U = observe s L

variable [Zero S] {K : Type} [Field K] {W : Finset S → ℝ}


def Bound (p : Price W (trivAV K)) (G : Type) [AddCommGroup G] [Finite G] : Prop :=
  ∀ ⦃E A : Type⦄ [Finite E] [Fintype A] (V : View S E) (T : E → K)
    (x : E → A → G) (U U' : View S (A → G)),
    LinearView U → LinearView U' → V.Has 0 x → U.comap x ≤ V →
    p.cost (V ⊔ U'.comap x) T ≤ p.cost V T + ↑(p.center (U ⊔ U') - p.center U)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking ===
section


noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e : ℕ} [Fact q.Prime]


section Naturality

variable {R S : Type} [CommRing R] [CommRing S]
open WittVector (truncate truncate_surjective)

private def via (g : WittVector q R →+* S) (f : (TruncatedWittVector q e) R → S)
    (h : ∀ x, f (truncate e x) = g x) : (TruncatedWittVector q e) R →+* S where
  toFun := f
  map_zero' := by rw [← map_zero (truncate e (R := R)), h, map_zero]
  map_one' := by rw [← map_one (truncate e (R := R)), h, map_one]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_add, h, h, h, map_add]
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_mul, h, h, h, map_mul]


def map (f : R →+* S) : (TruncatedWittVector q e) R →+* (TruncatedWittVector q e) S :=
  via ((truncate e).comp (WittVector.map f))
    (fun x => .mk q (fun i => f (x.coeff i))) (by intro x; ext; simp)

@[simp]
theorem coeff_map (f : R →+* S) (x : (TruncatedWittVector q e) R) (i) :
    (map f x).coeff i = f (x.coeff i) := by rfl

private theorem pow_zero [CharP R q] : (q : (TruncatedWittVector q e) R) ^ e = 0 := by
  rw [← map_natCast (truncate e), ← map_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun _ h => WittVector.coeff_p_pow_eq_zero _ _ h.ne

variable (q e) in

def teich : R →*₀ (TruncatedWittVector q e) R where
  toFun x := truncate e (WittVector.teichmuller q x)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp

@[simp]
theorem map_teich (f : R →+* S) (x : R) :
    map f (teich q e x) = teich q e (f x) := by
  change map _ (truncate _ (WittVector.teichmuller _ x)) =
    truncate _ (WittVector.teichmuller _ _)
  rw [← WittVector.map_teichmuller]
  ext
  simp only [coeff_map, WittVector.coeff_truncate, WittVector.map_coeff]

end Naturality



section Approximation

variable {R ι : Type} [CommRing R] [CharP R q] [PerfectRing R q] [Algebra (ZMod q) R]
variable (b : Module.Basis ι (ZMod q) R)
open WittVector (teichmuller constantCoeff truncate)


private theorem approxStep [Fintype ι] (x : WittVector q R) :
    ∃ (a : ι → ℕ) (y : WittVector q R), x = (∑ i, a i * teichmuller q (b i)) + q * y := by
  let z := constantCoeff x
  let a i := (b.repr z i).val
  have lift (i) : (a i : R) = algebraMap (ZMod q) R (b.repr z i) := by
    rw [← map_natCast (algebraMap (ZMod q) R)]
    congr 1
    exact ZMod.natCast_zmod_val _
  use a
  have : (q : WittVector q R) ∣ x - ∑ i, a i * teichmuller q (b i) := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_mul, map_natCast, lift]
    change z = ∑ i, _ * b i
    simp_rw [← Algebra.smul_def]
    exact (b.sum_repr z).symm
  obtain ⟨y, hy⟩ := this
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩

private theorem approx [Fintype ι] (x : WittVector q R) (d : ℕ) :
    ∃ (a : ι → ℕ) (y : WittVector q R),
      x = (∑ i, a i * teichmuller q (b i)) + (q : WittVector q R) ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0, x, by simp⟩
  | succ d ih =>
    obtain ⟨a, y, rfl⟩ := approxStep b x
    obtain ⟨a', z, rfl⟩ := ih y
    refine ⟨fun i => a i + q * a' i, z, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, mul_add, ← add_assoc, ← mul_assoc, pow_succ']

include b in
variable (e) in

private theorem exists_pack_surjective [Finite ι] :
    ∃ f : (ι → ZMod (q ^ e)) →+ (TruncatedWittVector q e) R, Function.Surjective f := by
  let := Fintype.ofFinite ι
  let c : ZMod (q ^ e) →+* (TruncatedWittVector q e) R :=
    ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow, pow_zero])) _
  refine ⟨{ toFun := fun a => ∑ i, c (a i) * teich q e (b i)
            map_zero' := by simp
            map_add' := by simp [add_mul, Finset.sum_add_distrib] }, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective q e R x
  obtain ⟨a, y, rfl⟩ := approx b x e
  refine ⟨fun i => a i, ?_⟩
  change (∑ i, c (a i) * teich q e (b i)) = _
  simp only [map_natCast, map_add, map_sum, map_mul, map_pow, pow_zero, zero_mul, add_zero]
  rfl

end Approximation

variable (q e) in

theorem galois_pack {n : ℕ} (hn : n ≠ 0) :
    Nonempty ((Fin n → ZMod (q ^ e)) ≃+ (TruncatedWittVector q e) (GaloisField q n)) := by
  let := Fintype.ofFinite (GaloisField q n)
  obtain ⟨f, hf⟩ := exists_pack_surjective e
    (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hn))
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hf, ?_⟩)⟩
  rw [TruncatedWittVector.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hn, pow_right_comm]




structure Grid (q : ℕ) [Fact q.Prime] (e n : ℕ) (F : Type) [Field F] where
  
  grid : Finset F
  card : grid.card = q ^ n
  unit_pow : ∀ {x y}, x ∈ grid → y ∈ grid → x ≠ y → (x - y) ^ (q ^ n - 1) = 1
  
  enc : (Fin n → ZMod (q ^ e)) →+ TruncatedWittVector q e F
  injective : Function.Injective enc
  inside : ∀ x i, (enc x).coeff i ∈ grid
  covers : ∀ y : TruncatedWittVector q e F, (∀ i, y.coeff i ∈ grid) → y ∈ Set.range enc

variable (q e) in

theorem grid_nonempty (F : Type) [Field F] [IsAlgClosed F] [CharP F q] {n : ℕ}
    (hn : n ≠ 0) : Nonempty (Grid q e n F) := by
  classical
  let := Fintype.ofFinite (GaloisField q n)
  have card := GaloisField.card q _ hn
  rw [Nat.card_eq_fintype_card] at card
  let := ZMod.algebra F q
  let f : GaloisField q n →+* F := (IsAlgClosed.lift (R := ZMod q)).toRingHom
  obtain ⟨b⟩ := galois_pack q e hn
  refine ⟨{ grid := Finset.univ.image f
            card := ?_
            unit_pow := ?_
            enc := (map f).toAddMonoidHom.comp b.toAddMonoidHom
            injective := ?_
            inside := ?_
            covers := ?_ }⟩
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, card]
  · intro x y hx hy h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    have : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne f h)
    rw [← map_sub, ← map_pow, ← card, FiniteField.pow_card_sub_one_eq_one _ this, map_one]
  · intro x y h
    change map f (b x) = map f (b y) at h
    apply b.injective
    ext i
    apply f.injective
    rw [← coeff_map, h, coeff_map]
  · intro x i
    change (map f (b x)).coeff i ∈ _
    rw [coeff_map]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    choose x hx using hy
    refine ⟨b.symm (.mk q x), ?_⟩
    change map f (b _) = y
    rw [AddEquiv.apply_symm_apply]
    ext i
    rw [coeff_map, TruncatedWittVector.coeff_mk, hx]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic ===
section





noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}



section transport

variable {V : Bose S L' Y}


lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h

lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h

end transport

lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)

lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps

lemma Embeds.tapped {e : X → Y} (h : T.Embeds U e) (hx : T.Tapped x f) :
    U.Tapped (Signal.rename e x) f :=
  ⟨hx.1, fun _ ha => h.taps (hx.2 _ ha)⟩

lemma Taps.map (hx : T.Taps x a) (φ : R →+* S) :
    (T.map φ).Taps (Signal.map φ x) a := by
  refine hx.transport _ (fun i => Taps.tap (T := T.map φ) i) (fun u => ?_) (fun hz => ?_)
  · rw [Signal.map_var]
    exact Taps.row (T := T.map φ) u
  · rw [Signal.map_C]
    exact .has fun _ _ hr => congrArg φ (hz hr)

lemma Read.map (hx : T.Read x f) (φ : R →+* S) :
    (T.map φ).Read (Signal.map φ x) f :=
  hx.transport (Signal.map φ).toAddMonoidHom fun h => h.map φ

lemma Taps.comap (hx : T.Taps x a) (c : L' → L) :
    (T.comap c).Taps (Signal.comap c x) a := by
  refine hx.transport (Signal.comap c).toRingHom
    (fun i => Taps.tap (T := T.comap c) i) (fun u => Taps.row (T := T.comap c) u)
    (fun {z s} hz => ?_)
  change (T.comap c).Taps (Signal.C (z ∘ c)) _
  exact .has fun _ _ hr => hz ⟨hr.1, fun e => congrArg c (hr.2 e)⟩

lemma Read.comap (hx : T.Read x f) (c : L' → L) :
    (T.comap c).Read (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toAddMonoidHom fun h => h.comap c



lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i

lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap

lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)

lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i

lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i

section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)

lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)

lemma taps_addTaps (j : J) : (T.addTaps b z).Taps (z j) (b j) :=
  Taps.tap (T := T.addTaps b z) (Sum.inr j)

end

lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j

lemma embeds_setLabel {V : View Plane L} (h : T.label.center ≤ V.center) :
    T.Embeds (T.setLabel V) id :=
  embeds_id h rfl fun i => Taps.tap (T := T.setLabel V) i



lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)

lemma Taps.smul (hx : T.Taps x a) (r : R) : T.Taps (r • x) a := by
  have h : T.Taps (algebraMap R (Signal R L X) r) ⟨a.site, 0⟩ :=
    Taps.has (z := fun _ => r) (fun _ _ _ => rfl)
  rw [Algebra.smul_def]
  simpa only [zero_add] using Taps.mul (b := a.b) h hx

lemma Taps.neg (hx : T.Taps x a) : T.Taps (-x) a := by
  simpa using hx.smul (-1 : R)

lemma Taps.sub (hx : T.Taps x a) (hy : T.Taps y a) : T.Taps (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Taps.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Taps (z i) a) : T.Taps (∑ i ∈ s, z i) a :=
  Finset.sum_induction _ (fun x => T.Taps x a) (fun _ _ => Taps.add) (.zero _) h

lemma Taps.lin {ι : Type} [Fintype ι] (c : ι → R) {z : ι → Signal R L X}
    (h : ∀ i, T.Taps (z i) a) : T.Taps (Signal.lin c z) a :=
  Taps.sum fun _ _ => (h _).smul _

lemma Read.smul (hx : T.Read x f) (r : R) : T.Read (r • x) f :=
  hx.transport (DistribSMul.toAddMonoidHom _ r) fun h => h.smul r

lemma Read.neg (hx : T.Read x f) : T.Read (-x) f := by
  simpa using hx.smul (-1 : R)

lemma Read.sub (hx : T.Read x f) (hy : T.Read y g) : T.Read (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff ===
section





noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]

open Graded

variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)

theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl

lemma map_map (φ : R →+* S) (ψ : S →+* S') :
    (T.map φ).map ψ = T.map (ψ.comp φ) :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_map ..)

lemma map_id : T.map (RingHom.id R) = T :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_id ..)

@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]

lemma powers_single (i : T.I) (n : ℕ) :
    T.powers (Finsupp.single i n) = T.tap i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma powers_add (d e : T.I →₀ ℕ) : T.powers (d + e) = T.powers d * T.powers e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]

lemma powers_comap {L' : Type} (f : L' → L) (d : T.I →₀ ℕ) :
    (T.comap f).powers d = Signal.comap f (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]

lemma powers_addRows {Y : Type} (r : Y → Pair) (d : T.I →₀ ℕ) :
    (T.addRows r).powers d = Signal.rename Sum.inl (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]

lemma map_addRows {Y : Type} (r : Y → Pair) (φ : R →+* S) :
    (T.addRows r).map φ = (T.map φ).addRows r :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <| funext fun _ => Signal.map_rename ..)

variable (t : ℝ)

lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl

lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]

variable [Finite L] [Finite X]


lemma press_map (T : Bose R L X) (φ : R →+* S) (P : Pricing S K) (t : ℝ)
    (w : BoseWeight K L X) :
    (T.map φ).press P t w = T.press (P.comp φ) t w :=
  congrArg (fun U : Bose K L X => (U.graded t w).pressure P.price) (T.map_map φ P.map)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftBasic ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

variable {σ τ ρ R : Type*} [CommRing R] [Finite σ]

lemma subst_rename (e : σ → τ) {a : τ → MvPowerSeries ρ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) : subst a (rename e f) = subst (a ∘ e) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) ha]
  congr 1
  funext i
  exact subst_X ha _

lemma subst_rename_of_eq (e : σ → τ) {a : τ → MvPowerSeries τ R} (ha : HasSubst a)
    (h : ∀ i, a (e i) = X (e i)) (f : MvPowerSeries σ R) :
    subst a (rename e f) = rename e f := by
  have he : a ∘ e = X ∘ e := funext h
  rw [subst_rename e ha, he, rename_eq_subst]

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R S L X Y : Type} [CommRing R] [CommRing S] (z : Y → Signal R L X)

namespace Signal

lemma shift_apply (p : Signal R L (X ⊕ Y)) (l : L) :
    shift z p l = MvPolynomial.aeval (fun i => shiftVar z i l) (p l) := rfl

lemma shift_var (i : X ⊕ Y) : shift z (var i) = shiftVar z i := by
  funext l
  rw [shift_apply, var_apply, MvPolynomial.aeval_X]

lemma shift_rename (p : Signal R L X) :
    shift z (rename Sum.inl p) = rename Sum.inl p := by
  funext l
  rw [shift_apply, rename_apply, MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
  rfl

lemma map_shiftVar (φ : R →+* S) (i : X ⊕ Y) :
    map φ (shiftVar z i) = shiftVar (fun y => map φ (z y)) i := by
  cases i <;> simp [shiftVar, map_rename]

lemma map_shift (φ : R →+* S) (p : Signal R L (X ⊕ Y)) :
    map φ (shift z p) = shift (fun y => map φ (z y)) (map φ p) := by
  funext l
  rw [map_apply, shift_apply, shift_apply, map_apply]
  simp_rw [← map_shiftVar, map_apply]
  exact MvPolynomial.map_eval₂ ..

open MvPowerSeries

lemma subst_shiftVar (l : L) (p : Signal R L (X ⊕ Y)) :
    subst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (p l : MvPowerSeries _ R) =
      (↑(shift z p l) : MvPowerSeries (X ⊕ Y) R) := by
  rw [subst_coe, shift_apply]
  simpa using (MvPolynomial.comp_aeval_apply (fun i => shiftVar z i l)
    (MvPolynomial.coeToMvPowerSeries.algHom R) (p l)).symm

lemma hasSubst_shiftVar [Finite X] [Finite Y] {z : Y → Signal R L X}
    (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0) (l : L) :
    HasSubst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) := by
  refine hasSubst_of_constantCoeff_zero (fun i => ?_)
  change MvPolynomial.constantCoeff (shiftVar z i l) = 0
  cases i <;> simp [shiftVar, var_apply, Signal.rename_apply, h]

end Signal

namespace BoseWeight

lemma shift_apply (w : BoseWeight R L (X ⊕ Y)) (l : L) :
    shift z w l = MvPowerSeries.subst
      (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l) := rfl

variable {z} [Finite X] [Finite Y]
  (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)

include h

lemma shift_mul (w w' : BoseWeight R L (X ⊕ Y)) :
    shift z (w * w') = shift z w * shift z w' :=
  funext fun l => MvPowerSeries.subst_mul (Signal.hasSubst_shiftVar h l) _ _

lemma shift_rename (w : BoseWeight R L X) :
    shift z (rename Sum.inl w) = rename Sum.inl w := by
  funext l
  rw [shift_apply, rename_apply, SeriesBlocks.subst_rename_of_eq _
    (Signal.hasSubst_shiftVar h l)]
  exact fun i => MvPolynomial.coe_X _

lemma shift_neg_shift (w : BoseWeight R L (X ⊕ Y)) : shift (-z) (shift z w) = w := by
  have hn : ∀ y l, MvPolynomial.constantCoeff ((-z) y l) = 0 := by simpa
  have he (i) : Signal.shift (-z) (Signal.shiftVar z i) = Signal.var i := by
    cases i <;> simp [Signal.shiftVar, Signal.shift_var, Signal.shift_rename]
  funext l
  rw [shift_apply, shift_apply, MvPowerSeries.subst_comp_subst_apply
    (Signal.hasSubst_shiftVar h l) (Signal.hasSubst_shiftVar hn l)]
  simp only [Signal.subst_shiftVar, he, Signal.var_apply, MvPolynomial.coe_X,
    MvPowerSeries.subst_self, id_eq]

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Graded

variable {X I J : Type}


def splitTaps : Deg X (I ⊕ J) ≃+ Deg X I × (J →₀ ℕ) :=
  (AddEquiv.prodCongr (.refl _) Finsupp.sumFinsuppAddEquivProdFinsupp).trans
    AddEquiv.prodAssoc.symm

@[simp] lemma splitTaps_row (d : Deg X (I ⊕ J)) : (splitTaps d).1.1 = d.1 := rfl

@[simp] lemma splitTaps_tap (d : Deg X (I ⊕ J)) (i : I) :
    (splitTaps d).1.2 i = d.2 (.inl i) := rfl

@[simp] lemma splitTaps_new (d : Deg X (I ⊕ J)) (j : J) :
    (splitTaps d).2 j = d.2 (.inr j) := rfl

lemma splitTaps_symm (d : Deg X I × (J →₀ ℕ)) :
    splitTaps.symm d = (d.1.1, d.1.2.sumElim d.2) := rfl


def splitTap : Deg X (I ⊕ Unit) ≃+ Deg X I × ℕ :=
  splitTaps.trans (AddEquiv.prodCongr (.refl _) (Finsupp.uniqueAddEquiv ()))

@[simp] lemma splitTap_row (d : Deg X (I ⊕ Unit)) : (splitTap d).1.1 = d.1 := rfl

@[simp] lemma splitTap_tap (d : Deg X (I ⊕ Unit)) (i : I) :
    (splitTap d).1.2 i = d.2 (.inl i) := rfl

@[simp] lemma splitTap_new (d : Deg X (I ⊕ Unit)) :
    (splitTap d).2 = d.2 (.inr ()) := rfl

lemma splitTap_symm (d : Deg X I × ℕ) :
    splitTap.symm d = (d.1.1, d.1.2.sumElim (Finsupp.single () d.2)) := rfl

variable {Y : Type}


def splitRows : Deg (X ⊕ Y) I ≃+ Deg X I × (Y →₀ ℕ) :=
  (AddEquiv.prodComm.trans splitTaps).trans (.prodCongr .prodComm (.refl _))

@[simp] lemma splitRows_row (d : Deg (X ⊕ Y) I) (x : X) :
    (splitRows d).1.1 x = d.1 (.inl x) := rfl

@[simp] lemma splitRows_tap (d : Deg (X ⊕ Y) I) : (splitRows d).1.2 = d.2 := rfl

@[simp] lemma splitRows_new (d : Deg (X ⊕ Y) I) (y : Y) :
    (splitRows d).2 y = d.1 (.inr y) := rfl

lemma splitRows_symm (d : Deg X I × (Y →₀ ℕ)) :
    splitRows.symm d = (d.1.1.sumElim d.2, d.1.2) := rfl

end Graded

namespace Bose

open Graded

variable {R S L X : Type} [CommRing R] [CommRing S] (T : Bose R L X)

section
variable {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X)

lemma map_addTaps (φ : R →+* S) :
    (T.addTaps a z).map φ = (T.map φ).addTaps a (fun j => Signal.map φ (z j)) := by
  simp only [map, addTaps]
  congr 1
  funext i
  cases i <;> rfl

lemma powers_addTaps (e : T.I →₀ ℕ) (n : J →₀ ℕ) :
    (T.addTaps a z).powers (e.sumElim n) =
      T.powers e * n.prod (fun j k => z j ^ k) :=
  Finsupp.prod_sumElim ..

lemma score_addTaps (t : ℝ) (d : Deg X T.I) (n : J →₀ ℕ) :
    (T.addTaps a z).score t (splitTaps.symm (d, n)) =
      T.score t d + n.sum (fun j k => k * (a j).b) / t := by
  change
    ((d.2.sumElim n).sum (fun i k => (k : ℝ) * (Sum.elim T.loc a i).b) -
      d.1.sum (fun x k => (k : ℝ) * (T.row x).b)) / t = _
  rw [Finsupp.sum_sumElim, add_sub_right_comm, add_div]
  rfl

end

section
variable (a : Pair) (z : Signal R L X)

lemma map_addTap (φ : R →+* S) :
    (T.addTap a z).map φ = (T.map φ).addTap a (Signal.map φ z) :=
  T.map_addTaps _ _ φ

lemma powers_addTap (e : T.I →₀ ℕ) (n : ℕ) :
    (T.addTap a z).powers (e.sumElim (Finsupp.single () n)) =
      T.powers e * z ^ n := by
  unfold addTap
  rw [powers_addTaps, Finsupp.prod_single_index (by simp)]

lemma score_addTap (t : ℝ) (d : Deg X T.I) (n : ℕ) :
    (T.addTap a z).score t (splitTap.symm (d, n)) =
      T.score t d + n * a.b / t := by
  refine (T.score_addTaps (fun _ => a) (fun _ => z) t d (Finsupp.single () n)).trans ?_
  rw [Finsupp.sum_single_index (by simp)]

end

lemma score_addRows {Y : Type} (r : Y → Pair) (t : ℝ) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).score t (splitRows.symm (d, n)) =
      T.score t d - n.sum (fun y k => k * (r y).b) / t := by
  change
    (d.2.sum (fun i k => (k : ℝ) * (T.loc i).b) -
      (d.1.sumElim n).sum (fun x k => (k : ℝ) * (Sum.elim T.row r x).b)) / t = _
  rw [Finsupp.sum_sumElim, sub_add_eq_sub_sub, sub_div]
  rfl

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine ===
section




noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask)



@[simp]
lemma shift_headProfile_apply (c : ℝ) (x : Plane) :
    (M.shift c).headProfile x = M.headProfile x + c := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp

@[simp]
lemma scale_headProfile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).headProfile x = r * M.headProfile x := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp

lemma shift_sideFacet (c : ℝ) (y : M.Y) (j : Option (M.J y)) :
    (M.shift c).sideFacet y j = M.sideFacet y j + ⟨0, c⟩ := by
  cases j <;> rfl

lemma scale_sideFacet (r : ℝ) (hr : 0 < r) (y : M.Y) (j : Option (M.J y)) :
    (M.scale r hr).sideFacet y j = r • M.sideFacet y j := by
  cases j <;> rfl

@[simp]
lemma shift_sideProfile_apply (c : ℝ) (y : M.Y) (x : Plane) :
    (M.shift c).sideProfile y x = M.sideProfile y x + c := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp [shift_sideFacet]

@[simp]
lemma shift_clause_apply (c : ℝ) (k : Option M.Y) (x : Plane) :
    (M.shift c).clause k x = M.clause k x + c := by
  cases k with
  | none => exact M.shift_headProfile_apply c x
  | some y => exact M.shift_sideProfile_apply c y x

@[simp]
lemma shift_profile_apply (c : ℝ) (x : Plane) :
    (M.shift c).profile x = M.profile x + c := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp

lemma shift_row (c : ℝ) (y : M.Y) :
    (M.shift c).row y = M.row y + ⟨0, c⟩ := rfl

@[simp]
lemma scale_sideProfile_apply (r : ℝ) (hr : 0 < r) (y : M.Y) (x : Plane) :
    (M.scale r hr).sideProfile y x = r * M.sideProfile y x := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp [scale_sideFacet]

@[simp]
lemma scale_clause_apply (r : ℝ) (hr : 0 < r) (k : Option M.Y) (x : Plane) :
    (M.scale r hr).clause k x = r * M.clause k x := by
  cases k with
  | none => exact M.scale_headProfile_apply r hr x
  | some y => exact M.scale_sideProfile_apply r hr y x

@[simp]
lemma scale_profile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).profile x = r * M.profile x := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp

lemma scale_row (r : ℝ) (hr : 0 < r) (y : M.Y) :
    (M.scale r hr).row y = r • M.row y := rfl

lemma dummyProfile_apply (x : Plane) :
    M.dummyProfile x =
      M.headProfile x - M.profile x + ∑ y, (M.sideProfile y x - M.row y x) := by
  simp [dummyProfile]

@[simp]
lemma shift_dummyProfile (c : ℝ) :
    (M.shift c).dummyProfile = M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply]

@[simp]
lemma scale_dummyProfile (r : ℝ) (hr : 0 < r) :
    (M.scale r hr).dummyProfile = r • M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply, mul_add, mul_sub, Finset.mul_sum]

lemma shift_tapLoc (c : ℝ) (k : M.Tap) :
    (M.shift c).tapLoc k = M.tapLoc k + ⟨0, c⟩ := by
  cases k <;> rfl

lemma scale_tapLoc (r : ℝ) (hr : 0 < r) (k : M.Tap) :
    (M.scale r hr).tapLoc k = r • M.tapLoc k := by
  cases k <;> rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Filter Set
open scoped Topology


def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)


def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t


def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))

variable {t x : ℝ}

theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have : 0 ≤ sinh (x / (2 * t)) := sinh_nonneg_iff.mpr (by positivity)
  positivity

theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (by dsimp; positivity)).neg using 1
  unfold kernel
  field_simp
  ring

theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  unfold axis
  field_simp
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring

theorem tail_nonneg (ht : 0 < t) (hx : 0 < x) : 0 ≤ tail t x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  positivity

theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp

theorem tendsto_axis (ht : 0 < t) : Tendsto (axis t) atTop (𝓝 0) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hs.comp (tendsto_id.atTop_div_const (by positivity)))

theorem tendsto_tail (ht : 0 < t) : Tendsto (tail t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ht)))
  unfold tail
  simpa [sub_eq_add_neg] using h.div_const t

theorem tendsto_potential (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg


private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := monotone_of_hasDerivAt_nonneg d (fun x => by have := rp x; dsimp; positivity) hx
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _

theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp at h ⊢
  linear_combination h

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match ===
section




noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace Motzkin

variable {E : Type*} [AddCommGroup E] [Module ℝ E]


private lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ∃ c, (∀ x ∈ s, x ≤ c) ∧ (∀ y ∈ t, c ≤ y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c, hc⟩ := t.bddBelow
    exact ⟨c, by simp, fun _ hy => hc hy⟩
  · exact ⟨s.max' hs, s.le_max', h _ (s.max'_mem _)⟩


lemma one (s : Finset E) (D : E →ₗ[ℝ] ℝ) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r := by
  classical
  let flat := s.filter (fun x => D x = 0)
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let mix (x y : E) :=
    (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y
  refine ⟨flat ∪ Finset.image₂ mix lo hi, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hz, hD⟩ := Finset.mem_filter.mp hz
      exact ⟨subset_convexHull ℝ _ hz, hD⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      dsimp [mix]
      constructor
      · apply convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
        · exact div_nonneg hy'.le hd.le
        · exact div_nonneg (neg_nonneg.mpr hx'.le) hd.le
        · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
  · intro L r h
    let bound (x : E) := (r - L x) / D x
    have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
      intro _ hu _ hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      simp only [mix, map_add, map_smul, smul_eq_mul] at h
      field_simp at h
      dsimp only [bound]
      rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
      linarith only [h]
    obtain ⟨a, hlo, hhi⟩ := between _ _ hb
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hD | hD | hD
    · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
    · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
    · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)

lemma plane (s : Finset E) (D : E →ₗ[ℝ] Plane) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  let d (i : Fin 2) := (EuclideanSpace.projₗ i).comp D
  obtain ⟨s', hs', elim₀⟩ := one s (d 0)
  obtain ⟨t, ht, elim₁⟩ := one s' (d 1)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, h₁⟩ := ht x hx
    have h₀ : d 0 x = 0 :=
      convexHull_min (fun y hy => (hs' y hy).2)
        ((convex_singleton _).linear_preimage (d 0)) hx
    refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro L r h
    obtain ⟨b, hb⟩ := elim₁ L r h
    obtain ⟨a, ha⟩ := elim₀ (L + b • d 1) r fun x hx => by
      simpa [mul_comm] using hb x hx
    refine ⟨!₂[a, b], fun x hx => ?_⟩
    specialize ha x hx
    change L x + b * D x 1 + D x 0 * a ≤ r at ha
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith only [ha]

end Motzkin

namespace Pair


lemma matching (s t : Finset Pair) :
    ∃ u : Finset (Pair × Pair),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set Pair) ∧
        x.2 ∈ convexHull ℝ (t : Set Pair) ∧ x.1.site = x.2.site) ∧
      ∀ (X : Plane) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ Pair Pair) -
    siteLinear.comp (LinearMap.fst ℝ Pair Pair)
  obtain ⟨u, hu, elim⟩ := Motzkin.plane (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair × Pair)) ⊆
        convexHull ℝ (s : Set Pair) ×ˢ convexHull ℝ (t : Set Pair) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ..)) r h
    refine ⟨X-Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]

variable {s : Finset Pair}


lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  -- If all matches cost at most `r` at zero, then `0 ≤ r` by elimination.
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def]; ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩

lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq

lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]

lemma pl_le_of_mem_convexHull (hs : s.Nonempty) {p : Pair}
    (hp : p ∈ convexHull ℝ (s : Set Pair)) : p.pl ≤ s.sup' hs Pair.pl :=
  convexHull_min (fun _ h => Finset.le_sup' Pair.pl h) (convex_setOf_pl_le _) hp

lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Perturb ===
section




noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace Pair

open Filter Topology Function

variable {ι : Type*} [Finite ι]


lemma exists_b_injective_approx (f : ι → Pair) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → Pair, Injective (fun i => (g i).b) ∧
      ∀ i P, f i P - ε < g i P ∧ g i P < f i P := by
  classical
  let := Fintype.ofFinite ι
  let k (i : ι) : ℝ := (Fintype.equivFin ι i).val + 1
  have hk (i) : 0 < k i := by unfold k; positivity
  have hinj : Injective k := fun i j e =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (add_right_cancel e)))
  let b (t : ℝ) (i : ι) := (f i).b - t * k i
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t * k i < ε := by
    rw [eventually_all]
    intro i
    exact (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (by simpa using hε))

  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, b t i = b t j → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : (f i).b = (f j).b
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
      simp only [b, e] at h
      exact hinj (mul_left_cancel₀ ht.ne' (sub_right_inj.mp h))
    · have hc : Continuous (fun t => b t i - b t j) := by unfold b; fun_prop
      have h0 : b 0 i - b 0 j ≠ 0 := by simpa [b, sub_eq_zero]
      filter_upwards [hc.continuousWithinAt.eventually (eventually_ne_nhds h0)] with t h h'
      exact (h (sub_eq_zero.mpr h')).elim
  obtain ⟨t, ⟨hsmall, hsep⟩, ht⟩ :=
    ((hsmall.and hsep).and (eventually_mem_nhdsWithin)).exists
  refine ⟨fun i => ⟨(f i).site, b t i⟩, fun _ _ => hsep _ _, fun i P => ?_⟩
  have := mul_pos (show 0 < t from ht) (hk i)
  specialize hsmall i
  simp only [apply_def, b]
  constructor <;> linarith

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Axes ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Finite X] [Finite I] (a : Graded K L X I)
    (n : ℕ) (d : Deg X I)


def wordLayout : Layout Plane (Word n d) :=
  let rows := Layout.pi fun x => Layout.atom (a.row x) (Word n (d.1 x))
  let taps := Layout.pi fun i => Layout.atom (a.tap i) (Word n (d.2 i))
  (rows.prod taps).comap <| (Word.prodEquiv n d).trans <|
    Equiv.prodCongr (Word.axesEquiv ..) (Word.axesEquiv ..)

theorem view_wordLayout :
    (a.wordLayout n d).view = (a.degreeView.pow n).comap Word.val := by
  apply View.ext; intro s u v
  constructor
  · intro h i
    exact ⟨fun x e => congrArg (fun w => Word.val w i) (h.1 x e),
      fun j e => congrArg (fun w => Word.val w i) (h.2 j e)⟩
  · intro h
    exact ⟨fun x e => Word.ext fun i => (h i).1 x e,
      fun j e => Word.ext fun i => (h i).2 j e⟩

theorem sectorView_eq :
    a.sectorView n d = (a.label.center.pow n).prod (a.wordLayout n d).view := by
  rw [view_wordLayout]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Count ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open Filter Real Asymptotics
open scoped Topology

variable {X I : Type*} [DecidableEq X] [DecidableEq I]

private theorem block_count (x : X →₀ ℕ) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • x)).card / n) atTop (𝓝 0) := by
  have h (i) (hi : i ∈ x.support) :
      Tendsto (fun n : ℕ => log (x i * (n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => x i * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ <| tendsto_natCast_atTop_atTop.const_mul_atTop
        (by have := Finsupp.mem_support_iff.mp hi; positivity)
    apply IsLittleO.tendsto_div_nhds_zero
    apply (isLittleO_log_id_atTop.comp_tendsto ht).trans_isBigO
    refine ((isBigO_refl _ _).const_mul_left _).add
      (isLittleO_const_left.mpr (.inr ?_)).isBigO
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := tendsto_finsetSum x.support h
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finsupp.card_Iic, Finsupp.support_smul_eq hn.ne', Nat.cast_prod]
  simp only [Nat.card_Iic, Finsupp.smul_apply, smul_eq_mul, mul_comm n, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  rw [log_prod (by intros; positivity)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem count (d : Deg X I) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • d)).card / n) atTop (𝓝 0) := by
  have h := (block_count d.1).add (block_count d.2)
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  have e : Finset.Iic (n • d) = Finset.Iic (n • d.1) ×ˢ Finset.Iic (n • d.2) := by
    ext
    simp only [Finset.mem_Iic, Finset.mem_product]
    rfl
  rw [e, Finset.card_product, Nat.cast_mul, log_mul, add_div]
  all_goals
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, Finset.mem_Iic.mpr le_rfl⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Geometric ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

open Real Filter
open scoped Topology

variable {n : ℕ}

theorem card (n d : ℕ) :
    Nat.card (Word n d) = (n + d - 1).choose d := by
  let s := (Finset.univ : Finset (Fin n))
  let e : Word n d ≃ (s.finsuppAntidiag d) :=
    { toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, by
        simp [Finset.mem_finsuppAntidiag, s]⟩
      invFun f := ⟨f.val, (Finset.mem_finsuppAntidiag.mp f.property).1⟩
      left_inv _ := ext fun i => by simp
      right_inv _ := Subtype.ext (Finsupp.ext fun i => by simp) }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]

theorem card_pos (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Word n d) := by
  rw [card]
  exact Nat.choose_pos (by omega)

theorem hasSum_card (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) :
    HasSum (fun d : ℕ => Nat.card (Word n d) * q ^ d) ((1 / (1 - q)) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [card, show ∀ d, m.succ + d - 1 = d + m from by omega, Nat.choose_symm_add]
  rw [div_pow, one_pow]
  exact hasSum_choose_mul_geometric_of_norm_lt_one m (by rwa [norm_of_nonneg hq₀])

theorem card_weight_le (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (d : ℕ) :
    Nat.card (Word n d) * q ^ d ≤ (1 / (1 - q)) ^ n :=
  le_hasSum (hasSum_card hn hq₀ hq) d (fun _ _ => by positivity)


theorem sharp_card_weight {q B : ℝ} (hq₀ : 0 < q) (hq : q < 1) (hB : 0 < B)
    (h : ∀ n, 0 < n → ∀ d : ℕ, Nat.card (Word n d) * q ^ d ≤ B ^ n) :
    1 / (1 - q) ≤ B := by
  have hid : Tendsto (fun x => x) (𝓝[<] q) (𝓝 q) := tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto (tendsto_const_nhds.div (tendsto_const_nhds.sub hid)
    (sub_ne_zero.mpr hq.ne'))
  filter_upwards [Ioo_mem_nhdsLT hq₀] with x ⟨hx₀, hx⟩
  by_contra! hlt
  obtain ⟨m, _, hm⟩ := exists_nat_pow_near (le_max_left 1 (1 - x / q)⁻¹)
    ((one_lt_div₀ hB).mpr hlt)
  rw [div_pow, lt_div_iff₀' (by positivity)] at hm
  refine hm.not_ge (le_trans (b := B ^ (m + 1) * (1 - x / q)⁻¹) ?_ ?_)
  · have hn : 0 < m + 1 := Nat.succ_pos m
    have hs := hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hq₀).mpr hx)
    refine hasSum_le (fun d => ?_) (hasSum_card hn hx₀.le (hx.trans hq)) (hs.mul_left _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h _ hn d) (by positivity))
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hq₀.ne']
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)


theorem wire_le_iff {r b z : ℝ} (hr : 0 ≤ r) (hb : b < 0) :
    r * log (1 / (1 - exp (b / r))) ≤ z ↔
    ∀ n, 0 < n → ∀ d : ℕ, (r * log (Nat.card (Word n d)) + b * d) / n ≤ z := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, zero_add]
    constructor
    · exact fun h _ _ _ => le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hb.le (by positivity)) (by positivity)) h
    · intro h
      simpa using h 1 Nat.zero_lt_one 0
  have hq := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hb hr)
  have hpos : 0 < 1 / (1 - exp (b / r)) := one_div_pos.mpr (sub_pos.mpr hq)
  rw [← le_div_iff₀' hr, log_le_iff_le_exp hpos]
  have key (n) (hn : 0 < n) (d : ℕ) :
      (r * log (Nat.card (Word n d)) + b * d) / n ≤ z ↔
      Nat.card (Word n d) * exp (b / r) ^ d ≤ exp (z / r) ^ n := by
    have := card_pos hn d
    rw [← exp_nat_mul _ n, ← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    field_simp
  constructor
  · exact fun h n hn d => (key n hn d).mpr <| le_trans
      (card_weight_le hn (exp_pos _).le hq d) (pow_le_pow_left₀ hpos.le h n)
  · exact fun h => sharp_card_weight (exp_pos _) hq (exp_pos _)
      (fun n hn d => (key n hn d).mp (h n hn d))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))

namespace FlexPrice

variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])

lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl

lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp


lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)

lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)


lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]


lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx

lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]

lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))

end


lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

end FlexPrice

lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩

lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)

namespace FlexPrice

variable (P : FlexPrice S v)

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))

end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Decompose ===
section




section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL

variable {f : PL}


lemma Cvx.exists_cell (hf : f.Cvx) (hh : f.Homog) (hn : 0 ≤ f) :
    ∃ K : Cell, K.support = f := by
  obtain ⟨s, hs, eq⟩ := hf.exists_lin hh
  refine ⟨Cell.hull s, PL.ext fun P => eq_of_forall_ge_iff fun r => ?_⟩
  rw [Cell.support_hull_le]
  have h : f P ≤ r ↔ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
    rw [eq, sup'_apply, Finset.sup'_le_iff]
    simp
  rw [← h]
  exact ⟨And.right, fun h => ⟨(hn P).trans h, h⟩⟩


lemma Homog.exists_cell_inf' (hf : f.Homog) (hn : 0 ≤ f) :
    ∃ (s : Finset Cell) (hs : s.Nonempty), f = s.inf' hs Cell.support := by
  obtain ⟨s, hs, h, rfl⟩ := hf.exists_inf'_cvx
  have each (g) (hg : g ∈ s) : ∃ K : Cell, K.support = g :=
    (h g hg).1.exists_cell (h g hg).2 (hn.trans (Finset.inf'_le id hg))
  choose! K hK using each
  refine ⟨s.image K, hs.image _, ?_⟩
  rw [Finset.inf'_image]
  exact (Finset.inf'_congr hs rfl hK).symm

lemma Homog.exists_cvx_add_cell (hf : f.Homog) :
    ∃ K : Cell, (f + K.support).Cvx := by
  obtain ⟨g, hg, gh, hfg⟩ := hf.exists_cvx_add
  -- Translate the correcting polytope so that it contains the origin.
  obtain ⟨s, hs, eq⟩ := hg.exists_lin gh
  obtain ⟨x, hx⟩ := hs
  let p : Pair := ⟨x, 0⟩
  have h : p.pl ≤ g := by
    rw [eq]
    exact Finset.le_sup' (fun x => (Pair.mk x 0).pl) hx
  obtain ⟨K, hK⟩ := (hg.sub_pair p).exists_cell
    (gh.sub (p.homog rfl)) (sub_nonneg.mpr h)
  refine ⟨K, ?_⟩
  rw [hK, ← add_sub_assoc]
  exact hfg.sub_pair _

end PL

namespace Cell


lemma convexify {s : Finset PL} (h : ∀ f ∈ s, f.Homog) :
    ∃ K : Cell, ∀ f ∈ s, (f + K.support).Cvx := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert f s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨K, hK⟩ := h.1.exists_cvx_add_cell
    obtain ⟨L, hL⟩ := ih h.2
    refine ⟨K + L, ?_⟩
    rw [support_add, Finset.forall_mem_insert]
    constructor
    · rw [← add_assoc]
      exact hK.add L.cvx_support
    · intro g hg
      rw [add_comm K.support, ← add_assoc]
      exact (hL g hg).add K.cvx_support

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Generate ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise Classical

lemma hull_union (s t : Finset Plane) : hull (s ∪ t) = hull s ⊔ hull t := by
  simp only [hull_eq_sup, Finset.sup_union]

lemma hull_image_smul (r : ℝ) (s : Finset Plane) :
    hull (s.image (r • ·)) = r • hull s := by
  apply SetLike.ext'
  rw [coe_hull, Finset.coe_image, coe_smul, coe_hull, ← convexHull_smul]
  rw [Set.smul_set_insert, smul_zero]
  rfl

lemma coe_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s : Set Plane) = convexHull ℝ (s : Set Plane) := by
  rw [coe_hull, Set.insert_eq_of_mem hs]

lemma hull_add (s t : Finset Plane) (hs : 0 ∈ s) (ht : 0 ∈ t) :
    hull (s + t) = hull s + hull t := by
  have h : 0 ∈ s + t := by simpa using Finset.add_mem_add hs ht
  apply SetLike.ext'
  rw [coe_hull_of_zero_mem h, Finset.coe_add, convexHull_add,
    coe_add, coe_hull_of_zero_mem hs, coe_hull_of_zero_mem ht]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IResAPI ===
section





namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}

theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]

theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem IRes.res (h : L.IRes R T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.hom R.subtype, e⟩

theorem ires_top : L.IRes ⊤ T M U ↔ L.Res T M U := by
  refine ⟨IRes.res, ?_⟩
  rintro ⟨_, hf, e⟩
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ⟨_, hf.hom i, e⟩

theorem IRes.map {S' : Type} (h : L.IRes R T M U) (p : S → S') :
    (L.map p).IRes R T (M.map p) U := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by rw [← map_prod]; exact hf.map p, e⟩

theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open Function Filter Topology
open scoped Classical

variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}



def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b


def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c


def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)


lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩

variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]

include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])

include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1

include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]

include splitter dself dsymm


theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}


def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]


theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
end Signs

open scoped BigOperators


abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}
def extMul {l m n : Type*} [Fintype m] (A : Matrix l m K) (B : Matrix m n K) : Matrix l n K := fun i k => ∑ j, A i j * B j k


def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0


def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (extMul K (contract (b := b) K j) (create (b := b) K i)) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  change (∑ x, contract (b := b) K j R x * create (b := b) K i x S) = _
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (extMul K (create (b := b) K i) (contract (b := b) K j)) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  change (∑ x, create (b := b) K i R x * contract (b := b) K j x S) = _
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]


theorem anticommutator (i j : Fin Q) :
    extMul K (contract (b := b + 1) K j) (create (b := b + 1) K i) + extMul K (create (b := b) K i) (contract (b := b) K j) =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry K (b := b + 1), create_contract_entry K]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]


lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)

open Real in

lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function



@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective : Injective expBot := expBot_strictMono.injective

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt

@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]

@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]



variable {a b : ℝ}

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp

lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]

lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab

lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]

lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]



@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl


@[local simp] lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl



@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]

@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp

@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0

lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]

lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]

lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le



variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl


lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp

@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp

lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))

lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]


lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]

lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)

lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h



variable {K : I → Type*} [∀ i, Fintype (K i)]

lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _


lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl


lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  · -- Independent maxima can be taken simultaneously.
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _

lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)



private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous

scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) :=
      continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h


lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}



@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]

@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩

theorem le_join [Finite I] (V : I → View S X) (i : I) : V i ≤ join V :=
  fun _ _ _ h => h i

theorem join_le [Finite I] {V : I → View S X} {W : View S X}
    (h : ∀ i, V i ≤ W) : join V ≤ W :=
  join_le_iff.mpr h

theorem join_mono [Finite I] {V W : I → View S X} (h : ∀ i, V i ≤ W i) :
    join V ≤ join W :=
  join_le fun i => (h i).trans (le_join _ i)

theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    join V = Finset.univ.sup V := by
  exact View.ext fun _ _ _ => by simp

@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  exact View.ext fun _ _ _ => by simp

theorem join_surjective {J : Sort*} [Finite I] [Finite J] (V : I → View S X)
    (r : J → I) (hr : Function.Surjective r) :
    join (fun j => V (r j)) = join V := by
  apply View.ext; intro _ _ _
  simp only [rel_join, hr.forall]

theorem join_join_comm {J : Sort*} [Finite I] [Finite J] (V : I → J → View S X) :
    (join fun i => join (V i)) = join fun j => join fun i => V i j :=
  ext fun _ _ _ => forall_comm

theorem join_sup [Finite I] (V W : I → View S X) :
    (join fun i => V i ⊔ W i) = join V ⊔ join W :=
  ext fun _ _ _ => forall_and



variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩

@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩

@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl

theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs

@[simp]
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)

@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl

theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h

theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)

theorem Has.sup_left (h : V.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_left

theorem Has.sup_right (h : W.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_right

theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)

theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)

theorem has_pi {I : Type*} {D : I → Type*} {f : X → ∀ i, D i}
    (h : ∀ i, V.Has s (fun x => f x i)) : V.Has s f :=
  fun _ _ k => funext fun i => h i k

theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k

theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)

theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)

theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  apply View.ext; intro s x y
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩

@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  exact View.ext fun _ _ _ => by simp

@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  exact View.ext fun _ _ _ => by simp

theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by
  simp [copies_eq_sup, Finset.sup_union]

theorem copy_injective (s : S) (f : X → A) (hf : Function.Injective f) :
    copy s f = atom s X := by
  exact View.ext fun _ _ _ => by simp [hf.eq_iff]

@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  exact View.ext fun _ _ _ => by simp



theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k

@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl

theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl

@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl

theorem comap_sup (V W : View S X) (r : Y → X) :
    (V ⊔ W).comap r = V.comap r ⊔ W.comap r := rfl

theorem comap_join [Finite I] (V : I → View S X) (r : Y → X) :
    (join V).comap r = join fun i => (V i).comap r := rfl

theorem comap_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (r : Y → X) :
    (t.sup V).comap r = t.sup fun j => (V j).comap r := by
  exact View.ext fun _ _ _ => by simp

theorem comap_copy (s : S) (f : X → A) (r : Y → X) :
    (copy s f).comap r = copy s (f ∘ r) := rfl

theorem comap_copies (t : Finset S) (f : X → A) (r : Y → X) :
    (copies t f).comap r = copies t (f ∘ r) := rfl

theorem comap_atom (s : S) (r : Y → X) : (atom s X).comap r = copy s r := rfl

theorem comap_map (V : View S X) (p : S → S') (r : Y → X) :
    (V.map p).comap r = (V.comap r).map p := rfl

theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)

@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  exact View.ext fun _ _ _ => by simp

theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  apply View.ext; intro t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩

@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  exact View.ext fun _ _ _ => by simp

theorem map_sup (V W : View S X) (p : S → S') :
    (V ⊔ W).map p = V.map p ⊔ W.map p := by
  exact View.ext fun _ _ _ => by simp [forall_and]

theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩

theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  apply View.ext; intro _ _ _
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩

theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩

theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]

theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p



theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)

theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _

theorem comap_prod (V : View S X) (W : View S Y) (r : Z → X × Y) :
    (V.prod W).comap r = V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r) := rfl

section
variable {J : Type} [Finite J] {D : J → Type}

theorem pi_mono {V W : ∀ j, View S (D j)} (h : ∀ j, V j ≤ W j) :
    pi V ≤ pi W :=
  join_mono fun j => comap_mono (h j) _

theorem map_pi (V : ∀ j, View S (D j)) (p : S → S') :
    (pi V).map p = pi fun j => (V j).map p :=
  map_join _ _

theorem comap_pi (V : ∀ j, View S (D j)) (r : X → ∀ j, D j) :
    (pi V).comap r = join fun j => (V j).comap (fun x => r x j) := rfl

end

theorem pow_mono (h : V ≤ W) (n : ℕ) : V.pow n ≤ W.pow n :=
  pi_mono fun _ => h

theorem map_pow (V : View S X) (n : ℕ) (p : S → S') :
    (V.pow n).map p = (V.map p).pow n :=
  map_pi _ _

theorem comap_pow (V : View S X) (n : ℕ) (r : Y → Fin n → X) :
    (V.pow n).comap r = join fun i => V.comap (fun y => r y i) := rfl



section
variable [Zero S]

theorem le_center (V : View S X) : V ≤ V.center := le_sup_left

theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right

@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center

theorem Has.center (h : V.Has s f) : V.center.Has s f :=
  h.mono V.le_center

theorem center_mono (h : V ≤ W) : V.center ≤ W.center :=
  sup_le_sup_right h _

@[simp]
theorem center_bot : (⊥ : View S X).center = atom 0 X :=
  bot_sup_eq _

@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center

theorem center_sup (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W.center := by
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W, sup_idem]

theorem center_sup_left (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W :=
  sup_right_comm ..

theorem center_sup_right (V W : View S X) :
    (V ⊔ W).center = V ⊔ W.center :=
  sup_assoc ..

theorem comap_center_le (V : View S X) (r : Y → X) :
    V.center.comap r ≤ (V.comap r).center :=
  sup_le_sup le_rfl (has_atom 0 r).copy_le

theorem comap_center (V : View S X) (r : Y → X) (hr : Function.Injective r) :
    V.center.comap r = (V.comap r).center := by
  rw [center, comap_sup, comap_atom, copy_injective _ _ hr]; rfl

@[simp]
theorem center_comap_center (V : View S X) (r : Y → X) :
    (V.center.comap r).center = (V.comap r).center :=
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))

theorem map_center [Zero S'] (V : View S X) (p : S → S') (hp : p 0 = 0) :
    V.center.map p = (V.map p).center := by
  simp [center, map_sup, map_atom, hp]

theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩

theorem center_pi {J : Type} [Finite J] {D : J → Type}
    (V : ∀ j, View S (D j)) :
    (pi V).center = pi fun j => (V j).center :=
  ext fun _ _ _ =>
    ⟨fun h j => ⟨h.1 j, fun e => congrFun (h.2 e) j⟩,
     fun h => ⟨fun j => (h j).1, fun e => funext fun j => (h j).2 e⟩⟩

theorem center_pow (V : View S X) (n : ℕ) :
    (V.pow n).center = V.center.pow n :=
  center_pi _

end



theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)

@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl

@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center

@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩

theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h

theorem Separates.comap (h : V.Separates) (r : Y → X) (hr : Function.Injective r) :
    (V.comap r).Separates :=
  fun _ _ k => hr (h k)

theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)

theorem separates_pi {J : Type} [Finite J] {D : J → Type}
    {V : ∀ j, View S (D j)} (h : ∀ j, (V j).Separates) :
    (pi V).Separates :=
  fun _ _ k => funext fun j => h j fun s => k s j

theorem Separates.pow (h : V.Separates) (n : ℕ) : (V.pow n).Separates :=
  separates_pi fun _ => h

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View



variable {S S' X Y : Type} {A : Type*}

@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]

theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩

theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _

@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩

@[simp]
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩

theorem supp_center [Zero S] (V : View S X) :
    V.center.supp ⊆ V.supp ∪ {0} := by
  rw [center, supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)

theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩

@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩

theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)

theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..

theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)


theorem map_congr (V : View S X) {p q : S → S'} (h : Set.EqOn p q V.supp) :
    V.map p = V.map q := by
  apply View.ext; intro t x y
  constructor <;> intro k s e
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.View



namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate

@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl

theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl

theorem view_subsingle (S X : Type) [Subsingleton X] :
    (subsingle S X).view = ⊥ := rfl

theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl

theorem view_pi {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) :
    (pi L).view = View.pi (fun i => (L i).view) := rfl

theorem view_pow (L : Layout S X) (n : ℕ) :
    (L.pow n).view = L.view.pow n := rfl

theorem view_comap (L : Layout S X) (e : Y ≃ X) :
    (L.comap e).view = L.view.comap e := rfl

theorem view_map (L : Layout S X) (p : S → S') :
    (L.map p).view = L.view.map p := rfl

theorem has_view_iff (L : Layout S X) (s : S) {A : Type} (f : X → A) :
    L.view.Has s f ↔ L.At s f := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WidthLE

section Semiring

variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}

lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')

lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le

lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp

lemma map {S : Type*} [Semiring S] (hx : WidthLE x h) (f : R →+* S) :
    WidthLE (f x) h :=
  fun σ => hx (σ.comp f)

lemma natCast {n : ℕ} (hn : n ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_natCast, Complex.norm_natCast]

lemma mul (hx : WidthLE x h) (hy : WidthLE y k) : WidthLE (x * y) (h + k) := by
  intro σ
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (Real.exp_pos _).le

lemma pow (hx : WidthLE x h) (n : ℕ) : WidthLE (x ^ n) (n * h) := by
  intro σ
  rw [map_pow, norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) _

lemma add_of_le (hx : WidthLE x h) (hy : WidthLE y k) {u : ℝ}
    (hu : Real.exp h + Real.exp k ≤ Real.exp u) : WidthLE (x + y) u := by
  intro σ
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx σ) (hy σ)).trans hu)

lemma add_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x + y) (h + Real.log 2) := by
  apply hx.add_of_le hy
  rw [Real.exp_add, Real.exp_log (by norm_num), mul_two]

lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))

variable {ι : Type*} {s : Finset ι} {f : ι → R}

lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs

lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

lemma sum (hf : ∀ i ∈ s, WidthLE (f i) h) :
    WidthLE (∑ i ∈ s, f i) (h + Real.log s.card) := by
  apply sum_of_card hf
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with he | hp
  · exact he ▸ (Real.exp_pos _).le
  exact (Real.exp_log hp).ge

end Semiring

lemma prod {R : Type*} [CommSemiring R] {ι : Type*} {s : Finset ι} {f : ι → R}
    {h : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (h i)) :
    WidthLE (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  intro σ
  rw [map_prod, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => hf i hi σ)

section Ring

variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}

lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]

lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ

lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sub_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x - y) (h + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add_same hy.neg

end Ring

end WidthLE

open NumberField

variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}


lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩

omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))

omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _

lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'

lemma WidthLE.of_place (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp h) : WidthLE x h :=
  .of_embedding fun σ => hx (.mk σ)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree ===
section




noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n)


def normal (j : Fin (n + 1)) : Plane :=
  f.y - f.cut j • f.x

lemma normal_ne_zero (j : Fin (n + 1)) : f.normal j ≠ 0 :=
  f.diff_ne _


def sides : Bin n → Finset Plane
  | .back => {-f.x}
  | .low => {f.x, -f.normal 0}
  | .mid i => {f.x, f.normal i.castSucc, -f.normal i.succ}
  | .high => {f.x, f.normal (Fin.last _)}

lemma side_ne_zero {i : Bin n} {v : Plane} (hv : v ∈ f.sides i) : v ≠ 0 := by
  intro h
  subst v
  cases i <;> simp [sides, eq_comm (a := (0 : Plane)), f.x_ne_zero, normal_ne_zero] at hv

lemma card_sides (i : Bin n) : (f.sides i).card ≤ 3 := by
  have h (a b : Plane) : ({a, b} : Finset Plane).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  cases i
  · simp [sides]
  · exact (h ..).trans (by decide)
  · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (h ..))
  · exact (h ..).trans (by decide)

lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]

lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]

lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le


inductive Search (f : Fan n) : Finset Plane → ℕ → Prop where
  | leaf {path d} (i : Bin n) (h : f.sides i ⊆ path) : Search f path d
  | branch {path d} (v : Plane) (v0 : v ≠ 0)
      (plus : Search f (insert v path) d)
      (minus : Search f (insert (-v) path) d) :
      Search f path (d + 1)

-- In the front half, number the bins from 0 (low) to n+1 (high).
-- Keep an inclusive interval [a,b] and the two endpoint bounds (when
-- present). These suffice even when cuts coincide.
private lemma front_leaf {d a : ℕ} (ha : a ≤ n + 1) (path : Finset Plane)
    (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), a = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  match a with
  | 0 =>
    apply Search.leaf .low
    simpa [sides, Finset.insert_subset_iff, hx] using hi 0 rfl
  | a + 1 =>
    obtain ha | rfl := lt_or_eq_of_le (Nat.le_of_succ_le_succ ha)
    · let i : Fin n := ⟨a, ha⟩
      apply Search.leaf (.mid i)
      simp [sides, Finset.insert_subset_iff, hx, lo i.castSucc rfl, hi i.succ rfl]
    · apply Search.leaf .high
      simp [sides, Finset.insert_subset_iff, hx, lo (Fin.last _) rfl]

private lemma front_search {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (size : b < a + 2 ^ d) (path : Finset Plane) (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), b = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  induction d generalizing a b path with
  | zero =>
    have e : a = b := by rw [pow_zero] at size; omega
    subst b
    exact f.front_leaf hb path hx lo hi
  | succ d ih =>
    rcases hab.eq_or_lt with rfl | hab
    · exact f.front_leaf hb path hx lo hi
    let j : Fin (n + 1) := ⟨(a + b) / 2, by omega⟩
    rw [pow_succ] at size
    have : j.val = (a + b) / 2 := rfl
    apply Search.branch (f.normal j) (f.normal_ne_zero j)
    · refine ih (a := j.val + 1) (by omega) hb (by omega) _ (Finset.mem_insert_of_mem hx)
        ?_ (fun l h => Finset.mem_insert_of_mem (hi l h))
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..
    · refine ih (a := a) (b := j.val) (by omega) (by omega) (by omega) _
        (Finset.mem_insert_of_mem hx) (fun l h => Finset.mem_insert_of_mem (lo l h)) ?_
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..


lemma search (d : ℕ) (hd : n + 2 ≤ 2 ^ d) : f.Search ∅ (d + 1) := by
  apply Search.branch f.x f.x_ne_zero
  · refine f.front_search (Nat.zero_le (n + 1)) le_rfl (by omega) _ (by simp) ?_ ?_ <;>
      intros <;> omega
  · exact .leaf .back (by simp [sides])

lemma covering (P : Plane) : ∃ i, P ∈ f.cover i := by
  suffices ∀ path d, f.Search path d → (∀ v ∈ path, 0 ≤ ⟪v, P⟫) → ∃ i, P ∈ f.cover i by
    exact this _ _ (f.search (n + 2) (Nat.lt_two_pow_self.le)) (by simp)
  intro path d h
  induction h with
  | leaf i hi =>
    exact fun h => ⟨i, f.mem_cover_iff.mpr fun v hv => h v (hi hv)⟩
  | branch v _ _ _ plus minus =>
    intro h
    rcases le_total 0 ⟪v, P⟫ with h' | h'
    · exact plus (by simpa [h'] using h)
    · exact minus (by simpa [h'] using h)

lemma unique {P : Plane} {i j : Bin n} (hi : P ∈ f.inside i) (hj : P ∈ f.cover j) :
    i = j := by
  by_cases bi : i = .back
  · subst i
    have hz : ⟪f.x, P⟫ < 0 := hi
    cases j
    · rfl
    all_goals simp only [cover, Set.mem_ofPred_eq] at hj
    all_goals exact (not_lt_of_ge hj.1 hz).elim
  have hz : 0 < ⟪f.x, P⟫ := by
    cases i
    · exact (bi rfl).elim
    all_goals simp only [inside, Set.mem_ofPred_eq] at hi
    all_goals exact hi.1
  have bj : j ≠ .back := by
    rintro rfl
    exact not_lt_of_ge (show ⟪f.x, P⟫ ≤ 0 from hj) hz
  -- Both in front. Compare the relevant endpoints via monotonicity.
  have m {a b : Fin (n + 1)} (h : a ≤ b) :
      f.cut a * ⟪f.x, P⟫ ≤ f.cut b * ⟪f.x, P⟫ :=
    mul_le_mul_of_nonneg_right (f.mono h) hz.le
  cases i
  · contradiction
  all_goals cases j
  all_goals try exact (bj rfl).elim
  all_goals simp only [inside, cover, Set.mem_ofPred_eq] at hi hj
  · rfl
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2.1)).elim
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2)).elim
  · exact (hi.2.1.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hi.2.2.not_ge ((m (a := i.succ) (b := j.castSucc) h).trans hj.2.1)).elim
    · rw [h]
    · exact (hi.2.1.not_ge (hj.2.2.trans (m (b := i.castSucc) (a := j.succ) h))).elim
  · exact (hi.2.2.not_ge ((m (Fin.le_last _)).trans hj.2)).elim
  · exact (hi.2.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · exact (hi.2.not_ge (hj.2.2.trans (m (Fin.le_last _)))).elim
  · rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks ===
section



noncomputable section
open Function

variable {σ τ R : Type*}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries


def sumIndex : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (σ ⊕ τ →₀ ℕ) where
  toEquiv := Finsupp.sumFinsuppEquivProdFinsupp.symm
  map_add' x y := by ext i; cases i <;> rfl

@[simp] lemma sumIndex_inl (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inl i) = x.1 i := rfl
@[simp] lemma sumIndex_inr (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inr i) = x.2 i := rfl

lemma sumIndex_zero (i : σ →₀ ℕ) (j : τ →₀ ℕ) : sumIndex (i, j) = 0 ↔ i = 0 ∧ j = 0 := by
  rw [EmbeddingLike.map_eq_zero_iff]
  simp

open Finset in
private lemma antidiag [DecidableEq σ] [DecidableEq τ] [AddCommMonoid R]
    (i : σ →₀ ℕ) (j : τ →₀ ℕ) (f : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) → R) :
    ∑ p ∈ antidiagonal (sumIndex (i, j)), f p =
      ∑ a ∈ antidiagonal i, ∑ b ∈ antidiagonal j,
        f (sumIndex (a.1, b.1), sumIndex (a.2, b.2)) := by
  symm; rw [← sum_product']

  refine sum_equiv ((Equiv.prodProdProdComm ..).trans
    (Equiv.prodCongr sumIndex.toEquiv sumIndex.toEquiv)) ?_ (fun _ _ ↦ rfl)
  simp [← map_add]

section
variable [CommSemiring R]

def sumFn (f : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries σ (MvPowerSeries τ R) :=
  fun i j ↦ coeff (sumIndex (i, j)) f


def sumEquiv : MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  toFun := sumFn
  invFun g k := coeff (sumIndex.symm k).2 (coeff (sumIndex.symm k).1 g)
  left_inv f := by
    ext k
    change f (sumIndex (sumIndex.symm k)) = f k
    rw [sumIndex.apply_symm_apply]
  right_inv g := by
    ext i j
    change g (sumIndex.symm (sumIndex (i, j))).1 (sumIndex.symm (sumIndex (i, j))).2 = g i j
    rw [sumIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext; intro i
    apply MvPowerSeries.ext; intro j
    conv => rhs; rw [coeff_mul, map_sum]; simp only [coeff_mul]
    exact (coeff_mul (sumIndex (i, j)) f g).trans (antidiag ..)
  commutes' r := by
    classical
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    ext i j
    change coeff (sumIndex (i, j)) (C r) = coeff j (coeff i (C (C r)))
    simp only [coeff_C, sumIndex_zero]
    split_ifs <;> simp_all [coeff_C]

lemma ext_blocks {f g : MvPowerSeries σ (MvPowerSeries τ R)}
    (h : ∀ i j, coeff j (coeff i f) = coeff j (coeff i g)) : f = g :=
  ext (fun i ↦ ext (h i))

@[simp] lemma coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) R) (i j) :
    coeff j (coeff i (sumEquiv f)) = coeff (sumIndex (i, j)) f := rfl

@[simp] lemma coeff_sumEquiv_symm (f : MvPowerSeries σ (MvPowerSeries τ R)) (i j) :
    coeff (sumIndex (i, j)) (sumEquiv.symm f) = coeff j (coeff i f) := by
  rw [← coeff_sumEquiv, AlgEquiv.apply_symm_apply]

@[simp] lemma sumEquiv_C (x : R) : sumEquiv (σ := σ) (τ := τ) (C x) = C (C x) := by
  simpa [MvPowerSeries.algebraMap_apply] using (sumEquiv (σ := σ) (τ := τ)).commutes x

@[simp] lemma sumEquiv_monomial (i : σ →₀ ℕ) (j : τ →₀ ℕ) (x : R) :
    sumEquiv (monomial (sumIndex (i, j)) x) = monomial i (monomial j x) := by
  classical
  apply ext_blocks; intro k l
  by_cases e : k = i <;> simp [coeff_monomial, e]

lemma sumIndex_single_left (i : σ) (k : ℕ) :
    sumIndex (Finsupp.single i k, (0 : τ →₀ ℕ)) = Finsupp.single (.inl i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]

lemma sumIndex_single_right (i : τ) (k : ℕ) :
    sumIndex ((0 : σ →₀ ℕ), Finsupp.single i k) = Finsupp.single (.inr i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]

@[simp] lemma sumEquiv_X_inl (i : σ) :
    sumEquiv (R := R) (τ := τ) (X (.inl i)) = X i := by
  rw [X, ← sumIndex_single_left, sumEquiv_monomial, X]
  change monomial _ (C 1) = _
  rw [map_one]

@[simp] lemma sumEquiv_X_inr (i : τ) :
    sumEquiv (R := R) (σ := σ) (X (.inr i)) = C (X i) := by
  rw [X, ← sumIndex_single_right, sumEquiv_monomial]
  rfl

@[simp] lemma renameEquiv_C (e : σ ≃ τ) (x : R) : renameEquiv R e (C x) = C x := rename_C ..
@[simp] lemma renameEquiv_X (e : σ ≃ τ) (i) : renameEquiv R e (X i) = X (e i) := rename_X ..

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CompactApprox ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical


def CompactApprox : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (s : Set (Point K S)), IsCompact s →
    ∀ (f : s → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
        ∀ φ : s, |(Real.log (φ.val x) - Real.log (φ.val y)) / m - f φ| ≤ ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Coordinates ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Function

variable {S T X Y K : Type} {L : Layout S X} {M : Layout S Y}
  {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}

theorem Frame.make (hs : Surjective e)
    (hr : ∀ s x x', L.rel s x x' ↔ e x s = e x' s) : Frame L e :=
  ⟨⟨fun _ _ h => L.separate fun s => (hr s ..).mpr (congrFun h s),hs⟩,hr⟩

namespace Frame

theorem cartesian (A : S → Type) : Frame (cart A) id := by
  refine make surjective_id (fun s x y => ⟨fun h => h s rfl,?_⟩)
  rintro h _ rfl
  exact h

theorem available [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e := by
  cases isEmpty_or_nonempty X
  · refine ⟨fun _ => X, fun x _ => x, fun _ => inferInstance, make ?_ ?_⟩
    · exact fun g => isEmptyElim (g (Classical.arbitrary _))
    · exact fun _ x => isEmptyElim x
  · exact ⟨_, L.legEquiv, fun _ => inferInstance, L.legEquiv.bijective,
      fun s x y => (L.coord_eq_iff s x y).symm⟩

theorem product (he : Frame L e) (hf : Frame M f) :
    Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s)) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => (g s).1
    obtain ⟨y,hy⟩ := hf.1.2 fun s => (g s).2
    exact ⟨(x,y), funext fun s => Prod.ext (congrFun hx s) (congrFun hy s)⟩
  · simp [he.2,hf.2]

theorem pi {I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s) := by
  apply make
  · intro g
    choose x hx using fun i => (he i).1.2 fun s => g s i
    exact ⟨x, funext fun s => funext fun i => congrFun (hx i) s⟩
  · intro s x y
    simp only [Layout.rel_pi, (he _).2, funext_iff]

theorem group (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => g (f s) ⟨s,rfl⟩
    refine ⟨x, funext fun t => funext ?_⟩
    rintro ⟨s,rfl⟩
    exact congrFun hx s
  · simp [he.2, funext_iff]

theorem from_leg (he : Frame L e) (s : S) (v : A s → K) :
    L.At s (fun x => v (e x s)) :=
  fun _ _ h => congrArg _ ((he.2 s ..).mp h)

theorem onto [Nonempty X] (he : Frame L e) (s : S) :
    Surjective (fun x => e x s) := by
  classical
  intro i
  obtain ⟨x,h⟩ := he.1.2 (update (e (Classical.arbitrary X)) s i)
  exact ⟨x, by simp [h]⟩

theorem entry (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z) (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s) := by
  constructor
  · rintro ⟨hu,hp⟩
    cases isEmpty_or_nonempty X
    · exact ⟨fun _ => z, fun _ => hz, fun x => isEmptyElim x⟩
    · choose lift hl using he.onto s
      exact ⟨u ∘ lift, fun _ => hp _, fun x =>
        hu _ _ ((he.2 s ..).mpr (hl _).symm)⟩
  · rintro ⟨v,hp,hv⟩
    rw [funext hv]
    exact ⟨he.from_leg s v, fun _ => hp _⟩

theorem supp [Nonempty X] (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s) := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [he.2] at h
    exact ⟨_,_,h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨x,rfl⟩ := he.onto s a
    obtain ⟨y,rfl⟩ := he.onto s b
    exact ⟨x,y, fun h' => h ((he.2 s x y).mp h')⟩

theorem relabel [Nonempty X] (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s := by
  constructor
  · intro hg s
    have : Nonempty Y := ⟨g (Classical.arbitrary X)⟩
    obtain ⟨h,-,hh⟩ := (he.entry (f (Classical.arbitrary Y) s) s (fun _ => True) trivial
      (fun x => f (g x) s)).mp ⟨(hf.from_leg s id).pull hg, fun _ => trivial⟩
    refine ⟨Equiv.ofBijective h ⟨?_,?_⟩, fun x => (hh x).symm⟩
    · intro a b
      obtain ⟨x,rfl⟩ := he.onto s a
      obtain ⟨y,rfl⟩ := he.onto s b
      change h (e x s) = h (e y s) → e x s = e y s
      rw [← hh,← hh,← hf.2,← he.2,hg.rel_iff g.injective]
      exact id
    · intro a
      obtain ⟨y,rfl⟩ := hf.onto s a
      obtain ⟨x,rfl⟩ := g.surjective y
      exact ⟨_,(hh x).symm⟩
  · intro H s x y hxy
    obtain ⟨h,hh⟩ := H s
    rw [hf.2,← hh,← hh,(he.2 s ..).mp hxy]

end Frame

theorem Factors.pure [Fintype S] [CommMonoid K] (f : Factors K L) :
    L.Pure f.val := Layout.pure_prod (fun s _ => (f.at_leg s).pure)

theorem LegMaps.res [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) : L.Res t M (send f t) :=
  Layout.res_kernel t f.pure

theorem pure_factors [Fintype S] [Nonempty S] [CommMonoid K] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val := by
  constructor
  · intro h
    obtain ⟨f,hf,h⟩ := h.factor_all
    exact ⟨⟨f,hf⟩,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.pure

theorem res_legMaps [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t := by
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := (L.res_iff M ..).mp h
    obtain ⟨f,rfl⟩ := (pure_factors _ k).mp hk
    exact ⟨f,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.res t

theorem layout_on (L : Layout S X) (D : Set S) (hd : D.Nonempty) (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val := by
  classical
  let g : S → D := fun s => if hs : s ∈ D then ⟨s,hs⟩ else ⟨hd.choose, hd.choose_spec⟩
  refine ⟨L.map g,?_⟩
  rw [← Layout.map_comp, L.map_congr (g := id), L.map_id]
  intro s hs
  simp [g, h hs]


theorem arrayLaws : ArrayLaws where
  cartesian := Frame.cartesian
  available := Frame.available
  product := Frame.product
  pi := Frame.pi
  group := Frame.group
  relabel := Frame.relabel
  entry := Frame.entry
  from_leg := Frame.from_leg
  pure := pure_factors
  res := res_legMaps
  supp := Frame.supp
  finite L := L.finite_supp
  onSet := layout_on
  pure_map hf L t := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g
  res_map hf L M t u := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Basic ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical



section
variable {K E X : Type} [Field K]


abbrev lot [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj


def Fits (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c


abbrev wid (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

end


abbrev legs {I S : Type} (D : I → Type) (a : I → S) :=
  Layout.pi fun i => Layout.atom (a i) (D i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Singleton ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

lemma res_lone {K S : Type} [Field K] [Subsingleton S]
    {x : Obj K S} (hx : x ≠ 0) (y : Obj K S) :
    x.Res y := by
  obtain ⟨r,rfl⟩ := y.exists_rep
  rcases isEmpty_or_nonempty S with _ | ⟨⟨a⟩⟩
  · by_cases hz : r.obj = 0
    · rw [hz]; exact .zero x
    obtain ⟨i,_⟩ := r.exists_ne hz
    exact .pure hx ((r.lay.pure_const (r.val i)).congr (fun _ =>
      congrArg r.val (r.lay.separate (by simp))))
  · have h : r.lay.At a r.val :=
      fun _ _ e => congrArg r.val (r.lay.separate (fun b => Subsingleton.elim a b ▸ e))
    exact .pure hx h.pure

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section





noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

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

@[simp] lemma mat_inv_eq (G : Coord m n K) [DecidableEq m] : G.mat * G.inv = 1 := G.mat_inv
@[simp] lemma inv_mat_eq (G : Coord m n K) [DecidableEq n] : G.inv * G.mat = 1 := G.inv_mat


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

end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs ===
section


noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]


def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2

variable {I : Type} [Fintype I]

omit [Fintype X] in
private theorem tintSign (f : I → X → ℂ) (s : Finset X) :
    ∃ σ : X → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z (i) := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i + e * f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2 := by
      by_contra! bad
      have p := bad 1 (Or.inl rfl)
      have m := bad (-1) (Or.inr rfl)
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
      have a := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun i _ => parallelogram_law_with_norm ℂ (z i) (f i x))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
      linarith only [p, m, a]
    let τ (y) := if y = x then e else σ y
    refine ⟨τ, fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s, τ y * f i y = z i + e * f i x := by
      rw [Finset.sum_insert hx, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : y ≠ x := by rintro rfl; exact hx hy
        simp [τ, this]
      · simp [τ]
    simp only [t, Finset.sum_insert hx, Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)

private theorem tintMask [DecidableEq X] (f : I → X → ℂ)
    (n : ℕ) (s : Finset X) (hs : s.card < 2 ^ n) :
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hs
    exact ⟨0, 0, by simp [hs], fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    let d₀ (x) := if x ∈ s then σ x else 0
    obtain ⟨e, t, ht, ht'⟩ : ∃ (e : ℤ) (t : Finset X), t.card < 2 ^ n ∧ ∀ x,
        e * d₀ x + 2 * (if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
      · refine ⟨-1, _, b, fun x => ?_⟩
        by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
      refine ⟨1, s.filter fun x => ¬ σ x = 1, by omega, fun x => ?_⟩
      by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2 * c j), Fin.cons d₀ d, fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have a (i) : ∑ x, d₀ x * f i x = ∑ x ∈ s, σ x * f i x := by
          simp [d₀, apply_ite Int.cast, ite_mul]
        simp only [a]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j

theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩

variable {L : Layout S X} {M : Layout S Y}


theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) (b * a) := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y))
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) =
        (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum, hu, mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2

theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2

theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let : Unique X := {default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim ..}
    simp

theorem tint_pi {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i)) {b} (h : ∀ i, SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) (b ^ Fintype.card I) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc : Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl, hn]
      simp
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩

theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv

variable {K : Type} [Field K] [Fintype S]


theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure (mask i)) ∧
      (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · let gate (s : S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)).symm

private theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)


theorem benign_power [Nonempty X] {m : X × Y → K}
    (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) :=
    f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D,
    fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right
      ((n+1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have act (i y x) : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x := by
      simp only [D, g, Int.cast_mul]; ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i, y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j, y j)) with e|e
    · simp [g, e]
    · simp [g, e]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality ===
section




noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section ShortEntry

variable {x y : K} {a b : ℝ}

lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1, fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩

lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1, fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩

lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨isIntegral_one,by simp⟩

lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero]; positivity⟩

lemma ShortEntry.int (n : ℤ) (h : |(n:ℝ)| ≤ 2^a) : ShortEntry a (n : K) :=
  fun _ => ⟨isIntegral_intCast _,fun _ => by simpa using h⟩

lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1), fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)

end ShortEntry

section DualBound

variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}

lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he

lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩

lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..

lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi

lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi

lemma ticket_obj [Fintype X] (L : Layout S X) (t : X → K) :
    DualBound A c b (Raw.of L t).obj ↔ Tests A c b L t :=
  ⟨fun h => h _ _ _ rfl, Tests.ticket⟩

lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩

lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩

lemma DualBound.prune (h : DualBound A c b x)
    (g : ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)

lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl

lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)

lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl

lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]

lemma DualBound.map (h : DualBound A c b x) (f : S → S') :
    DualBound (Obj.map f '' A) c b (Obj.map f x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  change DualBound _ _ _ (Raw.of (r.lay.map f) r.val).obj
  refine Tests.ticket ?_
  obtain ⟨W,hw,hA,hg⟩ := h.tests r rfl
  exact ⟨W,hw,fun w hm => ⟨_,hA w hm,rfl⟩,hg⟩

end DualBound



section

variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}

lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩

lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩

lemma word_one : (1 : Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩

lemma word_pow (h : x ∈ Words A m) (n : ℕ) : x^n ∈ Words A (m*n) := by
  induction n with
  | zero => rw [pow_zero,mul_zero]; exact word_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact word_mul ih h

lemma words_mul (A : Alpha K S) (m n : ℕ) :
    Words A m * Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g

lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩

lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih

lemma word_prod {J : Type*} (s : Finset J) (l : J → ℕ) (w : J → Obj K S)
    (h : ∀ i ∈ s, w i ∈ Words A (l i)) :
    (∏ i ∈ s, w i) ∈ Words A (∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact word_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact word_mul h.1 (ih h.2)


def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})

lemma Alpha.generators_finite (h : A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _

lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction (p := fun m x => (Multiplicative.ofAdd m, x) ∈ Submonoid.closure A.generators) h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g

lemma words_zero (A : Alpha K S) : Words A 0 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have : IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp

lemma words_empty (hm : 0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have : IsEmpty I := ⟨hw⟩
  simp at hm

lemma word_union (h : x ∈ Words (A ∪ B) m) :
    ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j := by
  refine word_induction (p := fun m x => ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j) h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩

lemma word_singleton (h : x ∈ Words {(n,y)} m) :
    ∃ k ≤ m, m = n*k ∧ x = y^k := by
  refine word_induction (p := fun m x => ∃ k ≤ m, m = n*k ∧ x = y^k) h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j, Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩

lemma goods_of_word {U : Set (Obj K S)} (h : x ∈ Words (Packets U) m) : (m,x) ∈ Packets U := by
  refine word_induction h ?_ (fun _ _ _ h => h) ?_
  · exact ⟨1,by simp,.refl _⟩
  · rintro m x n y ⟨a,ha,g⟩ ⟨b,hb,j⟩
    exact ⟨_,pow_add U m n ▸ Set.mul_mem_mul ha hb,g.mul j⟩

lemma Packets.mono {U V : Set (Obj K S)} (h : U ⊆ V) : Packets U ⊆ Packets V :=
  fun _ ⟨x,hx,g⟩ => ⟨x, Set.pow_subset_pow_left h hx,g⟩

end



section


def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)

def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c

variable {x y : Obj K S} {a b c : ℝ}

lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _

lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩

lemma Obj.Light.zero (a : ℝ) : (0 : Obj K S).Light a :=
  ⟨Raw.zero K S,rfl,1,one_ne_zero,fun i => by rw [one_mul]; exact ShortEntry.zero _⟩

lemma Obj.Light.one : (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩

lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)

lemma Obj.Light.pow (h : x.Light a) (n : ℕ) : (x^n).Light (a*n) := by
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

open NumberField in
lemma Obj.exists_light (x : Obj K S) : ∃ a : ℝ, 0 ≤ a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k : NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd : D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j : r.X × (K →+* ℂ) => ‖j.2 (D * r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨n + bits r.X, add_nonneg (by positivity) (bits_nonneg _), r, rfl, D, hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le

private lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)

lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq

lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n, x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  refine word_induction (p := fun n x => x.Light (R*n)) g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b

end




def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ c, DualBound (Words D m) c p x


def Complete (A : Alpha K S) : Prop :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ Single A m x p

namespace Single

variable {A B : Alpha K S} {m n : ℕ} {x y : Obj K S} {p q : ℝ}

lemma mono (h : Single A m x p) (g : A ⊆ B) (l : p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩

lemma one (A : Alpha K S) : Single A 0 1 0 :=
  ⟨∅,Set.finite_empty,Set.empty_subset _,DualBound.refl word_one⟩

lemma zero (A : Alpha K S) (m : ℕ) (p : ℝ) : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, fun _ => DualBound.zero _ _ _⟩

lemma atom (h : (m,x) ∈ A) (hm : 0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩

lemma mul (h : Single A m x p) (g : Single A n y q) :
    Single A (m+n) (x*y) (p+q) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨E,f',s',t'⟩ := g
  obtain ⟨_,_,ha⟩ := y.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D ∪ E,f.union f',Set.union_subset s s',fun c =>
    ((t _).mul (c := c) (t' _) ha (hb m)).mono ?_ le_rfl le_rfl⟩
  rintro _ ⟨_,a,_,b,rfl⟩
  exact word_mul (words_mono Set.subset_union_left a)
    (words_mono Set.subset_union_right b)

lemma word (h : x ∈ Words A m) : Single A m x 0 := by
  refine word_induction h (one _) (fun _ _ hm h => atom h hm)
    (fun _ _ _ _ h g => ?_)
  simpa using h.mul g

lemma pow (h : Single A m x p) (n : ℕ) : Single A (m*n) (x^n) (p*n) := by
  induction n with
  | zero => simpa using one A
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

lemma powers (h : Single A m x p) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ n c, DualBound (Words D (m*n)) c (p*n) (x^n) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl

lemma of_finite {U : Set (Obj K S)}
    (hf : U.Finite) (h : ∀ c, DualBound U c p x)
    (g : ∀ z ∈ U, Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩

lemma of_sum [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I + q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)

end Single

lemma complete_of_basis {A : Alpha K S}
    (h : ∀ m, 0 < m → ∀ {X} [Finite X] (L : Layout S X) i,
      ∃ d : K, d ≠ 0 ∧ (m, (Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X + 0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i / d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]

lemma Live.complete {V : Set (Obj K S)} (h : Live V) :
    Complete (Packets V) := by
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩



lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]

def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}

lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩

lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _

lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h

lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute ===
section




section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section


theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section




namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]



theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]

@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]


theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m

@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m

theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p

theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p

theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]

theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m

theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a

theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p

theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p

end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation ===
section


noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]


structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x


structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)


def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma sup (h : R x a) (g : R y b) : R (x ⊔ y) (a ⊔ b) :=
  hR.sup_le (hR.trans h (hR.of_le le_sup_left)) (hR.trans g (hR.of_le le_sup_right))

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _

lemma prod {ι : Type*} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, R (f i) (g i)) :
    R (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact hR.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact hR.mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h

lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]

lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]

end IsPrice

lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm

lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv

lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)



structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩

lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd


def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)

lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩

lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)

lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))

section Impose
variable [SupDistrib A]

lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _

lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)


lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  -- Expand the join power on the left; each piece uses one or the other comparison.
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))

end Impose


def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q

lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩

lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)




lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)

omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩

namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR

lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩

include hn

lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g

include hu

lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))

lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))

end TotalOrder



lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩

lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)


theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩




structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h

lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h

lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩


theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  -- w can serve as an order unit; normalize there.
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  -- The bounds follow by consistency on powers.
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _



variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}


theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩


inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)

lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig


theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice ===
section





namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry


structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty

class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Polar ===
section



section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]


lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]

lemma radial_eq_density :
    radial = volume.withDensity (fun x => ENNReal.ofReal (2 * ‖x‖ ^ 3)⁻¹) := by
  rw [radial_def]
  refine (polar_density (g := fun r => (2 * r ^ 3)⁻¹) (by fun_prop) (by fun_prop) ?_).symm
  intro r hr
  field_simp

instance : SigmaFinite radial := by
  rw [radial_eq_density]
  infer_instance

lemma radial_ac : radial ≪ volume := by
  rw [radial_eq_density]
  exact withDensity_absolutelyContinuous _ _

open scoped RealInnerProductSpace in
lemma ae_inner_ne_radial (v : Plane) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ x ∂radial, ⟪v, x⟫ ≠ b := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply radial_ac
  let s : AffineSubspace ℝ Plane := ⟨{x | ⟪v, x⟫ = b}, by
    intro c x y z hx hy hz
    rw [Set.mem_ofPred] at hx hy hz ⊢
    rw [vsub_eq_sub, vadd_eq_add, inner_add_right, real_inner_smul_right, inner_sub_right,
      hx, hy, hz, sub_self, mul_zero, zero_add]⟩
  refine Measure.addHaar_affineSubspace _ s fun h => ?_
  have : (0 : Plane) ∈ s := by simp [h]
  exact hb ((show ⟪v, (0 : Plane)⟫ = b from this).symm.trans (inner_zero_right _))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Universal ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}

lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩

lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩

lemma addTap_embeds_iff {b : Pair} {z : Signal R L X} {e : X → Y} :
    (T.addTap b z).Embeds U e ↔
      T.Embeds U e ∧ U.Taps (Signal.rename e z) b := by
  simp [addTap, addTaps_embeds_iff]


theorem prod_embeds_iff {L' : Type} {U : Bose R L' Y} {V : Bose R (L × L') Z}
    {e : X ⊕ Y → Z} (he : Function.Injective e) :
    (T.prod U).Embeds V e ↔
      (T.comap Prod.fst).Embeds V (e ∘ Sum.inl) ∧
      (U.comap Prod.snd).Embeds V (e ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨⟨he.comp Sum.inl_injective,
        fun _ _ _ k => ⟨(h.label k).1.1, (h.label k).2⟩,
        fun x => h.row (.inl x), ?_⟩,
      ⟨he.comp Sum.inr_injective,
        fun _ _ _ k => ⟨(h.label k).1.2, (h.label k).2⟩,
        fun y => h.row (.inr y), ?_⟩⟩
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inl i)
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inr i)
  · rintro ⟨h, g⟩
    refine ⟨he, fun _ _ _ k => ⟨⟨(h.label k).1, (g.label k).1⟩, (h.label k).2⟩,
      Sum.rec h.row g.row, ?_⟩
    rintro (i | j) <;> simp only [prod, Sum.elim_inl, Sum.elim_inr,
      Signal.comap_rename, Signal.rename_rename]
    · exact h.tap i
    · exact g.tap j

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.API ===
section





noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L L' X Y I J : Type} [CommRing R] [Field K]
  {P : Pricing R K} {t : ℝ}

section model

variable [Fintype Y] [Finite I] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma model_addTaps [Finite J] (b : J → Pair) (B : J → Y → R) :
    (model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var) =
      model r (Sum.elim a b) (Sum.elim A B) := by
  refine ext rfl rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  rintro (i | j) <;> rfl

lemma prod_model :
    (T.prod (model r a A)).comap (Equiv.prodPUnit L).symm =
      (T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y))) := by
  refine ext ?_ rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  · exact View.ext fun _ _ _ => and_iff_left trivial
  · rintro (i | j)
    · rfl
    · change Signal.comap (fun _ => ()) (Signal.rename Sum.inr (Signal.lin (A j) Signal.var)) =
        Signal.lin (A j) (fun y => Signal.var (.inr y))
      simp [Signal.lin]

end model

lemma comap_weight_one [Finite X] [Finite Y] (w : BoseWeight K L X) :
    BoseWeight.comap (Equiv.prodPUnit L).symm (BoseWeight.prod w (Y := Y) (L' := Unit) 1) =
      BoseWeight.rename Sum.inl w := by
  rw [BoseWeight.prod, map_one, map_one, mul_one]
  rfl

namespace LawAt

variable [Finite L] [Finite X] (h : LawAt P t)
include h


lemma press_addModel [Fintype Y] [Finite I] (T : Bose R L X)
    (r : Y → Pair) (a : I → Pair) (A : I → Y → R) (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, h.press_comap, h.press_prod]

lemma press_mono_id {T U : Bose R L X} (e : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using h.press_mono e w

lemma press_addTaps [Finite J] {T : Bose R L X}
    {b : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (b j)) (w : BoseWeight K L X) :
    (T.addTaps b z).press P t w = T.press P t w := by
  refine le_antisymm (h.press_mono_id ?_ w) (h.press_mono_id (T.embeds_addTaps b z) w)
  exact (Embeds.refl T).addTaps fun j => by simpa using hz j

lemma press_comap_one [Finite L'] (T : Bose R L X) (e : L' ≃ L) :
    (T.comap e).press P t = T.press P t := by
  simpa only [map_one] using h.press_comap T e 1

variable [Finite Y]

lemma press_mono_one {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (e : T.Embeds U f) :
    T.press P t ≤ U.press P t := by
  simpa only [map_one] using h.press_mono e 1

lemma press_addRows_one (T : Bose R L X) (r : Y → Pair) :
    (T.addRows r).press P t = T.press P t := by
  simpa only [map_one] using h.press_addRows T r 1

lemma press_prod_one [Finite L'] (T : Bose R L X) (U : Bose R L' Y) :
    (T.prod U).press P t = T.press P t + U.press P t := by
  simpa only [BoseWeight.prod_one_one] using h.press_prod T U 1 1

end LawAt

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Projection ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {t a x : ℝ}

private theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp), integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp

private theorem radial_sq {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (f (y ^ 2 + z ^ 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * π * r * f (r ^ 2)) := by
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 ^ 2 + p.2 ^ 2))) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  dsimp only
  rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π * r), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  ac_rfl

private theorem measurable_kernel (t) : Measurable (kernel t) := by
  unfold kernel
  fun_prop

private theorem lintegral_kernel (ht : 0 < t) (hx : x ≠ 0) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2))) =
      ENNReal.ofReal (axis t |x|) := by
  simp_rw [add_assoc]
  rw [radial_sq (f := fun r => kernel t (√(x ^ 2 + r))) ((measurable_kernel t).comp (by fun_prop)),
    ftc (f := fun r => axis t (√(x ^ 2 + r ^ 2)))]
  · simp [sqrt_sq_eq_abs]
  · intro r hr
    have h : 0 < x ^ 2 + r ^ 2 := by positivity
    convert! (hasDerivAt_neg_axis ht (sqrt_pos_of_pos h)).comp r
      ((((hasDerivAt_id' r).fun_pow 2).const_add (x ^ 2)).sqrt h.ne') using 1
    dsimp
    field_simp
  · intro r (hr : 0 < r)
    exact mul_nonneg (by positivity) (kernel_nonneg ht (sqrt_nonneg _))
  · exact (tendsto_axis ht).comp (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide))))

variable {u : Plane}

private theorem coordinates (hu : ‖u‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ P, f ⟪u, P⟫ (‖P‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x (x ^ 2 + y ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : Plane ≃ₗᵢ[ℝ] ℂ, e u = 1 := by
    let e := Complex.orthonormalBasisOneI.repr.symm
    exact ⟨e.trans (ℝ ∙ (e u - 1))ᗮ.reflection, Submodule.reflection_sub (by simp [hu])⟩
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 (p.1 ^ 2 + p.2 ^ 2)) :=
    hf.comp (f := fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
    ← (Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving).lintegral_comp hm]
  refine lintegral_congr fun P => ?_
  rw [← e.inner_map_map, he, Complex.inner, map_one, mul_one, ← e.norm_map P,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl

theorem measurable_density (t) : Measurable (density t) := by
  unfold density
  exact Measurable.lintegral_prod_right' (f := fun p : Plane × ℝ => ENNReal.ofReal (kernel t (√(‖p.1‖ ^ 2 + p.2 ^ 2)))) (ENNReal.measurable_ofReal.comp ((measurable_kernel t).comp (by fun_prop)))


theorem projection (ht : 0 < t) (hu : ‖u‖ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f ⟪u, P⟫ ∂(bose t) = ∫⁻ x, ENNReal.ofReal (axis t |x|) * f x := by
  rw [bose_def ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_density t) (by fun_prop)]
  have hm1 : Measurable (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal (kernel t (√(p.1.2 + p.2 ^ 2)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_kernel t).comp (Real.continuous_sqrt.measurable.comp ((measurable_snd.comp measurable_fst).add (measurable_snd.pow_const 2))))
  have hm2 : Measurable (Function.uncurry fun x r => (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x) :=
    (Measurable.lintegral_prod_right' hm1).mul (hf.comp measurable_fst)
  apply (coordinates hu (f := fun x r =>
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x) hm2).trans
  apply lintegral_congr_ae
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x hx
  rw [lintegral_mul_const _ (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (kernel t (√(x ^ 2 + p.1 ^ 2 + p.2 ^ 2)))) (ENNReal.measurable_ofReal.comp ((measurable_kernel t).comp (by fun_prop)))), lintegral_kernel ht hx]

theorem mass (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    bose t {P | a < ⟪u, P⟫} = ENNReal.ofReal (tail t a) := by
  have h := projection ht hu (f := (Ioi a).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  simp only [← indicator_comp_right (fun P => ⟪u, P⟫),
    ← indicator_mul_right _ (fun x => ENNReal.ofReal (axis t |x|)), Pi.one_apply, mul_one] at h
  rw [lintegral_indicator measurableSet_Ioi] at h
  refine (lintegral_indicator_one (by measurability)).symm.trans (h.trans ?_)
  apply ftc _ _ (tendsto_tail ht)
  · intro x hx
    rw [abs_of_pos (ha.trans_le hx)]
    exact hasDerivAt_neg_tail ht (ha.trans_le hx)
  · intro x _
    unfold axis
    positivity

private theorem unit_hinge (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (potential t a) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (tail t (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass ht hu (by positivity)
    _ = _ := by
      rw [ftc (f := fun x => potential t (x + a)), zero_add]
      · intro x hx
        exact (hasDerivAt_neg_potential ht (add_pos_of_nonneg_of_pos hx ha)).comp_add_const x a
      · exact fun _ hx => tail_nonneg ht (add_pos hx ha)
      · exact (tendsto_potential ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)

theorem lintegral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (‖u‖ * potential t (a / ‖u‖)) := by
  by_cases h : u = 0
  · simp [h, posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hu : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu.ne']
  rw [ENNReal.ofReal_mul hu.le, ← unit_hinge ht h1 (div_pos ha hu), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun P => ?_
  simp only [← ENNReal.ofReal_mul hu.le, posPart_def, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hu.ne',
    mul_div_cancel₀ _ hu.ne']

theorem integrable_hinge (t : ℝ) (u : Plane) (ha : 0 < a) :
    Integrable (fun P => (⟪u, P⟫ - a)⁺) (bose t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bose_of_nonpos ht]
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => posPart_nonneg _)).mpr ?_⟩
  rw [lintegral_hinge ht u ha]
  exact ENNReal.ofReal_lt_top

theorem potential_nonneg (ht : 0 < t) (ha : 0 ≤ a) : 0 ≤ potential t a :=
  neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sub_le_self _ (by positivity)))

theorem integral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫ P, (⟪u, P⟫ - a)⁺ ∂(bose t) = ‖u‖ * potential t (a / ‖u‖) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    lintegral_hinge ht u ha, ENNReal.toReal_ofReal
      (mul_nonneg (norm_nonneg _) (potential_nonneg ht (by positivity)))]

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Conv ===
section


noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace PL
variable {f g h k l : PL}

lemma FiniteConv.symm (h : f.FiniteConv g) : g.FiniteConv f := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, fun P => by simpa [add_comm] using h (-P)⟩

lemma FiniteConv.mono (hc : f.FiniteConv g) (hf : f ≤ h) (hg : g ≤ k) :
    h.FiniteConv k := by
  obtain ⟨M, h⟩ := hc
  exact ⟨M, fun P => (h P).trans (add_le_add (hf _) (hg _))⟩

lemma finiteConv_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : f.FiniteConv g :=
  ⟨0, fun _ => add_nonneg (hf _) (hg _)⟩


def IsConv (f g h : PL) : Prop :=
  (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
  (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)

lemma isConv_of_le (lower : ∀ P Q, h (P + Q) ≤ f P + g Q)
    (upper : ∀ X, ∃ P Q, P + Q = X ∧ f P + g Q ≤ h X) : IsConv f g h := by
  refine ⟨lower, fun X => ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := upper X
  exact ⟨P, Q, rfl, (lower _ _).antisymm e⟩

lemma IsConv.finiteConv (hc : IsConv f g h) : f.FiniteConv g :=
  ⟨h 0, fun P => by simpa using hc.1 P (-P)⟩

lemma IsConv.le_iff (hc : IsConv f g h) :
    k ≤ h ↔ ∀ P Q, k (P + Q) ≤ f P + g Q := by
  refine ⟨fun e P Q => (e _).trans (hc.1 P Q), fun e X => ?_⟩
  obtain ⟨P, Q, rfl, he⟩ := hc.2 X
  rw [he]
  exact e _ _

lemma IsConv.unique (hc : IsConv f g h) (hc' : IsConv f g k) : h = k :=
  le_antisymm (hc'.le_iff.mpr hc.1) (hc.le_iff.mpr hc'.1)

lemma IsConv.symm (hc : IsConv f g h) : IsConv g f h := by
  constructor
  · intro P Q
    simpa [add_comm] using hc.1 Q P
  · intro X
    obtain ⟨P, Q, rfl, e⟩ := hc.2 X
    exact ⟨Q, P, add_comm .., e.trans (add_comm ..)⟩

lemma IsConv.inf_left (hf : IsConv f h k) (hg : IsConv g h l) :
    IsConv (f ⊓ g) h (k ⊓ l) := by
  apply isConv_of_le
  · intro P Q
    rw [inf_apply, inf_apply, min_add]
    exact min_le_min (hf.1 _ _) (hg.1 _ _)
  · intro X
    simp only [inf_apply]
    rcases le_total (k X) (l X) with h | h
    · rw [min_eq_left h]
      obtain ⟨P, Q, rfl, e⟩ := hf.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_left ..) le_rfl⟩
    · rw [min_eq_right h]
      obtain ⟨P, Q, rfl, e⟩ := hg.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_right ..) le_rfl⟩

lemma IsConv.inf_right (hf : IsConv h f k) (hg : IsConv h g l) :
    IsConv h (f ⊓ g) (k ⊓ l) :=
  (hf.symm.inf_left hg.symm).symm


lemma exists_cvx_isConv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    ∃ h, h.Cvx ∧ IsConv f g h := by
  obtain ⟨s, hs, ef⟩ := hf
  obtain ⟨t, ht, eg⟩ := hg
  obtain ⟨u, hu, elim⟩ := Pair.matching s t
  let F (x : Pair × Pair) := x.1.pl + const x.2.b
  have upper (X r) (h : ∀ x ∈ u, F x X ≤ r) :
      ∃ P Q, P + Q = X ∧ f P + g Q ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim X r h
    refine ⟨P, Q, e, ?_⟩
    rw [ef, eg, sup'_apply, sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra hempty
    obtain ⟨M, hM⟩ := hc
    obtain ⟨P, Q, e, h⟩ := upper 0 (M - 1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    have : Q = -P := by linear_combination (norm := abel) e
    subst Q
    linarith [hM P]
  refine ⟨u.sup' hn F, cvx_sup' hn (fun x _ => x.1.cvx.add (cvx_const _)), ?_⟩
  apply isConv_of_le
  · intro P Q
    rw [sup'_apply]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hsx, htx, e⟩ := hu _ hx
    calc
      _ = x.1.pl P + x.2.pl Q := by
        simp only [F, add_apply, const_apply, Pair.pl_apply, Pair.apply_def, e, inner_add_right]
        ring
      _ ≤ _ := by
        rw [ef, eg]
        exact add_le_add (Pair.pl_le_of_mem_convexHull hs hsx P)
          (Pair.pl_le_of_mem_convexHull ht htx Q)
  · exact fun X => upper _ _ (fun x hx => Finset.le_sup' F hx X)

lemma exists_isConv (hc : f.FiniteConv g) : ∃ h, IsConv f g h := by
  induction f using PL.inf_induction with
  | base f hf =>
    induction g using PL.inf_induction with
    | base g hg =>
      obtain ⟨_, _, h⟩ := exists_cvx_isConv hf hg hc
      exact ⟨_, h⟩
    | inf _ _ h k =>
      obtain ⟨_, h⟩ := h (hc.mono le_rfl inf_le_left)
      obtain ⟨_, k⟩ := k (hc.mono le_rfl inf_le_right)
      exact ⟨_, h.inf_right k⟩
  | inf _ _ h k =>
    obtain ⟨_, h⟩ := h (hc.mono inf_le_left le_rfl)
    obtain ⟨_, k⟩ := k (hc.mono inf_le_right le_rfl)
    exact ⟨_, h.inf_left k⟩

lemma FiniteConv.isConv (hc : f.FiniteConv g) : IsConv f g (f.conv g) :=
  Classical.epsilon_spec (exists_isConv hc)

lemma IsConv.conv_eq (hc : IsConv f g h) : f.conv g = h :=
  hc.finiteConv.isConv.unique hc

lemma Cvx.conv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    (f.conv g).Cvx := by
  obtain ⟨_, h, h'⟩ := exists_cvx_isConv hf hg hc
  rwa [h'.conv_eq]

namespace FiniteConv
variable (hc : f.FiniteConv g)
include hc

lemma le_add (P Q) : f.conv g (P + Q) ≤ f P + g Q := hc.isConv.1 _ _

lemma attain (X) : ∃ P Q, P + Q = X ∧ f.conv g X = f P + g Q := hc.isConv.2 _

lemma le_iff : h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := hc.isConv.le_iff

lemma le_apply_iff (X : Plane) (r : ℝ) :
    r ≤ f.conv g X ↔ ∀ P Q, P + Q = X → r ≤ f P + g Q := by
  constructor
  · rintro h P Q rfl
    exact h.trans (hc.le_add P Q)
  · intro h
    obtain ⟨P, Q, e, e'⟩ := hc.attain X
    exact (h _ _ e).trans e'.ge

lemma conv_comm : f.conv g = g.conv f := hc.isConv.symm.conv_eq.symm

lemma conv_mono (hf : f ≤ h) (hg : g ≤ k) : f.conv g ≤ h.conv k :=
  (hc.mono hf hg).le_iff.mpr (fun P Q => (hc.le_add P Q).trans (add_le_add (hf _) (hg _)))

end FiniteConv

lemma le_conv_iff :
    f.FiniteConv g ∧ h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := by
  refine ⟨fun ⟨hc, h⟩ => hc.le_iff.mp h, fun H => ?_⟩
  have hc : f.FiniteConv g := ⟨h 0, fun P => by simpa using H P (-P)⟩
  exact ⟨hc, hc.le_iff.mpr H⟩

lemma conv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f.conv g :=
  (finiteConv_of_nonneg hf hg).le_iff.mpr (fun _ _ => add_nonneg (hf _) (hg _))

lemma finiteConv_of_bound (X : Plane) (b : ℝ)
    (H : ∀ P Q, P + Q = X → b ≤ f P + g Q) : f.FiniteConv g := by
  obtain ⟨K, hK⟩ := g.exists_lipschitz
  refine ⟨b - K * ‖X‖, fun P => ?_⟩
  have h : g (X + -P) - g (-P) ≤ K * ‖X‖ := by
    apply (le_abs_self _).trans
    simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (X + -P) (-P)
  linarith [H P (X + -P) (by abel)]

lemma finiteConv_inf_left :
    (f ⊓ g).FiniteConv h ↔ f.FiniteConv h ∧ g.FiniteConv h :=
  ⟨fun hc => ⟨hc.mono inf_le_left le_rfl, hc.mono inf_le_right le_rfl⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_left hg.isConv).finiteConv⟩

lemma finiteConv_inf_right :
    h.FiniteConv (f ⊓ g) ↔ h.FiniteConv f ∧ h.FiniteConv g :=
  ⟨fun hc => ⟨hc.mono le_rfl inf_le_left, hc.mono le_rfl inf_le_right⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_right hg.isConv).finiteConv⟩

lemma conv_inf_left (hf : f.FiniteConv h) (hg : g.FiniteConv h) :
    (f ⊓ g).conv h = f.conv h ⊓ g.conv h :=
  (hf.isConv.inf_left hg.isConv).conv_eq

lemma conv_inf_right (hf : h.FiniteConv f) (hg : h.FiniteConv g) :
    h.conv (f ⊓ g) = h.conv f ⊓ h.conv g :=
  (hf.isConv.inf_right hg.isConv).conv_eq

section
variable {ι : Type*} {s : Finset ι}

lemma isConv_inf' (hs : s.Nonempty) {f g : ι → PL}
    (hc : ∀ i ∈ s, IsConv (f i) h (g i)) :
    IsConv (s.inf' hs f) h (s.inf' hs g) := by
  apply isConv_of_le
  · intro P Q
    rw [inf'_apply, inf'_apply]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => f i P)
    rw [e]
    exact (Finset.inf'_le _ hi).trans ((hc _ hi).1 P Q)
  · intro X
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => g i X)
    obtain ⟨P, Q, hx, e'⟩ := (hc i hi).2 X
    refine ⟨P, Q, hx, ?_⟩
    rw [inf'_apply, inf'_apply, e, e']
    exact add_le_add (Finset.inf'_le (fun i => f i P) hi) le_rfl

lemma conv_inf'_left (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, (f i).FiniteConv h) :
    (s.inf' hs f).conv h = s.inf' hs (fun i => (f i).conv h) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv)).conv_eq

lemma conv_inf'_right (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, h.FiniteConv (f i)) :
    h.conv (s.inf' hs f) = s.inf' hs (fun i => h.conv (f i)) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.conv_eq

lemma finiteConv_inf'_left (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).FiniteConv h ↔ ∀ i ∈ s, (f i).FiniteConv h :=
  ⟨fun hc _ hi => hc.mono (Finset.inf'_le _ hi) le_rfl,
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv)).finiteConv⟩

lemma finiteConv_inf'_right (hs : s.Nonempty) (f : ι → PL) :
    h.FiniteConv (s.inf' hs f) ↔ ∀ i ∈ s, h.FiniteConv (f i) :=
  ⟨fun hc _ hi => hc.mono le_rfl (Finset.inf'_le _ hi),
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.finiteConv⟩

end


lemma FiniteConv.split_iff (hc : f.FiniteConv g) (p : Pair) :
    p.pl ≤ f.conv g ↔ ∃ a b : ℝ, a + b = p.b ∧
      (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g := by
  rw [hc.le_iff]
  constructor
  · intro H
    let F (P : Plane) := f P - ⟪p.site, P⟫
    let G (Q : Plane) := g Q - ⟪p.site, Q⟫
    have h (Q P) : p.b - G Q ≤ F P := by
      specialize H P Q
      rw [Pair.pl_apply, Pair.apply_def, inner_add_right] at H
      dsimp [F, G]
      linarith
    let a := ⨅ P, F P
    refine ⟨a, p.b - a, by ring, fun P => ?_, fun Q => ?_⟩
    · have ha : a ≤ F P := by
        apply ciInf_le
        exact ⟨_, Set.forall_mem_range.mpr (h 0)⟩
      exact add_le_of_le_sub_left ha
    · have ha : p.b - G Q ≤ a := le_ciInf (h Q)
      rw [Pair.pl_apply, Pair.mk_apply]
      dsimp [G] at ha
      linarith
  · rintro ⟨a, b, e, h, k⟩ P Q
    refine le_trans ?_ (add_le_add (h P) (k Q))
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right]
    linarith

lemma FiniteConv.split (hc : f.FiniteConv g) {p : Pair} (hp : p.pl ≤ f.conv g) :
    ∃ a b : ℝ, a + b = p.b ∧ (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g :=
  (hc.split_iff p).mp hp

lemma IsConv.smul (hc : IsConv f g h) {a : ℝ} (ha : 0 ≤ a) :
    IsConv (a • f) (a • g) (a • h) := by
  constructor
  · intro P Q
    rw [smul_apply, smul_apply, smul_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.1 P Q) ha
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 X
    exact ⟨P, Q, e, by simp only [smul_apply, e', mul_add]⟩

lemma IsConv.preScale (hc : IsConv f g h) {a : ℝ} (ha : a ≠ 0) :
    IsConv (f.preScale a) (g.preScale a) (h.preScale a) := by
  constructor
  · intro P Q
    rw [preScale_apply, smul_add]
    exact hc.1 _ _
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 (a • X)
    refine ⟨a⁻¹ • P, a⁻¹ • Q, ?_, ?_⟩
    · rw [← smul_add, e, inv_smul_smul₀ ha]
    · simp only [preScale_apply, smul_inv_smul₀ ha, e']

lemma IsConv.rescale (hc : IsConv f g h) {a : ℝ} (ha : 0 < a) :
    IsConv (f.rescale a) (g.rescale a) (h.rescale a) :=
  (hc.preScale ha.ne').smul (inv_nonneg.mpr ha.le)

lemma FiniteConv.rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).FiniteConv (g.rescale a) :=
  (hc.isConv.rescale ha).finiteConv

lemma FiniteConv.conv_rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).conv (g.rescale a) = (f.conv g).rescale a :=
  (hc.isConv.rescale ha).conv_eq

lemma Homog.conv (hf : f.Homog) (hg : g.Homog) (hc : f.FiniteConv g) :
    (f.conv g).Homog := by
  have H (a : ℝ) (ha : 0 < a) (P) : f.conv g (a • P) = a * f.conv g P := by
    have h := hc.conv_rescale ha
    rw [hf.rescale_eq ha, hg.rescale_eq ha] at h
    have hp := DFunLike.congr_fun h P
    rw [rescale_apply, eq_div_iff_mul_eq ha.ne'] at hp
    rw [← hp, mul_comm]
  intro a ha P
  rcases ha.eq_or_lt with rfl | ha
  · have h := H 2 (by norm_num) 0
    simp only [smul_zero] at h
    rw [zero_smul, zero_mul]
    linarith
  · exact H a ha P

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Transform ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical


theorem Word.prod_finsum {D K : Type*} [AddCommMonoid D] [Field K] {N : ℕ}
    (u : Fin N → D → K) (hu : ∀ i, (Function.support (u i)).Finite)
    [∀ d : D, Fintype (Word N d)]
    (t : Finset D)
    (ht : ∀ d (w : Word N d), (∀ i, u i (w i) ≠ 0) → d ∈ t) :
    ∏ i, ∑ᶠ d, u i d = ∑ d ∈ t, ∑ w : Word N d, ∏ i, u i (w i) := by
  let s i := (hu i).toFinset
  let S := Fintype.piFinset s
  have hS (x) : x ∈ S ↔ ∀ i, u i (x i) ≠ 0 := by simp [S, s]
  have each (i) : ∑ᶠ d, u i d = ∑ d ∈ s i, u i d :=
    finsum_eq_sum_of_support_subset _ (by simp [s])
  have hm (x) (hx : x ∈ S) : ∑ i, x i ∈ t := ht _ ⟨x, rfl⟩ ((hS x).mp hx)
  simp_rw [each]
  rw [Finset.prod_univ_sum, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let fiber := S.filter fun x => ∑ i, x i = d
  rw [← Finset.sum_attach fiber]
  let e (x : fiber) : Word N d := ⟨x, (Finset.mem_filter.mp x.property).2⟩
  refine Finset.sum_of_injOn e ?_ (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ h => Subtype.ext (congrArg Word.val h)
  · intro w _ hw
    by_contra h
    have hmem : w.val ∈ fiber := Finset.mem_filter.mpr
      ⟨(hS _).mpr (fun i => Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ i)), w.sum_eq⟩
    exact hw ⟨⟨_, hmem⟩, Finset.mem_attach .., rfl⟩

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]

structure Transform (v : AbsoluteValue K ℝ)
    (a : Graded K L X I) (b : Graded K L' Y J)
    (η : ℝ) (R Q : Type) [CommSemiring R] where
  φ : R →+* K
  hv : ∀ x, v (φ x) ≤ 1
  f : L → L'
  B : View Plane L'
  hf : B.comap f ≤ a.label.center
  s : Plane
  g : L' → Q
  hl : b.label.center ≤ B ⊔ View.copy s g
  U : L → Deg X I → Deg Y J → Q → R
  hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
    (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2)
  hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite
  hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
    ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j)
  hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η


abbrev Indices (L : Type) (N : ℕ) (d : Deg X I) := (Fin N → L) × Word N d

namespace Transform

variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}


abbrev Extra (m n : ℕ) (e : Deg Y J) :=
  (Fin m → Word n e) × (Fin (m * n) → Set.range T.g)


abbrev Dst (m n : ℕ) (e : Deg Y J) := (Fin (m * n) → L') × T.Extra m n e


def deg (z : T.Extra m n e) (i : Fin (m * n)) : Deg Y J :=
  let j := finProdFinEquiv.symm i
  z.1 j.1 j.2

theorem sum_deg (z : T.Extra m n e) : ∑ i, T.deg z i = m • e := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [deg]


def output (m n : ℕ) (e : Deg Y J) (y : T.Dst m n e) : K :=
  ∏ i, if T.g (y.1 i) = y.2.2 i then b.coeff (y.1 i) (T.deg y.2 i) else 0


def term (z : T.Extra m n e) (i : Fin (m * n)) (l : L) (d : Deg X I) : K :=
  a.coeff l d * T.φ (T.U l d (T.deg z i) (z.2 i))


def piece (m n : ℕ) (e : Deg Y J) (d : Deg X I) (y : T.Dst m n e) : K :=
  ∑ᶠ x : Indices L (m * n) d,
    if T.f ∘ x.1 = y.1 then ∏ i, T.term y.2 i (x.1 i) (x.2 i) else 0


def Live (m n : ℕ) (e : Deg Y J) (d : Deg X I) : Prop :=
  ∃ (z : T.Extra m n e) (x : Indices L (m * n) d), ∀ i, T.term z i (x.1 i) (x.2 i) ≠ 0

theorem live (h : T.piece m n e d ≠ 0) : T.Live m n e d := by
  by_contra! hn
  apply h
  funext y
  refine finsum_eq_zero_of_forall_eq_zero (fun x => ?_)
  split
  · by_contra h
    exact hn ⟨_, x, fun i => Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ i)⟩
  · rfl

theorem score (h : T.Live m n e d) :
    m * b.score e ≤ a.score d + (m * n : ℕ) * η := by
  obtain ⟨z, x, h⟩ := h
  have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => T.hscore _ _ _ _ (h i))
  simpa [← map_sum, sum_deg, Finset.sum_add_distrib] using this

theorem bound [Finite L] [Finite L'] (e : Deg Y J) :
    ∃ D : Deg X I, ∀ m n d, T.Live m n e d → d ≤ (m * n) • D := by
  obtain ⟨D, hD⟩ := (Set.finite_iUnion fun l : L =>
    Set.finite_iUnion fun k : Set.Iic e =>
    Set.finite_iUnion fun j : Set.range T.g => T.hfin l k j).bddAbove
  refine ⟨D, ?_⟩
  rintro m n d ⟨z, x, h⟩
  have each (i) : x.2 i ≤ D := by
    have hle : T.deg z i ≤ e := by unfold deg; exact Word.le ..
    exact hD (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨T.deg z i, hle⟩,
      Set.mem_iUnion.mpr ⟨_, h i⟩⟩⟩)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)


private theorem expand [Fintype L] (y : T.Dst m n e) (i : Fin (m * n)) :
    (if T.g (y.1 i) = y.2.2 i then b.coeff (y.1 i) (T.deg y.2 i) else 0) =
      ∑ l, if T.f l = y.1 i then ∑ᶠ d, T.term y.2 i l d else 0 := by
  rw [T.hcoeff, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (fun l => by simp) _

theorem output_eq_sum [Finite L] (t : Finset (Deg X I)) (ht : ∀ d, T.Live m n e d → d ∈ t) :
    T.output m n e = ∑ d ∈ t, T.piece m n e d := by
  let := Fintype.ofFinite L
  let (d : Deg X I) := Fintype.ofFinite (Word (m * n) d)
  funext y
  simp_rw [output, T.expand, Finset.sum_apply, piece, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type]
  rw [Fintype.prod_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, funext_iff,
    Function.comp_apply]
  split
  · exact Word.prod_finsum _ (fun _ => T.hfin ..) _ (fun d w h => ht d ⟨_, ⟨l, w⟩, h⟩)
  · simp




def attach (x : Fin m → Indices L' n e) : T.Dst m n e :=
  let a i := let j := finProdFinEquiv.symm i; (x j.1).1 j.2
  (a, fun j => (x j).2, fun i => ⟨T.g (a i), ⟨_, rfl⟩⟩)

private theorem attach_label (x : Fin m → Indices L' n e) (j : Fin m × Fin n) :
    (T.attach x).1 (finProdFinEquiv j) = (x j.1).1 j.2 := by
  simp only [attach, Equiv.symm_apply_apply]

theorem attach_injective : Function.Injective (T.attach (m := m) (n := n) (e := e)) := by
  intro x y h
  funext j
  refine Prod.ext (funext fun i => ?_) (congrArg (fun z => z.2.1 j) h)
  simpa only [attach_label] using congrFun (congrArg Prod.fst h) (finProdFinEquiv (j, i))

theorem output_attach (x : Fin m → Indices L' n e) :
    T.output m n e (T.attach x) = tpow (b.sector n e) m x := by
  rw [output, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [attach, deg, Equiv.symm_apply_apply, ↓reduceIte]
  rfl

theorem mem_range_attach (y : T.Dst m n e) (h : T.output m n e y ≠ 0) :
    y ∈ Set.range T.attach := by
  rw [output, Finset.prod_ite_zero] at h
  have hg : ∀ i ∈ Finset.univ, T.g (y.1 i) = y.2.2 i := by
    by_contra hc
    exact h (ite_eq_right hc)
  let x (j : Fin m) : Indices L' n e := (fun k => y.1 (finProdFinEquiv (j, k)), y.2.1 j)
  have h₁ : (T.attach x).1 = y.1 := by
    funext i
    obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective i
    rw [attach_label]
  refine ⟨x, Prod.ext h₁ (Prod.ext rfl (funext fun i => Subtype.ext ?_))⟩
  change T.g ((T.attach x).1 i) = _
  rw [h₁, hg i (Finset.mem_univ i)]


def extraLayout (m n : ℕ) (e : Deg Y J) : Layout Plane (T.Extra m n e) :=
  ((b.wordLayout n e).pow m).prod (.atom T.s _)

variable [Finite L']


def dstView (m n : ℕ) (e : Deg Y J) : View Plane (T.Dst m n e) :=
  (T.B.pow (m * n)).prod (T.extraLayout m n e).view

theorem sectorView_le :
    (b.sectorView n e).pow m ≤ (T.dstView m n e).comap T.attach := by
  rw [sectorView_eq]
  intro s x y h j
  refine ⟨fun k => T.hl ?_, h.2.1 j⟩
  let i := finProdFinEquiv (j, k)
  have ex : (T.attach x).1 i = (x j).1 k := attach_label ..
  have ey : (T.attach y).1 i = (y j).1 k := attach_label ..
  beta_reduce
  rw [← ex, ← ey]
  exact ⟨h.1 i, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩

end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation ===
section




section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

section mass
variable (f g : Profile)

lemma integrable : Integrable f angular := f.continuous.integrable_angular

theorem mass_mono : Monotone mass :=
  fun f g => integral_mono f.integrable g.integrable

theorem mass_nonneg : 0 ≤ f.mass :=
  mass_zero ▸ mass_mono f.zero_le

theorem mass_add : (f + g).mass = f.mass + g.mass :=
  integral_add f.integrable g.integrable

theorem mass_sup_add_mass_inf :
    (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, ← mass_add]
  congr 1
  apply Profile.ext; intro _
  exact max_add_min ..

theorem mass_scale {a : ℝ} (ha : 0 ≤ a) : (f.scale a).mass = a * f.mass := by
  simp_rw [mass, scale_apply _ ha]
  exact integral_const_mul ..

end mass

section span

theorem span_union (s t : Finset Plane) : span (s ∪ t) = span s ⊔ span t := by
  rw [span, Cell.hull_union, Cell.profile_sup]
  rfl

@[simp]
theorem span_insert_zero (s : Finset Plane) : span (insert 0 s) = span s := by
  rw [span, Cell.hull_insert, Cell.seg_zero, sup_eq_right.mpr (Cell.zero_le _)]
  rfl

theorem span_add {s t : Finset Plane} (hs : 0 ∈ s) (ht : 0 ∈ t) :
    span (s + t) = span s + span t := by
  rw [span, Cell.hull_add s t hs ht, Cell.profile_add]
  rfl

theorem span_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    span (s.image (a • ·)) = (span s).scale a := by
  rw [span, Cell.hull_image_smul, Cell.profile_smul _ ha]
  rfl

end span

section masks
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
variable (s : ι → Finset Plane) (t : κ → Finset Plane)

theorem mask_sumElim :
    mask (Sum.elim s t) = mask s ⊓ mask t := by
  apply eq_of_forall_le_iff
  intro
  simp [le_mask]

theorem mask_comp (i : κ → ι) (hi : Function.Surjective i) :
    mask (s ∘ i) = mask s := by
  apply eq_of_forall_le_iff
  intro
  rw [le_mask, le_mask]
  symm
  exact hi.forall

theorem mask_transform_apply (u : ι → Finset Plane) (p : Plane)
    (F : ℝ → ℝ) (hF : Monotone F) (hu : ∀ i, span (u i) p = F (span (s i) p)) :
    mask u p = F (mask s p) := by
  obtain ⟨j, hj⟩ := exists_mask_eq s p
  refine le_antisymm ((mask_le _ j p).trans ?_) ((le_mask_apply _).mpr fun i => ?_)
  · simp [hu, hj]
  · rw [hu]
    exact hF (mask_le s i p)

theorem mask_union_span (x : Finset Plane) :
    mask (fun i => s i ∪ x) = mask s ⊔ span x := by
  apply Profile.ext; intro p
  exact mask_transform_apply s _ p (max · (span x p))
    (fun _ _ h => max_le_max h le_rfl) (by simp [span_union])

theorem mask_union :
    mask (fun i : ι × κ => s i.1 ∪ t i.2) = mask s ⊔ mask t := by
  apply Profile.ext; intro p
  obtain ⟨i, hi⟩ := exists_mask_eq s p
  obtain ⟨j, hj⟩ := exists_mask_eq t p
  refine le_antisymm ((mask_le _ (i, j) p).trans ?_) ((le_mask_apply _).mpr fun k => ?_)
  · simp [span_union, hi, hj]
  · rw [span_union]
    exact max_le_max (mask_le s k.1 p) (mask_le t k.2 p)

theorem mask_image_smul {a : ℝ} (ha : 0 ≤ a) :
    mask (fun i => (s i).image (a • ·)) = (mask s).scale a := by
  apply Profile.ext; intro p
  rw [scale_apply _ ha]
  exact mask_transform_apply s _ p (a * ·) (fun _ _ h => mul_le_mul_of_nonneg_left h ha)
    (by simp [span_image_smul _ ha, scale_apply _ ha])

end masks


theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp


theorem exists_add_span (f : Profile) :
    ∃ s t : Finset Plane, f + span s = span t := by
  obtain ⟨K, hf⟩ := f.homog.exists_cvx_add_cell
  change (f + K.profile).toPL.Cvx at hf
  obtain ⟨L, eq⟩ := hf.exists_cell (homog _) (nonneg _)
  refine ⟨K.vertices, L.vertices, ?_⟩
  rw [span_vertices, span_vertices]
  exact toPL_injective eq.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]



def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)


def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)


variable (v : AbsoluteValue K ℝ)

lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]


theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  letI : DecidableEq A := Classical.decEq A
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (extMul K (contract (b:=b+1) K (e j)) (create (b:=b+1) K (e i))) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (extMul K (create (b:=b) K (e i)) (contract (b:=b) K (e j))) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator K]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator K]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}


lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2


lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp


lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => ite_eq_right (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl

lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2


lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)

lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩

lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)


lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure ===
section





open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}




theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))



section Monoid
variable [CommMonoid K] {T U : X → K}

theorem Pure.congr (h : V.Pure T) (e : ∀ x, T x = U x) : V.Pure U :=
  funext e ▸ h

theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩

theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl

theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {I : Type*} {s : Finset I} {T : I → X → K}
    (h : ∀ i ∈ s, V.Pure (T i)) : V.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pow (h : V.Pure T) (n : ℕ) : V.Pure (fun x => T x ^ n) := by
  induction n with
  | zero => simpa using V.pure_const (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Pure.mono (h : V.Pure T) {V' : View S X} (he : V ≤ V') : V'.Pure T := by
  obtain ⟨s, c, f, hf, e⟩ := h
  exact ⟨s, c, f, fun i => (hf i).mono he, e⟩

theorem Pure.comap (h : V.Pure T) (f : Y → X) :
    (V.comap f).Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).comap f, fun y => e (f y)⟩

theorem Pure.pull (h : V.Pure T) {f : Y → X} (hf : V.comap f ≤ W) :
    W.Pure (fun y => T (f y)) :=
  (h.comap f).mono hf

theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]

theorem Pure.map (h : V.Pure T) (p : S → S') : (V.map p).Pure T := by
  obtain ⟨s, c, g, hg, e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map p).pure)

theorem Pure.tmul (h : V.Pure T) {U : Y → K} (k : W.Pure U) :
    (V.prod W).Pure (tmul T U) :=
  ((h.comap Prod.fst).mono le_sup_left).mul ((k.comap Prod.snd).mono le_sup_right)

theorem pure_tpi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (V i).Pure (T i)) : (pi V).Pure (tpi T) :=
  pure_prod (fun i _ => ((h i).comap (fun x : ∀ i, A i => x i)).mono (le_join _ i))

theorem Pure.hom {K' : Type} [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : V.Pure T) (f : F) : V.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).comp f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩

end Monoid


theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

theorem pure_view_iff {S X K : Type} [CommMonoid K] [Finite X] (L : Layout S X) (T : X → K) :
    L.view.Pure T ↔ L.Pure T := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push ===
section





open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]

theorem push_add [Finite X] (f : X → Y) (T U : X → K) :
    push f (T + U) = push f T + push f U := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [Pi.add_apply, push_apply_filter, Finset.sum_add_distrib]

theorem push_sum {I : Type*} [Finite X] (f : X → Y) (s : Finset I) (T : I → X → K) :
    push f (∑ i ∈ s, T i) = ∑ i ∈ s, push f (T i) :=
  map_sum (⟨⟨_, push_zero f⟩, push_add f⟩ : _ →+ _) T s

theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim

theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]

theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem push_snd [Fintype X] [Finite Y] (T : X × Y → K) (y : Y) :
    push Prod.snd T y = ∑ x, T (x, y) := by
  classical
  let := Fintype.ofFinite Y
  rw [push_apply, Fintype.sum_prod_type]
  simp

theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]

end

section
variable [CommSemiring K]

theorem push_smul [Finite X] (f : X → Y) (c : K) (T : X → K) :
    push f (c • T) = c • push f T :=
  push_hom (AddMonoidHom.mulLeft c) f T

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]

theorem push_tpi {I : Type} [Fintype I] {A B : I → Type} [∀ i, Finite (A i)]
    (f : ∀ i, A i → B i) (T : ∀ i, A i → K) :
    push (fun x i => f i (x i)) (tpi T) = tpi (fun i => push (f i) (T i)) := by
  classical
  let (i : I) := Fintype.ofFinite (A i)
  funext y
  simp only [push_apply, tpi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, f i (x i) = y i
  · simp [h]
  · rw [ite_eq_right (fun e => h (congrFun e))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end




variable {S : Type}

theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)

@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  exact View.ext fun _ _ _ => by simp

@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩

section
variable [AddCommMonoid K]

@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _

theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x

theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero

theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h

theorem expand_apply_ne_zero (V : View S X) {T : X → K} {y : V.Space}
    (h : V.expand T y ≠ 0) : ∃ x, V.encode x = y ∧ T x ≠ 0 :=
  push_apply_ne_zero h

variable [Finite X]

theorem expand_add (V : View S X) (T U : X → K) :
    V.expand (T + U) = V.expand T + V.expand U :=
  push_add ..

theorem expand_sum (V : View S X) {I : Type*} (s : Finset I) (T : I → X → K) :
    V.expand (∑ i ∈ s, T i) = ∑ i ∈ s, V.expand (T i) :=
  push_sum ..

theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..

end

theorem expand_smul [CommSemiring K] [Finite X] (V : View S X) (c : K) (T : X → K) :
    V.expand (c • T) = c • V.expand T :=
  push_smul ..

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord ===
section


noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

variable (K : Type*) [Field K] [NumberField K]

private def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv


def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1

lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost
  positivity

variable {K}

private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _

private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le

variable {h : ℝ}

private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx

lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i

variable {x : 𝓞 K}


lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i


lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Split ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

variable {σ τ R : Type*} [CommSemiring R]


def sumEquivRight :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) :=
  (renameEquiv R (Equiv.sumComm σ τ)).trans sumEquiv

lemma coeff_sumEquivRight (a : MvPowerSeries (σ ⊕ τ) R) (s t) :
    coeff s (coeff t (sumEquivRight a)) = coeff (sumIndex (s, t)) a := by
  rw [sumEquivRight, AlgEquiv.trans_apply, coeff_sumEquiv, renameEquiv_apply]
  let e := Equiv.sumComm σ τ
  have h : (sumIndex (s, t)).embDomain e.toEmbedding = sumIndex (t, s) := by
    rw [Finsupp.embDomain_eq_mapDomain]
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    refine (Finsupp.mapDomain_apply e.injective _ i).trans ?_
    cases i <;> rfl
  rw [← h]
  exact coeff_embDomain_rename e.toEmbedding _ _

@[simp] lemma sumEquivRight_X_inl (i : σ) :
    sumEquivRight (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R) = C (X i) := by
  simp [sumEquivRight]

@[simp] lemma sumEquivRight_X_inr (j : τ) :
    sumEquivRight (X (Sum.inr j) : MvPowerSeries (σ ⊕ τ) R) = X j := by
  simp [sumEquivRight]

@[simp] lemma sumEquivRight_C (r : R) :
    sumEquivRight (C r : MvPowerSeries (σ ⊕ τ) R) = C (C r) := by
  simp [sumEquivRight]

private lemma map_inl (s : σ →₀ ℕ) :
    s.mapDomain Sum.inl = sumIndex (s, (0 : τ →₀ ℕ)) := by
  ext (i|i)
  · exact Finsupp.mapDomain_apply Sum.inl_injective _ i
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

@[simp] lemma sumEquivRight_rename_inl [Finite σ] (a : MvPowerSeries σ R) :
    sumEquivRight (τ := τ) (rename Sum.inl a) = C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_C]
  split
  · subst t
    rw [Finset.sum_eq_single s]
    · simp [map_inl]
    · simp [map_inl]
  · rw [map_zero]
    rw [Finset.sum_eq_zero]
    simp [map_inl]
    grind

private lemma map_inr (t : τ →₀ ℕ) :
    t.mapDomain Sum.inr = sumIndex ((0 : σ →₀ ℕ), t) := by
  ext (i|i)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · exact Finsupp.mapDomain_apply Sum.inr_injective _ i

@[simp] lemma sumEquivRight_rename_inr [Finite τ] (a : MvPowerSeries τ R) :
    sumEquivRight (σ := σ) (rename Sum.inr a) = map C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_map, coeff_C]
  split
  · subst s
    rw [Finset.sum_eq_single t]
    · simp [map_inr]
    · simp [map_inr]
  · rw [Finset.sum_eq_zero]
    simp [map_inr]
    grind

lemma coeff_block_mul [Finite σ] [Finite τ] (s t)
    (a : MvPowerSeries σ R) (b : MvPowerSeries τ R) :
    coeff (sumIndex (s, t)) (rename Sum.inl a * rename Sum.inr b) =
      coeff s a * coeff t b := by
  rw [← coeff_sumEquivRight, map_mul, sumEquivRight_rename_inl,
    sumEquivRight_rename_inr, coeff_C_mul, coeff_map, coeff_mul_C]

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Support ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {S T K X : Type} [Field K]

theorem obj_inj {f : S → T} (hf : Function.Injective f) :
    Function.Injective (Obj.map (K := K) f) := by
  rintro x y h
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [Raw.obj_eq]
  rw [← Raw.map_obj, ← Raw.map_obj, Raw.obj_eq] at h
  rcases h with ⟨e,he,h⟩|h
  · refine .inl ⟨e, fun i x y hxy => ?_, h⟩
    rw [← s.lay.rel_map_of_injective f hf]
    exact he _ ((r.lay.rel_map_of_injective f hf i x y).mpr hxy)
  · exact .inr h

theorem obj_range (f : S → T) (x : Obj K T) :
    x ∈ Set.range (Obj.map f) ↔ x.supp ⊆ Set.range f := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Obj.supp_map]
    exact Set.image_subset_range ..
  intro h
  cases isEmpty_or_nonempty S
  · by_cases hx : x = 0
    · exact ⟨0,(map_zero _).trans hx.symm⟩
    obtain ⟨r,rfl⟩ := x.exists_rep
    rw [Obj.supp_obj hx] at h
    have : Subsingleton r.X :=
      Layout.subsingleton_of_supp (L := r.lay)
        (Set.eq_empty_of_forall_notMem fun i hi => isEmptyElim (h hi).choose)
    refine ⟨(Raw.of (.subsingle S r.X) r.val).obj, ?_⟩
    rw [← Raw.map_obj, Raw.obj_eq]
    refine .inl ⟨Equiv.refl _, ?_, fun _ => rfl⟩
    intro i a b _
    rw [Subsingleton.elim (α := r.X) b a]; exact r.lay.refl _ _
  · refine ⟨Obj.map (Function.invFun f) x, ?_⟩
    rw [Obj.map_map, Obj.map_congr (g := id), Obj.map_id]
    intro y hy
    exact Function.invFun_eq (h hy)


theorem obj_cart [Finite S] (x : Obj K S) :
    ∃ (A : S → Type) (_ : ∀ s, Finite (A s)) (t : (∀ s, A s) → K),
      x = (Raw.of (cart A) t).obj := by
  by_cases hx : x = 0
  · exact ⟨fun _ => Unit, fun _ => inferInstance, 0, hx.trans (Raw.obj_zero.mpr rfl).symm⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  have : Nonempty r.X := (Raw.exists_ne hx).nonempty
  refine ⟨_,fun _ => inferInstance,r.val ∘ r.lay.legEquiv.symm, ?_⟩
  rw [Raw.obj_eq]
  exact .inl ⟨_,r.lay.local_legEquiv, fun i =>
    congrArg r.val (r.lay.legEquiv.symm_apply_apply i).symm⟩

theorem obj_finite (x : Obj K S) :
    ∃ (s : Finset S) (y : Obj K s), Obj.map (Subtype.val : s → S) y = x := by
  refine ⟨x.finite_supp.toFinset,(obj_range _ _).mpr ?_⟩
  simp


theorem glue_obj {V : Type*} (p : (s : Finset S) → Obj K s → V) :
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → V, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x) := by
  classical
  constructor
  · intro h
    have well (s t : Finset S) (x : Obj K s) (y : Obj K t)
        (he : Obj.map (Subtype.val : s → S) x = Obj.map (Subtype.val : t → S) y) :
        p s x = p t y := by
      rw [← h s (s ∪ t) Finset.subset_union_left, ← h t (s ∪ t) Finset.subset_union_right]
      apply congrArg
      apply obj_inj Subtype.val_injective
      rw [Obj.map_map, Obj.map_map]
      exact he
    choose s y hy using fun x : Obj K S => obj_finite x
    refine ⟨fun x => p _ (y x), fun t z => well _ _ _ _ (hy _), ?_⟩
    intro q hq
    exact funext fun x => (congrArg q (hy x).symm).trans (hq _ _)
  · rintro ⟨_,h,-⟩ s t hst x
    rw [← h,← h,Obj.map_map]
    rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde ===
section





noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)


def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)

theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl

theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

end Vander

theorem vander_eq_rectVandermonde [CommRing R] (n : ℕ) (z : ι → R) :
    vander n z = rectVandermonde z 1 n := by
  ext; simp [vander_apply, rectVandermonde_apply]

theorem vander_eq_vandermonde [CommRing R] (z : Fin n → R) :
    vander n z = vandermonde z := rfl

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

open Classical in

def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j

theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!

theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)

theorem lagrange_mulVec [DecidableEq ι] (r : ι → K) :
    lagrange n z *ᵥ r = fun j : Fin n => (Lagrange.interpolate univ z r).coeff j := by
  ext j
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    mulVec, dotProduct, lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem lagrange_mulVec_eval (hz : Function.Injective z)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j : Fin n => p.coeff j := by
  classical
  simp only [lagrange_mulVec, ← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]

theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc : n ≤ Fintype.card ι)
    (hz : Function.Injective z) :
    lagrange n z * vander n z = 1 := by
  ext i j
  have hd : (X ^ (j : ℕ) : K[X]).degree < Fintype.card ι := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec, dotProduct, eval_X_pow, coeff_X_pow, Matrix.mul_apply, vander_apply,
    Matrix.one_apply, Fin.val_inj] using congrFun (lagrange_mulVec_eval (n := n) hz hd) i

def vanderCoord (hc : Fintype.card ι = n) (hz : Function.Injective z) :
    Coord ι (Fin n) K where
  mat := vander n z
  inv := lagrange n z
  mat_inv := vander_mul_lagrange_of_le hc.le hz
  inv_mat := lagrange_mul_vander_of_le hc.ge hz

end Interp

theorem vandermonde_inv_eq_lagrange [Field K] {z : Fin n → K}
    (hz : Function.Injective z) : (vandermonde z)⁻¹ = lagrange n z :=
  inv_eq_right_inv (vander_mul_lagrange_of_le (Fintype.card_fin n).le hz)



section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub

private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this

private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k

theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _

theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _

open Real (exp)

theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)

end Abv

open Real (exp)

section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}

theorem small_vander (hh : 0 ≤ h) (hv : ∀ i, ‖z i‖ ≤ exp h) :
    MatSmall (n * h) (vander n z) := by
  intro i j
  rw [vander_apply, norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hh) j.isLt.le)


structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖

theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this

theorem Tame.mono (hz : Tame h z) {h' : ℝ} (le : h ≤ h') : Tame h' z where
  nonneg := hz.nonneg.trans le
  norm_le i := (hz.norm_le i).trans (Real.exp_le_exp.mpr le)
  sep i j hij := (Real.exp_le_exp.mpr (neg_le_neg le)).trans (hz.sep i j hij)

theorem Tame.small_vander (hz : Tame h z) :
    MatSmall (n * h) (vander n z) :=
  Grid.small_vander hz.nonneg hz.norm_le

variable [Fintype ι]

theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]

theorem Tame.small_coord (hz : Tame h z) (hc : Fintype.card ι = n) :
    (vanderCoord hc hz.injective).Small (n * (2 * h + 1)) := by
  subst n
  refine ⟨fun i j => (hz.small_vander i j).trans (Real.exp_le_exp.mpr ?_), hz.small_lagrange⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hz.nonneg]) (by positivity)

theorem small_vandermonde_inv {z : Fin n → K} (hz : Tame h z) :
    MatSmall (n * (2 * h + 1)) (vandermonde z)⁻¹ := by
  rw [vandermonde_inv_eq_lagrange hz.injective]
  exact (hz.small_coord (Fintype.card_fin n)).2

end Norm

end OAI.NumberTheory.Transcendence.Grid
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition ===
section




noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}

def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)


def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x

lemma Elastic.empty (A : Alpha K S) (r : ℝ) : Elastic A ∅ r := by
  intro c _ ε he
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall ?_⟩
  intro N n _ x h
  cases n with
  | succ n =>
    rw [words_empty (Nat.succ_pos _)] at h
    exact h.elim
  | zero =>
    simp only [words_zero,Set.mem_singleton_iff] at h
    subst x
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)

lemma Elastic.union (h : Elastic A B r) (g : Elastic A C r) (hf : C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h (c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨E,fe,se,u⟩ := g (c+b) (by positivity) (ε/2) (by positivity)
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi : i ≤ N := by omega
  have hj : j ≤ N := by omega
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono (by gcongr))
    (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
  · rintro _ ⟨_,p,_,q,rfl⟩
    exact word_mul (words_mono Set.subset_union_left p)
      (words_mono Set.subset_union_right q)
  · rw [Nat.cast_add]
    apply le_of_eq; ring

lemma Rate.elastic (h : Rate A m x r) (hc : Complete A)
    (hm : 0 < m) (hr : 0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,e⟩ := u.powers
  obtain ⟨M,hM⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ he, mul_comm _ ε] at hM
  have hMp : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; linarith)
  obtain ⟨D,fd,sd,d⟩ := h (c*M) (by positivity) ε he
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*N₀)] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  rcases le_total (M*k) N with z|z
  · refine (e k _).mono (words_mono Set.subset_union_right) le_rfl ?_
    calc
      _ ≤ ε * M * k := by gcongr
      _ = ε * (M*k : ℕ) := by push_cast; ring
      _ ≤ ε * N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have big := Nat.le_of_mul_le_mul_left (hN.trans z) hMp
    refine (d' k big).mono (words_mono Set.subset_union_left) ?_ ?_
    · rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (z.trans (Nat.mul_le_mul_left _ hk))) hpos.le
    · rw [add_mul]
      gcongr

lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) :
    Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    rcases Nat.eq_zero_or_pos m with z|hm
    · subst m
      intro c hc ε he
      obtain ⟨D,f,s,t⟩ := ih c hc ε he
      refine ⟨D,f,s,?_⟩
      filter_upwards [t] with N t
      rintro n hn y ⟨I,fi,l,w,hl,hw,rfl,rfl⟩
      refine t _ hn _ ⟨I,fi,l,w,hl,fun i => ?_,rfl,rfl⟩
      rcases hw i with e|e
      · exact ((hl i).ne' (Prod.mk.inj e).1).elim
      · exact e
    · rw [← Set.singleton_union]
      exact ((h _ _ (Set.mem_insert _ _) hm).elastic hc hm hr).union ih hf

lemma rate_multiples (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  obtain ⟨M,hM⟩ := exists_nat_gt ((p*J)/(ε/2))
  rw [div_lt_iff₀ (by positivity : 0 < ε/2), mul_comm _ (ε/2)] at hM
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,eventually_ge_atTop M]
    with N hn hn' hm'
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ :
      ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,N%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound : i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec :
      c * L + a * i ≤ (2*c+a) * (m * (J*n) : ℕ) := by
    rw [add_mul]
    apply add_le_add
    · have g : L ≤ 2 * (m * (J*n)) := by
        rw [two_mul, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
      rw [mul_comm 2 c,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast g
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound.trans (Nat.le_mul_of_pos_left _ hm))) ha
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g)
      (words_mono Set.subset_union_right k)
  · calc
      _ ≤ ε/2 * L + ε/2 * L := by
        apply add_le_add
        · unfold L
          gcongr; omega
        · refine le_trans (b := p*J) (by gcongr) (hM.le.trans ?_)
          have : M ≤ L := hm'.trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = ε * L := by ring

lemma rate_splice (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ B : Alpha K S, B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) (by positivity)
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity : 0 ≤ ε/3) fb g
    c hpos (ε/3) (by positivity)
  obtain ⟨N,u'⟩ := eventually_atTop.mp u
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,eventually_ge_atTop N] with n tn hn
  have hl : N ≤ m*(J*n) :=
    (hn.trans (Nat.le_mul_of_pos_left _ hJ)).trans (Nat.le_mul_of_pos_left _ hm)
  exact (tn.trans (u' _ hl _ le_rfl)).mono Set.Subset.rfl le_rfl (by apply le_of_eq; ring)

lemma Rate.mono {s : ℝ} (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) :
    Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩

lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith

lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate

lemma rate_of_exact (hc : Complete A) (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ℕ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc, pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])

lemma Rate.substitute (h : Rate B m x 0) (hc : Complete A) (hm : 0 < m)
    (g : ∀ n y, (n,y) ∈ B → 0 < n → Rate A n y 0) :
    Rate A m x 0 := by
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨1,one_pos,D,fd,
    fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le,
    by simpa only [one_mul,zero_add] using t⟩

variable {U V W : Set (Obj K S)}

lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩

lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)

lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)

lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa


def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A

lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩

lemma AsymptoticSpan.padded (h : AsymptoticSpan x (V ^ m)) (hm : 0 < m) :
    Rate (Packets V) m x 0 := by
  intro c _ ε he
  obtain ⟨D,f,g,t⟩ := h (c*m) (ε*m) (by positivity)
  refine ⟨pad m D, f.image _, ?_, t.mono fun _ tn =>
    tn.mono (words_pad hm) ?_ ?_⟩
  · rintro _ ⟨⟨n,y⟩,hy,rfl⟩
    obtain ⟨z,hz,r⟩ := g hy
    exact show ∃ w ∈ V ^ (m*n), w.Res y from
      ⟨z,by rw [pow_mul]; exact hz,r⟩
  · rw [Nat.cast_mul,mul_assoc]
  · rw [zero_add,mul_assoc,Nat.cast_mul]

lemma AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V ^ m)) :
    AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm)

lemma splice (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨J,hJ,D,f,g,t⟩ := h c hc ε he
  exact ⟨J,hJ,D,f,fun _ _ hy hm =>
    ((g _ _ hy hm).padded hm).mono Set.Subset.rfl he.le, by simpa only [one_mul]⟩



lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩

lemma Live.one : Live (1 : Set (Obj K S)) := ⟨1,rfl,one_ne_zero⟩

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩

def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩

lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩

lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx

lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V) (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)

lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _

lemma AsymptoticOrder.run (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U)
    {s z : Obj K S} (g : (s*x).Res z) : AsymptoticSpan z ({s} * V) := by
  specialize h S id 1 x
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  rw [e, Set.image_id, pow_one] at h
  simpa using h hx _ _ g

lemma AsymptoticOrder.buy (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U) : AsymptoticSpan x V := by
  simpa using h.run hx (s := 1) (z := x) (by rw [one_mul]; exact Obj.Res.refl _)

lemma AsymptoticOrder.trans (h : AsymptoticOrder U V) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  refine (h _ f m _ hx _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q

lemma AsymptoticOrder.mul_left (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (W*U) (W*V) := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  refine (h _ f m _ hy _ _ r).mono ?_
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr (Set.mul_mem_mul (Set.mem_singleton _) hx)) Set.Subset.rfl

lemma AsymptoticOrder.mul_right (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (U*W) (V*W) := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W

lemma AsymptoticOrder.mul {Z : Set (Obj K S)} (h : AsymptoticOrder U V) (g : AsymptoticOrder W Z) (l : Live (V*Z)) :
    AsymptoticOrder (U*W) (V*Z) :=
  (h.mul_right W).trans (g.mul_left V) l

lemma mem_union_pow (h : x ∈ (U ∪ V)^m) :
    ∃ i j, i+j=m ∧ x ∈ U^i * V^j := by
  induction m generalizing x with
  | zero => exact ⟨0,0,rfl,by simpa using h⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,u,hu,v,hv,rfl⟩ := ih a
    dsimp only
    rcases b with b|b
    · refine ⟨i+1,j,by omega,?_⟩
      rw [pow_succ,mul_right_comm u v y]
      exact Set.mul_mem_mul (Set.mul_mem_mul hu b) hv
    · refine ⟨i,j+1,by omega,?_⟩
      rw [pow_succ,mul_assoc u v y]
      exact Set.mul_mem_mul hu (Set.mul_mem_mul hv b)

lemma AsymptoticOrder.union (h : AsymptoticOrder U W) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j)
    (((l.map f).pow i).mul ((l.map f).pow j))).run H r




def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj

namespace Supplied

variable {p q : ℝ} {y : Obj K S}

lemma mono (h : Supplied x U p) (g : U ⊆ V) (l : p ≤ q) :
    Supplied x V q :=
  let ⟨r,e,J,f,n,b,t,j,z⟩ := h
  ⟨r,e,J,f,n,b.trans l,t,j,fun i =>
    let ⟨y,a,r⟩ := z i; ⟨y,g a,r⟩⟩

lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩

lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩

lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨r.map f,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩

lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩

lemma single (h : Supplied x (V^m) p) (hm : 0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b

lemma overhead (x : Obj K S) : ∃ R : ℝ, 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1 : Obj K S) ∈ (1 : Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  exact ⟨bits r.X,bits_nonneg _,r,rfl,r.X,inferInstance,inferInstance,le_rfl,
    fun j i => r.val j * (if i = j then 1 else 0),by simp,
    fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
      ((r.lay.pure_const _).mul
        (Layout.pure_eq (M := r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _)))⟩⟩

end Supplied

lemma tx_of_exact {x : Obj K S} (l : Live V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) :
    AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n)
    (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε := by
    field_simp
    linarith
  gcongr




lemma AsymptoticOrder.of_iterates {g : Obj K S} (l : Live V)
    (h : ∀ d : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧
      AsymptoticOrder (U ^ (d*j)) (V ^ (d*j) * ({g} : Set (Obj K S))^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  let W : Set (Obj K T) := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  have lw : Live W := (Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  change AsymptoticSpan z W
  rw [buy_iff]
  apply rate_splice lw.complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, 0 < d ∧ R*m ≤ ε*d := by
    obtain ⟨d,g⟩ := exists_nat_gt (max 0 (R*m/ε))
    rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
    exact ⟨d,by exact_mod_cast g.1,g.2.le⟩
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk : 0 < k := Nat.mul_pos hd hj
  have a : AsymptoticSpan (z^k) (W^k * ({g'} : Set _)^(j*m)) := by
    specialize t T f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm _ _ m,pow_right_comm (Obj.map f '' V) _ m] at t
    unfold W g'
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    exact t _ (Set.pow_mem_pow hx) _ _ (by rw [← mul_pow]; exact r.pow _)
  obtain ⟨D,fd,sd,t⟩ := a (c*k) (ε*k) (by positivity)
  refine ⟨k,hk,pad k D,fd.image _,?_,?_⟩
  · intro n y hy hn
    obtain ⟨⟨i,v⟩,hv,e⟩ := hy
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2
    subst n v
    obtain ⟨u,hu,ru⟩ := sd hv
    change u ∈ (_ * _) ^ i at hu
    rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
    obtain ⟨x,hx,_,rfl,rfl⟩ := hu
    have b := ((Supplied.of_mem hx).mul (hr.pow (j*m*i))).res ru
    rw [one_pow,mul_one,zero_add] at b
    refine Single.rate ((b.single hn).mono Set.Subset.rfl ?_)
    unfold k
    push_cast
    calc
      _ = (R*m) * j * i := by ring
      _ ≤ (ε*d) * j * i := by gcongr
      _ = _ := by ring
  · filter_upwards [t] with n tn
    rw [one_mul,pow_mul]
    exact tn.mono (words_pad hk) (by rw [Nat.cast_mul,mul_assoc])
      (by rw [mul_assoc,← Nat.cast_mul])

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry ===
section




noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

abbrev μ := stdGaussian Plane

lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset Plane}

def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dite_eq_left h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))

    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall




structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start

def orth (z : Plane) : Plane := !₂[-(z 1), z 0]

lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring

lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)

namespace Frame

variable (k : Frame s)

def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b

def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}

lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]

lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind

lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dite_eq_left hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)

  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]

end Frame


structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b


inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)

namespace Frame

variable (k : Frame s)

def stage (t : ℝ) := insert (k.x t) s

lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))

lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)

    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)

end Frame


theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse ===
section






noncomputable section

variable {σ : Type*}

namespace Finsupp


theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm


def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)

theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]

theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]

variable (n k)

theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)


def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..


def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul]
  rfl

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]

theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [ite_eq_right hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]

@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]

@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]

theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply

theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]

theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]

theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]

theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]

section Support
variable {k n p}

theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩

theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)

variable (k p)

theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))

theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)

end Support

section Taylor

theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p


theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]

theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b

theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b

theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b

theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl

end Taylor

section Translate


def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]

theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl

theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl

theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b

theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]

theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]

theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..

theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]

theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)

end Translate

end MvPolynomial
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Gaussian ===
section

section

open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
open Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

private lemma gaussian_density :
    stdGaussian Plane =
      volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π))) := by
  let ν : Measure Plane :=
    volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π)))
  have key (t : Plane) : charFun ν t = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun x => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ x : Plane, Complex.exp (-(1 / 2) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) / (2 * π) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, real_inner_comm t,
          Complex.exp_add, mul_comm Complex.I]
        push_cast
        ring
      _ = _ := by
        rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
        norm_num [Plane]
        field_simp
  have : IsFiniteMeasure ν := by
    constructor
    by_contra! h
    have : ν Set.univ = ⊤ := top_unique h
    simpa [charFun_apply, Measure.real, this] using key 0
  exact Measure.ext_of_charFun (ν := ν) (funext fun t => by rw [key, charFun_stdGaussian])

private lemma gamma_integral :
    (∫ x : ℝ in Set.Ioi 0, x ^ 2 * exp (-(1 / 2) * x ^ 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [neg_div, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    rpow_neg (by norm_num), rpow_add (by norm_num), rpow_one,
    ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  norm_num only [rpow_ofNat] at h
  rw [h, sqrt_mul (by norm_num)]
  field_simp

lemma gaussian_mul_integral_eq_angular {f : Plane → ℝ} (hf : Measurable f)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) :
    √(2 * π) * ∫ x, f x ∂stdGaussian Plane = ∫ x, f x ∂angular := by
  let h (r : ℝ) := r * exp (-(1 / 2) * r ^ 2) / π
  let ν := (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal (h r))
  have hν : ∀ᵐ r ∂ν, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [gaussian_density, polar_density (g := fun r => exp (-(1 / 2) * r ^ 2) / (2 * π))
    (h := h) (by fun_prop) (by unfold h; fun_prop)
    (by intro r _; unfold h; ring),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  have aep : ∀ᵐ x ∂angular.prod ν, f (x.2 • x.1) = f x.1 * x.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hν).mono fun x hx => (hom _ hx _).trans (mul_comm ..)
  have hrad : ∫ r, r ∂ν = √(2 * π) / 2 / π := by
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold h; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← gamma_integral, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    dsimp [h]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_congr_ae aep, integral_prod_mul f (fun x => x), hrad]
  field_simp
  rw [sq_sqrt (by positivity)]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Yoneda ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}

include law


lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)


lemma press_yoneda_id {w : BoseWeight K L X} {T' : Bose R L X}
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : X → Z), Function.Injective f →
      (T.Embeds V f ↔ T'.Embeds V f)) :
    T.press P t w = T'.press P t w :=
  law.press_yoneda (.refl X) (BoseWeight.rename_id w) h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Z α : Type} [CommRing R] [Finite α]

namespace Mask

variable (M : Mask)

lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp

lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _


structure Applied (T : Bose R L X) (j : M.Y → X) (z : Signal R L X) : Prop where
  row (y : M.Y) : T.row (j y) = M.row y
  tap (i : M.Tap) : T.Taps (M.tapSig j z i) (M.tapLoc i)

namespace Applied

variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)

include h

lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)

lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)

lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i

lemma rename {U : Bose R L Z} {f : X → Z} (hf : T.Embeds U f) :
    M.Applied U (f ∘ j) (Signal.rename f z) where
  row y := (hf.row _).trans (h.row y)
  tap i := by rw [← rename_tapSig]; exact hf.taps (h.tap i)

end Applied
end Mask

namespace Bose

lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩

lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)

variable (T : Bose R L X)

lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1

lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2

lemma embeds_masks (M : α → Mask) (z : α → Signal R L X) :
    T.Embeds (T.masks M z) Sum.inl :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).1

lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i

variable {T} {U : Bose R L Z} {f : X → Z}

lemma Embeds.mask (h : T.Embeds U f) (M : Mask) (z : Signal R L X) :
    (T.mask M z).Embeds (U.mask M (Signal.rename f z)) (Sum.map f id) := by
  rw [mask_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_mask _ _), ?_⟩
  change M.Applied _ _ (Signal.rename (Sum.inl ∘ f) z)
  rw [← Signal.rename_rename]
  exact U.applied_mask _ _

lemma Embeds.masks (h : T.Embeds U f) (M : α → Mask) (z : α → Signal R L X) :
    (T.masks M z).Embeds (U.masks M (fun i => Signal.rename f (z i))) (Sum.map f id) := by
  rw [masks_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_masks _ _), fun i => ?_⟩
  change (M i).Applied _ _ (Signal.rename (Sum.inl ∘ f) (z i))
  rw [← Signal.rename_rename]
  exact U.applied_masks _ _ _

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure

section

variable {p : Pair} {t : ℝ}


theorem eventually_hinge_eq_zero (hb : p.b < 0) : ∀ᶠ P in 𝓝 0, (p P)⁺ = 0 :=
  (p.lipschitz.continuous.continuousAt.eventually
    (gt_mem_nhds (by simpa using hb))).mono fun _ h => posPart_eq_zero.mpr (le_of_lt h)


theorem integrable_pair_bose (t : ℝ) (hb : p.b < 0) :
    Integrable (fun P => (p P)⁺) (bose t) := by
  simpa only [Pair.apply_def, sub_neg_eq_add] using
    integrable_hinge t p.site (neg_pos.mpr hb)


theorem integral_pair_bose (ht : 0 < t) (hb : p.b < 0) :
    ∫ P, (p P)⁺ ∂(bose t) = ‖p.site‖ * log (1 / (1 - exp (p.b / t / ‖p.site‖))) := by
  simpa only [Pair.apply_def, sub_neg_eq_add, potential, neg_div, neg_neg, one_div, log_inv,
    div_right_comm p.b t] using integral_hinge ht p.site (neg_pos.mpr hb)


def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum

@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]

@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]

@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]

namespace BoseMeasure


inductive IsSum : PL → Prop
| zero : IsSum 0
| hinge {p : Pair} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)

namespace IsSum

variable {f : PL}

theorem of_list {s : List Pair} (h : ∀ p ∈ s, p.b < 0) : IsSum (hinges s) := by
  induction s with
  | nil => rw [hinges_nil]; exact zero
  | cons p s ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons]
    exact (hinge h.1).add (ih h.2)

theorem exists_list (hf : IsSum f) : ∃ s, (∀ p : Pair, p ∈ s → p.b < 0) ∧ f = hinges s := by
  induction hf with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := jh
    exact ⟨s ++ t, fun p h => (List.mem_append.mp h).elim (hs p) (ht p), (hinges_append ..).symm⟩

theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    apply PL.ext; intro P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh

theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh

theorem eventually_eq_zero (hf : IsSum f) : ∀ᶠ P in 𝓝 0, f P = 0 := by
  induction hf with
  | zero => simp
  | hinge hp => exact eventually_hinge_eq_zero hp
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with P h k
    simp [h, k]

theorem integrable (hf : IsSum f) (t : ℝ) : Integrable f (bose t) := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | hinge hp => exact integrable_pair_bose t hp
  | add _ _ ih jh => exact ih.add jh

end IsSum






def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk ((EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺ + (Pair.mk (-(EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺)

private theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺ + (⟪-(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]

variable {a : ℝ} {P : Plane}

theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))

theorem buffer_antitone : Antitone buffer := by
  intro a b hab P
  simp only [buffer_apply, posPart_def]
  gcongr

theorem buffer_zero (h : ‖P‖ ≤ a) : buffer a P = 0 := by
  have key (u : Plane) (hu : ‖u‖ = 1) : (⟪u, P⟫ - a)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr ((real_inner_le_norm ..).trans (by rwa [hu, one_mul])))
  rw [buffer_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [key _ ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i), key _ (by rw [norm_neg, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one]), add_zero]


theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith

theorem integral_buffer (ht : 0 < t) (ha : 0 < a) :
    ∫ P, buffer a P ∂(bose t) = 4 * potential t a := by
  simp_rw [buffer_apply]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => (integrable_hinge t _ ha).add (integrable_hinge t _ ha)
  calc
    _ = ∑ _i : Fin 2, (potential t a + potential t a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_add (integrable_hinge t _ ha) (integrable_hinge t _ ha),
        integral_hinge ht _ ha, integral_hinge ht _ ha, norm_neg, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, one_mul, div_one]
    _ = _ := by rw [Fin.sum_univ_two]; ring


theorem exists_buffer {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r/4 := by positivity
  refine ⟨r/4, ha, C * (1/r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1/r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1/r + 1) * (2 * buffer (r/4) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring

theorem exists_sum {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩

theorem norm_le (f : PL) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩

theorem linear_growth (f : PL) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩

end BoseMeasure


theorem integrable_bose_of_le {f : Plane → ℝ} (hm : Measurable f)
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖)) (t : ℝ) :
    Integrable f (bose t) := by
  obtain ⟨_, hs, h⟩ := exists_sum (f := fun P => ‖f P‖)
    (hz.mono fun _ h => norm_eq_zero.mpr h) hg
  exact (hs.integrable t).mono' hm.aestronglyMeasurable (Eventually.of_forall h)


theorem PL.integrable_bose (h : PL) (h0 : ∀ᶠ P in 𝓝 0, h P = 0) (t : ℝ) :
    Integrable h (bose t) :=
  integrable_bose_of_le h.continuous.measurable h0 (linear_growth h h0.self_of_nhds) t

theorem integrable_hinges {s : List Pair} (hs : ∀ p ∈ s, p.b < 0) (t : ℝ) :
    Integrable (hinges s) (bose t) :=
  (IsSum.of_list hs).integrable t

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Unique ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {t : ℝ} {μ : Measure Plane}

private def cost (t : ℝ) (v : Plane) (a : ℝ) : ℝ := ‖v‖ * potential t (a / ‖v‖)

private theorem integrable_cost (ht : 0 < t) (v : Plane) : IntegrableOn (cost t v) (Ioi 0) := by
  by_cases hv : v = 0
  · unfold cost; simp [hv, IntegrableOn]
  apply Integrable.const_mul
  simp only [potential, div_eq_inv_mul, ← mul_assoc]
  rw [← IntegrableOn, integrableOn_Ioi_comp_mul_left_iff (fun x => -log (1 - exp (-x))) _ (by positivity),
    mul_zero]
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (by norm_num)
    (zero_lt_one : 0 < (1 : ℝ)) one_half_pos).const_mul 2) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hx' : x * exp (-x) ≤ 1 - exp (-x) := by
    rw [exp_neg]
    field_simp
    linarith [add_one_le_exp x]
  rw [rpow_one, rpow_neg hx.le, ← sqrt_eq_rpow, Real.norm_of_nonneg
    (neg_nonneg.mpr (log_nonpos h.le (by linarith [exp_pos (-x)])))]
  calc
    _ ≤ 2 * ((√(1 - exp (-x)))⁻¹ - 1) := by
      have := one_sub_inv_le_log_of_pos (sqrt_pos_of_pos h)
      rw [log_sqrt h.le] at this
      linarith
    _ ≤ 2 * (exp (-x) / √(1 - exp (-x))) := by
      field_simp
      nlinarith [sq_sqrt h.le, sqrt_nonneg (1 - exp (-x)), exp_pos (-x)]
    _ ≤ 2 * (exp (-x) / √(x * exp (-x))) := by gcongr
    _ = _ := by
      rw [sqrt_mul hx.le, show exp (-x) = exp (-(1 / 2) * x) ^ 2 by rw [← exp_nat_mul]; congr 1; ring,
        sqrt_sq (exp_pos _).le]
      field_simp

open Complex (I)
open scoped ComplexConjugate

private def phase (x : ℝ) : ℂ := Complex.exp (x * I)
private def compExp (x : ℝ) : ℂ := 1 + x * I - phase x
private def half (x : ℝ) : ℂ := ∫ a in Ioi 0, phase a * ((x - a)⁺ : ℝ)

private theorem half_zero {x : ℝ} (h : x ≤ 0) : half x = 0 := by
  unfold half
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a (ha : 0 < a)
  simp [posPart_eq_zero.mpr (sub_nonpos.mpr (h.trans ha.le))]

private theorem half_pos {x : ℝ} (h : 0 ≤ x) : half x = compExp x := by
  rw [half, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 x)
      measurableSet_Ioi Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le h]
  swap
  · rintro a ⟨ha, hax⟩
    have : x ≤ a := le_of_not_ge (fun h => hax ⟨ha, h⟩)
    simp [posPart_eq_zero.mpr (sub_nonpos.mpr this)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun a : ℝ => phase a * (-1 - (x - (a : ℂ)) * I))]
  · simp [phase, compExp]
    ring
  · intro a ha
    rw [uIcc_of_le h] at ha
    rw [posPart_eq_self.mpr (sub_nonneg.mpr ha.2)]
    have d := (hasDerivAt_id' a).ofReal_comp
    convert! (d.mul_const I).cexp.mul (((d.const_sub (x : ℂ)).mul_const I).const_sub (-1)) using 1
    simp only [phase, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination Complex.exp ((a : ℂ) * I) * ((x : ℂ) - a) * Complex.I_sq
  · apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

private theorem compExp_half (x) : compExp x = half x + conj (half (-x)) := by
  rcases le_total 0 x with h | h
  · rw [half_zero (neg_nonpos.mpr h), half_pos h, map_zero, add_zero]
  · rw [half_zero h, half_pos (neg_nonneg.mpr h)]
    simp [compExp, phase, ← Complex.exp_conj]

private def Law (μ : Measure Plane) (t : ℝ) : Prop :=
  ∀ (v : Plane) (a : ℝ), 0 < a →
    Integrable (fun P => (⟪v, P⟫ - a)⁺) μ ∧
    ∫ P, (⟪v, P⟫ - a)⁺ ∂μ = cost t v a

variable [SFinite μ]

private def halfCost (t : ℝ) (v : Plane) : ℂ :=
  ∫ a in Ioi 0, phase a * (cost t v a : ℂ)

private theorem half_formula (ht : 0 < t) (hμ : Law μ t) (v : Plane) :
    Integrable (fun P => half ⟪v, P⟫) μ ∧ ∫ P, half ⟪v, P⟫ ∂μ = halfCost t v := by
  have h : Integrable (Function.uncurry (fun a P => phase a * ((⟪v, P⟫ - a)⁺ : ℝ)))
      ((volume.restrict (Ioi 0)).prod μ) := by
    apply (integrable_prod_iff (by unfold phase; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact (hμ v a ha).1.ofReal.const_mul (phase a)
    · apply (integrable_cost ht v).integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      simp only [Function.uncurry_apply_pair, norm_mul, phase, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg (posPart_nonneg _)]
      exact (hμ v a ha).2.symm
  refine ⟨h.integral_prod_right, (integral_integral_swap h).symm.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [integral_const_mul, integral_complex_ofReal, (hμ v a ha).2]

private def transform (t : ℝ) (v : Plane) : ℂ := halfCost t v + conj (halfCost t (-v))

private theorem compExp_formula (ht : 0 < t) (hμ : Law μ t) (v : Plane) :
    Integrable (fun P => compExp ⟪v, P⟫) μ ∧
    ∫ P, compExp ⟪v, P⟫ ∂μ = transform t v := by
  simp only [compExp_half, ← inner_neg_left]
  obtain ⟨h, eh⟩ := half_formula ht hμ v
  obtain ⟨k, ek⟩ := half_formula ht hμ (-v)
  have k' : Integrable (fun P => conj (half ⟪-v, P⟫)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp k
  exact ⟨h.add k', by rw [integral_add h k', integral_conj, eh, ek]; rfl⟩

private def weight (s P : Plane) : NNReal :=
  ⟨2 * (1 - cos ⟪s, P⟫), mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))⟩

private theorem continuous_weight (s) : Continuous (weight s) := by
  unfold weight
  fun_prop

private theorem weight_eq (s P) : (weight s P : ℝ) = 2 * (compExp ⟪s, P⟫).re := by
  simp [weight, compExp, phase]
  rfl

private theorem weight_mul_phase (s v P : Plane) :
    weight s P • phase ⟪P, v⟫ =
      compExp ⟪v + s, P⟫ + compExp ⟪v - s, P⟫ - 2 * compExp ⟪v, P⟫ := by
  rw [real_inner_comm v P, inner_add_left, inner_sub_left]
  change (↑(2 * (1 - cos ⟪s, P⟫)) : ℂ) * _ = _
  unfold compExp phase
  push_cast
  rw [sub_eq_add_neg (↑⟪v, P⟫ : ℂ), add_mul (↑⟪v, P⟫ : ℂ), add_mul (↑⟪v, P⟫ : ℂ)]
  rw [Complex.exp_add, Complex.exp_add]
  linear_combination -(Complex.exp (↑⟪v, P⟫ * I)) * Complex.two_cos (↑⟪s, P⟫)

private def weighted (μ : Measure Plane) (s : Plane) : Measure Plane :=
  μ.withDensity fun P => weight s P

private theorem finite_weighted (ht : 0 < t) (hμ : Law μ t) (s : Plane) :
    IsFiniteMeasure (weighted μ s) := by
  have h : Integrable (fun P => (weight s P : ℝ)) μ := by
    simp_rw [weight_eq]
    exact (compExp_formula ht hμ s).1.re.const_mul 2
  apply isFiniteMeasure_withDensity
  simpa only [ENNReal.ofReal_coe_nnreal] using h.lintegral_lt_top.ne

private theorem char_weighted (ht : 0 < t) (hμ : Law μ t) (s v : Plane) :
    charFun (weighted μ s) v = transform t (v + s) + transform t (v - s) - 2 * transform t v := by
  change ∫ P, phase ⟪P, v⟫ ∂(weighted μ s) = _
  rw [weighted, integral_withDensity_eq_integral_smul (continuous_weight s).measurable]
  simp_rw [weight_mul_phase]
  obtain ⟨h, eh⟩ := compExp_formula ht hμ (v + s)
  obtain ⟨k, ek⟩ := compExp_formula ht hμ (v - s)
  obtain ⟨l, el⟩ := compExp_formula ht hμ v
  rw [integral_sub, integral_add h k, eh, ek, integral_const_mul, el]
  · exact h.add k
  · exact l.const_mul _


theorem unique (ht : 0 < t) (h0 : μ {0} = 0)
    (h : ∀ (v : Plane) (a : ℝ), 0 < a →
      Integrable (fun P => (⟪v, P⟫ - a)⁺) μ ∧
      ∫ P, (⟪v, P⟫ - a)⁺ ∂μ = ∫ P, (⟪v, P⟫ - a)⁺ ∂(bose t)) :
    μ = bose t := by
  have : SFinite (bose t) := by rw [bose_def ht]; infer_instance
  have hμ : Law μ t := fun v a ha =>
    ⟨(h v a ha).1, (h v a ha).2.trans (integral_hinge ht v ha)⟩
  have hb : Law (bose t) t := fun v a ha =>
    ⟨integrable_hinge t v ha, integral_hinge ht v ha⟩
  have hw (s) : weighted μ s = weighted (bose t) s := by
    have := finite_weighted ht hμ s
    have := finite_weighted ht hb s
    exact Measure.ext_of_charFun
      (funext fun v => (char_weighted ht hμ s v).trans (char_weighted ht hb s v).symm)
  let U (s) := {P | weight s P ≠ 0}
  have hU (s) : IsOpen (U s) := isOpen_ne_fun (continuous_weight s) continuous_const
  have hcover {ν : Measure Plane} (hz : ν {0} = 0) : ν.restrict (⋃ s, U s) = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    have : ∀ᵐ P ∂ν, P ≠ 0 := by simpa [ae_iff] using hz
    filter_upwards [this] with P hP
    apply mem_iUnion.mpr
    refine ⟨(π / ‖P‖ ^ 2) • P, (NNReal.coe_pos.mp ?_).ne'⟩
    change 0 < 2 * (1 - cos _)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity), cos_pi]
    norm_num
  have hb0 : bose t {0} = 0 := by
    rw [bose_def ht]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  rw [← hcover h0, ← hcover hb0, ← hTU, Measure.restrict_biUnion_congr hT]
  intro s _
  have undo (ν : Measure Plane) :
      ((weighted ν s).restrict (U s)).withDensity (fun P => (weight s P : ENNReal)⁻¹)
      = ν.restrict (U s) := by
    rw [weighted, restrict_withDensity (hU s).measurableSet]
    exact withDensity_inv_same (by have := continuous_weight s; fun_prop)
      ((ae_restrict_mem (hU s).measurableSet).mono fun _ => ENNReal.coe_ne_zero.mpr)
      (Eventually.of_forall fun _ => ENNReal.coe_ne_top)
  rw [← undo, ← undo (bose t), hw]

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL ===
section





noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor

variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}



lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left

lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)

lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h

namespace Tapped

lemma zero (hf : f.Cvx) : T.Tapped 0 f :=
  ⟨hf, fun _ _ => .zero _⟩

lemma add (hx : T.Tapped x f) (hy : T.Tapped y f) :
    T.Tapped (x + y) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).add (hy.2 _ h)⟩

lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩

lemma neg (hx : T.Tapped x f) : T.Tapped (-x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).neg⟩

lemma sum {s : Finset ι} {z : ι → Signal R L X} (hf : f.Cvx)
    (h : ∀ i ∈ s, T.Tapped (z i) f) : T.Tapped (∑ i ∈ s, z i) f :=
  ⟨hf, fun _ ha => .sum fun _ hi => (h _ hi).2 _ ha⟩

lemma mono (hx : T.Tapped x f) (hg : g.Cvx) (h : g ≤ f) : T.Tapped x g :=
  ⟨hg, fun _ ha => hx.2 _ (ha.trans h)⟩


lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))

end Tapped



lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl

lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n

lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n


lemma Read.frob (hx : T.Read x f) (p j : ℕ) [Fact p.Prime] [CharP R p] :
    T.Read (x ^ p ^ j) (f.rescale ((p : ℝ) ^ j)⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow]
  have hn : 0 < ((p ^ j : ℕ) : ℝ)⁻¹ := by positivity
  induction hx with
  | tap h =>
    rw [← Pair.pl_rescale _ hn.ne']
    exact .tap (h.pow_rescale _)
  | @add x y f g _ _ hx hy =>
    have hadd : (x + y) ^ p ^ j = x ^ p ^ j + y ^ p ^ j :=
      funext fun l => add_pow_char_pow (x l) (y l) p j
    rw [hadd]
    refine (hx.add hy).mono ?_
    intro P
    simp only [PL.inf_apply, PL.rescale_apply, min_div_div_right hn.le, le_refl]
  | sup _ _ hx hy =>
    refine (hx.sup hy).mono ?_
    intro P
    simp only [PL.sup_apply, PL.rescale_apply, max_div_div_right hn.le, le_refl]
  | mono _ h hx => exact hx.mono (PL.rescale_mono _ hn.le h)



lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h


lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩

lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)

lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Tapped x (f i)) : T.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h

lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h

lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h


lemma Tapped.mul (hx : T.Tapped x f) (hy : T.Tapped y g)
    (hc : f.FiniteConv g) : T.Tapped (x * y) (f.conv g) := by
  refine ⟨hx.1.conv hy.1 hc, fun a ha => ?_⟩
  obtain ⟨b, c, e, hb, hc⟩ := hc.split ha
  simpa only [e] using (hx.2 _ hb).mul (hy.2 _ hc)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Lattice ===
section




section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable (K L : Cell)

lemma finiteConv_support : K.support.FiniteConv L.support :=
  PL.finiteConv_of_nonneg K.support_nonneg L.support_nonneg

private lemma intersection :
    ∃ M : Cell, (M : Set Plane) = (K : Set Plane) ∩ L ∧
      M.support = K.support.conv L.support := by
  have h := K.finiteConv_support L
  have cv := K.cvx_support.conv L.cvx_support h
  have hg := K.homog_support.conv L.homog_support h
  have hn := PL.conv_nonneg K.support_nonneg L.support_nonneg
  obtain ⟨M, hM⟩ := cv.exists_cell hg hn
  refine ⟨M, Set.ext fun x => ⟨fun hx => ⟨?_, ?_⟩, ?_⟩, hM⟩
  · refine K.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add P 0
  · refine L.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add 0 P
  · rintro ⟨hxK, hxL⟩
    refine M.mem_iff.mpr fun P => ?_
    rw [hM]
    obtain ⟨Q, R, rfl, hQR⟩ := h.attain P
    rw [hQR, inner_add_right]
    exact add_le_add (K.inner_le_support hxK _) (L.inner_le_support hxL _)

instance : Lattice Cell where
  inf K L := {
    carrier := (K : Set Plane) ∩ L
    zero_mem' := ⟨K.zero_mem, L.zero_mem⟩
    fg' := by
      obtain ⟨M, h, _⟩ := K.intersection L
      rw [← h]
      exact M.fg
  }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h g _ hx := ⟨h hx, g hx⟩

@[simp] lemma coe_inf : ((K ⊓ L : Cell) : Set Plane) = (K : Set Plane) ∩ L := rfl

@[simp] lemma mem_inf {x : Plane} : x ∈ K ⊓ L ↔ x ∈ K ∧ x ∈ L := Iff.rfl


lemma support_inf : (K ⊓ L).support = K.support.conv L.support := by
  obtain ⟨M, h, hM⟩ := K.intersection L
  have he : K ⊓ L = M := SetLike.ext' h.symm
  rw [he, hM]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostComparison ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {K E G H : Type} [Field K] [Finite E] [Nonempty E]
variable [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]

section
variable [FiniteRead] {ι : Type} [Finite ι] [Nonempty ι]


lemma readCost_le_add_after (p : ColdPrice K) (V : View Plane E)
    (x : E → G) (s : ι → Finset Plane) (y : E → H) (g : Profile) :
    p.readCost V y g ≤
      p.readCost V x (Profile.mask s) + p.readCost (V.read x s) (y ∘ Shares.base) g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_swap]
  exact le_add_of_nonneg_right (p.readCost_nonneg ..)


lemma Valid.readCost_after {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {s : ι → Finset Plane} (hx : p.Valid V x (Profile.mask s))
    (y : E → H) (g : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) g = p.readCost V y g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  simpa only [hx.eq_zero, (hx.read y t).eq_zero, add_zero, zero_add] using
    p.readCost_swap V x s y t

end

variable [ReadKnowledge] (p : ColdPrice K)
variable {V : View Plane E} {x y : E → G} {f : Profile}

private lemma readCost_le_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f ≤ p.readCost V y f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  refine (p.readCost_le_add_after V y s x _).trans (add_le_of_nonpos_right ?_)
  have hy := Valid.of_read p V y s
  have hxy : p.Valid (V.read y s)
      (x ∘ Shares.base - y ∘ Shares.base) (Profile.mask s) := h.read y s
  have hx := hxy.add hy
  rw [sub_add_cancel] at hx
  exact hx.eq_zero.le


theorem readCost_eq_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f = p.readCost V y f :=
  le_antisymm (p.readCost_le_of_sub_valid h)
    (p.readCost_le_of_sub_valid (neg_sub x y ▸ h.neg))

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Bridge ===
section





noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]




def series (P : Pricing R K) (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map P.map))

section
variable (P : Pricing R K) (l : L)

lemma series_def (z : Signal R L X) :
    series P l z = ↑(Signal.map P.map z l) := rfl

lemma series_C (z : L → R) :
    series P l (X := X) (Signal.C z) = MvPowerSeries.C (P.map (z l)) := by
  rw [series_def, Signal.map_C, Signal.C_apply, MvPolynomial.coe_C]
  rfl

lemma series_var (x : X) : series P l (Signal.var x) = MvPowerSeries.X x := by
  rw [series_def, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]

lemma series_rename [Finite X] (f : X → Y) (z : Signal R L X) :
    series P l (Signal.rename f z) = MvPowerSeries.rename f (series P l z) := by
  rw [series_def, Signal.map_rename, Signal.rename_apply,
    series_def, MvPowerSeries.rename_coe]

end

section

variable (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)


def entry (l : L) (d : Deg X T.I) : K :=
  MvPowerSeries.coeff d.1 (w l * series P l (T.powers d.2))


def table : Graded K L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.entry P w


lemma table_pressure [Finite L] [Finite X] :
    (T.table P t w).pressure P.price = T.press P t w := by
  have h : T.table P t w = (T.map P.map).graded t w := by
    refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
    exact congrArg (fun z : Signal K L X =>
      MvPowerSeries.coeff d.1 (w l * (z l : MvPowerSeries X K))) (T.powers_map P.map d.2).symm
  rw [h]
  rfl


def seat [Finite X] : View OAI.NumberTheory.Transcendence.Tensor.Plane (Deg X T.I) :=
  (T.graded 0 1).degreeView

lemma seat_rel [Finite X] (s : OAI.NumberTheory.Transcendence.Tensor.Plane) (d e : Deg X T.I) :
    T.seat.rel s d e ↔
      (∀ x, s = (T.row x).site → d.1 x = e.1 x) ∧
      (∀ i, s = (T.loc i).site → d.2 i = e.2 i) := Iff.rfl

end



variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)
  (T : Bose R L X) (U : Bose R L Y)
  (w : BoseWeight K L X) (v : BoseWeight K L Y)

open Function


lemma press_le_branch {J : Type}
    (req : Deg Y U.I → J → Deg X T.I) (pick : Deg X T.I → J)
    (m : L → Deg Y U.I → J → R)
    (hl : U.label.center ≤ T.label.center)
    (hi : ∀ e j, pick (req e j) = j)
    (hreq : T.seat.comap (fun p => req p.2 (pick p.1)) ≤ T.seat.prod U.seat)
    (hm : (T.label.center.prod (T.seat.prod U.seat)).Pure (fun z =>
      m z.1 z.2.2 (pick z.2.1)))
    (hfin : ∀ l e, (support fun j => T.entry P w l (req e j) * P.map (m l e j)).Finite)
    (hc : ∀ l e, U.entry P v l e = ∑ᶠ j, T.entry P w l (req e j) * P.map (m l e j))
    (hs : ∀ l e j, T.entry P w l (req e j) * P.map (m l e j) ≠ 0 →
      U.score t e ≤ T.score t (req e j)) :
    U.press P t v ≤ T.press P t w := by
  classical
  -- Write the branch formula as a degree kernel.
  let k (l : L) (d : Deg X T.I) (e : Deg Y U.I) :=
    (if req e (pick d) = d then 1 else 0) * m l e (pick d)
  let g l e d := T.entry P w l d * P.map (k l d e)
  let f l e j := T.entry P w l (req e j) * P.map (m l e j)
  have hg l e j : g l e (req e j) = f l e j := by simp [g, k, hi, f]
  have hp l e d (hd : g l e d ≠ 0) : req e (pick d) = d := by
    by_contra h
    simp [g, k, h] at hd
  have bij l e : Set.BijOn (req e) (support (f l e)) (support (g l e)) := by
    refine ⟨fun j h => ?_, (LeftInverse.injective (hi e)).injOn, fun d h => ?_⟩
    · simpa only [mem_support, hg] using h
    · have r := hp l e d h
      exact ⟨pick d, by rwa [mem_support, ← hg, r], r⟩
  rw [← T.table_pressure, ← U.table_pressure, ← add_zero ((T.table ..).pressure P.price),
    ← EReal.coe_zero]
  refine (Graded.Law.press P.price).kernel _ _ _ P.integral k hl ?_ ?_ ?_ ?_
  · have sep : T.seat.Separates := (T.graded 0 1).degreeView_separates
    refine View.Pure.mul ?_ hm
    refine View.pure_eq sep ?_ ?_
    · exact fun _ _ _ h => hreq h.2
    · exact fun _ _ _ h => h.2.1
  · intro l e
    change (support (g l e)).Finite
    rw [← (bij l e).image_eq]
    exact (hfin l e).image _
  · intro l e
    change U.entry P v l e = ∑ᶠ d, g l e d
    refine (hc l e).trans (show (∑ᶠ j, f l e j) = _ from ?_)
    rw [← finsum_mem_support (f l e), ← finsum_mem_support (g l e)]
    exact finsum_mem_eq_of_bijOn _ (bij l e) fun _ _ => (hg _ _ _).symm
  · intro l d e h
    obtain ⟨j, hj, rfl⟩ := (bij l e).surjOn h
    rw [add_zero]
    exact hs l e j hj



lemma press_le_pull (req : Deg Y U.I → Deg X T.I) (m : L → Deg Y U.I → R)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hm : (T.label.center.prod U.seat).Pure (fun z => m z.1 z.2))
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e) * P.map (m l e))
    (hs : ∀ l e, T.entry P w l (req e) * P.map (m l e) ≠ 0 →
      U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_branch P t T U w v (fun e _ => req e) (fun _ => ())
    (fun l e _ => m l e) hl (fun _ _ => rfl) (fun _ _ _ h => hreq h.2) ?_
    (fun _ _ => Set.toFinite _) (fun l e => ?_) (fun l e _ => hs l e)
  · exact hm.pull (W := T.label.center.prod (T.seat.prod U.seat))
      (f := fun z => (z.1, z.2.2)) (fun _ _ _ h => ⟨h.1, h.2.2⟩)
  · simpa [finsum_eq_sum_of_fintype] using hc l e


lemma press_le_copy (req : Deg Y U.I → Deg X T.I)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e))
    (hs : ∀ l e, T.entry P w l (req e) ≠ 0 → U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_pull P t T U w v req (fun _ _ => 1) hl hreq (View.pure_const ..) ?_ ?_
  · simpa using hc
  · simpa using hs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Restrictions ===
section





namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y Z K : Type} [CommRing K]


theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm


theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y Z K : Type} [CommRing K]

section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}


theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])

theorem IRes.trans {T : X → K} {U : Y → K} {P : View S Z} {u : Z → K}
    (h : V.IRes R T W U) (k : W.IRes R U P u) : V.IRes R T P u :=
  Layout.IRes.trans h k


theorem ires_mono (R : Subring K) (T : X → K) {V' : View S X} (h : V' ≤ V) :
    V.IRes R T V' T :=
  ires_of_expand R T V'.layout V'.encode (by rwa [comap_encode])

theorem ires_refl (R : Subring K) (V : View S X) (T : X → K) : V.IRes R T V T :=
  ires_mono R T le_rfl


theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)

theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)


theorem ires_equiv (R : Subring K) {T : X → K} {U : Y → K}
    (e : X ≃ Y) (h : W.comap e ≤ V) (hT : ∀ x, U (e x) = T x) :
    V.IRes R T W U := by
  have hU : U = push e T := by simp [← funext hT, push_equiv, Function.comp_def]
  rw [hU]
  exact ires_push R T e h


theorem ires_mul (T : X → K) {m : X → R} (hm : V.Pure m) :
    V.IRes R T V (fun x => T x * m x) := by
  classical
  let := Fintype.ofFinite X
  apply Layout.ires_push_kernel
    (k := fun p => m p.1 * if V.encode p.1 = p.2 then 1 else 0)
  · rw [comap_encode]
    exact (hm.pull le_sup_left).mul (pure_eq V.layout.separates_view
      (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1) le_sup_right)
  · intro z
    rw [expand, push_apply]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : V.encode x = z <;> simp [hx]


theorem IRes.map {T : X → K} {U : Y → K} {S' : Type}
    (h : V.IRes R T W U) (p : S → S') :
    (V.map p).IRes R T (W.map p) U :=
  Layout.IRes.trans
    (ires_of_expand R T (V.layout.map p) V.encode
      (by rw [Layout.view_map, comap_map, comap_encode]))
    ((Layout.IRes.map h p).trans
      (ires_to_expand R U (W.layout.map p) W.encode
        (by rw [Layout.view_map, comap_map, comap_encode])))

end


theorem ires_append [Finite X] [Finite Y] {R : Subring K} {V : View S X}
    (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    V.IRes R T (V.prod L.view) (fun p => T p.1 * k p) := by
  classical
  let := Fintype.ofFinite X
  let M := V.layout.prod L
  let g := Prod.map V.encode (id : Y → Y)
  have hg : M.view.comap g = V.prod L.view := by
    apply View.ext; intro _ _ _
    simp [M, g]
  refine Layout.IRes.trans ?_ (ires_to_expand R _ M g hg.ge)
  apply Layout.ires_push_kernel
    (k := fun p => k (p.1, p.2.2) * if V.encode p.1 = p.2.1 then 1 else 0)
  · rw [comap_encode]
    apply Pure.mul
    · exact hk.pull (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    · exact pure_eq V.layout.separates_view
        (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1)
        (fun _ _ _ h => h.2.1)
  · rintro ⟨x, y⟩
    rw [push_prod_left, push_apply]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : V.encode a = x <;> simp [ha]


theorem ires_kernel_image [Fintype X] [Finite Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : W.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    V.IRes R T (W.prod L.view) U := by
  have e : U = push (Prod.map f id) (fun p => T p.1 * k p) := by
    funext ⟨y, z⟩
    rw [push_prod_left, push_apply_filter]
    exact h y z
  rw [e]
  exact (ires_append T hk).trans (ires_push R _ _ (prod_mono hf le_rfl))


theorem ires_kernel [Finite X] [Fintype Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).IRes R T (V.prod L.view) U := by
  classical
  let := Fintype.ofFinite X
  apply ires_kernel_image (f := Prod.fst) (k := fun p => k (p.1.1, p.1.2, p.2))
    le_sup_left (hk.pull (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩))
  intro x z
  rw [← push_apply_filter Prod.fst _ x, push_fst]
  exact h x z


theorem ires_center_comap [Zero S] [Finite X] [Finite Y] (R : Subring K)
    (V : View S X) (f : Y → X) (T : X → K) :
    V.center.IRes R T (V.comap f).center (T ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  let k (p : X × Y) : R := if f p.2 = p.1 then 1 else 0
  have hk : (V.center.prod (Layout.atom 0 Y).view).Pure k := by
    apply Has.pure (s := 0)
    intro p q h
    exact congrArg k (Prod.ext (h.1.2 rfl) (h.2 rfl))
  apply (ires_append T hk).trans
  have e : (fun p => T p.1 * k p) = push (fun y => (f y, y)) (T ∘ f) := by
    funext ⟨x, y⟩
    rw [push_apply, Finset.sum_eq_single y]
    · by_cases h : f y = x <;> simp [k, h]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]
  exact ires_of_push R _ _ fun _ _ _ h => ⟨h.1.1, h.2⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis View

variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}

theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl

theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl

theorem ires_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.IRes R T M.view U ↔ L.IRes R T M U := by
  unfold View.IRes
  exact ⟨fun h => (ires_expand ..).trans (h.trans (ires_of_expansion ..)),
         fun h => (ires_of_expansion ..).trans (h.trans (ires_expand ..))⟩

theorem res_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.Res T M.view U ↔ L.Res T M U :=
  ires_view_iff.trans ires_top

end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Pad ===
section




noncomputable section

open NumberField Real

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan



structure Pad (K : Type) [Field K] (Q h : ℝ) where
  
  G : Type
  
  H : Type
  [groupG : AddCommGroup G]
  [finiteG : Finite G]
  [finiteH : Finite H]
  red : 𝓞 K →+ G
  rep : G → 𝓞 K
  red_rep (g) : red (rep g) = g
  
  tag : 𝓞 K → H
  tag_inj {x y : 𝓞 K} {g g' : G}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : tag (x - rep g) = tag (y - rep g')) :
    x - rep g = y - rep g'
  log_G : log (Nat.card G) ≤ Q ^ 6
  log_H : log (Nat.card H) ≤ log (Nat.card G) + 1 / Q ^ 496
  rep_width (g) : WidthLE (rep g) (h + 1000 * log Q)
  sub_width {x : 𝓞 K} (hx : WidthLE x h) (g) :
    WidthLE (x - rep g) (h + 1000 * log Q)

instance {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : AddCommGroup P.G := P.groupG
instance {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : Finite P.G := P.finiteG
instance {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : Finite P.H := P.finiteH

instance {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h) : Nonempty P.H :=
  ⟨P.tag 0⟩



variable (K : Type) [Field K] [NumberField K]

private abbrev Idx := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

private abbrev coord := (RingOfIntegers.basis K).equivFun


private def reduce (L : ℕ) : 𝓞 K →+ (Idx K → ZMod L) where
  toFun x i := coord K x i
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

variable {K}


private def repr {L : ℕ} (g : Idx K → ZMod L) : 𝓞 K :=
  (coord K).symm (fun i => (g i).val)

variable {L : ℕ} [NeZero L]

private lemma reduce_repr (g : Idx K → ZMod L) :
    reduce K L (repr g) = g := by
  ext i
  change (coord K (repr g) i : ZMod L) = _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma repr_width (g : Idx K → ZMod L) :
    WidthLE (repr g) (log L + widthCoordCost K) := by
  apply WidthLE.of_coord
  intro i
  rw [exp_log (Nat.cast_pos.mpr (NeZero.pos L)), ← Module.Basis.equivFun_apply]
  change |(coord K (repr g) i : ℝ)| ≤ _
  rw [repr, LinearEquiv.apply_symm_apply, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (g i).val_lt.le


private lemma tag_inj {h : ℝ} {M : ℕ} (hM : L + 2 * exp (h + widthCoordCost K) ≤ M)
    {x y : 𝓞 K} {g g' : Idx K → ZMod L}
    (hx : WidthLE x h) (hy : WidthLE y h)
    (e : reduce K M (x - repr g) = reduce K M (y - repr g')) :
    x - repr g = y - repr g' := by
  apply (coord K).injective
  ext i
  rw [← sub_eq_zero]
  apply Int.eq_zero_of_abs_lt_dvd (m := M)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congrFun e i
  · have eval {z : 𝓞 K} (hz : WidthLE z h) :
        |(coord K z i : ℝ)| ≤ exp (h + widthCoordCost K) := by
      simpa [coord, Module.Basis.equivFun_apply] using hz.coord i
    rw [← Int.cast_lt (R := ℝ)]
    simp only [repr, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      Int.cast_abs, Int.cast_sub, Int.cast_natCast]
    have hv (z : ZMod L) : (z.val : ℝ) ∈ Set.Ico 0 (L : ℝ) :=
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr z.val_lt⟩
    obtain ⟨_, _⟩ := abs_le.mp (eval hx)
    obtain ⟨_, _⟩ := abs_le.mp (eval hy)
    obtain ⟨_, _⟩ := hv (g i)
    obtain ⟨_, _⟩ := hv (g' i)
    rw [abs_lt]
    constructor <;> linarith




private lemma lengths {Q C h : ℝ} (hQ : 1000 ≤ Q)
    (hC : 0 < C) (hCQ : C ≤ log Q) (hh : 0 ≤ h) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ L + 2 * exp (h + C) ≤ M ∧
      log L ≤ h + 499 * log Q ∧ log M - log L ≤ 1 / Q ^ 497 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  let t := exp (h + C)
  have t1 : 1 ≤ t := one_le_exp (by linarith)
  let L := ⌈3 * t * Q ^ 497⌉₊
  let M := ⌈L + 2 * t⌉₊
  have l : 0 < L := by unfold L; positivity
  have m : 0 < M := by unfold M; positivity
  have l' : 0 < (L : ℝ) := Nat.cast_pos.mpr l
  have m' : 0 < (M : ℝ) := Nat.cast_pos.mpr m
  refine ⟨L, M, l, m, Nat.le_ceil _, ?_, ?_⟩
  · rw [log_le_iff_le_exp l']
    calc
      (L : ℝ) ≤ 3 * t * Q ^ 497 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 4 * t * Q ^ 497 := by
        linarith only [one_le_mul_of_one_le_of_one_le t1 (one_le_pow₀ (n := 497) q1)]
      _ ≤ Q * t * Q ^ 497 := by gcongr; linarith
      _ = exp (log Q + (h + C) + (497 : ℕ) * log Q) := by
        rw [exp_add, exp_add, exp_nat_mul, exp_log q0]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith)
  · rw [← log_div m'.ne' l'.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [div_sub_one l'.ne', div_le_div_iff₀ l' (by positivity), one_mul]
    have me : (M : ℝ) < L + 2 * t + 1 := Nat.ceil_lt_add_one (by positivity)
    calc
      _ ≤ 3 * t * Q ^ 497 := by gcongr; linarith
      _ ≤ L := Nat.le_ceil _

variable (K)

private lemma log_card (n : ℕ) :
    log (Nat.card (Idx K → ZMod n)) = Nat.card (Idx K) * log n := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, log_pow]


theorem pads_exist :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ {h}, 0 ≤ h → h ≤ Q ^ 4 → Nonempty (Pad K Q h) := by
  refine ⟨max 1000 (max (exp (widthCoordCost K)) (Nat.card (Idx K))), ?_⟩
  intro Q hQ h h0 h4
  obtain ⟨q, hw⟩ := max_le_iff.mp hQ
  obtain ⟨hc, hd⟩ := max_le_iff.mp hw
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  have qlog : 0 ≤ log Q := log_nonneg q1
  have q2 : log 2 ≤ log Q := log_le_log (by norm_num) (by linarith)
  have c := (le_log_iff_exp_le q0).mpr hc
  obtain ⟨L, M, hl, hm, hM, hL, hgap⟩ := lengths q (widthCoordCost_pos K) c h0
  have : NeZero L := ⟨hl.ne'⟩
  have : NeZero M := ⟨hm.ne'⟩
  refine ⟨{
    G := Idx K → ZMod L
    H := Idx K → ZMod M
    red := reduce K L
    rep := repr
    red_rep := reduce_repr
    tag := reduce K M
    tag_inj := tag_inj hM
    log_G := ?_
    log_H := ?_
    rep_width g := (repr_width g).mono (by linarith)
    sub_width := ?_
  }⟩
  · rw [log_card, pow_succ Q 5, pow_succ' Q 4, mul_comm _ (log L)]
    have : log Q ≤ Q ^ 4 :=
      (log_le_self q0.le).trans (le_self_pow₀ q1 (by decide))
    have lm : log L ≤ 500 * Q ^ 4 := by linarith
    exact mul_le_mul (lm.trans (by gcongr; linarith)) hd (by positivity) (by positivity)
  · rw [log_card, log_card, add_comm, ← sub_le_iff_le_add, ← mul_sub]
    calc
      _ ≤ Nat.card (Idx K) * (1 / Q ^ 497) := by gcongr
      _ ≤ Q * (1 / Q ^ 497) := by gcongr
      _ = 1 / Q ^ 496 := by field_simp
  · intro x hx g
    apply (hx.sub (repr_width g)).mono
    rw [← max_add_add_right, max_le_iff]
    constructor <;> linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Blocks ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X Y : Type} [Field K] {L : Layout S X} {M : Layout S Y}

lemma tensorClass_onto : Function.Surjective (tensorClass : Obj K S → _) := Quotient.mk_surjective

lemma tensorClass_eq {x y : Obj K S} : tensorClass x = tensorClass y ↔ x.Res y ∧ y.Res x :=
  ⟨Quotient.exact, @Quotient.sound _ (mutualSetoid K S) _ _⟩


lemma tensorClass_embed [Finite X] [Finite Y] {e : X → Y} (he : L.Local M e)
    (hi : Function.Injective e)
    {t : X → K} {u : Y → K} (hp : ∀ x, u (e x) = t x)
    (hz : ∀ y ∉ Set.range e, u y = 0) :
    tensorClass (Raw.of L t).obj = tensorClass (Raw.of M u).obj := by
  classical
  let := Fintype.ofFinite X
  refine tensorClass_eq.mpr ⟨Obj.res_obj.mpr ?_, Obj.res_obj.mpr ?_⟩
  · change L.Res t M u
    rw [Layout.res_iff]
    refine ⟨_,Layout.pure_eq (he.comp (L.local_fst M)) (L.local_snd M), fun y => ?_⟩
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hy
      simp [hp,hi.eq_iff]
    · rw [hz y hy]
      have hn (x : X) : e x ≠ y := fun h => hy ⟨x,h⟩
      simp [hn]
  · change M.Res u L t
    rw [← funext hp]
    exact Layout.res_pull _ he

section Disjoint
variable (A : J → S → Type) (j : J)

lemma embedBlock_inj : Function.Injective (embedBlock A j) := by
  intro x y h
  funext s
  simpa [embedBlock] using congrFun h s

lemma embedBlock_local : (cart _).Local (cart _) (embedBlock A j) := by
  intro s x y h i he
  simp [embedBlock,h i he]

lemma block_embed (t : (∀ s, A j s) → K) (x) :
    block A j t (embedBlock A j x) = t x :=
  (embedBlock_inj A j).extend_apply ..

lemma block_zero (t : (∀ s, A j s) → K) (y) (hy : y ∉ Set.range (embedBlock A j)) :
    block A j t y = 0 := Function.extend_apply' _ _ _ hy

lemma tensorClass_block [Finite J] [Finite S] [∀ j s, Finite (A j s)] (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj :=
  (tensorClass_embed (embedBlock_local A j) (embedBlock_inj A j) (block_embed A j t)
    (block_zero A j t)).symm

lemma block_site (t : (∀ s, A j s) → K) {x} (h : block A j t x ≠ 0) (s : S) :
    (x s).fst = j := by
  by_cases hx : x ∈ Set.range (embedBlock A j)
  · obtain ⟨_,rfl⟩ := hx
    rfl
  exact (h (block_zero A j t x hx)).elim

lemma reads_block (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s := by
  intro i j x y hx hy e
  exact (block_site A i _ hx s).symm.trans
    ((congrArg Sigma.fst (e s rfl)).trans (block_site A j _ hy s))

end Disjoint

lemma readingRules (K S : Type) [Field K] [Finite S] : ReadingRules K S where
  embed _ _ _ := ⟨block_embed _ _ _,block_zero _ _ _⟩
  pad A _ j t := tensorClass_block A j t
  reads := reads_block
  exists_rep x := by
    choose z hz using fun j => tensorClass_onto (x j)
    choose A hfin u hu using fun j => obj_cart (z j)
    refine ⟨_,inferInstance,cart _,_,reads_block A u, fun j => ?_⟩
    rw [tensorClass_block,← hu,hz]



lemma Reads.decode [Nonempty J] {t : J → X → K} {s : S} (h : Reads L t s) :
    ∃ d : X → J, L.At s d ∧ ∀ j x, t j x ≠ 0 → d x = j := by
  classical
  have (i : L.Leg s) : ∃ j : J, ∀ k x, t k x ≠ 0 → L.coord s x = i → j = k := by
    by_cases hi : ∃ k x, t k x ≠ 0 ∧ L.coord s x = i
    · obtain ⟨j,y,hj,rfl⟩ := hi
      exact ⟨j,fun k x hx e => h j k y x hj hx ((L.coord_eq_iff ..).mp e.symm)⟩
    exact ⟨Classical.arbitrary _,fun k x hx e => (hi ⟨k,x,hx,e⟩).elim⟩
  choose d hd using this
  exact ⟨_,(L.at_coord s).then_apply d, fun j x hx => hd _ j x hx rfl⟩

section
variable [Fintype S] [Fintype X] [Fintype J]

lemma send_sum (f : LegMaps K L M) (t : J → X → K) :
    send f (∑ j, t j) = ∑ j, send f (t j) := by
  funext y
  simp only [send, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma send_congr {f g : LegMaps K L M} (t : X → K)
    (h : ∀ s x y, t x ≠ 0 → f.entry s (x,y) = g.entry s (x,y)) :
    send f t = send g t := by
  funext y
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : t x = 0
  · simp [hx]
  exact congrArg _ (Finset.prod_congr rfl (fun s _ => h s x y hx))

lemma multiplex [Nonempty J] (t : J → X → K) (h : ∀ s, Reads L t s)
    (f : J → LegMaps K L M) :
    ∃ g : LegMaps K L M,
      (∀ s z, ∃ j, g.entry s z = (f j).entry s z) ∧
      send g (∑ j, t j) = ∑ j, send (f j) (t j) := by
  choose d hd hr using fun s => (h s).decode
  let g : LegMaps K L M := {
    entry := fun s z => (f (d s z.1)).entry s z
    at_leg := by
      intro s z w e
      dsimp only
      rw [hd s _ _ e.1]
      exact (f _).at_leg _ _ _ e
  }
  refine ⟨g, fun _ _ => ⟨_,rfl⟩,?_⟩
  rw [send_sum]
  refine Finset.sum_congr rfl fun j _ => send_congr _ fun s x y hx => ?_
  simp [g,hr s j x hx]

end

lemma reads_res [Finite S] [Nonempty S] [Finite X] [Fintype J]
    (t : J → X → K) (h : ∀ s, Reads L t s) (u : Y → K) :
    L.Res (∑ j, t j) M u ↔
      ∃ v : J → Y → K, (∀ j, L.Res (t j) M (v j)) ∧ ∑ j, v j = u := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite S
  simp only [res_legMaps]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_, fun _ => ⟨f,rfl⟩,(send_sum f t).symm⟩
  · rintro ⟨v,hv,rfl⟩
    cases isEmpty_or_nonempty J
    · let g : LegMaps K L M := ⟨fun _ _ => 0,fun _ _ _ _ => rfl⟩
      exact ⟨g, by rw [send_sum]; simp⟩
    choose f hf using hv
    obtain ⟨g,_,hg⟩ := multiplex t h f
    exact ⟨g, by simp [hg,hf]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Mv ===
section






noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]


def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)

theorem toExp_apply {n : ℕ} (e : B → Fin n) (b : B) : toExp e b = (e b).val := rfl

theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)



section
variable [Field K]

open Classical in

def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin (Fintype.card ι), monomial (toExp e) (∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b))

variable (z : B → ι → K) (i : B → ι)

theorem coeff_toExp_mvL (e : B → Fin (Fintype.card ι)) :
    coeff (toExp e) (mvL z i) = ∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b) := by
  classical
  simp [mvL, coeff_sum, coeff_monomial, toExp_injective.eq_iff]

theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin (Fintype.card ι), toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_sum, coeff_monomial, h])

theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < (Fintype.card ι) := by
  have hn : 0 < (Fintype.card ι) := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt

theorem totalDegree_mvL : (mvL z i).totalDegree ≤ Fintype.card B * ((Fintype.card ι) - 1) := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.card_univ (α := B), ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => Nat.le_pred_of_lt (e b).isLt

theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin (Fintype.card ι), x b ^ j.val * lagrange (Fintype.card ι) (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl

variable {z}

theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin (Fintype.card ι), z b (j b) ^ k.val * lagrange (Fintype.card ι) (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander (Fintype.card ι) (z b) * lagrange (Fintype.card ι) (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)


theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]

theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)

end

open Real (exp)

theorem norm_coeff_mvL [NormedField K] {h : ℝ} {z : B → ι → K}
    (hz : ∀ b, Tame h (z b)) (i : B → ι) (m : B →₀ ℕ) :
    ‖coeff m (mvL z i)‖ ≤ exp (Fintype.card B * ((Fintype.card ι) * (2 * h + 1))) := by
  by_cases h0 : coeff m (mvL z i) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨e, rfl⟩ := support_mvL z i (mem_support_iff.mpr h0)
  rw [coeff_toExp_mvL, norm_prod, Real.exp_nat_mul,
    ← Finset.card_univ (α := B), ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => (hz b).small_lagrange ..

end OAI.NumberTheory.Transcendence.Grid
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu ===
section




noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier

namespace Menu

variable {x y : Obj K S}

instance : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

lemma ext {m n : Menu K S} (h : ∀ x, x ∈ m ↔ x ∈ n) : m = n :=
  SetLike.ext h

lemma finite (m : Menu K S) : (m : Set (Obj K S)).Finite := m.2

lemma live (m : Menu K S) : Live (m : Set (Obj K S)) := m.3

lemma nonempty (m : Menu K S) : (m : Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩

instance (m : Menu K S) : Nonempty m := m.nonempty.to_subtype
instance (m : Menu K S) : Fintype m := m.finite.fintype

instance : PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
instance : Max (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
instance : SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)

lemma le_iff {m n : Menu K S} : m ≤ n ↔ (m : Set (Obj K S)) ⊆ n := Iff.rfl

@[simp]
lemma coe_sup (m n : Menu K S) : ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl

@[simp]
lemma mem_sup {m n : Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl

def single (x : Obj K S) (h : x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩

@[simp] lemma coe_single (hx : x ≠ 0) : (single x hx : Set (Obj K S)) = {x} := rfl

@[simp] lemma mem_single (hx : x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl

instance : One (Menu K S) := ⟨single 1 one_ne_zero⟩
instance : Mul (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩

lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs

instance : Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩

instance : CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : Tropical.SupDistrib (Menu K S) :=
  ⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩

def coeHom : Menu K S →* Set (Obj K S) := ⟨⟨SetLike.coe,rfl⟩,fun _ _ => rfl⟩

@[simp] lemma coe_one : (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one : x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n : Menu K S) : ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m : Menu K S) (n : ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl
lemma mul_mem {m n : Menu K S} (hx : x ∈ m) (hy : y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy
lemma pow_mem {m : Menu K S} (hx : x ∈ m) (n : ℕ) : x^n ∈ m^n :=
  Set.pow_mem_pow hx

@[simp] lemma coe_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    (↑(∏ i ∈ s, f i) : Set (Obj K S)) = ∏ i ∈ s, (f i : Set (Obj K S)) :=
  map_prod coeHom _ _

lemma single_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    single (x*y) (mul_ne_zero hx hy) = single x hx * single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm


def map (f : S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_, m.finite.image _, m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one, map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

@[simp] lemma coe_map (f : S → S') (m : Menu K S) :
    (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl

lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl

lemma map_sup (f : S → S') (m n : Menu K S) : map f (m ⊔ n) = map f m ⊔ map f n :=
  SetLike.coe_injective (Set.image_union ..)

lemma map_single (f : S → S') (hx : x ≠ 0) :
    map f (single x hx) = single (Obj.map f x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton


def R (m n : Menu K S) := AsymptoticOrder (m : Set (Obj K S)) n

lemma compatible : Tropical.Compatible (R (K := K) (S := S)) where
  of_le := AsymptoticOrder.of_sub
  trans h g := AsymptoticOrder.trans h g (live _)
  mul_right z h := AsymptoticOrder.mul_right h z
  sup_le h g := AsymptoticOrder.union h g (live _)
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    exact Dominated.tx (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩)

end Menu

namespace Price


def pay (p : Price K S) (m : Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : m => p x)

lemma pay_continuous (m : Menu K S) : Continuous (fun p : Price K S => p.pay m) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_eval _

variable (p : Price K S) {x : Obj K S}

lemma pay_le {m : Menu K S} {a : ℝ} : p.pay m ≤ a ↔ ∀ x ∈ m, p x ≤ a := by
  simp [pay]

lemma le_pay {m : Menu K S} (hx : x ∈ m) : p x ≤ p.pay m :=
  p.pay_le.mp le_rfl x hx

lemma pay_achieve (m : Menu K S) : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i : m => p i)
  have b : p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z : x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩

@[simp]
lemma pay_single (h : x ≠ 0) : p.pay (Menu.single x h) = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')

lemma pay_nonneg (m : Menu K S) : 0 ≤ p.pay m :=
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)

lemma pay_le_pay {m n : Menu K S} :
    p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩, fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)

lemma pay_tx {m n : Menu K S} (h : AsymptoticOrder (m : Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))

lemma pay_mono : Monotone p.pay :=
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)

@[simp] lemma pay_mul (m n : Menu K S) : p.pay (m*n) = p.pay m + p.pay n := by
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)

@[simp] lemma pay_sup (m n : Menu K S) : p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)


lemma tropical : Tropical.IsPrice Menu.R p.pay := ⟨p.pay_tx, p.pay_mul, p.pay_sup⟩

@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one

@[simp] lemma pay_pow (m : Menu K S) (n : ℕ) : p.pay (m^n) = n * p.pay m :=
  p.tropical.pow _ _

lemma pay_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    p.pay (∏ i ∈ s, f i) = ∑ i ∈ s, p.pay (f i) :=
  p.tropical.prod _ _

@[simp]
lemma pay_pull (f : S' → S) (m : Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx

@[simp]
lemma pay_scale (c : ℝ) (hc : 0 ≤ c) (m : Menu K S) : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx

@[simp]
lemma pay_zero (m : Menu K S) : (0 : Price K S).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price K S).pay_achieve m; e

lemma ext_pay {p q : Price K S} (e : ∀ m, p.pay m = q.pay m) : p = q := by
  apply Price.ext
  intro x
  by_cases h : x = 0
  · simp [h]
  · simpa using e (Menu.single x h)

end Price



namespace Menu
variable {v : Menu K S → ℝ} (hv : Tropical.IsPrice R v)
include hv

lemma single_le {x : Obj K S} {m : Menu K S} (hx : x ≠ 0) (h : x ∈ m) :
    v (single x hx) ≤ v m :=
  hv.mono (AsymptoticOrder.of_sub (Set.singleton_subset_iff.mpr h))

lemma achieve (m : Menu K S) :
    ∃ x ∈ m, ∃ hx, v m = v (single x hx) := by
  let T := {x : m // (x : Obj K S) ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y' : T := ⟨⟨_,hy⟩,y0⟩
  have : Nonempty T := ⟨y'⟩
  let f : T → Menu K S := fun x => single x.1 x.2
  let n := Finset.univ.sup' Finset.univ_nonempty f
  have mem (z : T) : (z.1 : Obj K S) ∈ n := by
    have le : f z ≤ n := Finset.le_sup' f (Finset.mem_univ _)
    exact le (Set.mem_singleton _)
  have r : R m n := Dominated.tx (by
    intro x hx
    by_cases z : x = 0
    · subst x; exact ⟨_,mem y', Obj.Res.zero _⟩
    · exact ⟨_,mem ⟨⟨_,hx⟩,z⟩,Obj.Res.refl _⟩)
  have k := hv.mono r
  dsimp only [n] at k
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at k
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v ∘ f)
  exact ⟨_, x.1.2, x.2, le_antisymm (k.trans e.le) (single_le hv _ x.1.2)⟩

end Menu


lemma Price.of_tropical {v : Menu K S → ℝ} (hv : Tropical.IsPrice Menu.R v) :
    ∃ p : Price K S, v = p.pay := by
  let f := fun x : Obj K S => if h : x ≠ 0 then v (Menu.single x h) else 0
  have z : f 0 = 0 := dite_eq_right (not_not.mpr rfl)
  have s {x} (h : x ≠ 0) : f x = v (Menu.single x h) := dite_eq_left h
  have nn (x) : 0 ≤ f x := by
    by_cases h : x = 0
    · rw [h,z]
    · rw [s h]
      exact hv.nonneg Menu.compatible _
  have hf : IsPrice f := {
    zero := z
    nonneg := nn
    mul := by
      intro x y hx hy
      rw [s hx,s hy,s (mul_ne_zero hx hy),Menu.single_mul,hv.mul]
    res := by
      intro x y h
      by_cases hy : y = 0
      · rw [hy,z]; exact nn x
      rw [s hy,s (h.ne hy)]
      exact hv.mono (Dominated.tx (by intro b hb; rw [show b = y from hb]; exact ⟨_,rfl,h⟩))
    tx := by
      intro x V hf hl t
      let n : Menu K S := ⟨V,hf,hl⟩
      obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv n
      refine ⟨y,hy,?_⟩
      by_cases hx : x = 0
      · rw [hx,z]; exact nn y
      rw [s hx,s zy,←e]
      exact hv.mono t
  }
  let p : Price K S := ⟨f,hf⟩
  refine ⟨p, funext (fun m => ?_)⟩
  apply le_antisymm
  · obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
    rw [e,← s zx]
    exact p.le_pay hx
  · obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
    exact e.le.trans ((s zx).le.trans (Menu.single_le hv zx hx))

lemma Menu.compare_of_unit {g : Obj K S} (hg : g ≠ 0)
    (hu : Tropical.IsPowerUnit Menu.R (Menu.single g hg))
    {m n : Menu K S} (h : ∀ p : Price K S, p.pay m ≤ p.pay n) :
    AsymptoticOrder (m : Set (Obj K S)) n := by
  refine AsymptoticOrder.of_iterates (g := g) n.live (fun d _ => ?_)
  exact Menu.compatible.iterates (x := m) (y := n) hu (fun v hv => by
    obtain ⟨p,rfl⟩ := Price.of_tropical hv
    exact h p) d


lemma Menu.tx_iff [Laws] [Finite S] [Nonempty S] (m n : Menu K S) :
    AsymptoticOrder (m : Set (Obj K S)) n ↔ ∀ p : Price K S, p.pay m ≤ p.pay n :=
  ⟨fun h p => p.pay_tx h, fun h =>
    Laws.compare _ _ m.finite m.live n.finite n.live
      (fun p => p.pay_le_pay.mp (h p))⟩

lemma Price.pay_sup' {J : Type*} (p : Price K S) {s : Finset J} (hs : s.Nonempty)
    (f : J → Menu K S) :
    p.pay (s.sup' hs f) = s.sup' hs (p.pay ∘ f) :=
  Finset.apply_sup'_eq_sup'_comp _ _ p.pay_sup

lemma Menu.mem_sup' {J : Type*} {s : Finset J} (hs : s.Nonempty)
    {f : J → Menu K S} {x : Obj K S} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  constructor
  · refine Finset.sup'_induction hs f (p := fun m => x ∈ m → ∃ i ∈ s, x ∈ f i) ?_ ?_
    · exact fun _ a _ b => Or.rec a b
    · exact fun i hi hx => ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact (Menu.le_iff.mp (Finset.le_sup' f hi)) hx


lemma Menu.motion [Laws] [Fintype S] (m : Menu K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p.pay (Menu.map f m) ≤ p.pay (Menu.map g m) + (∑ i, p.d (f i) (g i)) * C := by
  choose C nn h using fun x : m => obj_motion (x : Obj K S)
  obtain ⟨x,hx⟩ := Finite.exists_max C
  refine ⟨_,nn x,fun p f g => p.pay_le.mpr ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (h ⟨y,hy⟩ p f g).trans (add_le_add
    (p.le_pay (mem_map.mpr ⟨_,hy,rfl⟩))
    (mul_le_mul_of_nonneg_left (hx _) (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..))))

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement ===
section


section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout


lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)

lemma sum_log_card_leg {S X : Type} [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr h =>
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'


lemma map_const {S I X : Type} (L : Layout S X) (a : I) :
    L.map (fun _ => a) = atom a X := by
  apply Layout.ext; intro b x y
  exact ⟨fun h e => L.separate fun s => h s e.symm,
    fun h _ e => by rw [h e.symm]; exact L.refl _ _⟩

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)

variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

private lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e

private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

section general

variable [DecidableEq S]

lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩

lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    exact Layout.ext fun _ _ _ => and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..

lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..

lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])


lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim


lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)

end general


lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) (T : X → K) :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun f => p.move L T f g) ?_
  simp only [Flat.Cap.width_pair]
  have h : Continuous fun f : I → Plane =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
    fun_prop
  simpa using h.tendsto g

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Slices ===
section





noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices

open MvPowerSeries WithPiTopology
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

variable {K X Y : Type} [CommSemiring K]


def embed :
    MvPolynomial Y (MvPowerSeries X K) →+* MvPowerSeries (X ⊕ Y) K :=
  sumEquivRight.symm.toAlgHom.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom


def slice (F : MvPowerSeries (X ⊕ Y) K) (e : Y →₀ ℕ) : MvPowerSeries X K :=
  coeff e (sumEquivRight F)

lemma coeff_flat (F : MvPowerSeries (X ⊕ Y) K) (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    coeff (d.sumElim e) F = coeff d (slice F e) :=
  (coeff_sumEquivRight F d e).symm

lemma sumEquivRight_embed (p : MvPolynomial Y (MvPowerSeries X K)) :
    sumEquivRight (embed p) = ↑p :=
  sumEquivRight.apply_symm_apply _

lemma slice_embed (p : MvPolynomial Y (MvPowerSeries X K)) (e : Y →₀ ℕ) :
    slice (embed p) e = MvPolynomial.coeff e p := by
  rw [slice, sumEquivRight_embed]
  rfl

lemma embed_X (y : Y) :
    embed (X := X) (K := K) (MvPolynomial.X y) = MvPowerSeries.X (.inr y) := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_X, sumEquivRight_X_inr]

lemma embed_C [Finite X] (p : MvPowerSeries X K) :
    embed (Y := Y) (MvPolynomial.C p) = rename Sum.inl p := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_C, sumEquivRight_rename_inl]

lemma slice_mul_rename [Finite X]
    (F : MvPowerSeries (X ⊕ Y) K) (p : MvPowerSeries X K) (e : Y →₀ ℕ) :
    slice (F * rename Sum.inl p) e = slice F e * p := by
  rw [slice, map_mul, sumEquivRight_rename_inl, coeff_mul_C, slice]

variable [TopologicalSpace K]

lemma hasSum_slice (F : MvPowerSeries (X ⊕ Y) K) :
    HasSum (fun e => embed (MvPolynomial.monomial e (slice F e))) F := by
  classical
  rw [hasSum_iff_hasSum_coeff]
  intro i
  obtain ⟨⟨d, e⟩, rfl⟩ := sumIndex.surjective i
  rw [show sumIndex (d, e) = d.sumElim e from rfl]
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_monomial]
  let f n := coeff d (if n = e then slice F n else 0)
  rw [show coeff d (slice F e) = f e by simp [f]]
  exact hasSum_single (f := f) e fun n hn => by simp [f, hn]


def HasShift (a : Y → MvPowerSeries X K) (F G : MvPowerSeries (X ⊕ Y) K) : Prop :=
  HasSum (fun e =>
    embed (MvPolynomial.translate a (MvPolynomial.monomial e (slice F e)))) G

namespace HasShift

lemma of_poly (a : Y → MvPowerSeries X K) (p : MvPolynomial Y (MvPowerSeries X K)) :
    HasShift a (embed p) (embed (MvPolynomial.translate a p)) := by
  simp only [HasShift, slice_embed]
  have h := congrArg (fun q => embed (MvPolynomial.translate a q)) (MvPolynomial.as_sum p)
  simp only [map_sum] at h
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun e he => ?_
  simp only [MvPolynomial.mem_support_iff, not_not] at he
  simp [he]

variable [Finite X] {a : Y → MvPowerSeries X K}

lemma of_continuous (f : MvPowerSeries (X ⊕ Y) K →+* MvPowerSeries (X ⊕ Y) K)
    (hf : Continuous f)
    (hc : ∀ p, f (rename Sum.inl p) = rename Sum.inl p)
    (hx : ∀ y, f (MvPowerSeries.X (.inr y)) = MvPowerSeries.X (.inr y) + rename Sum.inl (a y))
    (F : MvPowerSeries (X ⊕ Y) K) : HasShift a F (f F) := by
  have h (p) : embed (MvPolynomial.translate a p) = f (embed p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.translate_C, embed_C, hc]
    | add _ _ i j => simp only [map_add, i, j]
    | mul_X _ _ i =>
      simp only [map_mul, i, MvPolynomial.translate_X, map_add, embed_X, embed_C, hx, add_comm]
  exact ((hasSum_slice F).map f hf).congr_fun fun _ => h _


lemma coeff_formula {F G : MvPowerSeries (X ⊕ Y) K} (h : HasShift a F G)
    (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    HasSum (fun j =>
      coeff (d.sumElim (e + j)) (F * rename Sum.inl (j.prod fun y n => a y ^ n)) *
        ((e + j).choose e : K)) (coeff (d.sumElim e) G) := by
  have hs := hasSum_iff_hasSum_coeff.mp h (d.sumElim e)
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_translate_monomial] at hs
  simp only [coeff_flat, slice_mul_rename]
  -- discard terms indexed by degrees not dominating e
  refine (((add_right_injective e).hasSum_iff ?_).mpr hs).congr_fun (fun j => ?_)
  · intro i hi
    have hle : ¬ e ≤ i := fun h => hi ⟨i - e, add_tsub_cancel_of_le h⟩
    rw [Finsupp.choose_eq_zero_iff.mpr hle]
    simp
  · rw [Function.comp_apply, add_tsub_cancel_left, mul_assoc, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul, mul_comm]

end HasShift

end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width ===
section



section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


lemma width_eq_angular {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width s = ∫ x, s.sup' hs (fun v => ⟪v, x⟫) ∂angular := by
  rw [Flat.Cap.width_eq]
  simp only [Flat.Cap.support, dite_eq_left hs]
  refine gaussian_mul_integral_eq_angular
    (Continuous.finset_sup'_apply hs (fun _ _ => continuous_const.inner continuous_id)).measurable
    fun t ht x => ?_
  simp only [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (t * ·) (fun a b => mul_max_of_nonneg _ _ ht.le)
    (f := fun v => ⟪v, x⟫)).symm

lemma integral_posPart_inner_angular (v : Plane) :
    ∫ x, max ⟪v, x⟫ 0 ∂angular = ‖v‖ := by
  classical
  have h := width_eq_angular (s := {v, 0}) (Finset.insert_nonempty _ _)
  rw [Flat.Cap.width_pair] at h
  simpa [Finset.sup'_insert (Finset.singleton_nonempty _)] using h.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofModel ===
section




noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion


structure Setup (R K : Type) [CommRing R] [Field K] where
  P : Pricing R K
  t : ℝ
  ht : 0 < t
  law : LawAt P t

variable {R K L X Y I J : Type} [CommRing R] [Field K]


def coord (y : Y) : Y → R := by
  classical
  exact Pi.single y 1

lemma coord_ne {x y : Y} (h : x ≠ y) : coord (R := R) y x = 0 := by
  classical
  exact Pi.single_eq_of_ne h _

lemma coord_unit : coord (R := R) () = fun _ => 1 := by
  funext ⟨⟩
  simp [coord]

variable [Fintype Y] [Finite I] [Finite J]

@[simp]
lemma lin_coord (y : Y) (z : Y → Signal R L X) :
    Signal.lin (coord y) z = z y := by
  classical
  simp [Signal.lin, coord, Pi.single_apply, ite_smul]

@[simp]
lemma lin_unit (z : Unit → Signal R L X) :
    Signal.lin (fun _ => 1) z = z () := by
  simp [Signal.lin]

variable (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma model_taps (i : I) : (model r a A).Taps (Signal.lin (A i) Signal.var) (a i) :=
  Taps.tap (T := model r a A) i

section
variable {r a A}

lemma model_taps_of_mem {b : Pair} {B : Y → R} (h : ∃ i, a i = b ∧ A i = B) :
    (model r a A).Taps (Signal.lin B Signal.var) b := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact model_taps r a A i

end

lemma model_row (y : Y) : (model r a A).Taps (Signal.var y) (r y) :=
  Taps.row (T := model r a A) y

lemma model_embeds_iff {V : Bose R Unit X} {f : Y → X} (hf : Function.Injective f) :
    (model r a A).Embeds V f ↔
      (∀ y, V.row (f y) = r y) ∧
      ∀ i, V.Taps (Signal.lin (A i) (fun y => Signal.var (f y))) (a i) := by
  constructor
  · intro h
    refine ⟨h.row, fun i => ?_⟩
    simpa using h.taps (model_taps r a A i)
  · rintro ⟨hr, ht⟩
    refine ⟨hf, sup_le_sup bot_le le_rfl, hr, fun i => ?_⟩
    change V.Taps (Signal.rename f (Signal.lin (A i) Signal.var)) (a i)
    simpa using ht i

namespace Setup

-- Deliberately explicit in r, a and A lest the many models be confused.
def cost (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : EReal :=
  (model r a A).press S.P S.t

section
variable {r a A}

lemma cost_mono {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, (model r b B).Taps (Signal.lin (A i) Signal.var) (a i)) :
    S.cost r a A ≤ S.cost r b B :=
  S.law.press_mono_one (embeds_id le_rfl rfl h)

lemma cost_mono_reindex {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, ∃ j, b j = a i ∧ B j = A i) :
    S.cost r a A ≤ S.cost r b B :=
  S.cost_mono fun i => model_taps_of_mem (h i)

end

lemma cost_eq_zero
    (h : ∀ (X : Type) (z : Y → Signal R Unit X) (T : Bose R Unit X),
      (∀ y, T.Taps (z y) (r y)) → ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    S.cost r a A = 0 := by
  let T := Bose.empty R (⊥ : View _ Unit)
  have e := S.law.press_addModel T r a A 1
  rw [S.law.press_addTaps (h _ _ (T.addRows r) (fun y =>
      Taps.row (T := T.addRows r) (.inr y))), S.law.press_addRows, S.law.press_empty] at e
  have ee := congrArg (· - (↑(S.P.price.center (⊥ : View _ Unit)) : EReal)) e.symm
  rw [EReal.add_sub_cancel_left, ← EReal.coe_sub, sub_self, EReal.coe_zero] at ee
  exact ee

lemma cost_empty [IsEmpty I] : S.cost r a A = 0 :=
  S.cost_eq_zero r a A fun _ _ _ _ => isEmptyElim

lemma cost_nonneg : 0 ≤ S.cost r a A := by
  rw [← S.cost_empty r Empty.elim Empty.elim]
  exact S.cost_mono isEmptyElim


lemma increment [Finite L] [Finite X] (b : J → Pair) (B : J → Y → R)
    (T : Bose R L X) (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press S.P S.t w + S.cost r a A ≤
      T.press S.P S.t w + S.cost r (Sum.elim a b) (Sum.elim A B) := by
  unfold cost
  rw [← model_addTaps]
  exact S.law.increment T r a b A B z hr ha w


def scalar (c : Pair) (a : I → Pair) : EReal :=
  S.cost (fun _ : Unit => c) a (fun _ _ => 1)

lemma scalar_nonneg (c : Pair) (a : I → Pair) : 0 ≤ S.scalar c a :=
  S.cost_nonneg ..

lemma scalar_base (c : Pair) (a : I → Pair) (h : ∀ i, a i = c) : S.scalar c a = 0 := by
  refine S.cost_eq_zero _ _ _ fun _ _ _ hr i => ?_
  rw [lin_unit, h i]
  exact hr ()

lemma scalar_increment [Finite L] [Finite X] (c : Pair) (a : I → Pair) (b : J → Pair)
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    (hc : T.Taps z c) (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w + S.scalar c a ≤
      T.press S.P S.t w + S.scalar c (Sum.elim a b) := by
  have h := S.increment (fun _ : Unit => c) a (fun _ _ => 1) b (fun _ _ => 1) T
    (fun _ => z) w (fun _ => hc) (by simpa using ha)
  have he : (Sum.elim (fun _ _ => 1) (fun _ _ => 1) : I ⊕ J → Unit → R) =
      (fun _ _ => 1) := by funext i; cases i <;> rfl
  simpa only [scalar, he, lin_unit] using h


lemma diagonal {ι : Y → Type} [∀ y, Finite (ι y)] (d : ∀ y, ι y → Pair) :
    S.cost r (fun p : Σ y, ι y => d p.1 p.2) (fun p => coord p.1) =
      ∑ y, S.scalar (r y) (d y) := by
  classical
  induction h : Nat.card Y using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    cases isEmpty_or_nonempty Y with
    | inl _ => rw [S.cost_empty, Fintype.sum_empty]
    | inr hY =>
      obtain ⟨y⟩ := hY
      let Z := {z // z ≠ y}
      have hlt : Nat.card Z < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hy => hy rfl
      -- Peel off the row y. By induction it suffices to add this
      -- one row as a separate model.
      rw [Fintype.sum_eq_add_sum_subtype_ne _ y,
        ← ih _ hlt (fun z : Z => r z) (fun z => d z) rfl, add_comm]
      symm
      unfold scalar cost
      rw [← S.law.press_addModel, map_one]
      let e : Z ⊕ Unit ≃ Y :=
        (Equiv.optionEquivSumPUnit Z).symm.trans (Equiv.optionSubtypeNe y)
      apply S.law.press_yoneda e (map_one _)
      intro X _ V f hf
      rw [addTaps_embeds_iff, addRows_embeds_iff (hf.comp e.injective),
        model_embeds_iff _ _ _ ((hf.comp e.injective).comp Sum.inl_injective),
        model_embeds_iff _ _ _ hf]
      simp only [lin_coord, lin_unit, Signal.rename_var, Sigma.forall,
        e.surjective.forall, Sum.forall, Unique.forall_iff (α := Unit)]
      rw [and_assoc]
      exact and_and_and_comm

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Integrable ===
section




section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h

lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)

namespace Mask

variable (M : Mask)

lemma eventually_sideProfile (y : M.Y) :
    ∀ᶠ p in 𝓝 0, M.sideProfile y p = M.row y p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ j, (M.side y j).pl p < (M.row y).pl p :=
    eventually_all.mpr fun j => PL.eventually_lt (by simpa using M.side_lt y j)
  filter_upwards [h] with p hp
  refine le_antisymm ?_ (M.row_le y p)
  rw [sideProfile, PL.finSup_apply]
  apply finSup_le
  rintro (_|j)
  · exact le_rfl
  · exact (hp j).le

lemma eventually_profile : ∀ᶠ p in 𝓝 0, M.profile p = M.headProfile p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ y, M.headProfile p < M.sideProfile y p :=
    eventually_all.mpr fun y => PL.eventually_lt (by simpa using M.headProfile_lt y)
  filter_upwards [h] with p hp
  refine le_antisymm (M.profile_le_head p) ?_
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_|y)
  · exact le_rfl
  · exact (hp y).le

lemma integrable_dummyProfile (t : ℝ) : Integrable M.dummyProfile (bose t) := by
  apply M.dummyProfile.integrable_bose _ t
  filter_upwards [M.eventually_profile, eventually_all.mpr M.eventually_sideProfile]
    with p hp hs
  simp [dummyProfile_apply, hp, hs]

end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Sandwich ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace BoseMeasure

private structure Market where
  t : ℝ
  pos : 0 < t
  f : PL
  hz : ∀ᶠ P in 𝓝 0, f P = 0
  r : ℝ
  test (p q : PL) : IsSum p → IsSum q →
    (f + p ≤ q → r + (∫ P, p P ∂(bose t)) ≤ ∫ P, q P ∂(bose t)) ∧
    (q ≤ f + p → (∫ P, q P ∂(bose t)) ≤ r + ∫ P, p P ∂(bose t))

namespace Market
variable (M : Market)


private def Trade (a : ℝ) (h : PL) (y : ℝ) : Prop :=
  ∃ p q, IsSum p ∧ IsSum q ∧ h = a • M.f + p - q ∧
    y = a * M.r + (∫ P, p P ∂(bose M.t)) - ∫ P, q P ∂(bose M.t)

private theorem of_sum {p} (hp : IsSum p) : M.Trade 0 p (∫ P, p P ∂(bose M.t)) :=
  ⟨_, _, hp, .zero, by simp⟩

private theorem zero : M.Trade 0 0 0 := by simpa using M.of_sum IsSum.zero

private theorem target : M.Trade 1 M.f M.r := ⟨_, _, .zero, .zero, by simp⟩

namespace Trade
variable {M} {a b y z : ℝ} {h k : PL}

private theorem vanishes (t : M.Trade a h y) : ∀ᶠ P in 𝓝 0, h P = 0 := by
  obtain ⟨p, q, hp, hq, rfl, -⟩ := t
  filter_upwards [M.hz, hp.eventually_eq_zero, hq.eventually_eq_zero] with P hf hp hq
  simp [hf, hp, hq]

private theorem neg (t : M.Trade a h y) : M.Trade (-a) (-h) (-y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  exact ⟨_, _, hq, hp, by rw [neg_smul]; abel, by ring⟩

private theorem add (t : M.Trade a h y) (u : M.Trade b k z) : M.Trade (a + b) (h + k) (y + z) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  obtain ⟨p', q', hp', hq', rfl, rfl⟩ := u
  refine ⟨_, _, hp.add hp', hq.add hq', by rw [add_smul]; abel, ?_⟩
  simp only [PL.add_apply, integral_add (hp.integrable _) (hp'.integrable _),
    integral_add (hq.integrable _) (hq'.integrable _)]
  ring

private theorem smul (t : M.Trade a h y) (hb : 0 ≤ b) : M.Trade (b * a) (b • h) (b * y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  refine ⟨_, _, hp.smul hb, hq.smul hb, by rw [smul_sub, smul_add, smul_smul], ?_⟩
  simp only [PL.smul_apply, integral_const_mul]
  ring

private theorem nonneg_unit (t : M.Trade 1 h y) (nh : 0 ≤ h) : 0 ≤ y := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonneg.mpr ((M.test p q hp hq).2 (sub_nonneg.mp nh))

private theorem nonpos_unit (t : M.Trade 1 h y) (nh : h ≤ 0) : y ≤ 0 := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonpos.mpr ((M.test p q hp hq).1 (sub_nonpos.mp nh))


private theorem nonneg (t : M.Trade a h y) (nh : 0 ≤ h) : 0 ≤ y := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · have s := inv_pos.mpr ha
    have u := t.smul s.le
    rw [inv_mul_cancel₀ ha.ne'] at u
    exact nonneg_of_mul_nonneg_right (u.nonneg_unit (smul_nonneg s.le nh)) s
  · obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
    rw [zero_smul, zero_add] at nh
    rw [zero_mul, zero_add]
    exact sub_nonneg.mpr (integral_mono (hq.integrable _) (hp.integrable _) (sub_nonneg.mp nh))
  · have s := inv_pos.mpr (neg_pos.mpr ha)
    have u := (t.smul s.le).neg
    rw [← mul_neg, inv_mul_cancel₀ (neg_pos.mpr ha).ne'] at u
    exact nonneg_of_mul_nonneg_right
      (neg_nonpos.mp (u.nonpos_unit (neg_nonpos.mpr (smul_nonneg s.le nh)))) s

end Trade




private theorem minorant {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] (C : PointedCone ℝ (E × ℝ))
    (all : ∀ x, ∃ y, (x, y) ∈ C)
    (pos : ∀ y, (0, y) ∈ C → 0 ≤ y)
    (neg : ∀ x, x ≤ 0 → (x, 0) ∈ C) :
    ∃ L : E →ₚ[ℝ] ℝ, ∀ x y, (x, y) ∈ C → L x ≤ y := by
  let p := (LinearMap.snd ℝ E ℝ).toPMap (LinearMap.ker (LinearMap.fst ℝ E ℝ))
  obtain ⟨g, hg, hgC⟩ := riesz_extension C p
    (by rintro ⟨⟨x, y⟩, (hx : x = 0)⟩; subst x; exact pos y)
    (by
      rintro ⟨x, y⟩
      obtain ⟨z, hz⟩ := all x
      refine ⟨⟨(0, z - y), rfl⟩, ?_⟩
      change (0 + x, z - y + y) ∈ C
      simpa)
  let f := -(g.comp (LinearMap.inl ℝ E ℝ))
  have h x y (hc : (x, y) ∈ C) : f x ≤ y := by
    have hv : g (0, y) = y := hg ⟨_, rfl⟩
    change -g (x, 0) ≤ y
    rw [← hv, neg_le_iff_add_nonneg, ← map_add]
    apply hgC
    simpa using hc
  refine ⟨PositiveLinearMap.mk₀ f ?_, h⟩
  intro x hx
  simpa using h _ _ (neg _ (neg_nonpos.mpr hx))

open CompactlySupported

private abbrev X := ↥(({0} : Set Plane)ᶜ)


local instance : LocallyCompactSpace X := isClosed_singleton.isOpen_compl.locallyCompactSpace

private theorem majorize (g : (C_c(X, ℝ))) : ∃ p : PL, IsSum p ∧ ∀ x : X, g x ≤ p x := by
  let f := Function.extend Subtype.val g 0
  have hz : f =ᶠ[𝓝 0] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro h
    obtain ⟨x, _, hx⟩ := g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val h
    exact x.prop hx
  have hc : Continuous f :=
    g.hasCompactSupport.continuous_extend_zero isClosed_singleton.isOpen_compl g.continuous
  have hs : HasCompactSupport f := g.hasCompactSupport.extend_zero continuous_subtype_val
  obtain ⟨c, hu⟩ := (hs.isCompact_range hc).bddAbove
  obtain ⟨p, hp, h⟩ := exists_sum hz ⟨|c|, fun x =>
    (hu (mem_range_self x)).trans ((le_abs_self c).trans
      (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))))⟩
  exact ⟨p, hp, fun x => (Subtype.val_injective.extend_apply g 0 x).symm.trans_le (h x)⟩


private def limits : PointedCone ℝ ((C_c(X, ℝ)) × ℝ) where
  carrier := {b | ∃ a h, M.Trade a h b.2 ∧ ∀ x : X, b.1 x ≤ h x}
  zero_mem' := ⟨_, _, M.zero, fun _ => le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, _, t, ht⟩ ⟨_, _, u, hu⟩
    exact ⟨_, _, t.add u, fun x => add_le_add (ht x) (hu x)⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ _ ⟨_, _, t, ht⟩
    exact ⟨_, _, t.smul hc, fun x => mul_le_mul_of_nonneg_left (ht x) hc⟩

private def Fits (μ : Measure X) : Prop :=
  ∀ ⦃a h y⦄, M.Trade a h y → ∀ g : (C_c(X, ℝ)), (∀ x : X, g x ≤ h x) → ∫ x, g x ∂μ ≤ y

private theorem represent : ∃ μ : Measure X, IsFiniteMeasureOnCompacts μ ∧ M.Fits μ := by
  obtain ⟨L, hL⟩ := minorant M.limits
    (by
      intro g
      obtain ⟨p, hp, h⟩ := majorize g
      exact ⟨_, _, _, M.of_sum hp, h⟩)
    (by
      rintro _ ⟨_, h, t, ht⟩
      apply t.nonneg
      intro P
      by_cases hp : P = 0
      · subst P
        exact t.vanishes.self_of_nhds.ge
      · exact ht ⟨P, hp⟩)
    (fun _ hg => ⟨_, _, M.zero, hg⟩)
  exact ⟨RealRMK.rieszMeasure L, inferInstance, fun _ _ _ t g hg =>
    (RealRMK.integral_rieszMeasure L g).trans_le (hL _ _ ⟨_, _, t, hg⟩)⟩



variable {M} {a y : ℝ} {h : PL} {μ : Measure X}


private theorem cutoff_compact {C b : ℝ}
    (hz : ∀ᶠ P in 𝓝 0, h P = 0)
    (hc : 0 ≤ C) (hb : 0 < b) (hg : ∀ P, ‖h P‖ ≤ C * ‖P‖) :
    HasCompactSupport (fun x : X => (h x - C * 2 * buffer b x)⁺) := by
  let f P := (h P - C * 2 * buffer b P)⁺
  have hf : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (4 * b))
    intro P hP
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hP
    apply posPart_eq_zero.mpr
    rw [sub_nonpos, mul_assoc]
    exact (le_trans (le_abs_self _) (hg P)).trans
      (mul_le_mul_of_nonneg_left (buffer_bound hP.le) hc)
  have hz' : (0 : Plane) ∉ tsupport f := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hz, (buffer_sum hb).eventually_eq_zero] with P h0 hb
    simp [f, h0, hb]
  have : IsCompact ((Subtype.val : X → Plane) ⁻¹' tsupport f) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hf
    rw [Subtype.range_val]
    rintro P h (rfl : P = 0)
    exact hz' h
  exact .of_support_subset_isCompact this (fun _ h => subset_tsupport f h)


private theorem cutoff_bounds (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) {g : (C_c(X, ℝ))} (hg : ∀ x, g x = (h x - c * buffer b x)⁺) :
    ∫ x, g x ∂μ ∈ Icc (y - c * (4 * potential M.t b)) y := by
  constructor
  · have tb := (M.of_sum (buffer_sum hb)).smul hc
    rw [integral_buffer M.pos hb] at tb
    have bound := hμ (tb.add t.neg) (-g) (by
      intro x
      rw [CompactlySupportedContinuousMap.neg_apply, hg, PL.add_apply, PL.neg_apply,
        PL.smul_apply, ← sub_eq_add_neg, ← neg_sub (h x)]
      exact neg_le_neg (le_posPart _))
    simp only [CompactlySupportedContinuousMap.neg_apply, integral_neg] at bound
    linarith
  · apply hμ t
    intro x
    rw [hg]
    exact sup_le (sub_le_self _ (mul_nonneg hc ((buffer_sum hb).nonneg _))) (nh _)

variable [IsFiniteMeasureOnCompacts μ]


private theorem recover (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable (fun x : X => h x) μ ∧ ∫ x : X, h x ∂μ = y := by
  obtain ⟨C, hc, hg⟩ := norm_le h t.vanishes.self_of_nhds
  let b (n : ℕ) := (n : ℝ) + 1
  have hb n : 0 < b n := by unfold b; positivity
  have hb' : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let g (n : ℕ) : (C_c(X, ℝ)) :=
    ⟨⟨_, by fun_prop⟩, cutoff_compact t.vanishes hc (hb n) hg⟩
  have e n x : g n x = (h x - C * 2 * buffer (b n) x)⁺ := rfl
  have hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 y) := by
    have low : Tendsto (fun n => y - C * 2 * (4 * potential M.t (b n))) atTop (𝓝 y) := by
      simpa using (((tendsto_potential M.pos).comp hb').const_mul 4 |>.const_mul (C * 2)).const_sub y
    have h n := cutoff_bounds hμ t nh (by positivity) (hb n) (e n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => (h n).1) (fun n => (h n).2)
  have enh : 0 ≤ᵐ[μ] fun x : X => h x := .of_forall fun x => nh x
  have eq : ∫⁻ x : X, ENNReal.ofReal (h x) ∂μ = ENNReal.ofReal y := by
    apply tendsto_nhds_unique (f := fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) (l := atTop)
    · apply lintegral_tendsto_of_tendsto_of_monotone (by fun_prop)
      · refine Eventually.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal ?_
        simp only [e, posPart_def]
        gcongr
        apply buffer_antitone
        dsimp [b]
        gcongr
      · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        filter_upwards [hb'.eventually (eventually_ge_atTop ‖(x : Plane)‖)] with n hn
        simp [e, buffer_zero hn, posPart_eq_self.mpr (nh x)]
    · apply (ENNReal.tendsto_ofReal hl).congr
      intro n
      exact ofReal_integral_eq_lintegral_ofReal (g n).integrable
        (Eventually.of_forall fun _ => posPart_nonneg _)
  refine ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal enh).mpr (eq ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae enh (by fun_prop), eq,
    ENNReal.toReal_ofReal (t.nonneg nh)]

private theorem recover_map (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable h (μ.map Subtype.val) ∧ ∫ P, h P ∂(μ.map Subtype.val) = y := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  exact recover hμ t nh

private theorem identify (hμ : M.Fits μ) : μ.map Subtype.val = bose M.t := by
  apply unique M.pos
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    rw [show Subtype.val ⁻¹' {0} = (∅ : Set X) from Set.eq_empty_iff_forall_notMem.mpr
          (fun x => (show (x : Plane) ≠ 0 from x.prop)), measure_empty]
  · intro v a ha
    have hh := IsSum.hinge (p := ⟨v, -a⟩) (neg_neg_of_pos ha)
    simp only [sub_eq_add_neg]
    exact recover_map hμ (M.of_sum hh) hh.nonneg

private theorem result (M : Market) : M.r = ∫ P, M.f P ∂(bose M.t) := by
  obtain ⟨μ, _, hμ⟩ := M.represent
  obtain ⟨p, hp, h⟩ := exists_sum (f := fun P => ‖M.f P‖)
    (M.hz.mono fun _ h => norm_eq_zero.mpr h) (linear_growth M.f M.hz.self_of_nhds)
  have nh : 0 ≤ M.f + p :=
    neg_le_iff_add_nonneg'.mp fun P => (neg_le_abs _).trans (h P)
  have eq := (recover_map hμ (M.target.add (M.of_sum hp)) nh).2
  simp only [identify hμ, PL.add_apply, integral_add (M.f.integrable_bose M.hz _) (hp.integrable _)]
    at eq
  exact add_right_cancel eq.symm

end Market

end BoseMeasure


theorem eq_integral_bose {t : ℝ} (ht : 0 < t)
    (f : PL) (hz : ∀ᶠ P in 𝓝 0, f P = 0) (r : ℝ)
    (h : ∀ s s' : List Pair, (∀ p ∈ s, p.b < 0) → (∀ p ∈ s', p.b < 0) →
      (f + hinges s ≤ hinges s' →
        r + (∫ P, hinges s P ∂(bose t)) ≤ ∫ P, hinges s' P ∂(bose t)) ∧
      (hinges s' ≤ f + hinges s →
        (∫ P, hinges s' P ∂(bose t)) ≤ r + ∫ P, hinges s P ∂(bose t))) :
    r = ∫ P, f P ∂(bose t) := by
  refine BoseMeasure.Market.result ⟨t, ht, f, hz, r, ?_⟩
  intro p q hp hq
  obtain ⟨s, hs, rfl⟩ := hp.exists_list
  obtain ⟨s', hs', rfl⟩ := hq.exists_list
  exact h s s' hs hs'

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

namespace Mask.Applied

variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)

include h

lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped

lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)

end Mask.Applied

namespace Bose

variable {α : Type} [Finite α] (T : Bose R L X)

lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read

lemma read_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (T.masks M z).Read (Signal.rename Sum.inl (z i)) (M i).profile :=
  (T.applied_masks M z i).read

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Face ===
section





noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

section Series

variable {B K : Type} [CommSemiring K]


structure OnFace (h : ℝ) (x y : K) : Prop where
  nonneg : x ≠ 0 → 0 ≤ h
  eqn : y = if h = 0 then x else 0

namespace OnFace

variable {h k : ℝ} {x y u v : K}

lemma add (hx : OnFace h x y) (hu : OnFace h u v) : OnFace h (x + u) (y + v) := by
  constructor
  · intro hs
    by_cases hx' : x = 0
    · exact hu.nonneg (by simpa [hx'] using hs)
    · exact hx.nonneg hx'
  · rw [hx.eqn, hu.eqn]
    split <;> simp

lemma sum {ι : Type} {s : Finset ι} {x y : ι → K}
    (hx : ∀ i ∈ s, OnFace h (x i) (y i)) : OnFace h (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  constructor
  · intro hs
    obtain ⟨i, hi, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (hx i hi).nonneg hx'
  · rw [Finset.sum_congr rfl (fun i hi => (hx i hi).eqn)]
    split <;> simp

lemma mul (hx : OnFace h x y) (hu : OnFace k u v) :
    OnFace (h + k) (x * u) (y * v) := by
  rw [hx.eqn, hu.eqn]
  by_cases hx' : x = 0
  · constructor <;> simp [hx']
  by_cases hu' : u = 0
  · constructor <;> simp [hu']
  constructor
  · exact fun _ => add_nonneg (hx.nonneg hx') (hu.nonneg hu')
  · simp only [add_eq_zero_iff_of_nonneg (hx.nonneg hx') (hu.nonneg hu')]
    by_cases hh : h = 0 <;> by_cases hk : k = 0 <;> simp [hh, hk]

lemma weight_zero (hx : OnFace h x y) (hy : y ≠ 0) : h = 0 := by
  by_contra h
  exact hy (hx.eqn.trans (ite_eq_right h))

end OnFace

open MvPowerSeries


def IsFace (w : B → ℝ) (c : ℝ) (F G : MvPowerSeries B K) : Prop :=
  ∀ d, OnFace (Finsupp.weight w d - c) (coeff d F) (coeff d G)

namespace IsFace

variable {w : B → ℝ} {c r : ℝ} {F G H U : MvPowerSeries B K}

lemma homogeneous (h : ∀ d, coeff d F ≠ 0 → Finsupp.weight w d = c) :
    IsFace w c F F := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · constructor <;> simp [h d hd]

lemma zero_lower (h : IsFace w c F G) (hr : r < c) : IsFace w r F 0 := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · have hs : 0 < Finsupp.weight w d - r :=
      sub_pos.mpr (hr.trans_le (sub_nonneg.mp ((h d).nonneg hd)))
    exact ⟨fun _ => hs.le, by simp [hs.ne']⟩

lemma const (w : B → ℝ) (x : K) : IsFace w 0 (C x) (C x) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_C] at hd
  split at hd
  · subst d
    rw [map_zero]
  · exact (hd rfl).elim

lemma one (w : B → ℝ) : IsFace (K := K) w 0 1 1 := by
  simpa using const w (1 : K)

lemma var (w : B → ℝ) (i : B) : IsFace (K := K) w (w i) (X i) (X i) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_X] at hd
  split at hd
  · subst d
    rw [Finsupp.weight_single, one_smul]
  · exact (hd rfl).elim

lemma add (h : IsFace w c F G) (h' : IsFace w c H U) : IsFace w c (F + H) (G + U) := by
  intro d
  rw [map_add, map_add]
  exact (h d).add (h' d)

lemma sum {ι : Type} {s : Finset ι} {F G : ι → MvPowerSeries B K}
    (h : ∀ i ∈ s, IsFace w c (F i) (G i)) : IsFace w c (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  intro d
  rw [map_sum, map_sum]
  exact OnFace.sum fun i hi => h i hi d

lemma mul (h : IsFace w c F G) (h' : IsFace w r H U) : IsFace w (c + r) (F * H) (G * U) := by
  classical
  intro d
  rw [coeff_mul, coeff_mul]
  refine OnFace.sum fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add, add_sub_add_comm]
  exact (h _).mul (h' _)

lemma pow (h : IsFace w c F G) (n : ℕ) : IsFace w (n • c) (F ^ n) (G ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero]; exact one _
  | succ _ ih => rw [succ_nsmul, pow_succ, pow_succ]; exact ih.mul h

lemma rename_zero {A : Type} [Finite A] {f : A → B} (hf : ∀ x, w (f x) = 0)
    (F : MvPowerSeries A K) : IsFace w 0 (rename f F) (rename f F) := by
  apply homogeneous
  intro d hd
  rw [coeff_rename] at hd
  obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Set.Finite.mem_toFinset] at he
  change e.mapDomain f = d at he
  rw [← he, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [hf]

end IsFace

end Series



open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)


lemma face_lin [Fintype Y] (l : L) (a : Y → R) {w : X → ℝ} {f : Y → X}
    {c : ℝ} (hf : ∀ y, w (f y) = c) :
    IsFace w c
      (series P l (Signal.lin a (fun y => Signal.var (f y))))
      (series P l (Signal.lin a (fun y => Signal.var (f y)))) := by
  rw [Signal.lin, map_sum]
  refine IsFace.sum fun y _ => ?_
  rw [Algebra.smul_def, map_mul, series_var]
  change IsFace w c (series P l (Signal.C (fun _ => a y)) * _) (series P l (Signal.C _) * _)
  rw [series_C, ← hf y, ← zero_add (w (f y))]
  exact (IsFace.const _ _).mul (IsFace.var _ _)

lemma face_rename [Finite Y] (l : L) {w : X → ℝ} {f : Y → X}
    (hf : ∀ y, w (f y) = 0) (z : Signal R L Y) :
    IsFace w 0 (series P l (Signal.rename f z)) (series P l (Signal.rename f z)) := by
  rw [series_rename]
  exact .rename_zero hf _

section
variable (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
  (z : T.I → Signal R L X) {u v : BoseWeight K L X}
  (hz : ∀ l i, IsFace w (c i) (series P l (T.tap i)) (series P l (z i)))
  (hu : ∀ l, IsFace w 0 (u l) (v l))

include hz hu


lemma entry_face (l : L) (d : Deg X T.I) :
    OnFace (Finsupp.weight w d.1 - Finsupp.weight c d.2)
      (T.entry P u l d) (({ T with tap := z } : Bose R L X).entry P v l d) := by
  let U := { T with tap := z }
  have hp (e : T.I →₀ ℕ) : IsFace w (Finsupp.weight c e)
      (series P l (T.powers e)) (series P l (U.powers e)) := by
    induction e using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, powers_zero, powers_zero, map_one]
      exact .one _
    | add _ _ ie ie' =>
      rw [map_add, powers_add, powers_add, map_mul, map_mul]
      exact ie.mul ie'
    | single i n =>
      rw [Finsupp.weight_single, powers_single, powers_single, map_pow, map_pow]
      exact (hz l i).pow n
  rw [← zero_add (Finsupp.weight c d.2)]
  exact (hu l).mul (hp _) _


lemma press_face [Graded.Law] [Finite L] [Finite X] :
    ({ T with tap := z } : Bose R L X).press P t v ≤ T.press P t u := by
  let h : Deg X T.I →+ ℝ := (Finsupp.weight w).coprod (-Finsupp.weight c)
  let a := T.table P t u
  let b := ({ T with tap := z } : Bose R L X).table P t v
  have hf l d : OnFace (h d) (a.coeff l d) (b.coeff l d) :=
    entry_face P T w c z hz hu l d
  have hb : b = { a with coeff := fun l d => if h d = 0 then a.coeff l d else 0 } :=
    Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => (hf l d).eqn)
  rw [← table_pressure, ← table_pressure]
  change b.pressure P.price ≤ _
  rw [hb]
  exact (Graded.Law.press P.price).face a h fun l d => (hf l d).nonneg

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Gates ===
section




section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

-- To reduce tap-index type projections

variable {R K L X : Type} [CommRing R] [Field K]
  (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)




private def payload (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * series P l (T.powers d.2)

private lemma entry_eq (l : L) (d : Deg X T.I) :
    T.entry P w l d = MvPowerSeries.coeff d.1 (T.payload P w l d) := rfl

section
variable (a : Pair) (z : Signal R L X)

private lemma payload_addTap (l : L) (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).payload P w l d =
      T.payload P w l (splitTap d).1 * series P l z ^ (splitTap d).2 := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  simp only [AddEquiv.apply_symm_apply, payload]
  rw [splitTap_symm]
  simp only [powers_addTap, map_mul, map_pow, mul_assoc]

lemma score_split (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).score t d = T.score t (splitTap d).1 + (splitTap d).2 * a.b / t := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  rw [score_addTap, AddEquiv.apply_symm_apply]

lemma seat_addTap [Finite X] {s : Plane} {d e : Deg X (T.I ⊕ Unit)} :
    (T.addTap a z).seat.rel s d e ↔
      T.seat.rel s (splitTap d).1 (splitTap e).1 ∧
        (s = a.site → (splitTap d).2 = (splitTap e).2) := by
  rw [seat_rel, seat_rel]
  constructor
  · exact fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro h
    refine ⟨h.1.1, ?_⟩
    rintro (i | _)
    · exact h.1.2 i
    · exact h.2

end

variable [Graded.Law] [Finite L] [Finite X]



lemma press_addTap_C (a : Pair) {z : L → R} (hz : T.label.center.Has a.site z)
    (ha : a.b = 0 ∨ z = 0) :
    (T.addTap a (Signal.C z)).press P t w ≤ T.press P t w := by
  refine press_le_pull P t _ _ w w (fun e => (splitTap e).1)
    (fun l e => z l ^ (splitTap e).2) le_rfl ?_ ?_ ?_ ?_
  · intro s _ _ h
    exact ((T.seat_addTap _ _).mp h).1
  · apply View.Has.pure (s := a.site)
    intro x y h
    exact congrArg₂ (fun (r : R) (n : ℕ) => r ^ n)
      (hz h.1) (((T.seat_addTap _ _).mp h.2).2 rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_C, ← map_pow, MvPowerSeries.coeff_mul_C,
      entry_eq, map_pow P.map]
    rfl
  · intro l e h
    rw [score_split]
    rcases ha with ha | rfl
    · simp [ha]
    · by_cases hn : (splitTap e).2 = 0
      · rw [hn]; simp
      · rw [Pi.zero_apply, zero_pow hn, map_zero, mul_zero] at h
        exact (h rfl).elim



omit [Graded.Law] [Finite L] [Finite X] in
lemma score_row_single (x : X) (n : ℕ) :
    T.score t (Finsupp.single x n, 0) = -(n * (T.row x).b / t) := by
  simp [score, neg_div]

lemma press_addTap_row (x : X) :
    (T.addTap (T.row x) (Signal.var x)).press P t w ≤ T.press P t w := by
  classical
  -- Request the row degree less the tapped power; if negative, output zero.
  refine press_le_pull P t _ _ w w
    (fun e => (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2))
    (fun _ e => if (splitTap e).2 ≤ e.1 x then 1 else 0) le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    obtain ⟨⟨hr, ht⟩, hp⟩ := (T.seat_addTap _ _).mp h
    refine ⟨?_, ht⟩
    intro y hy
    have he : d.1 y = e.1 y := hr y hy
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, he]
    split
    · subst y
      rw [hp hy]
    · rfl
  · apply View.Has.pure (s := (T.row x).site)
    intro d e h
    exact congrArg₂ (fun n m : ℕ => if n ≤ m then 1 else (0 : R))
      (((T.seat_addTap _ _).mp h.2).2 rfl) (h.2.1 x rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_var, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_mul_monomial]
    simp only [Finsupp.single_le_iff]
    split
    · rw [map_one]
      rfl
    · rw [map_zero, mul_zero]
  · intro l e h
    split at h
    next hn =>
      have he : (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2) +
          ((Finsupp.single x (splitTap e).2, 0) : Deg X T.I) = (splitTap e).1 :=
        Prod.ext (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)) (add_zero _)
      rw [score_split, ← congrArg (T.score t) he, map_add, score_row_single,
        neg_add_cancel_right]
    · rw [map_zero, mul_zero] at h
      exact (h rfl).elim



variable (x y : Signal R L X)

lemma press_addTap_mul (s : Plane) (a b : ℝ) :
    (T.addTap ⟨s, a + b⟩ (x * y)).press P t w ≤
      ((T.addTap ⟨s, a⟩ x).addTap ⟨s, b⟩ y).press P t w := by
  refine press_le_copy P t _ _ w w
    (fun e => splitTap.symm (splitTap.symm ((splitTap e).1, (splitTap e).2), (splitTap e).2))
    le_rfl ?_ ?_ ?_
  · intro r d e h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hn⟩, hn⟩
  · intro l e
    simp only [entry_eq, payload_addTap, map_mul, AddEquiv.apply_symm_apply, mul_pow, mul_assoc]
    rfl
  · intro l e _
    rw [score_split, score_addTap, score_addTap]
    simp only [mul_add, add_div, add_assoc, le_refl]



lemma press_addTap_add (a : Pair) :
    (T.addTap a (x + y)).press P t w ≤ ((T.addTap a x).addTap a y).press P t w := by
  -- Branch on the exponent chosen for x, using a binomial multiplier.
  have hk {n j : ℕ} {c : K} (h : c * P.map (n.choose j) ≠ 0) : j ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hj
    exact h (by simp [Nat.choose_eq_zero_of_lt hj])
  refine press_le_branch P t _ _ w w
    (fun e j => splitTap.symm (splitTap.symm ((splitTap e).1, j), (splitTap e).2 - j))
    (fun d => (splitTap (splitTap d).1).2)
    (fun _ e j => (splitTap e).2.choose j)
    le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro e j
    simp only [AddEquiv.apply_symm_apply]
  · intro s p q h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h.2
    have hx := ((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.1).1).2
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hx⟩, fun e => congrArg₂ _ (hn e) (hx e)⟩
  · apply View.Has.pure (s := a.site)
    intro p q h
    exact congrArg₂ (fun n j : ℕ => (n.choose j : R))
      (((T.seat_addTap _ _).mp h.2.2).2 rfl)
      (((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.2.1).1).2 rfl)
  · intro l e
    exact (Finset.finite_toSet _).subset fun _ h => hk h
  · intro l e
    rw [finsum_eq_sum_of_support_subset _ (fun _ h => hk h)]
    rw [entry_eq, payload_addTap, map_add, add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [entry_eq, payload_addTap, AddEquiv.apply_symm_apply, map_natCast, ← mul_assoc]
    rw [← map_natCast (MvPowerSeries.C (σ := X) (R := K)), MvPowerSeries.coeff_mul_C]
    rfl
  · intro l e j h
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk h))
    rw [score_split, score_addTap, score_addTap, Nat.cast_sub hj, add_assoc, ← add_div,
      ← add_mul, add_sub_cancel]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API ===
section





open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace FlexPrice

theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he

theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one

end FlexPrice

namespace Price

open View

variable (p : Price W v)



section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}

theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h

theorem cost_le_of_res (p : Price W (trivAV K)) {T : X → K} {U : Y → K}
    (h : V.Res T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires (fun _ _ => trivAV_le_one _) h

theorem cost_mono {V' : View S X} (h : V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)

theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)

theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)

theorem cost_le_equiv (e : X ≃ Y) (h : V'.comap e ≤ V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_equiv _ e h hT)

theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])

theorem cost_comap_equiv (V : View S Y) (e : X ≃ Y) (T : Y → K) :
    p.cost (V.comap e) (T ∘ e) = p.cost V T :=
  p.cost_equiv e rfl (fun _ => rfl)

theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)

end



section
variable [Finite X] [Finite Y]

theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))

theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]

theorem cost_map {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = p.val (V.layout.map q) (V.expand T) :=
  p.cost_realize _ V.encode (by rw [Layout.view_map, comap_map, comap_encode]) T

theorem cost_map_eq_bot {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = ⊥ ↔ V.expand T = 0 := by
  rw [cost_map, p.val_eq_bot]

end



theorem cost_mul [Finite X] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {m : X → R} (hm : V.Pure m) :
    p.cost V (fun x => T x * m x) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_mul T hm)

theorem cost_append [Finite X] [Finite Y] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    p.cost (V.prod L.view) (fun a => T a.1 * k a) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_append T hk)

theorem cost_kernel_image [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : V'.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    p.cost (V'.prod L.view) U ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_kernel_image hf hk h)

theorem cost_kernel [Finite X] [Fintype Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (V'.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    p.cost (V.prod L.view) U ≤ p.cost (V.prod V') T :=
  p.cost_le_of_ires hR (ires_kernel hk h)



section
variable [Finite X] {V : View S X}

theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot

theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)

@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero

theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T := by
  rw [cost, expand_smul, p.val_smul]
  rfl

theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T := by
  rw [← h.expand_encode T x]
  exact p.entry_le_val ..

theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x)) := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_atom s T x hx

theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _

theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) :
    0 ≤ p.cost V T :=
  p.val_nonneg V.layout h

end



theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := View.ext fun _ _ _ => by simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl

theorem cost_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) (T : ∀ i, A i → K) :
    p.cost (View.pi V) (tpi T) = ∑ i, p.cost (V i) (T i) := by
  have h : (Layout.pi fun i => (V i).layout).view.comap
      (fun x i => (V i).encode (x i)) = View.pi V := View.ext fun _ _ _ => by simp
  rw [cost_realize _ _ _ h, push_tpi, p.val_tpi]
  rfl

theorem cost_tpow [Finite X] (V : View S X) (T : X → K) (n : ℕ) :
    p.cost (V.pow n) (tpow T n) = n • p.cost V T := by
  simp [View.pow, tpow, cost_tpi]

theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1

theorem cost_pi_one {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) :
    p.cost (View.pi V) 1 = ∑ i, p.cost (V i) 1 := by
  rw [← p.cost_tpi]
  congr
  ext; simp

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.DirectSum ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Pointwise

variable {K S J X Y : Type} [Field K]

namespace TensorClass

instance : LE (TensorClass K S) where
  le := Quotient.lift₂ (fun a b : Obj K S => b.Res a)
    (fun _ _ _ _ h g => propext ⟨fun f => g.2.trans (f.trans h.1),fun f => g.1.trans (f.trans h.2)⟩)

lemma tensorClass_le {x y : Obj K S} : tensorClass x ≤ tensorClass y ↔ y.Res x := Iff.rfl

instance : PartialOrder (TensorClass K S) where
  le_refl x := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    exact tensorClass_le.mpr (.refl _)
  le_trans x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    simp only [tensorClass_le]
    exact fun f g => g.trans f
  le_antisymm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact fun f g => tensorClass_eq.mpr ⟨tensorClass_le.mp g,tensorClass_le.mp f⟩

scoped instance : Zero (TensorClass K S) := ⟨tensorClass 0⟩
scoped instance : One (TensorClass K S) := ⟨tensorClass 1⟩
scoped instance : Mul (TensorClass K S) where
  mul := Quotient.lift₂ (fun a b : Obj K S => tensorClass (a*b))
    (fun _ _ _ _ f g => tensorClass_eq.mpr ⟨f.1.mul g.1,f.2.mul g.2⟩)

lemma tensorClass_zero : tensorClass 0 = (0 : TensorClass K S) := rfl
lemma tensorClass_one : tensorClass 1 = (1 : TensorClass K S) := rfl
lemma tensorClass_mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y := rfl

scoped instance : CommMonoidWithZero (TensorClass K S) where
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    exact congrArg tensorClass (mul_assoc x y z)
  mul_comm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact congrArg tensorClass (mul_comm x y)
  one_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (one_mul x)
  mul_one x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_one x)
  zero_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (zero_mul x)
  mul_zero x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_zero x)

def mapTensorClass : Obj K S →*₀ TensorClass K S where
  toFun := tensorClass
  map_zero' := tensorClass_zero
  map_one' := tensorClass_one
  map_mul' := tensorClass_mul

lemma tensorClass_pow (x : Obj K S) (n : ℕ) : tensorClass (x^n) = tensorClass x ^ n :=
  map_pow mapTensorClass x n

lemma tensorClass_eq_zero {x : Obj K S} : tensorClass x = 0 ↔ x = 0 :=
  ⟨fun e => by
    by_contra hx
    exact ((tensorClass_eq.mp (show tensorClass x = tensorClass 0 from e)).2.ne hx) rfl, fun e => e ▸ rfl⟩

lemma nonneg (x : TensorClass K S) : 0 ≤ x := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  exact tensorClass_le.mpr (.zero _)


def down [Finite Y] (M : Layout S Y) (x : TensorClass K S) : Set (Y → K) :=
  {u | tensorClass (Raw.of M u).obj ≤ x}

lemma le_iff_down {x y : TensorClass K S} :
    x ≤ y ↔ ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M x ⊆ down M y := by
  constructor
  · intro h _ _ M u hu
    exact le_trans (show tensorClass (Raw.of M u).obj ≤ x from hu) h
  · intro h
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact h r.lay (show r.val ∈ down r.lay (tensorClass r.obj) from le_refl (tensorClass r.obj))

lemma ext_down {x y : TensorClass K S} (h : ∀ {Y : Type} [Finite Y] (M : Layout S Y),
    down M x = down M y) : x = y :=
  le_antisymm (le_iff_down.mpr fun M => (h M).subset) (le_iff_down.mpr fun M => (h M).symm.subset)

lemma down_zero [Finite Y] (M : Layout S Y) : down M 0 = (0 : Set (Y → K)) := by
  ext u
  change tensorClass (Raw.of M u).obj ≤ 0 ↔ u = 0
  have z (x : TensorClass K S) : x ≤ 0 ↔ x = 0 := ⟨fun h => le_antisymm h (nonneg _),le_of_eq⟩
  rw [z,tensorClass_eq_zero,Raw.obj_zero]

variable [Finite S] [Nonempty S]

lemma down_reads [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) [Finite Y] (M : Layout S Y) :
    down M (tensorClass (Raw.of L (∑ j, t j)).obj) =
      ∑ j, down M (tensorClass (Raw.of L (t j)).obj) := by
  ext u
  rw [Set.mem_fintype_sum]
  simp only [down, Set.mem_ofPred_eq, tensorClass_le, Obj.res_obj, exists_prop]
  exact reads_res t h _

lemma exists_add (x y : TensorClass K S) :
    ∃ z, ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M z = down M x + down M y := by
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep (cond · x y)
  exact ⟨tensorClass (Raw.of L (∑ j, t j)).obj, fun M => by
    rw [down_reads L t h M,Fintype.sum_bool,ht,ht]; rfl⟩

scoped instance : Add (TensorClass K S) := ⟨fun x y => (exists_add x y).choose⟩

lemma down_add [Finite Y] (M : Layout S Y) (x y : TensorClass K S) :
    down M (x+y) = down M x + down M y := (exists_add x y).choose_spec _

scoped instance : AddCommMonoid (TensorClass K S) where
  add_assoc _ _ _ := ext_down fun _ => by simp [down_add, add_assoc]
  add_comm _ _ := ext_down fun _ => by simp [down_add, add_comm]
  add_zero _ := ext_down fun _ => by simp [down_add, down_zero]
  zero_add _ := ext_down fun _ => by simp [down_add, down_zero]
  nsmul := nsmulRec

scoped instance : IsOrderedAddMonoid (TensorClass K S) where
  add_le_add_left x y h z := le_iff_down.mpr fun M => by
    rw [down_add,down_add]
    exact Set.add_subset_add (le_iff_down.mp h M) Set.Subset.rfl

lemma down_sum [Finite Y] (M : Layout S Y) [Fintype J] (f : J → TensorClass K S) :
    down M (∑ j, f j) = ∑ j, down M (f j) :=
  map_sum (⟨⟨down M,down_zero M⟩,down_add M⟩ : TensorClass K S →+ _) ..

lemma direct [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj :=
  ext_down fun _ => by rw [down_sum, down_reads L t h]

private lemma distribute (x : TensorClass K S) [Fintype J] (f : J → TensorClass K S) :
    x * (∑ j, f j) = ∑ j, x * f j := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep f
  simp only [← ht, ← tensorClass_mul]
  rw [← direct L t h,← tensorClass_mul]
  change tensorClass (Raw.of (r.lay.prod L) (tmul r.val (∑ j, t j))).obj =
    ∑ j, tensorClass (Raw.of (r.lay.prod L) (tmul r.val (t j))).obj
  rw [show tmul r.val (∑ j, t j) = ∑ j, tmul r.val (t j) by funext; simp [Finset.mul_sum]]
  apply direct
  intro s i j x y hx hy e
  exact h s i j x.2 y.2 (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) e.2

lemma distrib (x y z : TensorClass K S) :
    x * (y+z) = x*y + x*z := by
  simpa using distribute x (cond · y z)

scoped instance : CommSemiring (TensorClass K S) where
  left_distrib := distrib
  right_distrib x y z := by rw [mul_comm, distrib, mul_comm z x, mul_comm z y]

end TensorClass

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittInterpolation ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e n : ℕ} [Fact q.Prime]



variable {R S F : Type} [CommRing R] [CommRing S] [Field F]


def sel (n : ℕ) (x : (TruncatedWittVector q e) R) : R :=
  ∏ i, (1 - x.coeff i ^ (q ^ n - 1))

theorem map_sel (f : R →+* S) (n : ℕ) (x : (TruncatedWittVector q e) R) :
    f (sel n x) = sel n (map f x) := by
  simp [sel]

theorem sel_sub_enc (hn : n ≠ 0) (g : Grid q e n F)
    (x y : Fin n → (ZMod (q ^ e))) :
    sel n (g.enc x - g.enc y) = if x = y then 1 else 0 := by
  have hq : q ^ n - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (Fact.out : q.Prime).one_lt hn)
  split
  · rename_i h
    simp [h, sel, hq]
  rename_i h
  rw [← map_sub]
  have : g.enc (x - y) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (fun e => h (g.injective e))
  rw [ne_eq, TruncatedWittVector.ext_iff, not_forall] at this
  obtain ⟨i, hi⟩ := this
  rw [TruncatedWittVector.coeff_zero] at hi
  have h0 : 0 ∈ g.grid := by simpa using g.inside 0 i
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h1 := g.unit_pow (g.inside (x - y) i) h0 hi
  rw [sub_zero] at h1
  exact sub_eq_zero.mpr h1.symm

variable {A I : Type}


private def coords (x : A → (TruncatedWittVector q e) F) (i : A × Fin e) : F :=
  (x i.1).coeff i.2

open MvPolynomial hiding map

section Degree

variable [Fintype A] [Fintype I]

omit [Fact q.Prime] [Fintype A] in
private theorem degree_sel (f : I → (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R)) :
    totalDegree (∏ i, sel n (f i)) ≤ q ^ n * ∑ i, ∑ j, totalDegree ((f i).coeff j) := by
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold sel
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (totalDegree_sub ..).trans (max_le (by simp) ?_)
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

variable (q e F) in

private theorem degree_bound (L : I → A → ℤ) :
    ∃ d : ℕ, ∀ n (a b : I → (TruncatedWittVector q e) F),
      ∃ p : (MvPolynomial (A × Fin e)) F, p.totalDegree ≤ q ^ n * d ∧
        ∀ y, eval (coords y) p =
          ∏ i, sel n (a i * (∑ j, L i j • y j) - b i) := by
  let B := (I → (TruncatedWittVector q e) F) × (I → (TruncatedWittVector q e) F)
  let R := B → F
  let const (f : B → (TruncatedWittVector q e) F) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) :=
    .mk q fun j => C (fun u => (f u).coeff j)
  let Y (i : A) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) := .mk q fun j => X (i, j)
  let v (i : I) : (TruncatedWittVector q e) ((MvPolynomial (A × Fin e)) R) :=
    const (fun u => u.1 i) * (∑ j, L i j • Y j) - const (fun u => u.2 i)
  refine ⟨∑ i, ∑ j, totalDegree ((v i).coeff j), fun n a b => ?_⟩
  let p := ∏ i, sel n (v i)
  let specialize := Pi.evalRingHom (fun _ : B => F) (a, b)
  refine ⟨MvPolynomial.map specialize p, ?_, ?_⟩
  · refine le_trans ?_ (degree_sel v)
    unfold totalDegree
    exact Finset.sup_mono (support_map_subset ..)
  intro y
  let ev := (eval (coords y)).comp (MvPolynomial.map specialize)
  have econst (f : B → (TruncatedWittVector q e) F) : map ev (const f) = f (a, b) := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (C _)) = _
    rw [map_C, eval_C]
    rfl
  have eY (i : A) : map ev (Y i) = y i := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (X _)) = _
    rw [map_X, eval_X]
    rfl
  change ev (∏ i, sel n (v i)) = _
  simp only [map_prod, map_sel, v, map_sub, map_mul, econst, map_sum, map_zsmul, eY]

end Degree



def Grid.vec (g : Grid q e n F) (y : Fin n → A → (ZMod (q ^ e))) (j : A) : (TruncatedWittVector q e) F :=
  g.enc (fun i => y i j)

private def nodes (g : Grid q e n F) :
    (Fin n → A → (ZMod (q ^ e))) ≃ (A × Fin e → g.grid) :=
  Equiv.ofBijective (fun y ij => ⟨coords (g.vec y) ij, g.inside ..⟩)
    ⟨by
      intro x y h
      funext i j
      have : g.vec x j = g.vec y j := by
        ext k
        exact congrArg Subtype.val (congrFun h (j, k))
      exact congrFun (g.injective this) i,
    by
      intro z
      let v (i : A) : (TruncatedWittVector q e) F := .mk q (fun j => (z (i, j)).val)
      choose x hx using fun i => g.covers (v i) (fun j => (z (i, j)).property)
      refine ⟨fun i j => x j i, ?_⟩
      funext ⟨i, j⟩
      apply Subtype.ext
      change (g.enc (x i)).coeff j = _
      rw [hx]
      rfl⟩

open OAI.NumberTheory.Transcendence.Grid

variable [Fintype A] [DecidableEq A]

private theorem interpolation_kernel (g : Grid q e n F) (z : A → (TruncatedWittVector q e) F) :
    ∃ k : (Fin n → A → (ZMod (q ^ e))) → F, ∀ p : (MvPolynomial (A × Fin e)) F, p.totalDegree < q ^ n →
      ∑ y, k y * eval (coords (g.vec y)) p = eval (coords z) p := by
  let node (_ : A × Fin e) (i : g.grid) := i.val
  refine ⟨(fun y => eval (coords z) (mvL node (nodes g y))), ?_⟩
  intro p hp
  have hdeg (b) : degreeOf b p < Fintype.card g.grid := by
    rw [Fintype.card_coe, g.card]
    exact (degreeOf_le_totalDegree ..).trans_lt hp
  refine Eq.trans ?_ (eval_mvL_interp (z := node) (fun _ => Subtype.val_injective) hdeg _)
  apply Fintype.sum_equiv (nodes g)
  intro y
  exact mul_comm ..

variable (q e F) in

theorem interpolation [Fintype I] (L : I → A → ℤ) :
    ∃ c : ℕ, ∀ n (g : Grid q e (n + c) F) (z : A → (TruncatedWittVector q e) F),
      ∃ k : (Fin (n + c) → A → (ZMod (q ^ e))) → F, ∀ (a b : I → (TruncatedWittVector q e) F),
        (∑ y, k y * ∏ i, sel n (a i * (∑ j, L i j • g.vec y j) - b i)) =
          ∏ i, sel n (a i * (∑ j, L i j • z j) - b i) := by
  have hq : q.Prime := Fact.out
  obtain ⟨d, hd⟩ := degree_bound q e F L
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt d hq.one_lt
  refine ⟨c, fun n g z => ?_⟩
  obtain ⟨k, hk⟩ := interpolation_kernel g z
  refine ⟨k, fun a b => ?_⟩
  obtain ⟨p, hdeg, hp⟩ := hd n a b
  simp_rw [← hp]
  apply hk
  rw [pow_add]
  exact hdeg.trans_lt (Nat.mul_lt_mul_of_pos_left hc (pow_pos hq.pos _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels ===
section


noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

section

variable [Finite I] [Finite J] [Finite X] [Finite Y]

namespace Raw
variable (K)


lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1 : K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : K) else 0)

lemma label_inj (f : I → S) (e : X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k : shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf

lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e

lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared, wire, eq_comm]

lemma edge_symm (a b : S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire, eq_comm]

end Raw
end

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

namespace Price

variable [Finite I] [Finite J] [Finite X] (p : Price K S)

lemma width_mono {f : I → S} {g : J → S} (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g :=
  p.res (Raw.label_drop _ h)

lemma d_width (g : I → S) (i j : I) : p.d (g i) (g j) ≤ p.width g := by
  rw [d,Raw.edge_label]
  refine p.width_mono ?_
  rintro _ ⟨b,rfl⟩
  dsimp only
  split <;> exact Set.mem_range_self _

lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]


lemma label [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g * bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1 : ℕ) * p.width g := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]

lemma edge [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl

end Price




lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g : I → S) (r : Raw K S) (hr : r.lay.supp ⊆ Set.range g)
    (L : Layout S X) (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (Raw.of L (u j)).obj) :
    (r.obj * (Raw.label K g J).obj).Res (Raw.of L (∑ j, u j)).obj := by
  let s := (Set.finite_range g).toFinset
  have e : (s : Set S) = Set.range g := Set.Finite.coe_toFinset _
  have sub : Set.range (fun i : s => (i : S)) ⊆ Set.range g := by
    rintro _ ⟨i,rfl⟩
    rw [← e]
    exact i.2
  refine ((Obj.Res.refl _).mul (Raw.label_drop _ sub)).trans ?_
  rw [← Raw.prod_obj, Obj.res_obj, show ∑ j, u j = fun x => ∑ j, u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans (le_of_eq e.symm)) (hL.trans (le_of_eq e.symm))
    (fun j => Obj.res_obj.mp (hu j))

lemma Raw.format [Finite I] (g : I → S) (r : Raw K S) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) :
    (label K g r.X).obj.Res r.obj := by
  let := Fintype.ofFinite r.X
  let u (x y : r.X) := (if y = x then (1:K) else 0) * r.val x
  have h (x) : (Raw.one K S).obj.Res (Raw.of r.lay (u x)).obj :=
    Obj.Res.pure one_ne_zero ((Layout.pure_eq r.lay.local_id
      (r.lay.local_const _ x)).mul (r.lay.pure_const _))
  have e : ∑ x, u x = r.val := by ext; simp [u]
  have a := Raw.select g (Raw.one K S) (by
      rintro _ ⟨x,y,n⟩
      exact (n trivial).elim) r.lay hr u h
  rw [one_obj,one_mul,e] at a
  exact a

lemma Price.cost [Finite I] (p : Price K S) (r : Raw K S) (g : I → S)
    (hr : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,p.zero]; exact mul_nonneg (p.width_nonneg g) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  rw [← p.label]
  exact p.res (r.format g hr)



def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj

section Compare

variable [Finite S]

lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _

lemma coin_large (x : Obj K S) :
    ∀ᶠ n in atTop, ((coin K S)^n).Res x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact Eventually.of_forall (fun _ => by rw [z]; exact Obj.Res.zero _)
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨i⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bits r.X))]
    with n hn
  rw [coin,Raw.label_pow]
  refine Obj.Res.trans ?_ (r.format id (by simp))
  apply Raw.label_le_bits
  simpa [bits_fun,bits_two]

lemma coin_unit : Tropical.IsPowerUnit Menu.R (Menu.single (coin K S) coin_ne) := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun x : m => coin_large (x : Obj K S))).exists
  exact ⟨n,Dominated.tx (fun x hx => ⟨_,Set.pow_mem_pow (Set.mem_singleton _),hn ⟨x,hx⟩⟩)⟩

lemma AsymptoticOrder.of_prices (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := ⟨U,hu,hu'⟩) (n := ⟨V,hv,hv'⟩)
    (fun p => p.pay_le_pay.mpr (h p))

end Compare



lemma relay [Finite X] [Fintype I] [Finite Y] (t : X → K)
    (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) Y).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) Y
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

namespace Price
variable (p : Price K S)

lemma relay_cost [Finite X] [Fintype I] [Finite Y] [Nonempty Y]
    (t : X → K) (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    p (Raw.of M t).obj ≤ p (Raw.of L t).obj + (∑ i, p.d (a i) (b i)) * bits Y := by
  refine (p.res (relay t L M c a b hold hnew hsep)).trans ((p.mul_le _ _).trans ?_)
  gcongr
  exact (p.prod_le _ _).trans (by simp only [p.edge, Finset.sum_mul]; rfl)

lemma pure_cost (r : Raw K S) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm ((p.res (Obj.Res.pure one_ne_zero h)).trans p.one.le) (p.nonneg _)

lemma colocate (x : Obj K S') (a : S) :
    p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  apply p.pure_cost
  have h : (r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  exact h.pure

lemma width_star [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i) := by
  let r := Raw.label K g (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  have h (i : I) : r.lay.At (g i) (c i) := fun _ _ e => e i rfl
  refine (p.relay_cost r.val (r.lay.map (fun _ => a)) r.lay c g (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)).trans ?_
  change p (Obj.map (fun _ => a) r.obj) + _ ≤ _
  simp_rw [p.colocate, zero_add, bits_two, mul_one]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => p.d_symm _ _))

lemma move (r : Raw K S') (s : Finset S') (hs : r.lay.supp ⊆ s) (f g : S' → S) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,map_zero,map_zero,p.zero,zero_add]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..)) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  let c (i : s) (x : r.X) := (r.lay.coord i x).out
  have h (i : s) : r.lay.At i (c i) := (r.lay.at_coord i).then_apply _
  have k (y z : r.X) (e : ∀ i, c i y = c i z) : y = z := by
    refine r.lay.separate (fun i => ?_)
    by_cases hi : i ∈ r.lay.supp
    · rw [← r.lay.coord_eq_iff]
      simpa only [c,Layout.coord_out] using congrArg (r.lay.coord i) (e ⟨i,hs hi⟩)
    exact r.lay.rel_of_notMem hi y z
  rw [← Finset.sum_attach]
  exact p.relay_cost r.val (r.lay.map g) (r.lay.map f) c (fun i => f i) (fun i => g i)
    (fun i => (h i).map g) (fun i => (h i).map f) k

lemma empty_sites [IsEmpty S] (x : Obj K S) : p x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · rw [z,p.zero]
  obtain ⟨i,_⟩ := r.exists_ne z
  exact p.pure_cost r ((r.lay.pure_const (r.val i)).congr (fun _ =>
    congrArg r.val (r.lay.separate (by simp))))

lemma bound (D : S → S → ℝ) (x : Obj K S) :
    ∃ (M : ℝ) (s : Finset S), ∀ p : Price K S,
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ D a b) → p x ≤ M := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  · exact ⟨0, ∅, fun p _ => (p.empty_sites _).le⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ s, D i a) * bits r.X, insert a s, fun p h => ?_⟩
  have k := p.move r s (by simp [s]) id (fun _ => a)
  rw [Obj.map_id,p.colocate,zero_add] at k
  exact k.trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum (fun _ hi => h _ (Finset.mem_insert_of_mem hi) _ (by simp)))
    (bits_nonneg _))

lemma compact (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b} := by
  apply compact_of
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a =>
      isClosed_iInter (fun b => isClosed_le (continuous_d a b) continuous_const))
  · intro x
    obtain ⟨_,_,h⟩ := bound D x
    exact ⟨_,fun p hp => h p (fun a _ b _ => hp a b)⟩

lemma ultralimit {A : Type*} (D : S → S → ℝ) (f : A → Price K S) (l : Ultrafilter A)
    (h : ∀ a b, ∀ᶠ i in (l : Filter A), (f i).d a b ≤ D a b) :
    ∃ p, Tendsto f (l : Filter A) (𝓝 p) := by
  have lim (x) : ∃ v, Tendsto (fun i => f i x) (l : Filter A) (𝓝 v) := by
    obtain ⟨M,s,hM⟩ := bound D x
    have ev : ∀ᶠ i in (l : Filter A), ∀ a ∈ s, ∀ b ∈ s, (f i).d a b ≤ D a b :=
      (eventually_all_finset _).mpr (fun a _ =>
        (eventually_all_finset _).mpr (fun b _ => h a b))
    obtain ⟨v,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 M) (l.map (fun i => f i x))
      (le_principal_iff.mpr (ev.mono (fun i hi => ⟨(f i).nonneg _,hM _ hi⟩)))
    exact ⟨_,k⟩
  choose v hv using lim
  have t : Tendsto (fun i => (f i : Obj K S → ℝ)) (l : Filter A) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t (Eventually.of_forall (fun i => (f i).spec))⟩,
    tendsto_subtype_rng.mpr t⟩

end Price



section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]


lemma tx_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S)) (hl : Live V)
    (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L (∑ j, t j)).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ :=
    ((eventually_gt_atTop 0).and (eventually_bits_types J he)).exists
  let w (f : Fin n → J) := tpi (fun i => t (f i))
  have eq (f) : (Raw.of (L.pow n) (w f)).obj = ∏ i, (Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  refine ⟨n,hn,(Raw.of L (∑ j, t j)).power n, Raw.power_obj ..,
    J → Fin (n+1), inferInstance, inferInstance, hcard,
    fun a => ∑ f, if wordType f = a then w f else 0, ?_, ?_⟩
  · intro x
    change ∏ i, (∑ j, t j) (x i) = ∑ _, _
    rw [show (∑ j, t j) = fun y => ∑ j, t j y by ext; simp, Fintype.prod_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [w,ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f : Fin n → J, ∀ b, wordType b = a → wordType f = a := by
    by_cases k : ∃ f : Fin n → J, wordType f = a
    · exact ⟨_,fun _ _ => k.choose_spec⟩
    · exact ⟨Classical.ofNonempty,fun _ q => (k ⟨_,q⟩).elim⟩
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) (w f)) hs (L.pow n) hs _ (fun b => ?_)⟩
  · rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨fun i => (Raw.of L (t (f i))).obj * (Raw.label K g J).obj, fun i => hV _,
        by simp [Finset.prod_mul_distrib]⟩
  · dsimp only
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq ((hf b hb).trans hb.symm)
      rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L (t (b i))).obj)
        (fun i => by simp only [he])]
      exact Obj.Res.refl _
    next =>
      rw [(Raw.obj_zero (r := Raw.of _ 0)).mpr rfl]
      exact Obj.Res.zero _

namespace Price
variable (p : Price K S)

lemma sum_hit (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L (∑ j, t j)).obj ≠ 0) :
    ∃ j, (Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  have hn : ∃ j, t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g J).obj
  let V : Menu K S := ⟨Set.range y, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩

lemma summation (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty,
      add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩

lemma ρ_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p.ρ (Raw.of L (∑ j, t j)).obj ≤
      p.ρ (Raw.of L (t j)).obj * 2 ^ (p.width g * bits J) := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.ρ_zero]
    exact ⟨Classical.ofNonempty,mul_nonneg (p.nonneg_ρ _) (by positivity)⟩
  obtain ⟨j,hj,k⟩ := p.sum_hit L t g h z
  refine ⟨j,?_⟩
  rw [p.ρ_of z,p.ρ_of hj,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) k

end Price

end Sum


lemma profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj := by
  let r {X} (L : Layout Plane X) t :=
    if _ : Finite X then p.ρ (Raw.of L t).obj else 0
  have eq {X} [Finite X] (L : Layout Plane X) t : r L t = p.ρ (Raw.of L t).obj :=
    dite_eq_left (by assumption)
  let v : Flat.Profile := {
    ρ := r
    nonneg := by intros; rw [eq]; exact p.nonneg_ρ _
    zero := by intros; rw [eq,Raw.obj_zero.mpr, p.ρ_zero]; rfl
    mono := by intros; rw [eq,eq]; apply p.ρ_res; exact Obj.res_obj.mpr (by assumption)
    prod := by
      intro J _ X _ _ L t
      simp only [eq, ← p.ρ_prod]
      exact congrArg p.ρ (Raw.pi_obj (fun i => Raw.of (L i) (t i)))
    weak := by
      intro s
      let g (i : s) := (i : Plane)
      refine ⟨_,p.width_nonneg g,?_⟩
      intro X _ _ L h J _ _ t
      simp only [eq]
      exact p.ρ_sum L t g (fun _ hx => ⟨⟨_,h hx⟩,rfl⟩)
  }
  exact ⟨v,fun _ _ => eq ..⟩


open WireGeometry

def Price.logPrice [Finite S] (p : Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

lemma Price.complex_laws [PriceGeometry] (p : Price ℂ S) : WireLaws p.d := by
  have h {J : Type} [Finite J] [Nonempty J] (f : J → S) : WireLaws (Distance.pull p.d f) := by
    rw [show Distance.pull p.d f = (p.pull f).d from funext
      (fun _ => funext (fun _ => (p.d_pull ..).symm))]
    exact PriceGeometry.laws (p.pull f).logPrice
  -- As WireGeometry.Local.laws
  exact {
    self := fun x => (h ![x]).self 0
    comm := p.d_symm
    triangle := fun x y z => (h ![x,y,z]).triangle 0 1 2
    convex := fun a b z a' b' z' => (h ![a,b,z,a',b',z']).convex 0 1 2 3 4 5
    crossing := fun x y z w t u δ ht hu hl hr a a' m m' =>
      (h ![x,y,z,w,a,a',m,m']).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
  }

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical

variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}

lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]

variable {X : Type} [Finite X]

lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)

lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]

variable [DecidableEq S]

include p in
private lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a

lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      exact Layout.ext fun _ _ _ => and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]

variable {a b : S} {c : ℝ}

lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]

variable {M : Type}
open Function

noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)


def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)

variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}

omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..


lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]

lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]

lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩

theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Joint

variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)


theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => ite_eq_left hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Real Classical RealInnerProductSpace

variable (K L : Cell)


lemma width_eq_angular : K.width = ∫ P, K.support P ∂angular := by
  rw [width, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular K.vertices_nonempty]
  simp_rw [support_eq]


lemma width_of_convexHull (s : Finset Plane) (h : convexHull ℝ (s : Set Plane) = K) :
    K.width = Flat.width s := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), h]
    exact K.nonempty
  rw [width_eq_angular, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular hs]
  simp_rw [support_of_convexHull _ s hs h]

lemma width_hull (s : Finset Plane) : (hull s).width = Flat.width (insert 0 s) :=
  width_of_convexHull _ _ (by rw [coe_hull, Finset.coe_insert])

lemma width_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s).width = Flat.width s := by
  rw [width_hull, Finset.insert_eq_of_mem hs]

lemma integrable_support : Integrable K.support angular :=
  K.support.continuous.integrable_angular

@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]

lemma width_mono : Monotone width := by
  intro K L h
  simp only [width_eq_angular]
  exact integral_mono K.integrable_support L.integrable_support (support_mono h)

lemma width_nonneg : 0 ≤ K.width := width_zero ▸ width_mono K.zero_le

@[simp] lemma width_add : (K + L).width = K.width + L.width := by
  simp only [width_eq_angular, support_add, PL.add_apply]
  exact integral_add K.integrable_support L.integrable_support

lemma width_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).width = a * K.width := by
  simp only [width_eq_angular, support_smul _ ha, PL.smul_apply, integral_const_mul]

lemma width_sup_le : (K ⊔ L).width ≤ K.width + L.width := by
  rw [← width_add]
  exact width_mono (sup_le (le_add_of_nonneg_right L.zero_le) (le_add_of_nonneg_left K.zero_le))

@[simp] lemma width_seg (x : Plane) : (seg x).width = ‖x‖ := by
  simp only [width_eq_angular, support_seg]
  exact integral_posPart_inner_angular x

lemma radius_le_width : K.radius ≤ K.width :=
  K.radius_le.mpr fun x hx => by
    rw [← width_seg]
    exact width_mono (seg_le.mpr hx)

lemma width_le : K.width ≤ π * K.radius := by
  rw [width_eq_angular]
  calc
    _ ≤ ∫ _P : Plane, K.radius ∂angular := by
      refine integral_mono_ae K.integrable_support (integrable_const _) ?_
      filter_upwards [ae_norm_angular] with P hP
      simpa [hP] using K.support_le_radius P
    _ = _ := by simp [angular_real_univ]

lemma width_sup_sub :
    (K ⊔ L).width - K.width = ∫ P, max (L.support P - K.support P) 0 ∂angular := by
  rw [width_eq_angular, width_eq_angular,
    ← integral_sub (integrable_support _) K.integrable_support]
  congr 1
  funext P
  rw [support_sup, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]


lemma width_sup_seg_sub (x : Plane) :
    (K ⊔ seg x).width - K.width = ∫ P, max (⟪x, P⟫ - K.support P) 0 ∂angular := by
  rw [width_sup_sub]
  congr 1
  funext P
  rw [support_seg, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr (K.support_nonneg_apply _))]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofRegular ===
section




noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]


def Below (a b : Pair) : Prop := a = b ∨ a.b < b.b

lemma Below.le {a b : Pair} (h : Below a b) : a.b ≤ b.b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.le

lemma Below.refl (a : Pair) : Below a a := .inl rfl


def Regular (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)

lemma Regular.join {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R} (ha : Regular r a A) (hb : Regular r b B) :
    Regular r (Sum.elim a b) (Sum.elim A B) :=
  fun
  | .inl i => ha i
  | .inr j => hb j

namespace Setup

variable [Fintype Y] [Finite I] [Finite J] (S : Setup R K)

lemma wire (c d : Pair) (hd : d.b < 0) :
    S.scalar c (fun _ : Unit => c + d) = (↑(∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  rw [integral_pair_bose S.ht hd]
  simpa only [scalar, cost, Pair.add_b, Pair.add_site, add_sub_cancel_left] using
    S.law.wire c (c + d) (by simpa using hd)


lemma cost_join (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
    (b : J → Pair) (B : J → Y → R) :
    S.cost r (Sum.elim a b) (Sum.elim A B) ≤ S.cost r a A + S.cost r b B := by
  have h := S.increment r Empty.elim Empty.elim b B (model r a A) Signal.var 1
    (model_row r a A) isEmptyElim
  rw [S.cost_empty, add_zero, model_addTaps] at h
  refine h.trans (add_le_add_right (S.cost_mono_reindex ?_) _)
  rintro (e|j)
  · exact e.elim
  · exact ⟨j, rfl, rfl⟩

lemma scalar_finite (c : Pair) (a : I → Pair) (ha : ∀ i, Below (a i) c) :
    S.scalar c a < ⊤ := by
  induction h : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [S.scalar_base _ _ isEmptyElim]
      exact EReal.zero_lt_top
    | inr hI =>
      obtain ⟨i⟩ := hI
      have hi : S.scalar c (fun _ : Unit => a i) < ⊤ := by
        rcases ha i with he | hlt
        · rw [S.scalar_base _ _ (fun _ => he)]
          exact EReal.zero_lt_top
        · unfold scalar cost
          rw [S.law.wire c (a i) hlt]
          exact EReal.coe_lt_top _
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have hrest := ih _ hlt (fun j : {j // j ≠ i} => a j) (fun j => ha j) rfl
      unfold scalar at hi hrest ⊢
      apply lt_of_le_of_lt _ (EReal.add_lt_top hi.ne hrest.ne)
      refine le_trans (S.cost_mono_reindex ?_) (S.cost_join _ _ _ _ _)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨.inl (), rfl, rfl⟩
      · exact ⟨.inr ⟨j, he⟩, rfl, rfl⟩

lemma cost_finite {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : S.cost r a A < ⊤ := by
  let d (y) (i : {i // A i y ≠ 0}) := a i
  have hsum : ∑ y, S.scalar (r y) (d y) < ⊤ :=
    Finset.sum_induction _ (· < ⊤) (fun _ _ hx hy => EReal.add_lt_top hx.ne hy.ne)
      EReal.zero_lt_top (fun y _ => S.scalar_finite _ _ (fun i => ha _ _ i.prop))
  rw [← S.diagonal] at hsum
  apply lt_of_le_of_lt _ hsum
  refine S.cost_mono fun i => Taps.sum fun y _ => ?_
  by_cases h : A i y = 0
  · rw [h, zero_smul]
    exact Taps.zero _
  · apply Taps.smul
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, i, h⟩, rfl, rfl⟩

lemma exists_cost {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : ∃ c : ℝ, S.cost r a A = c :=
  ⟨_, (EReal.coe_toReal (S.cost_finite ha).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (S.cost_nonneg r a A)).ne').symm⟩

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Mono ===
section




section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]




private def Includes (T : Bose R L X) (z : Signal R L X) (a : Pair) : Prop :=
  ∃ i : T.I, T.tap i = z ∧ T.loc i = a


private structure Sub (T U : Bose R L X) : Prop where
  label : U.label = T.label
  row : U.row = T.row
  taps (i : T.I) : U.Includes (T.tap i) (T.loc i)

private lemma Includes.addTap {T : Bose R L X} {b : Pair} {y : Signal R L X}
    (h : T.Includes y b) (a : Pair) (z : Signal R L X) :
    (T.addTap a z).Includes y b := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Sum.inl i, hi⟩

private lemma Sub.addTap {T U : Bose R L X}
    (h : T.Sub U) (a : Pair) (z : Signal R L X) : T.Sub (U.addTap a z) :=
  ⟨h.label, h.row, fun i => (h.taps i).addTap a z⟩

-- Variation of `mapDomain_apply` for noninjective f.
private lemma fiber {A B : Type} [Finite A] (f : A → B) (x y : A →₀ ℕ) (b : B)
    (h : ∀ a, f a = b → x a = y a) :
    x.mapDomain f b = y.mapDomain f b := by
  classical
  let := Fintype.ofFinite A
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : f a = b
  · rw [h _ ha]
  · simp [ha]

variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)

private lemma press_mono_literal (T : Bose R L X) (U : Bose R L Y)
    {f : X → Y} (hf : Function.Injective f) (hl : T.label.center ≤ U.label.center)
    (hr : ∀ x, U.row (f x) = T.row x)
    (hi : ∀ i, U.Includes (Signal.rename f (T.tap i)) (T.loc i))
    (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  choose g ht hg using hi
  -- Send row indices via f; gather tap powers along g.
  refine press_le_copy P t U T _ _ (fun d => (d.1.mapDomain f, d.2.mapDomain g)) hl ?_ ?_ ?_
  · intro s d e h
    simp only [View.rel_comap, seat_rel] at h ⊢
    constructor
    · intro y hy
      refine fiber _ _ _ _ ?_
      rintro x rfl
      exact h.1 x (by rwa [← hr])
    · intro j hj
      refine fiber _ _ _ _ ?_
      rintro i rfl
      exact h.2 i (by rwa [← hg])
  · intro l d
    have h : U.powers (d.2.mapDomain g) = Signal.rename f (T.powers d.2) := by
      unfold powers
      rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]), map_finsuppProd]
      simp only [ht, map_pow]
    simp only [entry, h, series_rename, BoseWeight.rename_apply, ← map_mul]
    simpa only [Finsupp.embDomain_eq_mapDomain] using!
      (MvPowerSeries.coeff_embDomain_rename ⟨f, hf⟩ _ d.1).symm
  · intro _ d _
    simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum_mapDomain_index_inj hf]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp only [hr, hg, le_refl]

private lemma press_addTap_includes {T : Bose R L X} {z : Signal R L X} {a : Pair}
    (h : T.Includes z a) (w : BoseWeight K L X) :
    (T.addTap a z).press P t w ≤ T.press P t w := by
  nth_rw 2 [← BoseWeight.rename_id w]
  refine press_mono_literal P t (T.addTap a z) T Function.injective_id le_rfl (fun _ => rfl) ?_ w
  rintro (i | _) <;> rw [Signal.rename_id]
  · exact ⟨i, rfl, rfl⟩
  · exact h





lemma press_convex (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w := by
  rw [← table_pressure, ← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).convex
    ((T.place r₁ a₁).table P t w)
    ((T.place r₂ a₂).table P t w)
    ((T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).table P t w)
    rfl rfl rfl rfl hu hv hs
    (fun _ => rfl) (fun _ => rfl) (fun d => le_of_eq ?_)
  have comb {A : Type} (e : A →₀ ℕ) (b c : A → Pair) :
      e.sum (fun i n => (n : ℝ) * ((u • b + v • c) i).b) =
        u * e.sum (fun i n => (n : ℝ) * (b i).b) +
        v * e.sum (fun i n => (n : ℝ) * (c i).b) := by
    rw [Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add]
    congr 1
    funext i n
    simp only [Pi.add_apply, Pi.smul_apply, Pair.add_b, Pair.smul_b, smul_eq_mul]
    ring
  simp only [table, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, place, comb]
  ring

private lemma press_addTap_combo (T : Bose R L X) (z : Signal R L X) (a b : Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) {c : EReal}
    (ha : (T.addTap a z).press P t w ≤ c) (hb : (T.addTap b z).press P t w ≤ c) :
    (T.addTap (u • a + v • b) z).press P t w ≤ c := by
  have h := press_convex P t (T.addTap a z) T.row T.row
    (T.addTap a z).loc (T.addTap b z).loc hu hv hs w
  have e : u • (T.addTap a z).loc + v • (show (T.addTap a z).I → Pair from (T.addTap b z).loc) =
      (T.addTap (u • a + v • b) z).loc := by
    funext i
    rcases i with i | i
    · change u • T.loc i + v • T.loc i = T.loc i
      rw [← add_smul, hs, one_smul]
    · rfl
  rw [e, ← add_smul, hs, one_smul] at h
  have hu' : (0 : EReal) ≤ u := by exact_mod_cast hu
  have hv' : (0 : EReal) ≤ v := by exact_mod_cast hv
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ha hu')
    (mul_le_mul_of_nonneg_left hb hv')).trans ?_)
  rw [← EReal.right_distrib_of_nonneg hu' hv', ← EReal.coe_add, hs, EReal.coe_one, one_mul]



variable {t : ℝ} (ht : 0 < t)
include ht

open OAI.NumberTheory.Transcendence.Tensor

private lemma press_addTap_lower (T : Bose R L X) (z : Signal R L X)
    (s : Plane) {a b : ℝ} (h : b ≤ a) (w : BoseWeight K L X) :
    (T.addTap ⟨s, b⟩ z).press P t w ≤ (T.addTap ⟨s, a⟩ z).press P t w := by
  refine press_le_copy P t (T.addTap ⟨s, a⟩ z) (T.addTap ⟨s, b⟩ z) w w id
    le_rfl ?_ (fun _ _ => rfl) ?_
  · intro _ _ _
    simp only [View.rel_comap, id_eq, seat_addTap]
    exact id
  · intro l e _
    rw [score_split, score_split]
    simp only [id_eq]
    gcongr


private lemma Taps.free {T U : Bose R L X} {z : Signal R L X} {a : Pair}
    (hz : T.Taps z a) (h : T.Sub U) (w : BoseWeight K L X) :
    (U.addTap a z).press P t w ≤ U.press P t w := by
  induction hz generalizing U with
  | tap i => exact press_addTap_includes P t (h.taps i) w
  | row x =>
    rw [← h.row]
    exact press_addTap_row ..
  | has hx =>
    exact press_addTap_C U P t w _ (h.label.symm ▸ hx) (.inl rfl)
  | zero a =>
    simpa only [map_zero] using press_addTap_C U P t w a (z := 0)
      (fun _ _ _ => rfl) (.inr rfl)
  | add _ _ ix iy =>
    exact (press_addTap_add ..).trans ((iy (h.addTap ..)).trans (ix h))
  | mul _ _ ix iy =>
    exact (press_addTap_mul ..).trans ((iy (h.addTap ..)).trans (ix h))
  | convex _ _ hu hv hs ia ib =>
    exact press_addTap_combo P t U _ _ _ hu hv hs w (ia h) (ib h)
  | lower _ he ia =>
    exact (press_addTap_lower P ht U _ _ he w).trans (ia h)


private lemma realize {J : Type} {T : Bose R L X}
    {a : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (a j))
    (w : BoseWeight K L X) (s : Finset J) :
    ∃ U : Bose R L X, T.Sub U ∧ (∀ j ∈ s, U.Includes (z j) (a j)) ∧
      U.press P t w ≤ T.press P t w := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨T, ⟨rfl, rfl, fun i => ⟨i, rfl, rfl⟩⟩, by simp, le_rfl⟩
  | cons j _ _ ih =>
    obtain ⟨U, h, hi, hp⟩ := ih
    refine ⟨U.addTap (a j) (z j), h.addTap .., ?_, ((hz j).free P ht h w).trans hp⟩
    intro i him
    rcases Finset.mem_cons.mp him with rfl | him
    · exact ⟨Sum.inr (), rfl, rfl⟩
    · exact (hi _ him).addTap ..


lemma press_mono {T : Bose R L X} {U : Bose R L Y}
    {f : X → Y} (h : T.Embeds U f) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  let := Fintype.ofFinite T.I
  obtain ⟨V, hV, hi, hp⟩ := realize P ht h.tap (BoseWeight.rename f w) Finset.univ
  refine (press_mono_literal P t T V h.inj ?_ ?_ (fun i => hi i (Finset.mem_univ i)) w).trans hp
  · rw [hV.label]
    exact h.label
  · rw [hV.row]
    exact h.row

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    {v : AbsoluteValue K ℝ} {n : ℕ} {d : Deg X I}

section
variable (a : Graded K L X I) (p : PlanePrice v)

theorem cost_eq_bot :
    a.cost p n d = ⊥ ↔ a.sector n d = 0 :=
  p.cost_eq_bot_of_separates (a.sectorView_separates ..)

theorem cost_eq (hn : 0 < n) (h : a.sector n d ≠ 0) :
    a.cost p n d = ↑(n * a.rate p n d - a.score d) := by
  unfold rate
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel_right]
  cases hc : a.cost p n d with
  | bot => exact (h ((a.cost_eq_bot p).mp hc)).elim
  | coe => rfl

theorem cost_lower_iff (hn : 0 < n) (x : ℝ) :
    ↑(n * x - a.score d) ≤ a.cost p n d ↔ a.sector n d ≠ 0 ∧ x ≤ a.rate p n d := by
  by_cases h : a.sector n d = 0
  · simp [(a.cost_eq_bot p).mpr h, h]
  · rw [a.cost_eq p hn h, WithBot.coe_le_coe, sub_le_sub_iff_right,
      mul_le_mul_iff_right₀ (by positivity), and_iff_right h]

theorem le_pressure (hn : 0 < n) {x : ℝ}
    (h : ↑(n * x - a.score d) ≤ a.cost p n d) : (x : EReal) ≤ a.pressure p := by
  obtain ⟨hs, hr⟩ := (a.cost_lower_iff p hn x).mp h
  exact (EReal.coe_le_coe hr).trans (a.rate_le_pressure p hn hs)

end

variable {K' L' : Type} [Field K'] [Finite L']
    {a : Graded K L X I} {b : Graded K' L' X I}
    {p : PlanePrice v} {v' : AbsoluteValue K' ℝ} {q : PlanePrice v'} {β : ℝ}

theorem pressure_add_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d + ↑(n * β) ≤ b.cost q n d) :
    a.pressure p + β ≤ b.pressure q := by
  apply EReal.add_le_of_forall_lt
  intro x hx y hy
  obtain ⟨n, hn, d, hne, hr⟩ := (a.lt_pressure_iff).mp hx
  refine (add_le_add hr.le hy.le).trans ?_
  rw [← EReal.coe_add]
  apply b.le_pressure q hn (d := d)
  refine le_trans ?_ (h n hn d)
  rw [a.cost_eq p hn hne, hs, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)

theorem pressure_le_add (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d + ↑(n * β)) :
    a.pressure p ≤ b.pressure q + β := by
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), sub_eq_add_neg, ← EReal.coe_neg]
  refine pressure_add_le hs fun n hn d => le_trans (add_le_add_left (h n hn d) _) ?_
  rw [add_assoc, ← WithBot.coe_add, ← mul_add, add_neg_cancel, mul_zero,
    WithBot.coe_zero, add_zero]

theorem pressure_le_of_cost_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d) :
    a.pressure p ≤ b.pressure q := by
  rw [← add_zero (a.pressure p), ← EReal.coe_zero]
  exact pressure_add_le hs (by simpa using h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Move ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor View

variable {S K X Y : Type} [Field K] [Finite X]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Price


theorem cost_move_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost (V ⊔ copy s f) T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  let g (x : X) := (V.encode x, f x)
  have hv (i : S) :
      (V.layout.prod (Layout.atom i Y)).view.comap g = V ⊔ copy i f := by
    exact View.ext fun _ _ _ => by simp [g]
  rw [p.cost_realize _ _ (hv _), p.cost_realize _ _ (hv _)]
  by_cases h : push g T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← sub_le_iff_le_add']
  exact (abs_sub_le_iff.mp (p.move_leg ..)).2


theorem cost_add_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) (hf : V.Has s f) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost V T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  simpa only [sup_eq_left.mpr hf.copy_le] using p.cost_move_copy V T f s t

theorem continuous_cost_map_real (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => (p.cost (V.map f) T).unbotD 0 := by
  simp only [cost_map]
  exact p.continuous_real_map ..

theorem continuous_cost_map (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => p.cost (V.map f) T := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h, continuous_const]
  simp only [p.val_eq_real _ h]
  exact WithBot.continuous_coe.comp (p.continuous_real_map ..)

end Price

theorem ColdPrice.cost_hom (p : ColdPrice K) (V : View Plane X) (T : X → K)
    {a : ℝ} (ha : 0 < a) :
    p.cost (V.map (a • ·)) T = scaleBot a (p.cost V T) := by
  rw [Price.cost_map, p.hom _ _ ha]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open View

variable {S K X I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Fintype I] (p : Price W v) {V : View S X} {s : Finset S}

theorem cost_sum_le_soft (hs : s.Nonempty) (hV : V.supp ⊆ s) (T : I → X → K) :
    p.cost V (∑ i, T i) ≤ soft (W s) (fun i => p.cost V (T i)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le_soft hs (by rwa [supp_layout]) _

theorem cost_sum_le (hs : s.Nonempty) (hV : V.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.cost V (T i) ≤ b) :
    p.cost V (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le hs (by rwa [supp_layout]) h

theorem cost_exists_term [Nonempty I] (hs : s.Nonempty) (hV : V.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, p.cost V (∑ j, T j) ≤ p.cost V (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  simp only [cost, expand_sum]
  exact p.exists_term hs (by rwa [supp_layout]) _


theorem cost_copies (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.cost (copies s (id : X → X)) 1 = ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  let V := copies s (id : X → X)
  have e : V.expand 1 = ∑ x, fun y => if y = V.encode x then 1 else (0 : K) := by
    funext y
    simp [expand, push_apply, eq_comm]
  change p.cost V 1 = _
  rw [cost, e, p.val_label_soft hs, soft_const, zero_add, Nat.card_eq_fintype_card]
  · rw [supp_layout]
    exact supp_copies ..
  · intro a ha i j h
    exact (V.rel_layout_encode a i j).mp h ha

theorem cost_delta [DecidableEq X] (V : View S X) (x : X) :
    p.cost V (fun y => if y = x then 1 else 0) = 0 := by
  classical
  let := Fintype.ofFinite X
  have e : V.expand (fun y => if y = x then 1 else 0) =
      fun z => if z = V.encode x then 1 else (0 : K) := by
    funext z
    simp [expand, push_apply_filter, eq_comm]
  rw [cost, e, p.val_delta]


theorem cost_le_of_entry_le (hs : s.Nonempty) (hV : V.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    p.cost V T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  have e : T = ∑ x, T x • fun y => if y = x then (1 : K) else 0 := by
    funext; simp
  rw [e, Nat.card_eq_fintype_card]
  refine p.cost_sum_le hs hV (fun x => ?_)
  rw [p.cost_smul, p.cost_delta, add_zero]
  exact h x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Square ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor Function

variable {S T U V : State} {b c ε δ : ℝ}

theorem Hom.ext {f g : Hom S T} (h : ∀ x, f x = g x) : f = g := by
  have := funext h
  cases f; cases g; cases this; rfl

@[simp] theorem Hom.id_apply (x : S.E) : Hom.id S x = x := rfl

@[simp] theorem Hom.trans_apply (f : Hom S T) (g : Hom T U) (x : U.E) :
    f.trans g x = f (g x) := rfl

theorem Hom.rel (f : Hom S T) {s x y} (h : T.center.rel s x y) :
    S.center.rel s (f x) (f y) := f.map h

theorem Hom.price_eq (f : Hom S T) (hf : Surjective f)
    (hr : ∀ ⦃s x y⦄, S.center.rel s (f x) (f y) → T.center.rel s x y)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center S.view = p.center T.view := by
  have hi : Injective f := by
    intro x y hxy
    have : T.center.rel 0 x y := hr (by rw [hxy]; exact (S.center.equivalence 0).refl _)
    exact this.2 rfl
  let e := Equiv.ofBijective f ⟨hi, hf⟩
  have h : S.center.comap e = T.center := le_antisymm f.map (fun _ _ _ hxy => hr hxy)
  symm
  unfold Price.center
  rw [p.cost_equiv e h (T := 1) (U := 1) (fun _ => rfl)]

namespace Square

variable {f : Hom S T} {g : Hom S U} {h : Hom T V} {i : Hom U V}
variable {T' V' : State}

theorem flip (hs : Square f g h i) : Square g f i h where
  comm x := (hs.comm x).symm
  pair y x hyx := by
    obtain ⟨z, hz, hz'⟩ := hs.pair x y hyx.symm
    exact ⟨z, hz', hz⟩
  rel := fun h₁ h₂ => hs.rel h₂ h₁

theorem inj (hs : Square f g h i) {x y} (ht : h x = h y) (hu : i x = i y) :
    x = y := by
  have := hs.rel (s := 0) (x := x) (y := y) (by rw [ht]; exact (T.center.equivalence 0).refl _) (by rw [hu]; exact (U.center.equivalence 0).refl _)
  exact this.2 rfl

theorem surj (hs : Square f g h i) (hf : Surjective f) : Surjective i := by
  intro y
  obtain ⟨x, hx⟩ := hf (g y)
  obtain ⟨z, -, hz⟩ := hs.pair x y hx
  exact ⟨z, hz⟩

theorem paste {f' : Hom T T'} {h' : Hom T' V'} {i' : Hom V V'}
    (hs : Square f g h i) (hs' : Square f' h h' i') :
    Square (f.trans f') g h' (i.trans i') where
  comm x := by rw [Hom.trans_apply, hs'.comm, hs.comm]; rfl
  pair x y hxy := by
    obtain ⟨z, hz, hz'⟩ := hs.pair (f' x) y hxy
    obtain ⟨w, hw, hw'⟩ := hs'.pair x z hz.symm
    exact ⟨w, hw, by rw [Hom.trans_apply, hw', hz']⟩
  rel h₁ h₂ := by
    refine hs'.rel h₁ (hs.rel ?_ h₂)
    rw [← hs'.comm, ← hs'.comm]
    exact f'.rel h₁

theorem id (f : Hom S T) : Square f (.id S) (.id T) f where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel := fun ht _ => ht

theorem price_eq (hs : Square f g h i) {h' : Hom T V'} {i' : Hom U V'}
    (hs' : Square f g h' i') {K : Type} [Field K] (p : ColdPrice K) :
    p.center V.view = p.center V'.view := by
  choose φ hφ iφ using fun x => hs.pair _ _ (hs'.comm x)
  have hr (s) (x y) :
      V.center.rel s (φ x) (φ y) ↔ V'.center.rel s x y := by
    constructor
    · intro hxy
      exact hs'.rel (by rw [← hφ, ← hφ]; exact h.rel hxy)
        (by rw [← iφ, ← iφ]; exact i.rel hxy)
    · intro hxy
      exact hs.rel (by rw [hφ, hφ]; exact h'.rel hxy)
        (by rw [iφ, iφ]; exact i'.rel hxy)
  let e : Hom V V' := ⟨φ, fun _ _ _ => (hr ..).mpr⟩
  refine e.price_eq ?_ (fun _ _ _ => (hr ..).mp) p
  intro x
  obtain ⟨y, hy, hy'⟩ := hs'.pair _ _ (hs.comm x)
  exact ⟨y, hs.inj ((hφ y).trans hy) ((iφ y).trans hy')⟩

theorem exists_of_surjective (g : Hom S U) (hf : Surjective f) :
    ∃ (V : State) (h : Hom T V) (i : Hom U V), Square f g h i := by
  let E := {xy : T.E × U.E // f xy.1 = g xy.2}
  have : Nonempty E := by
    obtain ⟨y⟩ := U.nonempty
    obtain ⟨x, hx⟩ := hf (g y)
    exact ⟨⟨(x, y), hx⟩⟩
  let V := State.mk E (T.center.comap (fun x => x.val.1) ⊔ U.center.comap (fun x => x.val.2))
  let h : Hom T V := ⟨fun x => x.val.1, fun _ _ _ hxy => hxy.1.1⟩
  let i : Hom U V := ⟨fun x => x.val.2, fun _ _ _ hxy => hxy.1.2⟩
  refine ⟨V, h, i, fun x => x.property, fun x y hxy => ⟨⟨(x, y), hxy⟩, rfl, rfl⟩, ?_⟩
  intro s x y ht hu
  refine ⟨⟨ht, hu⟩, ?_⟩
  intro hs
  exact Subtype.ext (Prod.ext (ht.2 hs) (hu.2 hs))

end Square

variable {f : Hom S T}


theorem Nominal.of_exists (h : ∀ U (g : Hom S U),
    ∃ (V : State) (j : Hom T V) (i : Hom U V),
      Square f g j i ∧ ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
        p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)) : Nominal f b ε := by
  intro U V g _ _ hs K _ p
  obtain ⟨_, _, _, hs', hp⟩ := h U g
  rw [hs.price_eq hs' p]
  exact hp p

theorem Nominal.interval (h : Nominal f b ε) {K : Type} [Field K] (p : ColdPrice K) :
    p.center T.view - p.center S.view ∈ Set.Icc b (b + ε) :=
  h (.id f) p

theorem Born.refl (S : State) : Born (.id S) 0 := by
  refine ⟨fun x => ⟨x, rfl⟩, 0, Nominal.of_exists ?_⟩
  intro U g
  exact ⟨_, _, _, (Square.id g).flip, fun _ _ _ => by simp⟩

theorem Born.mono (h : Born f ε) (hε : ε ≤ δ) : Born f δ := by
  obtain ⟨hs, b, hb⟩ := h
  refine ⟨hs, b, ?_⟩
  intro _ _ _ _ _ sq _ _ p
  exact ⟨(hb sq p).1, (hb sq p).2.trans (by gcongr)⟩

theorem Born.trans {g : Hom T U} (hf : Born f ε) (hg : Born g δ) :
    Born (f.trans g) (ε + δ) := by
  obtain ⟨hf, b, hb⟩ := hf
  obtain ⟨hg, c, hc⟩ := hg
  refine ⟨hf.comp hg, b + c, Nominal.of_exists ?_⟩
  intro S' i
  obtain ⟨T', h, _, sq⟩ := Square.exists_of_surjective i hf
  obtain ⟨U', _, _, sq'⟩ := Square.exists_of_surjective h hg
  refine ⟨_, _, _, sq.paste sq', ?_⟩
  intro K _ p
  obtain ⟨lb, ub⟩ := hb sq p
  obtain ⟨lb', ub'⟩ := hc sq' p
  exact ⟨by linarith, by linarith⟩

variable {g : Hom S U} {h : Hom T V} {i : Hom U V}

theorem Nominal.push (hb : Nominal f b ε) (sq : Square f g h i) : Nominal i b ε := by
  intro _ _ _ _ _ sq'
  exact hb (sq.flip.paste sq'.flip).flip

theorem Born.push (hb : Born f ε) (sq : Square f g h i) : Born i ε := by
  obtain ⟨hs, b, hb⟩ := hb
  exact ⟨sq.surj hs, b, hb.push sq⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Spectrum ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S I X : Type} [Field K]


lemma shared_expansion (I X : Type) [Finite I] [Nonempty I] [Fintype X] [DecidableEq (I → X)] :
    shared I X K = ∑ x, (fun y => if y = (fun _ => x) then 1 else 0) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (I → X)
  funext y
  simpa using Layout.sum_shared_mul (fun z => if y = z then (1 : K) else 0)

namespace TensorClass

lemma pure_iff [Finite X] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ tensorClass (Raw.of L t).obj ≤ 1 := by
  rw [← tensorClass_one, tensorClass_le,← Raw.one_obj]
  exact ⟨Obj.Res.pure (r := Raw.of L t) one_ne_zero, fun h =>
    Layout.Pure.res (Layout.pure_const _ _) (Obj.res_obj.mp h)⟩

lemma one_le {x : Obj K S} (h : x ≠ 0) : 1 ≤ tensorClass x :=
  tensorClass_le.mpr (.one h)

lemma pure_tensorClass [Finite X] (L : Layout S X) (t : X → K) (ht : L.Pure t) (hne : t ≠ 0) :
    tensorClass (Raw.of L t).obj = 1 :=
  le_antisymm ((pure_iff ..).mp ht) (one_le (Raw.obj_ne.mpr hne))

variable [Finite S] [Nonempty S]


lemma diag (K S X : Type) [Field K] [Finite S] [Nonempty S] [Fintype X] :
    tensorClass (Raw.label K id X).obj = (Fintype.card X : TensorClass K S) := by
  classical
  let t (x : X) (y : S → X) : K := if y = fun _ => x then 1 else 0
  have hr (s : S) : Reads (cart _) t s := by
    intro i j x y hx hy e
    simp [t] at hx hy
    subst x; subst y
    exact e s rfl
  have ht (x) : tensorClass (Raw.of (cart _) (t x)).obj = (1 : TensorClass K S) := by
    apply pure_tensorClass
    · exact Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ _)
    · intro e
      simpa [t] using congrFun e (fun _ => x)
  change tensorClass (Raw.of (cart _) (shared S X K)).obj = _
  rw [show shared S X K = ∑ x, t x from shared_expansion ..,direct _ _ hr]
  simp [ht]

lemma diag_fin (n : ℕ) :
    tensorClass (Raw.label K id (Fin n)).obj = (n : TensorClass K S) := by
  rw [diag,Fintype.card_fin]

theorem ops : TensorClassOps K S where
  zero := tensorClass_zero
  one := tensorClass_one
  mul := tensorClass_mul
  direct := direct
  diag X _ := diag K S X
  copies x n := by rw [tensorClass_mul,diag_fin,nsmul_eq_mul]

end TensorClass

open scoped NNReal

theorem point_iff [Finite S] [Nonempty S] [CommSemiring (TensorClass K S)] (ops : TensorClassOps K S)
    (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x) := by
  constructor
  · intro h
    let v : TensorClass K S → ℝ≥0 := Quotient.lift (fun x => ⟨f x,h.nonneg _⟩)
      fun _ _ e => Subtype.ext (le_antisymm (h.res e.2) (h.res e.1))
    let g : TensorClass K S →+* ℝ≥0 := {
      toFun := v
      map_zero' := by rw [← ops.zero]; exact Subtype.ext h.zero
      map_one' := by rw [← ops.one]; exact Subtype.ext h.one
      map_mul' := by
        intro x y
        obtain ⟨x,rfl⟩ := tensorClass_onto x
        obtain ⟨y,rfl⟩ := tensorClass_onto y
        rw [← ops.mul]
        exact Subtype.ext (h.mul x y)
      map_add' := by
        intro x y
        obtain ⟨X,_,L,t,hr,ht⟩ := (readingRules K S).exists_rep (cond · x y)
        change v (cond true x y + cond false x y) =
          v (cond true x y) + v (cond false x y)
        rw [← ht,← ht,← show tensorClass (Raw.of L (∑ j, t j)).obj = _ from
          (ops.direct L t hr).trans (Fintype.sum_bool _)]
        exact Subtype.ext ((h.direct L t hr).trans (Fintype.sum_bool _))
    }
    exact ⟨g,fun _ => rfl,fun _ _ e => h.res e⟩
  · rintro ⟨g,hg,hm⟩
    exact {
      nonneg := fun x => by rw [hg]; exact (g _).prop
      zero := by simp [hg,ops.zero]
      one := by simp [hg,ops.one]
      mul := fun _ _ => by simp [hg,ops.mul]
      res := by intro x y e; rw [hg,hg]; exact hm _ _ e
      direct := by
        intro J X _ _ L t h
        simp [hg,ops.direct L t h]
    }

theorem semiringSpectrum : SemiringSpectrum where
  reading K S _ _ _ := readingRules K S
  exists_semiring _ _ _ _ _ := ⟨_,TensorClass.ops⟩
  spectrum := point_iff

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Interpolation ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

open WittPacking
open Polynomial hiding map

variable {I J A F : Type} {q e n : ℕ} [Fact q.Prime] [Field F]






private def slope (n : ℕ) (u x z : (TruncatedWittVector q e F)) : Polynomial F :=
  sel n ((teich q e) X * map C u + map C x - map C z)

private theorem eval_slope (u x z : (TruncatedWittVector q e F)) (t : F) :
    (slope n u x z).eval t = sel n ((teich q e) t * u + x - z) := by
  have spec (w : (TruncatedWittVector q e F)) : map (evalRingHom t) (map C w) = w := by ext; simp
  change evalRingHom t (sel n _) = _
  rw [map_sel, map_sub, map_add, map_mul, map_teich, spec, spec, spec]
  simp


private def point (g : Grid q e n F) (t : F) (x u : Fin n → A → (ZMod (q ^ e))) (a : A) : (TruncatedWittVector q e F) :=
  g.vec u a + (teich q e) t⁻¹ * g.vec x a

variable [Fintype A]

private theorem pack (g : Grid q e n F)
    {L : (A → (ZMod (q ^ e))) → (ZMod (q ^ e))} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (x : Fin n → A → (ZMod (q ^ e))) :
    ∑ a, l a • g.vec x a = g.enc (L ∘ x) := by
  have : L ∘ x = ∑ a, l a • (fun i => x i a) := by
    funext i
    rw [Finset.sum_apply]
    exact h _
  rw [this, map_sum]
  simp only [map_zsmul, Grid.vec]

private theorem at_point (g : Grid q e n F)
    {L : (A → (ZMod (q ^ e))) → (ZMod (q ^ e))} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (t : F) (x u : Fin n → A → (ZMod (q ^ e))) :
    ∑ a, l a • point g t x u a = g.enc (L ∘ u) + (teich q e) t⁻¹ * g.enc (L ∘ x) := by
  simp only [point, smul_add, Finset.sum_add_distrib]
  rw [← pack g h, ← pack g h, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (mul_smul_comm ..).symm

variable [DecidableEq A] [Fintype I] [Fintype J]
variable (F) [IsAlgClosed F] [CharP F q]


theorem kernels (L : I → (A → (ZMod (q ^ e))) → (ZMod (q ^ e))) (M : J → (A → (ZMod (q ^ e))) → (ZMod (q ^ e)))
    (hL : ∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a)
    (hM : ∀ j, ∃ c : A → ℤ, ∀ v, M j v = ∑ a, c a • v a) :
    ∃ c, ∀ n, n ≠ 0 → Nonempty (Kernel F L M n (n + c)) := by
  choose l hl using hL
  choose m hm using hM
  obtain ⟨c, hc⟩ := interpolation q e F (Sum.elim l m)
  refine ⟨c, fun n hn => ?_⟩
  obtain ⟨g⟩ := grid_nonempty q e F hn
  obtain ⟨g'⟩ := grid_nonempty q e F (show n + c ≠ 0 by omega)
  choose k hk using hc n g'
  refine ⟨{
    center t x y u := k (point g t x u) y
    old t lx ly o := sel n (g'.enc ly - ((teich q e) t⁻¹ * g.enc lx + g.enc o))
    added t my p := sel n ((teich q e) t * g'.enc my - g.enc p)
    poly x u o p :=
      (∏ i, C (sel n (g.enc (L i ∘ u) - g.enc (o i)))) *
        (∏ j, slope n (g.enc (M j ∘ u)) (g.enc (M j ∘ x)) (g.enc (p j)))
    eval := ?_
    at_zero := ?_
  }⟩
  · intro x u o p t ht
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    have h := hk (point g t x u) (Sum.elim (fun _ => 1) (fun _ => (teich q e) t))
      (Sum.elim (fun i => (teich q e) t⁻¹ * g.enc (L i ∘ x) + g.enc (o i)) (fun j => g.enc (p j)))
    -- On the big grid, both factors can locally use their signal of y.
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
      fun i => pack g' (hl i), fun j => pack g' (hm j)] at h
    rw [h]
    apply congrArg₂ (· * ·)
    · -- Old signal: the divergent contribution cancels.
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [at_point g (hl i), ← sub_sub, add_sub_cancel_right]
    · -- Added signal: the growing term gives x, the other is scaled by [t].
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [at_point g (hm j), mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one,
        one_mul]
  · intro x u o p
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    simp [sel_sub_enc hn, Finset.prod_boole, ← ite_and, and_comm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Polynomial ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter

variable {K S X : Type} [Field K]


private theorem interpolate {I : Type} [Fintype I] [DecidableEq I]
    (v : I → K) (hv : Function.Injective v)
    (f : X → Polynomial K)
    (D : ℕ) (hd : ∀ x, (f x).natDegree ≤ D)
    (n : ℕ) (hn : n * D < Fintype.card I) :
    tpow (fun x => (f x).eval 0) n =
      ∑ i : I, fun y => tpow (fun x => (f x).eval (v i)) n y *
        (Lagrange.basis Finset.univ v i).eval 0 := by
  funext y
  let p := ∏ j, f (y j)
  have hpd : p.natDegree ≤ n * D := by
    calc
      _ ≤ ∑ j, (f (y j)).natDegree := Polynomial.natDegree_prod_le ..
      _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun _ _ => hd _)
      _ = _ := by simp
  have hp : p.degree < (Finset.univ : Finset I).card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [Finset.card_univ]
    exact_mod_cast hpd.trans_lt hn
  have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv.injOn hp)
  simpa only [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, tpow_apply, Finset.sum_apply] using e


theorem polynomial_curve [Finite X]
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (u : Obj K S) (M : Layout S X) (f : X → Polynomial K)
    (hf : {t | u.Res (Raw.of M (fun x => (f x).eval t)).obj}.Infinite)
    (hz : (Raw.of M (fun x => (f x).eval 0)).obj ≠ 0) :
    u ≠ 0 ∧ p (Raw.of M (fun x => (f x).eval 0)).obj ≤ p u := by
  classical
  let := Fintype.ofFinite X
  let O := M.finite_supp.toFinset
  let g := (Subtype.val : O → S)
  let w := p.width g
  have hw : 0 ≤ w := p.width_nonneg _
  let r (t : K) := Raw.of M (fun x => (f x).eval t)
  suffices h : ∀ ε > (0 : ℝ), u ≠ 0 ∧ p (r 0).obj ≤ p u + w * ε by
    refine ⟨(h 1 one_pos).1, le_of_forall_pos_le_add fun ε he => ?_⟩
    refine ((h (ε / (w + 1)) (by positivity)).2.trans ?_)
    gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  intro ε he
  let D := Finset.univ.sup (fun x => (f x).natDegree)
  obtain ⟨n, hn, hbits⟩ :=
    ((eventually_gt_atTop D).and (eventually_bits_types (Fin 2) he)).exists
  have hn' : 0 < n := Nat.zero_le D |>.trans_lt hn
  let I := Fin 2 → Fin (n + 1)
  obtain ⟨v, hv, hres⟩ : ∃ v : I → K, Function.Injective v ∧ ∀ i, u.Res (r (v i)).obj := by
    obtain ⟨a, ha⟩ := Countable.exists_injective_nat I
    let e := Set.Infinite.natEmbedding _ hf
    exact ⟨Subtype.val ∘ e ∘ a, Subtype.val_injective.comp (e.injective.comp ha),
      fun i => (e (a i)).property⟩
  let m (i : I) := (Lagrange.basis Finset.univ v i).eval 0
  let t (i : I) (y : Fin n → X) := tpow (fun x => (f x).eval (v i)) n y * m i
  have e : (Raw.of (M.pow n) (∑ i, t i)).obj = (r 0).obj ^ n := by
    have hsize : n * D < Fintype.card I := by
      simp only [I, Fintype.card_fun, Fintype.card_fin]
      nlinarith
    rw [show ∑ i, t i = _ from (interpolate v hv f D
      (fun x => Finset.le_sup (f := fun x => (f x).natDegree) (Finset.mem_univ x)) n hsize).symm]
    exact (r 0).power_obj n
  have hs : (M.pow n).supp ⊆ Set.range g :=
    (M.supp_pow n).trans (by simp [g, O])
  obtain ⟨i, hi, hp⟩ := p.sum_hit _ t g hs (e.symm ▸ pow_ne_zero _ hz)
  have hri : (u ^ n).Res (Raw.of (M.pow n) (t i)).obj := by
    apply ((hres i).pow n).trans
    rw [← Raw.power_obj]
    exact Obj.res_obj.mpr (Layout.res_mul _ ((M.pow n).pure_const (m i)))
  refine ⟨fun h => hri.ne hi (by rw [h, zero_pow hn'.ne']), ?_⟩
  rw [e, p.pow] at hp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  rw [mul_add, ← p.pow u, mul_comm _ (w * ε), mul_assoc]
  exact hp.trans (add_le_add (p.res hri) (mul_le_mul_of_nonneg_left hbits hw))

end OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Estimates ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y : Type} [Field K]
variable {s u : Finset S} {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S} {x y : Obj K S} {c d : ℝ}

section lot
variable [Finite X]

@[simp]
lemma lot_zero {L : Layout S X} {t : X → K} : lot L t = 0 ↔ t = 0 := Raw.obj_zero
lemma lot_ne {L : Layout S X} {t : X → K} : lot L t ≠ 0 ↔ t ≠ 0 := Raw.obj_ne

lemma lot_supp {L : Layout S X} {t : X → K} : (lot L t).supp ⊆ L.supp :=
  Obj.supp_obj_le _

lemma lot_prod [Finite Y] (L : Layout S X) (M : Layout S Y) (t : X → K) (v : Y → K) :
    lot (L.prod M) (tmul t v) = lot L t * lot M v := rfl

lemma lot_pi {D : I → Type} [Fintype I] [∀ i, Finite (D i)]
    (L : ∀ i, Layout S (D i)) (t : ∀ i, D i → K) :
    lot (Layout.pi L) (tpi t) = ∏ i, lot (L i) (t i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (t i))

lemma lot_power (L : Layout S X) (t : X → K) (n : ℕ) :
    lot (L.pow n) (tpow t n) = lot L t ^ n :=
  (Raw.of L t).power_obj n

lemma lot_map (f : S → T) (L : Layout S X) (t : X → K) :
    lot (L.map f) t = Obj.map f (lot L t) := rfl

end lot

lemma pull_extend {i : S → T} (hi : Function.Injective i) [Nonempty S]
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) : ∃ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K T, q.pull i = p := by
  obtain ⟨f,h⟩ := hi.hasLeftInverse
  refine ⟨p.pull f, ?_⟩
  apply OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ext; intro _
  rw [←OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_comp, h.comp_eq_id, OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_apply, Obj.map_id]



lemma wid_nonneg (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (s : Finset S) : 0 ≤ wid p s := p.width_nonneg _

lemma wid_mono (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (hs : s ⊆ u) : wid p s ≤ wid p u := by
  apply p.width_mono
  simpa using (show (s : Set S) ⊆ u from hs)

lemma width_value (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) [Finite I] {g : I → S} {s : Finset S}
    (h : Set.range g = s) : p.width g = wid p s := by
  apply le_antisymm <;> apply p.width_mono <;> simp [h]

lemma wid_pair [DecidableEq S] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (a b : S) : wid p {a,b} = p.d a b := by
  rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d, Raw.edge_label]
  exact (width_value p (by ext; simp [eq_comm])).symm

lemma d_self (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (a : S) : p.d a a = 0 := by
  have h := p.colocate (Raw.edge K a a (Fin 2)).obj a
  rw [← Raw.map_obj, Raw.map_edge] at h
  exact h

lemma wid_single (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (a : S) : wid p {a} = 0 := by
  simpa [d_self] using wid_pair p a a

lemma wid_empty (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) : wid p ∅ = 0 := by
  cases isEmpty_or_nonempty S with
  | inl _ => exact p.empty_sites _
  | inr h =>
    obtain ⟨a⟩ := h
    exact (wid_nonneg p ∅).antisymm' <| (wid_mono p (Finset.empty_subset _)).trans
      (wid_single p a).le



lemma fits_self (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (x : Obj K S) : Fits p x (p x) := fun _ => le_rfl
lemma fits_zero (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (c : ℝ) : Fits p 0 c := fun h => (h rfl).elim

namespace Fits

lemma mono (h : Fits p x c) (he : c ≤ d) : Fits p x d := fun z => (h z).trans he

lemma res (h : Fits p x c) (g : x.Res y) : Fits p y c :=
  fun z => (p.res g).trans (h (g.ne z))

lemma mul (h : Fits p x c) (g : Fits p y d) : Fits p (x*y) (c+d) :=
  fun z => (p.mul_le x y).trans <| add_le_add (h (left_ne_zero_of_mul z))
    (g (right_ne_zero_of_mul z))

lemma cancel {y : Obj K S} (h : Fits p (x*y) c) (hy : y ≠ 0) :
    Fits p x (c - p y) :=
  fun z => le_sub_iff_add_le.mpr (p.mul z hy ▸ h (mul_ne_zero z hy))

lemma apply (h : Fits p x c) (he : 0 ≤ c) : p x ≤ c := by
  by_cases z : x = 0
  · simpa [z]
  · exact h z

lemma pow (h : Fits p x c) (n : ℕ) : Fits p (x^n) (n*c) := by
  intro z
  cases n with
  | zero => simp
  | succ n =>
    rw [p.pow]
    gcongr
    exact h (right_ne_zero_of_mul (pow_succ x n ▸ z))

lemma prod [Fintype I] {x : I → Obj K S} {c : I → ℝ}
    (h : ∀ i, Fits p (x i) (c i)) :
    Fits p (∏ i, x i) (∑ i, c i) :=
  fun z => (p.prod_le _ _).trans (Finset.sum_le_sum fun i hi =>
    h i (Finset.prod_ne_zero_iff.mp z i hi))

lemma sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Fits p (lot L (t i)) c) (hL : L.supp ⊆ s) :
    Fits p (lot L (∑ i, t i)) (c + wid p s * bits I) := by
  intro z
  have : Nonempty I := by
    by_contra! hi
    simp at z
  obtain ⟨i,zi,g⟩ := p.sum_hit L t ((↑) : s → S) (by simpa) z
  exact g.trans (add_le_add_left (h i zi) _)

lemma scale (h : Fits p x c) (r) (hr : 0 ≤ r) : Fits (p.scale r hr) x (r*c) :=
  fun z => mul_le_mul_of_nonneg_left (h z) hr

lemma unscale {r} (hr : 0 < r) (h : Fits (p.scale r hr.le) x (r*c)) :
    Fits p x c :=
  fun z => le_of_mul_le_mul_left (h z) hr

end Fits

lemma fits_pull {f : S → T} {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K T} :
    Fits (p.pull f) x c ↔ Fits p (Obj.map f x) c := by simp [Fits]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask ===
section




noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y : Type}


def Mask (r s : Raw K S) : Prop :=
  ∃ k : r.X × s.X → ℤ, (r.lay.prod s.lay).Pure k ∧
    (∀ p, k p = 0 ∨ k p = 1) ∧
    ∀ j, s.val j = ∑ᶠ i, r.val i * (k (i,j) : K)

lemma Mask.res {r s : Raw K S} (h : Mask r s) : r.obj.Res s.obj :=
  let ⟨_,hk,_,e⟩ := h
  Obj.res_obj.mpr ⟨_,hk.hom (Int.castRingHom K),e⟩

lemma mask_basis (r : Raw K S) (hz : r.obj ≠ 0) [Finite X] (L : Layout S X) (i : X) :
    ∃ d : K, d ≠ 0 ∧ Mask r (Raw.of L (fun j => if j = i then d else 0)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne hz
  refine ⟨r.val x,z,_,Layout.pure_eq (r.lay.prod L).local_id
    ((r.lay.prod L).local_const _ (x,i)),?_,?_⟩
  · intro; split <;> simp
  · intro j
    change (if j = i then _ else _) = _
    simp [finsum_eq_sum_of_fintype, ite_and]


def Receives (A : Alpha K S) (V : Set (Obj K S)) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x ∈ V^m, ∃ r : Raw K S, r.obj = x ∧
    ∀ (n : ℕ), 0 < n → ∀ s : Raw K S, Mask (r.power n) s → (m*n,s.obj) ∈ A

section
variable {A : Alpha K S} {V : Set (Obj K S)}

lemma Receives.complete (h : Receives A V) (hl : Live V) : Complete A := by
  apply complete_of_basis
  intro m hm X _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl,hr⟩ := h m hm x hx
  obtain ⟨d,hd,k⟩ := mask_basis (r.power 1) (by rwa [Raw.power_obj,pow_one]) L i
  exact ⟨d,hd,by simpa using hr _ Nat.one_pos _ k⟩

variable [Finite S]

lemma rate_mask (hc : Complete A) {m : ℕ} (hm : 0 < m)
    (r s : Raw K S) (h : r.obj.Res s.obj)
    (g : ∀ n : ℕ, 0 < n → ∀ z : Raw K S, Mask (r.power n) z → (m*n,z.obj) ∈ A) :
    Rate A m s.obj 0 := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨k,hk,e⟩ := (Layout.res_iff ..).mp (Obj.res_obj.mp h)
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := ((eventually_gt_atTop 0).and
    (eventually_poly_le (Fintype.card (r.X × s.X))
      (show 0 < ε*m by positivity))).exists
  obtain ⟨B,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask (b : B) (z : (Fin n → r.X) × (Fin n → s.X)) :=
    k' b (fun i => (z.1 i,z.2 i))
  have sync' (x : Fin n → r.X) (y : Fin n → s.X) :
      ∏ i, k (x i,y i) = ∑ b, c b * mask b (x,y) :=
    sync (fun i => (x i,y i))
  let t b y := ∑ x, tpow r.val n x * (mask b (x,y) : K)
  have sum (y) : tpow s.val n y = ∑ b, c b * t b y := by
    simp_rw [tpow_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [t, Finset.mul_sum,mul_left_comm]
  have masks (b) : Mask (r.power n) (Raw.of (s.lay.pow n) (t b)) := by
    refine ⟨mask b,(pure b).pull (fun _ _ _ h i => ⟨h.1 i,h.2 i⟩),fun _ => zeroone b _,?_⟩
    intro y
    rw [finsum_eq_sum_of_fintype]
  refine ⟨n,hn,?_⟩
  rw [← Raw.power_obj]
  refine (Single.of_sum (s.lay.pow n) _ t c sum
    (fun b => Single.atom (g n hn _ (masks b)) (by positivity))).mono Set.Subset.rfl ?_
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty B with _|_
  · rw [bits_subsingleton]; positivity
  · rw [bits_le_iff]
    exact le_trans (by exact_mod_cast hB) np


lemma AsymptoticSpan.mask {x : Obj K S} (buy : AsymptoticSpan x V) (hl : Live V) (h : Receives A V) :
    Rate A 1 x 0 := by
  have hc := h.complete hl
  refine (buy_iff.mp buy).substitute hc Nat.one_pos ?_
  rintro m z ⟨y,hy,k⟩ hm
  obtain ⟨r,rfl,g⟩ := h m hm y hy
  obtain ⟨s,rfl⟩ := z.exists_rep
  exact rate_mask hc hm _ _ k g

end


variable {F : Type} [Field F] (σ : K →+* F)

lemma Raw.unbase [Finite X] (L : Layout S X) (t : X → F)
    (x : Obj K S) (h : (of L t).obj = Obj.base σ x) :
    ∃ u : X → K, (of L u).obj = x ∧ ∀ i, σ (u i) = t i := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← base_obj] at h
  rcases obj_eq.mp h with ⟨e,he,k⟩ | ⟨z,k⟩
  · exact ⟨fun i => r.val (e i),obj_eq.mpr (.inl ⟨e,he,fun _ => rfl⟩),fun i => (k i).symm⟩
  · refine ⟨0,(obj_zero.mpr rfl).trans ((base_obj_zero σ).mp (obj_zero.mpr k)).symm,?_⟩
    change t = 0 at z
    simp [z]

lemma ShortEntry.base {c : ℝ} {x : K} (h : ShortEntry c x) : ShortEntry c (σ x) := by
  intro hf
  obtain ⟨hx,g⟩ := h (NumberField.of_ringEquiv _ _ σ.rangeRestrictFieldEquiv.symm)
  exact ⟨hx.map σ.toIntAlgHom,fun τ => g (τ.comp σ)⟩

lemma DualBound.unbase {A : Set (Obj K S)} {B : Set (Obj F S)}
    {c b : ℝ} {x : Obj K S}
    (t : DualBound B c b (Obj.base σ x)) (g : B ⊆ Obj.base σ '' A) :
    DualBound A c b x := by
  rintro X _ L v rfl
  obtain ⟨W,n,m,h⟩ := t _ L (fun i => σ (v i)) rfl
  have lift (w) (hw : w ∈ W) : ∃ u : X → K, (Raw.of L u).obj ∈ A ∧ ∀ i, σ (u i) = w i := by
    obtain ⟨y,hy,e⟩ := g (m w hw)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ L w y e.symm
    exact ⟨_,hy,k⟩
  choose! u hu e using lift
  refine Tests.of_family W u n hu (fun f hf k => σ.injective ?_)
  rw [map_zero,map_sum]
  simp_rw [map_mul]
  refine h (fun i => σ (f i)) (fun i => (hf i).base _) (fun w hw => ?_)
  simpa [map_sum,e w hw] using congrArg σ (k w hw)

lemma Mask.unbase (r : Raw K S) (s : Raw F S) (h : Mask (r.base σ) s) :
    ∃ x : Obj K S, r.obj.Res x ∧ Obj.base σ x = s.obj := by
  let := Fintype.ofFinite r.X
  obtain ⟨k,hk,d,e⟩ := h
  let t (j : s.X) := ∑ i, r.val i * (k (i,j) : K)
  have m : Mask r (Raw.of s.lay t) :=
    ⟨k,hk,d,fun _ => by rw [finsum_eq_sum_of_fintype]⟩
  have eq : (fun j => σ (t j)) = s.val := by
    funext j
    rw [e,finsum_eq_sum_of_fintype]
    simp only [t,map_sum,map_mul,map_intCast]
  exact ⟨_,m.res,congrArg (fun v => (Raw.of s.lay v).obj) eq⟩

lemma Raw.base_power (r : Raw K S) (n : ℕ) :
    (r.power n).base σ = (r.base σ).power n :=
  congrArg (Raw.of (r.lay.pow n)) (funext (fun x => _root_.map_prod σ (fun i => r.val (x i)) Finset.univ))

variable {V : Set (Obj K S)}

def basePkt (p : ℕ × Obj K S) : ℕ × Obj F S := (p.1,Obj.base σ p.2)

lemma receives_base :
    Receives (basePkt σ '' Packets V) (Obj.base σ '' V) := by
  intro m _ x hx
  rw [← Set.image_pow] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := y.exists_rep
  refine ⟨r.base σ, rfl, fun n _ s h => ?_⟩
  rw [← Raw.base_power] at h
  obtain ⟨z,hz,e⟩ := h.unbase σ _ _
  refine ⟨(m*n,z),⟨_,?_,hz⟩,Prod.ext rfl e⟩
  change _ ∈ V^(m*n)
  rw [pow_mul,Raw.power_obj]
  exact Set.pow_mem_pow hy

lemma words_base {A : Alpha K S} {B : Alpha F S} (h : B ⊆ basePkt σ '' A)
    (n : ℕ) :
    Words B n ⊆ Obj.base σ '' Words A n := by
  rintro _ ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  have e (i) : ∃ x, (l i,x) ∈ A ∧ Obj.base σ x = w i := by
    obtain ⟨⟨m,x⟩,hx,k⟩ := h (hw i)
    change (m,_) = _ at k
    obtain ⟨rfl,g⟩ := Prod.mk.inj k
    exact ⟨_,hx,g⟩
  choose x hx g using e
  exact ⟨_,⟨_,inferInstance,_,_,hl,hx,rfl,rfl⟩,by rw [map_prod]; simp [g]⟩

lemma Live.base (h : Live V) : Live (Obj.base σ '' V) :=
  let ⟨_,hx,z⟩ := h
  ⟨_,⟨_,hx,rfl⟩,by simpa using z⟩

lemma AsymptoticSpan.unbase [Finite S] {x : Obj K S}
    (buy : AsymptoticSpan (Obj.base σ x) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  intro c hc ε he
  obtain ⟨D,hD,h,t⟩ := buy.mask (hl.base σ) (receives_base σ) c hc ε he
  have := hD.fintype
  choose a ha e using fun d : D => h d.2
  refine ⟨Set.range a, Set.finite_range _,Set.range_subset_iff.mpr ha,?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.unbase σ (words_base σ (fun d hd => ⟨_,Set.mem_range_self ⟨d,hd⟩,e _⟩) _)


lemma AsymptoticOrder.unbase {U : Set (Obj K S)}
    (t : AsymptoticOrder (Obj.base σ '' U) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z k
  by_cases z0 : z = 0
  · rw [z0]; exact AsymptoticSpan.zero _
  have sl := Live.singleton ((mul_ne_zero_iff.mp (k.ne z0)).1)
  refine AsymptoticSpan.unbase σ ?_ (sl.mul ((hl.map f).pow _))
  have eq (W : Set (Obj K S)) :
      (Obj.map f '' (Obj.base σ '' W))^m =
      Obj.base σ '' (Obj.map f '' W)^m := by
    rw [Set.image_pow,Set.image_image,Set.image_image]
    simp_rw [Obj.map_base]
  rw [Set.image_mul,Set.image_singleton,← eq]
  refine t _ f m (Obj.base σ x) (by rw [eq]; exact ⟨_,hx,rfl⟩) _ _ ?_
  rw [← map_mul]
  exact k.base σ

def Menu.base : Menu K S →* Menu F S where
  toFun m := ⟨_,m.finite.image _,m.live.base σ⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one,map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

lemma Menu.base_single {x : Obj K S} (hx : x ≠ 0) :
    base σ (single x hx) = single (Obj.base σ x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton

lemma Raw.base_label [Finite I] (g : I → S) [Finite X] :
    (label K g X).base σ = label F g X := by
  refine congrArg (of (Layout.shared g X)) (funext (fun x => ?_))
  change σ (shared _ _ _ x) = shared _ _ _ x
  unfold shared
  split <;> simp

lemma Raw.base_edge (a b : S) [Finite X] :
    (edge K a b X).base σ = edge F a b X := by
  refine congrArg (of (Layout.wire a b X)) (funext (fun x => ?_))
  change σ (wire _ _ x) = wire _ _ x
  unfold wire
  split <;> simp

lemma Menu.base_coin [Finite S] :
    base σ (single (coin K S) coin_ne) = single (coin F S) coin_ne := by
  apply SetLike.coe_injective
  rw [base_single]
  simp only [coe_single,coin,← Raw.base_obj,Raw.base_label]

lemma extend_finite [Finite S] (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  obtain ⟨v,hv,h⟩ := Menu.compatible.extend_image p.tropical (Menu.base σ)
    (fun _ _ => SetLike.coe_injective (Set.image_union ..))
    (fun _ m t => AsymptoticOrder.unbase σ t m.live) (by rw [Menu.base_coin]; exact coin_unit)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  simpa [Menu.base_single] using h (Menu.single x z)


lemma glue [Nonempty S] (D : S → S → ℝ)
    (C : Finset S → Set (Price K S)) (hc : ∀ s, IsClosed (C s))
    (hm : Antitone C)
    (he : ∀ s : Finset S, [Nonempty s] → ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b) :
    ∃ p : Price K S, p.d = D ∧ ∀ s, p ∈ C s := by
  have h (s) : ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b := by
    let s' := insert (Classical.arbitrary S) s
    have : Nonempty s' := ⟨_,Finset.mem_insert_self _ _⟩
    have le : s ≤ s' := Finset.subset_insert _ _
    obtain ⟨p,hp,g⟩ := he s'
    exact ⟨_,hm le hp,fun _ ha _ hb => g _ (le ha) _ (le hb)⟩
  choose f hf hd using h
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter (Finset S))
  have ev (a b) : ∀ᶠ s in (l : Filter (Finset S)), (f s).d a b = D a b :=
    ((eventually_ge_atTop ({a,b} : Finset S)).filter_mono hl).mono (fun s hs =>
      hd s a (hs (by simp)) b (hs (by simp)))
  obtain ⟨p,hp⟩ := Price.ultralimit D f l (fun a b => (ev a b).mono (fun _ e => e.le))
  exact ⟨p, funext (fun a => funext (fun b =>
    (isClosed_eq (Price.continuous_d a b) continuous_const).mem_of_tendsto hp (ev a b))),
    fun s => (hc s).mem_of_tendsto hp
      (((eventually_ge_atTop s).filter_mono hl).mono (fun t h => hm h (hf t)))⟩

lemma extended_d (p : Price K S) (q : Price F S)
    (h : ∀ x, q (Obj.base σ x) = p x) :
    q.d = p.d := by
  funext a b
  rw [Price.d,Price.d,← h,← Raw.base_obj,Raw.base_edge]

lemma extend_field (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  rcases isEmpty_or_nonempty S with _|_
  · exact extend_finite σ p
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x : Obj K S, x.supp ⊆ s → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ h _ hq x hx => hq x (hx.trans h)
  obtain ⟨q,_,hq⟩ := glue p.d C closed mono (by
    intro s _
    let i : s → S := Subtype.val
    obtain ⟨v,hv⟩ := extend_finite σ (p.pull i)
    let f (a : S) : s := if h : a ∈ s then ⟨a,h⟩ else Classical.ofNonempty
    have eq : Set.EqOn (i ∘ f) id s := fun _ ha => by simp [i,f,Finset.mem_coe.mp ha]
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv, Price.pull_apply, Obj.map_map,
        Obj.map_congr (eq.mono hx), Obj.map_id]
    · rw [Price.d_pull, extended_d σ _ _ hv, Price.d_pull]
      exact congrArg₂ p.d (eq ha) (eq hb))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩


lemma wirelaws [WireGeometry.PriceGeometry] (f : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d := by
  obtain ⟨q,hq⟩ := extend_field f p
  rw [← extended_d f p q hq]
  exact q.complex_laws

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)


theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by module,
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩

lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  -- Interpolate with total collapse to translate at the limit.
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]


theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this

theorem val_translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.val (L.map (· + z)) T = p.val L T := by
  by_cases h : T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Wall ===
section




noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Cell

private def triangle (a b : Plane) : Cell :=
  seg (a + b) ⊔ seg (a - b)

private def perp (v : Plane) : Plane :=
  !₂[v 1, -v 0]

private def axial (Q : ℝ) (v : Plane) : Plane :=
  Q ^ 210 • -NormedSpace.normalize v

private def transverse (Q : ℝ) (v : Plane) : Plane :=
  (3 * Q ^ 10) • perp (NormedSpace.normalize v)


def wall (Q : ℝ) (v : Plane) : Cell :=
  triangle (axial Q v) (transverse Q v)

private lemma perp_neg (v : Plane) : perp (-v) = -perp v := by
  ext i; fin_cases i <;> simp [perp]

private lemma perp_norm (v : Plane) : ‖perp v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm_sq, plane_norm_sq]
  simp [perp, add_comm]

private lemma wall_neg (Q : ℝ) (v : Plane) :
    wall Q (-v) = triangle (-axial Q v) (-transverse Q v) := by
  simp [wall, axial, transverse, perp_neg]


lemma gap_tips (Q : ℝ) :
    ∃ v : Plane, v ≠ 0 ∧
      seg !₂[3 * Q ^ 10, -(Q ^ 210)] ≤ wall Q v ∧
      seg !₂[3 * Q ^ 10,   Q ^ 210] ≤ wall Q (-v) := by
  let v : Plane := !₂[0, 1]
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, plane_norm_sq]
    simp [v]
  have hn := NormedSpace.normalize_eq_self_of_norm_eq_one hv
  refine ⟨v, norm_pos_iff.mp (hv ▸ zero_lt_one), ?_, ?_⟩
  · have : axial Q v + transverse Q v = !₂[3 * Q ^ 10, -(Q ^ 210)] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall, triangle]
    exact le_sup_left
  · have : -axial Q v - -transverse Q v = !₂[3 * Q ^ 10, Q ^ 210] := by
      rw [axial, transverse, hn]
      ext i; fin_cases i <;> simp [v, perp]
    rw [← this, wall_neg, triangle]
    exact le_sup_right



private lemma norm_le_components (P : Plane) {n : Plane} (hn : ‖n‖ = 1) :
    ‖P‖ ≤ |⟪n, P⟫| + |⟪perp n, P⟫| := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖P‖ ^ 2 = ‖n‖ ^ 2 * ‖P‖ ^ 2 := by rw [hn, one_pow, one_mul]
    _ = ⟪n, P⟫ ^ 2 + ⟪perp n, P⟫ ^ 2 := by
      rw [plane_norm_sq, plane_norm_sq, plane_inner, plane_inner]
      simp [perp]; ring
    _ ≤ _ := by
      rw [add_sq, sq_abs, sq_abs]
      gcongr
      exact le_add_of_nonneg_right (by positivity)

private lemma triangle_support (a b P : Plane) :
    ⟪a, P⟫ + |⟪b, P⟫| ≤ (triangle a b).support P := by
  simp only [triangle, support_sup, PL.sup_apply, support_seg, inner_add_left, inner_sub_left]
  rw [abs_eq_max_neg, add_max]
  exact max_le_max (le_max_left ..) (le_max_left ..)

variable {Q : ℝ} {v : Plane}


lemma wall_support (hQ : 1 ≤ Q) (hv : v ≠ 0)
    {P : Plane} (hp : ⟪v, P⟫ ≤ 0) :
    Q * ‖P‖ ≤ (wall Q v).support P := by
  have q := zero_le_one.trans hQ
  have hn : ⟪NormedSpace.normalize v, P⟫ ≤ 0 := by
    rw [NormedSpace.normalize, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hp
  apply (mul_le_mul_of_nonneg_left
    (norm_le_components P (NormedSpace.norm_normalize hv)) q).trans
  unfold wall
  apply le_trans _ (triangle_support ..)
  rw [mul_add, axial, transverse, real_inner_smul_left, inner_neg_left,
    ← abs_of_nonpos hn, real_inner_smul_left, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 3 * Q ^ 10)]
  gcongr
  · exact le_self_pow₀ hQ (by decide)
  · exact (le_self_pow₀ (n := 10) hQ (by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))




private lemma overlap_bound (u x y a : ℝ) (hu : 0 ≤ u) (e : x + y = a + a) :
    let h := max u (max (max x 0) (max y 0))
    let k := max u (max (max (-x) 0) (max (-y) 0))
    h + k + (max a 0 + max a 0) ≤ u + max h k + (max x 0 + max y 0) := by
  intro h k
  have aux (x y : ℝ) :
      max u (max (max x 0) (max y 0)) ≤ u + (max x 0 + max y 0) := by
    have hx := le_max_right x 0
    have hy := le_max_right y 0
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    have : h ≤ u + (max x 0 + max y 0) := aux x y
    linarith [le_max_right h k]
  · rw [max_eq_left ha]
    have rel (z : ℝ) : max (-z) 0 = max z 0 - z := by
      rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
    have : k ≤ u + (max (-x) 0 + max (-y) 0) := aux (-x) (-y)
    rw [rel, rel] at this
    linarith [le_max_left h k]

private lemma defect_set (U : Cell) (a b : Plane) :
    let A := U ⊔ triangle a b
    let B := U ⊔ triangle (-a) (-b)
    A + B + (seg a + seg a) ≤
      U + (A ⊔ B) + (seg (a + b) + seg (a - b)) := by
  dsimp only
  rw [← support_le_support]
  intro P
  simp only [triangle, ← neg_add, ← neg_sub', support_add, support_sup,
    PL.add_apply, PL.sup_apply, support_seg, inner_neg_left]
  apply overlap_bound _ _ _ _ (U.support_nonneg_apply P)
  rw [inner_add_left, inner_sub_left]
  ring


private lemma defect_norm (a b : Plane) :
    (‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖)) * ‖a‖ ≤ ‖b‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ a b,
    sq_nonneg (‖a + b‖ - ‖a‖), sq_nonneg (‖a - b‖ - ‖a‖)]

private lemma axial_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖axial Q v‖ = Q ^ 210 := by
  rw [axial, norm_smul, norm_neg, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]

private lemma transverse_norm (Q : ℝ) (hv : v ≠ 0) :
    ‖transverse Q v‖ = 3 * Q ^ 10 := by
  rw [transverse, norm_smul, perp_norm, NormedSpace.norm_normalize hv,
    Real.norm_of_nonneg (by positivity), mul_one]


lemma wall_defect (hQ : 0 < Q) (hv : v ≠ 0) (U : Cell) :
    let A := U ⊔ wall Q v
    let B := U ⊔ wall Q (-v)
    A.width + B.width - U.width - (A ⊔ B).width ≤ 9 / Q ^ 190 := by
  let a := axial Q v
  let b := transverse Q v
  rw [wall_neg]
  have h := width_mono (defect_set U a b)
  simp only [width_add, width_seg] at h
  calc
    _ ≤ ‖a + b‖ + ‖a - b‖ - (‖a‖ + ‖a‖) := by
      unfold wall
      linarith only [h]
    _ ≤ ‖b‖ ^ 2 / ‖a‖ :=
      (le_div_iff₀ (by rw [show ‖a‖ = _ from axial_norm Q hv]; positivity)).mpr
        (defect_norm ..)
    _ = _ := by
      rw [transverse_norm Q hv, axial_norm Q hv]
      field_simp
      ring


lemma wall_width (hQ : 1 ≤ Q) (hv : v ≠ 0) (U : Cell) :
    (U ⊔ wall Q v).width - U.width ≤ 8 * Q ^ 210 := by
  let a := axial Q v
  let b := transverse Q v
  apply (sub_le_iff_le_add'.mpr (U.width_sup_le _)).trans
  apply ((seg (a + b)).width_sup_le (seg (a - b))).trans
  rw [width_seg, width_seg]
  have h10 : Q ^ 10 ≤ Q ^ 210 := pow_le_pow_right₀ hQ (by decide)
  linarith [norm_add_le a b, norm_sub_le a b, axial_norm Q hv, transverse_norm Q hv]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofExtrusion ===
section




open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K Y I : Type} [CommRing R] [Field K]

noncomputable section


def Full (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ y, ∃ i, a i = r y ∧ A i = coord y


def extrude (a : I → Pair) (d : Pair) : I ⊕ I → Pair :=
  Sum.elim a (fun i => a i + d)

lemma Regular.extrude {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {d : Pair} (hd : d.b < 0) :
    Regular r (extrude a d) (Sum.elim A A) :=
  h.join fun i y hy => .inr (by
    rw [Pair.add_b]
    exact (add_lt_of_neg_right _ hd).trans_le (h i y hy).le)

end

namespace Setup

variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

noncomputable section

private def E (d : Pair) : EReal :=
  S.cost r (extrude a d) (Sum.elim A A)

private def H (S : Setup R K) (Y : Type) [Fintype Y] (d : Pair) : ℝ :=
  Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t

private lemma H_wires {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) =
      S.cost r (fun p : Σ _ : Y, Unit => r p.1 + d) (fun p => coord p.1) := by
  rw [S.diagonal r (fun y (_ : Unit) => r y + d)]
  simp_rw [S.wire _ _ hd]
  simp [H, EReal.nsmul_eq_mul]

private lemma H_double {d : Pair} (hd : d.b < 0) :
    S.H Y (d + d) = S.H Y d + S.H Y d := by
  have e (x : ℝ) : (x + x)⁺ = x⁺ + x⁺ := by
    rw [← two_mul, ← two_mul]
    change max _ 0 = _ * max _ 0
    simpa only [mul_zero] using (mul_max_of_nonneg x 0 (by norm_num : (0 : ℝ) ≤ 2)).symm
  simp only [H, Pair.add_apply, e]
  have hi := integrable_pair_bose S.t hd
  rw [integral_add hi hi, mul_add]

private lemma E_zero : S.E r a A 0 = S.cost r a A := by
  apply le_antisymm
  · apply S.cost_mono_reindex
    rintro (i | i)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i, (add_zero _).symm, rfl⟩
  · exact S.cost_mono_reindex fun i => ⟨.inl i, rfl, rfl⟩

-- Lower bound by keeping the shifted coordinate taps.
private lemma H_le (h : Full r a A) {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) ≤ S.E r a A d := by
  rw [S.H_wires r hd]
  refine S.cost_mono_reindex fun p => ?_
  obtain ⟨i, hi, hi'⟩ := h p.1
  exact ⟨.inr i, congrArg (· + d) hi, hi'⟩

-- At zero base placements, this is also an upper bound:
-- all other taps are redundant.
private lemma E_collapsed {d : Pair} (hd : d.b < 0) :
    S.E 0 0 A d ≤ (↑(S.H Y d) : EReal) := by
  rw [S.H_wires 0 hd]
  apply S.cost_mono
  rintro (i | i)
  · exact Taps.lin _ (fun y => model_row _ _ _ y)
  · refine Taps.lin _ fun y => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, ()⟩, rfl, rfl⟩

private lemma halved {V : Type} [AddCommGroup V] [Module ℝ V] {x y z : V}
    (h : y + z = x + x) :
    (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
  rw [← smul_add, h, smul_add, ← add_smul]
  norm_num

private lemma half_cost (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) :
    S.cost ((1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) A ≤
      (↑(1 / 2 : ℝ) : EReal) * S.cost r₁ a₁ A + (↑(1 / 2 : ℝ) : EReal) * S.cost r₂ a₂ A :=
  S.law.press_convex (model r₁ a₁ A) r₁ r₂ a₁ a₂
    (by norm_num) (by norm_num) (by norm_num) 1

private lemma E_midpoint (d : Pair)
    (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) (d₁ d₂ : Pair)
    (hr : r₁ + r₂ = r + r) (ha : a₁ + a₂ = a + a) (hd : d₁ + d₂ = d + d) :
    S.E r a A d + S.E r a A d ≤ S.E r₁ a₁ A d₁ + S.E r₂ a₂ A d₂ := by
  have he : extrude a₁ d₁ + extrude a₂ d₂ = extrude a d + extrude a d := by
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i =>
      have h : a₁ i + a₂ i = a i + a i := congrFun ha i
      simp only [extrude, Pi.add_apply, Sum.elim_inr]
      rw [add_add_add_comm, h, hd, add_add_add_comm]
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := S.half_cost (Sum.elim A A) r₁ r₂ (extrude a₁ d₁) (extrude a₂ d₂)
  rw [halved hr, halved he] at h
  have eq (p : EReal) : (↑(1 / 2 : ℝ) : EReal) * p + (↑(1 / 2 : ℝ) : EReal) * p = p := by
    rw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr hh) (EReal.coe_nonneg.mpr hh),
      ← EReal.coe_add]
    norm_num
  have h' := add_le_add h h
  rw [add_add_add_comm, eq, eq] at h'
  exact h'

-- At the placements midway between doubled base (with shift zero)
-- and zero base with doubled shift, we get an upper bound
-- of H plus a constant.
private lemma E_bound {d : Pair} (hd : d.b < 0) :
    S.E r a A d + S.E r a A d ≤
      S.cost (r + r) (a + a) A + (↑(S.H Y d + S.H Y d) : EReal) := by
  rw [← S.H_double hd]
  apply (S.E_midpoint r a A d (r + r) 0 (a + a) 0 0 (d + d)
    (add_zero _) (add_zero _) (zero_add _)).trans
  rw [S.E_zero]
  exact add_le_add_right (S.E_collapsed A (add_neg hd hd)) _

private lemma cost_translate (d : Pair) :
    S.cost (fun y => r y + d) (fun i => a i + d) A = S.cost r a A :=
  S.law.model_translate ..

private lemma E_double (h : Full r a A) (d : Pair) :
    S.E r a A (d + d) + S.cost r a A = S.E r a A d + S.E r a A d := by
  apply le_antisymm
  · -- Add the second layer. Since the first layer is a translated
    -- copy of the complete initial list, the increment is bounded
    -- by the cost of adding the first layer.
    have inc := S.increment (fun y => r y + d) (fun i => a i + d) A
      (fun i => a i + d + d) A (model r (extrude a d) (Sum.elim A A)) Signal.var 1
      (fun y => by
        obtain ⟨i, hi, hi'⟩ := h y
        rw [← lin_coord y Signal.var]
        exact model_taps_of_mem ⟨.inr i, congrArg (· + d) hi, hi'⟩)
      (fun i => model_taps_of_mem ⟨.inr i, rfl, rfl⟩)
    have e : Sum.elim (fun i => a i + d) (fun i => a i + d + d) =
        fun k => extrude a d k + d := by funext k; cases k <;> rfl
    rw [model_addTaps, e, S.cost_translate, S.cost_translate] at inc
    refine le_trans (add_le_add_left (S.cost_mono_reindex ?_) _) inc
    rintro (i | i)
    · exact ⟨.inl (.inl i), rfl, rfl⟩
    · exact ⟨.inr i, add_assoc _ _ _, rfl⟩
  · rw [← S.E_zero r a A]
    exact S.E_midpoint r a A d r r a a (d + d) 0 rfl rfl (add_zero _)

private lemma bounded_doubles {α : Type} (f : α → ℝ) (b c : ℝ)
    (h : ∀ x, b ≤ f x ∧ f x ≤ c ∧ ∃ y, f y = f x + f x)
    (x : α) : f x = 0 := by
  have hu : BddAbove (Set.range f) := ⟨c, by rintro _ ⟨i, rfl⟩; exact (h i).2.1⟩
  have hl : BddBelow (Set.range f) := ⟨b, by rintro _ ⟨i, rfl⟩; exact (h i).1⟩
  have : Nonempty α := ⟨x⟩
  have hu' : ⨆ i, f i ≤ (⨆ i, f i) / 2 := by
    apply ciSup_le
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [le_ciSup hu j]
  have hl' : (⨅ i, f i) / 2 ≤ ⨅ i, f i := by
    apply le_ciInf
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [ciInf_le hl j]
  linarith [le_ciSup hu x, ciInf_le hl x]


lemma cost_extrude (hreg : Regular r a A) (h : Full r a A)
    {d : Pair} (hd : d.b < 0) :
    S.cost r (extrude a d) (Sum.elim A A) =
      S.cost r a A +
        (↑(Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨b, hb⟩ := S.exists_cost hreg
  have hreg' : Regular (r + r) (a + a) A := by
    intro i y hy
    rcases hreg i y hy with he | hlt
    · left
      simp [he]
    · exact .inr (add_lt_add hlt hlt)
  obtain ⟨c, hc⟩ := S.exists_cost hreg'
  choose f hf using fun x : {x : Pair // x.b < 0} =>
    show ∃ v : ℝ, S.E r a A x = v from S.exists_cost (hreg.extrude x.prop)
  change S.E r a A d = _ + (↑(S.H Y d) : EReal)
  rw [hb, ← EReal.coe_add, hf ⟨d, hd⟩, EReal.coe_eq_coe_iff, ← sub_eq_zero]
  refine bounded_doubles (fun x => f x - (b + S.H Y x)) (-b) (c / 2 - b) ?_ ⟨d, hd⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have lo := S.H_le r a A h x.prop
    rw [hf x, EReal.coe_le_coe_iff] at lo
    linarith
  · have hi := S.E_bound r a A x.prop
    rw [hf x, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    linarith
  · let y : {y : Pair // y.b < 0} := ⟨x.val + x.val, add_neg x.prop x.prop⟩
    refine ⟨y, ?_⟩
    have he := S.E_double r a A h x
    change S.E r a A y + _ = _ at he
    rw [hf y, hb, hf x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
    have he' : S.H Y y = S.H Y x + S.H Y x := S.H_double x.prop
    linarith

end
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Products ===
section





section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded


variable {R K L L' X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)

section
variable [Graded.Law] [Finite L] [Finite L'] [Finite X]

lemma press_comap (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).reindex _ _ e (.refl _) ?_
    (View.ext (fun _ _ _ => Iff.rfl)) ?_ (fun _ => rfl)
  · refine View.ext fun s l m => ?_
    simp only [View.rel_center, View.rel_comap, Equiv.apply_eq_iff_eq]
    rfl
  · intro l d
    simp only [table, entry, powers_comap]
    rfl

lemma press_empty [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V) := by
  let a : Graded K L Empty Empty := (empty R V).table P t 1
  have h : (fun l => a.coeff l 0) = 1 := by
    funext l
    simp [a, table, entry]
  have hn : a.coeff ≠ 0 := by
    intro hzero
    rw [hzero] at h
    exact zero_ne_one (congrFun h (Classical.arbitrary L))
  rw [← table_pressure, (Graded.Law.press P.price).finite a hn, h]
  rfl

lemma wire {t : ℝ} (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ) := by
  let T : Bose R Unit Unit := model (fun _ => r) (fun _ : Unit => a) (fun _ _ => 1)
  rw [← table_pressure]
  refine (Graded.Law.press P.price).wire (I := Unit) (T.table P t 1) () () ?_
    (div_neg_of_neg_of_pos (sub_neg.mpr h) ht) ?_
  · intro l d
    have htap : T.tap () = Signal.var () := by simp [T, model, Signal.lin]
    simp only [table, entry, Pi.one_apply, one_mul]
    rw [Finsupp.unique_single d.2, powers_single, htap, map_pow, series_var,
      MvPowerSeries.coeff_X_pow]
    simp [Finsupp.ext_iff, Unique.forall_iff]
  · intro d hd
    simp [table, score, T, model, Finsupp.sum_fintype, hd]
    ring

end



lemma series_comap (f : L' → L) (z : Signal R L X) (l : L') :
    series P l (Signal.comap f z) = series P (f l) z := rfl

section
variable (T : Bose R L X) (U : Bose R L' Y)

lemma powers_prod (i : T.I →₀ ℕ) (j : U.I →₀ ℕ) :
    (T.prod U).powers (i.sumElim j) =
      Signal.comap Prod.fst (Signal.rename Sum.inl (T.powers i)) *
      Signal.comap Prod.snd (Signal.rename Sum.inr (U.powers j)) := by
  simp only [powers, prod, Finsupp.prod_sumElim, map_finsuppProd, map_pow]
  rfl

private lemma score_prod (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).score t (Graded.split.symm (d, e)) = T.score t d + U.score t e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod, Finsupp.sum_sumElim]
  rw [add_sub_add_comm, add_div]
  rfl

variable [Finite X] [Finite Y] (w : BoseWeight K L X) (v : BoseWeight K L' Y)

private lemma entry_prod (l : L × L') (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).entry P (BoseWeight.prod w v) l (Graded.split.symm (d, e)) =
      T.entry P w l.1 d * U.entry P v l.2 e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, entry, powers_prod, map_mul, series_comap, series_rename,
    BoseWeight.prod, Pi.mul_apply, BoseWeight.comap_apply, BoseWeight.rename_apply]
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul ..

lemma table_prod :
    (T.prod U).table P t (BoseWeight.prod w v) =
      (T.table P t w).prod (U.table P t v) := by
  refine Graded.ext rfl (funext ?_) (funext ?_) ?_ (funext fun l => funext fun d => ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · apply AddMonoidHom.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp [Graded.prod, table]; exact score_prod (T := T) (U := U) t i j
  · obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp only [table, Graded.prod, entry_prod, AddEquiv.apply_symm_apply]

lemma press_prod [Graded.Law] [Finite L] [Finite L'] :
    (T.prod U).press P t (BoseWeight.prod w v) = T.press P t w + U.press P t v := by
  rw [← table_pressure, ← table_pressure, ← table_pressure, table_prod]
  exact (Graded.Law.press P.price).prod ..

end



section
variable [Finite X] [Finite Y] (T : Bose R L X) (r : Y → Pair)
  (w : BoseWeight K L X)

open scoped Classical in
private lemma entry_addRows (l : L) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).entry P (BoseWeight.rename Sum.inl w) l (splitRows.symm (d, n)) =
      T.entry P w l d * P.map (if n = 0 then 1 else 0) := by
  simp only [entry, splitRows_symm, powers_addRows, series_rename,
    BoseWeight.rename_apply, ← map_mul]
  simpa [MvPowerSeries.coeff_one] using!
    OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul d.1 n (w l * series P l (T.powers d.2)) 1

lemma press_addRows [Graded.Law] [Finite L] (ht : 0 < t) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  classical
  refine le_antisymm ?_ (press_mono P ht (T.embeds_addRows r) w)
  -- Reverse: discard positive degrees in new rows.
  refine press_le_pull P t T (T.addRows r) w _
    (fun e => (splitRows e).1) (fun _ e => if (splitRows e).2 = 0 then 1 else 0)
    le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    exact ⟨fun x hx => h.1 (.inl x) hx, h.2⟩
  · let := Fintype.ofFinite Y
    refine (View.pure_prod (s := Finset.univ)
      (T := fun y z => if (splitRows z.2).2 y = 0 then 1 else 0) ?_).congr (fun z => ?_)
    · intro y _
      apply View.Has.pure (s := (r y).site)
      intro _ _ h
      exact congrArg (fun n : ℕ => if n = 0 then (1 : R) else 0) (h.2.1 (.inr y) rfl)
    · simp only [Finset.prod_boole, Finset.mem_univ, true_implies,
        Finsupp.ext_iff, Finsupp.zero_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry_addRows, AddEquiv.apply_symm_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [score_addRows, AddEquiv.apply_symm_apply]
    by_cases hn : n = 0 <;> simp [hn]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftCost ===
section





section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded Slices


variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K)

lemma press_mono_same_rows [Graded.Law] [Finite L] [Finite X]
    {t : ℝ} (ht : 0 < t) {T U : Bose R L X} (h : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using press_mono P ht h w

variable (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)

private lemma shift_powers (e : T.I →₀ ℕ) :
    (T.shift z).powers e = Signal.shift z (T.powers e) := by
  simp only [powers, map_finsuppProd, map_pow]

private lemma shift_score (t : ℝ) (j : Y →₀ ℕ) :
    T.score t (splitRows.symm (0, j)) =
      -(j.sum fun y k => (k : ℝ) * (T.row (.inr y)).b) / t := by
  simp only [score, splitRows_symm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, Finsupp.sum_sumElim, Finsupp.sum_zero_index, zero_add, zero_sub]
  rfl


lemma shift_cost [Graded.Law] [Finite L] [Finite X] [Finite Y]
    [TopologicalSpace K] [DiscreteTopology K] {t : ℝ} (ht : 0 < t)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    {w v : BoseWeight K L (X ⊕ Y)}
    (hs : ∀ l p, HasShift (fun y => series P l (z y))
      (w l * series P l p) (v l * series P l (Signal.shift z p))) :
    (T.shift z).press P t v ≤ T.press P t w := by
  -- Freely add taps for the shifts.
  let U := T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))
  have hu : U.Embeds T id :=
    (Embeds.refl T).addTaps fun y => by rw [Signal.rename_id]; exact htap y
  refine le_trans ?_ (press_mono_same_rows P ht hu w)
  let req (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) :=
    splitTaps.symm (e + splitRows.symm (0, j), j)
  let m (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) : R :=
    ((splitRows e).2 + j).choose (splitRows e).2
  let branch l e j := U.entry P w l (req e j) * P.map (m e j)
  -- Single-copy coefficient identity.
  have he (l : L) (e : Deg (X ⊕ Y) T.I) :
      HasSum (branch l e) ((T.shift z).entry P v l e) := by
    obtain ⟨⟨d, k⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry, shift_powers]
    refine ((hs l (T.powers d.2)).coeff_formula d.1 k).congr_fun fun j => ?_
    simp only [branch, entry, req, m, AddEquiv.apply_symm_apply, ← map_add, Prod.mk_add_mk,
      add_zero, splitTaps_symm]
    simp only [U, splitRows_symm, powers_addTaps, map_natCast, map_mul, map_finsuppProd,
      map_pow, series_rename, mul_assoc]
  have hf l e := (he l e).summable.hasFiniteSupport_of_discreteTopology _
  refine press_le_branch P t U (T.shift z) w v req (fun d => (splitTaps d).2) (fun _ => m)
    le_rfl (by simp [req]) ?_ ?_ hf
    (fun l e => (he l e).tsum_eq.symm.trans (tsum_eq_finsum (hf l e))) ?_
  · -- Locality of requests
    intro s p q h
    simp only [View.rel_comap, seat_rel, req, splitTaps_symm, splitRows_symm,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, add_zero]
    constructor
    · rintro (x | y) hx
      · exact h.2.1 (.inl x) hx
      · exact congrArg₂ Nat.add (h.2.1 (.inr y) hx) (h.1.2 (.inr y) hx)
    · rintro (i | y) hi
      · exact h.2.2 i hi
      · exact h.1.2 (.inr y) hi
  · -- Multiplier splits over Y rows
    let := Fintype.ofFinite Y
    simp only [m, Finsupp.choose_fintype, Nat.cast_prod]
    refine View.pure_prod fun y _ => View.Has.pure (s := (T.row (.inr y)).site) ?_
    intro p q h
    exact congrArg₂ (fun k j : ℕ => ((k + j).choose k : R))
      (h.2.2.1 (.inr y) rfl) (h.2.1.2 (.inr y) rfl)
  · -- Extra tap and row scores cancel
    intro l e j _
    change T.score t e ≤ (T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename .inl (z y))).score t (splitTaps.symm (e + splitRows.symm (0, j), j))
    rw [score_addTaps, map_add, shift_score, neg_div, add_assoc, neg_add_cancel, add_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Presentation ===
section






namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor


def Word.congr {D D' : Type*} [AddCommMonoid D] [AddCommMonoid D']
    (g : D ≃+ D') (n : ℕ) (d : D) : Word n d ≃ Word n (g d) where
  toFun w := ⟨fun i => g (w i), by rw [← map_sum, w.sum_eq]⟩
  invFun w := ⟨fun i => g.symm (w i), by rw [← map_sum, w.sum_eq, g.symm_apply_apply]⟩
  left_inv _ := Word.ext fun _ => g.symm_apply_apply _
  right_inv _ := Word.ext fun _ => g.apply_symm_apply _

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)


theorem pressure_eq_of_cost_eq
    (g : Deg X I ≃ Deg Y J)
    (hc : ∀ n d, a.cost p n d = b.cost p n (g d))
    (hs : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  simp only [pressure, ne_eq, ← a.cost_eq_bot p, ← b.cost_eq_bot p, rate, hc, hs]
  exact iSup_congr fun _ => iSup_congr fun _ => by rw [← g.iSup_comp]

theorem pressure_reindex
    (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  refine pressure_eq_of_cost_eq p a b g.toEquiv (fun n d => ?_) hscore
  refine p.cost_equiv (.prodCongr (.piCongrRight fun _ => f) (Word.congr g n d)) ?_ ?_
  · rw [sectorView, sectorView, hl, hg]
    rfl
  · intro x
    simp only [sector, hcoeff]
    rfl

theorem pressure_label (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p := by
  exact pressure_le_of_cost_le rfl fun n _ _ =>
    p.cost_mono (View.prod_mono (View.pow_mono h n) le_rfl) _

theorem pressure_face
    (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p := by
  let b := { a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }
  refine pressure_le_of_cost_le (a := b) rfl (fun n _ d => ?_)
  have hs : b.sector n d = if w d = 0 then a.sector n d else 0 := by
    funext x
    simp only [sector, b, Finset.prod_ite_zero, ite_apply, Pi.zero_apply]
    by_cases h : ∏ i, a.coeff (x.1 i) (x.2 i) = 0
    · simp [h]
    have := Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      hw _ _ (Finset.prod_ne_zero_iff.mp h i hi))
    rw [← map_sum, x.2.sum_eq] at this
    split
    · rename_i h
      rw [ite_eq_left (this.mpr h)]
    · rename_i h
      rw [ite_eq_right (mt this.mp h)]
  rw [cost, cost, hs]
  split
  · exact le_rfl
  · rw [p.cost_zero]
    exact bot_le

theorem cost_finite [Subsingleton (Deg X I)] (n : ℕ) (d : Deg X I) :
    a.cost p n d = n • p.cost a.label.center (fun l => a.coeff l 0) := by
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0, Subsingleton.elim ..⟩⟩, fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  rw [← p.cost_tpow]
  refine p.cost_equiv (.prodUnique _ _) ?_ ?_
  · apply View.ext; intro s x y
    exact ⟨fun h => ⟨h, fun i => by rw [Subsingleton.elim x.2 y.2]; exact View.refl ..⟩,
      fun h => h.1⟩
  · intro x
    exact Finset.prod_congr rfl fun i _ => congrArg _ (Subsingleton.elim ..)

theorem pressure_finite [Subsingleton (Deg X I)] (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ) := by
  cases hc : p.cost a.label.center (fun l => a.coeff l 0) with
  | bot =>
    have hz := (p.cost_eq_bot_of_separates (View.separates_center _)).mp hc
    exfalso
    apply h
    funext l d
    rw [Subsingleton.elim d 0]
    exact congrFun hz l
  | coe x =>
    rw [WithBot.unbotD_coe]
    apply le_antisymm
    · refine pressure_le _ fun n hn d _ => ?_
      rw [Subsingleton.elim d 0, rate, cost_finite, hc, ← WithBot.coe_nsmul,
        WithBot.unbotD_coe, nsmul_eq_mul, map_zero, add_zero, mul_div_cancel_left₀]
      exact_mod_cast hn.ne'
    · apply a.le_pressure p Nat.zero_lt_one (d := 0)
      simp [cost_finite, hc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

lemma lift_unbotD {x : WithBot ℝ} (hx : x ≠ ⊥) : (↑(x.unbotD 0) : WithBot ℝ) = x := by
  lift x to ℝ using hx; rfl

namespace View

variable {S E : Type} [Zero S]

lemma rel_center_zero (V : View S E) (a b : E) :
    V.center.rel 0 a b ↔ a = b :=
  ⟨fun h => h.2 rfl, fun e => e ▸ V.center.refl ..⟩

lemma center_ext {V W : View S E}
    (h : ∀ s, s ≠ 0 → ∀ a b, V.rel s a b ↔ W.rel s a b) :
    V.center = W.center := by
  apply View.ext; intro s a b
  by_cases hs : s = 0
  · rw [hs, rel_center_zero, rel_center_zero]
  rw [rel_center, rel_center, h _ hs]

end View

namespace Price

variable {S E F K : Type} [Zero S] [Field K] {w : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price w v) [Finite E] [Finite F]

lemma cost_center_ne_bot [Nonempty E] (V : View S E) : p.cost V.center 1 ≠ ⊥ :=
  (p.cost_eq_bot_of_separates V.separates_center).not.mpr one_ne_zero

lemma coe_center [Nonempty E] (V : View S E) :
    (↑(p.center V) : WithBot ℝ) = p.cost V.center 1 :=
  lift_unbotD (p.cost_center_ne_bot V)

@[simp]
lemma center_center (V : View S E) : p.center V.center = p.center V := by
  simp [center]

lemma center_isEmpty [IsEmpty E] (V : View S E) : p.center V = 0 := by
  rw [center, show (1 : E → K) = 0 from Subsingleton.elim .., cost_zero, WithBot.unbotD_bot]

@[simp]
lemma center_bot : p.center (⊥ : View S E) = 0 := by
  cases isEmpty_or_nonempty E
  · exact p.center_isEmpty ⊥
  · simp [center, cost_atom_one]

lemma center_mono {V W : View S E} (h : V ≤ W) :
    p.center V ≤ p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  exact WithBot.unbotD_mono (p.cost_center_ne_bot V) (p.cost_mono (View.center_mono h) 1)

lemma center_nonneg (V : View S E) : 0 ≤ p.center V :=
  p.center_bot.symm.trans_le (p.center_mono bot_le)


lemma center_comap_le (V : View S E) (f : F → E) :
    p.center (V.comap f) ≤ p.center V := by
  cases isEmpty_or_nonempty F
  · rw [center_isEmpty]; exact p.center_nonneg V
  exact WithBot.unbotD_mono (p.cost_center_ne_bot _) (p.cost_center_comap V f 1)


lemma center_comap (V : View S E) (f : F → E) (hf : Function.Surjective f) :
    p.center (V.comap f) = p.center V := by
  refine le_antisymm (p.center_comap_le ..) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  simpa only [View.comap_comap, show f ∘ g = id from funext hg, View.comap_id]
    using p.center_comap_le (V.comap f) g

lemma center_comap_equiv (V : View S E) (f : F ≃ E) :
    p.center (V.comap f) = p.center V :=
  p.center_comap V f f.surjective

lemma center_congr {V : View S E} {W : View S F}
    (f : E → F) (hf : Function.Surjective f)
    (h : (W.comap f).center = V.center) : p.center V = p.center W := by
  rw [← center_center, ← h, center_center, center_comap _ _ _ hf]

lemma center_prod [Nonempty E] [Nonempty F] (V : View S E) (W : View S F) :
    p.center (V.prod W) = p.center V + p.center W := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, coe_center, View.center_prod, cost_prod_one]

lemma center_pi {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (V : ∀ i, View S (A i)) :
    p.center (View.pi V) = ∑ i, p.center (V i) := by
  rw [← WithBot.coe_eq_coe]
  simp only [WithBot.coe_sum, coe_center, View.center_pi, cost_pi_one]

lemma center_pow [Nonempty E] (V : View S E) (n : ℕ) :
    p.center (V.pow n) = n * p.center V := by
  simp [View.pow, center_pi]


lemma center_sup_le (V W : View S E) :
    p.center (V ⊔ W) ≤ p.center V + p.center W := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  rw [← center_prod]
  exact p.center_comap_le (V.prod W) (fun e => (e, e))

lemma center_finset_sup_le {ι : Type*} (t : Finset ι) (V : ι → View S E) :
    p.center (t.sup V) ≤ ∑ i ∈ t, p.center (V i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (p.center_sup_le ..).trans (by gcongr)

lemma center_join_le {ι : Type*} [Fintype ι] (V : ι → View S E) :
    p.center (View.join V) ≤ ∑ i, p.center (V i) := by
  rw [View.join_eq_sup]
  exact p.center_finset_sup_le _ _

variable [DecidableEq S]

lemma center_copies (E : Type) [Finite E] (s : Finset S) :
    p.center (View.copies s (id : E → E)) = w (insert 0 s) * Real.log (Nat.card E) := by
  cases isEmpty_or_nonempty E
  · simp [center_isEmpty]
  have e : (View.copies s (id : E → E)).center = View.copies (insert 0 s) id := by
    apply View.ext; intro _ _ _; simp only [View.rel_center, View.rel_copies, id_eq,
      Finset.mem_insert, or_imp]; exact and_comm
  rw [← WithBot.coe_eq_coe, coe_center, e, cost_copies p (Finset.insert_nonempty ..)]

lemma center_copies_le (s : Finset S) (x : E → F) :
    p.center (View.copies s x) ≤ w (insert 0 s) * Real.log (Nat.card F) := by
  rw [← p.center_copies]
  exact p.center_comap_le (View.copies s id) x

lemma center_copy_le (s : S) (x : E → F) :
    p.center (View.copy s x) ≤ w {0, s} * Real.log (Nat.card F) := by
  simpa only [View.copies_singleton] using p.center_copies_le {s} x


lemma center_copies_range (s : Finset S) {A : Type} (x : E → A) :
    p.center (View.copies s x) =
      w (insert 0 s) * Real.log (Nat.card (Set.range x)) := by
  rw [← p.center_copies,
    ← p.center_comap _ (Set.rangeFactorization x) Set.rangeFactorization_surjective]
  congr 1
  apply View.ext; intro _ _ _
  simp

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Comparison ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Topology

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L']

namespace Transform

variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}
    (p : PlanePrice v)

theorem cost_output (m n : ℕ) (e : Deg Y J) :
    m • b.cost p n e ≤ p.cost (T.dstView m n e) (T.output m n e) := by
  rw [cost, ← p.cost_tpow]
  refine le_trans (p.cost_mono T.sectorView_le _) ?_
  rw [p.cost_comap]
  refine le_of_eq (congrArg _ ?_)
  funext y
  by_cases h : y ∈ Set.range T.attach
  · obtain ⟨x, rfl⟩ := h
    rw [View.push_injective _ T.attach_injective, T.output_attach]
  · rw [View.push_of_notMem _ _ h]
    exact (not_ne_iff.mp (mt (T.mem_range_attach y) h)).symm

private theorem extraView_eq (m n : ℕ) (e : Deg Y J) :
    (T.extraLayout m n e).view =
      (((b.degreeView.pow n).comap Word.val).pow m).prod (View.atom T.s _) := by
  rw [← b.view_wordLayout]
  rfl

private theorem pure (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    ((a.sectorView (m * n) d).prod (T.extraLayout m n e).view).Pure
      (fun w => ∏ i, T.U (w.1.1 i) (w.1.2 i) (T.deg w.2 i) (w.2.2 i)) := by
  rw [T.extraView_eq]
  refine View.pure_prod (fun i _ =>
    T.hp.pull (f := fun w : Indices L (m * n) d × T.Extra m n e =>
      (w.1.1 i, w.1.2 i, T.deg w.2 i, w.2.2 i)) ?_)
  intro s x y h
  let j := finProdFinEquiv.symm i
  exact ⟨h.1.1 i, h.1.2 i, h.2.1 j.1 j.2, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩

theorem cost_piece [Finite L] (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    p.cost (T.dstView m n e) (T.piece m n e d) ≤ a.cost p (m * n) d := by
  classical
  let C : Subring K :=
    { carrier := {x | v x ≤ 1}
      zero_mem' := (map_zero v).trans_le zero_le_one
      one_mem' := (map_one v).le
      neg_mem' := fun h => (v.map_neg _).trans_le h
      add_mem' := fun h k => (p.ultra ..).trans (max_le h k)
      mul_mem' := fun h k =>
        (map_mul v _ _).trans_le ((mul_le_of_le_one_left (v.nonneg _) h).trans k) }
  let := Fintype.ofFinite (Indices L (m * n) d)
  refine p.cost_kernel_image (R := C) (fun _ => id) (f := fun x => T.f ∘ x.1) ?_
    ((T.pure m n d e).hom (T.φ.codRestrict C T.hv)) ?_
  · exact fun _ _ _ h i => T.hf (h.1 i)
  · intro y z
    rw [piece, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [term, Finset.prod_mul_distrib, ← map_prod]
    rfl

private theorem sites :
    ∃ S : Finset Plane, S.Nonempty ∧ ∀ m n e, (T.dstView m n e).supp ⊆ S := by
  have hfin := T.B.finite_supp.union (b.degreeView.finite_supp.union (Set.finite_singleton T.s))
  refine ⟨hfin.toFinset, ⟨T.s, hfin.mem_toFinset.mpr (Or.inr (Or.inr rfl))⟩, fun m n e => ?_⟩
  rw [Set.Finite.coe_toFinset, dstView, T.extraView_eq]
  exact (View.supp_prod ..).trans (Set.union_subset_union (View.supp_pow ..)
    ((View.supp_prod ..).trans (Set.union_subset_union
      ((View.supp_pow ..).trans ((View.supp_comap ..).trans (View.supp_pow ..)))
      (View.supp_atom ..))))

variable [Finite L]


theorem pick :
    ∃ w : ℝ, ∀ {m n : ℕ} (_ : 0 < m) (_ : 0 < n) {e} (_ : b.sector n e ≠ 0)
      (t : Finset (Deg X I)) (_ : t.Nonempty) (_ : ∀ d, T.Live m n e d → d ∈ t),
    ∃ d ∈ t, a.sector (m * n) d ≠ 0 ∧
      b.rate p n e - η - w * (Real.log t.card / (m * n : ℕ)) ≤ a.rate p (m * n) d := by
  obtain ⟨S, hS, hs⟩ := T.sites
  refine ⟨Flat.width S, ?_⟩
  intro m n hm hn e hb t hne ht
  have : Nonempty (t : Type) := ⟨⟨_, hne.choose_spec⟩⟩
  obtain ⟨⟨d, hd⟩, h⟩ := p.cost_exists_term hS (hs m n e) (fun d : t => T.piece m n e d)
  rw [Finset.sum_coe_sort, ← T.output_eq_sum t ht, Fintype.card_coe] at h
  have hcost := (T.cost_output p m n e).trans h
  rw [b.cost_eq p hn hb, ← WithBot.coe_nsmul, nsmul_eq_mul] at hcost
  have hp : T.piece m n e d ≠ 0 := by
    intro hz
    rw [hz, p.cost_zero, WithBot.bot_add, le_bot_iff] at hcost
    exact WithBot.coe_ne_bot hcost
  refine ⟨d, hd, (a.cost_lower_iff p (mul_pos hm hn) _).mp ?_⟩
  apply (WithBot.add_le_add_iff_right
    (WithBot.coe_ne_bot (a := Flat.width S * Real.log t.card))).mp
  refine le_trans ?_ (hcost.trans (add_le_add_left (T.cost_piece p m n d e) _))
  rw [← WithBot.coe_add, WithBot.coe_le_coe, mul_sub, ← mul_div_assoc,
    mul_div_cancel₀ _ (by positivity)]
  have hscore := T.score (T.live hp)
  rw [Nat.cast_mul] at hscore ⊢
  linarith only [hscore]

include T in
theorem pressure : b.pressure p ≤ a.pressure p + η := by
  classical
  refine pressure_le _ (fun n hn e hb => ?_)
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  obtain ⟨w, hpick⟩ := T.pick p
  obtain ⟨D, hD⟩ := T.bound e
  let t (m : ℕ) := Finset.Iic ((m * n) • D)
  have lim : Tendsto (fun m => (b.rate p n e - η) - w * (Real.log (t m).card / (m * n : ℕ)))
      atTop (𝓝 (b.rate p n e - η)) := by
    have hm : Tendsto (fun m => m * n) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hn) tendsto_id
    simpa only [Function.comp_apply, t, mul_zero, sub_zero] using
      (((count D).comp hm).const_mul w).const_sub (b.rate p n e - η)
  refine le_of_tendsto (EReal.tendsto_coe.mpr lim) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨d, _, ha, hle⟩ := hpick hm hn hb (t m) ⟨_, Finset.mem_Iic.mpr le_rfl⟩
    (fun d h => Finset.mem_Iic.mpr (hD m n d h))
  exact (EReal.coe_le_coe hle).trans (a.rate_le_pressure p (mul_pos hm hn) ha)

end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Wire ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (x : X) (i : I)

private noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)

private theorem diag_fst (k : ℕ) : (diag x i k).1 x = k := Finsupp.single_eq_same
private theorem diag_snd (k : ℕ) : (diag x i k).2 i = k := Finsupp.single_eq_same

variable [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)

include hcoeff

omit [Subsingleton L] [Nonempty L] in
private theorem on_diag {n : ℕ} {d : Deg X I} {z}
    (h : a.sector n d z ≠ 0) :
    (∀ j, diag x i ((z.2 j).1 x) = z.2 j) ∧
    diag x i (∑ j, (z.2 j).1 x) = d := by
  have hd (j) : diag x i ((z.2 j).1 x) = z.2 j := by
    have ne := Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ j)
    rw [hcoeff] at ne
    refine Prod.ext (Finsupp.ext (fun y => ?_)) (Finsupp.ext (fun l => ?_))
    · rw [Subsingleton.elim y x, diag_fst]
    · rw [Subsingleton.elim l i, diag_snd]
      exact by_contra fun h => ne (ite_eq_right h)
  exact ⟨hd, by simp [map_sum, hd]⟩

private theorem cost_wire {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a.cost p n (diag x i k) = ↑(‖a.tap i - a.row x‖ * Real.log (Nat.card (Word n k))) := by
  classical
  let F (u : Word n k) : (Fin n → L) × Word n (diag x i k) :=
    (fun _ => Classical.ofNonempty, ⟨fun j => diag x i (u j), by rw [← map_sum, u.sum_eq]⟩)
  have fx (u) (j) : ((F u).2 j).1 x = u j := diag_fst x i _
  have fi (u) (j) : ((F u).2 j).2 i = u j := diag_snd x i _
  have inj : Function.Injective F :=
    fun u w h => Word.ext (fun j => by rw [← fx u, ← fx w, h])
  have he : a.sector n (diag x i k) = View.push F 1 := by
    funext z
    by_cases hr : z ∈ Set.range F
    · obtain ⟨u, rfl⟩ := hr
      rw [View.push_injective _ inj]
      simp [sector, hcoeff, fx, fi]
    · rw [View.push_of_notMem _ _ hr]
      by_contra hz
      obtain ⟨hd, ht⟩ := on_diag a x i hcoeff hz
      have hk : ∑ j, (z.2 j).1 x = k := by rw [← diag_fst x i (∑ j, (z.2 j).1 x), ht, diag_fst]
      exact hr ⟨⟨_, hk⟩, Prod.ext (Subsingleton.elim ..) (Word.ext hd)⟩
  have hv : (a.sectorView n (diag x i k)).comap F = View.copies {a.tap i, a.row x} id := by
    apply View.ext; intro s u w
    rw [View.rel_copies, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h hmem
      apply Word.ext
      intro j
      rcases hmem with ht | hr
      · exact (fi _ _).symm.trans (((h.2 j).2 i ht).trans (fi _ _))
      · exact (fx _ _).symm.trans (((h.2 j).1 x hr).trans (fx _ _))
    · intro h
      change (_ → u = w) at h
      refine ⟨fun _ => View.refl .., fun _ => ⟨fun y he => ?_, fun l he => ?_⟩⟩
      · rw [Subsingleton.elim y x] at he
        rw [h (.inr he)]
      · rw [Subsingleton.elim l i] at he
        rw [h (.inl he)]
  have : Nonempty (Word n k) := (Nat.card_pos_iff.mp (Word.card_pos hn k)).1
  rw [cost, he, ← p.cost_comap, hv, p.cost_copies (by simp), Flat.Cap.width_pair, dist_eq_norm]

theorem pressure_wire {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ) := by
  let r := ‖a.tap i - a.row x‖
  have hr : 0 ≤ r := norm_nonneg _
  have rate_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
      a.rate p n (diag x i k) = (r * Real.log (Nat.card (Word n k)) + b * k) / n := by
    rw [rate, cost_wire p a x i hcoeff hn, WithBot.unbotD_coe,
      hscore _ (by rw [diag_fst, diag_snd]), diag_fst]
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hs
    rw [← (on_diag a x i hcoeff hz).2, rate_eq hn]
    exact EReal.coe_le_coe ((Word.wire_le_iff hr hb).mp le_rfl n hn _)
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := EReal.exists_between_coe_real h
    refine hz'.not_ge (EReal.coe_le_coe ((Word.wire_le_iff hr hb).mpr (fun n hn k => ?_)))
    rw [← rate_eq hn, ← EReal.coe_le_coe_iff]
    refine (a.rate_le_pressure p hn ?_).trans hz.le
    rw [ne_eq, ← a.cost_eq_bot p, cost_wire p a x i hcoeff hn]
    exact WithBot.coe_ne_bot

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can ===
section




section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

variable {S T : State} {A B : Type} {ε δ : ℝ}
variable {P : (T : State) → Hom S T → (T.E → A) → Prop}
variable {Q : (T : State) → Hom S T → (T.E → B) → Prop}

theorem Can.mono (h : Can S ε P) (hε : ε ≤ δ) : Can S δ P := by
  obtain ⟨T, f, hb, hx⟩ := h
  exact ⟨T, f, hb.mono hε, hx⟩

theorem Can.pure (x : S.E → A) (hε : 0 ≤ ε)
    (hx : ∀ T f, P T f (x ∘ f)) : Can S ε P :=
  ⟨S, .id S, (Born.refl S).mono hε, x, hx⟩

theorem Can.bind {budget : ℝ} (h : Can S ε P) (δ : ℝ) (hδ : ε + δ ≤ budget)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T δ (fun U g => Q U (f.trans g))) : Can S budget Q := by
  obtain ⟨T, f, hb, x, hx⟩ := h
  obtain ⟨U, g, hb', y, hy⟩ := k T f x hx
  exact ⟨U, f.trans g, (hb.trans hb').mono hδ, y, hy⟩


theorem Can.thenDo (h : Can S ε P)
    (k : ∀ T (f : Hom S T) (x : T.E → A),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Can T (δ - ε) (fun U g => Q U (f.trans g))) : Can S δ Q :=
  h.bind _ (by linarith) k


theorem Can.map (h : Can S ε P) (φ : S.E → A → B)
    (k : ∀ T f x, P T f x → Q T f (fun t => φ (f t) (x t))) :
    Can S ε Q := by
  refine h.thenDo ?_
  intro T f x hx
  exact .pure (fun t => φ (f t) (x t)) (by simp)
    fun U g => k U (f.trans g) (x ∘ g) (hx U g)

theorem Can.weaken {P' : (T : State) → Hom S T → (T.E → A) → Prop}
    (h : Can S ε P) (k : ∀ T f x, P T f x → P' T f x) :
    Can S ε P' :=
  h.map (fun _ x => x) k


theorem Can.push (h : Can S ε P) (g : Hom S T) :
    Can T ε (fun U i => P U (g.trans i)) := by
  obtain ⟨U, f, hb, x, hx⟩ := h
  obtain ⟨V, j, i, sq⟩ := Square.exists_of_surjective g hb.surj
  have comm : f.trans j = g.trans i := Hom.ext sq.comm
  refine ⟨V, i, hb.push sq, x ∘ j, ?_⟩
  intro W k
  change P W ((g.trans i).trans k) _
  rw [← comm]
  exact hx W (j.trans k)

theorem Can.prod (h : Can S ε P) (k : Can S δ Q) :
    Can S (ε + δ) fun U f (z : U.E → A × B) =>
      P U f (fun t => (z t).1) ∧ Q U f (fun t => (z t).2) := by
  refine h.bind δ le_rfl ?_
  intro T f x hx
  refine (k.push f).map (fun t y => (x t, y)) ?_
  intro U g y hy
  exact ⟨hx U g, hy⟩

theorem Can.pi {ι : Type} [Fintype ι] {A : ι → Type} {ε : ι → ℝ}
    {P : (i : ι) → (T : State) → Hom S T → (T.E → A i) → Prop}
    (h : ∀ i, Can S (ε i) (P i)) :
    Can S (∑ i, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i, P i T f (fun t => x t i) := by
  classical
  have : ∀ i, Nonempty (A i) := by
    intro i
    obtain ⟨T, _, _, x, _⟩ := h i
    exact T.nonempty.map x
  suffices h' : ∀ s : Finset ι, Can S (∑ i ∈ s, ε i) fun T f (x : T.E → ∀ i, A i) =>
      ∀ i ∈ s, P i T f (fun t => x t i) from
    (h' Finset.univ).weaken fun _ _ _ hx i => hx i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact .pure (fun _ i => Classical.choice (this i)) (by simp) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i).prod ih).map (fun _ z => Function.update z.2 i z.1) ?_
    rintro T f x ⟨hx, hy⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa using hx
    · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hjs hi)] using hy j hjs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {b ε : ℝ}




def State.more (S : State) (V : View Plane S.E) : State :=
  State.mk S.E (S.view ⊔ V)


def State.add (S : State) (V : View Plane S.E) : Hom S (S.more V) :=
  ⟨id, fun _ _ _ h => ⟨h.1.1, h.2⟩⟩


def Hom.more (f : Hom S T) (V : View Plane S.E) :
    Hom (S.more V) (T.more (V.comap f)) := by
  refine ⟨f, ?_⟩
  intro s x y h
  have h' := f.rel (x := x) (y := y) (s := s) ⟨h.1.1, h.2⟩
  exact ⟨⟨h'.1, h.1.2⟩, h'.2⟩

theorem Square.more (f : Hom S T) (V : View Plane S.E) :
    Square f (S.add V) (T.add _) (f.more V) where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel h₁ h₂ := ⟨⟨h₁.1, h₂.1.2⟩, h₁.2⟩

theorem Nominal.more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E) :
    Nominal (f.more V) b ε :=
  h.push (Square.more ..)

theorem Born.more {f : Hom S T} (h : Born f ε) (V : View Plane S.E) :
    Born (f.more V) ε :=
  h.push (Square.more ..)

theorem Nominal.interval_more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center (T.view ⊔ V.comap f) - p.center (S.view ⊔ V) ∈ Set.Icc b (b + ε) :=
  (h.more V).interval p



variable {X : Type} [Finite X] [Nonempty X]


def State.fresh (S : State) (V : View Plane (S.E × X)) : State :=
  State.mk (S.E × X) (S.view.comap Prod.fst ⊔ V)


def Hom.fresh (S : State) (V : View Plane (S.E × X)) : Hom S (S.fresh V) :=
  ⟨Prod.fst, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Prod.fst (h.2 he)⟩⟩

theorem Hom.surjective_fresh (S : State) (V : View Plane (S.E × X)) :
    Function.Surjective (fresh S V) :=
  Prod.fst_surjective


theorem Nominal.fresh {V : View Plane (S.E × X)}
    (h : ∀ (T) (f : Hom S T) ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center (T.view.comap Prod.fst ⊔ V.comap (fun x => (f x.1, x.2))) -
        p.center T.view ∈ Set.Icc b (b + ε)) :
    Nominal (.fresh S V) b ε := by
  refine .of_exists ?_
  intro T f
  let r (x : T.E × X) := (f x.1, x.2)
  let W := V.comap r
  let g := Hom.fresh T W
  let j : Hom (S.fresh V) (T.fresh W) := ⟨r, by
    intro s x y hxy
    exact ⟨⟨(f.rel (g.rel hxy)).1, hxy.1.2⟩, fun he => congrArg r (hxy.2 he)⟩⟩
  refine ⟨_, j, g, ⟨fun _ => rfl, ?_, ?_⟩, h T f⟩
  · intro x y hxy
    exact ⟨(y, x.2), Prod.ext hxy.symm rfl, rfl⟩
  · intro s x y hj hg
    refine ⟨⟨hg.1, hj.1.2⟩, fun he => ?_⟩
    exact Prod.ext (hg.2 he) (congrArg (Prod.snd : S.E × X → X) (hj.2 he))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Rank ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X : Type} [Field K]

open TensorClass

namespace Point

variable (φ : Point K S)

lemma res {x y} (h : x.Res y) : φ y ≤ φ x := φ.2.res h

def toMonoid : Obj K S →*₀ ℝ where
  toFun := φ
  map_mul' := φ.2.mul
  map_zero' := φ.2.zero
  map_one' := φ.2.one

lemma mul (x y) : φ (x*y) = φ x * φ y := φ.2.mul x y

lemma pow (x) (n : ℕ) : φ (x^n) = φ x ^ n := map_pow φ.toMonoid x n

lemma nonneg (x) : 0 ≤ φ x := φ.2.nonneg x

lemma one_le {x} (h : x ≠ 0) : 1 ≤ φ x := by rw [← φ.2.one]; exact φ.res (.one h)

lemma pos {x} (h : x ≠ 0) : 0 < φ x := lt_of_lt_of_le zero_lt_one (φ.one_le h)

variable [Finite S] [Nonempty S]

lemma exists_value : ∃ f : TensorClass K S →+* ℝ, (∀ x, f (tensorClass x) = φ x) := by
  obtain ⟨g,h,_⟩ := (point_iff TensorClass.ops _).mp φ.2
  exact ⟨NNReal.toRealHom.comp g, fun x => (h x).symm⟩

def value : TensorClass K S →+* ℝ := φ.exists_value.choose

lemma value_tensorClass (x) : φ.value (tensorClass x) = φ x := φ.exists_value.choose_spec _

lemma monotone : Monotone φ.value := by
  intro x y
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  rw [value_tensorClass,value_tensorClass,tensorClass_le]
  exact φ.res

lemma diag (X : Type) [Fintype X] :
    φ (Raw.label K id X).obj = Fintype.card X := by
  rw [← value_tensorClass,TensorClass.diag,map_natCast]

lemma bit : φ (coin K S) = 2 := by
  rw [coin, φ.diag]; norm_num

end Point

variable [Finite S] [Nonempty S]

lemma tensorClass_le_sum [Finite X] (L : Layout S X) (t : X → K) [Fintype J] (x : J → TensorClass K S) :
    tensorClass (Raw.of L t).obj ≤ ∑ j, x j ↔
      ∃ u : J → X → K, t = ∑ j, u j ∧ ∀ j, tensorClass (Raw.of L (u j)).obj ≤ x j := by
  open scoped Pointwise in
    change t ∈ down L (∑ j, x j) ↔ _
  rw [down_sum, Set.mem_fintype_sum]
  exact exists_congr fun u => by rw [exists_prop, and_comm, eq_comm]; rfl

lemma tensorClass_le_card {x : TensorClass K S} (m n : ℕ) (h : m ≤ n) (hx : x ≤ m) : x ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_trans hx (le_add_of_nonneg_right (TensorClass.nonneg _))

lemma exists_nat_bound (x : TensorClass K S) : ∃ n : ℕ, x ≤ n := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact ⟨0, by rw [z, tensorClass_zero,Nat.cast_zero]⟩
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := (Raw.exists_ne z).nonempty
  refine ⟨Fintype.card r.X, ?_⟩
  rw [← diag,tensorClass_le]
  exact r.format id (by simp)

lemma rank_iff (x : Obj K S) (n : ℕ) : tensorRank x ≤ n ↔ tensorClass x ≤ n := by
  simp only [tensorRank,← tensorClass_le,diag_fin]
  have ne : {n : ℕ | tensorClass x ≤ n}.Nonempty := exists_nat_bound (tensorClass x)
  exact ⟨fun h => tensorClass_le_card _ _ h (Nat.sInf_mem ne), fun h => Nat.sInf_le h⟩

lemma Point.le_rank (φ : Point K S) (x) : φ x ≤ tensorRank x := by
  simpa only [Point.value_tensorClass,map_natCast] using φ.monotone ((rank_iff x _).mp le_rfl)

theorem rankBounds : RankBounds := by
  intro K S _ _ _
  exact {
    zero := Nat.eq_zero_of_le_zero ((rank_iff ..).mpr (by rw [tensorClass_zero,Nat.cast_zero]))
    res := fun x n => by rw [rank_iff,← tensorClass_le,diag_fin]
    decomp := by
      intro X _ L t n
      simpa only [rank_iff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_one, pure_iff] using tensorClass_le_sum L t (fun _ : Fin n => 1)
    bounds := fun φ x => ⟨φ.one_le,φ.le_rank x⟩
    pure := by
      intro φ X _ L t ht hne
      rw [← Point.value_tensorClass, pure_tensorClass L t ht hne,map_one]
  }

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Packing ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y Z : Type} [Field K]

namespace Copy



section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
  {x : X → K} {y : Y → K}

lemma lot_equiv (e : X ≃ Y) (he : L.Local M e) (h : ∀ i, x i = y (e i)) :
    lot L x = lot M y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma res_pull {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull x hf

lemma res_mask {f : Y → X} (hf : M.Local L f) {m : Y → K}
    (hm : M.Pure m) (h : ∀ j, y j = x (f j) * m j) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm

lemma res_sum [Fintype Z] {N : Layout S Z}
    {f : Y × Z → X} (hf : (M.prod N).Local L f)
    (h : ∀ j, y j = ∑ z, x (f (j,z))) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  change L.Res x M _
  simpa only [mul_one] using Layout.res_pull_contract x hf ((M.prod N).pure_const 1)

end


lemma dep_relay [Finite X] [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)] (t : X → K)
    (L M : Layout S X)
    (c : ∀ i, X → Y i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) (Y i)).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) (Y i)
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

lemma Fits.relay [Finite X] [Fintype I] {D : I → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S} {r} {t : X → K} {L M : Layout S X} (h : Fits p (lot L t) r)
    (c : ∀ i, X → D i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    Fits p (lot M t) (r + ∑ i, p.d (a i) (b i) * bits (D i)) :=
  (h.mul (Fits.prod (fun _ _ => (p.edge ..).le))).res
    (dep_relay t _ _ c a b hold hnew hsep)

section legs
variable {D : I → Type}

lemma legs_at (x : I → S) (i : I) : (legs D x).At (x i) (fun u => u i) :=
  fun _ _ h => h i rfl

lemma legs_supp {x : I → S} {s : Set S} (h : ∀ i, x i ∈ s) : (legs D x).supp ⊆ s := by
  rintro z ⟨_,_,g⟩
  by_contra n
  exact g (fun i e => (n (e ▸ h i)).elim)

lemma legs_map (x : I → S) (f : S → T) :
    (legs D x).map f = legs D (f ∘ x) := by simp [legs]

lemma Fits.move [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {x : I → S} {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S} {r} {t : (∀ i, D i) → K}
    (h : Fits p (lot (legs D x) t) r) (y : I → S) :
    Fits p (lot (legs D y) t) (r + ∑ i, p.d (y i) (x i) * bits (D i)) :=
  h.relay _ y x (legs_at _) (legs_at _) (fun _ _ => funext)

end legs

end Copy

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Convex ===
section




section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}

namespace Price

theorem convexOn_cost (p : PlanePrice v) (V : View S X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V.map f) T).unbotD 0) := by
  simp only [cost_map]
  exact p.convexOn_real ..

theorem cost_translation (p : PlanePrice v) (V : View Plane X) (T : X → K) (z : Plane) :
    p.cost (V.map (· + z)) T = p.cost V T := by
  rw [cost_map, p.val_translation]
  rfl


theorem cost_convex (p : PlanePrice v) (V : View S X) (T : X → K)
    (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p.cost (V.map (a • f + b • g)) T ≤
      scaleBot a (p.cost (V.map f) T) + scaleBot b (p.cost (V.map g) T) := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h]
  simp only [p.val_eq_real _ h, scaleBot_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact (p.convexOn_real ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end Price

theorem ColdPrice.cost_map_add_le (p : ColdPrice K) (V : View S X) (T : X → K)
    (f g : S → Plane) :
    p.cost (V.map (f + g)) T ≤ p.cost (V.map f) T + p.cost (V.map g) T := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  rw [← scaleBot_le_scaleBot h, ← p.cost_hom _ T h, scaleBot_add, View.map_map]
  simpa only [← smul_add] using! p.cost_convex V T f g h.le h.le (by norm_num)

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofBox ===
section




noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]


def box : List Pair → Set Pair
  | [] => {0}
  | d :: l => box l ∪ (· + d) '' box l

instance box_finite (l : List Pair) : Finite (box l) := by
  change Set.Finite (box l)
  induction l with
  | nil => exact Set.finite_singleton _
  | cons _ _ ih => exact ih.union (ih.image _)

lemma box_cons_left {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x ∈ box (d :: l) := by rw [box]; exact .inl hx

lemma box_cons_right {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x + d ∈ box (d :: l) := by rw [box]; exact .inr ⟨_, hx, rfl⟩

lemma zero_box (l : List Pair) : 0 ∈ box l := by
  induction l with
  | nil => simp [box]
  | cons _ _ ih => exact box_cons_left ih _

instance box_nonempty (l : List Pair) : Nonempty (box l) :=
  ⟨⟨0, zero_box l⟩⟩

lemma Below.add {a b c d : Pair} (h : Below a b) (h' : Below c d) :
    Below (a + c) (b + d) := by
  rcases h with rfl | h
  · rcases h' with rfl | h'
    · exact .refl _
    · exact .inr (add_lt_add_right h' _)
  · exact .inr (add_lt_add_of_lt_of_le h h'.le)

lemma box_below {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
    {x : Pair} (hx : x ∈ box l) : Below x 0 := by
  induction l generalizing x with
  | nil => exact .inl (by simpa [box] using hx)
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact ih hl.2 hx
    · simpa using (ih hl.2 hy).add (show Below d 0 from .inr hl.1)

lemma box_le {l : List Pair} {x : Pair} (hx : x ∈ box l) (p : Plane) :
    x p ≤ hinges l p := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = 0 := by simpa [box] using hx
    simp
  | cons d l ih =>
    rw [hinges_cons, PL.add_apply, add_comm]
    change _ ≤ _ + (d p)⁺
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact (ih hx).trans (le_add_of_nonneg_right (posPart_nonneg _))
    · rw [Pair.add_apply]
      exact add_le_add (ih hy) (le_max_left ..)

lemma box_greedy (l : List Pair) (p : Plane) :
    ∃ x ∈ box l, x p = hinges l p ∧
      ∀ d ∈ l, x + (if d p ≤ 0 then d else -d) ∈ box l := by
  induction l with
  | nil => exact ⟨0, zero_box _, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨x, hx, he, ht⟩ := ih
    have eq : hinges (d :: l) p = x p + max (d p) 0 := by
      rw [hinges_cons, PL.add_apply, he, add_comm]
      rfl
    by_cases hd : d p ≤ 0
    · refine ⟨x, box_cons_left hx _, by rw [eq, max_eq_right hd, add_zero], ?_⟩
      rw [List.forall_mem_cons, ite_eq_left hd]
      exact ⟨box_cons_right hx _, fun e h => box_cons_left (ht e h) _⟩
    · refine ⟨x + d, box_cons_right hx _, ?_, ?_⟩
      · rw [Pair.add_apply, eq, max_eq_left (le_of_not_ge hd)]
      · rw [List.forall_mem_cons, ite_eq_right hd, add_neg_cancel_right]
        refine ⟨box_cons_left hx _, fun e h => ?_⟩
        rw [add_right_comm]
        exact box_cons_right (ht e h) _


def boxed (a : I → Pair) (l : List Pair) : I × box l → Pair :=
  fun ix => a ix.1 + ix.2

lemma Below.boxed {a b : Pair} (h : Below a b) {l : List Pair}
    (hl : ∀ d ∈ l, d.b < 0) (x : box l) : Below (a + x) b := by
  simpa using h.add (box_below hl x.prop)

lemma Regular.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    Regular r (boxed a l) (fun ix => A ix.1) :=
  fun ix y hy => (h ix.1 y hy).boxed hl ix.2

lemma Full.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Full r a A) (l : List Pair) :
    Full r (boxed a l) (fun ix => A ix.1) := by
  intro y
  obtain ⟨i, hi, hi'⟩ := h y
  exact ⟨(i, ⟨0, zero_box l⟩), (add_zero _).trans hi, hi'⟩

namespace Setup

variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

private lemma box_step (l : List Pair) (d : Pair) :
    S.cost r (boxed a (d :: l)) (fun ix => A ix.1) =
      S.cost r (extrude (boxed a l) d)
        (Sum.elim (fun ix => A ix.1) (fun ix => A ix.1)) := by
  apply le_antisymm <;> apply S.cost_mono_reindex
  · rintro ⟨i, x, hx⟩
    have hx' := hx
    rw [box] at hx'
    rcases hx' with hn | ⟨y, hy, rfl⟩
    · exact ⟨.inl (i, ⟨x, hn⟩), rfl, rfl⟩
    · exact ⟨.inr (i, ⟨y, hy⟩), add_assoc _ _ _, rfl⟩
  · rintro (⟨i, x, hx⟩ | ⟨i, x, hx⟩)
    · exact ⟨(i, ⟨_, box_cons_left hx _⟩), rfl, rfl⟩
    · exact ⟨(i, ⟨_, box_cons_right hx _⟩), (add_assoc _ _ _).symm, rfl⟩

lemma cost_boxed (hreg : Regular r a A) (h : Full r a A)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.cost r (boxed a l) (fun ix => A ix.1) =
      S.cost r a A + (↑(Fintype.card Y * ∫ p, hinges l p ∂bose S.t) : EReal) := by
  induction l with
  | nil =>
    simp only [hinges_nil, PL.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
    apply le_antisymm <;> apply S.cost_mono_reindex
    · rintro ⟨i, x, hx⟩
      obtain rfl : x = 0 := by simpa [box] using hx
      exact ⟨i, (add_zero _).symm, rfl⟩
    · exact fun i => ⟨(i, ⟨0, zero_box _⟩), add_zero _, rfl⟩
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have eq : (fun p => hinges (d :: l) p) = fun p => hinges l p + (d p)⁺ :=
      funext fun p => by rw [hinges_cons, PL.add_apply, add_comm]; rfl
    rw [box_step, cost_extrude _ _ _ _ (hreg.boxed hl.2) (h.boxed l) hl.1,
      ih hl.2, eq, integral_add (integrable_hinges hl.2 S.t) (integrable_pair_bose S.t hl.1),
      mul_add, EReal.coe_add, add_assoc]

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Affine ===
section





section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded


variable {R K L X Y I : Type} [CommRing R] [Field K] [Fintype Y] [Finite I]
  (P : Pricing R K) (t : ℝ)



section
variable [Graded.Law] [Finite L] [Finite X] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma add_model_eq (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, press_comap, press_prod]

lemma affine_lower (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w) := by
  rw [← add_model_eq]
  let p (i : I) : Signal R L (X ⊕ Y) := Signal.lin (A i) (fun y => Signal.var (.inr y))
  let u : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have h (x) : u (.inl x) = 0 := rfl
  refine press_face P t ((T.addRows r).addTaps a (fun i => p i + Signal.rename Sum.inl (z i)))
    u (Sum.elim (fun _ => 0) (fun _ => -1)) (((T.addRows r).addTaps a p).tap) ?_
    (fun l => IsFace.rename_zero h (w l))
  rintro l (j | i)
  · exact face_rename P l h (T.tap j)
  · change IsFace u (-1) (series P l (p i + Signal.rename Sum.inl (z i))) (series P l (p i))
    have hp : IsFace u (-1) (series P l (p i)) (series P l (p i)) :=
      face_lin P l (A i) (f := Sum.inr) (fun _ => rfl)
    rw [map_add]
    simpa using hp.add ((face_rename P l h (z i)).zero_lower (by norm_num))

end



variable (r : Y → Pair) (a : I → Pair) (A : I → Y → R)


private lemma model_support (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) (b : ℝ) :
    Finsupp.weight (fun _ => b) d.1 = Finsupp.weight (fun _ => b) d.2 := by
  let T := model r a A
  apply sub_eq_zero.mp
  refine (entry_face P T (fun _ => b) (fun _ => b) T.tap (u := 1) (v := 1)
    ?_ (fun _ => .one _) l d).weight_zero hd
  exact fun _ i => face_lin P _ (A i) (f := id) (fun _ => rfl)

private lemma score_translation (s : Pair) (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) :
    (model (fun y => r y + s) (fun i => a i + s) A).score t d =
      (model r a A).score t d := by
  have h := model_support P r a A l d hd s.b
  simp only [Finsupp.weight_apply, nsmul_eq_mul] at h
  simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, model, Pair.add_b, mul_add,
    Finsupp.sum_add]
  rw [h, add_sub_add_right_eq_sub]

lemma model_translate [Graded.Law] (s : Pair) :
    (model (fun y => r y + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t := by
  -- First translate in space alone.
  let f (p : Pair) : Pair := ⟨p.site + s.site, p.b⟩
  let U := model (f ∘ r) (f ∘ a) A
  have hu : U.press P t = (model r a A).press P t := by
    rw [← table_pressure, ← table_pressure]
    exact (Graded.Law.press P.price).translate ((model r a A).table P t 1) s.site
  rw [← hu]
  -- Now translate intercepts; costs agree since scores agree on support.
  apply le_antisymm
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).le
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).ge

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Substitute ===
section




section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Slices

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite X]
  (P : Pricing R K) {t : ℝ}



open MvPolynomial in

private lemma slice_polynomial (z : Y → Signal K L X) (l : L) (p : MvPolynomial (X ⊕ Y) K) :
    ∃ q, embed q = (p : MvPowerSeries (X ⊕ Y) K) ∧
      embed (translate (fun y => (z y l : MvPowerSeries X K)) q) =
        ↑(aeval (fun i => Signal.shiftVar z i l) p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨C (MvPowerSeries.C x), ?_⟩
    rw [translate_C, embed_C, MvPowerSeries.rename_C, aeval_C]
    exact ⟨(coe_C _).symm, (coe_C _).symm⟩

  | add _ _ ih ih' =>
    obtain ⟨q, hq, ht⟩ := ih
    obtain ⟨q', hq', ht'⟩ := ih'
    exact ⟨q + q', by simp only [map_add, coe_add, hq, ht, hq', ht', and_self]⟩
  | mul_X _ i ih =>
    obtain ⟨q, hq, ht⟩ := ih
    rw [map_mul, aeval_X, coe_mul, coe_mul, coe_X]
    rcases i with x | y
    · exact ⟨q * C (MvPowerSeries.X x), by
        simp [hq, ht, embed_C, Signal.shiftVar, Signal.var_apply]⟩
    · refine ⟨q * MvPolynomial.X y, ?_⟩
      simp [hq, ht, embed_X, embed_C, Signal.shiftVar, Signal.var_apply,
        Signal.rename_apply, MvPowerSeries.rename_coe, add_comm]

variable [Graded.Law] [Finite L] [Finite Y]

lemma shift_le_independent (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (w : BoseWeight K L X) :
    (T.shift z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t (BoseWeight.rename Sum.inl w) := by
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  obtain ⟨q, hq, htr⟩ := slice_polynomial
    (fun y => Signal.map P.map (z y)) l (Signal.map P.map p l)
  simp only [series_def, Signal.map_shift, Signal.shift_apply, BoseWeight.rename_apply]
  have hh := HasShift.of_poly
    (fun y => (Signal.map P.map (z y) l : MvPowerSeries X K))
    (MvPolynomial.C (w l) * q)
  rw [map_mul, map_mul, map_mul, MvPolynomial.translate_C, embed_C, hq, htr] at hh
  exact hh



open MvPowerSeries

open scoped MvPowerSeries.WithPiTopology in
lemma shift_le (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
    (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  have hzero' : ∀ y l, MvPolynomial.constantCoeff (Signal.map P.map (z y) l) = 0 := by
    simp [Signal.map_apply, hzero]
  have h := Signal.hasSubst_shiftVar hzero' l
  let f := (substAlgHom (R := K) h).toRingHom
  have hf : ⇑f = subst (fun i =>
      (↑(Signal.shiftVar (fun y => Signal.map P.map (z y)) i l) : MvPowerSeries (X ⊕ Y) K)) :=
    funext (substAlgHom_apply h)
  rw [BoseWeight.shift_apply, series_def P l (Signal.shift z p), Signal.map_shift,
    ← Signal.subst_shiftVar, ← hf, ← map_mul]
  refine HasShift.of_continuous f ?_ ?_ ?_ _
  · rw [hf]; exact continuous_subst h
  · intro q
    rw [hf]
    exact SeriesBlocks.subst_rename_of_eq Sum.inl h (fun x => MvPolynomial.coe_X _) _
  · intro y
    rw [hf, subst_X h]
    simp [Signal.shiftVar, Signal.var_apply, Signal.rename_apply, series_def, rename_coe]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Diagonal ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)


theorem cost_diag {X Y : Type} [Finite X] [Finite Y] {V : View Plane X} {W : View Plane Y}
    (f : X → Y) (hf : W.comap f ≤ V) (hW : W.Separates)
    (T : X → K) (U : Y → K) :
    p.cost V (fun x => T x * U (f x)) ≤ p.cost V T + p.cost W U := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let R := (⊥ : Subring K)
  let D (z : X × Y) : R := if f z.1 = z.2 then 1 else 0
  have hp : (V.prod W).Pure D :=
    View.pure_eq hW (fun _ _ _ h => hf h.1) le_sup_right
  have he : (fun x => T x * U (f x)) = View.push Prod.fst (fun z => tmul T U z * D z) := by
    funext x
    rw [View.push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [D, tmul, apply_ite (fun x : R => (x : K))]
  rw [← p.cost_tmul, he]
  exact le_trans (p.cost_push _ _ le_sup_left) (p.cost_mul p.toFlexPrice.integral_bot _ hp)


private theorem cost_pure {X : Type} [Finite X] {L : Layout Plane X} {T : X → K}
    (hp : L.view.Pure T)
    (r : ℝ) (hv : ∀ x, T x ≠ 0 → Real.log (v (T x)) ≤ r) :
    p.cost L.view T ≤ ↑r := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · rw [Subsingleton.elim T 0, p.cost_zero]
    exact bot_le
  let := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image _ (fun x => v (T x)) Finset.univ_nonempty
  rw [p.cost_view, p.val_pure hp x (fun y => hx y (Finset.mem_univ y)), logBot]
  split
  · exact bot_le
  · rename_i h
    exact WithBot.coe_le_coe.mpr (hv x (mt v.eq_zero.mpr h))

variable {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]

theorem pressure_diagonal
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center ≤ a.label.center)
    (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    {η : ℝ}
    (hscore : ∀ e, u (r e) ≠ 0 →
      b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η := by
  refine pressure_le _ (fun n hn e hb => ?_)
  let E := Equiv.prodCongr (Equiv.refl (Fin n → L)) (Word.congr r n e)
  let T := a.sector n (r e) ∘ E
  let U (w : Word n e) := ∏ i, u (r (w i))
  have ht : p.cost (b.sectorView n e) T ≤ a.cost p n (r e) := by
    rw [cost, ← p.cost_comap_equiv _ E]
    refine p.cost_mono ?_ _
    unfold sectorView
    rw [hr]
    exact fun _ _ _ h => ⟨fun i => hl (h.1 i), h.2⟩
  have hu' : p.cost (b.wordLayout n e).view U ≤ ↑(a.score (r e) + n * η - b.score e) := by
    apply cost_pure
    · rw [b.view_wordLayout, hr]
      exact View.pure_prod (fun i _ =>
        hu.pull (f := fun w : Word n e => r (w i)) (fun _ _ _ h => h i))
    · intro w hw
      have hne := Finset.prod_ne_zero_iff.mp hw
      have hs := Finset.sum_le_sum (fun i hi => hscore (w i) (hne i hi))
      unfold U
      rw [le_sub_iff_add_le', map_prod,
        Real.log_prod (fun i hi => v.eq_zero.not.mpr (hne i hi))]
      simpa only [Finset.sum_add_distrib, ← map_sum, w.sum_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using hs
  have hc : b.cost p n e ≤ a.cost p n (r e) + ↑(a.score (r e) + n * η - b.score e) := by
    have he : b.sector n e = fun x => T x * U x.2 := by
      funext x
      simp only [sector, hcoeff, Finset.prod_mul_distrib]
      rfl
    rw [cost, he]
    refine le_trans ?_ (add_le_add ht hu')
    exact cost_diag p Prod.snd (by rw [b.sectorView_eq]; exact le_sup_right)
      (Layout.separates_view _) T U
  rw [b.cost_eq p hn hb] at hc
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  apply a.le_pressure p hn (d := r e)
  refine (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (le_trans ?_ hc)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskCost ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Price

variable {ι κ E F G H K : Type}
  [Finite ι] [Finite κ] [Finite E] [Finite F] [Finite G] [Finite H]
  [AddCommGroup G] [AddCommGroup H]
  [Field K] {v : AbsoluteValue K ℝ}

variable (p : PlanePrice v)

lemma baseline_nonneg (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    0 ≤ p.baseline G s :=
  p.center_nonneg _

@[simp]
lemma maskCost_center (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost V.center x s = p.maskCost V x s := by
  simp only [maskCost, ← V.center_read, center_center]

lemma maskCost_comap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (f : F → E) (hf : Function.Surjective f) :
    p.maskCost (V.comap f) (x ∘ f) s = p.maskCost V x s := by
  rw [maskCost, maskCost, View.read_comap,
    center_comap _ _ _ (Shares.mapBase_surjective hf x), center_comap _ _ _ hf]

lemma maskCost_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    p.maskCost V x s + p.maskCost (V.read x s) (fun a => y a.base) t =
      p.maskCost V y t + p.maskCost (V.read y t) (fun a => x a.base) s := by
  unfold maskCost
  rw [V.read_swap, center_comap_equiv]
  abel

lemma maskCost_prod_fst [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.1) s = p.maskCost V x s := by
  rw [maskCost, maskCost, V.read_prod, center_comap_equiv, center_prod, center_prod]
  abel

lemma maskCost_prod_snd [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : F → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.2) s = p.maskCost W x s := by
  rw [← maskCost_comap _ _ _ _ _ (Equiv.prodComm F E).surjective,
    show (V.prod W).comap (Equiv.prodComm F E) = W.prod V from View.ext fun _ _ _ => and_comm]
  exact p.maskCost_prod_fst W V x s

variable [Nonempty ι]

lemma coe_baseline (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    (↑(p.baseline G s) : WithBot ℝ) =
      p.cost ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s) 1 := by
  rw [baseline, coe_center, View.center_read]
  have h : (⊥ : View Plane Unit).center = ⊥ := View.ext fun _ _ _ => by simp
  rw [h]

lemma cost_read_of_has (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  rw [coe_baseline, ← cost_tmul]
  refine p.cost_equiv _ (V.read_subtract x s u hu h₀ h).symm ?_
  exact fun _ => mul_one _

lemma cost_read_of_has_single (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (i : ι)
    (h₀ : V.Has 0 x) (h : ∀ t, t ∈ s i → V.Has t x) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  classical
  apply cost_read_of_has _ _ _ _ _ (fun j => if j = i then x else fun _ => 0)
  · intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [hj]), ite_eq_left rfl]
  · intro j; split
    · exact h₀
    · exact V.has_const _ _
  · intro j t ht; split
    · subst j; exact h t ht
    · exact V.has_const _ _

lemma maskCost_eq_zero_of_has [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h : ∀ i t, t ∈ s i → V.center.Has t (u i)) :
    p.maskCost V x s = 0 := by
  rw [maskCost, sub_eq_zero, sub_eq_iff_eq_add', ← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, View.center_read]
  exact p.cost_read_of_has V.center 1 x s u hu (fun _ => V.has_center_zero _) h

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Kernel ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)

section
variable (a : Graded K L X I) (b : Graded K L Y J)
    {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
    (U : L → Deg X I → Deg Y J → R)
    (hl : b.label.center ≤ a.label.center)
    (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
      (fun z => U z.1 z.2.1 z.2.2))
    (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
    (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
    {η : ℝ}
    (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η)

open scoped Classical in
private noncomputable def simple : Transform v a b η R Unit where
  φ := φ
  hv := hv
  f := id
  B := a.label.center
  hf := le_rfl
  s := 0
  g := fun _ => ()
  hl := hl.trans le_sup_left
  U := fun l d e _ => U l d e
  hp := by
    exact hp.pull (f := fun z : L × Deg X I × Deg Y J × Unit => (z.1, z.2.1, z.2.2.1))
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  hfin := fun l e _ => hfin l e
  hcoeff l e j := by
    rw [ite_eq_left (Subsingleton.elim ..), hcoeff, finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})]
    exact fun x h => (h (Subtype.ext x.property)).elim
  hscore := fun l d e _ => hscore l d e

include hv hl hp hfin hcoeff hscore in
theorem pressure_kernel [Finite L] : b.pressure p ≤ a.pressure p + η :=
  (simple a b φ hv U hl hp hfin hcoeff hscore).pressure p

end


theorem repeat_rate [Finite L] (a : Graded K L X I)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {e} (h : a.sector n e ≠ 0) :
    a.sector (m * n) (m • e) ≠ 0 ∧ a.rate p n e ≤ a.rate p (m * n) (m • e) := by
  classical
  let φ := Nat.castRingHom K
  let U (_ : L) (d d' : Deg X I) : ℕ := if d = d' then 1 else 0
  have off (l d d') (hne : d ≠ d') : a.coeff l d * φ (U l d d') = 0 := by simp [U, hne]
  have supp (l d d') (h : a.coeff l d * φ (U l d d') ≠ 0) : d = d' :=
    by_contra fun hne => h (off _ _ _ hne)
  let T : Transform v a a 0 ℕ Unit :=
    simple a a φ (fun _ => p.ultra.apply_natCast_le_one) U le_rfl
      (View.pure_eq a.degreeView_separates (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2))
      (fun l d' => (Set.finite_singleton d').subset fun d h => supp _ _ _ h)
      (fun l d' => by rw [finsum_eq_single _ d' (fun d => off l d d')]; simp [U])
      (fun l d d' h => by rw [supp _ _ _ h, add_zero])
  have ht : ∀ d, T.Live m n e d → d ∈ ({m • e} : Finset (Deg X I)) := by
    rintro d ⟨z, x, h⟩
    exact Finset.mem_singleton.mpr (x.2.sum_eq.symm.trans <|
      (Finset.sum_congr rfl (fun i _ => supp _ _ _ (h i))).trans (T.sum_deg z))
  obtain ⟨_, hp⟩ := T.pick p
  simpa using hp hm hn h _ (Finset.singleton_nonempty _) ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Compose ===
section




noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

private def loss (Q : ℝ) (d : ℕ) : ℝ := (2 ^ d - 1) / Q ^ 160
private def growth (Q : ℝ) (d : ℕ) : ℝ := d * (1001 * log Q)

variable {n : ℕ} {Q : ℝ}


private lemma depth (f : Fan n) (q : 10000 ≤ Q) (hn : n ≤ Q) :
    ∃ d, f.Search ∅ d ∧ loss Q d ≤ 1 / Q ∧
      growth Q d ≤ 10000 * log Q ^ 2 ∧ Q + growth Q d ≤ Q ^ 4 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := zero_lt_one.trans_le q1
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ n + 2 by omega)
    (show (1 : ℕ) < 2 by decide)
  let d := k + 1 + 1
  refine ⟨d, f.search _ hi.le, ?_⟩
  have pow_bd : (2 : ℝ) ^ d ≤ Q ^ 2 := by
    have : (2 : ℝ) ^ k ≤ n + 2 := by exact_mod_cast lo
    rw [pow_succ, pow_succ]
    nlinarith
  constructor
  · unfold loss
    rw [div_le_div_iff₀ (by positivity) q0, one_mul]
    calc
      _ ≤ Q ^ 2 * Q := by gcongr; linarith
      _ = Q ^ 3 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ q1 (by decide)
  have depth_bd : d ≤ 4 * log Q := by
    have l := log_le_log (by positivity) pow_bd
    rw [log_pow, log_pow] at l
    have : (d : ℝ) * (1 - (2 : ℝ)⁻¹) ≤ _ :=
      mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by norm_num))
        (by positivity)
    push_cast at l
    linarith
  have lp := log_nonneg q1
  have growth_bd : growth Q d ≤ 10000 * log Q ^ 2 := by
    calc
      _ ≤ 4 * log Q * (1001 * log Q) := by unfold growth; gcongr
      _ ≤ _ := by nlinarith
  refine ⟨growth_bd, ?_⟩
  calc
    _ ≤ Q + 10000 * log Q ^ 2 := by gcongr
    _ ≤ Q ^ 3 + Q * Q ^ 2 := by
      have q3 : Q ≤ Q ^ 3 := le_self_pow₀ q1 (by decide)
      have := log_le_self q0.le
      gcongr
    _ = 2 * Q ^ 3 := by ring
    _ ≤ Q ^ 4 := by rw [pow_succ' Q 3]; gcongr; linarith



private def place (Q : ℝ) (U : Cell) (path : Finset Plane) : Cell :=
  U ⊔ path.sup (wall Q)

private lemma place_insert (Q : ℝ) (U : Cell) (path : Finset Plane) (v : Plane) :
    place Q U (insert v path) = place Q U path ⊔ wall Q v := by
  rw [place, place, Finset.sup_insert, sup_assoc, sup_comm (wall Q v)]

variable {K : Type} [Field K]

private lemma recursive (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v)))
    (U : Cell) (f : Fan n) {path : Finset Plane} {d : ℕ} (tree : f.Search path d)
    (S : State) (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h)
    (cap : h + growth Q d ≤ Q ^ 4)
    (wx : ∀ e, WidthLE (x e) h)
    (hx : S.center.HoldsOn (place Q U path) x) :
    Can S (loss Q d) fun T g (y : T.E → Bin n → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn (place Q U (f.sides i)) (fun e => y e i)) ∧
      ∀ e i, WidthLE (y e i) (h + growth Q d) := by
  have q0 : 0 < Q := by linarith
  have lp : 0 ≤ log Q := log_nonneg (by linarith)
  have gp (d : ℕ) : 0 ≤ growth Q d := by unfold growth; positivity
  induction tree generalizing S h with
  | @leaf path d i hi =>
    refine Can.pure (fun e j => if j = i then x e else 0) ?_ ?_
    · unfold loss
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    intro T g
    dsimp only [Function.comp_def]
    refine ⟨by simp, ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        simp only [↓reduceIte]
        exact (hx.pull g.map).subset
          (show place Q U (f.sides i) ≤ place Q U path from
            sup_le_sup le_rfl (Finset.sup_mono hi))
      · simp only [ite_eq_right eq]
        exact fun _ _ => View.holds_const ..
    · intro e j
      split
      · exact (wx _).mono (le_add_of_nonneg_right (gp _))
      · exact WidthLE.zero
  | @branch path d v hv _ _ plus minus =>
    -- Binary gate.
    have cur : h ≤ Q ^ 4 := (le_add_of_nonneg_right (gp _)).trans cap
    refine Can.bind (split v hv S _ x h0 cur wx hx) (loss Q d + loss Q d) ?_ ?_
    · exact le_of_eq (by unfold loss; rw [pow_succ]; ring)
    intro T a y hy
    have next0 : 0 ≤ h + 1000 * log Q := by positivity
    have step : h + 1000 * log Q + growth Q d + log 2 ≤ h + growth Q (d + 1) := by
      unfold growth
      push_cast
      linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ Q by linarith)]
    have nextcap : h + 1000 * log Q + growth Q d ≤ Q ^ 4 :=
      (le_add_of_nonneg_right (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans (step.trans cap)
    -- Recurse on each child.
    obtain ⟨-, hh, hh', hw, hw'⟩ := hy T (.id T)
    have pair := (plus T (fun e => (y e).1) next0 nextcap hw (by
      rw [place_insert]; exact hh)).prod
      (minus T (fun e => (y e).2) next0 nextcap hw' (by
        rw [place_insert]; exact hh'))
    -- Add packets at no cost other than log width.
    refine pair.map (fun _ z i => z.1 i + z.2 i) ?_
    rintro N g z ⟨⟨sp, hp, wp⟩, ⟨sm, hm, wm⟩⟩
    refine ⟨?_, fun i => (hp i).map₂ (hm i) (· + ·), ?_⟩
    · intro e
      rw [Finset.sum_add_distrib, sp e, sm e]
      exact (hy N g).1 e
    · exact fun e i => ((wp e i).add_same (wm e i)).mono step


theorem splitting_of_binary [NumberField K] (q : 10000 ≤ Q)
    (split : ∀ v : Plane, v ≠ 0 → Binary K Q (wall Q v) (wall Q (-v))) :
    Splitting K Q where
  split f hn := by
    refine ⟨fun i => (f.sides i).sup (wall Q), ?_, ?_⟩
    · intro i P h
      rw [mem_inside_iff] at h
      push Not at h
      obtain ⟨v, hv, hp⟩ := h
      exact (wall_support (by linarith : 1 ≤ Q) (f.side_ne_zero hv) hp).trans
        (Cell.support_mono (Finset.le_sup (f := wall Q) hv) P)
    · intro S U x h h0 hn' wx hx
      obtain ⟨d, tree, loss_bd, growth_bd, cap⟩ := depth f q hn
      refine ((recursive q split U f tree S x h0 (by linarith) wx (by
          simpa only [place, Finset.sup_empty, sup_bot_eq] using hx)).mono loss_bd).weaken ?_
      rintro T a y ⟨s, h, w⟩
      exact ⟨s, h, fun e i => (w e i).mono (by linarith)⟩
  gap := by
    intro S U x h h0 hn wx hx
    obtain ⟨v, hv, lo, hi⟩ := gap_tips Q
    refine (split v hv S U x h0 hn wx hx).weaken ?_
    rintro T g y ⟨s, ha, hb, w⟩
    exact ⟨s, ha.subset (sup_le_sup le_rfl lo), hb.subset (sup_le_sup le_rfl hi), w⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Compactness ===
section


noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

namespace Point

open Topology

variable {K S : Type} [Field K]

lemma continuous_eval (x) : Continuous (fun p : Point K S => p x) :=
  (continuous_apply x).comp continuous_subtype_val

lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Point K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)

instance : T2Space (Point K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPoint p})

lemma closed : IsClosed {p : Obj K S → ℝ | IsPoint p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have aux (E : Set _) (hc : IsClosed E) (hs : {p | IsPoint p} ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (e _) continuous_const) (fun _ g => g.zero)
    one := aux {p | p 1 = 1} (isClosed_eq (e _) continuous_const) (fun _ g => g.one)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (e _)) (fun _ g => g.nonneg _)
    mul := fun x y =>
      aux {p | p (x*y) = p x * p y}
        (isClosed_eq (e _) ((e x).mul (e y))) (fun _ g => g.mul _ _)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x} (isClosed_le (e y) (e x)) (fun _ g => g.res hxy)
    direct := fun L t hr =>
      aux {p | p (Raw.of L (∑ j, t j)).obj = ∑ j, p (Raw.of L (t j)).obj}
        (isClosed_eq (e _) (continuous_finsetSum _ (fun _ _ => e _)))
        (fun _ g => g.direct L t hr)
  }

lemma compact [Finite S] [Nonempty S] : IsCompact {p : Obj K S → ℝ | IsPoint p} :=
  (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := tensorRank x))
    |>.of_isClosed_subset closed fun p hp _ _ =>
      ⟨hp.nonneg _,(show Point K S from ⟨p,hp⟩).le_rank _⟩

instance [Finite S] [Nonempty S] : CompactSpace (Point K S) := isCompact_iff_compactSpace.mp compact

end Point

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FullWidth ===
section


noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S X I J : Type} [Field K]

namespace Full

open TensorClass Filter

variable (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)

def value : TensorClass K S →*₀ ℝ where
  toFun := Quotient.lift p.ρ fun _ _ h => le_antisymm (p.ρ_res h.2) (p.ρ_res h.1)
  map_one' := p.ρ_one
  map_zero' := p.ρ_zero
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact p.ρ_mul x y

lemma value_tensorClass (x) : value p (tensorClass x) = p.ρ x := rfl

lemma mono : Monotone (value p) := by
  intro x y h
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  exact p.ρ_res (tensorClass_le.mp h)

lemma nn (x) : 0 ≤ value p x := (map_zero (value p)).symm.le.trans (mono p (TensorClass.nonneg x))

lemma remove_linear {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a^n ≤ (n+1) * b^n) : a ≤ b := by
  by_contra! ba
  have ha := hb.trans_lt ba
  have h₁ := div_nonneg hb ha.le
  have h₂ := (div_lt_one ha).mpr ba
  obtain ⟨n, hn⟩ := (((tendsto_pow_const_mul_const_pow_of_lt_one 1 h₁ h₂).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) + 0 < 1))).exists
  rw [pow_one, ← add_one_mul, div_pow, ← mul_div_assoc, div_lt_one (pow_pos ha n)] at hn
  exact hn.not_ge (h n)

variable [Finite S] [Nonempty S]

lemma sandwich (hp : p.width id = 1) [Fintype J] [Nonempty J] (x : J → TensorClass K S) :
    value p (∑ j, x j) ≤ Fintype.card J * ∑ j, value p (x j) ∧
    ∑ j, value p (x j) ≤ Fintype.card J * value p (∑ j, x j) := by
  constructor
  · obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep x
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [hp,one_mul,rpow_bits,mul_comm,← value_tensorClass,← value_tensorClass,direct L t h] at hj
    simp only [ht] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ => nn p _) (Finset.mem_univ j)) (by positivity))
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun _ hj =>
      mono p (Finset.single_le_sum (fun _ _ => TensorClass.nonneg _) hj))

lemma nat (hp : p.width id = 1) (n : ℕ) : value p n = n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← diag_fin,value_tensorClass,p.ρ_of (Raw.label_ne _ _ _),p.label,hp,one_mul,
      rpow_bits,Fintype.card_fin]

lemma add (hp : p.width id = 1) (x y : TensorClass K S) :
    value p (x+y) = value p x + value p y := by
  have pair (n : ℕ) :
      value p (x+y)^n ≤ (n+1) * (value p x + value p y)^n ∧
      (value p x + value p y)^n ≤ (n+1) * value p (x+y)^n := by
    rw [← map_pow,add_pow,add_pow,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simpa only [map_mul,map_pow,nat p hp,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      sandwich p hp (fun i : Fin (n+1) => x^i.val * y^(n-i.val) * (n.choose i.val : TensorClass K S))
  exact le_antisymm
    (remove_linear (add_nonneg (nn p _) (nn p _)) fun n => (pair n).1)
    (remove_linear (nn p _) fun n => (pair n).2)

lemma isPoint (hp : p.width id = 1) : IsPoint p.ρ where
  zero := p.ρ_zero
  one := p.ρ_one
  nonneg := p.nonneg_ρ
  mul := p.ρ_mul
  res := p.ρ_res
  direct L t h := by
    simp only [← value_tensorClass,direct L t h]
    exact map_sum (⟨⟨value p,map_zero _⟩,add p hp⟩ : TensorClass K S →+ ℝ) ..

end Full


namespace Full

variable (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S)

lemma log (x) : Real.logb 2 (p.ρ x) = p x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [p.ρ_of hx,Real.logb_rpow (by norm_num) (by norm_num)]

lemma scale (r : ℝ) (hr : 0 < r) (x) :
    (p.scale r hr.le).ρ x = p.ρ x ^ r := by
  by_cases hx : x = 0
  · simp [hx,Real.zero_rpow hr.ne']
  rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_of _ hx,p.ρ_of hx, OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.scale_apply,mul_comm,
    Real.rpow_mul (by positivity)]

lemma pull {I : Type} (f : I → S) (x : Obj K I) :
    (p.pull f).ρ x = p.ρ (Obj.map f x) := by
  simp [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ,Obj.map_eq_zero]

section

variable [Finite S]

lemma collapsed (hw : p.width id = 0) (x) : p x = 0 := by
  obtain ⟨n,hn⟩ := (coin_large x).exists
  refine le_antisymm ((p.res hn).trans ?_) (p.nonneg x)
  rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pow,show p (coin K S) = 0 from hw,mul_zero]

def normalized (hw : 0 < p.width id) :=
  p.scale _ (inv_pos.mpr hw).le

lemma norm_width (hw) : (normalized p hw).width id = 1 :=
  inv_mul_cancel₀ hw.ne'

lemma norm_un (hw) (x) :
    p.width id * normalized p hw x = p x :=
  mul_inv_cancel_left₀ hw.ne' _

lemma scaled : Scaled (p : Obj K S → ℝ) := by
  cases isEmpty_or_nonempty S
  · exact Or.inl p.empty_sites
  rcases (p.width_nonneg id).eq_or_lt with hw | hw
  · exact Or.inl (collapsed p hw.symm)
  · refine Or.inr ⟨⟨_,isPoint _ (norm_width p hw)⟩,_,hw, fun x => ?_⟩
    rw [show Real.logb 2 _ = normalized p hw x from log _ x, norm_un]

open TensorClass in
lemma soft [Nonempty S] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (read : ∀ s, Reads L t s) :
    SoftEq (p.width id) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  unfold SoftEq
  split
  next hw =>
    simpa only [normalized,scale p _ (inv_pos.mpr hw)] using
      (isPoint _ (norm_width p hw)).direct L t read
  next h =>
    have z := le_antisymm (not_lt.mp h) (p.width_nonneg id)
    intro b
    constructor
    · exact fun e => ⟨(p.nonneg_ρ _).trans e,
        fun j => le_trans (p.ρ_res (tensorClass_le.mp (by
          rw [direct L t read]
          exact Finset.single_le_sum (fun i _ =>
            TensorClass.nonneg (tensorClass (Raw.of L (t i)).obj)) (Finset.mem_univ j)))) e⟩
    rintro ⟨hb,hb'⟩
    cases isEmpty_or_nonempty J
    · have hz : (Raw.of L (∑ j, t j)).obj = 0 :=
        Raw.obj_zero.mpr (show ∑ j, t j = 0 by simp)
      rwa [hz,p.ρ_zero]
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [z,zero_mul,Real.rpow_zero,mul_one] at hj
    exact hj.trans (hb' j)

end

lemma rates : IsRates (p : Obj K S → ℝ) :=
  fun _ => scaled (p.pull _)

lemma direct [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g) (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  let ι : Set.range g → S := Subtype.val
  let f := Function.invFun ι
  have hf : Function.LeftInverse f ι := Function.leftInverse_invFun Subtype.val_injective
  have hl : (L.map f).map ι = L := by
    rw [← Layout.map_comp]
    refine (L.map_congr ?_).trans L.map_id
    exact fun x hx => congrArg ι (hf ⟨x,supp hx⟩)
  have hr (a) : Reads (L.map f) t a := by
    have ha : Reads L t (ι a) := by
      obtain ⟨i,hi⟩ := a.2
      rw [show ι a = g i from hi.symm]
      exact read i
    exact fun j k x y hx hy e => ha j k x y hx hy (e _ (hf a))
  have e (u) : (p.pull ι).ρ (Raw.of (L.map f) u).obj = p.ρ (Raw.of L u).obj := by
    rw [pull]
    change p.ρ (Raw.of ((L.map f).map ι) u).obj = _
    rw [hl]
  have w : p.width ι = p.width g :=
    le_antisymm (p.width_mono (by simp [ι]; exact Set.Subset.rfl)) (p.width_mono (by simp [ι]; exact Set.Subset.rfl))
  simpa only [e,OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width_pull,Function.comp_id,w] using soft (p.pull ι) _ _ hr

end Full

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Powers ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

open TensorClass Filter
open scoped Pointwise

variable {K F S : Type} [Field K] [Field F]

lemma res_scalar {X : Type} [Finite X] (L : Layout S X) (t : X → K) (c : K) :
    (Raw.of L t).obj.Res (Raw.of L (c • t)).obj := by
  apply Obj.res_obj.mpr
  change L.Res t L (c • t)
  rw [show c • t = t * (fun _ => c) by funext; simp [mul_comm]]
  exact Layout.res_mul _ (L.pure_const _)

namespace PowerComparison

-- Also compare duality argument in Tensor/Dual/Symmetric
lemma span {X I : Type} [Fintype X] [Fintype I] (w : I → X → K) (t : X → K)
    (h : ∀ f : X → K, (∀ i, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    ∃ c : I → K, ∑ i, c i • w i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  have e (u : X → K) : φ u = ∑ x, φ (Pi.single x 1) * u x := by
    conv_lhs => rw [show u = ∑ x, u x • Pi.single x 1 by ext; simp [Pi.single_apply]]
    simp [mul_comm]
  rw [e]
  refine h _ (fun i => ?_)
  rw [← e]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self i))

variable [Finite S] [Nonempty S] (σ : K →+* F) (nf : ¬ NumberField F)
include nf

lemma ticket {B : Set (Obj F S)}
    {c b : ℝ} {x y : Obj K S}
    (t : DualBound B c b (Obj.base σ x))
    (g : B ⊆ Obj.base σ '' {z | y.Res z}) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 ^ b ∧ tensorClass x ≤ m * tensorClass y := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨W,n,m,h⟩ := t _ r.lay (fun i => σ (r.val i)) rfl
  have lift (w : W) : ∃ u : r.X → K, y.Res (Raw.of r.lay u).obj ∧ ∀ i, σ (u i) = w.val i := by
    obtain ⟨z,hz,e⟩ := g (m _ w.2)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ _ _ z e.symm
    exact ⟨_,hz,k⟩
  choose u hu e using lift
  obtain ⟨d,hd⟩ := span u r.val (by
    intro f k
    apply σ.injective
    rw [map_zero,map_sum]
    simp_rw [map_mul]
    refine h (fun i => σ (f i)) (fun _ g => (nf g).elim) (fun w hw => ?_)
    simpa [map_sum,e] using congrArg σ (k ⟨w,hw⟩))
  refine ⟨W.card,n,?_⟩
  have hx : tensorClass r.obj ≤ ∑ _w : W, tensorClass y :=
    (tensorClass_le_sum r.lay r.val _).mpr ⟨_,hd.symm,fun w =>
      tensorClass_le.mpr ((hu w).trans (res_scalar _ _ _))⟩
  simpa [nsmul_eq_mul] using hx

lemma powers {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y})
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ (2 ^ ε) ^ n ∧ (tensorClass x)^n ≤ m * (tensorClass y)^n := by
  rw [← show (Obj.base σ) '' {y} = _ from Set.image_singleton] at h
  obtain ⟨D,_,g,t⟩ := (h.buy (Set.mem_singleton _)).mask
    ((Live.singleton hy).base σ) (receives_base σ) 1 one_pos ε he
  filter_upwards [t] with n tn
  rw [one_mul,zero_add,← map_pow] at tn
  rw [← tensorClass_pow,← tensorClass_pow,← Real.rpow_mul_natCast (by positivity)]
  apply ticket σ nf tn
  refine (words_base σ g _).trans (Set.image_mono ?_)
  intro z hz
  obtain ⟨w,hw,hz⟩ := goods_of_word hz
  rw [Set.singleton_pow,Set.mem_singleton_iff] at hw
  exact hw ▸ hz

lemma compare (φ : Point K S) {x y : Obj K S} (hy : y ≠ 0)
    (h : AsymptoticOrder {Obj.base σ x} {Obj.base σ y}) :
    φ x ≤ φ y := by
  have le (ε : ℝ) (he : 0 < ε) : φ x ≤ 2 ^ ε * φ y := by
    obtain ⟨n,hn,m,hm,g⟩ := ((eventually_gt_atTop 0).and (powers σ nf hy h ε he)).exists
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (by positivity) (φ.nonneg _))
    rw [mul_pow]
    have k := φ.monotone g
    rw [map_pow,map_mul,map_natCast,map_pow,Point.value_tensorClass,Point.value_tensorClass] at k
    exact k.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg (φ.nonneg _) _))
  have cont : Continuous (fun ε : ℝ => (2:ℝ) ^ ε * φ y) := by fun_prop (disch := norm_num)
  simpa using ge_of_tendsto (cont.tendsto' (0:ℝ) _ rfl |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) (eventually_nhdsWithin_of_forall le)

end PowerComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask ===
section


noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S X I : Type} [Field K]

-- A price for a zero-one mask
def PriceBound [Finite X] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (L : Layout S X) (P : X → Prop) (c : ℝ) : Prop :=
  Fits p (lot L (fun x => if P x then (1 : K) else 0)) c

section
variable [Finite X] {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S} {L : Layout S X}

lemma pure_fits (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) {t : X → K} (ht : L.Pure t) : Fits p (lot L t) 0 :=
  fun _ => (p.pure_cost (Raw.of L t) ht).le

lemma PriceBound.mono {P : X → Prop} {c d : ℝ} (h : PriceBound p L P c) (hcd : c ≤ d) :
    PriceBound p L P d := Fits.mono h hcd

lemma PriceBound.and {P Q : X → Prop} {c d : ℝ} (h : PriceBound p L P c) (g : PriceBound p L Q d) :
    PriceBound p L (fun x => P x ∧ Q x) (c+d) := by
  apply (Fits.mul h g).res
  rw [← lot_prod]
  apply res_pull (L.local_id.prod L.local_id)
  intro x
  by_cases hP : P x <;> simp [hP]

lemma PriceBound.all [Fintype I] {P : I → X → Prop} {c} (h : ∀ i, PriceBound p L (P i) c) :
    PriceBound p L (fun x => ∀ i, P i x) (Fintype.card I * c) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply (Fits.prod h).res
  rw [← lot_pi]
  apply res_pull (f := fun x i => x)
  · exact fun _ _ _ h _ => h
  intro x
  rw [tpi_apply]
  split
  next g => simp [g]
  next g =>
    obtain ⟨i,hi⟩ := not_forall.mp g
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end

-- local-exponential separability with a size bound
def Tally (L : Layout S X) (f : X → ℤ) (r : ℕ) : Prop :=
  (∀ K : Type, ∀ [Field K], ∀ z : K, z ≠ 0 → L.Pure (fun x => z ^ (f x))) ∧
  ∀ x, |f x| ≤ r

namespace Tally

variable {L : Layout S X} {f g : X → ℤ} {r s : ℕ}

lemma mono (h : Tally L f r) (hrs : r ≤ s) : Tally L f s :=
  ⟨h.1, fun x => (h.2 x).trans (by exact_mod_cast hrs)⟩

lemma site {a} (hf : L.At a f) (hr : ∀ x, |f x| ≤ r) : Tally L f r :=
  ⟨fun _ _ z _ => (hf.then_apply (z ^ ·)).pure, hr⟩

lemma add (hf : Tally L f r) (hg : Tally L g s) : Tally L (fun x => f x + g x) (r+s) :=
  ⟨fun _ _ _ hz => ((hf.1 _ _ hz).mul (hg.1 _ _ hz)).congr
    fun _ => (zpow_add₀ hz ..).symm, fun x => by
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hf.2 x) (hg.2 x))⟩

lemma sub (hf : Tally L f r) (hg : Tally L g s) : Tally L (fun x => f x - g x) (r+s) := by
  simp only [sub_eq_add_neg]
  refine hf.add ⟨fun _ _ z hz => ?_, by simpa only [abs_neg] using hg.2⟩
  simpa only [inv_zpow, zpow_neg] using hg.1 _ _ (inv_ne_zero hz)

lemma sum [Fintype I] {f : I → X → ℤ} (hf : ∀ i, Tally L (f i) r) :
    Tally L (fun x => ∑ i, f i x) (Fintype.card I * r) := by
  rw [← Finset.card_univ]
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact ⟨fun _ _ _ _ => L.pure_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      add_mul, one_mul]
    rw [add_comm _ r]
    exact (hf i).add ih

lemma badge [Finite X] [Infinite K] {u : Finset S} (hf : Tally L f r)
    (hL : L.supp ⊆ u) (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) :
    PriceBound p L (fun x => f x = 0) (wid p u * bits (Fin (2*r+1))) := by
  let a : Fin (2*r+1) := ⟨r,by omega⟩
  let R := ({0} : Set K)ᶜ
  have : Infinite R := (Set.finite_singleton _).infinite_compl.to_subtype
  let e := Infinite.natEmbedding R
  let z (i : Fin (2*r+1)) : K := (e i).1
  let M := Matrix.vandermonde z
  have hM : M⁻¹ * M = 1 := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr
      (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)))

  let v (i : Fin (2*r+1)) (x : X) := M⁻¹ a i * (z i ^ (r + f x))
  have hp (i) : L.Pure (v i) := by
    have hz : z i ≠ 0 := (e i).2
    simp only [v, zpow_add₀ hz]
    exact (L.pure_const _).mul ((L.pure_const _).mul (hf.1 _ _ hz))
  have cost := Fits.sum (fun i => pure_fits p (hp i)) hL
  have hv : (∑ i, v i) = fun x => if f x = 0 then 1 else 0 := by
    ext x
    have hr := abs_le.mp (hf.2 x)
    let b : Fin (2*r+1) := ⟨(r + f x).toNat, by omega⟩
    have hb : (b.val : ℤ) = r + f x := by simp [b]; omega
    rw [Finset.sum_apply]
    simp only [v, ← hb, zpow_natCast]
    change (M⁻¹ * M) a b = _
    rw [hM, Matrix.one_apply]
    congr 1
    rw [Fin.ext_iff]
    change (r = b.val) = _
    exact propext (by omega)
  rw [hv, zero_add] at cost
  unfold PriceBound
  convert cost using 3
  congr

end Tally


variable {A B J : Type}
abbrev Table (A B J : Type) := (A → J) × (B → J) × (A → J)
abbrev sites (a : A → S) (b : B → S) (J : Type) : Layout S (Table A B J) :=
  (Layout.shared a J).prod ((Layout.shared b J).prod (Layout.shared a J))

lemma zero_variance {k : ℕ} [Fintype I] {g : Fin k → I → ℤ} {f : Fin k → ℤ}
    (h : (∑ d, ((∑ i, (g d i ^ 2 - f d ^ 2)) - 2*f d * ∑ i, (g d i - f d))) = 0) :
    ∀ d i, g d i = f d := by
  have : ∑ d, ∑ i, (g d i - f d)^2 = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  intro d i
  simpa [sub_eq_zero] using
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (this d (Finset.mem_univ _)) i (Finset.mem_univ _)

variable [Fintype A] [Fintype B]

section
variable (o : A) {k : ℕ} (v : J ↪ (Fin k → ℤ))

def test (x : Table A B J) : Prop :=
  let r i d := v (x.1 i) d
  let g j d := v (x.2.1 j) d
  let u i d := v (x.2.2 i) d
  (∀ d, (∑ j, (g j d - r o d)) - (∑ i, (u i d - u o d)) = 0) ∧
  (∑ d, ((∑ j, (g j d ^ 2 - r o d ^ 2)) -
      ∑ i, (2 * r i d * u i d - 2 * r o d * u o d))) = 0 ∧
  (∑ d, ∑ i, (u i d ^ 2 - u o d ^ 2)) = 0

lemma check (r : J) (g : B → J) (u : A → J) :
    test o v ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i' := by
  constructor
  · rintro ⟨hl, hm, hu⟩
    dsimp at hl hm hu
    simp only [sub_eq_zero] at hl
    have hg : ∀ d j, v (g j) d = v r d := by
      apply zero_variance
      simp_rw [hl, Finset.mul_sum, mul_sub]
      exact hm
    have he : ∀ d i, v (u i) d = v (u o) d := by
      apply zero_variance
      simpa [← hl,hg] using hu -- simp target also
    exact ⟨fun j => v.injective (funext fun d => hg d j),
      fun i l => v.injective <| funext fun d => (he d i).trans (he d l).symm⟩
  · rintro ⟨g0,u0⟩
    have h : u = fun _ => u o := funext fun _ => u0 _ _
    rw [h]
    simp [test,g0]

-- Width cost for an equation
omit [Fintype A] [Fintype B] in
lemma priced [Infinite K] [Finite X] {L : Layout S X}
    {s : Finset S} (hL : L.supp ⊆ s) (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (C h : ℕ) {f : X → ℤ}
    (hf : Tally L f (C * 2^h)) :
    PriceBound p L (fun x => f x = 0)
      (wid p s * (Real.logb 2 (2*C+1) + h)) := by
  apply (hf.badge hL p).mono
  apply mul_le_mul_of_nonneg_left _ (wid_nonneg ..)
  rw [bits_eq,Fintype.card_fin]
  push_cast
  have e : (h:ℝ) = Real.logb 2 (2^h) := by
    rw [Real.logb_pow,Real.logb_self_eq_one,mul_one]; norm_num
  rw [e,← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]

lemma account [Finite J] [Infinite K] (a : A → S) (b : B → S)
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (h : ℕ) (hv : ∀ j d, |v j d| ≤ 2 ^ h) :
    let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
    PriceBound p (sites a b J) (test o v)
      (p.width (Sum.elim a b) * ((k+2)*Real.logb 2 (2*C+1) + (k+4)*h)) := by
  intro C
  let s := Finset.univ.image (Sum.elim a b)
  let L := sites a b J
  have ha : (Layout.shared a J).supp ⊆ s :=
    legs_supp fun i => Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
  have hb : (Layout.shared b J).supp ⊆ s :=
    legs_supp fun i => Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
  have hL : L.supp ⊆ s := (Layout.supp_prod ..).trans (Set.union_subset ha
    ((Layout.supp_prod ..).trans (Set.union_subset hb ha)))
  rw [width_value p (s := s) (by simp [s])]
  let l := Real.logb 2 (2*C+1)
  let w := wid p s
  have cost : w * ((k+2)*l + (k+4)*h) =
      (Fintype.card (Fin k) : ℝ) * (w * (l+h)) +
      (w * (l + ((h+h : ℕ):ℝ)) + w * (l + ((h+h : ℕ):ℝ))) := by
    rw [Fintype.card_fin,Nat.cast_add]
    ring
  rw [cost]
  have r (i : A) : L.At (a i) (fun x => x.1 i) := fun _ _ e => e.1 i rfl
  have g (i : B) : L.At (b i) (fun x => x.2.1 i) := fun _ _ e => e.2.1 i rfl
  have u (i : A) : L.At (a i) (fun x => x.2.2 i) := fun _ _ e => e.2.2 i rfl
  have lin {s f} (d) (e : L.At s f) : Tally L (fun x => v (f x) d) (2^h) :=
    .site (e.then_apply (fun j => v j d)) (by push_cast; exact fun _ => hv ..)
  have quad {s f} (d) (e : L.At s f) : Tally L (fun x => v (f x) d ^ 2) (2^(h+h)) :=
    .site (e.then_apply (fun j => v j d ^ 2)) (fun x => by
      push_cast
      rw [pow_add, sq, abs_mul]
      gcongr <;> exact hv ..)
  have cross (i d) : Tally L (fun x => 2 * v (x.1 i) d * v (x.2.2 i) d) (2 * 2^(h+h)) :=
    .site (a := a i) (fun x y e => congrArg₂ (fun j l => 2 * v j d * v l d)
      (r i x y e) (u i x y e)) (fun x => by
      push_cast
      rw [mul_assoc, abs_mul, abs_mul, pow_add, abs_of_pos (by norm_num : (0:ℤ)<2)]
      gcongr <;> exact hv ..)
  unfold test
  refine PriceBound.and (.all fun d => priced hL p C h ?_) (.and
    (priced hL p C (h+h) ?_) (priced hL p C (h+h) ?_))
  · apply ((Tally.sum fun i => (lin d (g i)).sub (lin d (r o))).sub
      (Tally.sum fun i => (lin d (u i)).sub (lin d (u o)))).mono
    unfold C
    ring_nf
    omega
  · apply (Tally.sum fun d => (Tally.sum fun i => (quad d (g i)).sub (quad d (r o))).sub
      (Tally.sum fun i => (cross i d).sub (cross o d))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega
  · apply (Tally.sum fun d => Tally.sum fun i => (quad d (u i)).sub (quad d (u o))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega

end

lemma masks (K : Type) [Field K] [Infinite K]
    (a : A → S) (b : B → S) [Nonempty A] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (J : Type) [Fintype J] [Nonempty J], ∃ P : Table A B J → Prop,
      (∀ r g u, P ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i') ∧
      ∀ p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, PriceBound p (sites a b J) P
        (p.width (Sum.elim a b) * ((1+ε)*bits J + c)) := by
  obtain ⟨o⟩ := ‹Nonempty A›
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have pos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
  let l := Real.logb 2 (2*C+1)
  refine ⟨(k+2)*l + (k+4), fun J _ _ => ?_⟩
  let h := ⌈bits J / k⌉₊
  obtain ⟨e⟩ : Nonempty (J ↪ (Fin k → Fin (2^h))) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have hk' : bits J ≤ ((h*k : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
    rw [bits_le_iff,Real.rpow_natCast] at hk'
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin, ← pow_mul]
    exact_mod_cast hk'
  let v : J ↪ (Fin k → ℤ) :=
    ⟨fun x d => (e x d).val, fun x y hxy =>
      e.injective <| funext fun d => Fin.ext (Int.ofNat_inj.mp (congrFun hxy d))⟩
  refine ⟨_,check o v, fun p => ?_⟩
  have hv : ∀ j d, |v j d| ≤ 2^h := by
    intro j d
    change |((e j d).val:ℤ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (e j d).isLt.le
  apply (account o v a b p h hv).mono
  apply mul_le_mul_of_nonneg_left _ (p.width_nonneg _)
  change (k+2)*l + _ ≤ _
  calc
    _ ≤ (k+2)*l + (k+4)*(bits J / k + 1) := by
      gcongr
      exact (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg J) pos.le)).le
    _ ≤ _ := by
      have hlin : (k+4:ℝ) / k ≤ 1+ε :=
        (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ hε).mp hk])
      simp only [div_eq_mul_inv] at hlin ⊢
      linarith only [mul_le_mul_of_nonneg_right hlin (bits_nonneg J)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Convexity ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
variable {S E K : Type} [Field K] {v : AbsoluteValue K ℝ} [Finite E]

namespace Price



variable (p : PlanePrice v)

omit [Finite E] in
private lemma sup_map (V : View Plane E) (W : View S E) (f : S → Plane) :
    V ⊔ W.map f = (V.map Sum.inl ⊔ W.map Sum.inr).map (Sum.elim id f) := by
  rw [View.map_sup, View.map_map, View.map_map,
    show Sum.elim id f ∘ Sum.inl = id from rfl, View.map_id]; rfl

lemma cost_sup_map_eq_bot (V : View Plane E) (W : View S E)
    (T : E → K) (f g : S → Plane) :
    p.cost (V ⊔ W.map f) T = ⊥ ↔ p.cost (V ⊔ W.map g) T = ⊥ := by
  rw [sup_map V W f, cost_map_eq_bot, sup_map V W g, cost_map_eq_bot]

lemma convexOn_cost_sup_map (V : View Plane E) (W : View S E) (T : E → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V ⊔ W.map f) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb hab
  have h : Sum.elim id (a • f + b • g) = a • Sum.elim id f + b • Sum.elim id g := by
    funext i; cases i <;> simp [← add_smul, hab]
  dsimp only
  rw [sup_map, h, sup_map V W f, sup_map V W g]
  exact (p.convexOn_cost _ T).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma convexOn_cost_sup_scale (V W : View Plane E) (T : E → K) :
    ConvexOn ℝ Set.univ
      (fun r : ℝ => (p.cost (V ⊔ W.map (r • ·)) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro r _ s _ a b ha hb hab
  have h : (fun x : Plane => (a • r + b • s) • x) =
      a • (fun x : Plane => r • x) + b • (fun x : Plane => s • x) := by
    funext x; simp only [smul_eq_mul, add_smul, mul_smul]; rfl
  dsimp only
  rw [h]
  exact (p.convexOn_cost_sup_map ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma convex_free (V : View Plane E) (W : View S E) (T : E → K) :
    Convex ℝ {f | p.cost (V ⊔ W.map f) T = p.cost V T} := by
  intro f hf g hg a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hf hg ⊢
  refine le_antisymm ?_ (p.cost_mono le_sup_left _)
  rcases eq_or_ne (p.cost V T) ⊥ with he | he
  · exact ((p.cost_sup_map_eq_bot V W T _ f).mpr (hf.trans he)).le.trans bot_le
  have h := (p.convexOn_cost_sup_map V W T).2 (Set.mem_univ f) (Set.mem_univ g) ha hb hab
  dsimp only at h
  rw [hf, hg, ← add_smul, hab, one_smul] at h
  exact (WithBot.le_coe_unbotD _ _).trans ((WithBot.coe_le_coe.mpr h).trans (lift_unbotD he).le)

lemma convex_free_copy (V : View Plane E) {X : Type} (x : E → X) (T : E → K) :
    Convex ℝ {s | p.cost (V ⊔ View.copy s x) T = p.cost V T} := by
  have h := p.convex_free V (View.copy () x) T
  simp only [View.map_copy] at h
  intro s hs t ht
  exact h (show (fun _ => s) ∈ _ from hs) (show (fun _ => t) ∈ _ from ht)



variable {V : View Plane E} {X : Type}

private lemma cost_sup_copy_aux (T : E → K)
    {s : Plane} {x : E → X} (h : V.Holds s x) :
    ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ View.copy s x) T = p.cost W T := by
  induction h with
  | actual hx =>
    intro W h
    rw [sup_eq_left.mpr (hx.copy_le.trans h)]
  | @combine s _ _ _ x y z _ _ h ihx ihy =>
    intro W hw
    refine le_antisymm ?_ (p.cost_mono le_sup_left _)
    calc
      _ ≤ p.cost (W ⊔ View.copy s x ⊔ View.copy s y) T := by
        apply p.cost_mono
        exact fun _ _ _ ⟨⟨hw', hx⟩, hy⟩ => ⟨hw', fun e => h _ _ (hx e) (hy e)⟩
      _ = p.cost W T := by rw [ihy _ (hw.trans le_sup_left), ihx _ hw]
  | segment _ _ ha hb hab ihs iht =>
    intro W hw
    exact p.convex_free_copy W _ T (ihs W hw) (iht W hw) ha hb hab

lemma cost_sup_copy (T : E → K) {s : Plane} {x : E → X} (h : V.Holds s x) :
    p.cost (V ⊔ View.copy s x) T = p.cost V T :=
  p.cost_sup_copy_aux T h V le_rfl

private lemma cost_sup_eq (T : E → K)
    {ι : Type*} (t : Finset ι) (U : ι → View Plane E)
    (h : ∀ i ∈ t, ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ U i) T = p.cost W T) :
    p.cost (V ⊔ t.sup U) T = p.cost V T := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [Finset.sup_insert, sup_comm (U i), ← sup_assoc,
      h i (Finset.mem_insert_self ..) _ le_sup_left]
    exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

lemma cost_sup_copies (T : E → K) {s : Finset Plane} {x : E → X} (h : V.HoldsOn s x) :
    p.cost (V ⊔ View.copies s x) T = p.cost V T := by
  rw [View.copies_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i hi => p.cost_sup_copy_aux T (h i hi))

lemma cost_sup_join_copies (T : E → K) {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.HoldsOn (s i) (x i)) :
    p.cost (V ⊔ View.join fun i => View.copies (s i) (x i)) T = p.cost V T := by
  cases nonempty_fintype ι
  rw [View.join_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i _ _ hw => p.cost_sup_copies T ((h i).mono hw))



lemma center_sup_copy {s : Plane} {x : E → X} (h : V.center.Holds s x) :
    p.center (V ⊔ View.copy s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copy 1 h]

lemma center_sup_copies {s : Finset Plane} {x : E → X} (h : V.center.HoldsOn s x) :
    p.center (V ⊔ View.copies s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copies 1 h]

lemma center_sup_join_copies {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.center.HoldsOn (s i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_join_copies 1 s x h]

lemma convexOn_center (U : View S E) :
    ConvexOn ℝ Set.univ (fun f => p.center (U.map f)) := by
  simp only [center, View.center, sup_comm _ (View.atom _ _)]
  exact p.convexOn_cost_sup_map ..

lemma center_map_zero (V : View S E) :
    p.center (V.map (fun _ => 0)) = 0 := by
  have h : (V.map (fun _ => (0 : Plane))).center = (⊥ : View Plane E).center := by
    refine View.center_ext fun s hs a b => ?_
    simp [hs.symm]
  rw [← p.center_center, h, p.center_center, center_bot]

end Price

namespace ColdPrice

lemma center_hom (p : ColdPrice K) (V : View Plane E) {a : ℝ} (ha : 0 ≤ a) :
    p.center (V.map (a • ·)) = a * p.center V := by
  rcases ha.eq_or_lt with rfl | h
  · simp [Price.center_map_zero]
  rw [Price.center, Price.center, ← V.map_center _ (smul_zero a),
    p.cost_hom _ _ h]
  cases p.cost V.center 1
  · exact (mul_zero _).symm
  · rfl

lemma center_map_add_le (p : ColdPrice K) (V : View S E) (f g : S → Plane) :
    p.center (V.map (f + g)) ≤ p.center (V.map f) + p.center (V.map g) := by
  have hm : (0 : ℝ) ≤ 1/2 := by norm_num
  have h := (p.convexOn_center V).2 (Set.mem_univ f) (Set.mem_univ g) hm hm (by norm_num)
  dsimp only at h
  rw [← smul_add, show (1/2 : ℝ) • (f + g) = ((1/2 : ℝ) • ·) ∘ (f + g) from rfl,
    ← View.map_map, p.center_hom _ hm, smul_eq_mul, smul_eq_mul] at h
  linarith

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Placement ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K S L X I : Type} [Finite X] [Finite I]


private def placed (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I) :
    View S ((Fin n → L) × Word n d) :=
  let loc (J : Type) [Finite J] (a : J → S) : View S (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (a j) ℕ)).comap (fun f => f)
  (V.pow n).prod ((((loc X r).prod (loc I t)).pow n).comap Word.val)

private theorem placed_map (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I)
    (a : Graded K L X I) (f : S → Plane) (hV : V.map f = a.label.center)
    (hr : ∀ x, f (r x) = a.row x) (ht : ∀ i, f (t i) = a.tap i) :
    (placed V r t n d).map f = a.sectorView n d := by
  simp only [placed, sectorView, degreeView, View.map_prod, View.map_pow, ← View.comap_map,
    View.map_pi, View.map_atom, hr, ht, hV]

variable [Finite L] [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)

theorem pressure_translate [Subsingleton L] (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p := by
  refine pressure_eq_of_cost_eq p _ _ (.refl _) (fun n d => ?_) (fun _ => rfl)
  rw [cost, ← placed_map a.label.center a.row a.tap _ _ _ (· + c), p.cost_translation]
  · rfl
  · apply View.ext; intro s x y
    rw [Subsingleton.elim x y]
    exact iff_of_true (View.refl ..) (View.refl ..)
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem pressure_convex (a b c : Graded K L X I)
    (hc₁ : c.coeff = a.coeff)
    (hc₂ : c.coeff = b.coeff)
    (hl₁ : c.label = a.label)
    (hl₂ : c.label = b.label)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
    (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
    (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p := by
  refine pressure_le _ (fun n hn d h => ?_)
  have he₁ : c.sector n d = a.sector n d := by funext _; simp only [sector, hc₁]
  have he₂ : c.sector n d = b.sector n d := by funext _; simp only [sector, hc₂]
  let V := placed (c.label.center.map (fun z => (z, z))) (fun x => (a.row x, b.row x))
    (fun i => (a.tap i, b.tap i)) n d
  have hV₁ : V.map Prod.fst = a.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₁]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV₂ : V.map Prod.snd = b.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₂]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV : V.map (s • Prod.fst + t • Prod.snd) = c.sectorView n d := by
    refine placed_map _ _ _ _ _ _ _ ?_ (fun x => (hr x).symm) (fun i => (ha i).symm)
    rw [View.map_map]
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, ← add_smul, hst, one_smul]
    exact View.map_id _
  have hrate : c.rate p n d ≤ s * a.rate p n d + t * b.rate p n d := by
    rw [rate, rate, rate, cost, cost, cost, ← he₁, ← he₂, ← hV₁, ← hV₂, ← hV,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add,
      add_add_add_comm (s * _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add ((p.convexOn_cost V _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)
      (hscore d)
  refine (EReal.coe_le_coe hrate).trans ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (a.rate_le_pressure p hn (he₁ ▸ h)) (by exact_mod_cast hs))
    (mul_le_mul_of_nonneg_left (b.rate_le_pressure p hn (he₂ ▸ h)) (by exact_mod_cast ht))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofScalar ===
section




noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

open Filter
open scoped Topology

variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]


def env (a : I → Pair) : PL := finSup (fun i => (a i).pl)

lemma le_env (a : I → Pair) (i : I) : (a i).pl ≤ env a :=
  le_finSup (fun i => (a i).pl) i

lemma env_le {a : I → Pair} {p : Plane} {b : ℝ} (h : ∀ i, a i p ≤ b) :
    env a p ≤ b := by
  rw [env, PL.finSup_apply]
  exact finSup_le h

lemma env_const (c : Pair) : env (fun _ : I => c) = c.pl := by
  simp [env]

lemma env_join (a : I → Pair) (b : J → Pair) :
    env (Sum.elim a b) = env a ⊔ env b := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (i | j)
    · exact (le_env a i).trans le_sup_left
    · exact (le_env b j).trans le_sup_right
  · refine sup_le (finSup_le ?_) (finSup_le ?_)
    · exact fun i => le_env (Sum.elim a b) (.inl i)
    · exact fun j => le_env (Sum.elim a b) (.inr j)

lemma env_boxed (a : I → Pair) (l : List Pair) :
    env (boxed a l) = env a + hinges l := by
  apply PL.ext; intro p
  rw [PL.add_apply]
  apply le_antisymm
  · refine env_le ?_
    rintro ⟨i, x, hx⟩
    rw [boxed, Pair.add_apply]
    exact add_le_add (le_env a i p) (box_le hx p)
  · obtain ⟨x, hx, he, _⟩ := box_greedy l p
    refine le_sub_iff_add_le.mp (env_le fun i => le_sub_iff_add_le.mpr ?_)
    have h := le_env (boxed a l) (i, ⟨x, hx⟩) p
    simpa only [boxed, Pair.pl_apply, Pair.add_apply, he] using h


structure TopTap (a : I → Pair) (c : Pair) : Prop where
  mem : ∃ i, a i = c
  below : ∀ i, Below (a i) c

namespace TopTap

variable {a : I → Pair} {c : Pair}

omit [Finite I] [Nonempty I] [Finite J] [Nonempty J] in
lemma join (h : TopTap a c) {b : J → Pair} (hb : ∀ j, Below (b j) c) :
    TopTap (Sum.elim a b) c where
  mem := by
    obtain ⟨i, hi⟩ := h.mem
    exact ⟨.inl i, hi⟩
  below := Sum.rec h.below hb

lemma near (h : TopTap a c) : ∀ᶠ p in 𝓝 0, (env a - c.pl) p = 0 := by
  have hall : ∀ᶠ p in 𝓝 0, ∀ i, (a i).pl p ≤ c.pl p := by
    refine eventually_all.mpr fun i => ?_
    rcases h.below i with e | hlt
    · simp [e]
    · exact (PL.eventually_lt (f := (a i).pl) (g := c.pl)
        (by simpa using hlt)).mono fun _ hp => hp.le
  obtain ⟨i, rfl⟩ := h.mem
  exact hall.mono fun p hp => sub_eq_zero.mpr (le_antisymm (env_le hp) (le_env a i p))

lemma integrable (h : TopTap a c) (t : ℝ) :
    Integrable (fun p => env a p - c p) (bose t) :=
  PL.integrable_bose _ h.near t

end TopTap

namespace Setup

variable (S : Setup R K)

omit [Nonempty I] in
lemma scalar_boxed {a : I → Pair} {c : Pair} (h : TopTap a c)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.scalar c (boxed a l) =
      S.scalar c a + (↑(∫ p, hinges l p ∂bose S.t) : EReal) := by
  obtain ⟨i, hi⟩ := h.mem
  have hf : Full (fun _ : Unit => c) a (fun _ _ => (1 : R)) :=
    fun _ => ⟨i, hi, coord_unit.symm⟩
  simpa [scalar] using S.cost_boxed _ _ _ (fun i _ _ => h.below i) hf hl

lemma scalar_mono (c : Pair) {a : I → Pair} {b : J → Pair} (h : env a ≤ env b) :
    S.scalar c a ≤ S.scalar c b := by
  refine S.cost_mono fun i => ?_
  let M := model (fun _ : Unit => c) b (fun _ _ => (1 : R))
  have hm : M.Tapped (Signal.lin (fun _ => 1) Signal.var) (env b) :=
    Tapped.finSup fun j => (model_taps _ _ _ j).tapped
  exact hm.2 _ ((le_env a i).trans h)


lemma scalar_eq {a : I → Pair} {c : Pair} (h : TopTap a c) :
    S.scalar c a = (↑(∫ p, env a p - c p ∂bose S.t) : EReal) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, S.scalar c a = v :=
    S.exists_cost fun i _ _ => h.below i
  rw [hv, EReal.coe_eq_coe_iff]
  refine eq_integral_bose S.ht _ h.near v fun l l' hl hl' => ?_
  -- Squeeze by comparing two extruded models:
  -- the given one, and the bare scalar.
  let b := fun _ : Unit => c
  have hb : TopTap b c := ⟨⟨(), rfl⟩, fun _ => .refl _⟩
  have e₁ : S.scalar c (boxed a l) = (↑(v + ∫ p, hinges l p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed h hl, hv, EReal.coe_add]
  have e₂ : S.scalar c (boxed b l') = (↑(∫ p, hinges l' p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed hb hl', S.scalar_base c b (fun _ => rfl), zero_add]
  constructor <;> intro hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, sub_le_iff_le_add'] at hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, le_sub_iff_add_le'] at hh


lemma le_add_excess [Finite L] [Finite X]
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    {a : I → Pair} {c : Pair} (b : J → Pair)
    (h : TopTap a c) (hb : ∀ j, Below (b j) c)
    (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - env a p)⁺ ∂bose S.t) : EReal) := by
  have hc : T.Taps z c := by
    obtain ⟨i, rfl⟩ := h.mem
    exact ha i
  have hi := S.scalar_increment c a b T z w hc ha
  rw [S.scalar_eq h, S.scalar_eq (h.join hb)] at hi
  have he : (fun p => (env b p - env a p)⁺) =
      (fun p => (env (Sum.elim a b) p - c p) - (env a p - c p)) := by
    funext p
    rw [env_join, PL.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right,
      sub_self, max_comm]
    rfl
  rw [he, integral_sub ((h.join hb).integrable _) (h.integrable _), EReal.coe_sub,
    ← add_sub_assoc, EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact hi

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Increment ===
section





section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose


variable {R K L X Y I J : Type} [CommRing R] [Field K] [Fintype Y]

private lemma shift_lin (z : Y → Signal R L X) (c : Y → R) :
    Signal.shift z (Signal.lin c (fun y => Signal.var (.inr y))) =
      Signal.lin c (fun y => Signal.var (.inr y)) +
      Signal.rename Sum.inl (Signal.lin c z) := by
  simp [Signal.lin, Signal.shift_var, Signal.shiftVar, smul_add, Finset.sum_add_distrib]

lemma increment [Graded.Law] [Finite L] [Finite X] [Finite I] [Finite J]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
    (A : I → Y → R) (B : J → Y → R)
    (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
    (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t := by
  let linear (c : Y → R) : Signal R L (X ⊕ Y) := Signal.lin c (fun y => Signal.var (.inr y))
  let old (c : Y → R) : Signal R L (X ⊕ Y) := Signal.rename Sum.inl (Signal.lin c z)
  let u : BoseWeight K L (X ⊕ Y) := BoseWeight.rename Sum.inl w
  let start := (T.addRows r).addTaps (Sum.elim a b) (fun k => linear (Sum.elim A B k))
  let shifted := start.shift z
  let reset := ((T.addRows r).addTaps b (fun j => linear (B j) + old (B j))).addTaps a
    (fun i => linear (A i))
  let final := ((T.addTaps b (fun j => Signal.lin (B j) z)).addRows r).addTaps a
    (fun i => linear (A i))
  rw [model_addTaps, ← add_model_eq, ← add_model_eq]
  change final.press P t u ≤ start.press P t u
  -- Step 1: shift
  have h₁ : shifted.press P t u ≤ start.press P t u := by
    have e : T.Embeds start Sum.inl :=
      (T.embeds_addRows r).trans (embeds_addTaps _ _ _)
    exact shift_le_independent P ht start z (fun y => e.taps (hr y)) w
  -- Step 2: restore homogeneous A taps
  have h₂ : reset.press P t u ≤ shifted.press P t u := by
    have e : T.Embeds shifted Sum.inl := by
      refine ⟨Sum.inl_injective, le_rfl, fun _ => rfl, fun i => ?_⟩
      rw [← Signal.shift_rename z]
      exact Taps.tap (T := shifted) (.inl i)
    have taps k :
        shifted.Taps (linear (Sum.elim A B k) + old (Sum.elim A B k)) (Sum.elim a b k) := by
      unfold linear old
      rw [← shift_lin]
      exact Taps.tap (T := shifted) (.inr k)
    refine press_mono_same_rows P ht ?_ u
    refine embeds_id le_rfl rfl ?_
    rintro ((i | j) | i)
    · exact e.tap i
    · exact taps (.inr j)
    · have hi : shifted.Taps (linear (A i) + old (A i) - old (A i)) (a i) :=
        (taps (.inl i)).sub (e.taps (ha i))
      rw [add_sub_cancel_right] at hi
      exact hi
  -- Step 3: face at zero in B taps
  refine le_trans ?_ (h₂.trans h₁)
  let wt : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have h (x) : wt (.inl x) = 0 := rfl
  refine press_face P t reset wt (Sum.elim (fun _ => 0) (fun _ => 1)) final.tap ?_
    (fun l => IsFace.rename_zero h (w l))
  intro l
  have hl c : IsFace wt 1 (series P l (linear c)) (series P l (linear c)) :=
    face_lin P l c (f := Sum.inr) (fun _ => rfl)
  rintro ((i | j) | i)
  · exact face_rename P l h (T.tap i)
  · change IsFace wt 0 (series P l (linear (B j) + old (B j))) (series P l (old (B j)))
    have hf : IsFace wt 0 (series P l (old (B j))) (series P l (old (B j))) :=
      face_rename P l h _
    rw [map_add]
    simpa only [zero_add] using ((hl (B j)).zero_lower zero_lt_one).add hf
  · exact hl (A i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreshCost ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor



lemma Shares.part_unit {E G : Type} [AddCommGroup G]
    {x : E → G} (a : Shares Unit x) (i : Unit) :
    a.part i = x a.base := by
  cases i
  simpa [finsum_eq_sum_of_fintype] using a.sum_part

lemma View.center_read_single {E G : Type} [AddCommGroup G]
    (V : View Plane E) (x : E → G) (s : Finset Plane) :
    (V.read x (fun _ : Unit => s)).center =
      ((V ⊔ View.copies s x).comap Shares.base).center := by
  apply View.center_ext
  intro t ht a b
  simp [ht, Shares.part_unit]

namespace Price

variable {K E G : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
variable [Finite E] [AddCommGroup G] [Finite G]

lemma center_read_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.center (V.read x (fun _ : Unit => s)) = p.center (V ⊔ View.copies s x) :=
  p.center_congr _ Shares.base_surjective (V.center_read_single x s).symm

lemma baseline_single (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) :
    p.baseline G (fun _ : Unit => s) = 0 := by
  rw [baseline, center_read_single]
  rw [bot_sup_eq, show View.copies s (fun _ : Unit => (0 : G)) = ⊥ from
      View.ext fun _ _ _ => by simp, p.center_bot]

lemma maskCost_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.maskCost V x (fun _ : Unit => s) = p.center (V ⊔ View.copies s x) - p.center V := by
  rw [maskCost, center_read_single, baseline_single, sub_zero]

end Price



namespace Read

open Profile


def value (G : Type) (f : Profile) : ℝ := Real.log (Nat.card G) * f.mass

lemma value_add (G : Type) (f g : Profile) :
    value G (f + g) = value G f + value G g := by
  simp [value, mass_add, mul_add]

lemma value_modular (G : Type) (f g : Profile) :
    value G (f ⊔ g) + value G (f ⊓ g) = value G f + value G g := by
  simp [value, ← mul_add, mass_sup_add_mass_inf]

lemma value_span (G : Type) (s : Finset Plane) :
    value G (span s) = (Cell.hull s).width * Real.log (Nat.card G) := by
  rw [mul_comm, Cell.width_eq_angular]
  rfl

variable {ι κ : Type}


def total (G : Type) (s : ι → Finset Plane) : ℝ := ∑ᶠ i, value G (span (s i))

lemma total_sumElim [Finite ι] [Finite κ]
    (G : Type) (s : ι → Finset Plane) (t : κ → Finset Plane) :
    total G (Sum.elim s t) = total G s + total G t := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [total, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

end Read



section

variable {ι κ G : Type} [Fintype ι] [Fintype κ] [AddCommGroup G]


private def concat
    (a : Shares κ (Shares.base : Shares ι (id : G → G) → G)) :
    Shares (ι ⊕ κ) (fun _ : Unit => (0 : G)) where
  base := ()
  part := Sum.elim a.base.part (fun j => -a.part j)
  sum_part := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp [← finsum_eq_sum_of_fintype, Shares.sum_part]

private lemma concat_surjective :
    Function.Surjective (concat (ι := ι) (κ := κ) (G := G)) := by
  intro b
  let u (i : ι) := b.part (.inl i)
  let v (j : κ) := b.part (.inr j)
  have eq : (∑ᶠ i, u i) + (∑ᶠ j, v j) = 0 := by
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] using b.sum_part
  refine ⟨⟨⟨_, u, rfl⟩, fun j => -v j, ?_⟩, Shares.ext (Subsingleton.elim ..) ?_⟩
  · exact (finsum_neg_distrib v).trans (eq_neg_of_add_eq_zero_left eq).symm
  · funext i
    cases i <;> simp [concat, u, v]

end

namespace ColdPrice

open Read Profile

variable {K : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable {ι κ : Type} [Finite ι] [Finite κ]

private lemma center_read_read_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.center ((View.read ⊥ (id : G → G) s).read Shares.base t) =
      p.baseline G (Sum.elim s t) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  unfold Price.baseline
  apply p.center_congr concat concat_surjective
  apply View.center_ext
  intro r hr a b
  simp [hr, concat]




def freshCost (s : ι → Finset Plane) : ℝ := p.maskCost ⊥ (id : G → G) s

omit [AddCommGroup G] in
lemma center_copies_value (s : Finset Plane) :
    p.center (View.copies s (id : G → G)) = value G (span s) := by
  rw [p.center_copies, value_span, Cell.width_hull]

private lemma center_read_fresh (s : ι → Finset Plane) :
    p.center (View.read ⊥ (id : G → G) s) = total G s := by
  cases nonempty_fintype ι
  calc
    _ = p.center (View.pi fun i => View.copies (s i) (id : G → G)) := by
      refine p.center_congr Shares.part (fun x => ⟨⟨_, x, rfl⟩, rfl⟩) ?_
      exact View.center_ext fun r hr a b => by simp [hr]
    _ = _ := by simp only [p.center_pi, center_copies_value, total, finsum_eq_sum_of_fintype]

lemma freshCost_eq (s : ι → Finset Plane) :
    p.freshCost G s = total G s - p.baseline G s := by
  rw [freshCost, Price.maskCost, center_read_fresh, p.center_bot, sub_zero]

lemma freshCost_single (s : Finset Plane) :
    p.freshCost G (fun _ : Unit => s) = value G (span s) := by
  rw [freshCost, p.maskCost_single, bot_sup_eq, center_copies_value, p.center_bot, sub_zero]

lemma maskCost_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.read ⊥ (id : G → G) s) Shares.base t =
      p.freshCost G t - p.freshCost G (Sum.elim s t) := by
  rw [Price.maskCost, center_read_read_fresh, center_read_fresh,
      freshCost_eq, freshCost_eq, total_sumElim]
  abel


lemma maskCost_copies (x : Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.copies x (id : G → G)) id t =
      p.freshCost G t - p.freshCost G (Sum.elim (fun _ : Unit => x) t) := by
  rw [← maskCost_fresh,
      ← p.maskCost_center (View.read ..), View.center_read_single, bot_sup_eq,
      p.maskCost_center]
  exact (p.maskCost_comap _ _ t _ Shares.base_surjective).symm

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Product ===
section





section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)

omit [Finite L] [Finite L'] in
private theorem split_view :
    (a.prod b).degreeView = (a.degreeView.prod b.degreeView).comap split := by
  apply View.ext; intro s u v
  rw [degreeView_rel, Sum.forall, Sum.forall, and_and_and_comm]
  rfl

theorem cost_prod (n : ℕ) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    (a.prod b).cost p n d = a.cost p n (split d).1 + b.cost p n (split d).2 := by
  unfold cost
  rw [← p.cost_tmul]
  refine p.cost_equiv ((Equiv.prodCongr (.arrowProdEquivProdArrow ..)
    ((Word.congr split n d).trans (Word.prodEquiv ..))).trans (.prodProdProdComm ..)) ?_ ?_
  · unfold sectorView
    rw [split_view, show (a.prod b).label = a.label.prod b.label from rfl, View.center_prod]
    apply View.ext; intro s u v
    simp only [View.rel_comap, View.rel_pow, View.rel_prod, forall_and]
    rw [and_and_and_comm]
    rfl
  · intro x
    simp only [tmul, sector, ← Finset.prod_mul_distrib]
    rfl


private theorem sector_prod (n : ℕ) (hn : 0 < n) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    ((a.prod b).sector n d ≠ 0 ↔
     a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0) ∧
    ((a.prod b).sector n d ≠ 0 →
      (a.prod b).rate p n d = a.rate p n (split d).1 + b.rate p n (split d).2) := by
  have h := cost_prod p a b n d
  have iff : (a.prod b).sector n d ≠ 0 ↔
      a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0 := by
    simp only [ne_eq, ← cost_eq_bot _ p, h, WithBot.add_eq_bot, not_or]
  refine ⟨iff, fun hs => ?_⟩
  obtain ⟨ha, hb⟩ := iff.mp hs
  rw [cost_eq _ p hn hs, cost_eq _ p hn ha, cost_eq _ p hn hb,
    ← WithBot.coe_add, WithBot.coe_eq_coe, show (a.prod b).score d =
    a.score (split d).1 + b.score (split d).2 from rfl] at h
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  linear_combination h

theorem pressure_prod : (a.prod b).pressure p = a.pressure p + b.pressure p := by
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    have h := sector_prod p a b n hn d
    obtain ⟨ha, hb⟩ := h.1.mp hs
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (a.rate_le_pressure p hn ha) (b.rate_le_pressure p hn hb)
  · apply EReal.add_le_of_forall_lt
    intro x hx y hy
    obtain ⟨n, hn, d, ha, hax⟩ := a.lt_pressure_iff.mp hx
    obtain ⟨m, hm, e, hb, hby⟩ := b.lt_pressure_iff.mp hy
    obtain ⟨ha', hle⟩ := a.repeat_rate p hm hn ha
    have hrb := b.repeat_rate p hn hm hb
    rw [Nat.mul_comm] at hrb
    obtain ⟨f, hf⟩ := split.surjective (m • d, n • e)
    have h := sector_prod p a b _ (mul_pos hm hn) f
    rw [hf] at h
    have hs := h.1.mpr ⟨ha', hrb.1⟩
    refine le_trans ?_ ((a.prod b).rate_le_pressure p (mul_pos hm hn) hs)
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (hax.le.trans (EReal.coe_le_coe hle)) (hby.le.trans (EReal.coe_le_coe hrb.2))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.LogApprox ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

open TensorClass

namespace LogApprox

variable {K S : Type} [Field K] {A : Type*} (v : A → Point K S)

def Approximable (f : A → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x y : Obj K S, x ≠ 0 ∧ y ≠ 0 ∧
    ∀ a, |Real.log (v a x) - Real.log (v a y) - f a| ≤ ε

lemma add {f g : A → ℝ} (hf : Approximable v f) (hg : Approximable v g) : Approximable v (f+g) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ (half_pos he)
  obtain ⟨x',y',hx',hy',h'⟩ := hg _ (half_pos he)
  refine ⟨_,_,mul_ne_zero hx hx',mul_ne_zero hy hy', fun a => ?_⟩
  rw [Point.mul,Point.mul,Real.log_mul ((v a).pos hx).ne' ((v a).pos hx').ne',
    Real.log_mul ((v a).pos hy).ne' ((v a).pos hy').ne',Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h a),abs_le.mp (h' a)]

lemma neg {f : A → ℝ} (hf : Approximable v f) : Approximable v (-f) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ he
  exact ⟨y,x,hy,hx,fun a => by rw [Pi.neg_apply,← abs_neg]; convert h a using 2; ring⟩

private lemma error (B c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      |(m * Real.log (n+t) - m * Real.log n) - c*t| ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (((c*B)+1)*B/ε))
  have hn := (max_lt_iff.mp h).1
  let m := ⌊c*n⌋₊
  refine ⟨n,m,by exact_mod_cast hn, fun t ht hb => ?_⟩
  have hp := add_pos_of_pos_of_nonneg hn ht
  rw [← mul_sub,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    calc
      _ ≤ (m : ℝ) * (t/n) := by
        rw [← Real.log_div hp.ne' hn.ne']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.log_le_sub_one_of_pos (div_pos hp hn)).trans ?_
        field_simp
        linarith
      _ ≤ (c*n) * (t/n) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc hn.le)) (by positivity)
      _ ≤ _ := by field_simp; linarith
  · have lo : (m : ℝ) * (t/(n+t)) ≤ m * (Real.log (n+t) - Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have q := Real.log_le_sub_one_of_pos (div_pos hn hp)
      rw [Real.log_div hn.ne' hp.ne'] at q
      have : n / (n+t) + t / (n+t) = 1 := by rw [← add_div,div_self hp.ne']
      linarith only [this,q]
    refine (sub_le_sub_left lo _).trans ?_
    have H : (c*(n+t) - (m:ℝ))*t ≤ (n+t)*ε := calc
      _ ≤ ((c*B)+1)*t := mul_le_mul_of_nonneg_right (by
        linarith only [show c*n < (m:ℝ)+1 from Nat.lt_floor_add_one _,
          mul_le_mul_of_nonneg_left hb hc]) ht
      _ ≤ ((c*B)+1)*B := by
        have := ht.trans hb
        gcongr
      _ ≤ _ := ((div_lt_iff₀ he).mp (max_lt_iff.mp h).2).le.trans (by gcongr; linarith)
    field_simp
    linarith only [H]

variable [Finite S] [Nonempty S]

lemma basic_nn (x : Obj K S) (c : ℝ) (hc : 0 ≤ c) : Approximable v (fun a => c * v a x) := by
  intro ε he
  obtain ⟨n,m,hn,h⟩ := error (tensorRank x) c hc ε he
  have : NeZero n := ⟨hn.ne'⟩
  let y : Obj K S := (Raw.label K id (Fin n)).obj
  have hy : y ≠ 0 := Raw.label_ne _ _ _
  obtain ⟨z,hz⟩ := tensorClass_onto (tensorClass y + tensorClass x)
  have hz' : z ≠ 0 :=
    (tensorClass_le.mp (show tensorClass y ≤ tensorClass z by rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _))).ne hy
  refine ⟨_,_,pow_ne_zero m hz',pow_ne_zero m hy, fun a => ?_⟩
  have vy : (v a) y = n := by rw [← Point.value_tensorClass,diag_fin,map_natCast]
  rw [Point.pow,Point.pow,vy,← Point.value_tensorClass,hz,map_add,Point.value_tensorClass,vy,Point.value_tensorClass,
    Real.log_pow,Real.log_pow]
  exact h _ ((v a).nonneg _) ((v a).le_rank _)

lemma basic (x : Obj K S) (c : ℝ) : Approximable v (fun a => c * v a x) := by
  rcases le_total 0 c with h | h
  · exact basic_nn _ _ _ h
  · convert neg v (basic_nn v x _ (neg_nonneg.mpr h)) using 1
    ext; simp

lemma zero : Approximable v 0 := by
  convert basic v 1 0 using 1
  ext; simp

theorem all [TopologicalSpace A] [CompactSpace A]
    (hv : Continuous v) (hi : Function.Injective v)
    (f : A → ℝ) (hf : Continuous f) : Approximable v f := by
  let eval : Obj K S →* C(A,ℝ) := {
    toFun := fun x => ⟨fun a => v a x,(Point.continuous_eval x).comp hv⟩
    map_one' := ContinuousMap.ext fun a => (v a).2.one
    map_mul' := fun x y => ContinuousMap.ext fun a => (v a).mul x y
  }
  let B := Algebra.adjoin ℝ (MonoidHom.mrange eval : Set C(A,ℝ))
  have sep : B.SeparatesPoints := by
    intro a b hab
    obtain ⟨x,hx⟩ : ∃ x, v a x ≠ v b x := by
      by_contra! he
      exact hab (hi (Subtype.ext (funext he)))
    exact ⟨_,⟨eval x,Algebra.subset_adjoin ⟨x,rfl⟩,rfl⟩,hx⟩
  have ok (g) (hg : g ∈ B.toSubmodule) : ∀ c : ℝ, Approximable v (⇑(c • g)) := by
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hg
    induction hg using Submodule.span_induction with
    | mem _ hx => obtain ⟨x,rfl⟩ := hx; exact basic v x
    | zero => intro c; rw [smul_zero]; exact zero v
    | add x y _ _ ix iy => intro c; rw [smul_add]; exact add v (ix c) (iy c)
    | smul r x _ ix => intro c; rw [smul_smul]; exact ix _
  intro ε he
  obtain ⟨⟨g,hg⟩,h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      B sep f hf _ (half_pos he)
  obtain ⟨x,y,hx,hy,hxy⟩ := (show Approximable v g from one_smul ℝ g ▸ ok g hg 1) _ (half_pos he)
  refine ⟨x,y,hx,hy,fun a => ?_⟩
  have : |g a - f a| < ε/2 := h a
  exact (abs_sub_le _ (g a) _).trans
    ((add_le_add (hxy a) this.le).trans (add_halves _).le)


theorem detect (φ : Point K S) (s : Set (Point K S)) (hs : IsClosed s)
    (h : ∀ (x y : Obj K S), x ≠ 0 → y ≠ 0 →
      (∀ ψ ∈ s, (ψ : Point K S) x ≤ ψ y) → φ x ≤ φ y) :
    φ ∈ s := by
  by_contra hφ
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hs isClosed_singleton
    (Set.disjoint_singleton_right.mpr hφ)
  obtain ⟨x,y,hx,hy,k⟩ := all id continuous_id Function.injective_id
    (fun ψ => f ψ - 1/2) (f.continuous.sub continuous_const) (1/4) (by norm_num)
  simp only [id_eq,abs_le] at k
  have e := h x y hx hy (fun ψ hψ =>
    (Real.log_le_log_iff (ψ.pos hx) (ψ.pos hy)).mp
      (by linarith only [k ψ, show f ψ = 0 from h₀ hψ]))
  linarith only [k φ, show f φ = 1 from h₁ rfl, Real.log_le_log (φ.pos hx) e]

end LogApprox

theorem compactLogApprox : CompactApprox := by
  intro K S _ _ _ s hs f hf ε he
  let := isCompact_iff_compactSpace.mp hs
  obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all _ continuous_subtype_val Subtype.val_injective f hf ε he
  exact ⟨x,y,1,hx,hy,Nat.one_pos,fun a => by simpa using h a⟩

theorem pointLogApprox : PointApprox where
  approx f hf ε he := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all id continuous_id Function.injective_id
      _ (hf.mul (continuous_const (y := Real.log 2))) _ (mul_pos he hl)
    refine ⟨x,y,1,hx,hy,Nat.one_pos, fun a => ?_⟩
    rw [Nat.cast_one,div_one,Real.logb,Real.logb,← sub_div,div_sub' hl.ne',
      abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm (Real.log _)]
    exact h a


end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

namespace Copy.Mask

variable {K S X J A B : Type} [Field K]

lemma extract [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  have e (i : L.Leg s) : ∃ j, ∀ x k, P x k → L.coord s x = i → j = k := by
    by_cases hx : ∃ x j, P x j ∧ L.coord s x = i
    · obtain ⟨x,j,hx,rfl⟩ := hx
      exact ⟨j, fun y k hy he => h x y _ _ hx hy ((L.coord_eq_iff ..).mp he.symm)⟩
    exact ⟨Classical.ofNonempty, fun x k hx' he => (hx ⟨x,k,hx',he⟩).elim⟩
  choose f hf using e
  exact ⟨_,(L.at_coord s).then_apply f, fun _ _ hp => hf _ _ _ hp rfl⟩


lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ n : ℕ, n*x ≤ n*(y+ε*c) + d) : x ≤ y := by
  by_contra! hx
  obtain ⟨ε,hε,e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*c < x-y := by
    obtain ⟨ε,hε,e⟩ := exists_between (div_pos (sub_pos.mpr hx)
      (show 0 < |c|+1 by positivity))
    exact ⟨ε,hε,(mul_le_mul_of_nonneg_left
      (show c ≤ |c|+1 by linarith only [le_abs_self c]) hε.le).trans_lt <|
        (lt_div_iff₀ (by positivity)).mp e⟩
  obtain ⟨d,hd⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(x-y-ε*c))
  linarith only [(div_lt_iff₀ (by linarith only [e])).mp hn, hd n]

lemma many [Infinite K] [Finite X] [Fintype A] [Fintype B] [Nonempty A]
    [Fintype J] [Nonempty J]
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (a : A → S) (b : B → S)
    (L : Layout S X) (t : X → K) (j : X → J)
    (read : ∀ i x y, t x ≠ 0 → t y ≠ 0 → L.rel (a i) x y → j x = j y) :
    let M := L.prod (Layout.shared b J)
    let y (z : X × (B → J)) := if ∀ k, z.2 k = j z.1 then t z.1 else 0
    p (lot M y) ≤ p (lot L t) + (p.width (Sum.elim a b) - p.width a)*bits J := by
  intro M y
  by_cases hy : lot M y = 0
  · simp only [hy, OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.zero]
    refine add_nonneg (p.nonneg _) (mul_nonneg (sub_nonneg.mpr <| p.width_mono ?_)
      (bits_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  choose r hr er using fun i => extract L (a i) (fun x k => t x ≠ 0 ∧ j x = k)
    (by rintro x z _ _ ⟨hx,rfl⟩ ⟨hz,rfl⟩; exact read i x z hx hz)
  apply homogenize (p.width (Sum.elim a b)*bits J)
  intro ε hε
  obtain ⟨c,hc⟩ := masks K a b hε
  refine ⟨p.width (Sum.elim a b)*c, fun n => ?_⟩
  obtain ⟨P,chk,hP⟩ := hc (Fin n → J)
  have bill := Fits.mul ((fits_self p (lot L t)).pow n) (hP p)
  let catalyst := (Raw.label K a (Fin n → J)).obj
  have get : (((lot L t)^n) *
      lot (sites a b _) (fun z => if P z then (1:K) else 0)).Res
      ((lot M y)^n * catalyst) := by
    change Obj.Res _ (_ * lot (Layout.shared a _) (shared A (Fin n → J) K))
    rw [← lot_power, ← lot_power, ← lot_prod, ← lot_prod]
    apply res_pull (f := fun z => ((fun d => (z.1 d).1),
      (fun i d => r i (z.1 d).1), (fun k d => (z.1 d).2 k), z.2))
    · intro s x x' h
      refine ⟨fun d => (h.1 d).1, ?_, ?_, h.2⟩
      · rintro i rfl
        exact funext fun d => hr i _ _ (h.1 d).1
      exact fun k e => funext fun d => (h.1 d).2 k e
    · rintro ⟨z,u⟩
      simp only [tmul_apply, tpow_apply]
      by_cases nz : ∀ d, t (z d).1 ≠ 0
      · simp only [er _ _ _ ⟨nz _,rfl⟩, chk, shared, y]
        simp [Finset.prod_ite_zero, funext_iff, forall_comm (α := B) (β := Fin n)]
        rw [← ite_and]
        congr 1
        exact propext and_comm
      · obtain ⟨d,hd⟩ := not_forall.mp nz
        have h := not_ne_iff.mp hd
        have h' : y (z d) = 0 := by simp [y,h]
        rw [Finset.prod_eq_zero (Finset.mem_univ d) h',
          Finset.prod_eq_zero (Finset.mem_univ d) h, zero_mul, zero_mul]
  have pay := ((bill.res get).cancel (Raw.label_ne _ _ _)) (pow_ne_zero _ hy)
  dsimp only [catalyst] at pay
  rw [p.pow, p.label, bits_fun, Nat.card_fin] at pay
  linarith only [pay]

end Copy.Mask

theorem labelCopyBound : LabelCopyBound where
  copy {K S X J A B} _ _ _ _ _ _ _ _ p L t a b read := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    obtain ⟨o⟩ := ‹Nonempty A›
    obtain ⟨j,_,e⟩ := Copy.Mask.extract L (a o) (fun x k => t k x ≠ 0)
      (fun x y j k => read o j k x y)
    let v := ∑ k, t k
    have off x k (h : k ≠ j x) : t k x = 0 :=
      not_ne_iff.mp fun g => h (e x k g).symm
    have hv x : v x = t (j x) x := by
      unfold v
      rw [Finset.sum_apply,Fintype.sum_eq_single (j x)]
      exact off x
    have h := Copy.Mask.many p a b L v j fun i x y hx hy =>
      read i _ _ x y ((hv x) ▸ hx) ((hv y) ▸ hy)
    refine le_trans (p.res ?_) h
    unfold stamp
    apply Copy.res_pull (Layout.local_id _)
    intro z
    rw [Finset.sum_apply, Fintype.sum_eq_single (j z.1)]
    · simp [funext_iff,hv]
    · intro k hk
      simp [off _ _ hk]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.MaskConvexity ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {ι E G K : Type} [Finite ι] [AddCommGroup G] [Field K]
  {v : AbsoluteValue K ℝ}



lemma View.sup_read (V W : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    (V ⊔ W).read x s = V.read x s ⊔ W.comap Shares.base :=
  sup_right_comm (V.comap _) (W.comap _) _

namespace Price

variable [Finite E] [Finite G] (p : PlanePrice v)

lemma maskCost_eq_zero [Nonempty E] [Nonempty ι]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} (h : V.Shared x s) :
    p.maskCost V x s = 0 := by
  obtain ⟨u, hu, h⟩ := h
  let U := View.join fun i => View.copies (s i) (u i)
  have h₁ : p.center (V ⊔ U) = p.center V := p.center_sup_join_copies _ _ h
  have h₂ : p.center ((V ⊔ U).read x s) = p.center (V.read x s) := by
    rw [View.sup_read]
    exact p.center_sup_join_copies s (fun i => u i ∘ Shares.base) fun i =>
      (h i).pull_center ((V.comap_le_read x s).trans (V.read x s).le_center)
  have hh : p.maskCost (V ⊔ U) x s = 0 := by
    apply p.maskCost_eq_zero_of_has _ _ _ u hu
    exact fun i t ht _ _ e => e.1.2 i ht
  simpa only [maskCost, h₁, h₂] using hh

end Price

open scoped Classical




def scaleSites (s : ι → Finset Plane) (r : ℝ) : ι → Finset Plane :=
  fun i => (s i).image (r • ·)

omit [Finite ι] in
@[simp] lemma scaleSites_one (s : ι → Finset Plane) : scaleSites s 1 = s := by
  funext i
  simp [scaleSites]

omit [Finite ι] in
lemma eq_zero_of_mem_scale {s : ι → Finset Plane} {i : ι} {t : Plane}
    (h : t ∈ scaleSites s 0 i) : t = 0 := by
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
  exact zero_smul _ _

lemma View.read_scaleSites_bot (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    (⊥ : View Plane E).read x (scaleSites s r) =
      ((⊥ : View Plane E).read x s).map (r • ·) := by
  simp [View.read, View.map_sup, View.map_copy, View.map_join, View.map_copies, scaleSites]

lemma View.read_scaleSites (V : View Plane E) (x : E → G) (s : ι → Finset Plane) (r : ℝ) :
    V.read x (scaleSites s r) =
      V.comap Shares.base ⊔ ((⊥ : View Plane E).read x s).map (r • ·) := by
  rw [← View.read_scaleSites_bot]
  simp [View.read]

variable [Finite E] [Finite G]

lemma Price.convexOn_cost_read (p : PlanePrice v)
    (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r =>
      (p.cost (V.read x (scaleSites s r)) (T ∘ Shares.base)).unbotD 0) := by
  simp only [V.read_scaleSites]
  exact p.convexOn_cost_sup_scale ..

lemma Price.convexOn_center_read (p : PlanePrice v)
    (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ Set.univ (fun r => p.center (V.read x (scaleSites s r))) := by
  simp only [Price.center, V.center_read]
  exact p.convexOn_cost_read V.center 1 x s

namespace ColdPrice

variable (p : ColdPrice K)

lemma baseline_image_smul (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) {r : ℝ} (hr : 0 ≤ r) :
    p.baseline G (scaleSites s r) = r * p.baseline G s := by
  rw [Price.baseline, Price.baseline, View.read_scaleSites_bot, p.center_hom _ hr]

lemma convexOn_maskCost (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r => p.maskCost V x (scaleSites s r)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro r hr t ht a b ha hb hab
  have h := (p.convexOn_center_read V x s).2 (Set.mem_univ r) (Set.mem_univ t) ha hb hab
  have hmix : 0 ≤ a • r + b • t := (convex_Ici 0) hr ht ha hb hab
  simp only [Price.maskCost, p.baseline_image_smul G s hr, p.baseline_image_smul G s ht,
    p.baseline_image_smul G s hmix]
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, congrArg (· * p.center V) hab]

variable [Nonempty ι]




private lemma at_zero (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) :
    p.cost (V.read x (scaleSites s 0)) (T ∘ Shares.base) = p.cost V T := by
  rw [p.cost_read_of_has_single V T x _ Classical.ofNonempty hx
      (fun t ht => (eq_zero_of_mem_scale ht).symm ▸ hx),
    baseline_image_smul _ _ _ le_rfl, zero_mul, WithBot.coe_zero, add_zero]

private lemma read_ne_bot (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    p.cost (V.read x s) (T ∘ Shares.base) ≠ ⊥ := by
  rw [← p.at_zero V T x s hx, V.read_scaleSites] at h
  rw [← scaleSites_one s, V.read_scaleSites]
  exact (p.cost_sup_map_eq_bot ..).not.mpr h


private lemma secant (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥)
    (i : ι) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hsmall : ∀ z ∈ scaleSites s t i, V.Has z x) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  have hc := (p.convexOn_cost_read V T x s).2 (Set.mem_univ 0) (Set.mem_univ 1)
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, scaleSites_one] at hc
  rw [p.at_zero V T x s hx, p.cost_read_of_has_single V T x _ i hx hsmall,
      p.baseline_image_smul G s ht.1.le, ← lift_unbotD h,
      ← WithBot.coe_add, WithBot.unbotD_coe, WithBot.unbotD_coe] at hc
  exact le_of_mul_le_mul_left (by linarith only [hc]) ht.1



open Filter Topology

private lemma shrink (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (hx : V.Has 0 x) (h : p.cost V T ≠ ⊥) :
    (p.cost V T).unbotD 0 + p.baseline G s ≤
      (p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0 := by
  let i : ι := Classical.ofNonempty
  let Vt (t : ℝ) := V ⊔ View.copies (scaleSites s t i) x
  have h₀ : Vt 0 = V := sup_eq_left.mpr <| View.copies_le_iff.mpr fun _ hz =>
    (eq_zero_of_mem_scale hz).symm ▸ hx
  let F (t : ℝ) := (p.cost ((Vt t).read x s) (T ∘ Shares.base)).unbotD 0
  have hF : Continuous F := by
    have hC : ConvexOn ℝ Set.univ F := by
      simp only [F, Vt, View.sup_read, View.comap_map, scaleSites, ← View.map_copies]
      exact p.convexOn_cost_sup_scale ..
    exact continuousOn_univ.mp (hC.continuousOn isOpen_univ)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 ((p.cost (V.read x s) (T ∘ Shares.base)).unbotD 0)) := by
    simpa only [F, h₀] using (hF.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hm : p.cost V T ≤ p.cost (Vt t) T := p.cost_mono le_sup_left T
  refine le_trans ?_ (p.secant (Vt t) T x s (hx.mono le_sup_left)
    (ne_bot_of_le_ne_bot h hm) i t ht
    (fun z hz => (View.has_copies hz x).mono le_sup_right))
  exact add_le_add_left (WithBot.unbotD_mono h hm) _


lemma le_cost_read_aux (V : View Plane E) (T : E → K) (x : E → G) (s : ι → Finset Plane) :
    p.cost V T + ↑(p.baseline G s) ≤ p.cost (V.read x s) (T ∘ Shares.base) := by
  -- Reduce to the case the signal is already available at the center.
  let W := V ⊔ View.copy 0 x
  have hw : W.Has 0 x := (View.has_copy _ _).mono le_sup_right
  have e : W.read x s = V.read x s := by
    rw [View.sup_read, View.comap_copy]
    apply sup_eq_left.mpr
    apply View.copy_le_iff.mpr
    intro a b h
    exact a.sum_part.symm.trans ((congrArg (fun p => ∑ᶠ i, p i) (h.2.1 rfl)).trans b.sum_part)
  rw [← e]
  refine le_trans (add_le_add_left (p.cost_mono (show V ≤ W from le_sup_left) T) _) ?_
  rcases eq_or_ne (p.cost W T) ⊥ with hc | hc
  · simp [hc]
  rw [← lift_unbotD hc, ← WithBot.coe_add, ← lift_unbotD (p.read_ne_bot W T x s hw hc),
    WithBot.coe_le_coe]
  exact p.shrink W T x s hw hc

lemma maskCost_nonneg [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) :
    0 ≤ p.maskCost V x s := by
  rw [Price.maskCost, sub_nonneg, le_sub_iff_add_le', ← WithBot.coe_le_coe,
    WithBot.coe_add, Price.coe_center, Price.coe_center, View.center_read]
  exact p.le_cost_read_aux V.center 1 x s

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofInsertion ===
section




section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

variable {R K L X Y I J D : Type} [CommRing R] [Field K]
  [Fintype Y] [Finite I] [Finite J] [Nonempty J] [Finite D] [Nonempty D]
  (S : Setup R K) {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
  (hreg : Regular r a A) (hf : Full r a A)
  (B : Y → R) {b : J → Pair} (hb : Regular r b (fun _ => B))
  {g : PL} (h0 : env b 0 < g 0)
  {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
  {v : D → Pair} {c : Pair} (hv : TopTap v c)
  (he : g + hinges l ≤ env v)
  (htap : ∀ i, (model r (boxed a l) (fun ix => A ix.1)).Taps
    (Signal.lin B Signal.var) (v i))

include hreg hf hb h0 hl hv he htap

lemma cost_insertion :
    S.cost r (Sum.elim a b) (Sum.elim A (fun _ => B)) ≤
      S.cost r a A + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  -- Extrude both models. Both costs go up by the same amount.
  have hf' : Full r (Sum.elim a b) (Sum.elim A (fun _ => B)) := by
    intro y
    obtain ⟨i, hi, hi'⟩ := hf y
    exact ⟨.inl i, hi, hi'⟩
  rw [← (EReal.addLECancellable_coe
      (Fintype.card Y * ∫ p, hinges l p ∂bose S.t)).add_le_add_iff_right,
    add_right_comm (S.cost r a A),
    ← S.cost_boxed _ _ _ hreg hf hl, ← S.cost_boxed _ _ _ (hreg.join hb) hf' hl]
  -- In the extruded system apply the scalar increment bound.
  have hb' (i) : Below (boxed b l i) c := by
    have h : env (boxed b l) 0 < env v 0 := by
      rw [env_boxed]
      exact (add_lt_add_left h0 (hinges l 0)).trans_le (he 0)
    have hi := (le_env (boxed b l) i 0).trans_lt h
    have hc := hv.near.self_of_nhds
    simp only [PL.sub_apply, Pair.pl_apply, Pair.apply_zero, sub_eq_zero] at hi hc
    exact .inr (hi.trans_eq hc)
  have hs := S.le_add_excess _ _ 1 (boxed b l) hv hb' htap
  rw [model_addTaps _ _ _ _ (fun _ => B)] at hs
  refine le_trans ?_ (hs.trans ?_)
  · -- The family of extruded taps of the joint model
    -- is just the union after extruding separately.
    apply S.cost_mono_reindex
    rintro ⟨(i | j), x⟩
    · exact ⟨.inl (i, x), rfl, rfl⟩
    · exact ⟨.inr (j, x), rfl, rfl⟩
  · -- Compare the excesses, using domination of the
    -- would-be read (plus hinges) by the tap envelope.
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    refine integral_mono_of_nonneg (.of_forall (fun _ => posPart_nonneg _))
      (PL.integrable_excess h0 S.t) (.of_forall fun p => ?_)
    simp only [env_boxed, PL.add_apply]
    refine max_le_max ?_ le_rfl
    exact (sub_le_sub_left (he p) _).trans_eq (add_sub_add_right_eq_sub _ _ _)


lemma insertion [Finite L] [Finite X] (T : Bose R L X)
    (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun _ => Signal.lin B z)).press S.P S.t w ≤
      T.press S.P S.t w + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  have hc : AddLECancellable (S.cost r a A) := by
    obtain ⟨_, h⟩ := S.exists_cost hreg
    rw [h]
    exact EReal.addLECancellable_coe _
  rw [← hc.add_le_add_iff_right, add_right_comm (T.press S.P S.t w), add_assoc]
  exact (S.increment r a A b (fun _ => B) T z w hr ha).trans
    (add_le_add_right (S.cost_insertion hreg hf B hb h0 hl hv he htap) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

private theorem laws {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) :
    Laws p where
  prod := pressure_prod p
  finite := fun a h => pressure_finite p a h
  reindex := pressure_reindex p
  label := pressure_label p
  face := pressure_face p
  diagonal := pressure_diagonal p
  kernel := by
    intro L X I Y J _ _ _ _ _ a b R _ φ hv U hl hp hfin hcoeff η hscore
    exact pressure_kernel p a b φ hv U hl hp hfin hcoeff hscore
  kernel_copy := by
    intro L X I L' Y J _ _ _ _ _ _ a b R _ φ hv f B hf Q s g hl U hp hfin hcoeff η hscore
    exact Transform.pressure ⟨φ, hv, f, B, hf, s, g, hl, U, hp, hfin, hcoeff, hscore⟩ p
  convex := pressure_convex p
  translate := pressure_translate p
  wire := fun a x i h => pressure_wire p a x i h

theorem law : Law := ⟨laws⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceImage ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K F E S : Type} [Field K] [Field F] [Field E]

lemma base_id (x : Obj K S) : Obj.base (RingHom.id K) x = x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_base (σ : K →+* F) (τ : F →+* E) (x : Obj K S) :
    Obj.base τ (Obj.base σ x) = Obj.base (τ.comp σ) x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl

lemma base_ne (σ : K →+* F) {x : Obj K S} (hx : x ≠ 0) : Obj.base σ x ≠ 0 :=
  mt (Obj.base_eq_zero σ x).mp hx

def Point.base (σ : K →+* F) (φ : Point F S) : Point K S :=
  ⟨fun x => φ (Obj.base σ x), {
    zero := by rw [map_zero,φ.2.zero]
    one := by rw [map_one,φ.2.one]
    nonneg := fun _ => φ.nonneg _
    res := fun h => φ.res (h.base σ)
    mul := fun _ _ => by rw [map_mul,Point.mul]
    direct := fun L t h => by
      change φ (Raw.of L (fun i => σ ((∑ j, t j) i))).obj = _
      rw [show (fun i => σ ((∑ j, t j) i)) = ∑ j, σ ∘ t j by ext; simp]
      exact φ.2.direct L _ (fun s j k x y hx hy => h s j k x y
        (by simpa using hx) (by simpa using hy))
  }⟩

lemma not_nf_real_card (f : ℝ → F) (hf : Function.Injective f) : ¬ NumberField F := by
  intro h
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact not_countable hf.countable


lemma exists_big (K : Type) [Field K] :
    ∃ (F : Type) (_ : Field F) (_ : K →+* F), ¬ NumberField F ∧ Infinite F := by
  let F := FractionRing (MvPolynomial ℝ K)
  let f : ℝ → F := algebraMap (MvPolynomial ℝ K) F ∘ MvPolynomial.X
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp MvPolynomial.X_injective
  exact ⟨F,_,algebraMap K F,not_nf_real_card f hf,Infinite.of_injective _ hf⟩

namespace Full

variable [Finite S]


lemma exchange {x y : Obj K S} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S, p.width id = 1 → p.ρ x ≤ p.ρ y) :
    AsymptoticOrder {x} {y} := by
  apply AsymptoticOrder.of_prices _ _ (Set.finite_singleton x) (.singleton hx) (Set.finite_singleton y)
    (.singleton hy)
  intro p z' e
  obtain rfl : z' = x := e
  refine ⟨_,Set.mem_singleton _,?_⟩
  rcases (p.width_nonneg id).eq_or_lt with z | hw
  · rw [collapsed p z.symm,collapsed p z.symm]
  · have t := h _ (norm_width p hw)
    rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_of _ hx,OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_of _ hy,
      Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at t
    rw [← norm_un p hw,← norm_un p hw y]
    exact mul_le_mul_of_nonneg_left t hw.le

lemma compact_prices : IsCompact {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S | p.width id = 1} := by
  refine (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.compact (fun _ _ => 1)).of_isClosed_subset
    (isClosed_eq (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_eval _) continuous_const) ?_
  exact fun p h a b => (p.d_width id a b).trans (le_of_eq h)

variable [Nonempty S]

lemma priced (σ : K →+* F) (φ : Point K S)
    (h : ∀ x y : Obj K S, x ≠ 0 → y ≠ 0 →
      AsymptoticOrder {Obj.base σ x} {Obj.base σ y} → φ x ≤ φ y) :
    ∃ p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x := by
  let s := {p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S | p.width id = 1}
  let : CompactSpace s := isCompact_iff_compactSpace.mp compact_prices
  let f (p : s) : Point K S := Point.base σ ⟨_, isPoint p.val p.prop⟩
  have cf : Continuous f := by
    apply Point.continuous_of
    intro x
    change Continuous (fun p : s => p.val.ρ (Obj.base σ x))
    by_cases z : Obj.base σ x = 0
    · simp [z]
      exact continuous_const
    simp_rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_of _ z]
    exact continuous_const.rpow ((OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_eval _).comp continuous_subtype_val)
      fun _ => .inl (by norm_num)
  have hit : φ ∈ Set.range f := by
    refine LogApprox.detect φ _ (isCompact_range cf).isClosed ?_
    intro x y hx hy g
    exact h x y hx hy (exchange (base_ne σ hx) (base_ne σ hy)
      (fun p hp => g _ (Set.mem_range_self (⟨p,hp⟩ : s))))
  obtain ⟨p,rfl⟩ := hit
  exact ⟨_,p.prop,fun _ => rfl⟩

lemma priced_nf (σ : K →+* F) (nf : ¬ NumberField F) (φ : Point K S) :
    ∃ p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S, p.width id = 1 ∧ ∀ x, p.ρ (Obj.base σ x) = φ x :=
  priced σ φ (fun _ _ _ hy => PowerComparison.compare σ nf φ hy)

lemma extension (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x := by
  constructor
  · intro h
    obtain ⟨E,_,τ,nf,_⟩ := exists_big F
    obtain ⟨p,hp,hp'⟩ := priced_nf (τ.comp σ) nf (⟨f,h⟩ : Point K S)
    refine ⟨Point.base τ ⟨_, isPoint p hp⟩, fun x => ?_⟩
    change p.ρ (Obj.base τ _) = _
    rw [base_base]
    exact hp' x
  · rintro ⟨φ,hφ⟩
    rw [← funext hφ]
    exact (Point.base σ φ).prop

end Full

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Baseline ===
section




section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Profile Read
open scoped Pointwise

variable {K E ι κ : Type} [Field K] [Finite ι] [Finite κ]



lemma View.Shared.group {G : Type} [AddCommGroup G]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} {t : κ → Finset Plane}
    (ht : V.Shared x t) (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    V.Shared x s := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨u, hsum, hu⟩ := ht
  choose k hk using h
  replace hk : ∀ j, V.center.HoldsOn (s (k j)) (u j) := fun j =>
    (View.holdsOn_hull_iff.mpr (hu j)).subset fun _ ha =>
      span_le_span.mp (hk j) (Cell.mem_hull ha)
  refine ⟨fun i e => ∑ j : {j // k j = i}, u j e, ?_, fun i => ?_⟩
  · intro e
    simpa only [finsum_eq_sum_of_fintype] using
      (Fintype.sum_fiberwise k (fun j => u j e)).trans
        (by simpa [finsum_eq_sum_of_fintype] using hsum e)
  · have holds (j : {j // k j = i}) : V.center.HoldsOn (s i) (u j) := by
      simpa only [j.property] using hk j
    exact (View.HoldsOn.pi holds).map (fun f => ∑ j, f j)

namespace ColdPrice

variable (p : ColdPrice K) [Nonempty ι] [Nonempty κ]

section
variable {G : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E]
variable (V : View Plane E) (x : E → G)


lemma maskCost_group {s : ι → Finset Plane} {t : κ → Finset Plane}
    (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  have e := p.maskCost_swap V x s x t
  rw [p.maskCost_eq_zero ((V.shared_read x t).group h), add_zero] at e
  rw [← e]
  exact le_add_of_nonneg_right (p.maskCost_nonneg ..)

lemma maskCost_comp (s : ι → Finset Plane) (f : κ → ι) (hf : Function.Surjective f) :
    p.maskCost V x (s ∘ f) = p.maskCost V x s := by
  refine le_antisymm (p.maskCost_group _ _ ?_) (p.maskCost_group _ _ fun j => ⟨f j, le_rfl⟩)
  intro i
  obtain ⟨j, rfl⟩ := hf i
  exact ⟨j, le_rfl⟩

end

variable (G : Type) [AddCommGroup G] [Finite G]

private lemma freshCost_eq_of_min (s : ι → Finset Plane) (i : ι)
    (h : ∀ j, span (s i) ≤ span (s j)) :
    p.freshCost G s = value G (span (s i)) := by
  rw [← p.freshCost_single]
  exact le_antisymm (p.maskCost_group _ _ fun _ => ⟨i, le_rfl⟩)
    (p.maskCost_group _ _ fun j => ⟨(), h j⟩)



private def shift (z x : Finset Plane) : Finset Plane := insert 0 x + insert 0 z

private lemma span_shift (z x : Finset Plane) :
    span (shift z x) = span x + span z := by
  simp [shift, span_add]

private lemma mask_shift (s : ι → Finset Plane) (z : Finset Plane) :
    mask (shift z ∘ s) = mask s + span z := by
  apply Profile.ext; intro a
  exact mask_transform_apply s _ a (· + span z a) (fun _ _ h => add_le_add_left h _)
    (by simp [span_shift])

omit [Nonempty ι] in
private lemma baseline_shift_le (s : ι → Finset Plane) (z : Finset Plane) :
    p.baseline G (shift z ∘ s) ≤
      p.baseline G s + p.baseline G (fun _ : ι => z) := by
  let pairs (i : ι) := insert 0 (s i) ×ˢ insert 0 z
  -- Place shares at pairs, then move by addition (or first/second projection).
  let V : View (Plane × Plane) (Shares ι (fun _ : Unit => (0 : G))) :=
    View.join (fun i => View.copies (pairs i) (fun a => a.part i))
  have move (f : Plane × Plane → Plane) (t : ι → Finset Plane)
      (h : ∀ r : Plane, r ≠ 0 → ∀ i, r ∈ (pairs i).image f ↔ r ∈ t i) :
      p.baseline G t = p.center (V.map f) := by
    apply p.center_congr id Function.surjective_id
    apply View.center_ext
    intro r hr a b
    simp [V, View.map_join, View.map_copies, h r hr, hr]
  rw [move Prod.fst s (by simp +contextual [pairs, Finset.product_image_fst]),
    move Prod.snd (fun _ => z) (by simp +contextual [pairs, Finset.product_image_snd]),
    move (fun x => x.1 + x.2) _ (by simp [pairs, Finset.image_add_product, shift])]
  exact p.center_map_add_le V Prod.fst Prod.snd

private lemma freshCost_shift_ge (s : ι → Finset Plane) (z : Finset Plane) :
    p.freshCost G s + value G (span z) ≤ p.freshCost G (shift z ∘ s) := by
  cases nonempty_fintype ι
  let t : ι → Finset Plane := fun _ => z
  have totals : total G (shift z ∘ s) = total G s + total G t := by
    simp [total, t, span_shift, value_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have ez : p.freshCost G t = value G (span z) :=
    p.freshCost_eq_of_min G t (Classical.arbitrary ι) (fun _ => le_rfl)
  rw [← ez, freshCost_eq, freshCost_eq, freshCost_eq, totals, sub_add_sub_comm]
  exact sub_le_sub_left (p.baseline_shift_le G s z) _



private def cons (x : Finset Plane) (t : ι → Finset Plane) :
    Unit ⊕ ι → Finset Plane := Sum.elim (fun _ => x) t

private lemma mask_cons (x : Finset Plane) (t : ι → Finset Plane) :
    mask (cons x t) = span x ⊓ mask t := by
  rw [cons, mask_sumElim, mask_const]

section
variable (ih : ∀ t : ι → Finset Plane, p.freshCost G t = value G (mask t))
include ih

private lemma le_freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    value G (mask (cons x t)) ≤ p.freshCost G (cons x t) := by
  let u (i : ι) := t i ∪ x
  -- The concatenation with the enlarged tail simplifies to its first cell.
  have he : p.freshCost G (cons x u) = value G (span x) := by
    refine p.freshCost_eq_of_min G (cons x u) (.inl ()) ?_
    rintro (_ | i)
    · exact le_rfl
    exact span_mono Finset.subset_union_right
  -- This inequality is just C(x,t) ≤ C(x,u).
  have h : value G (mask t) - p.freshCost G (cons x t) ≤
      value G (span x ⊔ mask t) - value G (span x) := by
    rw [sup_comm, ← mask_union_span, ← ih t, ← ih u, ← he,
      cons, cons, ← maskCost_copies, ← maskCost_copies]
    exact p.maskCost_group _ _ (fun i => ⟨i, span_mono Finset.subset_union_left⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]

private lemma freshCost_cons_le_convex (x : Finset Plane) (t : ι → Finset Plane)
    (y : Finset Plane) (hy : mask t = span y) :
    p.freshCost G (cons x t) ≤ value G (mask (cons x t)) := by
  -- When the tail profile is convex, C(x,y) ≤ C(x,t).
  have h : value G (span x ⊔ mask t) - value G (span x) ≤
      value G (mask t) - p.freshCost G (cons x t) := by
    rw [← ih, cons, ← maskCost_copies, hy, ← span_union,
      ← p.center_copies_value, ← p.center_copies_value, View.copies_union,
      ← p.maskCost_single]
    exact p.maskCost_group _ _ (fun i => ⟨(), hy ▸ mask_le t i⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]

private lemma freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    p.freshCost G (cons x t) = value G (mask (cons x t)) := by
  refine le_antisymm ?_ (p.le_freshCost_cons G ih x t)
  obtain ⟨z, y, eq⟩ := (mask t).exists_add_span
  -- Shift all cells to reach that convex case.
  apply (add_le_add_iff_right (value G (span z))).mp
  refine (p.freshCost_shift_ge G (cons x t) z).trans ?_
  have ec : shift z ∘ cons x t = cons (shift z x) (shift z ∘ t) := by
    funext i
    cases i <;> rfl
  rw [← value_add, ← mask_shift, ec]
  exact p.freshCost_cons_le_convex G ih _ _ y ((mask_shift t z).trans eq)

end

theorem freshCost_eq_value (s : ι → Finset Plane) :
    p.freshCost G s = value G (mask s) := by
  cases nonempty_fintype ι
  refine Fintype.induction_subsingleton_or_nontrivial
    (P := fun α _ => ∀ [Nonempty α] (s : α → Finset Plane),
      p.freshCost G s = value G (mask s))
    ι ?_ ?_ s
  · intro α _ _ _ t
    let i := Classical.arbitrary α
    rw [show t = fun _ => t i from funext fun _ => congrArg t (Subsingleton.elim ..),
      mask_const]
    exact p.freshCost_eq_of_min G _ i (fun _ => le_rfl)
  · intro α _ _ ih _ t
    classical
    -- Separate off one mask cell.
    let i := Classical.arbitrary α
    have : Nonempty {j // j ≠ i} :=
      (exists_ne i).elim fun j hj => ⟨⟨j, hj⟩⟩
    specialize ih {j // j ≠ i} (Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
    let f : Unit ⊕ {j // j ≠ i} → α := Sum.elim (fun _ => i) Subtype.val
    have hf : Function.Surjective f := by
      intro j
      by_cases hj : j = i
      · exact ⟨.inl (), hj.symm⟩
      · exact ⟨.inr ⟨j, hj⟩, rfl⟩
    have et : t ∘ f = cons (t i) (t ∘ Subtype.val) := by funext j; cases j <;> rfl
    rw [← mask_comp t f hf, freshCost, ← p.maskCost_comp _ _ t f hf, et]
    exact p.freshCost_cons G ih _ _

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofPath ===
section




open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]



private lemma differences [Finite Y] (r : Y → Pair) :
    ∃ l : List Pair, (∀ d ∈ l, d.b < 0) ∧
      ∀ y z, (r y).b < (r z).b → r y - r z ∈ l := by
  classical
  let := Fintype.ofFinite Y
  let f (i : Y × Y) := r i.1 - r i.2
  refine ⟨((Finset.univ.image f).filter (·.b < 0)).toList, ?_, ?_⟩
  · simp only [Finset.mem_toList, Finset.mem_filter]
    exact fun _ h => h.2
  · intro y z h
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_image, Pair.sub_b]
    exact ⟨⟨(y, z), Finset.mem_univ _, rfl⟩, sub_neg.mpr h⟩

private lemma mem_box {d : Pair} {l : List Pair} (h : d ∈ l) : d ∈ box l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · simpa [e] using box_cons_right (zero_box l) a
    · exact box_cons_left (ih h) _

private lemma below_of_le (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {x y} (h : (r x).b ≤ (r y).b) : Below (r x) (r y) :=
  h.eq_or_lt.imp (fun e => congrArg r (hinj e)) id

-- At any given momentum, apply the greedy shift to the summand
-- minimizing placement value (breaking ties by lowest intercept).
-- This placement is also available for every other summand in the
-- path: toggle just one shift.
private lemma common_at (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {l : List Pair} (hd : ∀ y z, (r y).b < (r z).b → r y - r z ∈ l)
    {s : Finset Y} (hs : s.Nonempty) (p : Plane) :
    ∃ y ∈ s, ∃ x ∈ box l, x p = hinges l p ∧
      ∀ z ∈ s, r y + x - r z ∈ box l := by
  obtain ⟨y, hy, hmin⟩ := s.exists_min_image (fun y => toLex (r y p, (r y).b)) hs
  obtain ⟨x, hx, he, ht⟩ := box_greedy l p
  refine ⟨y, hy, x, hx, he, fun z hz => ?_⟩
  obtain ⟨hv, htie⟩ := Prod.Lex.toLex_le_toLex'.mp (hmin z hz)
  rw [add_comm, add_sub_assoc]
  rcases lt_trichotomy (r y).b (r z).b with h | h | h
  · have h' := ht _ (hd y z h)
    rw [Pair.sub_apply, ite_eq_left (sub_nonpos.mpr hv)] at h'
    exact h'
  · obtain rfl := hinj h
    simpa
  · have h' := ht _ (hd z y h)
    have hpos : 0 < r z p - r y p :=
      sub_pos.mpr (hv.lt_of_ne (fun e => h.not_ge (htie e)))
    rw [Pair.sub_apply, ite_eq_right hpos.not_ge, neg_sub] at h'
    exact h'

-- Collect all common placements for all paths into a finite
-- envelope. Here d is the pivot map, i₀ the reference path.
private lemma common_taps [Finite Y] (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    {s : I → Finset Y} {g : PL}
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p)
    (d : I → Y) (hmem : ∀ i, d i ∈ s i)
    (hmin : ∀ i, ∀ y ∈ s i, (r (d i)).b ≤ (r y).b)
    (i₀ : I) (hmax : ∀ i, (r (d i)).b ≤ (r (d i₀)).b) :
    ∃ (l : List Pair) (_ : ∀ a ∈ l, a.b < 0)
      (D : Type) (_ : Finite D) (_ : Nonempty D) (v : D → Pair),
      TopTap v (r (d i₀)) ∧ g + hinges l ≤ env v ∧
      ∀ k, ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := by
  obtain ⟨l, hl, hd⟩ := differences r
  let D := {yx : Y × box l // ∃ i, ∀ y ∈ s i, r yx.1 + yx.2 - r y ∈ box l}
  let v (k : D) := r k.val.1 + k.val.2
  have hv (k) : ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := k.prop
  have hc (y) (hy : y ∈ s i₀) : r (d i₀) + 0 - r y ∈ box l := by
    rw [add_zero]
    rcases below_of_le r hinj (hmin i₀ y hy) with e | h
    · rw [e, sub_self]
      exact zero_box l
    · exact mem_box (hd _ _ h)
  let k₀ : D := ⟨(d i₀, ⟨0, zero_box l⟩), i₀, hc⟩
  have : Nonempty D := ⟨k₀⟩
  refine ⟨l, hl, D, inferInstance, inferInstance, v, ⟨⟨k₀, add_zero _⟩, ?_⟩, ?_, hv⟩
  · intro k
    obtain ⟨i, hi⟩ := hv k
    simpa using (box_below hl (hi _ (hmem i))).add (below_of_le r hinj (hmax i))
  · intro p
    obtain ⟨i, hi⟩ := hg p
    obtain ⟨y, hy, x, hx, he, hall⟩ := common_at r hinj hd ⟨_, hmem i⟩ p
    apply le_trans _ (le_env v ⟨(y, ⟨x, hx⟩), i, hall⟩ p)
    change _ ≤ (r y + x) p
    rw [Pair.add_apply, he]
    exact add_le_add_left (hi y hy) _



private noncomputable def coeff (s : Finset Y) : Y → R := by
  classical
  exact fun y => if y ∈ s then 1 else 0

private lemma coeff_out {s : Finset Y} {y : Y} (hy : y ∉ s) : coeff (R := R) s y = 0 :=
  ite_eq_right hy

section

variable [Fintype Y]

private lemma lin_coeff (s : Finset Y) (x : Y → Signal R L X) :
    Signal.lin (coeff s) x = ∑ y ∈ s, x y := by
  classical
  simp [Signal.lin, coeff, ite_smul]

private lemma lin_sub (A B : Y → R) (x : Y → Signal R L X) :
    Signal.lin (A - B) x = Signal.lin A x - Signal.lin B x := by
  simp [Signal.lin, sub_smul, Finset.sum_sub_distrib]

end


lemma Setup.path_bound [Finite L] [Finite X] [Finite Y] [Finite I] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h0 : env b 0 < g 0)
    (x : Y → Signal R L X) (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    (hx : ∀ y, T.Taps (x y) (r y))
    (s : I → Finset Y) (hs : ∀ i, (s i).Nonempty)
    (hz : ∀ i, ∑ y ∈ s i, x y = z)
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  let := Fintype.ofFinite Y
  -- Choose pivots d i and a best reference path i₀.
  obtain ⟨ig, hig⟩ := hg 0
  have : Nonempty I := ⟨ig⟩
  choose d hmem hmin using fun i =>
    (s i).exists_min_image (fun y => (r y).b) (hs i)
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => (r (d i)).b)
  -- Model taps the relation (reference path minus given path)
  -- at each pivot, and includes all coordinate taps.
  let B := coeff (R := R) (s i₀)
  let A := Sum.elim coord (fun i => B - coeff (s i))
  let a := Sum.elim r (fun i => r (d i))
  have hf : Full r a A := fun y => ⟨.inl y, rfl, rfl⟩
  have hreg : Regular r a A := by
    rintro (y | i) u hu
    · obtain rfl : u = y := of_not_not fun h => hu (coord_ne h)
      exact .refl _
    · apply below_of_le r hinj
      by_cases h : u ∈ s i
      · exact hmin i u h
      · have hm : u ∈ s i₀ := by
          by_contra hn
          exact hu (show coeff (s i₀) u - coeff (s i) u = (0 : R) by
            rw [coeff_out hn, coeff_out h, sub_zero])
        exact (hmax i).trans (hmin i₀ u hm)
  have hb : Regular r b (fun _ => B) := by
    intro j y hy
    have hm : y ∈ s i₀ := of_not_not fun h => hy (coeff_out h)
    have hj : (b j).b ≤ env b 0 := by simpa using le_env b j 0
    have hc : g 0 ≤ (r (d ig)).b := by simpa using hig _ (hmem ig)
    exact .inr ((hj.trans_lt h0).trans_le ((hc.trans (hmax ig)).trans (hmin i₀ y hm)))
  -- Actual system meets all model requests. The relations
  -- evaluate to zero.
  have hB : Signal.lin B x = z := (lin_coeff _ _).trans (hz _)
  have ha : ∀ j, T.Taps (Signal.lin (A j) x) (a j) := by
    rintro (y | i)
    · simpa [a, A] using hx y
    · simp only [A, Sum.elim_inr, lin_sub, hB, lin_coeff, hz, sub_self]
      exact .zero _
  -- After extrusion the model has the required taps.
  obtain ⟨l, hl, D, _, _, v, hv, he, hall⟩ :=
    common_taps r hinj hg d hmem hmin i₀ hmax
  rw [← hB]
  refine S.insertion hreg hf B hb h0 hl hv he ?_ T x w hx ha
  let M := model r (boxed a l) (fun ix => A ix.1)
  intro k
  obtain ⟨i, hi⟩ := hall k
  -- Recover the path sum from coordinate taps, and add
  -- the relation, all at the common placement.
  have hp : M.Taps (Signal.lin (coeff (s i)) Signal.var) (v k) := by
    rw [lin_coeff]
    refine Taps.sum fun y hy => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨(.inl y, ⟨_, hi y hy⟩), add_sub_cancel _ _, rfl⟩
  have hr : M.Taps (Signal.lin (B - coeff (s i)) Signal.var) (v k) :=
    model_taps_of_mem ⟨(.inr i, ⟨_, hi _ (hmem i)⟩), add_sub_cancel _ _, rfl⟩
  simpa only [lin_sub, sub_add_cancel, M] using hr.add hp

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Proof ===
section





namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

local instance : Graded.Law := Graded.law

private theorem laws {R K : Type} [CommRing R] [Field K]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) : LawAt P t where
  press_empty := press_empty P t
  press_comap := press_comap P t
  press_prod T U w u := press_prod P t T U w u
  press_addRows T r w := press_addRows P t T r w ht
  press_mono := press_mono P ht
  press_convex := press_convex P t
  shift_le := shift_le P ht
  model_translate r a A s := model_translate P t r a A s
  affine_lower := affine_lower P t
  increment := increment P ht
  wire := wire P ht

theorem law : Law where
  at_scale := laws

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BaseChange ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K F S T : Type} [Field K] [Field F]


def PriceLift (σ : K →+* F) (p : Obj K S → ℝ) (q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S) : Prop :=
  ∀ x, q (Obj.base σ x) = p x

lemma PriceLift.d {σ : K →+* F} {p : Obj K S → ℝ} {q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S} (h : PriceLift σ p q)
    (a b : S) :
    q.d a b = p (Raw.edge K a b (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_edge]; rfl

lemma PriceLift.width {σ : K →+* F} {p : Obj K S → ℝ} {q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S} (h : PriceLift σ p q)
    {I : Type} [Finite I] (f : I → S) :
    q.width f = p (Raw.label K f (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_label]; rfl


lemma lift_global (σ : K →+* F) (p : Obj K S → ℝ)
    (h : ∀ s : Finset S, ∃ q,
      PriceLift σ (fun x => p (Obj.map (Subtype.val : s → S) x)) q) :
    ∃ q, PriceLift σ p q := by
  let C (s : Finset S) : Set (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S) :=
    {q | ∀ x, x.supp ⊆ (s : Set S) → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ g _ hq x hx => hq x (hx.trans g)
  let D (a b : S) := p (Raw.edge K a b (Fin 2)).obj
  have step (s : Finset S) (f : S → s)
      (e : Set.EqOn (Subtype.val ∘ f) id s) :
      ∃ q ∈ C s, ∀ a ∈ s, ∀ b ∈ s, q.d a b = D a b := by
    obtain ⟨v,hv⟩ := h s
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_apply, Obj.map_base, hv]
      dsimp only
      rw [Obj.map_map,
        Obj.map_congr (e.mono hx), Obj.map_id]
    · rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hv.d,← Raw.map_obj,Raw.map_edge]
      exact congrArg₂ D (e ha) (e hb)
  cases isEmpty_or_nonempty S
  · obtain ⟨q,hq,_⟩ := step ∅ isEmptyElim (fun x => isEmptyElim x)
    exact ⟨q,fun x => hq x (fun {a} => isEmptyElim a)⟩
  obtain ⟨q,_,hq⟩ := glue D C closed mono (by
    intro s _
    exact step s (fun a => if ha : a ∈ s then ⟨a,ha⟩ else Classical.ofNonempty)
      (fun _ ha => by simp [Finset.mem_coe.mp ha]))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩

lemma lift_zero (σ : K →+* F) (p : Obj K S → ℝ) (h : ∀ x, p x = 0) :
    ∃ q, PriceLift σ p q := ⟨0, fun x => (h x).symm⟩

lemma lift_scaled (σ : K →+* F)
    (φ : Point K S) (a : ℝ) (ha : 0 ≤ a) {p : Obj K S → ℝ}
    (hp : ∀ x, p x = a * Real.logb 2 (φ x))
    (q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S) (hq : ∀ x, q.ρ (Obj.base σ x) = φ x) :
    ∃ r, PriceLift σ p r := by
  refine ⟨q.scale a ha,fun x => ?_⟩
  rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.scale_apply,hp,← hq,Full.log]

lemma price_id {p : Obj K S → ℝ} (h : ∃ q, PriceLift (RingHom.id K) p q) : IsPrice p := by
  obtain ⟨q,hq⟩ := h
  rw [show p = (q : Obj K S → ℝ) by funext; rw [← hq,base_id]]
  exact q.spec

lemma scaled_lone [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0 := by
  refine ⟨?_,Or.inl⟩
  rintro (g|⟨φ,a,_,g⟩) x
  · exact g x
  rw [g]
  by_cases z : x = 0
  · simp [z,φ.2.zero]
  rw [show φ x = φ 1 from le_antisymm (φ.res (res_lone one_ne_zero x)) (φ.res (res_lone z 1)),
    φ.2.one,Real.logb_one,mul_zero]

lemma Scaled.base (σ : K →+* F) {p : Obj F S → ℝ} (h : Scaled p) :
    Scaled (fun x => p (Obj.base σ x)) := by
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact Or.inl (fun _ => g _)
  exact Or.inr ⟨φ.base σ,a,ha,fun _ => g _⟩

lemma Scaled.lift [Finite S] (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : Scaled p) :
    ∃ q, PriceLift σ p q := by
  cases isEmpty_or_nonempty S
  · exact lift_zero σ p ((scaled_lone p).mp h)
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact lift_zero σ p g
  obtain ⟨q,_,hq⟩ := Full.priced_nf σ nf φ
  exact lift_scaled σ φ a ha.le g q hq

lemma IsRates.lift (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : IsRates p) :
    ∃ q, PriceLift σ p q :=
  lift_global σ p (fun s => (h s).lift σ nf)

lemma Rates.big (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (_ : ¬ NumberField E)
      (_ : Infinite E) (q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price E S),
      PriceLift σ (p : Obj K S → ℝ) q := by
  obtain ⟨E,_,σ,nf,ie⟩ := exists_big K
  exact ⟨E,_,σ,nf,ie,p.2.lift σ nf⟩

lemma IsRates.base (σ : K →+* F) {p : Obj F S → ℝ} (h : IsRates p) :
    IsRates (fun x => p (Obj.base σ x)) := by
  intro s
  simp_rw [← Obj.map_base]
  exact (h s).base σ

lemma PriceLift.rates {σ : K →+* F} {p : Obj K S → ℝ} {q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S}
    (h : PriceLift σ p q) : IsRates p := by
  rw [← funext h]
  exact (Full.rates q).base σ

lemma PriceLift.pull {σ : K →+* F} {p : Obj K S → ℝ} {q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price F S}
    (h : PriceLift σ p q) (f : T → S) :
    PriceLift σ (fun x => p (Obj.map f x)) (q.pull f) := by
  intro x; rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_apply,Obj.map_base,h]

lemma Rates.is_pull (p : Rates K S) (f : T → S) :
    IsRates (fun x => p (Obj.map f x)) := by
  obtain ⟨_,_,_,_,_,_,g⟩ := p.big
  exact (g.pull f).rates

lemma finite_rates [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p := by
  obtain ⟨E,_,σ,nf,_⟩ := exists_big K
  constructor
  · intro h
    obtain ⟨_,hq⟩ := h.lift σ nf
    exact hq.rates
  · intro h
    obtain ⟨q,hq⟩ := h.lift σ nf
    rw [← funext hq]
    exact (Full.scaled q).base σ

theorem priceCorrespondence : PriceCorrespondence where
  rates := Full.rates
  price h p := price_id (p.2.lift _ h)
  lift σ h p := p.2.lift σ h
  base σ p := p.2.base σ
  pull := Rates.is_pull
  direct p L t g := Full.direct p L t g

instance : T2Space (Rates K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsRates p})

variable [Finite S]

lemma Point.atWidth_rates (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) := by
  apply (finite_rates _).mp
  rcases hw.eq_or_lt with rfl|hw
  · exact Or.inl (fun _ => zero_mul _)
  exact Or.inr ⟨φ,w,hw,fun _ => rfl⟩

lemma Rates.collapsed (p : Rates K S) (h : p.width id ≤ 0) (x) : p x = 0 := by
  obtain ⟨_,_,_,_,_,q,g⟩ := p.big
  have le : q.width id ≤ 0 := (g.width id).le.trans h
  rw [← g]
  exact Full.collapsed q (le_antisymm le (q.width_nonneg id)) _

variable [Nonempty S]

lemma Point.bit_width (φ : Point K S) (w : ℝ) : φ.atWidth w (coin K S) = w := by
  rw [atWidth,φ.bit]; norm_num

open Topology in
lemma width_homeo {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x := by
  let f (φ : Point K S) : {p : Rates K S // p.width id = w} :=
    ⟨⟨_,φ.atWidth_rates hw.le⟩,φ.bit_width w⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    by_cases z : x = 0
    · simp [z,Point.atWidth,show ∀ φ : Point K S, φ 0 = 0 from fun φ => φ.2.zero]
      exact continuous_const
    exact continuous_const.mul (((Point.continuous_eval x).log
      (fun φ => (φ.pos z).ne')).div_const _)
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ e
      apply Subtype.ext
      funext x
      by_cases z : x = 0
      · rw [z,φ.2.zero,ψ.2.zero]
      have h : φ.atWidth w x = ψ.atWidth w x :=
        congrArg (fun p => p.val x) e
      have logeq := (div_left_inj' (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp
        (mul_left_cancel₀ hw.ne' h)
      exact Real.log_injOn_pos (φ.pos z) (ψ.pos z) logeq
    · rintro ⟨p,hp⟩
      change p (coin K S) = w at hp
      rcases (finite_rates _).mpr p.prop with h|⟨φ,a,_,g⟩
      · exact (hw.ne' (hp.symm.trans (h _))).elim
      · have ea : w = a := hp.symm.trans ((g _).trans (φ.bit_width a))
        refine ⟨φ,Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
        change φ.atWidth w x = p x
        rw [ea]; exact (g x).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) cf,fun _ _ => rfl⟩

theorem widthScale : WidthScale where
  of_point φ _ hw := ⟨φ.atWidth_rates hw,φ.bit_width _⟩
  collapsed := Rates.collapsed
  homeo _ _ _ _ _ _ hw := width_homeo hw
  rho {K S} _ _ _ p := by
    refine ⟨fun h => ?_, Full.isPoint p⟩
    change p (coin K S) = 1
    have b : p.ρ (coin K S) = 2 := Point.bit ⟨_,h⟩
    rw [← Full.log,b]; norm_num
  ordinary h φ := by simpa only [base_id] using Full.priced_nf (RingHom.id _) h φ
  notNF K _ := not_nf_real_card _ (algebraMap ℝ K).injective

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofTap ===
section




open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory Filter
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

variable {R K L X J : Type} [CommRing R] [Field K]

private lemma pool {T : Bose R L X} {z : Signal R L X} {g : PL} (h : T.Read z g) :
    ∃ (Y : Type) (_ : Finite Y) (x : Y → Signal R L X) (r : Y → Pair),
      (∀ y, T.Taps (x y) (r y)) ∧
      ∀ p, ∃ s : Finset Y, s.Nonempty ∧ (∑ y ∈ s, x y) = z ∧ ∀ y ∈ s, g p ≤ r y p := by
  induction h with
  | @tap z a ha =>
    exact ⟨Unit, inferInstance, fun _ => z, fun _ => a, fun _ => ha,
      fun _ => ⟨{()}, Finset.singleton_nonempty _, Finset.sum_singleton _ _, fun _ _ => le_rfl⟩⟩
  | add _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
    obtain ⟨s', _, hz', hg'⟩ := h' p
    refine ⟨s.disjSum s', ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩,
      by simp [Finset.sum_disjSum, hz, hz'], ?_⟩
    rintro (u | u) hu
    · exact (min_le_left ..).trans (hg u (Finset.inl_mem_disjSum.mp hu))
    · exact (min_le_right ..).trans (hg' u (Finset.inr_mem_disjSum.mp hu))
  | @sup z g g' _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    rcases le_total (g' p) (g p) with le | le
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
      refine ⟨s.disjSum ∅, ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, add_zero]
        exact hz
      · simpa [Sum.forall, max_eq_left le] using hg
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h' p
      refine ⟨Finset.disjSum ∅ s, ⟨.inr y, Finset.inr_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, zero_add]
        exact hz
      · simpa [Sum.forall, max_eq_right le] using hg
  | mono _ hle ih =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    refine ⟨Y, inferInstance, x, r, hx, fun p => ?_⟩
    obtain ⟨s, hs, hz, hg⟩ := h p
    exact ⟨s, hs, hz, fun y hy => (hle p).trans (hg y hy)⟩

private lemma tendsto_excess (a : EReal) {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Tendsto (fun ε => a + (↑(∫ p, (f p - (g p - ε))⁺ ∂bose t) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (a + (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal))) := by
  obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.mpr h)
  have hi (ε : ℝ) (hε : ε ≤ δ) : Integrable (fun p => (f p - (g p - ε))⁺) (bose t) :=
    PL.integrable_excess (f := f) (g := g - PL.const ε)
      (show f 0 < g 0 - ε by linarith) t
  have ht : Tendsto (fun ε => ∫ p, (f p - (g p - ε))⁺ ∂bose t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, (f p - g p)⁺ ∂bose t)) := by
    have he0 : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ :=
      he0.eventually (ge_mem_nhds hδ)
    refine tendsto_integral_filter_of_dominated_convergence _
      (he.mono fun ε hε => (hi ε hε).aestronglyMeasurable) ?_ (hi δ le_rfl) ?_
    · refine he.mono fun ε hε => .of_forall fun p => ?_
      rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact max_le_max (sub_le_sub le_rfl (sub_le_sub le_rfl hε)) le_rfl
    · refine .of_forall fun p => ?_
      have hx : Tendsto (fun ε => g p - ε) (𝓝[>] (0 : ℝ)) (𝓝 (g p)) := by
        simpa using (he0.const_sub (g p))
      exact (tendsto_const_nhds.sub hx).max tendsto_const_nhds
  exact (EReal.continuousAt_add (p := (a, (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal)))
    (by simp) (by simp)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr ht))


lemma taps [Finite L] [Finite X] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h : T.Read z g) (h0 : env b 0 < g 0) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨Y, _, x, r, hx, hg⟩ := pool h
  let I := {s : Finset Y // s.Nonempty ∧ (∑ y ∈ s, x y) = z}
  -- It suffices to get the bound using g - ε.
  apply ge_of_tendsto (tendsto_excess _ h0 S.t)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < g 0 - env b 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h0))
  filter_upwards [self_mem_nhdsWithin, hd] with ε (hε : 0 < ε) hsmall
  -- Available even after making intercepts distinct.
  obtain ⟨r', hinj, hr⟩ := Pair.exists_b_injective_approx r hε
  refine S.path_bound T w b (g := g - PL.const ε) (show env b 0 < g 0 - ε by linarith)
    x r' hinj ?_ (fun s : I => s.val) (fun s => s.prop.1) (fun s => s.prop.2) ?_
  · exact fun y => (hx y).tapped.2 _ (fun p => (hr y p).2.le)
  · intro p
    obtain ⟨s, hs, hz, hlo⟩ := hg p
    exact ⟨⟨s, hs, hz⟩, fun y hy => (sub_le_sub (hlo y hy) le_rfl).trans (hr y p).1.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)
open scoped Classical

variable {S K : Type} [Field K] {W : Finset S → ℝ}

variable (p : Price W (trivAV K))


private def quoteVal : Obj K S → WithBot ℝ :=
  Quotient.lift (fun r => p.val r.lay r.val) (by
    intro r s h
    change Raw.Rel r s at h
    exact le_antisymm (p.val_le_of_res h.symm.res)
      (p.val_le_of_res h.res))

private lemma quoteVal_bot {x} : p.quoteVal x = ⊥ ↔ x = 0 := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact p.val_eq_bot.trans Raw.obj_zero.symm

private lemma quoteVal_res {x y : Obj K S} (h : x.Res y) :
    p.quoteVal y ≤ p.quoteVal x := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_le_of_res (Obj.res_obj.mp h)

private lemma quoteVal_mul (x y : Obj K S) :
    p.quoteVal (x * y) = p.quoteVal x + p.quoteVal y := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_tmul ..

private lemma quoteVal_one : p.quoteVal 1 = 0 :=
  p.val_one (.subsingle S Unit)

private lemma quoteVal_label {I : Type} [Finite I] [Nonempty I]
    (g : I → S) (X : Type) [Finite X] [Nonempty X] :
    p.quoteVal (Raw.label K g X).obj =
      ↑(W (Set.finite_range g).toFinset * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite I
  rw [show (Set.finite_range g).toFinset = Finset.univ.image g by ext; simp]
  exact p.val_shared g X


private lemma quoteVal_point {s : Finset S} (hs : s.Nonempty) (hW : 0 < W s) :
    IsPoint (fun x => expBot (scaleBot (W s)⁻¹
      (p.quoteVal (Obj.map (Subtype.val : s → S) x)))) where
  nonneg _ := expBot_nonneg _
  zero := by rw [map_zero, p.quoteVal_bot.mpr rfl, scaleBot_bot, expBot_bot]
  one := by rw [map_one, p.quoteVal_one, scaleBot_zero, expBot_zero]
  res h := expBot_le_expBot.mpr <|
    scaleBot_mono (inv_nonneg.mpr hW.le) <| p.quoteVal_res (h.map _)
  mul _ _ := by rw [map_mul, p.quoteVal_mul, scaleBot_add, expBot_add]
  direct L t hr := by
    let M := L.map (Subtype.val : s → S)
    change expBot (scaleBot (W s)⁻¹ (p.val M (∑ j, t j))) =
      ∑ j, expBot (scaleBot (W s)⁻¹ (p.val M (t j)))
    have hm : M.supp ⊆ s := by
      unfold M
      rw [Layout.supp_map]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have ht : IsBlock s M t :=
      fun a ha _ _ _ _ h h₁ h₂ =>
        hr ⟨a, ha⟩ _ _ _ _ h₁ h₂ (h ⟨a, ha⟩ rfl)
    rw [p.direct hs hm ht, expBot_soft hW.ne']


private lemma quoteVal_zero {s : Finset S} (h : s.Nonempty → W s = 0)
    {x : Obj K s} (hx : x ≠ 0) :
    p.quoteVal (Obj.map (Subtype.val : s → S) x) = 0 := by
  let F := Obj.map (K := K) (Subtype.val : s → S)
  apply le_antisymm
  · by_cases hs : s.Nonempty
    · have := hs.to_subtype
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨i, _⟩ := r.exists_ne hx
      have : Nonempty r.X := ⟨i⟩
      have ef := (Raw.format id r (by simp)).map (Subtype.val : s → S)
      refine (p.quoteVal_res ef).trans ?_
      rw [← Raw.map_obj, Raw.map_label, Function.comp_id, p.quoteVal_label]
      simp [h hs]
    · have : Subsingleton (↥s) := ⟨fun a => (hs ⟨a, a.property⟩).elim⟩
      have e : (F 1).Res (F x) := (res_lone one_ne_zero x).map _
      simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e
  · have e : (F x).Res (F 1) := (Obj.Res.one hx).map _
    simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e

private lemma quoteVal_isRates :
    IsRates (fun x => (p.quoteVal x).unbotD 0 / Real.log 2) := by
  intro s
  by_cases h : s.Nonempty ∧ 0 < W s
  · refine Or.inr ⟨⟨_, p.quoteVal_point h.1 h.2⟩, _, h.2, fun x => ?_⟩
    suffices ∀ y : WithBot ℝ, y.unbotD 0 / Real.log 2 =
        W s * Real.logb 2 (expBot (scaleBot (W s)⁻¹ y)) from this _
    intro y
    cases y with
    | bot =>
      change (0 : ℝ) / Real.log 2 = W s * Real.logb 2 0
      simp
    | coe y =>
      change y / Real.log 2 = W s * Real.logb 2 (Real.exp ((W s)⁻¹ * y))
      rw [Real.logb, Real.log_exp, ← mul_div_assoc, mul_inv_cancel_left₀ h.2.ne']
  · have hz : s.Nonempty → W s = 0 :=
      fun hs => le_antisymm (le_of_not_gt fun hw => h ⟨hs, hw⟩) (p.width_nonneg _ hs)
    refine Or.inl fun x => ?_
    dsimp only
    by_cases hx : x = 0
    · rw [hx, map_zero, p.quoteVal_bot.mpr rfl, WithBot.unbotD_bot, zero_div]
    · rw [p.quoteVal_zero hz hx]
      exact zero_div _


def toRates : Rates K S := ⟨_, p.quoteVal_isRates⟩


theorem toRates_apply {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
    p.toRates (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _


theorem toRates_width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
    p.toRates.width g = W (Set.finite_range g).toFinset := by
  change (p.quoteVal (Raw.label K g (Fin 2)).obj).unbotD 0 / Real.log 2 = _
  rw [p.quoteVal_label, WithBot.unbotD_coe, Nat.card_fin, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

local instance : TensorRate.PriceCorrespondence := priceCorrespondence


def toTensorPrice (hn : ¬ NumberField K) : TensorPrice.Price K S :=
  ⟨_, PriceCorrespondence.price hn p.toRates⟩


theorem toTensorPrice_apply (hn : ¬ NumberField K) {X : Type} [Finite X]
    (L : Layout S X) (t : X → K) :
    p.toTensorPrice hn (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _


theorem toTensorPrice_width (hn : ¬ NumberField K) {I : Type}
    [Finite I] [Nonempty I] (g : I → S) :
    (p.toTensorPrice hn).width g = W (Set.finite_range g).toFinset :=
  p.toRates_width g


theorem toTensorPrice_d (q : PlanePrice (trivAV K)) (hn : ¬ NumberField K) :
    (q.toTensorPrice hn).d = dist := by
  funext a b
  rw [TensorPrice.Price.d, Raw.edge_label]
  let f (i : Bool) := if i = true then b else a
  change (q.toTensorPrice hn).width f = _
  have e : (Set.finite_range f).toFinset = {a, b} := by
    ext
    simp [f, eq_comm]
  rw [q.toTensorPrice_width, e, Flat.Cap.width_pair]

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Proof ===
section




noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose

namespace BoseInsertion.Setup

variable {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
  (S : Setup R K) (M : Mask)



def side (p : Plane) : ℝ :=
  ∑ y, (M.sideProfile y p - M.row y p)

lemma topTap (y : M.Y) : TopTap (M.sideFacet y) (M.row y) :=
  ⟨⟨none, rfl⟩, fun
    | none => .refl _
    | some j => .inr (M.side_lt y j)⟩

lemma integrable_side (t : ℝ) : Integrable (side M) (bose t) :=
  integrable_finsetSum _ (fun y _ => (topTap M y).integrable t)

def facets (j : Σ y, Option (M.J y)) : Pair :=
  M.sideFacet j.1 j.2

lemma side_formula :
    (model M.row (facets M) (fun j => coord j.1)).press S.P S.t =
      (↑(∫ p, side M p ∂bose S.t) : EReal) := by
  unfold facets
  rw [← cost, S.diagonal]
  simp_rw [S.scalar_eq (topTap M _)]
  unfold side
  rw [integral_finsetSum]
  case hf => exact fun y _ => (topTap M y).integrable S.t
  exact (map_sum (⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).symm

lemma excess (a b : ℝ) : (a - b)⁺ = a - (a ⊓ b) := by
  rw [posPart_def, sub_inf, sub_self, sup_comm]



lemma upper (T : Bose R L X) (w : BoseWeight K L X)
    {z : Signal R L X} {g : PL} (hz : T.Read z g) (h0 : M.profile 0 < g 0) :
    (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) ≤
      T.press S.P S.t w + (M.dummy S.t : EReal) +
      (↑(∫ p, (M.profile p - g p)⁺ ∂bose S.t) : EReal) := by
  -- Before adding head taps, the head share can be read at the
  -- minimum of the input read and all side clauses.
  let c (i : Option M.Y) := i.elim g M.sideProfile
  let r := finInf c
  have rh : M.headProfile 0 < r 0 := by
    rw [PL.finInf_apply, lt_finInf_iff]
    rintro (_ | y)
    · rw [← M.profile_zero]; exact h0
    · exact (M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm
  -- Paying the side price plus head excess over r amounts
  -- to paying dummy plus whole-mask excess over g.
  have hcharge :
      (∫ p, side M p ∂bose S.t) + (∫ p, (M.headProfile p - r p)⁺ ∂bose S.t) =
        M.dummy S.t + (∫ p, (M.profile p - g p)⁺ ∂bose S.t) := by
    have e : M.headProfile ⊓ r = M.profile ⊓ g := by
      apply eq_of_forall_le_iff
      intro f
      simp only [r, Mask.profile, le_inf_iff, le_finInf_iff, Option.forall]
      rw [and_assoc, and_comm (b := f ≤ g)]
      rfl
    rw [← integral_add (integrable_side M _) (PL.integrable_excess rh _), Mask.dummy,
      ← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess h0 _)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [M.dummyProfile_apply, excess, ← PL.inf_apply, e, PL.inf_apply, excess, side]
    abel
  -- U adds side rows + taps, V then adds head taps.
  let W := BoseWeight.rename (Sum.inl (β := M.Y)) w
  let U := (T.addRows M.row).addTaps (facets M) (fun j => Signal.var (.inr j.1))
  let x := M.share Sum.inr (Signal.rename Sum.inl z) none
  let V := U.addTaps M.head (fun _ => x)
  have hU : U.press S.P S.t W =
      T.press S.P S.t w + (↑(∫ p, side M p ∂bose S.t) : EReal) := by
    simpa only [S.side_formula, lin_coord] using
      S.law.press_addModel T M.row (facets M) (fun j => coord j.1) w
  have e : T.Embeds U Sum.inl := (T.embeds_addRows M.row).trans (embeds_addTaps ..)
  have e' : U.Embeds V id := embeds_addTaps ..
  have hs (y : M.Y) (i : Option (M.J y)) :
      U.Taps (Signal.var (.inr y)) (M.sideFacet y i) :=
    taps_addTaps (T.addRows M.row) (facets M) (fun j => Signal.var (.inr j.1)) ⟨y, i⟩
  have hr : U.Read x r := by
    have h : U.Read (∑ y : M.Y, Signal.var (.inr y)) r :=
      .sum fun y _ => .mono (.finSup fun i => .tap (hs y i)) (finInf_le c (.some y))
    exact ((e.read hz).sub h).mono (le_inf (finInf_le c none) le_rfl)
  have hv : (T.mask M z).Embeds V id := by
    rw [mask_embeds_iff Function.injective_id]
    refine ⟨e.trans e', ⟨fun _ => rfl, ?_⟩⟩
    rintro (i | ⟨y, i⟩)
    · exact taps_addTaps U M.head (fun _ => x) i
    · have h := e'.taps (hs y (.some i))
      rw [Signal.rename_id] at h
      exact h
  rw [add_assoc, ← EReal.coe_add, ← hcharge, EReal.coe_add, ← add_assoc, ← hU]
  exact (S.law.press_mono_id hv W).trans (S.taps U W M.head hr rh)



section Complete

variable (y : M.Y)


abbrev complete : Mask :=
  { M with
    J x := M.J x ⊕ { _i : M.I // x = y }
    finiteJ _ := inferInstance
    side x := Sum.elim (M.side x) (fun j => M.head j)
    side_lt x := Sum.rec (M.side_lt x) (fun j => M.head_lt j x) }

lemma le_complete (x : M.Y) :
    M.sideProfile x ≤ (complete M y).sideProfile x := by
  refine finSup_le ?_
  rintro (_ | j)
  · exact (complete M y).row_le x
  · exact (complete M y).side_le x (.inl j)

lemma complete_ne {x : M.Y} (h : x ≠ y) :
    (complete M y).sideProfile x = M.sideProfile x := by
  refine le_antisymm (finSup_le ?_) (le_complete M y x)
  rintro (_ | j | j)
  · exact M.row_le x
  · exact M.side_le x j
  · exact (h j.prop).elim

lemma complete_y :
    (complete M y).sideProfile y = M.sideProfile y ⊔ M.headProfile := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (_ | j | j)
    · exact le_sup_of_le_left (M.row_le y)
    · exact le_sup_of_le_left (M.side_le y j)
    · exact le_sup_of_le_right (M.head_le j)
  · exact sup_le (le_complete M y y) (finSup_le fun i =>
      (complete M y).side_le y (.inr ⟨i, rfl⟩))

lemma profile_eq :
    M.profile = M.sideProfile y ⊓ (complete M y).profile := by
  apply le_antisymm
  · refine le_inf (M.profile_le_side y) (le_finInf ?_)
    rintro (_ | x)
    · exact M.profile_le_head
    · exact (M.profile_le_side x).trans (le_complete M y x)
  · refine le_finInf ?_
    rintro (_ | x)
    · exact inf_le_of_right_le (complete M y).profile_le_head
    · rw [M.clause_some]
      by_cases h : x = y
      · subst x; exact inf_le_left
      rw [← complete_ne M y h]
      exact inf_le_of_right_le ((complete M y).profile_le_side x)


def reach : PL := M.sideProfile y ⊔ (complete M y).profile

lemma reach_zero : M.headProfile 0 < reach M y 0 :=
  ((M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm).trans_le le_sup_left

-- head H; new profile f; old side s; new max(s,H)
-- dummy change = [max(s,H) - s] - [f - min(s,f)]
--              = (H - max(s, f))⁺
lemma charge (s H f : ℝ) (h : f ≤ H) :
    max s H - s - (f - min s f) = (H - max s f)⁺ := by
  rw [posPart_def]
  rw [show (0 : ℝ) = max s f - max s f by simp, max_sub_sub_right,
    max_left_comm, max_eq_left h]
  linear_combination max_add_min s f

lemma complete_side (p : Plane) :
    side (complete M y) p - side M p =
      max (M.sideProfile y p) (M.headProfile p) - M.sideProfile y p := by
  classical
  unfold side
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single y]
  · rw [complete_y, PL.sup_apply]
    exact sub_sub_sub_cancel_right ..
  · intro x hx
    rw [complete_ne M y hx]
    exact sub_self _

lemma complete_dummy (t : ℝ) :
    (complete M y).dummy t =
      M.dummy t + ∫ p, (M.headProfile p - reach M y p)⁺ ∂bose t := by
  unfold Mask.dummy
  rw [← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess (reach_zero M y) _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp only
  rw [Mask.dummyProfile_apply, Mask.dummyProfile_apply, profile_eq M y, PL.inf_apply,
    reach, PL.sup_apply, ← charge _ (M.headProfile p) _ ((complete M y).profile_le_head p),
    ← complete_side]
  unfold side
  rw [show (complete M y).headProfile = M.headProfile from rfl]
  abel

variable {T : Bose R Unit M.Y}

lemma read_reach (h : M.Applied T id 0) :
    T.Read (Signal.var y) (reach M y) := by
  classical
  refine .sup (h.tappedShare (some y)).read ?_
  -- For the second read use the negative sum of all other shares.
  have e := M.sum_share (L := Unit) (R := R) id 0
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (some y), M.share_some, id_eq,
    add_eq_zero_iff_eq_neg] at e
  rw [e]
  refine Read.neg (.sum fun c _ => (h.tappedShare c).read.mono ?_)
  rcases c with ⟨_ | x, hx⟩
  · exact (complete M y).profile_le_head
  · exact ((complete M y).profile_le_side x).trans
      (complete_ne M y (fun he => hx (congrArg some he))).le

lemma applied_complete (h : M.Applied T id 0) :
    (complete M y).Applied (T.addTaps M.head fun _ => Signal.var y) id 0 := by
  have h' := h.rename (T.embeds_addTaps M.head fun _ => Signal.var y)
  rw [Function.id_comp, Signal.rename_id] at h'
  refine ⟨h.row, ?_⟩
  rintro (i | ⟨x, j | ⟨i, hx⟩⟩)
  · exact h'.head i
  · exact h'.side x j
  · change (T.addTaps M.head fun _ => Signal.var y).Taps (Signal.var x) (M.head i)
    rw [hx]
    exact taps_addTaps T M.head (fun _ => Signal.var y) i

end Complete




lemma dummy_le {T : Bose R Unit M.Y} (h : M.Applied T id 0) (l : List M.Y)
    (hl : ∀ y ∉ l, M.headProfile ≤ M.sideProfile y) :
    (M.dummy S.t : EReal) ≤ T.press S.P S.t := by
  induction he : l.length generalizing M with
  | zero =>
    -- All rows are complete. It's enough to pay for the side taps alone.
    obtain rfl := List.length_eq_zero_iff.mp he
    have ep : M.profile = M.headProfile := by
      refine le_antisymm M.profile_le_head (le_finInf ?_)
      rintro (_ | y)
      · exact le_rfl
      · exact hl y (by simp)
    have ed : (fun p => M.dummyProfile p) = side M := by
      funext p
      simp [M.dummyProfile_apply, ep, side]
    rw [Mask.dummy, ed, ← S.side_formula]
    apply S.law.press_mono_one (f := id)
    rw [model_embeds_iff _ _ _ Function.injective_id]
    simp only [lin_coord]
    exact ⟨h.row, fun j => h.sideFacet j.1 j.2⟩
  | succ n ih =>
    obtain _ | ⟨y, l⟩ := l
    · simp at he
    have hl' : ∀ x ∉ l, M.headProfile ≤ (complete M y).sideProfile x := by
      intro x hx
      by_cases e : x = y
      · rw [e, complete_y]; exact le_sup_right
      exact (hl x (by simpa [e] using hx)).trans (le_complete M y x)
    -- Induction gives the lower bound after completing y.
    -- The cost of doing so is at most the increase in dummy integral.
    have h₁ := ih (complete M y) (applied_complete M y h) l hl' (by simpa using he)
    rw [complete_dummy, EReal.coe_add] at h₁
    have h₂ := S.taps T 1 M.head (read_reach M y h) (reach_zero M y)
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (h₁.trans h₂)


def coeff : M.Tap → M.Y → R :=
  Sum.elim (fun _ _ => -1) (fun p => coord p.1)

omit [Finite L] [Finite X] in
lemma mask_tapSig (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    M.tapSig j z i =
      Signal.lin (coeff M i) (fun y => Signal.var (j y)) +
        Sum.elim (fun _ => z) (fun _ => 0) i := by
  cases i
  · simp [Mask.tapSig, coeff, Signal.lin, sub_eq_neg_add]
  · simp [Mask.tapSig, coeff]

lemma lower (T : Bose R L X) (w : BoseWeight K L X) (z : Signal R L X) :
    T.press S.P S.t w + (M.dummy S.t : EReal) ≤
      (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) := by
  -- The linear part of the new taps (in mask variables)
  -- is just the dummy model.
  let offset : M.Tap → Signal R L X := Sum.elim (fun _ => z) (fun _ => 0)
  have e : M.tapSig Sum.inr (Signal.rename Sum.inl z) =
      fun i => Signal.lin (coeff M i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (offset i) := by
    funext i
    rw [mask_tapSig]
    cases i <;> simp [offset]
  rw [mask, e]
  refine le_trans (add_le_add le_rfl ?_)
    (S.law.affine_lower T M.row M.tapLoc (coeff M) offset w)
  refine S.dummy_le M ⟨fun _ => rfl, fun i => ?_⟩ Finset.univ.toList (by simp)
  rw [mask_tapSig, show Sum.elim (fun _ => 0) (fun _ => 0) i =
    (0 : Signal R Unit M.Y) by cases i <;> rfl, add_zero]
  exact model_taps _ _ _ i

end BoseInsertion.Setup

open BoseInsertion

def maskSetup [Bose.Law] {R K : Type} [CommRing R] [Field K] (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) : Setup R K :=
  ⟨P, t, ht, Bose.Law.at_scale P ht⟩


theorem Mask.law_of_bose [Bose.Law] : Mask.Law where
  lower T P _ ht w M z := (maskSetup P ht).lower M T w z
  upper T P _ ht w M _ _ hz hg := (maskSetup P ht).upper M T w hz hg
  tap T P _ ht w a _ _ hz ha := by
    have h := (maskSetup P ht).taps T w (fun _ : Unit => a) hz (by simpa [env_const] using ha)
    rw [env_const] at h
    exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Reveal ===
section


namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw)

variable {S K : Type} [Field K] {W : Finset S → ℝ}


theorem val_reveal (p : Price W (trivAV K))
    {X A : Type} [Finite X] [Finite A] [Nonempty A]
    (L : Layout S X) (T : X → K) (x : X → A)
    [DecidableEq S] [DecidableEq A]
    (s t : Finset S) (hs : s.Nonempty)
    (hx : ∀ i ∈ s, ∀ a b, T a ≠ 0 → T b ≠ 0 → L.rel i a b → x a = x b) :
    p.val (L.prod (Layout.shared (fun i : t => i.val) A))
      (fun z => if ∀ i, z.2 i = x z.1 then T z.1 else 0)
      ≤ p.val L T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  let := Fintype.ofFinite A
  have := hs.to_subtype
  let a := Subtype.val (p := (· ∈ s))
  let b := Subtype.val (p := (· ∈ t))
  let M := L.prod (Layout.shared b A)
  let U (z : X × (↥t → A)) := if ∀ i, z.2 i = x z.1 then T z.1 else 0
  change p.val M U ≤ _
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le
  have hT : T ≠ 0 := fun h => hU (by ext; simp [U, h])

  obtain ⟨E, _, σ, _, _, q, hq⟩ := p.toRates.big
  have cost {Y : Type} [Finite Y] (N : Layout S Y) (v : Y → K) :
      q (Raw.of N (σ ∘ v)).obj = p.real N v / Real.log 2 :=
    (hq (Raw.of N v).obj).trans (p.toRates_apply N v)
  have width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
      q.width g = W (Set.finite_range g).toFinset :=
    (hq.width g).trans (p.toRates_width g)
  have hw : q.width (Sum.elim a b) = W (s ∪ t) := by
    rw [width]
    congr 1
    ext
    simp [a, b]
  have hw' : q.width a = W s := by rw [width]; simp [a]

  have h : q (Raw.of M (σ ∘ U)).obj ≤ q (Raw.of L (σ ∘ T)).obj +
      (q.width (Sum.elim a b) - q.width a) * bits A := by
    refine Eq.le ?_ |>.trans (Copy.Mask.many q a b L (σ ∘ T) x
      (fun i j k hj hk => hx i i.property j k
        (fun e => hj (by simp [e])) (fun e => hk (by simp [e]))))
    refine congrArg (fun v => q (Raw.of M v).obj) ?_
    funext z
    simp only [Function.comp_apply, U]
    split_ifs <;> simp
  rw [cost, cost, hw, hw', bits, Real.logb, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  exact h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Specialization ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)

variable {S K : Type} [Field K] {W : Finset S → ℝ}


theorem val_specialize (p : Price W (trivAV K))
    {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (T : X → K)
    (M : Layout S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → L.Res (σ ∘ T) M (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.val M U ≤ p.val L T := by
  by_cases hU : U = 0
  · rw [p.val_eq_bot.mpr hU]
    exact bot_le

  obtain ⟨F, _, τ, hn, _⟩ := exists_big E
  let ι := τ.comp σ
  let t := Obj.base ι (Raw.of L T).obj
  let u := Obj.base ι (Raw.of M U).obj
  obtain ⟨q, hq⟩ := p.toRates.2.lift ι hn
  have hu : u ≠ 0 := (Obj.base_eq_zero ..).not.mpr (Raw.obj_ne.mpr hU)
  have hz' : (fun y => ((f y).map τ).eval 0) = ι ∘ U := by
    rw [← map_zero τ]
    funext y
    rw [Polynomial.eval_map_apply, hz]
    rfl
  have h : t ≠ 0 ∧ q u ≤ q t := by
    have step : {z : F | t.Res (Raw.of M (fun y => ((f y).map τ).eval z)).obj}.Infinite := by
      apply ((Set.finite_singleton 0).infinite_compl.image τ.injective.injOn).mono
      rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_map_apply]
      exact (hf z hz).hom τ
    have hpoly := SpectralPrice.polynomial_curve q t M (fun y => (f y).map τ) step
    rw [hz'] at hpoly
    exact hpoly hu
  have hT : T ≠ 0 := Raw.obj_ne.mp ((Obj.base_eq_zero ..).not.mp h.1)
  have h' := h.2
  unfold u t at h'
  rw [hq, hq, toRates_apply, toRates_apply,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at h'
  rw [p.val_eq_real _ hU, p.val_eq_real _ hT,
    WithBot.coe_le_coe]
  exact h'

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LocalCost ===
section




namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor


theorem cost_reveal {S K X A : Type} [Field K] [Finite X]
    [Finite A] [Nonempty A] [DecidableEq S] {W : Finset S → ℝ}
    (p : Price W (trivAV K))
    (V : View S X) (T : X → K) (x : X → A)
    (s t : Finset S) (hs : s.Nonempty) (hx : ∀ i ∈ s, V.Has i x) :
    p.cost (V ⊔ View.copies t x) T ≤
      p.cost V T + ↑((W (s ∪ t) - W s) * Real.log (Nat.card A)) := by
  classical
  obtain ⟨i, hi⟩ := hs
  -- Read x using site i to extend it to the layout indices.
  let x' : V.Space → A := fun z => Quotient.lift x (fun _ _ h => hx i hi h) (z i)
  have x'e (a) : x' (V.encode a) = x a := rfl
  let f (z : V.Space) := (z, fun _ : t => x' z)
  let L := V.layout.prod (Layout.shared (fun j : t => j.val) A)
  have hView : V ⊔ View.copies t x = (L.view.comap f).comap V.encode := by
    apply View.ext; intro j a b
    simp only [View.rel_sup, View.rel_copies, View.rel_comap, L, f, Layout.rel_view,
      Layout.rel_prod, View.rel_layout_encode, Layout.shared, Layout.rel_pi, Layout.rel_atom,
      x'e]
    constructor
    · rintro ⟨h, g⟩
      refine ⟨h, ?_⟩
      rintro k rfl
      exact g k.property
    · rintro ⟨h, g⟩
      exact ⟨h, fun hj => g ⟨j, hj⟩ rfl⟩
  -- Factor the relabeling through V's layout, then attach copies.
  have hpush : View.push f (V.expand T) = fun z =>
      if ∀ j, z.2 j = x' z.1 then V.expand T z.1 else 0 := by
    funext ⟨a, b⟩
    let := Fintype.ofFinite V.Space
    rw [View.push_apply, Finset.sum_eq_single a]
    · simp [f, funext_iff, eq_comm]
    · intro c _ h
      exact ite_eq_right (fun e => h (congrArg Prod.fst e))
    · simp
  rw [hView, cost_comap, cost_comap, cost_view, ← View.expand, hpush]
  -- At all eligible sites, x' is readable on the support of V.expand T.
  refine p.val_reveal V.layout (V.expand T) x' s t ⟨i, hi⟩ ?_
  intro j hj a b ha hb hab
  obtain ⟨a, rfl, _⟩ := V.expand_apply_ne_zero ha
  obtain ⟨b, rfl, _⟩ := V.expand_apply_ne_zero hb
  rw [x'e, x'e]
  exact hx j hj ((V.rel_layout_encode ..).mp hab)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Bound ===
section




section



namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K X Y : Type}


theorem View.res_kernel {Z : Type} [CommRing K] [Finite X] [Fintype Y] [Finite Z]
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → K}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).Res T (V.prod L.view) U := by
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ires_kernel (hk.hom i) h


theorem Price.cost_specialize [Field K] [Finite X] [Finite Y] {W : Finset S → ℝ}
    (p : Price W (trivAV K)) {E : Type} [Field E] [Infinite E] (σ : K →+* E)
    (V : View S X) (T : X → K)
    (V' : View S Y) (U : Y → K)
    (f : Y → Polynomial E)
    (hf : ∀ t : E, t ≠ 0 → V.Res (σ ∘ T) V' (fun y => (f y).eval t))
    (hz : ∀ y, (f y).eval 0 = σ (U y)) :
    p.cost V' U ≤ p.cost V T := by
  apply p.val_specialize σ _ _ _ _ (V'.expand f)
  · intro t ht
    change V.layout.Res _ _ (Polynomial.evalRingHom t ∘ V'.expand f)
    rw [← View.expand_hom, ← View.expand_hom]
    exact Layout.ires_top.mp (hf t ht)
  · suffices Polynomial.evalRingHom 0 ∘ V'.expand f = σ ∘ V'.expand U from congrFun this
    rw [← View.expand_hom, ← View.expand_hom]
    exact congrArg _ (funext hz)

end OAI.NumberTheory.ExtendedRiemannHypothesis



namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

open OAI.NumberTheory.Transcendence.Tensor

variable {S E X G I J K F : Type} [Zero S] [Field K] [Field F] [Infinite F]
variable [Finite E] [Finite G] [Fintype X] [Fintype I] [Fintype J]
variable {L : I → X → G} {M : J → X → G}
variable {n m : ℕ} {W : Finset S → ℝ}


theorem Kernel.step (k : Kernel F L M n m) (p : Price W (trivAV K)) (σ : K →+* F)
    (s : I → S) (r : J → S) (V : View S E) (T : E → K) (x : E → X)
    (hx : V.Has 0 x) (hold : (observe s L).comap x ≤ V) :
    n • p.cost (V ⊔ (observe r M).comap x) T + n • p.cost (observe s L).center 1 ≤
      n • p.cost V T + m • p.cost (observe s L ⊔ observe r M).center 1 := by
  classical
  simp only [← Price.cost_tpow, ← Price.cost_tmul]
  -- Reindex the target in the format:
  -- original n-tuple e; replacement n-tuple u; L outputs; M outputs.
  let out := (Layout.atom 0 (Fin n → X)).prod
    ((Layout.shared s (Fin n → G)).prod (Layout.shared r (Fin n → G)))
  let graph (z : (Fin n → E) × (Fin n → X)) :=
    (z.1, z.2, (fun i => L i ∘ z.2), (fun j => M j ∘ x ∘ z.1))
  have hgraph : ((V ⊔ (observe r M).comap x).pow n).prod ((observe s L).center.pow n) =
      ((V.pow n).prod out.view).comap graph := by
    apply View.ext; intro _ _ _
    constructor
    · rintro ⟨h, g⟩
      exact ⟨fun l => (h l).1, fun h0 => funext fun l => (g l).2 h0,
        fun i hi => funext fun l => (g l).1 i hi,
        fun j hj => funext fun l => (h l).2 j hj⟩
    · rintro ⟨h, h0, hL, hM⟩
      exact ⟨fun l => ⟨h l, fun j hj => congrFun (hM j hj) l⟩,
        fun l => ⟨fun i hi => congrFun (hL i hi) l, fun h => congrFun (h0 h) l⟩⟩
  rw [hgraph, Price.cost_comap]
  -- Degenerate in this format.
  apply p.cost_specialize σ _ _ _ _ (fun ⟨e, u, a, b⟩ =>
    Polynomial.C (σ (tpow T n e)) * k.poly (x ∘ e) u a b)
  · -- Nonzero parameter: restriction keeping e; kernel factors locally.
    intro t ht
    apply View.res_kernel (k := fun ⟨e, y, u, a, b⟩ =>
      k.center t (x ∘ e) y u *
        ((∏ i, k.old t (L i ∘ x ∘ e) (L i ∘ y) (a i)) *
          (∏ j, k.added t (M j ∘ y) (b j))))
    · refine View.Pure.mul ?_ (View.Pure.mul (View.pure_prod ?_) (View.pure_prod ?_))
      · apply View.Has.pure (s := 0)
        rintro a b ⟨h, g, h0, _⟩
        exact congr (congrArg₂ (k.center t) (funext fun l => hx (h l))
          (funext fun l => (g l).2 rfl)) (h0 rfl)
      · intro i _
        apply View.Has.pure (s := s i)
        rintro a b ⟨h, g, _, hL, _⟩
        exact congr (congrArg₂ (k.old t) (funext fun l => hold (h l) i rfl)
          (funext fun l => (g l).1.1 i rfl)) (hL i rfl)
      · intro j _
        apply View.Has.pure (s := r j)
        rintro a b ⟨_, g, _, _, hM⟩
        exact congrArg₂ (k.added t) (funext fun l => (g l).1.2 j rfl) (hM j rfl)
    · intro e z
      rw [Polynomial.eval_mul, Polynomial.eval_C, k.eval _ _ _ _ ht, Finset.mul_sum]
      simp [tpow]
  · -- At zero: supported on the graph, retaining the coefficients from T.
    let := Fintype.ofFinite E
    rintro ⟨e, u, a, b⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, k.at_zero]
    rw [View.push_apply, Finset.sum_eq_single (e, u)]
    · simp [graph, apply_ite σ, funext_iff, tpow]
    · intro z _ hz
      exact ite_eq_right fun h => hz (congrArg (fun z => (z.1, z.2.1)) h)
    · simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal



namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

private lemma amplifying {x y : WithBot ℝ} {u v : ℝ} (c : ℕ)
    (h : ∀ (n : ℕ), n ≠ 0 → n • y + n • (u : WithBot ℝ) ≤ n • x + (n + c) • (v : WithBot ℝ)) :
    y ≤ x + ↑(v - u) := by
  induction y
  · exact bot_le
  rename_i y
  induction x
  · simpa [← WithBot.coe_add] using h 1 one_ne_zero
  rename_i x
  simp only [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (c • v)
  specialize h (n + 1) (by simp)
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hn h
  linarith

variable {S K : Type} [Zero S] [Field K] {W : Finset S → ℝ}


theorem bound (p : Price W (trivAV K)) (q e : ℕ) [Fact q.Prime] [CharP K q] :
    Bound p (ZMod (q ^ e)) := by
  classical
  rintro E A _ _ V T x _ _ ⟨I, _, s, L, hL, rfl⟩ ⟨J, _, r, M, hM, rfl⟩ hx hold
  obtain ⟨c, hc⟩ := kernels (AlgebraicClosure K) L M hL hM
  apply amplifying c
  intro n hn
  obtain ⟨k⟩ := hc n hn
  rw [p.coe_center, p.coe_center]
  exact k.step p (algebraMap K _) s r V T x hx hold


theorem Bound.center {p : Price W (trivAV K)}
    {G E A : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E] [Fintype A]
    (hb : Bound p G) (V : View S E) (x : E → A → G) (U U' : View S (A → G))
    (hU : LinearView U) (hU' : LinearView U') (hold : U.comap x ≤ V.center) :
    p.center (V ⊔ U'.comap x) - p.center V ≤ p.center (U ⊔ U') - p.center U := by
  rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, p.coe_center, p.coe_center,
    View.center_sup_left]
  exact hb V.center 1 x U U' hU hU' (V.has_center_zero x) hold

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Price

open scoped Classical

variable {E K : Type} [Finite E] [Field K]

lemma center_copies_width {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (E : Type) [Finite E] (s : Finset Plane) :
    p.center (View.copies s (id : E → E)) = (Cell.hull s).width * Real.log (Nat.card E) := by
  rw [center_copies, Cell.width_hull]

variable (p : PlanePrice (trivAV K))

lemma cost_reveal_width {X : Type} [Finite X] [Nonempty X]
    (V : View Plane E) (T : E → K) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.HoldsOn U x) :
    p.cost (V ⊔ View.copies s x) T ≤
      p.cost V T + ↑(((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X)) := by
  have ha : V.HoldsOn (insert 0 U.vertices : Finset Plane) x := by
    refine hx.subset ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset U.zero_mem U.vertices_subset
  have h := p.cost_reveal (V ⊔ View.copies (insert 0 U.vertices) x) T x
    (insert 0 U.vertices) s (Finset.insert_nonempty ..)
    (fun _ hz => (View.has_copies hz x).mono le_sup_right)
  have hu : Cell.hull (U.vertices ∪ s) = U ⊔ Cell.hull s := by
    rw [Cell.hull_eq_sup, Finset.sup_union, ← Cell.hull_eq_sup, Cell.hull_vertices,
      ← Cell.hull_eq_sup]
  rw [p.cost_sup_copies T ha, Finset.insert_union,
    ← Cell.width_hull, hu, ← Cell.width_hull, Cell.hull_vertices] at h
  exact le_trans (p.cost_mono (sup_le_sup_right le_sup_left _) T) h

variable [Nonempty E]

lemma center_reveal_width {X : Type} [Finite X]
    (V : View Plane E) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.center.HoldsOn U x) :
    p.center (V ⊔ View.copies s x) ≤
      p.center V + ((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X) := by
  have : Nonempty X := ⟨x Classical.ofNonempty⟩
  rw [← WithBot.coe_le_coe, WithBot.coe_add, coe_center, coe_center, View.center_sup_left]
  exact p.cost_reveal_width V.center 1 x U s hx

lemma center_reveal_many {ι : Type*} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (V : View Plane E) (x : ∀ i, E → X i)
    (U : ι → Cell) (s : ι → Finset Plane) (hx : ∀ i, V.center.HoldsOn (U i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) ≤
      p.center V +
        ∑ i, ((U i ⊔ Cell.hull (s i)).width - (U i).width) * Real.log (Nat.card (X i)) := by
  rw [View.join_eq_sup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sup_insert, sup_comm (View.copies _ _), ← sup_assoc,
      Finset.sum_insert hi, add_comm _ (∑ _ ∈ _, _), ← add_assoc]
    exact (p.center_reveal_width _ (x i) (U i) (s i)
      ((hx i).mono (View.center_mono le_sup_left))).trans (add_le_add_left ih _)

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.ThirdRead ===
section




noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Marginal

variable {E ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {q e : ℕ}




variable (ι κ ν) in

private abbrev Triple (x : E → (ZMod (q ^ e))) :=
  Shares ν (fun z : Shares κ (fun w : Shares ι x => x w.base) => x z.base.base)




private def fresh (x : E → (ZMod (q ^ e))) : Triple ι κ ν x → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  let f := Shares.mapBase (ι := ι) x (x := id)
  let g := Shares.mapBase (ι := κ) f (x := Shares.base)
  Shares.mapBase (ι := ν) g (x := fun z => z.base.base)

private theorem share_combo {α : Type} [Fintype α] (w : α → (ZMod (q ^ e)))
    {x : E → (ZMod (q ^ e))} (z : α → Shares ι x) :
    ∑ᶠ i, ∑ a, (z a).part i * w a = ∑ a, x (z a).base * w a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, Shares.sum_part]


private def combo [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] (w : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) → (ZMod (q ^ e))) : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
  { base :=
      { base :=
          { base := ∑ a, a.base.base.base * w a
            part := fun i => ∑ a, a.base.base.part i * w a
            sum_part := share_combo w (fun a => a.base.base) }
        part := fun j => ∑ a, a.base.part j * w a
        sum_part := share_combo w Shares.base }
    part := fun k => ∑ a, a.part k * w a
    sum_part := share_combo w (fun a => a) }

private theorem combo_surjective [Fintype (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))] : Function.Surjective (combo : _ → (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))) := by
  classical
  rintro ⟨⟨⟨a0, a1, h1⟩, a2, h2⟩, a3, h3⟩
  refine ⟨fun b => if b = ⟨⟨⟨a0, a1, h1⟩, a2, h2⟩, a3, h3⟩ then 1 else 0, ?_⟩
  dsimp only [combo]
  congr 1
  · congr 1
    · congr 1
      · simp
      · funext _; simp
    · funext _; simp
  · funext _; simp




private def copies (s : ι → Finset Plane) (f : E → ι → (ZMod (q ^ e))) : View Plane E :=
  View.copy 0 f ⊔ View.join fun i => View.copies (s i) (fun z => f z i)

private theorem LinearView.copies_combo {α : Type} [Fintype α] (s : ι → Finset Plane)
    (c : α → ι → (ZMod (q ^ e))) :
    LinearView (copies s (fun w : α → (ZMod (q ^ e)) => fun i => ∑ a, c a i * w a)) := by
  classical
  let := Fintype.ofFinite ι
  let f (w : α → (ZMod (q ^ e))) (i) := ∑ a, c a i * w a
  refine ⟨(i : ι) × ↥(insert 0 (s i)), inferInstance, fun j => j.2.val, fun j w => f w j.1, ?_, ?_⟩
  · intro j
    choose z hz using fun a => ZMod.intCast_surjective (c a j.1)
    exact ⟨z, fun _ => Finset.sum_congr rfl fun a _ => by rw [zsmul_eq_mul, hz]⟩
  · change copies s f = _
    apply View.ext; intro t x y
    constructor
    · rintro ⟨h0, hs⟩ ⟨i, u, hu⟩ rfl
      rcases Finset.mem_insert.mp hu with hu | hu
      · exact congrFun (h0 hu) i
      exact hs i hu
    · intro h
      refine ⟨?_, ?_⟩
      · rintro rfl
        funext i
        exact h ⟨i, 0, Finset.mem_insert_self ..⟩ rfl
      · exact fun i ht => h ⟨i, t, Finset.mem_insert_of_mem ht⟩ rfl

private theorem LinearView.sup {S B α : Type} [AddCommGroup B] [Fintype α]
    {U V : View S (α → B)} (hU : LinearView U) (hV : LinearView V) :
    LinearView (U ⊔ V) := by
  obtain ⟨I, _, s, L, hL, rfl⟩ := hU
  obtain ⟨J, _, t, M, hM, rfl⟩ := hV
  refine ⟨I ⊕ J, inferInstance, Sum.elim s t, Sum.elim L M, ?_, ?_⟩
  · exact Sum.forall.mpr ⟨hL, hM⟩
  · apply View.ext; intro _ _ _
    simp [observe, Sum.forall]



variable {K : Type} [Field K]
variable [Fact q.Prime] [CharP K q]
variable [Finite E] [Nonempty E] [Nonempty ι] [Nonempty κ] [Nonempty ν]


theorem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.maskCost_marginal (p : PlanePrice (trivAV K))
    (V : View Plane E) (x : E → (ZMod (q ^ e)))
    (s : ι → Finset Plane) (t : κ → Finset Plane) (r : ν → Finset Plane) :
    p.maskCost ((V.read x s).read (fun z => x z.base) t) (fun z => x z.base.base) r ≤
      p.maskCost (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t)
        (fun z => z.base.base) r := by
  let := Fintype.ofFinite (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e))))
  -- Extend each old context (two reads performed) with variables for
  -- the third shares, at the center only.
  let V₀ : View Plane (Triple ι κ ν x) :=
    ((V.read x s).read (fun z => x z.base) t).comap Shares.base
  let U : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) :=
    (((⊥ : View Plane (ZMod (q ^ e))).read (fun z => z) s).read (fun z => z.base) t).comap Shares.base
  let U' : View Plane (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) := copies r Shares.part
  -- Both the old and new copies are linear on the parameter space.
  have hu : LinearView (U.comap combo) := by
    simp only [U, View.read, View.comap_sup, View.comap_bot]
    rw [bot_sup_eq]
    exact (LinearView.copies_combo s (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.base.part)).sup
      (LinearView.copies_combo t (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.base.part))
  have hu' : LinearView (U'.comap combo) :=
    LinearView.copies_combo r (fun z : (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))) => z.part)
  -- Choose parameters representing the shares of the actual reads.
  -- Hence the old copies are indeed available.
  choose vars hv using fun z : Triple ι κ ν x => combo_surjective (fresh x z)
  have hv' : combo ∘ vars = fresh x := funext hv
  have hav : (U.comap combo).comap vars ≤ V₀.center := by
    rw [View.comap_comap, hv']
    intro i a b h
    exact ⟨⟨trivial, h.1.1.2⟩, h.1.2⟩
  -- Marginal bound; on its fresh side, ranging over all parameters
  -- costs the same as ranging over (Triple ι κ ν ((fun z => z) : (ZMod (q ^ e)) → (ZMod (q ^ e)))).
  have h := (bound p q e).center V₀ vars _ _ hu hu' hav
  rw [View.comap_comap, hv', ← View.comap_sup U U',
    p.center_comap _ _ combo_surjective, p.center_comap _ _ combo_surjective] at h
  -- Before revealing the third shares, forget the extra variables.
  dsimp only [V₀, U] at h
  rw [p.center_comap _ _ Shares.base_surjective,
    p.center_comap _ _ Shares.base_surjective] at h
  unfold Price.maskCost
  exact sub_le_sub_right h _

end Marginal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Read Profile

namespace ColdPrice

variable {K E : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable [Finite E] [Nonempty E]
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

lemma baseline_formula (s : ι → Finset Plane) :
    p.baseline G s = total G s - value G (mask s) := by
  rw [← p.freshCost_eq_value, freshCost_eq, sub_sub_cancel]

variable {G}
variable (V : View Plane E) (x : E → G)

lemma enlarge {s t : ι → Finset Plane} (h : ∀ i, s i ⊆ t i) :
    p.maskCost V x t - p.maskCost V x s ≤ value G (mask t) - value G (mask s) := by
  have raw : p.center (V.read x t) - p.center (V.read x s) ≤ total G t - total G s := by
    cases nonempty_fintype ι
    let u (i : ι) (a : Shares ι x) := a.part i
    have hold (i : ι) : (V.read x s).center.HoldsOn (s i) (u i) :=
      fun _ hr => ((V.has_read_part x s i _ hr).center).holds
    have vw : V.read x t = V.read x s ⊔ View.join (fun i => View.copies (t i) (u i)) := by
      apply View.ext; intro r a b
      constructor
      · rintro ⟨ha, hb, hc⟩
        exact ⟨⟨ha, hb, fun i hr => hc i (h i hr)⟩, hc⟩
      · rintro ⟨⟨ha, hb, -⟩, hc⟩
        exact ⟨ha, hb, hc⟩
    rw [vw, sub_le_iff_le_add']
    have hu (i : ι) : Cell.hull (s i) ⊔ Cell.hull (t i) = Cell.hull (t i) :=
      sup_eq_right.mpr (span_le_span.mp (span_mono (h i)))
    simpa only [hu, sub_mul, total, finsum_eq_sum_of_fintype, value_span,
      Finset.sum_sub_distrib] using p.center_reveal_many _ u (fun i => Cell.hull (s i)) t
        (fun i => View.holdsOn_hull_iff.mpr (hold i))
  rw [Price.maskCost, Price.maskCost, baseline_formula, baseline_formula]
  linarith only [raw]

lemma compare_masks (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost V x s - p.maskCost V x t ≤ value G (mask s ⊔ mask t) - value G (mask t) := by
  let u (i : ι × κ) := s i.1 ∪ t i.2
  have hs : p.maskCost V x s ≤ p.maskCost V x u :=
    p.maskCost_group _ _ fun i => ⟨i.1, span_mono Finset.subset_union_left⟩
  have h := p.enlarge V x (s := t ∘ Prod.snd) (t := u)
    (fun _ => Finset.subset_union_right)
  rw [maskCost_comp _ _ _ _ _ Prod.snd_surjective, mask_comp _ _ Prod.snd_surjective,
    mask_union] at h
  exact (sub_le_sub_right hs _).trans h

lemma maskCost_le (s : ι → Finset Plane) (t : κ → Finset Plane)
    (h : mask s ≤ mask t) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self] using p.compare_masks V x s t

lemma eval_mask (s : ι → Finset Plane) :
    p.readCost V x (mask s) = p.maskCost V x s := by
  have least : IsLeast {r | ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (t : κ → Finset Plane),
      mask t = mask s ∧ p.maskCost V x t = r} (p.maskCost V x s) := by
    refine ⟨⟨_, inferInstance, inferInstance, s, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, _, _, t, h, rfl⟩
    exact p.maskCost_le _ _ _ _ h.ge
  exact least.csInf_eq

end ColdPrice

open ColdPrice

theorem finiteRead : FiniteRead where
  baseline_eq p G _ _ ι _ _ s := by
    cases nonempty_fintype ι
    rw [baseline_formula, mul_sub]
    simp [total, value, finsum_eq_sum_of_fintype, Finset.mul_sum]
  readCost_mask p := fun V x => fun s => p.eval_mask V x s
  readCost_nonneg p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask]
    exact p.maskCost_nonneg ..
  readCost_zero p := fun V x => by
    have h := p.eval_mask V x (fun _ : Unit => ∅)
    rw [p.maskCost_single, View.copies_empty, sup_bot_eq, sub_self, mask_const, span_empty] at h
    exact h
  readCost_sub_le p := fun V x f g => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
    rw [eval_mask, eval_mask, mul_sub]
    exact p.compare_masks V x s t
  convexOn_readCost p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    refine (p.convexOn_maskCost V x s).congr fun a ha => ?_
    rw [← mask_image_smul _ ha, eval_mask]
    rfl
  readCost_diag p G := fun s f => by
    obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
    rw [eval_mask, maskCost_copies, freshCost_eq_value, freshCost_eq_value,
      mask_sumElim, mask_const, inf_comm, mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (value_modular G (mask t) (span s)).symm
  readCost_prod_fst p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_fst V W x s
  readCost_prod_snd p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_snd V W x s
  readCost_swap p := fun V x s y t => by
    simp only [eval_mask]
    exact p.maskCost_swap V x s y t
  le_cost_read p := fun V T x => fun s => p.le_cost_read_aux V T x s

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Binary ===
section




noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Cell)




private def gadget : View Plane (E × P.G) :=
  View.copies A.vertices Prod.snd ⊔
    View.copies B.vertices (fun z => P.tag (x z.1 - P.rep z.2))

private lemma gadget_has (wx : ∀ e, WidthLE (x e) h)
    {b : Plane} (hb : b ∈ B.vertices) :
    (gadget P x A B).Has b (fun z => x z.1 - P.rep z.2) :=
  fun _ _ he => P.tag_inj (wx _) (wx _) (he.2 hb)




private lemma read_le_gadget (V : View Plane E) (wx : ∀ e, WidthLE (x e) h) :
    V.read (fun e => P.red (x e)) ![A.vertices, B.vertices] ≤
      ((V.comap Prod.fst ⊔ gadget P x A B).comap (fun z => (z.base, z.part 0))).center := by
  have second (z : Shares (Fin 2) (fun e => P.red (x e))) :
      z.part 1 = P.red (x z.base - P.rep (z.part 0)) := by
    rw [map_sub, P.red_rep, eq_sub_iff_add_eq, add_comm]
    simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using z.sum_part
  intro a z z' he
  refine ⟨he.1.1, fun h => congrArg Shares.part (he.2 h), ?_⟩
  intro i ha
  fin_cases i
  · exact he.1.2.1 ha
  · change z.part 1 = z'.part 1
    rw [second, second]
    exact congrArg P.red (gadget_has P x A B wx ha he.1.2)


private def zeroShares {G : Type} [AddCommGroup G] (g : G) :
    Shares (Fin 2) (fun _ : Unit => (0 : G)) where
  base := ()
  part := ![g, -g]
  sum_part := by simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two]

private lemma diagonal_le_read (G : Type) [AddCommGroup G] :
    View.copies (A ⊔ B).vertices (id : G → G) ≤
      ((⊥ : View Plane Unit).read (fun _ => (0 : G))
        ![A.vertices, B.vertices]).comap zeroShares := by
  classical
  intro a g g' he ha
  rcases Finset.mem_union.mp (A.vertices_sup_subset B ha) with h | h
  · exact he.2.2 0 h
  · exact neg_injective (show -g = -g' from he.2.2 1 h)




private lemma combine (q : 10000 ≤ Q)
    (u a b j : ℝ) (hub : u ≤ b)
    (cost : b - u ≤ 8 * Q ^ 210)
    (defect : a + b - u - j ≤ 9 / Q ^ 190) :
    a * log (Nat.card P.G) + (b - u) * log (Nat.card P.H) ≤
      j * log (Nat.card P.G) + 1 / Q ^ 160 := by
  have q1 : 1 ≤ Q := by linarith
  have q0 : 0 < Q := by linarith
  let g := log (Nat.card P.G)
  have g0 : 0 ≤ g := log_nonneg (by exact_mod_cast (Nat.card_pos (α := P.G)))
  rw [← sub_le_iff_le_add']
  calc
    _ = (a + b - u - j) * g + (b - u) * (log (Nat.card P.H) - g) := by dsimp [g]; ring
    _ ≤ (9 / Q ^ 190) * Q ^ 6 + (8 * Q ^ 210) * (1 / Q ^ 496) := by
      apply add_le_add (mul_le_mul defect P.log_G g0 (by positivity))
      exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr P.log_H)
        (sub_nonneg.mpr hub)).trans
          (mul_le_mul_of_nonneg_right cost (by positivity))
    _ = 9 / Q ^ 184 + 8 / Q ^ 286 := by field_simp
    _ ≤ 9 / Q ^ 161 + 8 / Q ^ 161 := by gcongr <;> decide
    _ ≤ 1 / Q ^ 160 := by
      rw [← add_div]
      field_simp
      linarith



section Price

variable {F : Type} [Field F] [Finite E] [Nonempty E]
  (p : ColdPrice F) (V : View Plane E)


private lemma lower (wx : ∀ e, WidthLE (x e) h) :
    (A ⊔ B).width * log (Nat.card P.G) ≤
      p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V := by
  let s := ![A.vertices, B.vertices]
  let r (e : E) := P.red (x e)
  calc
    _ = p.center (View.copies (A ⊔ B).vertices (id : P.G → P.G)) := by
      rw [p.center_copies_width, Cell.hull_vertices]
    _ ≤ p.baseline P.G s :=
      (p.center_mono (diagonal_le_read A B P.G)).trans (p.center_comap_le ..)
    _ ≤ p.center (V.read r s) - p.center V :=
      sub_nonneg.mp (p.maskCost_nonneg V r s)
    _ ≤ _ := by
      gcongr
      refine (p.center_mono (read_le_gadget P x A B V wx)).trans ?_
      rw [p.center_center]
      exact p.center_comap_le ..


private lemma upper (U : Cell) (ha : U ≤ A) (hb : U ≤ B)
    (hx : V.center.HoldsOn U x) :
    p.center (V.comap Prod.fst ⊔ gadget P x A B) - p.center V ≤
      A.width * log (Nat.card P.G) + (B.width - U.width) * log (Nat.card P.H) := by
  let W := V.prod (View.copies A.vertices (id : P.G → P.G))
  have hw : p.center W = p.center V + A.width * log (Nat.card P.G) := by
    rw [p.center_prod, p.center_copies_width, Cell.hull_vertices]
  have hg : W.center.HoldsOn A Prod.snd :=
    View.holdsOn_vertices_iff.mp (fun a ha =>
      View.Holds.actual fun _ _ hz => hz.1.2 ha)
  have hx' : W.center.HoldsOn U (fun z => x z.1) :=
    hx.pull_center (le_sup_left.trans W.le_center)
  let y (z : E × P.G) := P.tag (x z.1 - P.rep z.2)
  have hy : W.center.HoldsOn U y :=
    hx'.map₂ (hg.subset ha) (fun a g => P.tag (a - P.rep g))
  have reveal := p.center_reveal_width W y U B.vertices hy
  rw [Cell.hull_vertices, sup_eq_right.mpr hb, hw] at reveal
  rw [gadget, ← sup_assoc, sub_le_iff_le_add', ← add_assoc]
  exact reveal

end Price




theorem binary (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ v : Plane, v ≠ 0 →
      Binary K Q (wall Q v) (wall Q (-v)) := by
  obtain ⟨C, pads⟩ := pads_exist K
  refine ⟨max 10000 C, ?_⟩
  intro Q hQ v hv S U x h h0 h4 wx hx
  obtain ⟨q, hc⟩ := max_le_iff.mp hQ
  obtain ⟨P⟩ := pads Q hc h0 h4
  let A := U ⊔ wall Q v
  let B := U ⊔ wall Q (-v)
  let G := gadget P x A B
  have nominal : Nominal (.fresh S G) ((A ⊔ B).width * log (Nat.card P.G))
      (1 / Q ^ 160) := by
    apply Nominal.fresh
    intro T f F _ p
    -- Same gadget, now on top of the context T.
    constructor
    · exact lower P (x ∘ f) A B p T.view (fun _ => wx _)
    · apply (upper P (x ∘ f) A B p T.view U le_sup_left le_sup_left
        (hx.pull f.map)).trans
      have q1 : 1 ≤ Q := by linarith
      exact combine P q _ _ _ _ (Cell.width_mono le_sup_left)
        (wall_width q1 (neg_ne_zero.mpr hv) U)
        (wall_defect (zero_lt_one.trans_le q1) hv U)
  let a (z : S.E × P.G) := P.rep z.2
  let b (z : S.E × P.G) := x z.1 - P.rep z.2
  have ha : (S.fresh G).center.HoldsOn A a :=
    View.holdsOn_vertices_iff.mp fun _ ha =>
      View.Holds.actual fun _ _ hz => congrArg P.rep (hz.1.2.1 ha)
  have hb : (S.fresh G).center.HoldsOn B b :=
    View.holdsOn_vertices_iff.mp fun _ hb =>
      View.Holds.actual fun _ _ hz => gadget_has P x A B wx hb hz.1.2
  refine ⟨S.fresh G, .fresh S G, ⟨Hom.surjective_fresh S G, _, nominal⟩,
    (fun z => (a z, b z)), ?_⟩
  intro T f
  exact ⟨fun _ => add_sub_cancel _ _, ha.pull f.map, hb.pull f.map,
    fun _ => P.rep_width _, fun _ => P.sub_width (wx _) _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost ===
section




noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Profile

variable {K E ι κ G H J : Type} [Field K] [Finite ι] [Finite κ]
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]

local instance : FiniteRead := finiteRead



def interMask (s : ι → Finset Plane) (t : κ → Finset Plane) (ij : ι × κ) :
    Finset Plane :=
  (Cell.hull (s ij.1) ⊓ Cell.hull (t ij.2)).vertices

lemma interMask_attained [Nonempty ι] [Nonempty κ]
    (s : ι → Finset Plane) (t : κ → Finset Plane) (P : Plane) :
    ∃ Q R, P = Q + R ∧ mask s Q + mask t R ≤ mask (interMask s t) P := by
  obtain ⟨⟨i, j⟩, eq⟩ := exists_mask_eq (interMask s t) P
  rw [eq, interMask, span_vertices, Cell.profile_apply, Cell.support_inf]
  obtain ⟨Q, R, eq, h⟩ :=
    (Cell.finiteConv_support (Cell.hull (s i)) (Cell.hull (t j))).attain P
  exact ⟨Q, R, eq.symm, (add_le_add (mask_le s i Q) (mask_le t j R)).trans h.ge⟩

namespace View.Shared

variable {V : View Plane E} {x : E → G}
variable {s : ι → Finset Plane} {t : κ → Finset Plane}

lemma map (hx : V.Shared x s) (m : G →+ H) : V.Shared (m ∘ x) s := by
  obtain ⟨u, hu, hold⟩ := hx
  refine ⟨fun i e => m (u i e), fun e => ?_, fun i => (hold i).map m⟩
  cases nonempty_fintype ι
  simp [← hu, finsum_eq_sum_of_fintype, map_sum]

lemma add {y : E → G} (hx : V.Shared x s) (hy : V.Shared y s) :
    V.Shared (x + y) s := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun i e => u i e + v i e, fun e => ?_, fun i => (hu' i).map₂ (hv' i) (· + ·)⟩
  cases nonempty_fintype ι
  simp [← hu, ← hv, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

lemma biadd {y : E → H} (hx : V.Shared x s) (hy : V.Shared y t) (m : G →+ H →+ J) :
    V.Shared (fun e => m (x e) (y e)) (interMask s t) := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun ij e => m (u ij.1 e) (v ij.2 e), fun e => ?_, ?_⟩
  · cases nonempty_fintype ι
    cases nonempty_fintype κ
    dsimp only
    rw [← hu, ← hv, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.sum_prod_type, map_sum m,
      AddMonoidHom.finsetSum_apply]
    simp only [map_sum]
  · rintro ⟨i, j⟩ a ha
    have ha' := (Cell.hull (s i) ⊓ Cell.hull (t j)).vertices_subset ha
    obtain ⟨hi, hj⟩ := (Cell.mem_inf _ _).mp ha'
    exact (View.holdsOn_hull_iff.mpr (hu' i) a hi).map₂
      (View.holdsOn_hull_iff.mpr (hv' j) a hj)
      (fun x' y' => m x' y')

end View.Shared



namespace ColdPrice

variable [Finite G] [Finite H] [Finite J] [Nonempty ι] [Nonempty κ]

lemma valid_of_shared (p : ColdPrice K) {V : View Plane E} {x : E → G}
    {s : ι → Finset Plane} (hx : V.Shared x s) :
    p.Valid V x (mask s) := by
  intro _ _ _ W j hj
  rw [readCost_mask]
  exact p.maskCost_eq_zero (hx.pull hj)


lemma valid_transfer {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {y : E → H} {z : E → J}
    {s : ι → Finset Plane} {t : κ → Finset Plane} {f : Profile}
    (hx : p.Valid V x (mask s)) (hy : p.Valid V y (mask t))
    (h : ∀ {D : Type} (W : View Plane D) (j : D → E),
      W.Shared (x ∘ j) s → W.Shared (y ∘ j) t → p.Valid W (z ∘ j) f) :
    p.Valid V z f := by
  intro _ _ _ W j hj
  -- Prior knowledge lets us first do both reads without affecting the bill.
  rw [← (hx.pull hj).readCost_after, ← ((hy.pull hj).read _ _).readCost_after]
  refine (h _ (j ∘ Shares.base ∘ Shares.base) ?_ ?_).eq_zero
  · exact (W.shared_read (x ∘ j) s).pull ((View.comap_le_read ..).trans le_sup_left)
  · exact View.shared_read ..

lemma valid_map {p : ColdPrice K} {V : View Plane E} {x : E → G} {f : Profile}
    (hx : p.Valid V x f) (m : G →+ H) :
    p.Valid V (m ∘ x) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hx fun _ _ sx _ => p.valid_of_shared (sx.map m)

lemma valid_add {p : ColdPrice K} {V : View Plane E} {x y : E → G} {f : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y f) :
    p.Valid V (x + y) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.add sy)

lemma valid_biadd {p : ColdPrice K} {V : View Plane E} {x : E → G} {y : E → H} {f g : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y g) (m : G →+ H →+ J) :
    ∃ h : Profile, p.Valid V (fun e => m (x e) (y e)) h ∧
      ∀ P : Plane, ∃ Q R, P = Q + R ∧ f Q + g R ≤ h P := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  refine ⟨_, ?_, interMask_attained s t⟩
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.biadd sy m)



open Read

lemma readCost_fresh (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (g : Profile) :
    p.readCost (View.read ⊥ (id : G → G) s) Shares.base g =
      value G (mask s ⊔ g) - value G (mask s) := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_mask, maskCost_fresh, freshCost_eq_value, freshCost_eq_value, mask_sumElim]
  linarith only [value_modular G (mask s) (mask t)]

lemma fresh_third (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.readCost ((View.read ⊥ (id : G → G) s).read Shares.base t)
      (Shares.base ∘ Shares.base) (mask s ⊔ mask t) = 0 := by
  -- In the fresh + s context, compare t then sup with sup then t.
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  let W := View.read ⊥ (id : G → G) s
  have ht : p.Valid (W.read Shares.base u) (Shares.base ∘ Shares.base) (mask t) :=
    (p.valid_of_shared (W.shared_read Shares.base u)).mono (hu.symm ▸ le_sup_right)
  have eq := p.readCost_swap W Shares.base t Shares.base u
  rw [ht.eq_zero, hu, p.readCost_fresh, p.readCost_fresh, sup_left_idem] at eq
  exact add_left_cancel eq

lemma valid_sup {p : ColdPrice K} {q n : ℕ} [Fact q.Prime] [CharP K q]
    {V : View Plane E} {x : E → ZMod (q ^ n)} {f g : Profile}
    (hf : p.Valid V x f) (hg : p.Valid V x g) :
    p.Valid V x (f ⊔ g) := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  intro _ _ _ W j hj
  -- Again first do both reads; now the third read's cost can be controlled
  -- from above by the same increment starting fresh.
  rw [← (hf.pull hj).readCost_after, ← ((hg.pull hj).read _ _).readCost_after]
  refine le_antisymm ?_ (p.readCost_nonneg ..)
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  rw [← p.fresh_third (ZMod (q ^ n)) s t, ← hu, p.readCost_mask, p.readCost_mask]
  exact p.maskCost_marginal W (x ∘ j) s t u

end ColdPrice

open ColdPrice

theorem readKnowledge : ReadKnowledge where
  toFiniteRead := finiteRead
  holds p := fun C h => by
    rw [← span_vertices, ← mask_const (ι := Unit)]
    exact p.valid_of_shared (.single () (fun _ ha => h _ (C.vertices_subset ha)))
  const p := fun V c f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    exact p.valid_of_shared (.single (Classical.arbitrary _) (fun _ _ => View.holds_const ..))
  of_read p := fun V x => fun s => p.valid_of_shared (V.shared_read x s)
  map hx m := valid_map hx m
  add hx hy := valid_add hx hy
  biadd hx hy m := valid_biadd hx hy m
  sup hf hg := valid_sup hf hg

end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem ===
section


namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan


theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end

theorem OMA.solution : OMA.R_mo_262396_R2_H1_R1_H4_R1.H1 :=
  ⟨OAI.NumberTheory.ExtendedRiemannHypothesis.readKnowledge,
   OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.splitting,
   @OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.law_of_bose
     OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.law⟩
