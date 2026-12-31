import OMAStatements.S_isometric_immersion_hyperbolic_plane_r4
/-
Hyperbolic Isometric Immersions
Copyright 2026 Felippe Guimarães
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/FelippeGuima/hyperbolic-isometric-immersions
Revision 75d3f3150c67b30aefe5d4fc767f26a9ed6357e0, HyperbolicSpace.
Adapted and combined for the OMA Mathlib version. The final proof specializes
the horospherical metric to dimension two and changes upper half-plane coordinates.
-/

-- HyperbolicSpace.Definitions
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace

abbrev Point (r : ℕ) := ℝ × (Fin r → ℝ)
abbrev Target (r : ℕ) := EuclideanSpace ℝ (Fin (2 * (r + 1)))
abbrev Axis (r : ℕ) := Option (Fin r)

variable {r : ℕ}

def basisVector (p : Point r) : Axis r → Point r
  | none => (1, 0)
  | some i => (0, fun j => if i = j then Real.exp (-p.1) else 0)

def velocity (F : Point r → Target r) (p : Point r) (i : Axis r) : Target r :=
  fderiv ℝ F p (basisVector p i)

def Isometric (F : Point r → Target r) : Prop :=
  ∀ p i j, inner ℝ (velocity F p i) (velocity F p j) = if i = j then 1 else 0

end HyperbolicSpace
section
open scoped ContDiff Interval
open MeasureTheory Set Filter Metric
namespace HyperbolicSpace.Annulus

abbrev Plane := ℝ × ℝ

def angularPrimitive (f : Plane → ℝ) (p : Plane) :=
  ∫ t in (0:ℝ)..p.2, f (p.1,t)

def angularSolve (q f : Plane → ℝ) (p : Plane) :=
  Real.exp (-angularPrimitive q p) *
    angularPrimitive (fun x => Real.exp (angularPrimitive q x) * f x) p

end HyperbolicSpace.Annulus

end
section
open scoped ContDiff Real
namespace HyperbolicSpace.Ribbon

abbrev V3 := Fin 3 → ℝ

def gamma (l t : ℝ) : V3 :=
  ![Real.cos l ^ 2 * Real.cos t - Real.sin l ^ 2 / 3 * Real.cos (3 * t),
    Real.cos l ^ 2 * Real.sin t + Real.sin l ^ 2 / 3 * Real.sin (3 * t),
    Real.cos l * Real.sin l * Real.cos (2 * t)]

def tangent (l t : ℝ) : V3 :=
  ![-(Real.cos l ^ 2) * Real.sin t + Real.sin l ^ 2 * Real.sin (3 * t),
    Real.cos l ^ 2 * Real.cos t + Real.sin l ^ 2 * Real.cos (3 * t),
    -2 * Real.cos l * Real.sin l * Real.sin (2 * t)]

def accel (l t : ℝ) : V3 :=
  ![-(Real.cos l ^ 2) * Real.cos t + 3 * Real.sin l ^ 2 * Real.cos (3 * t),
    -(Real.cos l ^ 2) * Real.sin t - 3 * Real.sin l ^ 2 * Real.sin (3 * t),
    -4 * Real.cos l * Real.sin l * Real.cos (2 * t)]

def curvature (l t : ℝ) : ℝ := Real.sqrt (accel l t ⬝ᵥ accel l t)

end HyperbolicSpace.Ribbon

end

section
open scoped ContDiff Real Matrix
namespace HyperbolicSpace.Ribbon

def binormal (l t : ℝ) : V3 :=
  (curvature l t)⁻¹ • crossProduct (tangent l t) (accel l t)

def pitch (l t : ℝ) : ℝ :=
  -(deriv (binormal l) t ⬝ᵥ accel l t) / (accel l t ⬝ᵥ accel l t)

def ruling (l t : ℝ) : V3 := binormal l t + pitch l t • tangent l t

end HyperbolicSpace.Ribbon

end

section
open scoped ContDiff Matrix
open Filter
namespace HyperbolicSpace.Annulus

abbrev Vec := Fin 4 → ℝ

abbrev Surface := Plane → Vec

abbrev Tensor := Fin 3 → Plane → ℝ

def du {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p : Plane) := fderiv ℝ f p (1,0)

def da {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p : Plane) := fderiv ℝ f p (0,1)

def metricVariation (J V : Surface) : Tensor :=
  ![fun p => 2 * (du J p ⬝ᵥ du V p),
    fun p => du J p ⬝ᵥ da V p + da J p ⬝ᵥ du V p,
    fun p => 2 * (da J p ⬝ᵥ da V p)]

def frame (J : Surface) (p : Plane) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![du J p, da J p, du (du J) p, da (da J) p]

def coefficient (J : Surface) (i : Fin 4) (p : Plane) :=
  ((du (da J) p) ᵥ* (frame J p)⁻¹) i

def scalarWeight (J : Surface) (p : Plane) :=
  2 * coefficient J 2 p

def denominator (J : Surface) (p : Plane) :=
  1 - 4 * coefficient J 2 p * coefficient J 3 p

def scalarQ (J : Surface) (p : Plane) :=
  (du (scalarWeight J) p - 2 * (coefficient J 0 p +
    coefficient J 1 p * scalarWeight J p + coefficient J 3 p * da (scalarWeight J) p)) /
    denominator J p

def scalarF (J : Surface) (h : Tensor) (p : Plane) :=
  (h 1 p - coefficient J 2 p * h 0 p - coefficient J 3 p * h 2 p) / denominator J p

def scalarV (J : Surface) (h : Tensor) :=
  angularSolve (scalarQ J) (scalarF J h)

def frameData (J : Surface) (h : Tensor) (p : Plane) : Vec :=
  ![scalarV J h p, scalarWeight J p * scalarV J h p,
    du (scalarV J h) p - h 0 p / 2,
    da (scalarWeight J * scalarV J h) p - h 2 p / 2]

def linearInverse (J : Surface) (h : Tensor) (p : Plane) : Vec :=
  (frame J p)⁻¹ *ᵥ frameData J h p

end HyperbolicSpace.Annulus

end

section
open scoped ContDiff Real Matrix
open HyperbolicSpace.Annulus
namespace HyperbolicSpace.Ribbon

def join4 (x : V3) (s : ℝ) : Vec := ![x 0, x 1, x 2, s]
section Partial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {p : Plane} {v : E}
end Partial
section Bending

def h (δ u : ℝ) : ℝ := δ * Real.cos (u / δ)

def z (δ u : ℝ) : ℝ := δ * Real.sin (u / δ)
variable {δ : ℝ}
end Bending

def theta (δ l : ℝ) (p : Plane) : ℝ := p.2 + h δ p.1 * pitch l p.2

def reference (δ l : ℝ) : Surface := fun p =>
  join4 (gamma l p.2 + h δ p.1 • ruling l p.2) (z δ p.1)
section Derivatives
variable {δ : ℝ}
end Derivatives
section Metric
variable {δ : ℝ}
end Metric
section Frame
variable {δ l : ℝ} {p : Plane}
end Frame
section Family

def reflect4 (v : Vec) : Vec := ![v 0, -v 1, v 2, v 3]

end Family

end HyperbolicSpace.Ribbon

end

section
open scoped ContDiff Topology Real
open HyperbolicSpace.Annulus
namespace HyperbolicSpace.Ribbon

def shear (Θ : Plane → ℝ) (p : Plane) : Plane := (p.1, Θ p)

def unshear (Θ : Plane → ℝ) : Plane → Plane := Function.invFun (shear Θ)

end HyperbolicSpace.Ribbon

end

section
open scoped ContDiff Matrix
open Filter
namespace HyperbolicSpace.Annulus

def IsPeriodic {E : Type} (f : Plane → E) : Prop :=
  ∀ u : ℝ, Function.Periodic (fun θ => f (u,θ)) (2*Real.pi)

def reflect (p : Plane) : Plane := (p.1,-p.2)

def reflectionSign (i : Fin 4) : ℝ := if i = 1 then -1 else 1

def IsEquivariant (J : Surface) : Prop :=
  ∀ p i, J (reflect p) i = reflectionSign i * J p i

def IsInvariant (h : Tensor) : Prop :=
  ∀ p i, h i (reflect p) = (if i = 1 then -1 else 1) * h i p

end HyperbolicSpace.Annulus

end
section
namespace HyperbolicSpace
variable {r : ℕ}

def metric (p v w : Point r) : ℝ :=
  v.1 * w.1 + Real.exp (2 * p.1) * ∑ i : Fin r, v.2 i * w.2 i

end HyperbolicSpace

end

section
open Filter Set
open scoped ContDiff Topology
namespace HyperbolicSpace.Blocks

abbrev Pair := Fin 2 → ℝ

abbrev Space (r : ℕ) := Axis r → Pair
variable {r : ℕ}

def pairDot (v w : Space r) : ℝ := ∑ i, v i ⬝ᵥ w i

def radius (a : ℝ) (k : ℕ) : ℝ := a / (3:ℝ)^k

def circle (a : ℝ) (k : ℕ) (t x : ℝ) : Pair :=
  let b := radius a k
  ![(-1:ℝ)^k * b * Real.exp t * Real.cos (x/b), b * Real.exp t * Real.sin (x/b)]

end HyperbolicSpace.Blocks

end
section
open Filter Set
open scoped ContDiff Topology
namespace HyperbolicSpace.Blocks
variable {r : ℕ}

def blockIndex (r : ℕ) : Fin (2 * (r + 1)) ≃ Axis r × Fin 2 :=
  Fintype.equivOfCardEq (by simp [Axis, Nat.mul_comm])

def blockMap (r : ℕ) : Space r →L[ℝ] Target r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (fun i => v (blockIndex r i).1 (blockIndex r i).2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem blockMap_inner (v w : Space r) :
    inner ℝ (blockMap r v) (blockMap r w) = pairDot v w := by
  let g : Axis r × Fin 2 → ℝ := fun i => v i.1 i.2 * w i.1 i.2
  rw [PiLp.inner_apply]
  calc
    _ = ∑ i, g (blockIndex r i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [RCLike.inner_apply]
      exact mul_comm _ _
    _ = ∑ j, g j := (blockIndex r).sum_comp g
    _ = pairDot v w := Fintype.sum_prod_type g

end HyperbolicSpace.Blocks

end
section
open Set Filter
open scoped ContDiff Topology Real
namespace HyperbolicSpace.Blocks.Extension
open HyperbolicSpace.Annulus

def Match (r : ℝ) (F G : Surface) : Prop :=
  ∀ᶠ t in 𝓝 r, ∀ x, F (t,x) = G (t,x)

def revolution (d : ℝ) (k : ℕ) (H Z : ℝ → ℝ) (p : Plane) : Vec :=
  ![circle d k p.1 p.2 0, circle d k p.1 p.2 1, H p.1, Z p.1]

end HyperbolicSpace.Blocks.Extension

end
end
end

-- HyperbolicSpace.Metric
section
noncomputable section

namespace HyperbolicSpace

variable {r : ℕ}

def frameCoeff (p v : Point r) : Axis r → ℝ
  | none => v.1
  | some i => Real.exp p.1 * v.2 i

theorem sum_frameCoeff (p v : Point r) :
    ∑ i : Axis r, frameCoeff p v i • basisVector p i = v := by
  rw [Fintype.sum_option]
  ext j
  · simp [Prod.fst_sum, frameCoeff, basisVector]
  · simp [Prod.snd_sum, Finset.sum_apply, frameCoeff, basisVector, mul_ite,
      Real.exp_neg, mul_right_comm, Real.exp_ne_zero]

theorem metric_eq_sum (p v w : Point r) :
    metric p v w = ∑ i : Axis r, frameCoeff p v i * frameCoeff p w i := by
  simp only [metric, Fintype.sum_option, frameCoeff, two_mul, Real.exp_add, Finset.mul_sum]
  apply congrArg (v.1 * w.1 + ·)
  exact Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _

theorem frameCoeff_basisVector (p : Point r) (i j : Axis r) :
    frameCoeff p (basisVector p i) j = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [basisVector, frameCoeff, mul_ite, Real.exp_neg, Real.exp_ne_zero]

theorem metric_basisVector (p : Point r) (i j : Axis r) :
    metric p (basisVector p i) (basisVector p j) = if i = j then 1 else 0 := by
  rw [metric_eq_sum]
  simp [frameCoeff_basisVector]

theorem fderiv_eq_sum (F : Point r → Target r) (p v : Point r) :
    fderiv ℝ F p v = ∑ i : Axis r, frameCoeff p v i • velocity F p i := by
  simpa only [map_sum, map_smul, velocity] using
    congrArg (fderiv ℝ F p) (sum_frameCoeff p v).symm

theorem isometric_iff (F : Point r → Target r) :
    Isometric F ↔ ∀ p v w, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) = metric p v w := by
  constructor
  · intro h p v w
    have ho : Orthonormal ℝ (velocity F p) := orthonormal_iff_ite.mpr (h p)
    rw [fderiv_eq_sum F p v, fderiv_eq_sum F p w, ho.inner_sum, metric_eq_sum]
    simp
  · intro h p i j
    rw [← metric_basisVector p]
    exact h p _ _

end HyperbolicSpace
end
end

-- HyperbolicSpace.Repeat
section
noncomputable section
open scoped ContDiff Topology
open Filter

namespace HyperbolicSpace

variable {r : ℕ}

def deck (L : ℝ) (p : Point r) : Point r :=
  (p.1 + L, Real.exp (-L) • p.2)

theorem deck_add (a b : ℝ) (p : Point r) :
    deck a (deck b p) = deck (a + b) p := by
  simp only [deck, smul_smul, ← Real.exp_add]
  congr 1
  · ring
  · rw [neg_add]

theorem contDiff_deck (a : ℝ) : ContDiff ℝ ∞ (deck (r := r) a) :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_snd.const_smul _)

theorem fderiv_deck_basisVector (a : ℝ) (p : Point r) (i : Axis r) :
    fderiv ℝ (deck a) p (basisVector p i) = basisVector (deck a p) i := by
  have hd : HasFDerivAt (deck a) ((ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)).prod
      (Real.exp (-a) • ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ))) p :=
    (hasFDerivAt_fst.add_const a).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul (Real.exp (-a)))
  rw [hd.fderiv]
  cases i with
  | none => simp [basisVector]
  | some i =>
    apply Prod.ext
    · rfl
    funext j
    by_cases hij : i = j <;> simp [basisVector, deck, hij, Real.exp_add, mul_comm]

theorem deck_to_strip {L : ℝ} (hL : 0 < L) (p : Point r) :
    ∃ k : ℤ, (deck ((k : ℝ) * L) p).1 ∈ Set.Ico 0 L := by
  refine ⟨-⌊p.1 / L⌋, ?_⟩
  simp only [deck, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  exact ⟨Int.sub_floor_div_mul_nonneg p.1 hL, Int.sub_floor_div_mul_lt p.1 hL⟩

private def extension (L : ℝ) (G : Point r → Target r) (v : Target r)
    (p : Point r) : Target r :=
  let k := ⌊p.1 / L⌋
  G (deck (-(k * L)) p) + k • v

private theorem extension_shift {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (k : ℤ) (p : Point r) :
    extension L G v (deck (k * L) p) = extension L G v p + k • v := by
  have hfloor : ⌊(deck (k * L) p).1 / L⌋ = ⌊p.1 / L⌋ + k := by
    change ⌊(p.1 + k * L) / L⌋ = _
    rw [add_div, mul_div_cancel_right₀ _ hL.ne', Int.floor_add_intCast]
  simp only [extension, hfloor, deck_add, Int.cast_add, add_zsmul, add_assoc]
  rw [show -((↑⌊p.1 / L⌋ + (k : ℝ)) * L) + k * L = -(↑⌊p.1 / L⌋ * L) by ring]

private theorem extension_strip {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (p : Point r) (hp : p.1 ∈ Set.Ico 0 L) : extension L G v p = G p := by
  have hfloor : ⌊p.1 / L⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hp.1 hL.le, (div_lt_one hL).mpr hp.2⟩
  simp [extension, hfloor, deck]

private theorem extension_agrees {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v)
    (p : Point r) (hp : p.1 ∈ Set.Ico 0 L) : extension L G v =ᶠ[𝓝 p] G := by
  rcases hp.1.eq_or_lt with he | ht
  · have hnear : ∀ᶠ q : Point r in 𝓝 p, q.1 ∈ Set.Ioo (-L) L :=
      continuous_fst.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (he ▸ neg_neg_of_pos hL) hp.2)
    filter_upwards [hnear, hm p he.symm] with q hq hmatch
    rcases le_or_gt 0 q.1 with h | h
    · exact extension_strip hL G v q ⟨h, hq.2⟩
    have htop : (deck L q).1 ∈ Set.Ico 0 L := by
      change q.1 + L ∈ Set.Ico 0 L
      exact ⟨by linarith [hq.1], by linarith⟩
    have hshift := extension_shift hL G v 1 q
    rw [Int.cast_one, one_mul, one_zsmul, extension_strip hL G v _ htop, hmatch] at hshift
    exact (add_right_cancel hshift).symm
  · have hnear : ∀ᶠ q : Point r in 𝓝 p, q.1 ∈ Set.Ioo 0 L :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht hp.2)
    filter_upwards [hnear] with q hq
    exact extension_strip hL G v q ⟨hq.1.le, hq.2⟩

private theorem extension_chart {L : ℝ} (hL : 0 < L) (G : Point r → Target r)
    (v : Target r) (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v)
    (p : Point r) : ∃ k : ℤ, (deck (k * L) p).1 ∈ Set.Icc 0 L ∧
      extension L G v =ᶠ[𝓝 p] fun q => G (deck (k * L) q) - k • v := by
  obtain ⟨k, hk⟩ := deck_to_strip hL p
  refine ⟨k, ⟨hk.1, hk.2.le⟩, ?_⟩
  have he := extension_agrees hL G v hm _ hk
  have ht : Tendsto (deck (k * L)) (𝓝 p) (𝓝 (deck (k * L) p)) :=
    (contDiff_deck _).continuous.continuousAt
  filter_upwards [ht.eventually he] with q hq
  exact eq_sub_iff_add_eq.mpr ((extension_shift hL G v k q).symm.trans hq)

theorem repeat_strip {r : ℕ} (L : ℝ) (hL : 0 < L) (G : Point r → Target r) (v : Target r)
    (hs : ∀ p, p.1 ∈ Set.Icc 0 L → ContDiffAt ℝ ∞ G p)
    (hi : ∀ p, p.1 ∈ Set.Icc 0 L → ∀ i j,
      inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0)
    (hm : ∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F ∧
      (∀ p, p.1 ∈ Set.Ico 0 L → ∀ᶠ q in 𝓝 p, F q = G q) ∧ ∀ p, F (deck L p) = F p + v := by
  refine ⟨extension L G v, contDiff_iff_contDiffAt.mpr ?_, ?_, extension_agrees hL G v hm, ?_⟩
  · intro p
    obtain ⟨k, hk, he⟩ := extension_chart hL G v hm p
    have hc := (hs _ hk).comp p (contDiff_deck (k * L)).contDiffAt
    exact (hc.sub contDiffAt_const).congr_of_eventuallyEq he
  · intro p i j
    obtain ⟨k, hk, he⟩ := extension_chart hL G v hm p
    have hg := ((hs _ hk).differentiableAt (by simp)).hasFDerivAt
    have hd := ((contDiff_deck (r := r) (k * L)).differentiable (by simp) p).hasFDerivAt
    have hf := ((hg.comp p hd).sub_const (k • v)).congr_of_eventuallyEq he
    have hv (a : Axis r) :
        velocity (extension L G v) p a = velocity G (deck (k * L) p) a := by
      unfold velocity
      rw [hf.fderiv, ContinuousLinearMap.comp_apply, fderiv_deck_basisVector]
    rw [hv, hv]
    exact hi _ hk i j
  · intro p
    simpa using extension_shift hL G v 1 p

end HyperbolicSpace
end
end

-- HyperbolicSpace.Strip
section
noncomputable section
open scoped ContDiff Topology
open Filter

namespace HyperbolicSpace

def HasStrip (r : ℕ) : Prop :=
  ∃ (L T : ℝ) (G : Point r → Target r) (v : Target r), 0 < L ∧ 0 < T ∧
    (∀ p, p.1 ∈ Set.Icc 0 L → ContDiffAt ℝ ∞ G p) ∧
    (∀ p, p.1 ∈ Set.Icc 0 L → ∀ i j,
      inner ℝ (velocity G p i) (velocity G p j) = if i = j then 1 else 0) ∧
    (∀ p : Point r, p.1 = 0 → ∀ᶠ q in 𝓝 p, G (deck L q) = G q + v) ∧
    ∀ (z : Fin r → ℤ) (p : Point r), p.1 ∈ Set.Ico 0 L →
      ∀ᶠ q in 𝓝 p, G (q.1, q.2 + fun i => (z i : ℝ) * T) = G q

theorem immersion_of_strip {r : ℕ} (h : HasStrip r) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F := by
  obtain ⟨L, _, G, v, hL, _, hs, hi, hm, _⟩ := h
  obtain ⟨F, hF, hIso, _, _⟩ := repeat_strip L hL G v hs hi hm
  exact ⟨F, hF, hIso⟩

end HyperbolicSpace
end
end

-- HyperbolicSpace.Blocks
section
noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks

abbrev Levels (r : ℕ) := Fin r → ℕ

variable {r : ℕ}

def radialSum (a : ℝ) (k : Levels r) : ℝ := ∑ i, (radius a (k i))^2

def axial (R t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, Real.sqrt (1-R*Real.exp (2*u))

def collar (a : ℝ) (k : Levels r) (p : Point r) : Space r
  | none => ![0, axial (radialSum a k) p.1]
  | some i => circle a (k i) p.1 (p.2 i)

def shiftX (a : ℝ) (z : Fin r → ℤ) (p : Point r) : Point r :=
  (p.1, p.2 + fun i => (z i : ℝ) * (2*Real.pi*a))

def Piece (a b c : ℝ) (k l : Levels r) : Prop :=
  ∃ (J : Point r → Space r) (v w : Space r),
    (∀ p, p.1 ∈ Icc b c → ContDiffAt ℝ ∞ J p) ∧
    (∀ p, p.1 ∈ Icc b c → ∀ x y,
      pairDot (fderiv ℝ J p x) (fderiv ℝ J p y) = metric p x y) ∧
    (∀ (z : Fin r → ℤ) (p : Point r), p.1 ∈ Icc b c →
      ∀ᶠ q in 𝓝 p, J (shiftX a z q) = J q) ∧
    (∀ p : Point r, p.1 = b → ∀ᶠ q in 𝓝 p, J q = collar a k q + v) ∧
    (∀ p : Point r, p.1 = c → ∀ᶠ q in 𝓝 p, J q = collar a l q + w)

def increment (k : Levels r) (i : Fin r) : Levels r := Function.update k i (k i + 1)

def CanChange (r : ℕ) : Prop :=
  ∀ (b c : ℝ), b < c → ∀ (k : Levels r) (i : Fin r),
    ∀ᶠ a in 𝓝[>] (0:ℝ), Piece a b c k (increment k i)

end HyperbolicSpace.Blocks
end
end

-- HyperbolicSpace.Angular
section
noncomputable section
open scoped ContDiff Interval
open MeasureTheory Set Filter Metric

namespace HyperbolicSpace.Annulus

section ParameterIntegration

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def partialParam (f : P × ℝ → E) (x : P × ℝ) : P →L[ℝ] E :=
  (fderiv ℝ f x).comp (ContinuousLinearMap.inl ℝ P ℝ)

omit [FiniteDimensional ℝ P] [CompleteSpace E] in
private theorem partialParam_smooth {f : P × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialParam f) :=
  (hf.fderiv_right (by simp)).clm_comp contDiff_const

omit [CompleteSpace E] in
private theorem integral_param_hasFDeriv {f : P × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (p : P) (a b : ℝ) :
    HasFDerivAt (fun q => ∫ u in a..b, f (q, u))
      (∫ u in a..b, partialParam f (p,u)) p := by
  have hg := (partialParam_smooth hf).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod (isCompact_uIcc (a := a) (b := b))
    ).exists_bound_of_continuousOn hg.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q u => f (q,u)) (F' := fun q u => partialParam f (q,u))
    (μ := volume) (a := a) (b := b) (x₀ := p) (bound := fun _ => C) (Metric.ball_mem_nhds p zero_lt_one)
  · exact .of_forall fun q => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun u hu q hq => hC (q,u) ⟨ball_subset_closedBall hq, uIoc_subset_uIcc hu⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun u _ q _ => (hf.differentiable (by simp) (q,u)).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_left q u)

private theorem integral_param_contDiff_nat (n : ℕ) {f : P × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) : ContDiff ℝ n (fun q => ∫ u in a..b, f (q, u)) := by
  induction n generalizing E with
  | zero =>
    exact contDiff_zero.mpr (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q u => f (q,u)) hf.continuous a b)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (integral_param_hasFDeriv hf x a b).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (fun q => ∫ u in a..b, f (q,u)) =
        fun q => ∫ u in a..b, partialParam f (q,u) :=
      funext fun q => (integral_param_hasFDeriv hf q a b).fderiv
    rw [he]
    exact ih (partialParam_smooth hf)

end ParameterIntegration

variable {f q : Plane → ℝ}

@[simp] theorem angularPrimitive_zero (f : Plane → ℝ) (u : ℝ) :
    angularPrimitive f (u,0) = 0 := by simp [angularPrimitive]

@[simp] theorem angularSolve_zero (q f : Plane → ℝ) (u : ℝ) :
    angularSolve q f (u,0) = 0 := by simp [angularSolve]

theorem angularPrimitive_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularPrimitive f) := by
  let g := fun (x : Plane × ℝ) => f (x.1.1,x.1.2*x.2)
  have hg : ContDiff ℝ ∞ g := hf.comp
    (by fun_prop : ContDiff ℝ ∞ (fun x : Plane × ℝ => (x.1.1,x.1.2*x.2)))
  have hi : ContDiff ℝ ∞ (fun p : Plane => ∫ u in (0:ℝ)..1, g (p,u)) :=
    contDiff_infty.mpr fun n => integral_param_contDiff_nat n hg 0 1
  have he (p : Plane) : angularPrimitive f p = p.2 • ∫ u in (0:ℝ)..1, g (p,u) := by
    simpa [angularPrimitive,g] using (intervalIntegral.smul_integral_comp_mul_left
      (fun u => f (p.1,u)) (a := 0) (b := 1) p.2).symm
  rw [funext he]
  exact contDiff_snd.smul hi

theorem angularSolve_smooth (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularSolve q f) := by
  have h := angularPrimitive_smooth hq
  exact h.neg.exp.mul (angularPrimitive_smooth (h.exp.mul hf))

theorem angularPrimitive_radial (hf : ContDiff ℝ ∞ f) (p : Plane) :
    fderiv ℝ (angularPrimitive f) p (1,0) =
      angularPrimitive (fun x => fderiv ℝ f x (1,0)) p := by
  have hs := ((angularPrimitive_smooth hf).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hi := (integral_param_hasFDeriv hf p.1 0 p.2).hasDerivAt
  have hc : Continuous (fun u => partialParam f (p.1,u)) :=
    (partialParam_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)
  calc
    _ = (∫ u in (0:ℝ)..p.2, partialParam f (p.1,u)) 1 := hs.unique hi
    _ = _ := by
      rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable ..)]
      rfl

theorem angularPrimitive_hasDerivAt (hf : Continuous f) (u θ : ℝ) :
    HasDerivAt (fun t => angularPrimitive f (u,t)) (f (u,θ)) θ := by
  have h : Continuous (fun t => f (u,t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem angularPrimitive_angular (hf : ContDiff ℝ ∞ f) (p : Plane) :
    fderiv ℝ (angularPrimitive f) p (0,1) = f p := by
  have hs := ((angularPrimitive_smooth hf).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact hs.unique (angularPrimitive_hasDerivAt hf.continuous p.1 p.2)

theorem angularSolve_eq (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (p : Plane) :
    fderiv ℝ (angularSolve q f) p (0,1) + q p * angularSolve q f p = f p := by
  have hs := ((angularSolve_smooth hq hf).differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hi := ((angularPrimitive_hasDerivAt hq.continuous p.1 p.2).neg.exp).mul
    (angularPrimitive_hasDerivAt ((angularPrimitive_smooth hq).exp.continuous.mul hf.continuous)
      p.1 p.2)
  rw [hs.unique hi]
  simp only [angularSolve, Pi.mul_apply, Pi.neg_apply, Prod.mk.eta]
  have hcancel : Real.exp (-angularPrimitive q p) * Real.exp (angularPrimitive q p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination f p * hcancel

theorem angularPrimitive_even (ho : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ))) (u : ℝ) :
    Function.Even (fun θ => angularPrimitive f (u,θ)) := by
  intro θ
  have h := intervalIntegral.integral_comp_neg (fun t => f (u,t)) (a := 0) (b := θ)
  have hn (t : ℝ) : f (u,-t) = -f (u,t) := ho u t
  simp only [neg_zero, hn, intervalIntegral.integral_neg] at h
  simpa only [angularPrimitive, intervalIntegral.integral_symm (a := 0) (b := -θ),
    neg_inj] using h.symm

theorem angularPrimitive_fullTurn (ho : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ)))
    (hp : ∀ u : ℝ, Function.Periodic (fun θ => f (u,θ)) (2*Real.pi)) (u : ℝ) :
    angularPrimitive f (u,2*Real.pi) = 0 := by
  have hn (t : ℝ) : f (u,2*Real.pi-t) = -f (u,t) := by
    rw [sub_eq_neg_add]
    exact (hp u (-t)).trans (ho u t)
  have h := intervalIntegral.integral_comp_sub_left (fun t => f (u,t)) (a := 0)
    (b := 2*Real.pi) (2*Real.pi)
  simp only [sub_self, sub_zero, hn, intervalIntegral.integral_neg] at h
  unfold angularPrimitive
  dsimp
  linarith

theorem angularPrimitive_periodic (hf : Continuous f)
    (ho : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ)))
    (hp : ∀ u : ℝ, Function.Periodic (fun θ => f (u,θ)) (2*Real.pi)) (u : ℝ) :
    Function.Periodic (fun θ => angularPrimitive f (u,θ)) (2*Real.pi) := by
  intro θ
  have h : Continuous (fun t => f (u,t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hz : (∫ t in (0:ℝ)..2*Real.pi, f (u,t)) = 0 :=
    angularPrimitive_fullTurn ho hp u
  simpa [angularPrimitive, hz] using (hp u).intervalIntegral_add_eq_add 0 θ
    (fun a b => h.intervalIntegrable a b)

theorem angularSolve_even (hqo : ∀ u : ℝ, Function.Odd (fun θ => q (u,θ)))
    (hfo : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ))) (u : ℝ) :
    Function.Even (fun θ => angularSolve q f (u,θ)) := by
  have he (v θ : ℝ) : angularPrimitive q (v,-θ) = angularPrimitive q (v,θ) :=
    angularPrimitive_even hqo v θ
  have h (v : ℝ) : Function.Odd (fun θ => Real.exp (angularPrimitive q (v,θ)) * f (v,θ)) := by
    intro θ
    dsimp
    rw [he, show f (v,-θ) = -f (v,θ) from hfo v θ, mul_neg]
  intro θ
  simp only [angularSolve, he]
  exact congrArg _ (angularPrimitive_even
    (f := fun p => Real.exp (angularPrimitive q p) * f p) h u θ)

theorem angularSolve_periodic (hq : ContDiff ℝ ∞ q) (hf : Continuous f)
    (hqo : ∀ u : ℝ, Function.Odd (fun θ => q (u,θ)))
    (hfo : ∀ u : ℝ, Function.Odd (fun θ => f (u,θ)))
    (hqp : ∀ u : ℝ, Function.Periodic (fun θ => q (u,θ)) (2*Real.pi))
    (hfp : ∀ u : ℝ, Function.Periodic (fun θ => f (u,θ)) (2*Real.pi)) (u : ℝ) :
    Function.Periodic (fun θ => angularSolve q f (u,θ)) (2*Real.pi) := by
  let g := fun p => Real.exp (angularPrimitive q p) * f p
  have hgp (v : ℝ) : Function.Periodic (fun θ => g (v,θ)) (2*Real.pi) :=
    ((angularPrimitive_periodic hq.continuous hqo hqp v).comp Real.exp).mul (hfp v)
  have hgo (v : ℝ) : Function.Odd (fun θ => g (v,θ)) := by
    intro θ
    change Real.exp (angularPrimitive q (v,-θ)) * f (v,-θ) = _
    rw [show angularPrimitive q (v,-θ) = angularPrimitive q (v,θ) from angularPrimitive_even hqo v θ,
      show f (v,-θ) = -f (v,θ) from hfo v θ, mul_neg]
  exact ((angularPrimitive_periodic hq.continuous hqo hqp u).comp
    (fun x => Real.exp (-x))).mul (angularPrimitive_periodic (f := g)
      ((angularPrimitive_smooth hq).exp.continuous.mul hf) hgo hgp u)

theorem angularSolve_eq_zero_of_slice (q : Plane → ℝ) {u : ℝ} (hf : ∀ t, f (u,t) = 0)
    (θ : ℝ) : angularSolve q f (u,θ) = 0 := by
  simp [angularSolve, angularPrimitive, hf]

theorem norm_angularPrimitive_le {u C : ℝ}
    (hp : Function.Periodic (fun θ => angularPrimitive f (u,θ)) (2*Real.pi))
    (hb : ∀ θ : ℝ, ‖f (u,θ)‖ ≤ C) (θ : ℝ) :
    ‖angularPrimitive f (u,θ)‖ ≤ C * (2*Real.pi) := by
  obtain ⟨v,hv,he⟩ := hp.exists_mem_Ico₀ (by positivity) θ
  have hC := (norm_nonneg _).trans (hb 0)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v)
    (f := fun t => f (u,t)) (C := C) (fun t _ => hb t)
  rw [sub_zero, abs_of_nonneg hv.1] at hi
  change angularPrimitive f (u,θ) = angularPrimitive f (u,v) at he
  rw [he]
  exact hi.trans (mul_le_mul_of_nonneg_left hv.2.le hC)

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.LinearInverse
section
noncomputable section
open scoped ContDiff Matrix
open Filter

namespace HyperbolicSpace.Annulus

section Calculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {p : Plane}

theorem du_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (du f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem da_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (da f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem du_smoothAt (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (du f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem da_smoothAt (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (da f) p :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem da_du (hf : ContDiffAt ℝ ∞ f p) : da (du f) p = du (da f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hSym := hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
  unfold da du
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hSym _ _

theorem fderiv_dot {U V : Surface} (hU : DifferentiableAt ℝ U p)
    (hV : DifferentiableAt ℝ V p) (d : Plane) :
    fderiv ℝ (fun x => U x ⬝ᵥ V x) p d =
      U p ⬝ᵥ fderiv ℝ V p d + fderiv ℝ U p d ⬝ᵥ V p := by
  let u := fun i x => U x i
  let v := fun i x => V x i
  have hu : ∀ i, DifferentiableAt ℝ (u i) p := differentiableAt_pi.mp hU
  have hv : ∀ i, DifferentiableAt ℝ (v i) p := differentiableAt_pi.mp hV
  have hdu : fderiv ℝ U p = ContinuousLinearMap.pi (fun i => fderiv ℝ (u i) p) :=
    fderiv_pi hu
  have hdv : fderiv ℝ V p = ContinuousLinearMap.pi (fun i => fderiv ℝ (v i) p) :=
    fderiv_pi hv
  have he : (fun x => U x ⬝ᵥ V x) = ∑ i, u i * v i := by
    funext x
    simp only [dotProduct, Finset.sum_apply, Pi.mul_apply, u, v]
  rw [he, hdu, hdv, fderiv_sum (fun i _ => (hu i).mul (hv i))]
  simp only [sum_apply, fderiv_mul (hu _) (hv _),
    add_apply, smul_apply, smul_eq_mul, dotProduct,
    ContinuousLinearMap.pi_apply, Finset.sum_add_distrib, u, v, mul_comm]

end Calculus

section Smoothness

variable {J : Surface} {h : Tensor} {p : Plane}

theorem frame_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x => frame J x i j) p := by
  fin_cases i
  · exact contDiffAt_pi.mp (du_smoothAt hJ) j
  · exact contDiffAt_pi.mp (da_smoothAt hJ) j
  · exact contDiffAt_pi.mp (du_smoothAt (du_smoothAt hJ)) j
  · exact contDiffAt_pi.mp (da_smoothAt (da_smoothAt hJ)) j

private theorem det_smoothAt {A : Plane → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun x => A x i j) p) :
    ContDiffAt ℝ ∞ (fun x => (A x).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hA (σ i) i)

private theorem inv_smoothAt {A : Plane → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun x => A x i j) p) (hdet : (A p).det ≠ 0)
    (i j : Fin 4) : ContDiffAt ℝ ∞ (fun x => (A x)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, Matrix.adjugate_apply]
  apply ((det_smoothAt hA).inv hdet).mul
  apply det_smoothAt
  intro k m
  by_cases hkj : k = j
  · subst k; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simpa [Matrix.updateRow_ne hkj] using hA k m

theorem coefficient_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0)
    (i : Fin 4) : ContDiffAt ℝ ∞ (coefficient J i) p :=
  ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (contDiffAt_pi.mp (du_smoothAt (da_smoothAt hJ)) j).mul
      (inv_smoothAt (frame_smoothAt hJ) hdet j i)

theorem scalarWeight_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0) :
    ContDiffAt ℝ ∞ (scalarWeight J) p :=
  contDiffAt_const.mul (coefficient_smoothAt hJ hdet 2)

theorem denominator_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0) :
    ContDiffAt ℝ ∞ (denominator J) p := by
  have hc := coefficient_smoothAt hJ hdet
  exact contDiffAt_const.sub ((contDiffAt_const.mul (hc 2)).mul (hc 3))

theorem scalarQ_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hdet : (frame J p).det ≠ 0)
    (hd : denominator J p ≠ 0) : ContDiffAt ℝ ∞ (scalarQ J) p := by
  have hc := coefficient_smoothAt hJ hdet
  have hw := scalarWeight_smoothAt hJ hdet
  exact ((du_smoothAt hw).sub (contDiffAt_const.mul
    (((hc 0).add ((hc 1).mul hw)).add ((hc 3).mul (da_smoothAt hw))))).div
      (denominator_smoothAt hJ hdet) hd

theorem scalarF_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p)
    (hdet : (frame J p).det ≠ 0) (hd : denominator J p ≠ 0) :
    ContDiffAt ℝ ∞ (scalarF J h) p := by
  have hc := coefficient_smoothAt hJ hdet
  exact (((hh 1).sub ((hc 2).mul (hh 0))).sub ((hc 3).mul (hh 2))).div
    (denominator_smoothAt hJ hdet) hd

theorem scalarQ_smooth (hJ : ContDiff ℝ ∞ J) (hdet : ∀ x, (frame J x).det ≠ 0)
    (hd : ∀ x, denominator J x ≠ 0) : ContDiff ℝ ∞ (scalarQ J) :=
  contDiff_iff_contDiffAt.mpr fun p => scalarQ_smoothAt hJ.contDiffAt (hdet p) (hd p)

theorem scalarF_smooth (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    ContDiff ℝ ∞ (scalarF J h) :=
  contDiff_iff_contDiffAt.mpr fun p => scalarF_smoothAt hJ.contDiffAt
    (fun i => (hh i).contDiffAt) (hdet p) (hd p)

theorem scalarV_smooth (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    ContDiff ℝ ∞ (scalarV J h) :=
  angularSolve_smooth (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd)

theorem frameData_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p)
    (hdet : (frame J p).det ≠ 0) (hv : ContDiffAt ℝ ∞ (scalarV J h) p) :
    ContDiffAt ℝ ∞ (frameData J h) p := by
  have hw := scalarWeight_smoothAt hJ hdet
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hv
  · exact hw.mul hv
  · exact (du_smoothAt hv).sub ((hh 0).div_const 2)
  · exact (da_smoothAt (hw.mul hv)).sub ((hh 2).div_const 2)

theorem linearInverse_smoothAt (hJ : ContDiffAt ℝ ∞ J p) (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p)
    (hdet : (frame J p).det ≠ 0) (hv : ContDiffAt ℝ ∞ (scalarV J h) p) :
    ContDiffAt ℝ ∞ (linearInverse J h) p := by
  apply contDiffAt_pi.mpr
  intro i
  exact ContDiffAt.sum (s := Finset.univ) fun j _ =>
    (inv_smoothAt (frame_smoothAt hJ) hdet i j).mul
      (contDiffAt_pi.mp (frameData_smoothAt hJ hh hdet hv) j)

theorem linearInverse_smooth (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    ContDiff ℝ ∞ (linearInverse J h) :=
  contDiff_iff_contDiffAt.mpr fun p => linearInverse_smoothAt hJ.contDiffAt
    (fun i => (hh i).contDiffAt) (hdet p) (scalarV_smooth hJ hh hdet hd).contDiffAt

end Smoothness

section Verification

variable {J : Surface} {h : Tensor} {p : Plane}

theorem linearInverse_pairings (hdet : (frame J p).det ≠ 0) (h : Tensor) :
    frame J p *ᵥ linearInverse J h p = frameData J h p := by
  unfold linearInverse
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

theorem linearInverse_mixed (J : Surface) (h : Tensor) (p : Plane) :
    du (da J) p ⬝ᵥ linearInverse J h p =
      coefficient J 0 p * scalarV J h p +
      coefficient J 1 p * (scalarWeight J p * scalarV J h p) +
      coefficient J 2 p * (du (scalarV J h) p - h 0 p / 2) +
      coefficient J 3 p * (da (scalarWeight J * scalarV J h) p - h 2 p / 2) := by
  unfold linearInverse
  rw [Matrix.dotProduct_mulVec, dotProduct, Fin.sum_univ_four]
  rfl

private theorem compatibility_algebra
    (α β γ δ w wu wa v vu va a b c : ℝ) (hw : w = 2*γ)
    (hd : 1 - 4*γ*δ ≠ 0)
    (he : va + (wu - 2 * (α + β*w + δ*wa)) / (1 - 4*γ*δ) * v =
      (b - γ*a - δ*c) / (1 - 4*γ*δ)) :
    2 * (α*v + β*(w*v) + γ*(vu-a/2) + δ*(w*va + v*wa - c/2)) =
      va + (w*vu + v*wu) - b := by
  rw [div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ hd, div_left_inj' hd] at he
  subst w
  linear_combination -he

theorem linearInverse_compatibility (hJ : ContDiffAt ℝ ∞ J p)
    (hdet : (frame J p).det ≠ 0) (hd : denominator J p ≠ 0)
    (hv : DifferentiableAt ℝ (scalarV J h) p)
    (he : da (scalarV J h) p + scalarQ J p * scalarV J h p = scalarF J h p) :
    2 * (du (da J) p ⬝ᵥ linearInverse J h p) =
      da (scalarV J h) p + du (scalarWeight J * scalarV J h) p - h 1 p := by
  have hw := (scalarWeight_smoothAt hJ hdet).differentiableAt (by simp)
  rw [linearInverse_mixed]
  simp only [du, da, fderiv_mul hw hv, add_apply,
    smul_apply, smul_eq_mul]
  exact compatibility_algebra (coefficient J 0 p) (coefficient J 1 p) (coefficient J 2 p)
    (coefficient J 3 p) (scalarWeight J p) (du (scalarWeight J) p) (da (scalarWeight J) p)
    (scalarV J h p) (du (scalarV J h) p) (da (scalarV J h) p)
    (h 0 p) (h 1 p) (h 2 p) rfl hd he

theorem metricVariation_linearInverse_at (hJ : ContDiffAt ℝ ∞ J p)
    (hh : ∀ i, ContDiffAt ℝ ∞ (h i) p) (hdet : (frame J p).det ≠ 0)
    (hd : denominator J p ≠ 0) (hv : ContDiffAt ℝ ∞ (scalarV J h) p)
    (he : da (scalarV J h) p + scalarQ J p * scalarV J h p = scalarF J h p) (i : Fin 3) :
    metricVariation J (linearInverse J h) i p = h i p := by
  let V := linearInverse J h
  let v := scalarV J h
  let w := scalarWeight J
  have hu := (du_smoothAt hJ).differentiableAt (by simp)
  have ha := (da_smoothAt hJ).differentiableAt (by simp)
  have hV : DifferentiableAt ℝ V p :=
    (linearInverse_smoothAt hJ hh hdet hv).differentiableAt (by simp)
  have hnear : ∀ᶠ x in nhds p, (frame J x).det ≠ 0 :=
    (det_smoothAt (frame_smoothAt hJ)).continuousAt.eventually_ne hdet
  have h0 : (fun x => du J x ⬝ᵥ V x) =ᶠ[nhds p] v := by
    filter_upwards [hnear] with x hx
    exact congrFun (linearInverse_pairings hx h) 0
  have h1 : (fun x => da J x ⬝ᵥ V x) =ᶠ[nhds p] w * v := by
    filter_upwards [hnear] with x hx
    exact congrFun (linearInverse_pairings hx h) 1
  have huu : du (du J) p ⬝ᵥ V p = du v p - h 0 p / 2 :=
    congrFun (linearInverse_pairings hdet h) 2
  have haa : da (da J) p ⬝ᵥ V p = da (w * v) p - h 2 p / 2 :=
    congrFun (linearInverse_pairings hdet h) 3
  have hua : 2 * (du (da J) p ⬝ᵥ V p) = da v p + du (w * v) p - h 1 p :=
    linearInverse_compatibility hJ hdet hd (hv.differentiableAt (by simp)) he
  have h00 : du v p = du J p ⬝ᵥ du V p + du (du J) p ⬝ᵥ V p := by
    unfold du
    rw [← h0.fderiv_eq]
    exact fderiv_dot hu hV _
  have h01 : da v p = du J p ⬝ᵥ da V p + da (du J) p ⬝ᵥ V p := by
    unfold da
    rw [← h0.fderiv_eq]
    exact fderiv_dot hu hV _
  have h10 : du (w * v) p = da J p ⬝ᵥ du V p + du (da J) p ⬝ᵥ V p := by
    unfold du
    rw [← h1.fderiv_eq]
    exact fderiv_dot ha hV _
  have h11 : da (w * v) p = da J p ⬝ᵥ da V p + da (da J) p ⬝ᵥ V p := by
    unfold da
    rw [← h1.fderiv_eq]
    exact fderiv_dot ha hV _
  rw [da_du hJ] at h01
  fin_cases i
  · change 2 * (du J p ⬝ᵥ du V p) = h 0 p
    linarith only [h00, huu]
  · change du J p ⬝ᵥ da V p + da J p ⬝ᵥ du V p = h 1 p
    linarith only [h01, h10, hua]
  · change 2 * (da J p ⬝ᵥ da V p) = h 2 p
    linarith only [h11, haa]

theorem metricVariation_linearInverse (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0) :
    metricVariation J (linearInverse J h) = h := by
  funext i p
  exact metricVariation_linearInverse_at hJ.contDiffAt (fun j => (hh j).contDiffAt)
    (hdet p) (hd p) (scalarV_smooth hJ hh hdet hd).contDiffAt
    (angularSolve_eq (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd) p) i

end Verification

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Transition
section
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

def endMap (B d : ℝ) (k : ℕ) (p : Plane) : Vec :=
  ![circle d k p.1 p.2 0, circle d k p.1 p.2 1, 0,
    axial (B*d^2 + (radius d k)^2) p.1]

def Transition (B d b c : ℝ) : Prop :=
  ∃ (F : Surface) (v w : Vec),
    (∀ p, p.1 ∈ Icc b c → ContDiffAt ℝ ∞ F p) ∧
    (∀ p, p.1 ∈ Icc b c → ∀ x y,
      fderiv ℝ F p x ⬝ᵥ fderiv ℝ F p y =
        (1 - B*d^2*Real.exp (2*p.1))*x.1*y.1 + Real.exp (2*p.1)*x.2*y.2) ∧
    (∀ t, Function.Periodic (fun x => F (t,x)) (2*Real.pi*d)) ∧
    (∀ p : Plane, p.1 = b → ∀ᶠ q in 𝓝 p, F q = endMap B d 0 q + v) ∧
    (∀ p : Plane, p.1 = c → ∀ᶠ q in 𝓝 p, F q = endMap B d 1 q + w)

def CanTransition : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ b c : ℝ, b < c → ∀ᶠ d in 𝓝[>] (0:ℝ), Transition B d b c

end HyperbolicSpace.Blocks
end
end

-- HyperbolicSpace.Core
section
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

def speed (B ε : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (1 - (B + ((1:ℝ)/3^k)^2) * ε^2 * Real.exp (2*ε*u))

def circular (ε : ℝ) (k : ℕ) (H Z : ℝ → ℝ) (p : Plane) : Vec :=
  ![(-1:ℝ)^k * (1/3^k) * Real.exp (ε*p.1) * Real.cos (3^k*p.2),
    (1/3^k) * Real.exp (ε*p.1) * Real.sin (3^k*p.2), H p.1, Z p.1]

def CoreEnd (B ε δ u : ℝ) (k : ℕ) (G : Surface) : Prop :=
  ∃ H Z : ℝ → ℝ, ∀ᶠ v in 𝓝 u,
    (∀ θ, G (v,θ) = circular ε k H Z (v,θ)) ∧
    HasDerivAt H ((-1:ℝ)^k * speed B ε k v * (-Real.sin (v/δ))) v ∧
    HasDerivAt Z (speed B ε k v * Real.cos (v/δ)) v

def Core (B ε δ U : ℝ) : Prop :=
  ∃ G : Surface, ContDiff ℝ ∞ G ∧
    (∀ u, Function.Periodic (fun θ => G (u,θ)) (2*Real.pi)) ∧
    (∀ p, p.1 ∈ Icc 0 U → ∀ x y, fderiv ℝ G p x ⬝ᵥ fderiv ℝ G p y =
      (1 - B*ε^2*Real.exp (2*ε*p.1))*x.1*y.1 + Real.exp (2*ε*p.1)*x.2*y.2) ∧
    CoreEnd B ε δ 0 0 G ∧ CoreEnd B ε δ U 1 G

def CanCore : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ δ U : ℝ, 0 < δ ∧ 0 < U ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Core B ε δ U

end HyperbolicSpace.Blocks
end
end

-- HyperbolicSpace.Curves
section
noncomputable section
open scoped ContDiff Real

namespace HyperbolicSpace.Ribbon

def reflect (v : V3) : V3 := ![v 0, -v 1, v 2]

theorem contDiff_gamma : ContDiff ℝ ∞ (fun x : ℝ × ℝ => gamma x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [gamma] <;> fun_prop

theorem contDiff_tangent : ContDiff ℝ ∞ (fun x : ℝ × ℝ => tangent x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [tangent] <;> fun_prop

theorem contDiff_accel : ContDiff ℝ ∞ (fun x : ℝ × ℝ => accel x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [accel] <;> fun_prop

theorem hasDerivAt_gamma (l t : ℝ) : HasDerivAt (gamma l) (tangent l t) t := by
  have h₂ := (hasDerivAt_id' t).const_mul 2
  have h₃ := (hasDerivAt_id' t).const_mul 3
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [gamma, tangent]
  · convert! ((Real.hasDerivAt_cos t).const_mul (Real.cos l ^ 2)).sub
      (h₃.cos.const_mul (Real.sin l ^ 2 / 3)) using 1
    ring
  · convert! ((Real.hasDerivAt_sin t).const_mul (Real.cos l ^ 2)).add
      (h₃.sin.const_mul (Real.sin l ^ 2 / 3)) using 1
    ring
  · convert! h₂.cos.const_mul (Real.cos l * Real.sin l) using 1
    ring

theorem hasDerivAt_tangent (l t : ℝ) : HasDerivAt (tangent l) (accel l t) t := by
  have h₂ := (hasDerivAt_id' t).const_mul 2
  have h₃ := (hasDerivAt_id' t).const_mul 3
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [tangent, accel, -neg_mul]
  · convert! ((Real.hasDerivAt_sin t).const_mul (-(Real.cos l ^ 2))).add
      (h₃.sin.const_mul (Real.sin l ^ 2)) using 1
    ring
  · convert! ((Real.hasDerivAt_cos t).const_mul (Real.cos l ^ 2)).add
      (h₃.cos.const_mul (Real.sin l ^ 2)) using 1
    ring
  · convert! h₂.sin.const_mul (-2 * Real.cos l * Real.sin l) using 1
    ring

theorem deriv_gamma (l t : ℝ) : deriv (gamma l) t = tangent l t :=
  (hasDerivAt_gamma l t).deriv

theorem deriv_tangent (l t : ℝ) : deriv (tangent l) t = accel l t :=
  (hasDerivAt_tangent l t).deriv

theorem unit_speed (l t : ℝ) : tangent l t ⬝ᵥ tangent l t = 1 := by
  calc
    _ = Real.cos l ^ 4 + Real.sin l ^ 4 +
        2 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (4 * t) +
        4 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.sin (2 * t) ^ 2 := by
      rw [show 4 * t = t + 3 * t by ring, Real.cos_add]
      simp [dotProduct, Fin.sum_univ_three, tangent]
      linear_combination Real.cos l ^ 4 * Real.sin_sq_add_cos_sq t +
        Real.sin l ^ 4 * Real.sin_sq_add_cos_sq (3 * t)
    _ = (Real.cos l ^ 2 + Real.sin l ^ 2) ^ 2 := by
      rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
      linear_combination 4 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.sin_sq_add_cos_sq (2 * t)
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, one_pow]

theorem accel_sq_expansion (l t : ℝ) :
    accel l t ⬝ᵥ accel l t =
      Real.cos l ^ 4 + 9 * Real.sin l ^ 4 -
        6 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (4 * t) +
        16 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (2 * t) ^ 2 := by
  rw [show 4 * t = t + 3 * t by ring, Real.cos_add]
  simp [dotProduct, Fin.sum_univ_three, accel]
  linear_combination Real.cos l ^ 4 * Real.cos_sq_add_sin_sq t +
    9 * Real.sin l ^ 4 * Real.cos_sq_add_sin_sq (3 * t)

theorem accel_sq (l t : ℝ) :
    accel l t ⬝ᵥ accel l t =
      1 + 8 * Real.sin l ^ 4 + 4 * Real.cos l ^ 2 * Real.sin l ^ 2 +
        4 * Real.cos l ^ 2 * Real.sin l ^ 2 * Real.cos (2 * t) ^ 2 := by
  rw [accel_sq_expansion, show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul]
  linear_combination (Real.cos l ^ 2 + Real.sin l ^ 2 + 1) * Real.cos_sq_add_sin_sq l

theorem one_le_accel_sq (l t : ℝ) : 1 ≤ accel l t ⬝ᵥ accel l t := by
  rw [accel_sq]
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
    (by positivity)

theorem one_le_curvature (l t : ℝ) : 1 ≤ curvature l t :=
  Real.one_le_sqrt.mpr (one_le_accel_sq l t)

theorem curvature_pos (l t : ℝ) : 0 < curvature l t :=
  zero_lt_one.trans_le (one_le_curvature l t)

theorem curvature_sq (l t : ℝ) : curvature l t ^ 2 = accel l t ⬝ᵥ accel l t :=
  Real.sq_sqrt (zero_le_one.trans (one_le_accel_sq l t))

theorem contDiff_curvature : ContDiff ℝ ∞ (fun x : ℝ × ℝ => curvature x.1 x.2) := by
  apply ContDiff.sqrt
  · simp only [accel_sq]
    fun_prop
  · exact fun x => (zero_lt_one.trans_le (one_le_accel_sq x.1 x.2)).ne'

theorem tangent_dot_accel (l t : ℝ) : tangent l t ⬝ᵥ accel l t = 0 := by
  have hd := hasDerivAt_pi.mp (hasDerivAt_tangent l t)
  have hs : HasDerivAt (fun x => tangent l x ⬝ᵥ tangent l x)
      (accel l t ⬝ᵥ tangent l t + tangent l t ⬝ᵥ accel l t) t := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hd i).mul (hd i)
  simp only [unit_speed, dotProduct_comm (accel l t)] at hs
  have he := hs.unique (hasDerivAt_const t (1 : ℝ))
  linarith

theorem gamma_periodic (l : ℝ) : Function.Periodic (gamma l) (2 * π) := by
  intro t
  have hc₂ : Real.cos (2 * t + 2 * (2 * π)) = Real.cos (2 * t) := by
    simpa using Real.cos_add_nat_mul_two_pi (2 * t) 2
  have hc₃ : Real.cos (3 * t + 3 * (2 * π)) = Real.cos (3 * t) := by
    simpa using Real.cos_add_nat_mul_two_pi (3 * t) 3
  have hs₃ : Real.sin (3 * t + 3 * (2 * π)) = Real.sin (3 * t) := by
    simpa using Real.sin_add_nat_mul_two_pi (3 * t) 3
  simp only [gamma, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi, hc₂, hc₃, hs₃]

theorem tangent_periodic (l : ℝ) : Function.Periodic (tangent l) (2 * π) := by
  intro t
  rw [← deriv_gamma, ← deriv_gamma, ← deriv_comp_add_const, funext (gamma_periodic l)]

theorem accel_periodic (l : ℝ) : Function.Periodic (accel l) (2 * π) := by
  intro t
  rw [← deriv_tangent, ← deriv_tangent, ← deriv_comp_add_const, funext (tangent_periodic l)]

theorem curvature_periodic (l : ℝ) : Function.Periodic (curvature l) (2 * π) := by
  intro t
  rw [curvature, accel_periodic l t, curvature]

theorem integral_tangent (l a : ℝ) : ∫ t in a..a + 2 * π, tangent l t = 0 := by
  have hc : Continuous (tangent l) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tangent l t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_gamma l t) (hc.intervalIntegrable _ _), gamma_periodic l a, sub_self]

theorem gamma_neg (l t : ℝ) : gamma l (-t) = reflect (gamma l t) := by
  ext i
  fin_cases i <;> simp [gamma, reflect, add_comm]

theorem tangent_neg (l t : ℝ) : tangent l (-t) = -reflect (tangent l t) := by
  ext i
  fin_cases i <;> simp [tangent, reflect, add_comm]

theorem accel_neg (l t : ℝ) : accel l (-t) = reflect (accel l t) := by
  ext i
  fin_cases i <;> simp [accel, reflect, add_comm]

theorem curvature_neg (l t : ℝ) : curvature l (-t) = curvature l t := by
  simp [curvature, accel_sq]

theorem gamma_zero (t : ℝ) : gamma 0 t = ![Real.cos t, Real.sin t, 0] := by
  simp [gamma]

theorem gamma_pi_div_two (t : ℝ) :
    gamma (π / 2) t = ![-Real.cos (3 * t) / 3, Real.sin (3 * t) / 3, 0] := by
  ext i
  fin_cases i <;> simp [gamma] <;> ring

theorem tangent_zero (t : ℝ) : tangent 0 t = ![-Real.sin t, Real.cos t, 0] := by
  simp [tangent]

theorem tangent_pi_div_two (t : ℝ) :
    tangent (π / 2) t = ![Real.sin (3 * t), Real.cos (3 * t), 0] := by
  simp [tangent]

theorem accel_zero (t : ℝ) : accel 0 t = ![-Real.cos t, -Real.sin t, 0] := by
  simp [accel]

theorem accel_pi_div_two (t : ℝ) :
    accel (π / 2) t = ![3 * Real.cos (3 * t), -3 * Real.sin (3 * t), 0] := by
  simp [accel]

theorem curvature_zero (t : ℝ) : curvature 0 t = 1 := by
  simp [curvature, accel_sq]

theorem curvature_pi_div_two (t : ℝ) : curvature (π / 2) t = 3 := by
  norm_num [curvature, accel_sq]

theorem tangent_rotating (l t : ℝ) :
    tangent l t =
      ![-Real.cos (2 * l) * Real.sin (2 * t) * Real.cos t + Real.cos (2 * t) * Real.sin t,
        Real.cos (2 * l) * Real.sin (2 * t) * Real.sin t + Real.cos (2 * t) * Real.cos t,
        -Real.sin (2 * l) * Real.sin (2 * t)] := by
  have hs : Real.sin t = Real.sin (2 * t) * Real.cos t - Real.cos (2 * t) * Real.sin t := by
    rw [← Real.sin_sub, show 2 * t - t = t by ring]
  have hc : Real.cos t = Real.cos (2 * t) * Real.cos t + Real.sin (2 * t) * Real.sin t := by
    rw [← Real.cos_sub, show 2 * t - t = t by ring]
  ext i
  fin_cases i <;> simp [tangent, show 3 * t = 2 * t + t by ring, Real.sin_add, Real.cos_add,
    Real.sin_two_mul l, Real.cos_two_mul' l]
  · linear_combination -(Real.cos l ^ 2) * hs +
      Real.cos (2 * t) * Real.sin t * Real.cos_sq_add_sin_sq l
  · linear_combination Real.cos l ^ 2 * hc +
      Real.cos (2 * t) * Real.cos t * Real.cos_sq_add_sin_sq l
  · left
    ring

end HyperbolicSpace.Ribbon
end
end

-- HyperbolicSpace.Frenet
section
noncomputable section
open scoped ContDiff Real Matrix

namespace HyperbolicSpace.Ribbon

theorem tangent_dot_binormal (l t : ℝ) : tangent l t ⬝ᵥ binormal l t = 0 := by
  simp [binormal, dotProduct_smul]

theorem accel_dot_binormal (l t : ℝ) : accel l t ⬝ᵥ binormal l t = 0 := by
  simp [binormal, dotProduct_smul]

theorem unit_binormal (l t : ℝ) : binormal l t ⬝ᵥ binormal l t = 1 := by
  rw [binormal, smul_dotProduct, dotProduct_smul, cross_dot_cross, tangent_dot_accel,
    unit_speed, ← curvature_sq, zero_mul, sub_zero, one_mul, smul_eq_mul, smul_eq_mul]
  have hc := curvature_pos l t
  field_simp

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_angle_deriv {f : ℝ → ℝ → E}
    (hf : ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2)) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => deriv (f x.1) x.2) := by
  have he : (fun x : ℝ × ℝ => deriv (f x.1) x.2) =
      fun x => fderiv ℝ (fun y : ℝ × ℝ => f y.1 y.2) x (0, 1) := by
    funext x
    exact ((hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv
  rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_slice {f : ℝ → ℝ → E}
    (hf : ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2)) (l : ℝ) :
    ContDiff ℝ ∞ (f l) :=
  hf.comp (contDiff_const (c := l) |>.prodMk contDiff_id)

theorem smooth_dot {f g : E → V3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x ⬝ᵥ g x) := by
  unfold dotProduct
  exact ContDiff.sum fun i _ => (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg i)

theorem smooth_cross {f g : E → V3}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x ⨯₃ g x) := by
  have hp (i j : Fin 3) := (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg j)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (hp 1 2).sub (hp 2 1)
  · exact (hp 2 0).sub (hp 0 2)
  · exact (hp 0 1).sub (hp 1 0)

end Smooth

theorem contDiff_binormal : ContDiff ℝ ∞ (fun x : ℝ × ℝ => binormal x.1 x.2) :=
  (contDiff_curvature.inv fun x => (curvature_pos x.1 x.2).ne').smul
    (smooth_cross contDiff_tangent contDiff_accel)

theorem contDiff_pitch : ContDiff ℝ ∞ (fun x : ℝ × ℝ => pitch x.1 x.2) :=
  (smooth_dot (smooth_angle_deriv (f := binormal) contDiff_binormal) contDiff_accel).neg.div
    (smooth_dot contDiff_accel contDiff_accel)
    (fun x => (zero_lt_one.trans_le (one_le_accel_sq x.1 x.2)).ne')

theorem contDiff_ruling : ContDiff ℝ ∞ (fun x : ℝ × ℝ => ruling x.1 x.2) :=
  contDiff_binormal.add (contDiff_pitch.smul contDiff_tangent)

theorem hasDerivAt_pitch (l t : ℝ) : HasDerivAt (pitch l) (deriv (pitch l) t) t :=
  ((smooth_slice (f := pitch) contDiff_pitch l).differentiable (by simp) t).hasDerivAt

private theorem binormal_derivative (l t : ℝ) :
    HasDerivAt (binormal l) (deriv (binormal l) t) t :=
  ((smooth_slice (f := binormal) contDiff_binormal l).differentiable (by simp) t).hasDerivAt

theorem hasDerivAt_dot {x : ℝ} {f g : ℝ → V3} {u v : V3}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (u ⬝ᵥ g x + f x ⬝ᵥ v) x := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

theorem deriv_binormal_dot_self (l t : ℝ) :
    deriv (binormal l) t ⬝ᵥ binormal l t = 0 := by
  have hd := hasDerivAt_dot (binormal_derivative l t) (binormal_derivative l t)
  simp only [unit_binormal, dotProduct_comm (binormal l t)] at hd
  have he := hd.unique (hasDerivAt_const t (1 : ℝ))
  linarith

theorem tangent_dot_deriv_binormal (l t : ℝ) :
    tangent l t ⬝ᵥ deriv (binormal l) t = 0 := by
  have hd := hasDerivAt_dot (hasDerivAt_tangent l t) (binormal_derivative l t)
  simp only [tangent_dot_binormal, accel_dot_binormal, zero_add] at hd
  exact hd.unique (hasDerivAt_const t (0 : ℝ))

private theorem project_accel (T A X : V3) (hT : T ⬝ᵥ T = 1)
    (hA : T ⬝ᵥ A = 0) (hX : T ⬝ᵥ X = 0) (hC : X ⬝ᵥ T ⨯₃ A = 0) :
    (A ⬝ᵥ A) • X = (X ⬝ᵥ A) • A := by
  have he := cross_cross_eq_smul_sub_smul X (T ⨯₃ A) (T ⨯₃ A)
  rw [cross_cross_eq_smul_sub_smul' X T A, hX, zero_smul, sub_zero, map_smul,
    LinearMap.smul_apply, cross_cross_eq_smul_sub_smul' T T A, hA, hT, zero_smul,
    one_smul, zero_sub, smul_neg, hC, zero_smul, zero_sub, cross_dot_cross, hT,
    hA, zero_mul, sub_zero, one_mul, neg_inj] at he
  exact he.symm

theorem deriv_binormal (l t : ℝ) :
    deriv (binormal l) t = (-pitch l t) • accel l t := by
  have hc := deriv_binormal_dot_self l t
  rw [binormal, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hc
  have hx := hc.resolve_left (inv_ne_zero (curvature_pos l t).ne')
  have ha := (zero_lt_one.trans_le (one_le_accel_sq l t)).ne'
  apply (smul_right_inj ha).mp
  rw [project_accel _ _ _ (unit_speed l t) (tangent_dot_accel l t)
      (tangent_dot_deriv_binormal l t) hx, pitch, smul_smul, neg_div, neg_neg,
      mul_div_cancel₀ _ ha]

theorem hasDerivAt_binormal (l t : ℝ) :
    HasDerivAt (binormal l) ((-pitch l t) • accel l t) t :=
  deriv_binormal l t ▸ binormal_derivative l t

theorem hasDerivAt_ruling (l t : ℝ) :
    HasDerivAt (ruling l) (deriv (pitch l) t • tangent l t) t := by
  have h := (hasDerivAt_binormal l t).add ((hasDerivAt_pitch l t).smul (hasDerivAt_tangent l t))
  rw [neg_smul, ← add_assoc, neg_add_cancel, zero_add] at h
  exact h

theorem deriv_ruling (l t : ℝ) :
    deriv (ruling l) t = deriv (pitch l) t • tangent l t := (hasDerivAt_ruling l t).deriv

section Symmetry

theorem binormal_periodic (l : ℝ) : Function.Periodic (binormal l) (2 * π) := by
  intro t
  simp only [binormal, curvature_periodic l t, tangent_periodic l t, accel_periodic l t]

theorem pitch_periodic (l : ℝ) : Function.Periodic (pitch l) (2 * π) := by
  intro t
  unfold pitch
  rw [← deriv_comp_add_const, funext (binormal_periodic l), accel_periodic l t]

theorem deriv_pitch_periodic (l : ℝ) : Function.Periodic (deriv (pitch l)) (2 * π) := by
  intro t
  rw [← deriv_comp_add_const, funext (pitch_periodic l)]

theorem ruling_periodic (l : ℝ) : Function.Periodic (ruling l) (2 * π) := by
  intro t
  simp only [ruling, binormal_periodic l t, pitch_periodic l t, tangent_periodic l t]

theorem reflect_add (v w : V3) : reflect (v + w) = reflect v + reflect w := by
  ext i
  fin_cases i <;> simp [reflect, add_comm]

theorem reflect_smul (a : ℝ) (v : V3) : reflect (a • v) = a • reflect v := by
  ext i
  fin_cases i <;> simp [reflect]

theorem reflect_dot (v w : V3) : reflect v ⬝ᵥ reflect w = v ⬝ᵥ w := by
  simp [reflect, dotProduct, Fin.sum_univ_three]

theorem reflect_cross (v w : V3) : (-reflect v) ⨯₃ reflect w = reflect (v ⨯₃ w) := by
  ext i
  fin_cases i <;> simp [reflect, cross_apply]
  ring

theorem binormal_neg (l t : ℝ) : binormal l (-t) = reflect (binormal l t) := by
  rw [binormal, tangent_neg, accel_neg, curvature_neg, reflect_cross, binormal, reflect_smul]

theorem deriv_binormal_neg (l t : ℝ) :
    deriv (binormal l) (-t) = -reflect (deriv (binormal l) t) := by
  have hd := hasDerivAt_pi.mp (binormal_derivative l t)
  have he : HasDerivAt (fun x => binormal l (-x)) (reflect (deriv (binormal l) t)) t := by
    simp_rw [binormal_neg]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hd 0
    · exact (hd 1).neg
    · exact hd 2
  rw [← he.deriv, deriv_comp_neg, neg_neg]

theorem pitch_neg (l t : ℝ) : pitch l (-t) = -pitch l t := by
  unfold pitch
  rw [deriv_binormal_neg, accel_neg, neg_dotProduct, reflect_dot, reflect_dot, neg_div]

theorem ruling_neg (l t : ℝ) : ruling l (-t) = reflect (ruling l t) := by
  simp only [ruling, binormal_neg, pitch_neg, tangent_neg, reflect_add, reflect_smul,
    neg_smul, smul_neg, neg_neg]

end Symmetry

section Endpoints

theorem binormal_zero (t : ℝ) : binormal 0 t = ![0, 0, 1] := by
  rw [binormal, curvature_zero, tangent_zero, accel_zero, cross_apply]
  ext i
  fin_cases i <;> simp
  linear_combination Real.sin_sq_add_cos_sq t

theorem binormal_pi_div_two (t : ℝ) : binormal (π / 2) t = ![0, 0, -1] := by
  rw [binormal, curvature_pi_div_two, tangent_pi_div_two, accel_pi_div_two, cross_apply]
  ext i
  fin_cases i <;> simp
  linear_combination -Real.sin_sq_add_cos_sq (3 * t)

theorem pitch_zero (t : ℝ) : pitch 0 t = 0 := by
  simp [pitch, show binormal 0 = fun _ => ![0, 0, 1] from funext binormal_zero]

theorem pitch_pi_div_two (t : ℝ) : pitch (π / 2) t = 0 := by
  simp [pitch, show binormal (π / 2) = fun _ => ![0, 0, -1] from funext binormal_pi_div_two]

theorem ruling_zero (t : ℝ) : ruling 0 t = ![0, 0, 1] := by
  simp [ruling, pitch_zero, binormal_zero]

theorem ruling_pi_div_two (t : ℝ) : ruling (π / 2) t = ![0, 0, -1] := by
  simp [ruling, pitch_pi_div_two, binormal_pi_div_two]

end Endpoints

theorem deriv_pitch_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ t : ℝ, |deriv (pitch l) t| ≤ M := by
  have hc := (smooth_angle_deriv (f := pitch) contDiff_pitch).continuous
  have hK : IsCompact (Set.Icc (0 : ℝ) (π / 2) ×ˢ Set.Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro l hl t
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [zero_add] at hn
  have h := hC (l, t - n • (2 * π)) ⟨hl, Set.Ico_subset_Icc_self hn⟩
  simp only [Real.norm_eq_abs, (deriv_pitch_periodic l).sub_zsmul_eq] at h
  exact h.trans (le_max_right _ _)

theorem exists_uniform_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ t v : ℝ, |v| ≤ δ →
      1 / 2 ≤ 1 + v * deriv (pitch l) t := by
  obtain ⟨M, hM, hb⟩ := deriv_pitch_bound
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  intro l hl t v hv
  have he : |v * deriv (pitch l) t| ≤ 1 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul hv (hb l hl t) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  linarith [(abs_le.mp he).1]

end HyperbolicSpace.Ribbon
end
end

-- HyperbolicSpace.Ribbon
section
noncomputable section
open scoped ContDiff Real Matrix
open HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

theorem join4_dot (x y : V3) (s t : ℝ) :
    join4 x s ⬝ᵥ join4 y t = x ⬝ᵥ y + s * t := by
  simp [dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, join4]

theorem smul_join4 (a : ℝ) (x : V3) (s : ℝ) :
    a • join4 x s = join4 (a • x) (a * s) := by
  ext i
  fin_cases i <;> rfl

theorem hasDerivAt_join4 {f : ℝ → V3} {g : ℝ → ℝ} {x : V3} {s t : ℝ}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g s t) :
    HasDerivAt (fun u => join4 (f u) (g u)) (join4 x s) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_pi.mp hf 0
  · exact hasDerivAt_pi.mp hf 1
  · exact hasDerivAt_pi.mp hf 2
  · exact hg

theorem contDiff_join4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V3} {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => join4 (f x) (g x)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_pi.mp hf 0
  · exact contDiff_pi.mp hf 1
  · exact contDiff_pi.mp hf 2
  · exact hg

section Partial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {p : Plane} {v : E}

theorem du_of_hasDerivAt (hf : ContDiff ℝ ∞ f)
    (hd : HasDerivAt (fun u => f (u, p.2)) v p.1) : du f p = v :=
  ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hd

theorem da_of_hasDerivAt (hf : ContDiff ℝ ∞ f)
    (hd : HasDerivAt (fun t => f (p.1, t)) v p.2) : da f p = v :=
  ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).unique hd

end Partial

section Bending

def h₁ (δ u : ℝ) : ℝ := -Real.sin (u / δ)
def z₁ (δ u : ℝ) : ℝ := Real.cos (u / δ)
def h₂ (δ u : ℝ) : ℝ := -Real.cos (u / δ) / δ
def z₂ (δ u : ℝ) : ℝ := -Real.sin (u / δ) / δ

theorem contDiff_h (δ : ℝ) : ContDiff ℝ ∞ (h δ) := by unfold h; fun_prop
theorem contDiff_z (δ : ℝ) : ContDiff ℝ ∞ (z δ) := by unfold z; fun_prop

variable {δ : ℝ}

theorem hasDerivAt_h (hδ : 0 < δ) (u : ℝ) : HasDerivAt (h δ) (h₁ δ u) u := by
  convert! ((hasDerivAt_id' u).div_const δ).cos.const_mul δ using 1
  unfold h₁
  field_simp

theorem hasDerivAt_z (hδ : 0 < δ) (u : ℝ) : HasDerivAt (z δ) (z₁ δ u) u := by
  convert! ((hasDerivAt_id' u).div_const δ).sin.const_mul δ using 1
  unfold z₁
  field_simp

theorem hasDerivAt_h₁ (δ u : ℝ) : HasDerivAt (h₁ δ) (h₂ δ u) u := by
  convert! ((hasDerivAt_id' u).div_const δ).sin.neg using 1
  simp [h₂, div_eq_mul_inv]

theorem hasDerivAt_z₁ (δ u : ℝ) : HasDerivAt (z₁ δ) (z₂ δ u) u := by
  convert! ((hasDerivAt_id' u).div_const δ).cos using 1
  simp [z₂, div_eq_mul_inv]

theorem radial_speed (δ u : ℝ) : h₁ δ u ^ 2 + z₁ δ u ^ 2 = 1 := by
  simp [h₁, z₁, Real.sin_sq_add_cos_sq]

theorem radial_curvature (δ u : ℝ) :
    z₁ δ u * h₂ δ u - h₁ δ u * z₂ δ u = -(1 / δ) := by
  unfold z₁ h₁ z₂ h₂
  simp only [div_eq_mul_inv]
  linear_combination -δ⁻¹ * Real.cos_sq_add_sin_sq (u * δ⁻¹)

theorem h_bound (hδ : 0 < δ) (u : ℝ) : |h δ u| ≤ δ := by
  rw [h, abs_mul, abs_of_pos hδ]
  exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one _)

end Bending

def jac (δ l : ℝ) (p : Plane) : ℝ := 1 + h δ p.1 * deriv (pitch l) p.2

theorem exists_uniform_jac :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p : Plane, 1 / 2 ≤ jac δ l p := by
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_radius
  exact ⟨δ, hδ, fun l hl p => hbound l hl p.2 (h δ p.1) (h_bound hδ p.1)⟩

theorem contDiff_theta (δ l : ℝ) : ContDiff ℝ ∞ (theta δ l) :=
  contDiff_snd.add (((contDiff_h δ).comp contDiff_fst).mul
    ((smooth_slice (f := pitch) contDiff_pitch l).comp contDiff_snd))

theorem contDiff_reference (δ l : ℝ) : ContDiff ℝ ∞ (reference δ l) :=
  contDiff_join4
    (((smooth_slice (f := gamma) contDiff_gamma l).comp contDiff_snd).add
      (((contDiff_h δ).comp contDiff_fst).smul
        ((smooth_slice (f := ruling) contDiff_ruling l).comp contDiff_snd)))
    ((contDiff_z δ).comp contDiff_fst)

section Derivatives
variable {δ : ℝ}

theorem du_theta (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (theta δ l) p = h₁ δ p.1 * pitch l p.2 :=
  du_of_hasDerivAt (contDiff_theta δ l)
    (((hasDerivAt_h hδ p.1).mul_const (pitch l p.2)).const_add p.2)

theorem da_theta (δ l : ℝ) (p : Plane) : da (theta δ l) p = jac δ l p :=
  da_of_hasDerivAt (contDiff_theta δ l)
    ((hasDerivAt_id' p.2).add ((hasDerivAt_pitch l p.2).const_mul (h δ p.1)))

theorem du_reference (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (reference δ l) p = join4 (h₁ δ p.1 • ruling l p.2) (z₁ δ p.1) :=
  du_of_hasDerivAt (contDiff_reference δ l)
    (hasDerivAt_join4
      (((hasDerivAt_h hδ p.1).smul_const (ruling l p.2)).const_add (gamma l p.2))
      (hasDerivAt_z hδ p.1))

theorem da_reference (δ l : ℝ) (p : Plane) :
    da (reference δ l) p = join4 (jac δ l p • tangent l p.2) 0 := by
  refine da_of_hasDerivAt (contDiff_reference δ l) ?_
  rw [jac, add_smul, one_smul, mul_smul]
  exact hasDerivAt_join4
    ((hasDerivAt_gamma l p.2).add ((hasDerivAt_ruling l p.2).const_smul (h δ p.1)))
    (hasDerivAt_const p.2 (z δ p.1))

theorem du_du_reference (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (du (reference δ l)) p = join4 (h₂ δ p.1 • ruling l p.2) (z₂ δ p.1) := by
  refine du_of_hasDerivAt (du_smooth (contDiff_reference δ l)) ?_
  simp only [du_reference hδ]
  exact hasDerivAt_join4 ((hasDerivAt_h₁ δ p.1).smul_const (ruling l p.2))
    (hasDerivAt_z₁ δ p.1)

theorem du_da_reference (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (da (reference δ l)) p =
      join4 ((h₁ δ p.1 * deriv (pitch l) p.2) • tangent l p.2) 0 := by
  refine du_of_hasDerivAt (da_smooth (contDiff_reference δ l)) ?_
  simp only [da_reference, jac]
  exact hasDerivAt_join4
    ((((hasDerivAt_h hδ p.1).mul_const (deriv (pitch l) p.2)).const_add 1).smul_const
      (tangent l p.2)) (hasDerivAt_const p.1 (0 : ℝ))

theorem da_da_reference (δ l : ℝ) (p : Plane) :
    da (da (reference δ l)) p =
      join4 (jac δ l p • accel l p.2 +
        (h δ p.1 * deriv (deriv (pitch l)) p.2) • tangent l p.2) 0 := by
  refine da_of_hasDerivAt (da_smooth (contDiff_reference δ l)) ?_
  have hd := ((smooth_slice (f := fun a => deriv (pitch a))
    (smooth_angle_deriv (f := pitch) contDiff_pitch) l).differentiable (by simp) p.2).hasDerivAt
  simp only [da_reference, jac]
  exact hasDerivAt_join4
    (((hd.const_mul (h δ p.1)).const_add 1).smul (hasDerivAt_tangent l p.2))
    (hasDerivAt_const p.2 (0 : ℝ))

end Derivatives

section Metric

theorem ruling_dot_tangent (l t : ℝ) : ruling l t ⬝ᵥ tangent l t = pitch l t := by
  rw [ruling, add_dotProduct, dotProduct_comm (binormal l t), tangent_dot_binormal,
    smul_dotProduct, unit_speed, smul_eq_mul, mul_one, zero_add]

theorem ruling_dot_binormal (l t : ℝ) : ruling l t ⬝ᵥ binormal l t = 1 := by
  simp [ruling, add_dotProduct, smul_dotProduct, unit_binormal, tangent_dot_binormal]

theorem ruling_sq (l t : ℝ) : ruling l t ⬝ᵥ ruling l t = 1 + pitch l t ^ 2 := by
  conv_lhs => rhs; rw [ruling]
  rw [dotProduct_add, dotProduct_smul, ruling_dot_tangent, ruling_dot_binormal, smul_eq_mul, sq]

variable {δ : ℝ}

theorem metric_uu (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (reference δ l) p ⬝ᵥ du (reference δ l) p = 1 + du (theta δ l) p ^ 2 := by
  rw [du_reference hδ, join4_dot, smul_dotProduct, dotProduct_smul, ruling_sq, du_theta hδ,
    smul_eq_mul, smul_eq_mul]
  linear_combination radial_speed δ p.1

theorem metric_ua (hδ : 0 < δ) (l : ℝ) (p : Plane) :
    du (reference δ l) p ⬝ᵥ da (reference δ l) p =
      du (theta δ l) p * da (theta δ l) p := by
  rw [du_reference hδ, da_reference, join4_dot, smul_dotProduct, dotProduct_smul,
    ruling_dot_tangent, du_theta hδ, da_theta, smul_eq_mul, smul_eq_mul]
  ring

theorem metric_aa (δ l : ℝ) (p : Plane) :
    da (reference δ l) p ⬝ᵥ da (reference δ l) p = da (theta δ l) p ^ 2 := by
  rw [da_reference, join4_dot, smul_dotProduct, dotProduct_smul, unit_speed,
    da_theta, smul_eq_mul, smul_eq_mul]
  ring

theorem fderiv_decompose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p v : Plane) :
    fderiv ℝ f p v = v.1 • du f p + v.2 • da f p := by
  unfold du da
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem reference_metric (hδ : 0 < δ) (l : ℝ) (p v w : Plane) :
    fderiv ℝ (reference δ l) p v ⬝ᵥ fderiv ℝ (reference δ l) p w =
      v.1 * w.1 + fderiv ℝ (theta δ l) p v * fderiv ℝ (theta δ l) p w := by
  simp only [fderiv_decompose, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, metric_uu hδ, metric_ua hδ, metric_aa,
    dotProduct_comm (da (reference δ l) p) (du (reference δ l) p)]
  ring

end Metric

section Frame

private theorem frame_pair {J : Surface} {p : Plane} {x : Vec}
    (hx : x ᵥ* frame J p = 0) (v : Vec) :
    x 0 * (du J p ⬝ᵥ v) + x 1 * (da J p ⬝ᵥ v) +
    x 2 * (du (du J) p ⬝ᵥ v) + x 3 * (da (da J) p ⬝ᵥ v) = 0 := by
  have he := Matrix.dotProduct_mulVec x (frame J p) v
  rw [hx, zero_dotProduct, dotProduct, Fin.sum_univ_four] at he
  exact he

private theorem radial_independent {δ u x y : ℝ} (hδ : 0 < δ)
    (hh : x * h₁ δ u + y * h₂ δ u = 0)
    (hz : x * z₁ δ u + y * z₂ δ u = 0) : x = 0 ∧ y = 0 := by
  have hc : z₁ δ u * h₂ δ u - h₁ δ u * z₂ δ u ≠ 0 := by
    rw [radial_curvature]
    exact neg_ne_zero.mpr (one_div_ne_zero hδ.ne')
  constructor
  · apply (mul_eq_zero.mp _).resolve_right hc
    linear_combination h₂ δ u * hz - z₂ δ u * hh
  · apply (mul_eq_zero.mp _).resolve_right hc
    linear_combination z₁ δ u * hh - h₁ δ u * hz

variable {δ l : ℝ} {p : Plane}

theorem frame_reference_ne_zero (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    (frame (reference δ l) p).det ≠ 0 := by
  intro he
  obtain ⟨x, hx, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  have hp := frame_pair hker
  simp only [du_du_reference hδ, da_da_reference, du_reference hδ, da_reference] at hp
  have hB := hp (join4 (binormal l p.2) 0)
  have hZ := hp (join4 0 1)
  simp only [join4_dot, add_dotProduct, smul_dotProduct, smul_eq_mul, ruling_dot_binormal,
    tangent_dot_binormal, accel_dot_binormal, dotProduct_zero, mul_zero, mul_one,
    add_zero, zero_add] at hB hZ
  obtain ⟨h0, h2⟩ := radial_independent hδ hB hZ
  have hA := hp (join4 (accel l p.2) 0)
  simp only [h0, h2, zero_mul, join4_dot, add_dotProduct, smul_dotProduct, smul_eq_mul,
    tangent_dot_accel, mul_zero, add_zero, zero_add] at hA
  have h3 := (mul_eq_zero.mp hA).resolve_right
    (mul_ne_zero hD (zero_lt_one.trans_le (one_le_accel_sq l p.2)).ne')
  have hT := hp (join4 (tangent l p.2) 0)
  simp only [h0, h2, h3, zero_mul, join4_dot, smul_dotProduct, smul_eq_mul,
    unit_speed, mul_one, mul_zero, add_zero, zero_add] at hT
  have h1 := (mul_eq_zero.mp hT).resolve_right hD
  apply hx
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem mixed_tangent (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    du (da (reference δ l)) p =
      (h₁ δ p.1 * deriv (pitch l) p.2 / jac δ l p) • da (reference δ l) p := by
  rw [du_da_reference hδ, da_reference, smul_join4, smul_smul, mul_zero, div_mul_cancel₀ _ hD]

theorem reference_coefficients (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    (fun i => coefficient (reference δ l) i p) =
      Pi.single 1 (h₁ δ p.1 * deriv (pitch l) p.2 / jac δ l p) := by
  let c := h₁ δ p.1 * deriv (pitch l) p.2 / jac δ l p
  let J := reference δ l
  have hm : du (da J) p = Pi.single 1 c ᵥ* frame J p := by
    rw [Matrix.single_vecMul]
    exact mixed_tangent hδ hD
  change du (da J) p ᵥ* (frame J p)⁻¹ = Pi.single 1 c
  rw [hm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (frame_reference_ne_zero hδ hD)), Matrix.vecMul_one]

theorem mixed_diagonal_zero (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    coefficient (reference δ l) 2 p = 0 ∧ coefficient (reference δ l) 3 p = 0 := by
  exact ⟨by simpa using congrFun (reference_coefficients hδ hD) 2,
         by simpa using congrFun (reference_coefficients hδ hD) 3⟩

theorem reference_denominator (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    denominator (reference δ l) p = 1 := by
  rw [denominator, (mixed_diagonal_zero hδ hD).1]
  ring

end Frame

section Family

private theorem smooth_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2)) :
    ContDiff ℝ ∞ (fun x : ℝ × Plane => f x.1 x.2.2) :=
  hf.fun_comp (g := fun x : ℝ × ℝ => f x.1 x.2)
    (f := fun y : ℝ × Plane => (y.1, y.2.2)) (by fun_prop)

theorem contDiff_reference_family (δ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × Plane => reference δ x.1 x.2) := by
  unfold reference
  apply contDiff_join4
  · apply ContDiff.add
    · exact smooth_family (f := gamma) contDiff_gamma
    · have hh : ContDiff ℝ ∞ (fun x : ℝ × Plane => h δ x.2.1) := by
        unfold h
        fun_prop
      exact hh.smul (smooth_family (f := ruling) contDiff_ruling)
  · unfold z
    fun_prop

theorem contDiff_theta_family (δ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × Plane => theta δ x.1 x.2) := by
  unfold theta
  apply ContDiff.add
  · fun_prop
  · apply ContDiff.mul
    · unfold h
      fun_prop
    · exact smooth_family (f := pitch) contDiff_pitch

theorem reflect4_join4 (x : V3) (a : ℝ) :
    reflect4 (join4 x a) = join4 (reflect x) a := rfl

theorem theta_neg (δ l u t : ℝ) : theta δ l (u, -t) = -theta δ l (u, t) := by
  simp [theta, pitch_neg, add_comm]

theorem reference_neg (δ l u t : ℝ) :
    reference δ l (u, -t) = reflect4 (reference δ l (u, t)) := by
  simp only [reference, gamma_neg, ruling_neg, reflect4_join4, reflect_add, reflect_smul]

theorem theta_shift (δ l u t : ℝ) :
    theta δ l (u, t + 2 * π) = theta δ l (u, t) + 2 * π := by
  simp only [theta, pitch_periodic l t]
  ring

theorem reference_periodic (δ l u : ℝ) :
    Function.Periodic (fun t => reference δ l (u, t)) (2 * π) := by
  intro t
  simp only [reference, gamma_periodic l t, ruling_periodic l t]

theorem h_periodic {δ : ℝ} (hδ : 0 < δ) : Function.Periodic (h δ) (2 * π * δ) := by
  intro u
  rw [h, add_div, mul_div_cancel_right₀ _ hδ.ne', Real.cos_add_two_pi, h]

theorem z_periodic {δ : ℝ} (hδ : 0 < δ) : Function.Periodic (z δ) (2 * π * δ) := by
  intro u
  rw [z, add_div, mul_div_cancel_right₀ _ hδ.ne', Real.sin_add_two_pi, z]

theorem theta_radial_periodic {δ : ℝ} (hδ : 0 < δ) (l t : ℝ) :
    Function.Periodic (fun u => theta δ l (u, t)) (2 * π * δ) := by
  intro u
  simp only [theta, h_periodic hδ u]

theorem reference_radial_periodic {δ : ℝ} (hδ : 0 < δ) (l t : ℝ) :
    Function.Periodic (fun u => reference δ l (u, t)) (2 * π * δ) := by
  intro u
  simp only [reference, h_periodic hδ u, z_periodic hδ u]

theorem theta_zero (δ : ℝ) (p : Plane) : theta δ 0 p = p.2 := by simp [theta, pitch_zero]
theorem theta_pi_div_two (δ : ℝ) (p : Plane) : theta δ (π / 2) p = p.2 := by
  simp [theta, pitch_pi_div_two]

theorem reference_zero (δ u t : ℝ) :
    reference δ 0 (u, t) = ![Real.cos t, Real.sin t, h δ u, z δ u] := by
  simp [reference, gamma_zero, ruling_zero, join4]

theorem reference_pi_div_two (δ u t : ℝ) :
    reference δ (π / 2) (u, t) =
      ![-Real.cos (3 * t) / 3, Real.sin (3 * t) / 3, -h δ u, z δ u] := by
  simp [reference, gamma_pi_div_two, ruling_pi_div_two, join4]

end Family

theorem injective_reference {δ l : ℝ} {p : Plane} (hδ : 0 < δ) (hD : jac δ l p ≠ 0) :
    Function.Injective (fderiv ℝ (reference δ l) p) := by
  intro v w hvw
  have he := reference_metric hδ l p (v - w) (v - w)
  rw [map_sub, hvw, sub_self, zero_dotProduct] at he
  have hz : (v - w).1 = 0 := by nlinarith [sq_nonneg (fderiv ℝ (theta δ l) p (v - w))]
  rw [hz, zero_mul, zero_add, eq_comm, mul_self_eq_zero, fderiv_decompose,
    hz, zero_smul, zero_add, smul_eq_mul, da_theta] at he
  exact sub_eq_zero.mp (Prod.ext hz ((mul_eq_zero.mp he).resolve_right hD))

theorem flat_references :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2),
      ContDiff ℝ ∞ (reference δ l) ∧ ∀ p : Plane,
      1 / 2 ≤ jac δ l p ∧
      Function.Injective (fderiv ℝ (reference δ l) p) ∧
      (∀ v w : Plane, fderiv ℝ (reference δ l) p v ⬝ᵥ fderiv ℝ (reference δ l) p w =
        v.1 * w.1 + fderiv ℝ (theta δ l) p v * fderiv ℝ (theta δ l) p w) ∧
      (frame (reference δ l) p).det ≠ 0 ∧
      coefficient (reference δ l) 2 p = 0 ∧ coefficient (reference δ l) 3 p = 0 ∧
      denominator (reference δ l) p = 1 := by
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_jac
  refine ⟨δ, hδ, fun l hl => ⟨contDiff_reference δ l, fun p => ?_⟩⟩
  have hp := hbound l hl p
  have hD : jac δ l p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hp).ne'
  have hm := mixed_diagonal_zero hδ hD
  exact ⟨hp, injective_reference hδ hD, reference_metric hδ l p,
    frame_reference_ne_zero hδ hD, hm.1, hm.2, reference_denominator hδ hD⟩

end HyperbolicSpace.Ribbon
end
end

-- HyperbolicSpace.Words
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

abbrev Scalar := Plane → ℝ
def dir (i : Bool) : Plane := if i then (0,1) else (1,0)
def diff (i : Bool) (f : Scalar) (p : Plane) := fderiv ℝ f p (dir i)

def pd : List Bool → Scalar → Scalar
  | [], f => f
  | i::l, f => pd l (diff i f)

variable {f g : Scalar} {a b : ℝ} {i : Bool} {l : List Bool}

@[simp] theorem pd_nil (f : Scalar) : pd [] f = f := rfl
theorem pd_cons (i : Bool) (l : List Bool) (f : Scalar) : pd (i::l) f = pd l (diff i f) := rfl

theorem diff_smooth (hf : ContDiff ℝ ∞ f) (i : Bool) : ContDiff ℝ ∞ (diff i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem pd_smooth (hf : ContDiff ℝ ∞ f) (l : List Bool) : ContDiff ℝ ∞ (pd l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (diff_smooth hf i)

theorem pd_append (l m : List Bool) (f : Scalar) : pd (l ++ m) f = pd m (pd l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => exact ih (diff i f)

theorem diff_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) :
    diff i (f + g) = diff i f + diff i g := by
  funext p
  unfold diff
  rw [fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

theorem diff_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) :
    diff i (f * g) = diff i f * g + f * diff i g := by
  funext p
  have d := (hf.differentiable (by simp) p).hasFDerivAt.mul
    (hg.differentiable (by simp) p).hasFDerivAt
  simp [diff, d.fderiv, mul_comm, add_comm]

theorem pd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Bool) :
    pd l (f+g) = pd l f + pd l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [pd_cons, diff_add hf hg, ih (diff_smooth hf i) (diff_smooth hg i)]
    rfl

@[simp] theorem pd_zero (l : List Bool) : pd l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hz : diff i 0 = 0 := by ext; simp [diff]
    rw [pd_cons, hz, ih]

theorem pd_const (a : ℝ) (hl : l ≠ []) : pd l (fun _ => a) = 0 := by
  cases l with
  | nil => contradiction
  | cons i l =>
    have hz : diff i (fun _ => a) = 0 := by ext; simp [diff]
    rw [pd_cons, hz, pd_zero]

theorem pd_mul_cons (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) (l : List Bool) :
    pd (i::l) (f*g) = pd l (diff i f * g) + pd l (f * diff i g) := by
  rw [pd_cons, diff_mul hf hg]
  exact pd_add ((diff_smooth hf i).mul hg) (hf.mul (diff_smooth hg i)) l

theorem pd_mul_abs (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Bool)
    (p : Plane) (B : ℝ)
    (h : ∀ u v : List Bool, u.length + v.length = l.length →
      |pd u f p| * |pd v g p| ≤ B) :
    |pd l (f*g) p| ≤ 2^l.length * B := by
  induction l generalizing f g with
  | nil => simpa [abs_mul] using h [] [] rfl
  | cons i l ih =>
    have h₁ := ih (diff_smooth hf i) hg (fun u v huv => h (i::u) v (by simp; omega))
    have h₂ := ih hf (diff_smooth hg i) (fun u v huv => h u (i::v) (by simp; omega))
    rw [pd_mul_cons hf hg, Pi.add_apply, List.length_cons, pow_succ]
    exact (abs_add_le _ _).trans (by linarith)

theorem pd_mul_rest (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List Bool)
    (p : Plane) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v : List Bool, u.length + v.length = l.length → v ≠ [] →
      |pd u f p| * |pd v g p| ≤ B) :
    |pd l (f*g) p - pd l f p * g p| ≤ 2^l.length * B := by
  induction l generalizing f with
  | nil => simpa
  | cons i l ih =>
    have h₁ := ih (diff_smooth hf i) (fun u v huv => h (i::u) v (by simp; omega))
    have h₂ := pd_mul_abs hf (diff_smooth hg i) l p B
      (fun u v huv => h u (i::v) (by simp; omega) (by simp))
    rw [pd_mul_cons hf hg, Pi.add_apply, pd_cons, List.length_cons, pow_succ, add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith)

theorem pd_mul_mixed (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hl : l ≠ [])
    (p : Plane) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v : List Bool, u.length + v.length = l.length → u ≠ [] → v ≠ [] →
      |pd u f p| * |pd v g p| ≤ B) :
    |pd l (f*g) p - pd l f p * g p - pd l g p * f p| ≤ 2^l.length * B := by
  cases l with
  | nil => contradiction
  | cons i l =>
    have h₁ := pd_mul_rest (diff_smooth hf i) hg l p hB
      (fun u v huv => h (i::u) v (by simp; omega) (by simp))
    have h₂ := pd_mul_rest (diff_smooth hg i) hf l p hB
      (fun u v huv hv => by rw [mul_comm]; exact h v (i::u) (by simp; omega) hv (by simp))
    rw [pd_mul_cons hf hg, Pi.add_apply, mul_comm f (diff i g), pd_cons, pd_cons,
      List.length_cons, pow_succ, add_sub_right_comm, add_sub_assoc]
    exact (abs_add_le _ _).trans (by linarith)

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Scale
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

def wt (A : ℝ) (n : ℕ) : ℝ := Real.exp (A * (n : ℝ)^2)

structure Control (A C : ℝ) (f : Scalar) : Prop where
  nonneg : 0 ≤ C
  smooth : ContDiff ℝ ∞ f
  bound : ∀ (l : List Bool) (p : Plane), |pd l f p| ≤ C * wt A l.length

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Algebra
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A B C D : ℝ} {f g : Scalar}

@[simp] theorem wt_zero (A : ℝ) : wt A 0 = 1 := by simp [wt]

theorem wt_pos (A : ℝ) (n : ℕ) : 0 < wt A n := Real.exp_pos _

theorem wt_mono (h : A ≤ B) (n : ℕ) : wt A n ≤ wt B n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem wt_mixed {i j n : ℕ} (hA : 1 ≤ A) (hi : 0 < i) (hj : 0 < j) (he : i+j=n) :
    (2:ℝ)^n * A * wt A i * wt A j ≤ wt A n := by
  have h₁ : (2:ℝ)^n ≤ Real.exp n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have h₂ : A ≤ Real.exp (A - 1) := by linarith [Real.add_one_le_exp (A - 1)]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hn : (n:ℝ) = i + (j:ℝ) := by exact_mod_cast he.symm
  have hs : (n:ℝ) ≤ 2 * i * j := by nlinarith
  have hn' : (1:ℝ) ≤ n := by linarith
  have hx : (n:ℝ) + (A-1) ≤ 2 * A * i * j := by
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ A by linarith), mul_nonneg
      (sub_nonneg.mpr hA) (sub_nonneg.mpr hn')]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by linarith) (Real.exp_pos _).le) (wt_pos A i).le)
    (wt_pos A j).le).trans ?_
  unfold wt
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [hn] at hx ⊢
  linarith

theorem Control.val (hf : Control A C f) (p : Plane) : |f p| ≤ C := by
  simpa using hf.bound [] p

theorem Control.mono (hf : Control A C f) (h : C ≤ D) : Control A D f :=
  ⟨hf.nonneg.trans h, hf.smooth, fun l p =>
    (hf.bound l p).trans (mul_le_mul_of_nonneg_right h (wt_pos A _).le)⟩

theorem Control.raise (hf : Control A C f) (h : A ≤ B) : Control B C f :=
  ⟨hf.nonneg, hf.smooth, fun l p =>
    (hf.bound l p).trans (mul_le_mul_of_nonneg_left (wt_mono h _) hf.nonneg)⟩

theorem control_const (A x : ℝ) : Control A |x| (fun _ => x) := by
  refine ⟨abs_nonneg _, contDiff_const, fun l p => ?_⟩
  by_cases hl : l = []
  · simp [hl]
  rw [pd_const x hl, Pi.zero_apply, abs_zero]
  exact mul_nonneg (abs_nonneg _) (wt_pos _ _).le

theorem Control.add (hf : Control A C f) (hg : Control A D g) : Control A (C+D) (f+g) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, hf.smooth.add hg.smooth, fun l p => ?_⟩
  rw [pd_add hf.smooth hg.smooth, Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound l p) (hg.bound l p))

theorem Control.neg (hf : Control A C f) : Control A C (-f) := by
  refine ⟨hf.nonneg, hf.smooth.neg, fun l p => ?_⟩
  have e := pd_add (f := f) (g := -f) hf.smooth hf.smooth.neg l
  rw [add_neg_cancel, pd_zero] at e
  rw [eq_neg_of_add_eq_zero_right e.symm, Pi.neg_apply, abs_neg]
  exact hf.bound l p

theorem Control.sub (hf : Control A C f) (hg : Control A D g) : Control A (C+D) (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mixed_control {i j n : ℕ} {x y : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : i + j = n) (hi : 0 < i) (hj : 0 < j)
    (hf : |x| ≤ C * wt A i) (hg : |y| ≤ D * wt A j) :
    |x| * |y| ≤ C * D * wt A n / A / 2^n := by
  have hw := wt_mixed hA hi hj he
  refine (mul_le_mul hf hg (abs_nonneg _) (mul_nonneg hC (wt_pos A _).le)).trans ?_
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by linarith : 0 < A)]
  linarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hC hD)]

theorem mixed_estimate {l : List Bool} (hA : 1 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hl : l ≠ []) (p : Plane)
    (hf' : ∀ u : List Bool, u.length < l.length → |pd u f p| ≤ C * wt A u.length)
    (hg' : ∀ u : List Bool, u.length < l.length → |pd u g p| ≤ D * wt A u.length) :
    |pd l (f*g) p - pd l f p * g p - pd l g p * f p| ≤ C * D * wt A l.length / A := by
  have ha : 0 < A := by linarith
  have hw := wt_pos A l.length
  have h := pd_mul_mixed hf hg hl p (B := C * D * wt A l.length / A / 2^l.length)
    (by positivity) (by
      intro u v he hu hv
      have hu' := List.length_pos_iff.mpr hu
      have hv' := List.length_pos_iff.mpr hv
      exact mixed_control hA hC hD he hu' hv' (hf' u (by omega)) (hg' v (by omega)))
  rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)^l.length ≠ 0)] at h

theorem Control.mul (hf : Control A C f) (hg : Control A D g) (hA : 1 ≤ A) :
    Control A (3*C*D) (f*g) := by
  have hc := hf.nonneg
  have hd := hg.nonneg
  refine ⟨by positivity, hf.smooth.mul hg.smooth, fun l p => ?_⟩
  by_cases hl : l = []
  · simp only [hl, pd_nil, Pi.mul_apply, abs_mul, List.length_nil, wt_zero, mul_one]
    exact (mul_le_mul (hf.val p) (hg.val p) (abs_nonneg _) hc).trans (by nlinarith)
  have hw := wt_pos A l.length
  have h := mixed_estimate hA hc hd hf.smooth hg.smooth hl p
    (fun u _ => hf.bound u p) (fun v _ => hg.bound v p)
  have h₁ := mul_le_mul (hf.bound l p) (hg.val p) (abs_nonneg _) (mul_nonneg hc hw.le)
  have h₂ := mul_le_mul (hg.bound l p) (hf.val p) (abs_nonneg _) (mul_nonneg hd hw.le)
  rw [← abs_mul] at h₁ h₂
  have h₀ := h.trans (div_le_self (by positivity) hA)
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

theorem Control.const_mul (hf : Control A C f) (x : ℝ) (hA : 1 ≤ A) :
    Control A (3 * |x| * C) (fun p => x * f p) :=
  (control_const A x).mul hf hA

theorem Control.partialD (hf : Control A C f) (i : Bool) {s : ℝ} (hs : 0 < s) :
    Control (A+s) (C * Real.exp (A + A^2 / s)) (diff i f) := by
  refine ⟨mul_nonneg hf.nonneg (Real.exp_pos _).le, diff_smooth hf.smooth i, fun l p => ?_⟩
  refine (hf.bound (i::l) p).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf.nonneg
  unfold wt
  rw [← Real.exp_add, Real.exp_le_exp, List.length_cons, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg (s * (l.length : ℝ) - A)]

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Composition
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A B C D : ℝ} {f g : Scalar}

private theorem chain_estimate (hA : 1 ≤ A) (hC : 0 ≤ C) (hc : 2 * C ≤ A)
    (hD : 0 ≤ D) (hB : 2 * C * B ≤ D)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Bool) (l : List Bool) (p : Plane)
    (hf' : ∀ u : List Bool, u ≠ [] → |pd u f p| ≤ C * wt A u.length)
    (hg₀ : |g p| ≤ B)
    (hg' : ∀ u : List Bool, u.length < (i :: l).length → |pd u g p| ≤ D * wt A u.length) :
    |pd l (diff i f * g) p| ≤ D * wt A (i :: l).length := by
  have ha : 0 < A := by linarith
  have hw := wt_pos A (i :: l).length
  let R := C * D * wt A (i :: l).length / A / 2^(i :: l).length
  have hr : 0 ≤ R := by unfold R; positivity
  have hrest := pd_mul_rest (diff_smooth hf i) hg l p hr (by
    intro u v huv hv
    have hv' := List.length_pos_iff.mpr hv
    exact mixed_control hA hC hD (i := (i :: u).length) (j := v.length)
      (by simp; omega) (by simp) hv' (hf' (i :: u) (by simp)) (hg' v (by simp; omega)))
  have hpow : (2:ℝ)^l.length ≤ 2^(i :: l).length :=
    pow_le_pow_right₀ (by norm_num) (by simp)
  have hsmall : 2^(i :: l).length * R ≤ D * wt A (i :: l).length / 2 := by
    unfold R
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^(i :: l).length ≠ 0),
      div_le_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hD hw.le)]
  have hr' := hrest.trans ((mul_le_mul_of_nonneg_right hpow hr).trans hsmall)
  have hpure : |pd l (diff i f) p * g p| ≤ D * wt A (i :: l).length / 2 := by
    rw [abs_mul]
    refine (mul_le_mul (hf' (i :: l) (by simp)) hg₀ (abs_nonneg _) (mul_nonneg hC hw.le)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hB hw.le]
  rw [abs_le] at hpure hr' ⊢
  constructor <;> linarith

private theorem diff_exp (hf : ContDiff ℝ ∞ f) (i : Bool) :
    diff i (fun p => Real.exp (f p)) = diff i f * (fun p => Real.exp (f p)) := by
  funext p
  unfold diff
  rw [((hf.differentiable (by simp) p).hasFDerivAt.exp).fderiv]
  exact mul_comm _ _

private theorem diff_sin (hf : ContDiff ℝ ∞ f) (i : Bool) :
    diff i (fun p => Real.sin (f p)) = diff i f * (fun p => Real.cos (f p)) := by
  funext p
  unfold diff
  rw [((hf.differentiable (by simp) p).hasFDerivAt.sin).fderiv]
  exact mul_comm _ _

private theorem diff_cos (hf : ContDiff ℝ ∞ f) (i : Bool) :
    diff i (fun p => Real.cos (f p)) = -(diff i f * (fun p => Real.sin (f p))) := by
  funext p
  unfold diff
  rw [((hf.differentiable (by simp) p).hasFDerivAt.cos).fderiv]
  simp [mul_comm]

private theorem pd_negative (hf : ContDiff ℝ ∞ f) (l : List Bool) :
    pd l (-f) = -(pd l f) := by
  have h := pd_add (f := f) (g := -f) hf hf.neg l
  rw [add_neg_cancel, pd_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem Control.exp (hf : Control A C f) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A ((1 + 2*C) * Real.exp C) (fun x => Real.exp (f x)) := by
  have hC := hf.nonneg
  have hD : 0 ≤ (1 + 2*C) * Real.exp C := by positivity
  have hB : 2*C * Real.exp C ≤ (1 + 2*C) * Real.exp C :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨hD, hf.smooth.exp, fun l p => ?_⟩
  have hv : |Real.exp (f p)| ≤ Real.exp C := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_monotone ((le_abs_self _).trans (hf.val p))
  induction l using (measure (fun u : List Bool => u.length)).wf.induction with
  | h l ih =>
    cases l with
    | nil =>
      simp only [pd_nil, List.length_nil, wt_zero, mul_one]
      exact hv.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
    | cons i l =>
      rw [pd_cons, diff_exp hf.smooth]
      exact chain_estimate hA hC hc hD hB hf.smooth hf.smooth.exp i l p
        (fun u _ => hf.bound u p) hv (fun u hu => ih u hu)

theorem control_sin_cos_of_positive_orders (hf : ContDiff ℝ ∞ f)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hc : 2*C ≤ A)
    (hb : ∀ l : List Bool, l ≠ [] → ∀ p, |pd l f p| ≤ C * wt A l.length) :
    Control A (1 + 2*C) (fun x => Real.sin (f x)) ∧
    Control A (1 + 2*C) (fun x => Real.cos (f x)) := by
  have hD : 0 ≤ 1 + 2*C := by positivity
  have hB : 2*C * 1 ≤ 1 + 2*C := by linarith
  have h (l : List Bool) (p : Plane) :
      |pd l (fun x => Real.sin (f x)) p| ≤ (1 + 2*C) * wt A l.length ∧
      |pd l (fun x => Real.cos (f x)) p| ≤ (1 + 2*C) * wt A l.length := by
    induction l using (measure (fun u : List Bool => u.length)).wf.induction with
    | h l ih =>
      cases l with
      | nil =>
        simp only [pd_nil, List.length_nil, wt_zero, mul_one]
        exact ⟨(Real.abs_sin_le_one _).trans (by linarith), (Real.abs_cos_le_one _).trans
          (by linarith)⟩
      | cons i l =>
        rw [pd_cons, pd_cons, diff_sin hf, diff_cos hf, pd_negative
          (f := diff i f * (fun x => Real.sin (f x))) ((diff_smooth hf i).mul hf.sin),
          Pi.neg_apply, abs_neg]
        exact ⟨chain_estimate hA hC hc hD hB hf hf.cos i l p (fun u hu => hb u hu p)
          (Real.abs_cos_le_one _) (fun u hu => (ih u hu).2),
          chain_estimate hA hC hc hD hB hf hf.sin i l p (fun u hu => hb u hu p)
          (Real.abs_sin_le_one _) (fun u hu => (ih u hu).1)⟩
  exact ⟨⟨hD, hf.sin, fun l p => (h l p).1⟩, ⟨hD, hf.cos, fun l p => (h l p).2⟩⟩

theorem Control.sin (hf : Control A C f) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A (1 + 2*C) (fun x => Real.sin (f x)) :=
  (control_sin_cos_of_positive_orders hf.smooth hA hf.nonneg hc (fun l _ => hf.bound l)).1

theorem Control.cos (hf : Control A C f) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A (1 + 2*C) (fun x => Real.cos (f x)) :=
  (control_sin_cos_of_positive_orders hf.smooth hA hf.nonneg hc (fun l _ => hf.bound l)).2

theorem control_sin_cos_affine (a b : ℝ) (ha : |a| ≤ C) (hA : 1 ≤ A) (hc : 2*C ≤ A) :
    Control A (1 + 2*C) (fun p => Real.sin (a * p.2 + b)) ∧
    Control A (1 + 2*C) (fun p => Real.cos (a * p.2 + b)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans ha
  refine control_sin_cos_of_positive_orders
    ((contDiff_const.mul contDiff_snd).add contDiff_const) hA hC hc ?_
  intro l hl p
  cases l with
  | nil => contradiction
  | cons i l =>
    have hd : diff i (fun p => a * p.2 + b) = (fun _ => a * (dir i).2) := by
      funext q
      have hq : HasFDerivAt (fun x : Plane => a * x.2 + b)
          (a • ContinuousLinearMap.snd ℝ ℝ ℝ) q := (hasFDerivAt_snd.const_mul a).add_const b
      rw [diff, hq.fderiv]
      rfl
    rw [pd_cons, hd]
    by_cases he : l = []
    · rw [he, pd_nil]
      have h₁ : |a * (dir i).2| ≤ C := by cases i <;> simp [dir, ha, hC]
      refine h₁.trans (le_mul_of_one_le_right hC ?_)
      exact Real.one_le_exp (mul_nonneg (by linarith) (sq_nonneg _))
    · rw [pd_const _ he, Pi.zero_apply, abs_zero]
      exact mul_nonneg hC (wt_pos _ _).le

theorem exists_control_sin_cos_affine (M : ℝ) :
    ∃ A D : ℝ, 1 ≤ A ∧ ∀ a b : ℝ, |a| ≤ M →
      Control A D (fun p => Real.sin (a * p.2 + b)) ∧
      Control A D (fun p => Real.cos (a * p.2 + b)) :=
  ⟨max 1 (2*|M|), 1 + 2*|M|, le_max_left _ _, fun a b ha =>
    control_sin_cos_affine a b (ha.trans (le_abs_self M)) (le_max_left _ _) (le_max_right _ _)⟩

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Reciprocal
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A C D : ℝ} {f : Scalar}

theorem Control.inv (hf : Control A C f) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hfd : ∀ p, 1 ≤ D * |f p|) (hlarge : 2*C*D ≤ A) :
    Control A (D + 2*C*D^2) f⁻¹ := by
  have ha : 0 < A := by linarith
  have hc := hf.nonneg
  have hn (p) : f p ≠ 0 := fun h => by have := hfd p; norm_num [h] at this
  have hi (p) : |f⁻¹ p| ≤ D := by
    rw [Pi.inv_apply, abs_inv, inv_le_iff_one_le_mul₀ (abs_pos.mpr (hn p))]
    exact hfd p
  have hg : ContDiff ℝ ∞ f⁻¹ := hf.smooth.inv hn
  let B := D + 2*C*D^2
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨hb, hg, fun l p => ?_⟩
  change |pd l f⁻¹ p| ≤ B * wt A l.length
  induction l using (measure (fun u : List Bool => u.length)).wf.induction with
  | h l ih =>
    by_cases hl : l = []
    · simp only [hl, pd_nil, List.length_nil, wt_zero, mul_one]
      exact (hi p).trans (by unfold B; exact le_add_of_nonneg_right (by positivity))
    have h := mixed_estimate hA hc hb hf.smooth hg hl p
      (fun u _ => hf.bound u p) (fun u hu => ih u hu)
    have hfg : f * f⁻¹ = (fun _ => 1) := by
      funext q
      exact mul_inv_cancel₀ (hn q)
    rw [hfg, pd_const _ hl, Pi.zero_apply, zero_sub, neg_sub_left, abs_neg] at h
    have hw := wt_pos A l.length
    have h₁ := mul_le_mul (hf.bound l p) (hi p) (abs_nonneg _) (mul_nonneg hc hw.le)
    rw [← abs_mul] at h₁
    have h₂ : |pd l f⁻¹ p * f p| ≤ C * B * wt A l.length / A + C * wt A l.length * D := by
      rw [abs_le] at h h₁ ⊢
      constructor <;> linarith
    rw [abs_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ hD
    have h₄ := mul_le_mul_of_nonneg_left (hfd p) (abs_nonneg (pd l f⁻¹ p))
    have h₅ : D * (C * B * wt A l.length / A) ≤ B * wt A l.length / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ ha (by norm_num : (0:ℝ)<2)]
      linarith [mul_le_mul_of_nonneg_right hlarge (mul_nonneg hb hw.le)]
    have h₆ : 2*C*D^2 ≤ B := by unfold B; linarith
    linarith [mul_le_mul_of_nonneg_right h₆ hw.le]

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Uniform
section
noncomputable section
open Filter
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {f g : ι → Scalar}

def Uniform (L : Filter ι) (a : ι → ℝ) (f : ι → Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in L, Control (a t) C (f t)

def Guarded (L : Filter ι) (f : ι → Scalar) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in L, ∀ p, 1 ≤ D * |f t p|

theorem Guarded.ne (hf : Guarded L f) :
    ∀ᶠ t in L, ∀ p, f t p ≠ 0 := by
  obtain ⟨D, _, hD⟩ := hf
  filter_upwards [hD] with t ht p hp
  have h := ht p
  norm_num [hp] at h

theorem Uniform.congr (hf : Uniform L a f) (e : f =ᶠ[L] g) :
    Uniform L a g := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,(h.and e).mono fun t ht => ht.2 ▸ ht.1⟩

theorem Uniform.smooth (hf : Uniform L a f) :
    ∀ᶠ t in L, ContDiff ℝ ∞ (f t) := by
  obtain ⟨_,_,h⟩ := hf
  exact h.mono fun _ h' => h'.smooth

theorem uniform_const (L : Filter ι) (a : ι → ℝ) (c : ℝ) :
    Uniform L a (fun _ _ => c) :=
  ⟨|c|, abs_nonneg _, .of_forall fun _ => control_const _ c⟩

theorem Uniform.add (hf : Uniform L a f) (hg : Uniform L a g) :
    Uniform L a (fun t p => f t p + g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  exact ⟨_, add_nonneg hC hD, (h.and k).mono fun _ ht => ht.1.add ht.2⟩

theorem Uniform.neg (hf : Uniform L a f) :
    Uniform L a (fun t p => -f t p) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨_,hC,h.mono fun _ ht => ht.neg⟩

theorem Uniform.sub (hf : Uniform L a f) (hg : Uniform L a g) :
    Uniform L a (fun t p => f t p - g t p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Uniform.mul (hf : Uniform L a f) (hg : Uniform L a g) (ha : Tendsto a L atTop) :
    Uniform L a (fun t p => f t p * g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨3*C*D, by positivity, ?_⟩
  filter_upwards [h,k,ha.eventually (eventually_ge_atTop 1)] with t ht kt at'
  exact ht.mul kt at'

theorem Uniform.inv (hf : Uniform L a f) (ha : Tendsto a L atTop) (hfd : Guarded L f) :
    Uniform L a (fun t p => (f t p)⁻¹) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hfd
  refine ⟨D + 2*C*D^2, by positivity, ?_⟩
  filter_upwards [h,k,ha.eventually (eventually_ge_atTop 1),
    ha.eventually (eventually_ge_atTop (2*C*D))] with t ht kt at' ht'
  exact ht.inv at' hD kt ht'

theorem Uniform.div (hf : Uniform L a f) (hg : Uniform L a g)
    (ha : Tendsto a L atTop) (hgd : Guarded L g) :
    Uniform L a (fun t p => f t p / g t p) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv ha hgd) ha

theorem uniform_sum {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (h : ∀ i ∈ s, Uniform L a (F i)) :
    Uniform L a (fun t p => ∑ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniform_const L a 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

structure UniformOne (L : Filter ι) (a : ι → ℝ) (f : ι → Scalar) : Prop where
  val : Uniform L a f
  deriv : ∀ i, Uniform L a (fun t => diff i (f t))

theorem uniformOne_const (L : Filter ι) (a : ι → ℝ) (c : ℝ) :
    UniformOne L a (fun _ _ => c) := by
  refine ⟨uniform_const L a c, fun i => ?_⟩
  apply (uniform_const L a 0).congr
  exact .of_forall fun _ => by ext; simp [diff]

theorem UniformOne.add (hf : UniformOne L a f) (hg : UniformOne L a g) :
    UniformOne L a (fun t p => f t p + g t p) := by
  refine ⟨hf.val.add hg.val, fun i => ((hf.deriv i).add (hg.deriv i)).congr ?_⟩
  filter_upwards [hf.val.smooth, hg.val.smooth] with t ht kt
  exact (diff_add ht kt i).symm

theorem UniformOne.mul (hf : UniformOne L a f) (hg : UniformOne L a g)
    (ha : Tendsto a L atTop) : UniformOne L a (fun t p => f t p * g t p) := by
  refine ⟨hf.val.mul hg.val ha, fun i =>
    (((hf.deriv i).mul hg.val ha).add (hf.val.mul (hg.deriv i) ha)).congr ?_⟩
  filter_upwards [hf.val.smooth, hg.val.smooth] with t ht kt
  exact (diff_mul ht kt i).symm

theorem UniformOne.inv (hf : UniformOne L a f) (ha : Tendsto a L atTop)
    (hfd : Guarded L f) : UniformOne L a (fun t p => (f t p)⁻¹) := by
  have h := hf.val.inv ha hfd
  refine ⟨h, fun i => ((((hf.deriv i).mul h ha).mul h ha).neg).congr ?_⟩
  filter_upwards [hf.val.smooth, hfd.ne] with t ht hn
  funext p
  have d := (hasFDerivAt_inv (hn p)).comp p (ht.differentiable (by simp) p).hasFDerivAt
  unfold diff
  rw [show (fun p => (f t p)⁻¹) = Inv.inv ∘ f t from rfl, d.fderiv]
  simp [pow_two, mul_assoc, mul_comm]

theorem uniformOne_sum {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (h : ∀ i ∈ s, UniformOne L a (F i)) :
    UniformOne L a (fun t p => ∑ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniformOne_const L a 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem uniformOne_prod {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (ha : Tendsto a L atTop) (h : ∀ i ∈ s, UniformOne L a (F i)) :
    UniformOne L a (fun t p => ∏ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniformOne_const L a 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj])) ha

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Cutoff
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

private def flatPower (k : ℕ) (x : ℝ) : ℝ :=
  x⁻¹ ^ k * expNegInvGlue x

open Polynomial in
private theorem flatPower_smooth (k : ℕ) : ContDiff ℝ ∞ (flatPower k) := by
  have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (X ^ k)
  simp only [eval_pow, eval_X] at h
  exact h

open Polynomial in
private theorem flatPower_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (flatPower k) (flatPower (k + 2) x - k * flatPower (k + 1) x) x := by
  have hd := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ k) x
  simp only [derivative_X_pow, eval_mul, eval_sub, eval_pow, eval_C, eval_X] at hd
  unfold flatPower
  convert hd using 1
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private theorem flatPower_le (k : ℕ) (x : ℝ) :
    |flatPower k x| ≤ Real.exp ((k : ℝ) ^ 2) := by
  rcases le_or_gt x 0 with hx | hx
  · simpa [flatPower, expNegInvGlue.zero_of_nonpos hx] using
      (Real.exp_pos ((k : ℝ) ^ 2)).le
  have hk : (0 : ℝ) < k.factorial := by positivity
  have he := (div_le_iff₀ hk).mp
    (Real.pow_div_factorial_le_exp x⁻¹ (inv_nonneg.mpr hx.le) k)
  calc
    |flatPower k x| = x⁻¹ ^ k / Real.exp x⁻¹ := by
      simp only [flatPower, expNegInvGlue, if_neg hx.not_ge, Real.exp_neg, ← div_eq_mul_inv]
      exact abs_of_nonneg (by positivity)
    _ ≤ (k.factorial : ℝ) := (div_le_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])
    _ ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
    _ ≤ Real.exp (k : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) k
    _ = Real.exp ((k : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, pow_two]

private def radialPower (k : ℕ) (a b : ℝ) : Scalar :=
  fun p => flatPower k (a * p.1 + b)

private theorem radialPower_smooth (k : ℕ) (a b : ℝ) :
    ContDiff ℝ ∞ (radialPower k a b) :=
  (flatPower_smooth k).comp ((contDiff_const.mul contDiff_fst).add contDiff_const)

private theorem radialPower_diff (k : ℕ) (a b : ℝ) (i : Bool) :
    diff i (radialPower k a b) =
      (a * (dir i).1) • (radialPower (k + 2) a b + (-(k : ℝ)) • radialPower (k + 1) a b) := by
  funext p
  have ha : HasFDerivAt (fun q : Plane => a * q.1 + b)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p := (hasFDerivAt_fst.const_mul a).add_const b
  have hd := (flatPower_deriv k _).comp_hasFDerivAt p ha
  change fderiv ℝ (flatPower k ∘ fun q : Plane => a * q.1 + b) p (dir i) = _
  rw [hd.fderiv]
  have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ (dir i) = (dir i).1 := rfl
  simp only [smul_apply, smul_eq_mul, hfst,
    Pi.smul_apply, Pi.add_apply, radialPower]
  ring

private theorem pd_scalar_multiple {f : Scalar} (hf : ContDiff ℝ ∞ f)
    (d : ℝ) (l : List Bool) : pd l (d • f) = d • pd l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have hs : diff i (d • f) = d • diff i f := by
      funext p
      unfold diff
      rw [((hf.differentiable (by simp) p).hasFDerivAt.const_smul d).fderiv]
      rfl
    rw [pd_cons, hs, ih (diff_smooth hf i), pd_cons]

private theorem radialPower_step (k n : ℕ) :
    Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) +
      k * Real.exp (((k : ℝ) + 1 + 3 * n) ^ 2) ≤
    Real.exp (((k : ℝ) + 3 * (n + 1 : ℝ)) ^ 2) := by
  have hle : Real.exp (((k : ℝ) + 1 + 3 * n) ^ 2) ≤
      Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) := by
    apply Real.exp_monotone
    gcongr
    linarith
  calc
    _ ≤ ((k : ℝ) + 1) * Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) := by
      rw [add_mul, one_mul, add_comm ((k : ℝ) * _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
    _ ≤ Real.exp k * Real.exp (((k : ℝ) + 2 + 3 * n) ^ 2) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]

private theorem radialPower_bound (k : ℕ) (a b : ℝ) (ha : |a| ≤ 1)
    (l : List Bool) (p : Plane) :
    |pd l (radialPower k a b) p| ≤ Real.exp (((k : ℝ) + 3 * l.length) ^ 2) := by
  induction l generalizing k with
  | nil => simpa [radialPower] using flatPower_le k (a * p.1 + b)
  | cons i l ih =>
    have hi : |a * (dir i).1| ≤ 1 := by cases i <;> simp [dir, ha]
    have h1 := radialPower_smooth (k + 1) a b
    have h2 := radialPower_smooth (k + 2) a b
    have h3 : ContDiff ℝ ∞ (-(k : ℝ) • radialPower (k + 1) a b) := h1.const_smul (-(k : ℝ))
    have h4 : ContDiff ℝ ∞ (radialPower (k + 2) a b + -(k : ℝ) • radialPower (k + 1) a b) :=
      h2.add h3
    rw [pd_cons, radialPower_diff, pd_scalar_multiple h4,
      pd_add h2 h3, pd_scalar_multiple h1, Pi.smul_apply, smul_eq_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hi).trans ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, Nat.abs_cast, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_trans _ (radialPower_step k l.length)
    exact add_le_add (by simpa using ih (k + 2))
      (mul_le_mul_of_nonneg_left (by simpa using ih (k + 1)) (Nat.cast_nonneg _))

theorem control_expNegInvGlue (a b : ℝ) (ha : |a| ≤ 1) :
    Control 9 1 (fun p => expNegInvGlue (a * p.1 + b)) := by
  have he : (fun p : Plane => expNegInvGlue (a * p.1 + b)) = radialPower 0 a b := by
    funext p
    simp [radialPower, flatPower]
  rw [he]
  refine ⟨zero_le_one, radialPower_smooth _ _ _, fun l p => ?_⟩
  simpa [wt, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] using radialPower_bound 0 a b ha l p

theorem exists_control_expNegInvGlue :
    ∃ A C : ℝ, 0 ≤ A ∧ ∀ a b : ℝ, |a| ≤ 1 →
      Control A C (fun p => expNegInvGlue (a * p.1 + b)) :=
  ⟨9, 1, by norm_num, control_expNegInvGlue⟩

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Families
section
noncomputable section
open Filter
open scoped ContDiff

namespace HyperbolicSpace.Annulus

def Controlled {ι : Type} (L : Filter ι) (f : ι → Scalar) : Prop :=
  ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ᶠ t in L, Control A C (f t)

variable {ι : Type} {L : Filter ι} {f g : ι → Scalar}

theorem Controlled.at_scale (hf : Controlled L f) :
    ∃ A : ℝ, ∃ C : ℝ, ∀ᶠ t in L, Control A C (f t) := by
  obtain ⟨A, C, _, _, h⟩ := hf
  exact ⟨A, C, h⟩

theorem Controlled.smooth (hf : Controlled L f) :
    ∀ᶠ t in L, ContDiff ℝ ∞ (f t) := by
  obtain ⟨_, _, h⟩ := hf.at_scale
  exact h.mono fun _ h' => h'.smooth

theorem Controlled.uniform (hf : Controlled L f) {a : ι → ℝ} (ha : Tendsto a L atTop) :
    Uniform L a f := by
  obtain ⟨A, C, _, hC, h⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, ha.eventually (eventually_ge_atTop A)] with t ht hl
  exact ht.raise hl

theorem Controlled.congr (hf : Controlled L f) (he : f =ᶠ[L] g) : Controlled L g := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  exact ⟨A, C, hA, hC, (h.and he).mono fun _ ht => ht.2 ▸ ht.1⟩

theorem controlled_const (L : Filter ι) (c : ℝ) : Controlled L (fun _ _ => c) :=
  ⟨0, |c|, le_rfl, abs_nonneg _, .of_forall fun _ => control_const _ c⟩

theorem controlled_param {M : ℝ} {c : ι → ℝ} (h : ∀ᶠ t in L, |c t| ≤ M) :
    Controlled L (fun t _ => c t) :=
  ⟨0, |M|, le_rfl, abs_nonneg _,
    h.mono fun t ht => (control_const 0 (c t)).mono (ht.trans (le_abs_self M))⟩

theorem Controlled.add (hf : Controlled L f) (hg : Controlled L g) :
    Controlled L (fun t p => f t p + g t p) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  obtain ⟨B, D, hB, hD, k⟩ := hg
  refine ⟨A+B, C+D, by positivity, by positivity, ?_⟩
  filter_upwards [h, k] with t ht kt
  exact (ht.raise (by linarith)).add (kt.raise (by linarith))

theorem Controlled.neg (hf : Controlled L f) :
    Controlled L (fun t p => -f t p) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  exact ⟨A, C, hA, hC, h.mono fun _ ht => ht.neg⟩

theorem Controlled.sub (hf : Controlled L f) (hg : Controlled L g) :
    Controlled L (fun t p => f t p - g t p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Controlled.mul (hf : Controlled L f) (hg : Controlled L g) :
    Controlled L (fun t p => f t p * g t p) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  obtain ⟨B, D, hB, hD, k⟩ := hg
  refine ⟨A+B+1, 3*C*D, by positivity, by positivity, ?_⟩
  filter_upwards [h, k] with t ht kt
  exact (ht.raise (by linarith)).mul (kt.raise (by linarith)) (by linarith)

theorem Controlled.inv (hf : Controlled L f) (hfd : Guarded L f) :
    Controlled L (fun t p => (f t p)⁻¹) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  obtain ⟨D, hD, k⟩ := hfd
  have hcd : 0 ≤ 2*C*D := by positivity
  refine ⟨A+1+2*C*D, D + 2*C*D^2, by positivity, by positivity, ?_⟩
  filter_upwards [h, k] with t ht kt
  exact (ht.raise (by linarith)).inv (by linarith) hD kt (by linarith)

theorem Controlled.div (hf : Controlled L f) (hg : Controlled L g) (hgd : Guarded L g) :
    Controlled L (fun t p => f t p / g t p) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hgd)

theorem Controlled.diff (hf : Controlled L f) (i : Bool) :
    Controlled L (fun t => diff i (f t)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  exact ⟨A+1, C * Real.exp (A + A^2 / 1), by positivity, by positivity,
    h.mono fun _ ht => ht.partialD i zero_lt_one⟩

theorem Controlled.exp (hf : Controlled L f) :
    Controlled L (fun t p => Real.exp (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  refine ⟨A+1+2*C, (1 + 2*C)*Real.exp C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with t ht
  exact (ht.raise (by linarith)).exp (by linarith) (by linarith)

theorem Controlled.sin (hf : Controlled L f) :
    Controlled L (fun t p => Real.sin (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  refine ⟨A+1+2*C, 1 + 2*C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with t ht
  exact (ht.raise (by linarith)).sin (by linarith) (by linarith)

theorem Controlled.cos (hf : Controlled L f) :
    Controlled L (fun t p => Real.cos (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  refine ⟨A+1+2*C, 1 + 2*C, by positivity, by positivity, ?_⟩
  filter_upwards [h] with t ht
  exact (ht.raise (by linarith)).cos (by linarith) (by linarith)

theorem Control.sqrt {A C d D : ℝ} {u : Scalar} (hu : Control A C u)
    (hA : 1 ≤ A) (hd : 0 < d) (hp : ∀ p, d ≤ u p)
    (hval : Real.sqrt C ≤ D) (hC : C ≤ D * Real.sqrt d) (hD : D ≤ A * Real.sqrt d) :
    Control A D (fun p => Real.sqrt (u p)) := by
  let v : Scalar := fun p => Real.sqrt (u p)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos_of_pos hd
  have ha : 0 < A := by linarith
  have hv : ContDiff ℝ ∞ v := hu.smooth.sqrt (fun p => (hd.trans_le (hp p)).ne')
  have he : v*v = u := funext fun p => Real.mul_self_sqrt (hd.le.trans (hp p))
  have h₀ := (Real.sqrt_nonneg _).trans hval
  refine ⟨h₀, hv, fun l p => ?_⟩
  change |pd l v p| ≤ D * wt A l.length
  induction l using (measure (fun u : List Bool => u.length)).wf.induction with
  | h l ih =>
    by_cases hl : l = []
    · simp only [hl, pd_nil, List.length_nil, wt_zero, mul_one, v,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt ((le_abs_self _).trans (hu.val p))).trans hval
    have hm := mixed_estimate hA h₀ h₀ hv hv hl p
      (fun w hw => ih w hw) (fun w hw => ih w hw)
    rw [he] at hm
    have hw := wt_pos A l.length
    have hr : D*D*wt A l.length / A ≤ D*Real.sqrt d*wt A l.length := by
      rw [div_le_iff₀ ha]
      linarith [mul_le_mul_of_nonneg_right hD (mul_nonneg h₀ hw.le)]
    have hu' := (hu.bound l p).trans (mul_le_mul_of_nonneg_right hC hw.le)
    have ht : |pd l v p * v p| ≤ D*Real.sqrt d*wt A l.length := by
      rw [abs_le] at hm hu' ⊢
      constructor <;> linarith
    rw [abs_mul] at ht
    have hlower : Real.sqrt d ≤ |v p| := (Real.sqrt_le_sqrt (hp p)).trans (le_abs_self _)
    apply le_of_mul_le_mul_right _ hs
    exact ((mul_le_mul_of_nonneg_left hlower (abs_nonneg _)).trans ht).trans_eq (by ring)

theorem Controlled.sqrt (hf : Controlled L f) {d : ℝ} (hd : 0 < d)
    (hp : ∀ᶠ t in L, ∀ p, d ≤ f t p) :
    Controlled L (fun t p => Real.sqrt (f t p)) := by
  obtain ⟨A, C, hA, hC, h⟩ := hf
  let D := Real.sqrt C + C / Real.sqrt d
  have hs := Real.sqrt_pos_of_pos hd
  have hD : 0 ≤ D := by unfold D; positivity
  have hd' : 0 ≤ D / Real.sqrt d := by positivity
  refine ⟨A + 1 + D / Real.sqrt d, D, by positivity, hD, ?_⟩
  filter_upwards [h, hp] with t ht hpt
  refine (ht.raise (by linarith)).sqrt (by linarith) hd hpt ?_ ?_ ?_
  · exact le_add_of_nonneg_right (by positivity)
  · exact (div_le_iff₀ hs).mp (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  · exact (div_le_iff₀ hs).mp (le_add_of_nonneg_left (by positivity))

theorem guarded_of_lower {d : ℝ} (hd : 0 < d) (h : ∀ᶠ t in L, ∀ p, d ≤ f t p) :
    Guarded L f := by
  refine ⟨d⁻¹, by positivity, ?_⟩
  filter_upwards [h] with t ht p
  exact (one_le_inv_mul₀ hd).mpr ((ht p).trans (le_abs_self _))

theorem controlled_glue (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ 1) :
    Controlled L (fun t p => expNegInvGlue (a t * p.1 + b t)) :=
  ⟨9, 1, by norm_num, zero_le_one, ha.mono fun t ht => control_expNegInvGlue _ _ ht⟩

private theorem glue_denom_bound (x : ℝ) :
    expNegInvGlue (1/2) ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  rcases le_total (1/2 : ℝ) x with h | h
  · exact (expNegInvGlue.monotone h).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · exact (expNegInvGlue.monotone (show 1/2 ≤ 1-x by linarith)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

theorem controlled_transition (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ 1) :
    Controlled L (fun t p => Real.smoothTransition (a t * p.1 + b t)) := by
  have h := controlled_glue a b ha
  have k : Controlled L (fun t p => expNegInvGlue (1 - (a t * p.1 + b t))) := by
    apply (controlled_glue (fun t => -a t) (fun t => 1 - b t)
      (ha.mono fun _ ht => by simpa using ht)).congr
    apply Eventually.of_forall
    intro t
    funext p
    exact congrArg expNegInvGlue (show -a t * p.1 + (1 - b t) = 1 - (a t * p.1 + b t) by ring)
  exact h.div (h.add k) (guarded_of_lower
    (expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1/2 by norm_num))
    (.of_forall fun _ _ => glue_denom_bound _))

theorem controlled_sin_cos_affine {M : ℝ} (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ M) :
    Controlled L (fun t p => Real.sin (a t * p.2 + b t)) ∧
    Controlled L (fun t p => Real.cos (a t * p.2 + b t)) := by
  have h := ha.mono fun t ht =>
    control_sin_cos_affine (a t) (b t) (ht.trans (le_abs_self M))
      (le_max_left 1 (2*|M|)) (le_max_right _ _)
  have hA : 0 ≤ max 1 (2*|M|) := zero_le_one.trans (le_max_left _ _)
  have hC : 0 ≤ 1 + 2*|M| := by positivity
  exact ⟨⟨_, _, hA, hC, h.mono fun _ ht => ht.1⟩, ⟨_, _, hA, hC, h.mono fun _ ht => ht.2⟩⟩

theorem controlled_sin_cos_radial {M : ℝ} (a b : ι → ℝ) (ha : ∀ᶠ t in L, |a t| ≤ M) :
    Controlled L (fun t p => Real.sin (a t * p.1 + b t)) ∧
    Controlled L (fun t p => Real.cos (a t * p.1 + b t)) := by
  let A := max 1 (2*|M|)
  have hA : 1 ≤ A := le_max_left _ _
  have hC : 0 ≤ 1 + 2*|M| := by positivity
  have h : ∀ᶠ t in L,
      Control A (1 + 2*|M|) (fun p => Real.sin (a t * p.1 + b t)) ∧
      Control A (1 + 2*|M|) (fun p => Real.cos (a t * p.1 + b t)) := by
    filter_upwards [ha] with t ht
    refine control_sin_cos_of_positive_orders ((contDiff_const.mul contDiff_fst).add
      contDiff_const) hA (abs_nonneg _) (le_max_right _ _) ?_
    intro l hl p
    cases l with
    | nil => contradiction
    | cons i l =>
      have hd : diff i (fun p => a t * p.1 + b t) = (fun _ => a t * (dir i).1) := by
        funext q
        have hq : HasFDerivAt (fun x : Plane => a t * x.1 + b t)
            (a t • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          (hasFDerivAt_fst.const_mul (a t)).add_const (b t)
        rw [diff, hq.fderiv]
        rfl
      rw [pd_cons, hd]
      by_cases he : l = []
      · rw [he, pd_nil]
        have h₁ : |a t * (dir i).1| ≤ |M| := by
          cases i <;> simp [dir, ht.trans (le_abs_self M)]
        refine h₁.trans (le_mul_of_one_le_right (abs_nonneg _) ?_)
        exact Real.one_le_exp (mul_nonneg (zero_le_one.trans hA) (sq_nonneg _))
      · rw [pd_const _ he, Pi.zero_apply, abs_zero]
        exact mul_nonneg (abs_nonneg _) (wt_pos _ _).le
  exact ⟨⟨_, _, zero_le_one.trans hA, hC, h.mono fun _ ht => ht.1⟩,
    ⟨_, _, zero_le_one.trans hA, hC, h.mono fun _ ht => ht.2⟩⟩

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.ProfileControl
section
noncomputable section
open scoped ContDiff Matrix
open Filter HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

variable {ι : Type} {L : Filter ι} {l : ι → ℝ → ℝ}

private theorem controlled_frequency (L : Filter ι) (a : ℝ) :
    Controlled L (fun _ p => Real.sin (a * p.2)) ∧
    Controlled L (fun _ p => Real.cos (a * p.2)) := by
  simpa only [add_zero] using controlled_sin_cos_affine (L := L) (M := |a|)
    (fun _ => a) (fun _ => 0) (.of_forall fun _ => le_rfl)

theorem controlled_gamma (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => gamma (l t p.1) p.2 i) := by
  have hc : Controlled L (fun t p => Real.cos (l t p.1)^2) := by
    simpa only [sq] using hl.cos.mul hl.cos
  have hs : Controlled L (fun t p => Real.sin (l t p.1)^2 / 3) := by
    simpa only [sq, div_eq_mul_inv] using
      (hl.sin.mul hl.sin).mul (controlled_const L (3:ℝ)⁻¹)
  have h₁ : Controlled L (fun _ p => Real.sin p.2) ∧
      Controlled L (fun _ p => Real.cos p.2) := by
    simpa only [one_mul] using controlled_frequency L 1
  have h₃ := controlled_frequency L 3
  fin_cases i
  · exact (hc.mul h₁.2).sub (hs.mul h₃.2)
  · exact (hc.mul h₁.1).add (hs.mul h₃.1)
  · exact (hl.cos.mul hl.sin).mul (controlled_frequency L 2).2

private theorem controlled_angle_derivative {F G : ℝ → ℝ → V3}
    (hd : ∀ a b, HasDerivAt (F a) (G a b) b) (i : Fin 3)
    (hf : Controlled L (fun t p => F (l t p.1) p.2 i)) :
    Controlled L (fun t p => G (l t p.1) p.2 i) := by
  apply (hf.diff true).congr
  filter_upwards [hf.smooth] with t ht
  funext p
  exact da_of_hasDerivAt (p := p) ht (hasDerivAt_pi.mp (hd (l t p.1) p.2) i)

theorem controlled_tangent (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => tangent (l t p.1) p.2 i) :=
  controlled_angle_derivative hasDerivAt_gamma i (controlled_gamma hl i)

theorem controlled_accel (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => accel (l t p.1) p.2 i) :=
  controlled_angle_derivative hasDerivAt_tangent i (controlled_tangent hl i)

private theorem controlled_dot {U V : ι → Plane → V3}
    (hu : ∀ i, Controlled L (fun t p => U t p i))
    (hv : ∀ i, Controlled L (fun t p => V t p i)) :
    Controlled L (fun t p => U t p ⬝ᵥ V t p) := by
  have h (i : Fin 3) := (hu i).mul (hv i)
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem controlled_cross {U V : ι → Plane → V3}
    (hu : ∀ i, Controlled L (fun t p => U t p i))
    (hv : ∀ i, Controlled L (fun t p => V t p i)) (i : Fin 3) :
    Controlled L (fun t p => crossProduct (U t p) (V t p) i) := by
  have h (j k : Fin 3) := (hu j).mul (hv k)
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

theorem controlled_curvature (hl : Controlled L (fun t p => l t p.1)) :
    Controlled L (fun t p => curvature (l t p.1) p.2) :=
  (controlled_dot (controlled_accel hl) (controlled_accel hl)).sqrt zero_lt_one
    (.of_forall fun _ _ => one_le_accel_sq _ _)

theorem controlled_binormal (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => binormal (l t p.1) p.2 i) := by
  have h := (controlled_curvature hl).inv (guarded_of_lower zero_lt_one
    (.of_forall fun _ _ => one_le_curvature _ _))
  exact h.mul (controlled_cross (controlled_tangent hl) (controlled_accel hl) i)

theorem controlled_deriv_binormal (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => deriv (binormal (l t p.1)) p.2 i) := by
  have hd (a b : ℝ) : HasDerivAt (binormal a) (deriv (binormal a) b) b :=
    ((smooth_slice (f := binormal) contDiff_binormal a).differentiable (by simp) b).hasDerivAt
  exact controlled_angle_derivative (G := fun a => deriv (binormal a)) hd i
    (controlled_binormal hl i)

theorem controlled_pitch (hl : Controlled L (fun t p => l t p.1)) :
    Controlled L (fun t p => pitch (l t p.1) p.2) :=
  (controlled_dot (controlled_deriv_binormal hl) (controlled_accel hl)).neg.div
    (controlled_dot (controlled_accel hl) (controlled_accel hl))
    (guarded_of_lower zero_lt_one (.of_forall fun _ _ => one_le_accel_sq _ _))

theorem controlled_ruling (hl : Controlled L (fun t p => l t p.1)) (i : Fin 3) :
    Controlled L (fun t p => ruling (l t p.1) p.2 i) :=
  (controlled_binormal hl i).add ((controlled_pitch hl).mul (controlled_tangent hl i))

private theorem controlled_bending (L : Filter ι) (δ : ℝ) :
    Controlled L (fun _ p => Real.sin (p.1 / δ)) ∧
    Controlled L (fun _ p => Real.cos (p.1 / δ)) := by
  simpa only [add_zero, div_eq_mul_inv, mul_comm δ⁻¹] using
    controlled_sin_cos_radial (L := L) (M := |δ⁻¹|)
      (fun _ => δ⁻¹) (fun _ => 0) (.of_forall fun _ => le_rfl)

theorem controlled_h (δ : ℝ) : Controlled L (fun _ p => h δ p.1) :=
  (controlled_const L δ).mul (controlled_bending L δ).2

theorem controlled_z (δ : ℝ) : Controlled L (fun _ p => z δ p.1) :=
  (controlled_const L δ).mul (controlled_bending L δ).1

theorem controlled_h₁ (δ : ℝ) : Controlled L (fun _ p => h₁ δ p.1) :=
  (controlled_bending L δ).1.neg

theorem controlled_z₁ (δ : ℝ) : Controlled L (fun _ p => z₁ δ p.1) :=
  (controlled_bending L δ).2

theorem controlled_h₂ (δ : ℝ) : Controlled L (fun _ p => h₂ δ p.1) := by
  simpa only [h₂, div_eq_mul_inv] using
    (controlled_bending L δ).2.neg.mul (controlled_const L δ⁻¹)

theorem controlled_z₂ (δ : ℝ) : Controlled L (fun _ p => z₂ δ p.1) := by
  simpa only [z₂, div_eq_mul_inv] using
    (controlled_bending L δ).1.neg.mul (controlled_const L δ⁻¹)

theorem controlled_angle_shift (δ : ℝ) (hl : Controlled L (fun t p => l t p.1)) :
    Controlled L (fun t p => h δ p.1 * pitch (l t p.1) p.2) :=
  (controlled_h δ).mul (controlled_pitch hl)

theorem controlled_reference (δ : ℝ) (hl : Controlled L (fun t p => l t p.1)) (i : Fin 4) :
    Controlled L (fun t p => reference δ (l t p.1) p i) := by
  have h (j : Fin 3) := (controlled_gamma hl j).add ((controlled_h δ).mul
    (controlled_ruling hl j))
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact controlled_z δ

end HyperbolicSpace.Ribbon
end
end

-- HyperbolicSpace.LinearSymmetry
section
noncomputable section
open scoped ContDiff Matrix
open Filter
namespace HyperbolicSpace.Annulus

variable {J : Surface} {h : Tensor}

section Reflection

theorem reflectionSign_sq (i : Fin 4) : reflectionSign i * reflectionSign i = 1 := by
  unfold reflectionSign
  split <;> norm_num

theorem du_reflect {f : Plane → ℝ} {s : ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ p, f (reflect p) = s * f p) (p : Plane) :
    du f (reflect p) = s * du f p := by
  have d (x : Plane) : HasDerivAt (fun t => f (t,x.2)) (du f x) x.1 :=
    (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have he' : (fun t => f (t,(reflect p).2)) = (fun t => s * f (t,p.2)) :=
    funext fun t => he (t,p.2)
  have dh := d (reflect p)
  rw [he'] at dh
  exact dh.unique ((d p).const_mul s)

theorem da_reflect {f : Plane → ℝ} {s : ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ p, f (reflect p) = s * f p) (p : Plane) :
    da f (reflect p) = -s * da f p := by
  have d (x : Plane) : HasDerivAt (fun t => f (x.1,t)) (da f x) x.2 :=
    (hf.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  have he' : (fun t => f ((reflect p).1,t)) ∘ Neg.neg = (fun t => s * f (p.1,t)) :=
    funext fun t => he (p.1,t)
  have dh := (d (reflect p)).comp p.2 (hasDerivAt_neg p.2)
  change HasDerivAt ((fun t => f ((reflect p).1,t)) ∘ Neg.neg)
    (da f (reflect p) * -1) p.2 at dh
  rw [he'] at dh
  linarith only [dh.unique ((d p).const_mul s)]

theorem du_apply (hJ : ContDiff ℝ ∞ J) (p : Plane) (i : Fin 4) :
    du J p i = du (fun x => J x i) p := by
  have hd : ∀ j, DifferentiableAt ℝ (fun x => J x j) p :=
    differentiableAt_pi.mp (hJ.differentiable (by simp) p)
  unfold du
  rw [show fderiv ℝ J p = _ from fderiv_pi hd]
  rfl

theorem da_apply (hJ : ContDiff ℝ ∞ J) (p : Plane) (i : Fin 4) :
    da J p i = da (fun x => J x i) p := by
  have hd : ∀ j, DifferentiableAt ℝ (fun x => J x j) p :=
    differentiableAt_pi.mp (hJ.differentiable (by simp) p)
  unfold da
  rw [show fderiv ℝ J p = _ from fderiv_pi hd]
  rfl

theorem du_reflect_apply {s : ℝ} {i : Fin 4} (hJ : ContDiff ℝ ∞ J)
    (he : ∀ p, J (reflect p) i = s * J p i) (p : Plane) :
    du J (reflect p) i = s * du J p i := by
  rw [du_apply hJ, du_apply hJ]
  exact du_reflect (contDiff_pi.mp hJ i) he p

theorem da_reflect_apply {s : ℝ} {i : Fin 4} (hJ : ContDiff ℝ ∞ J)
    (he : ∀ p, J (reflect p) i = s * J p i) (p : Plane) :
    da J (reflect p) i = -s * da J p i := by
  rw [da_apply hJ, da_apply hJ]
  exact da_reflect (contDiff_pi.mp hJ i) he p

theorem frame_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (p : Plane) (i j : Fin 4) :
    frame J (reflect p) i j = reflectionSign i * frame J p i j * reflectionSign j := by
  have hu := du_reflect_apply hJ (fun x => he x j)
  have ha := da_reflect_apply hJ (fun x => he x j)
  fin_cases i
  · change du J (reflect p) j = 1 * du J p j * reflectionSign j
    rw [hu]; ring
  · change da J (reflect p) j = -1 * da J p j * reflectionSign j
    rw [ha]; ring
  · change du (du J) (reflect p) j = 1 * du (du J) p j * reflectionSign j
    rw [du_reflect_apply (du_smooth hJ) hu]; ring
  · change da (da J) (reflect p) j = 1 * da (da J) p j * reflectionSign j
    rw [da_reflect_apply (da_smooth hJ) ha]; ring

theorem inv_frame_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    {p : Plane} (hdet : (frame J p).det ≠ 0) (i j : Fin 4) :
    (frame J (reflect p))⁻¹ i j = reflectionSign i * (frame J p)⁻¹ i j * reflectionSign j := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l =>
    reflectionSign k * (frame J p)⁻¹ k l * reflectionSign l
  have hmul : frame J (reflect p) * A = 1 := by
    ext k l
    calc
      _ = reflectionSign k * (frame J p * (frame J p)⁻¹) k l * reflectionSign l := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [A, Matrix.of_apply]
        rw [frame_reflect hJ he]
        linear_combination reflectionSign k * frame J p k r * (frame J p)⁻¹ r l *
          reflectionSign l * (reflectionSign_sq r)
      _ = _ := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply]
        split
        · subst l; simp [reflectionSign_sq]
        · simp
  rw [Matrix.inv_eq_right_inv hmul]
  rfl

theorem coefficient_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    {p : Plane} (hdet : (frame J p).det ≠ 0) (i : Fin 4) :
    coefficient J i (reflect p) = -reflectionSign i * coefficient J i p := by
  simp only [coefficient, Matrix.vecMul, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [du_reflect_apply (da_smooth hJ) (da_reflect_apply hJ (fun x => he x j)),
      inv_frame_reflect hJ he hdet]
  linear_combination -(reflectionSign i * du (da J) p j * (frame J p)⁻¹ j i) *
    (reflectionSign_sq j)

theorem scalarWeight_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hdet : ∀ x, (frame J x).det ≠ 0) (p : Plane) :
    scalarWeight J (reflect p) = -1 * scalarWeight J p := by
  simp [scalarWeight, coefficient_reflect hJ he (hdet p), reflectionSign]

theorem denominator_reflect (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hdet : ∀ x, (frame J x).det ≠ 0) (p : Plane) :
    denominator J (reflect p) = denominator J p := by
  simp [denominator, coefficient_reflect hJ he (hdet p), reflectionSign]

theorem scalarWeight_smooth (hJ : ContDiff ℝ ∞ J) (hdet : ∀ x, (frame J x).det ≠ 0) :
    ContDiff ℝ ∞ (scalarWeight J) :=
  contDiff_iff_contDiffAt.mpr fun p => scalarWeight_smoothAt hJ.contDiffAt (hdet p)

theorem scalarQ_odd (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hdet : ∀ x, (frame J x).det ≠ 0) (u : ℝ) :
    Function.Odd (fun θ => scalarQ J (u,θ)) := by
  intro θ
  let p := (u,θ)
  change scalarQ J (reflect p) = -scalarQ J p
  have hs := scalarWeight_smooth hJ hdet
  have hw := scalarWeight_reflect hJ he hdet
  simp only [scalarQ, du_reflect hs hw, da_reflect hs hw, hw, denominator_reflect hJ he hdet,
    coefficient_reflect hJ he (hdet p)]
  simp [reflectionSign, show (3:Fin 4) ≠ 1 by decide]
  ring

theorem scalarF_odd (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hi : IsInvariant h) (hdet : ∀ x, (frame J x).det ≠ 0) (u : ℝ) :
    Function.Odd (fun θ => scalarF J h (u,θ)) := by
  intro θ
  let p := (u,θ)
  change scalarF J h (reflect p) = -scalarF J h p
  simp only [scalarF, hi p, denominator_reflect hJ he hdet, coefficient_reflect hJ he (hdet p)]
  simp [reflectionSign, show (2:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 1 by decide,
    show (2:Fin 3) ≠ 1 by decide]
  ring

theorem scalarV_even (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J)
    (hi : IsInvariant h) (hdet : ∀ x, (frame J x).det ≠ 0) (u : ℝ) :
    Function.Even (fun θ => scalarV J h (u,θ)) :=
  angularSolve_even (scalarQ_odd hJ he hdet) (scalarF_odd hJ he hi hdet) u

theorem frameData_reflect (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h) (p : Plane) (i : Fin 4) :
    frameData J h (reflect p) i = reflectionSign i * frameData J h p i := by
  have ev (x : Plane) : scalarV J h (reflect x) = 1 * scalarV J h x := by
    rw [one_mul]
    exact scalarV_even hJ he hi hdet x.1 x.2
  have ew := scalarWeight_reflect hJ he hdet
  have eo (x : Plane) : (scalarWeight J * scalarV J h) (reflect x) =
      -1 * (scalarWeight J * scalarV J h) x := by
    simp only [Pi.mul_apply, ev, ew]; ring
  have hs := scalarV_smooth hJ hh hdet hd
  fin_cases i
  · exact ev p
  · change scalarWeight J (reflect p) * scalarV J h (reflect p) =
      -1 * (scalarWeight J p * scalarV J h p)
    exact eo p
  · change du (scalarV J h) (reflect p) - h 0 (reflect p) / 2 =
      1 * (du (scalarV J h) p - h 0 p / 2)
    rw [du_reflect hs ev, hi]
    simp
  · change da (scalarWeight J * scalarV J h) (reflect p) - h 2 (reflect p) / 2 =
      1 * (da (scalarWeight J * scalarV J h) p - h 2 p / 2)
    rw [da_reflect (f := scalarWeight J * scalarV J h) ((scalarWeight_smooth hJ hdet).mul hs) eo, hi]
    simp [show (2:Fin 3) ≠ 1 by decide]

theorem linearInverse_equivariant (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h) :
    IsEquivariant (linearInverse J h) := by
  intro p i
  simp only [linearInverse, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inv_frame_reflect hJ he (hdet p), frameData_reflect hJ hh hdet hd he hi]
  linear_combination reflectionSign i * (frame J p)⁻¹ i j * frameData J h p j *
    (reflectionSign_sq j)

end Reflection

section Periods

def turn (p : Plane) : Plane := (p.1, p.2 + 2*Real.pi)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}

theorem IsPeriodic.turn_eq {E : Type} {f : Plane → E} (hf : IsPeriodic f) (p : Plane) :
    f (turn p) = f p := hf p.1 p.2

theorem IsPeriodic.deriv_eq (hf : IsPeriodic f) (p : Plane) :
    fderiv ℝ f (turn p) = fderiv ℝ f p := by
  let s : Plane := (0,2*Real.pi)
  have hs : ∀ x : Plane, x+s = turn x := fun x => by ext <;> simp [s, turn]
  have he : (fun x => f (x+s)) = f := by
    funext x
    rw [hs, hf.turn_eq]
  rw [← hs, ← fderiv_comp_add_right, he]

theorem IsPeriodic.du (hf : IsPeriodic f) : IsPeriodic (du f) := by
  intro u θ
  exact congrArg (fun g : Plane →L[ℝ] E => g (1,0)) (hf.deriv_eq (u,θ))

theorem IsPeriodic.da (hf : IsPeriodic f) : IsPeriodic (da f) := by
  intro u θ
  exact congrArg (fun g : Plane →L[ℝ] E => g (0,1)) (hf.deriv_eq (u,θ))

theorem frame_periodic (hp : IsPeriodic J) : IsPeriodic (frame J) := by
  intro u θ
  let p := (u,θ)
  change frame J (turn p) = frame J p
  unfold frame
  rw [hp.du.turn_eq, hp.da.turn_eq, hp.du.du.turn_eq, hp.da.da.turn_eq]

theorem coefficient_periodic (hp : IsPeriodic J) (i : Fin 4) : IsPeriodic (coefficient J i) := by
  intro u θ
  let p := (u,θ)
  change coefficient J i (turn p) = coefficient J i p
  unfold coefficient
  rw [hp.da.du.turn_eq, (frame_periodic hp).turn_eq]

theorem scalarWeight_periodic (hp : IsPeriodic J) : IsPeriodic (scalarWeight J) := by
  intro u θ
  exact congrArg (fun y => 2 * y) (coefficient_periodic hp 2 u θ)

theorem denominator_periodic (hp : IsPeriodic J) : IsPeriodic (denominator J) := by
  intro u θ
  let p := (u,θ)
  change denominator J (turn p) = denominator J p
  simp only [denominator, (coefficient_periodic hp _).turn_eq]

theorem scalarQ_periodic (hp : IsPeriodic J) : IsPeriodic (scalarQ J) := by
  intro u θ
  let p := (u,θ)
  change scalarQ J (turn p) = scalarQ J p
  have hw := scalarWeight_periodic hp
  simp only [scalarQ, hw.du.turn_eq, hw.da.turn_eq, hw.turn_eq,
    (coefficient_periodic hp _).turn_eq, (denominator_periodic hp).turn_eq]

theorem scalarF_periodic (hp : IsPeriodic J) (hph : ∀ i, IsPeriodic (h i)) :
    IsPeriodic (scalarF J h) := by
  intro u θ
  let p := (u,θ)
  change scalarF J h (turn p) = scalarF J h p
  simp only [scalarF, (hph _).turn_eq, (coefficient_periodic hp _).turn_eq,
    (denominator_periodic hp).turn_eq]

theorem scalarV_periodic (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h)
    (hp : IsPeriodic J) (hph : ∀ i, IsPeriodic (h i)) : IsPeriodic (scalarV J h) :=
  angularSolve_periodic (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd).continuous
    (scalarQ_odd hJ he hdet) (scalarF_odd hJ he hi hdet)
    (scalarQ_periodic hp) (scalarF_periodic hp hph)

theorem linearInverse_periodic (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (he : IsEquivariant J) (hi : IsInvariant h)
    (hp : IsPeriodic J) (hph : ∀ i, IsPeriodic (h i)) : IsPeriodic (linearInverse J h) := by
  have hv := scalarV_periodic hJ hh hdet hd he hi hp hph
  have hw := scalarWeight_periodic hp
  have hwv : IsPeriodic (scalarWeight J * scalarV J h) := fun u => (hw u).mul (hv u)
  intro u θ
  let p := (u,θ)
  change linearInverse J h (turn p) = linearInverse J h p
  simp only [linearInverse, frameData, (frame_periodic hp).turn_eq, hv.turn_eq, hw.turn_eq,
    hv.du.turn_eq, hwv.da.turn_eq, (hph _).turn_eq]

end Periods

section Support

theorem scalarV_eq_zero_of_slice (J : Surface) {u : ℝ}
    (hz : ∀ i θ, h i (u,θ) = 0) (θ : ℝ) : scalarV J h (u,θ) = 0 := by
  apply angularSolve_eq_zero_of_slice
  intro t
  simp [scalarF, hz]

theorem linearInverse_eq_zero_of_collar (J : Surface) {u : ℝ}
    (hz : ∀ᶠ t in nhds u, ∀ i θ, h i (t,θ) = 0) (θ : ℝ) :
    linearInverse J h (u,θ) = 0 := by
  have hu : ∀ᶠ x in nhds (u,θ), ∀ i s, h i (x.1,s) = 0 :=
    (continuous_fst.tendsto (u,θ)).eventually hz
  have hv : scalarV J h =ᶠ[nhds (u,θ)] (fun _ => 0) := by
    filter_upwards [hu] with x hx
    exact scalarV_eq_zero_of_slice J hx x.2
  have hw : scalarWeight J * scalarV J h =ᶠ[nhds (u,θ)] (fun _ => 0) := by
    filter_upwards [hv] with x hx
    simp [hx]
  have hdata : frameData J h (u,θ) = 0 := by
    have h0 : ∀ i s, h i (u,s) = 0 := hz.self_of_nhds
    funext i
    fin_cases i <;>
      simp [frameData, du, da, hv.eq_of_nhds, hv.fderiv_eq, hw.fderiv_eq, h0]
  simp [linearInverse, hdata]

end Support

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Stability
section
noncomputable section
open scoped ContDiff Matrix
open Metric

namespace HyperbolicSpace.Annulus

def SurfaceControl (A C : ℝ) (J : Surface) : Prop :=
  ∀ (i : Fin 4) (l : List Bool), l.length ≤ 3 → Control A C (pd l (fun p => J p i))

def Guard (M : ℝ) (J : Surface) : Prop :=
  ∀ p, 1 ≤ M * |(frame J p).det| ∧ 1 ≤ M * |denominator J p|

variable {A B C M : ℝ} {J V : Surface}

theorem Guard.det_ne (hg : Guard M J) (p : Plane) : (frame J p).det ≠ 0 := by
  intro hz
  have h := (hg p).1
  norm_num [hz] at h

theorem Guard.denominator_ne (hg : Guard M J) (p : Plane) : denominator J p ≠ 0 := by
  intro hz
  have h := (hg p).2
  norm_num [hz] at h

theorem SurfaceControl.smooth (h : SurfaceControl A C J) : ContDiff ℝ ∞ J :=
  contDiff_pi.mpr fun i => (h i [] (by decide)).smooth

theorem SurfaceControl.frame_control (h : SurfaceControl A C J) (i j : Fin 4) :
    Control A C (fun p => frame J p i j) := by
  have hu : (fun p => du J p j) = diff false (fun p => J p j) :=
    funext fun p => du_apply h.smooth p j
  have ha : (fun p => da J p j) = diff true (fun p => J p j) :=
    funext fun p => da_apply h.smooth p j
  fin_cases i
  · change Control A C (fun p => du J p j)
    rw [hu]
    exact h j [false] (by decide)
  · change Control A C (fun p => da J p j)
    rw [ha]
    exact h j [true] (by decide)
  · have hu' : (fun p => du (du J) p j) = diff false (fun p => du J p j) :=
      funext fun p => du_apply (du_smooth h.smooth) p j
    change Control A C (fun p => du (du J) p j)
    rw [hu', hu]
    exact h j [false,false] (by decide)
  · have ha' : (fun p => da (da J) p j) = diff true (fun p => da J p j) :=
      funext fun p => da_apply (da_smooth h.smooth) p j
    change Control A C (fun p => da (da J) p j)
    rw [ha', ha]
    exact h j [true,true] (by decide)

theorem SurfaceControl.mixed_control (h : SurfaceControl A C J) (i : Fin 4) :
    Control A C (fun p => du (da J) p i) := by
  have ha : (fun p => da J p i) = diff true (fun p => J p i) :=
    funext fun p => da_apply h.smooth p i
  have hua : (fun p => du (da J) p i) = diff false (fun p => da J p i) :=
    funext fun p => du_apply (da_smooth h.smooth) p i
  rw [hua, ha]
  exact h i [true,false] (by decide)

theorem SurfaceControl.frame_bound (h : SurfaceControl A C J) (p : Plane) (i j : Fin 4) :
    |frame J p i j| ≤ C := by
  simpa [wt] using (h.frame_control i j).bound [] p

theorem SurfaceControl.mixed_bound (h : SurfaceControl A C J) (p : Plane) (i : Fin 4) :
    |du (da J) p i| ≤ C := by
  simpa [wt] using (h.mixed_control i).bound [] p

private abbrev FrameJet := (Fin 4 → Vec) × Vec

private def jetAt (J : Surface) (p : Plane) : FrameJet :=
  (fun i j => frame J p i j, du (da J) p)

private def jetMatrix (z : FrameJet) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of z.1

private def jetCoeff (i : Fin 4) (z : FrameJet) : ℝ :=
  (z.2 ᵥ* (jetMatrix z)⁻¹) i

private def margins (M : ℝ) (z : FrameJet) : ℝ × ℝ :=
  (M * |(jetMatrix z).det|, M * |1 - 4 * jetCoeff 2 z * jetCoeff 3 z|)

private theorem jetAt_bound (h : SurfaceControl A C J) (p : Plane) :
    ‖jetAt J p‖ ≤ C := by
  have hC := (h 0 [] (by decide)).nonneg
  rw [Prod.norm_def, max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact h.frame_bound p i j
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact h.mixed_bound p j

private theorem jetAt_add (hJ : ContDiff ℝ ∞ J) (hV : ContDiff ℝ ∞ V) (p : Plane) :
    jetAt (J+V) p = jetAt J p + jetAt V p := by
  have hu {F G : Surface} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
      du (F+G) = du F + du G := by
    funext x
    unfold du
    rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    rfl
  have ha {F G : Surface} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
      da (F+G) = da F + da G := by
    funext x
    unfold da
    rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    rfl
  simp only [jetAt, frame, hu hJ hV, ha hJ hV, hu (du_smooth hJ) (du_smooth hV),
    hu (da_smooth hJ) (da_smooth hV), ha (da_smooth hJ) (da_smooth hV)]
  apply Prod.ext
  · funext i j
    fin_cases i <;> rfl
  · rfl

private theorem jetMatrix_continuous : Continuous jetMatrix :=
  continuous_matrix fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

private theorem jetCoeff_continuousAt (i : Fin 4) {z : FrameJet}
    (hd : (jetMatrix z).det ≠ 0) : ContinuousAt (jetCoeff i) z := by
  change ContinuousAt (fun z : FrameJet => (z.2 ᵥ* (jetMatrix z)⁻¹) i) z
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.vecMul_smul,
    Pi.smul_apply, smul_eq_mul]
  exact (jetMatrix_continuous.matrix_det.continuousAt.inv₀ hd).mul
    ((continuous_apply i).comp
      (continuous_snd.matrix_vecMul jetMatrix_continuous.matrix_adjugate)).continuousAt

private theorem margins_continuousAt (M : ℝ) {z : FrameJet}
    (hd : (jetMatrix z).det ≠ 0) : ContinuousAt (margins M) z :=
  (continuousAt_const.mul jetMatrix_continuous.matrix_det.continuousAt.abs).prodMk
    (continuousAt_const.mul (continuousAt_const.sub
      ((continuousAt_const.mul (jetCoeff_continuousAt 2 hd)).mul
        (jetCoeff_continuousAt 3 hd))).abs)

private theorem margins_stable (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : FrameJet, ‖x‖ ≤ M → ‖y‖ ≤ δ →
      1 ≤ (margins M x).1 → 1 ≤ (margins M x).2 →
      1 ≤ (margins (2*M) (x+y)).1 ∧ 1 ≤ (margins (2*M) (x+y)).2 := by
  let K := closedBall (0 : FrameJet) M ∩ {z : FrameJet | 1 ≤ M * |(jetMatrix z).det|}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul jetMatrix_continuous.matrix_det.abs))
  have hc (x : FrameJet) (hx : x ∈ K) : ContinuousAt (margins M) x := by
    apply margins_continuousAt
    intro hz
    have hb : 1 ≤ M * |(jetMatrix x).det| := hx.2
    norm_num [hz] at hb
  obtain ⟨ε,hε,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (hK.uniformContinuousAt_of_continuousAt (margins M) hc
      (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1/2)))
  refine ⟨ε/2, by positivity, ?_⟩
  intro x y hx hy h1 h2
  have hxK : x ∈ K := ⟨by rwa [mem_closedBall, dist_zero_right], h1⟩
  have hd : dist x (x+y) < ε := by rw [dist_self_add_right]; linarith
  have he : dist (margins M x) (margins M (x+y)) < 1/2 := hsub (a := (x,x+y)) hd hxK
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at he
  have h3 := lt_of_abs_lt he.1
  have h4 := lt_of_abs_lt he.2
  simp only [margins] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

private theorem margins_jet (M : ℝ) (J : Surface) (p : Plane) :
    margins M (jetAt J p) = (M * |(frame J p).det|, M * |denominator J p|) := by
  have he : jetMatrix (jetAt J p) = frame J p := rfl
  unfold margins jetCoeff
  rw [he]
  rfl

theorem guard_stable (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A B : ℝ) (J V : Surface),
      SurfaceControl A M J → Guard M J → SurfaceControl B δ V → Guard (2*M) (J+V) := by
  obtain ⟨δ,hδ,h⟩ := margins_stable M
  refine ⟨min δ M, lt_min hδ (by linarith), ?_⟩
  intro A B J V hJ hg hV p
  have hs := h (jetAt J p) (jetAt V p) (jetAt_bound hJ p)
    ((jetAt_bound hV p).trans (min_le_left _ _)) (by rw [margins_jet]; exact (hg p).1) (by rw [margins_jet]; exact (hg p).2)
  rw [← jetAt_add hJ.smooth hV.smooth, margins_jet] at hs
  exact hs

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Slow
section
noncomputable section
open scoped ContDiff Real Matrix
open HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

def slow (δ : ℝ) (l : ℝ → ℝ) : Surface := fun p => reference δ (l p.1) p

def angle (δ : ℝ) (l : ℝ → ℝ) : Plane → ℝ := fun p => theta δ (l p.1) p

section Properties

variable {l : ℝ → ℝ}

theorem contDiff_slow (δ : ℝ) (hl : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ (slow δ l) :=
  (contDiff_reference_family δ).fun_comp (f := fun p : Plane => (l p.1,p)) (by fun_prop)

theorem contDiff_angle (δ : ℝ) (hl : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ (angle δ l) :=
  (contDiff_theta_family δ).fun_comp (f := fun p : Plane => (l p.1,p)) (by fun_prop)

theorem slow_periodic (δ : ℝ) (l : ℝ → ℝ) : IsPeriodic (slow δ l) :=
  fun u => reference_periodic δ (l u) u

theorem slow_equivariant (δ : ℝ) (l : ℝ → ℝ) : IsEquivariant (slow δ l) := by
  rintro ⟨u,t⟩ i
  change reference δ (l u) (u,-t) i = reflectionSign i * reference δ (l u) (u,t) i
  rw [reference_neg]
  fin_cases i <;> simp [reflect4, reflectionSign]

theorem angle_shift (δ : ℝ) (l : ℝ → ℝ) (u t : ℝ) :
    angle δ l (u,t + 2 * π) = angle δ l (u,t) + 2 * π := theta_shift δ (l u) u t

theorem angle_neg (δ : ℝ) (l : ℝ → ℝ) (u t : ℝ) :
    angle δ l (u,-t) = -angle δ l (u,t) := theta_neg δ (l u) u t

theorem da_angle (δ : ℝ) (hl : ContDiff ℝ ∞ l) (p : Plane) :
    da (angle δ l) p = jac δ (l p.1) p := by
  refine da_of_hasDerivAt (contDiff_angle δ hl) ?_
  exact (hasDerivAt_id' p.2).add ((hasDerivAt_pitch (l p.1) p.2).const_mul (h δ p.1))

theorem da_angle_lower_bound {δ : ℝ}
    (hD : ∀ a ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ a p)
    (hl : ContDiff ℝ ∞ l) (hI : ∀ u, l u ∈ Set.Icc (0 : ℝ) (π / 2)) (p : Plane) :
    1 / 2 ≤ da (angle δ l) p := by
  rw [da_angle δ hl]
  exact hD _ (hI p.1) p

theorem da_slow (δ : ℝ) (hl : ContDiff ℝ ∞ l) (p : Plane) :
    da (slow δ l) p = da (reference δ (l p.1)) p := by
  refine da_of_hasDerivAt (contDiff_slow δ hl) ?_
  exact ((contDiff_reference δ (l p.1)).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

theorem slow_metric_aa (δ : ℝ) (hl : ContDiff ℝ ∞ l) (p : Plane) :
    da (slow δ l) p ⬝ᵥ da (slow δ l) p = da (angle δ l) p ^ 2 := by
  rw [da_slow δ hl, metric_aa, da_theta, da_angle δ hl]

end Properties

namespace Slow

private abbrev Base := ℝ × Plane
private abbrev WithRate := Base × ℝ
private abbrev State := Base × Plane

private def state (l : ℝ → ℝ) (p : Plane) : State :=
  ((l p.1, p), (deriv l p.1, deriv (deriv l) p.1))

private def atRate (s : State) : WithRate := (s.1,s.2.1)

section Derivatives

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def first (F : Base → E) (v : Plane) (x : WithRate) :=
  fderiv ℝ F x.1 (v.1 * x.2, v)

private def second (F : Base → E) (v w : Plane) (s : State) :=
  fderiv ℝ (first F w) (atRate s) ((v.1 * s.2.1, v),v.1 * s.2.2)

variable {F : Base → E} {l : ℝ → ℝ}

private theorem first_smooth (hF : ContDiff ℝ ∞ F) (v : Plane) :
    ContDiff ℝ ∞ (first F v) :=
  ((hF.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
    ((contDiff_const.mul contDiff_snd).prodMk contDiff_const)

private theorem first_continuous (hF : ContDiff ℝ ∞ F) (v : Plane) :
    Continuous (fun s : State => first F v (atRate s)) :=
  (first_smooth hF v).continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

private theorem second_continuous (hF : ContDiff ℝ ∞ F) (v w : Plane) :
    Continuous (second F v w) := by
  have ha : ContDiff ℝ ∞ atRate := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hd := (first_smooth hF w).fderiv_right (m := ∞) (by simp)
  have hg : ContDiff ℝ ∞ (fun s : State => ((v.1 * s.2.1,v), v.1 * s.2.2)) := by fun_prop
  exact ((hd.comp ha).clm_apply hg).continuous

private theorem first_eq (hF : ContDiff ℝ ∞ F) (hl : ContDiff ℝ ∞ l) (v p : Plane) :
    first F v (atRate (state l p)) =
      fderiv ℝ (fun q : Plane => F (l q.1,q)) p v := by
  have hl' := (hl.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have hp := hl'.prodMk (hasFDerivAt_id (𝕜 := ℝ) p)
  have he := (hF.differentiable (by simp) _).hasFDerivAt.comp p hp
  exact DFunLike.congr_fun he.fderiv.symm v

private theorem second_eq (hF : ContDiff ℝ ∞ F) (hl : ContDiff ℝ ∞ l) (v w p : Plane) :
    second F v w (state l p) =
      fderiv ℝ (fun r => fderiv ℝ (fun q : Plane => F (l q.1,q)) r w) p v := by
  simp_rw [← first_eq hF hl w]
  have hl' := (hl.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have hd := ((contDiff_infty_iff_deriv.mp hl).2.differentiable (by simp)
    p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have hp := (hl'.prodMk (hasFDerivAt_id (𝕜 := ℝ) p)).prodMk hd
  have he := ((first_smooth hF w).differentiable (by simp)
    (atRate (state l p))).hasFDerivAt.comp p hp
  exact DFunLike.congr_fun he.fderiv.symm v

end Derivatives

private def surf (δ : ℝ) (x : Base) : Vec := reference δ x.1 x.2
private def shearAngle (δ : ℝ) (x : Base) : ℝ := theta δ x.1 x.2

private theorem surf_smooth (δ : ℝ) : ContDiff ℝ ∞ (surf δ) := contDiff_reference_family δ
private theorem shearAngle_smooth (δ : ℝ) : ContDiff ℝ ∞ (shearAngle δ) := contDiff_theta_family δ

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private def rows (δ : ℝ) (s : State) : Mat :=
  Matrix.of ![first (surf δ) (1,0) (atRate s), first (surf δ) (0,1) (atRate s),
    second (surf δ) (1,0) (1,0) s, second (surf δ) (0,1) (0,1) s]

private def tests (M : ℝ) (A : Mat) (v : Vec) (a b : ℝ) : Fin 5 → ℝ :=
  ![M * |A.det|, M * |1 - 4 * (v ᵥ* A⁻¹) 2 * (v ᵥ* A⁻¹) 3|,
    |A 0 ⬝ᵥ A 0 - (1 + a ^ 2)|, |A 0 ⬝ᵥ A 1 - a * b|, |A 1 ⬝ᵥ A 1 - b ^ 2|]

private def evaluate (δ M : ℝ) (s : State) : Fin 5 → ℝ :=
  tests M (rows δ s) (second (surf δ) (1,0) (0,1) s)
    (first (shearAngle δ) (1,0) (atRate s)) (first (shearAngle δ) (0,1) (atRate s))

private def measured (M : ℝ) (J : Surface) (g : Plane → ℝ) (p : Plane) : Fin 5 → ℝ :=
  ![M * |(frame J p).det|, M * |denominator J p|,
    |du J p ⬝ᵥ du J p - (1 + du g p ^ 2)|,
    |du J p ⬝ᵥ da J p - du g p * da g p|,
    |da J p ⬝ᵥ da J p - da g p ^ 2|]

private theorem rows_state (δ : ℝ) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (p : Plane) :
    rows δ (state l p) = frame (slow δ l) p := by
  unfold rows
  simp only [first_eq (surf_smooth δ) hl, second_eq (surf_smooth δ) hl]
  rfl

private theorem evaluate_state (δ M : ℝ) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (p : Plane) :
    evaluate δ M (state l p) = measured M (slow δ l) (angle δ l) p := by
  unfold evaluate
  rw [rows_state δ hl p, second_eq (surf_smooth δ) hl,
    first_eq (shearAngle_smooth δ) hl, first_eq (shearAngle_smooth δ) hl]
  rfl

private theorem state_const (l : ℝ) (p : Plane) :
    state (fun _ => l) p = ((l,p),0) := by
  simp [state, show ((0,0) : Plane) = 0 from rfl]

private theorem rows_const (δ l : ℝ) (p : Plane) :
    rows δ ((l,p),0) = frame (reference δ l) p := by
  rw [← state_const, rows_state δ contDiff_const]
  rfl

private theorem evaluate_const (δ M l : ℝ) (p : Plane) :
    evaluate δ M ((l,p),0) = measured M (reference δ l) (theta δ l) p := by
  rw [← state_const, evaluate_state δ M contDiff_const]
  rfl

private theorem rows_continuous (δ : ℝ) : Continuous (rows δ) := by
  apply continuous_matrix
  intro i j
  fin_cases i
  · exact (continuous_apply j).comp (first_continuous (surf_smooth δ) (1,0))
  · exact (continuous_apply j).comp (first_continuous (surf_smooth δ) (0,1))
  · exact (continuous_apply j).comp (second_continuous (surf_smooth δ) (1,0) (1,0))
  · exact (continuous_apply j).comp (second_continuous (surf_smooth δ) (0,1) (0,1))

private theorem tests_continuousAt {X : Type} [TopologicalSpace X] (M : ℝ)
    {A : X → Mat} {v : X → Vec} {a b : X → ℝ} (hA : Continuous A)
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    {x : X} (hd : (A x).det ≠ 0) :
    ContinuousAt (fun y => tests M (A y) (v y) (a y) (b y)) x := by
  have hc (i : Fin 4) : ContinuousAt (fun y => (v y ᵥ* (A y)⁻¹) i) x := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.vecMul_smul,
      Pi.smul_apply, smul_eq_mul]
    exact (hA.matrix_det.continuousAt.inv₀ hd).mul
      ((continuous_apply i).comp (hv.matrix_vecMul hA.matrix_adjugate)).continuousAt
  have hr (i : Fin 4) : Continuous (fun y => A y i) :=
    continuous_pi fun j => hA.matrix_elem i j
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_const.mul hA.matrix_det.continuousAt.abs
  · exact continuousAt_const.mul
      (continuousAt_const.sub ((continuousAt_const.mul (hc 2)).mul (hc 3))).abs
  · exact (((hr 0).dotProduct (hr 0)).sub (continuous_const.add (ha.pow 2))).abs.continuousAt
  · exact (((hr 0).dotProduct (hr 1)).sub (ha.mul hb)).abs.continuousAt
  · exact (((hr 1).dotProduct (hr 1)).sub (hb.pow 2)).abs.continuousAt

private theorem evaluate_continuousAt (δ M : ℝ) {s : State}
    (hd : (rows δ s).det ≠ 0) : ContinuousAt (evaluate δ M) s :=
  tests_continuousAt M (rows_continuous δ)
    (second_continuous (surf_smooth δ) (1,0) (0,1))
    (first_continuous (shearAngle_smooth δ) (1,0))
    (first_continuous (shearAngle_smooth δ) (0,1)) hd

section Reduction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem derivative_shift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → E} (hF : ContDiff ℝ ∞ F) {d : X} {c : E}
    (he : ∀ x, F (x + d) = F x + c) (x : X) :
    fderiv ℝ F (x + d) = fderiv ℝ F x := by
  have hd := (hF.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const d)
  have hcomp : F ∘ (fun y => id y + d) = fun y => F y + c := funext he
  rw [hcomp] at hd
  have hr := hd.fderiv
  rw [fderiv_add_const, ContinuousLinearMap.comp_id] at hr
  exact hr.symm

variable {F : Base → E} {d : Plane} {c : E}

private theorem first_shift (hF : ContDiff ℝ ∞ F)
    (he : ∀ x, F (x + (0,d)) = F x + c) (v : Plane) (x : Base) (a : ℝ) :
    first F v (x + (0,d),a) = first F v (x,a) := by
  simp only [first, derivative_shift hF he]

private theorem second_shift (hF : ContDiff ℝ ∞ F)
    (he : ∀ x, F (x + (0,d)) = F x + c) (v w : Plane) (x : Base) (r : Plane) :
    second F v w (x + (0,d),r) = second F v w (x,r) := by
  have hs (z : WithRate) : first F w (z + ((0,d),0)) = first F w z + 0 := by
    rcases z with ⟨y,a⟩
    simpa only [Prod.mk_add_mk, add_zero] using first_shift hF he w y a
  have hd := derivative_shift (first_smooth hF w) hs (x,r.1)
  simp only [Prod.mk_add_mk, add_zero] at hd
  simp only [second, atRate, hd]

private theorem evaluate_shift (δ M : ℝ)
    (hs : ∀ x, surf δ (x + (0,d)) = surf δ x + 0) {b : ℝ}
    (ha : ∀ x, shearAngle δ (x + (0,d)) = shearAngle δ x + b) (x : Base) (r : Plane) :
    evaluate δ M (x + (0,d),r) = evaluate δ M (x,r) := by
  simp only [evaluate, rows, atRate, first_shift (surf_smooth δ) hs,
    second_shift (surf_smooth δ) hs, first_shift (shearAngle_smooth δ) ha]

private theorem evaluate_radial {δ : ℝ} (hδ : 0 < δ) (M l t : ℝ) (r : Plane) :
    Function.Periodic (fun u => evaluate δ M ((l,u,t),r)) (2 * π * δ) := by
  let d : Plane := (2 * π * δ,0)
  have hs (x : Base) : surf δ (x + (0,d)) = surf δ x + 0 := by
    rcases x with ⟨l₀,u,a⟩
    simp only [surf, d, Prod.mk_add_mk, add_zero]
    exact reference_radial_periodic hδ l₀ a u
  have ha (x : Base) : shearAngle δ (x + (0,d)) = shearAngle δ x + 0 := by
    rcases x with ⟨l₀,u,a⟩
    simp only [shearAngle, d, Prod.mk_add_mk, add_zero]
    exact theta_radial_periodic hδ l₀ a u
  intro u
  simpa only [d, Prod.mk_add_mk, add_zero] using evaluate_shift δ M hs ha (l,u,t) r

private theorem evaluate_angular (δ M l u : ℝ) (r : Plane) :
    Function.Periodic (fun t => evaluate δ M ((l,u,t),r)) (2 * π) := by
  let d : Plane := (0,2 * π)
  have hs (x : Base) : surf δ (x + (0,d)) = surf δ x + 0 := by
    rcases x with ⟨l₀,v,a⟩
    simp only [surf, d, Prod.mk_add_mk, add_zero]
    exact reference_periodic δ l₀ v a
  have ha (x : Base) : shearAngle δ (x + (0,d)) = shearAngle δ x + 2 * π := by
    rcases x with ⟨l₀,v,a⟩
    simp only [shearAngle, d, Prod.mk_add_mk, add_zero]
    exact theta_shift δ l₀ v a
  intro t
  simpa only [d, Prod.mk_add_mk, add_zero] using evaluate_shift δ M hs ha (l,u,t) r

private def box (δ : ℝ) : Set Plane :=
  Set.Icc 0 (2 * π * δ) ×ˢ Set.Icc 0 (2 * π)

private theorem evaluate_reduce {δ : ℝ} (hδ : 0 < δ) (M l : ℝ) (p r : Plane) :
    ∃ q ∈ box δ, evaluate δ M ((l,p),r) = evaluate δ M ((l,q),r) := by
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico (mul_pos Real.two_pi_pos hδ) p.1 0
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos p.2 0
  rw [zero_add] at hm hn
  refine ⟨(p.1 - m • (2 * π * δ),p.2 - n • (2 * π)),
    ⟨Set.Ico_subset_Icc_self hm, Set.Ico_subset_Icc_self hn⟩, ?_⟩
  exact ((evaluate_radial hδ M l p.2 r).sub_zsmul_eq (x := p.1) m).symm.trans
    ((evaluate_angular δ M l (p.1 - m • (2 * π * δ)) r).sub_zsmul_eq (x := p.2) n).symm

end Reduction

section Compactness

private def center (δ : ℝ) : Set State :=
  (Set.Icc 0 (π / 2) ×ˢ box δ) ×ˢ {0}

private theorem compact_center (δ : ℝ) : IsCompact (center δ) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_singleton

private theorem center_nonempty {δ : ℝ} (hδ : 0 < δ) : (center δ).Nonempty := by
  refine ⟨((0,0,0),0), ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩, rfl⟩ <;> positivity

private def strong (x : Fin 5 → ℝ) : Prop :=
  2 ≤ x 0 ∧ 2 ≤ x 1 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0

private def safe (ε : ℝ) (x : Fin 5 → ℝ) : Prop :=
  1 ≤ x 0 ∧ 1 ≤ x 1 ∧ x 2 ≤ ε ∧ x 3 ≤ ε ∧ x 4 ≤ ε

private theorem safe_of_dist {x y : Fin 5 → ℝ} {ε : ℝ}
    (hx : strong x) (hd : dist x y < min ε 1) : safe ε y := by
  have h (i : Fin 5) : |x i - y i| < min ε 1 := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist x y i) hd
  have hguard (i : Fin 5) (hi : 2 ≤ x i) : 1 ≤ y i := by
    linarith only [hi, (lt_min_iff.mp (lt_of_le_of_lt (le_abs_self _) (h i))).2]
  have herr (i : Fin 5) (hi : x i = 0) : y i ≤ ε := by
    linarith only [hi, (lt_min_iff.mp (lt_of_le_of_lt (neg_le_abs _) (h i))).1]
  obtain ⟨h0,h1,h2,h3,h4⟩ := hx
  exact ⟨hguard 0 h0,hguard 1 h1,herr 2 h2,herr 3 h3,herr 4 h4⟩

variable {δ : ℝ}

private theorem center_det (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p)
    (s : State) (hs : s ∈ center δ) : (rows δ s).det ≠ 0 := by
  rcases s with ⟨⟨l,p⟩,r⟩
  have hr : r = 0 := hs.2
  rw [hr, rows_const]
  exact frame_reference_ne_zero hδ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (hD l hs.1.1 p)).ne'

private theorem center_margin (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s ∈ center δ, strong (evaluate δ M s) := by
  obtain ⟨s₀,hs₀,hmin⟩ := (compact_center δ).exists_isMinOn (center_nonempty hδ)
    (rows_continuous δ).matrix_det.abs.continuousOn
  let m := min 1 |(rows δ s₀).det|
  have hm : 0 < m := lt_min zero_lt_one (abs_pos.mpr (center_det hδ hD s₀ hs₀))
  let M := 2 / m
  have hM : 2 ≤ M := by
    apply (le_div_iff₀ hm).mpr
    linarith [show m ≤ 1 from min_le_left _ _]
  refine ⟨M, by linarith, ?_⟩
  rintro ⟨⟨l,p⟩,r⟩ hs
  have hr : r = 0 := hs.2
  subst r
  have hj : jac δ l p ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hD l hs.1.1 p)).ne'
  have hl : m ≤ |(rows δ ((l,p),0)).det| := (min_le_right _ _).trans (hmin hs)
  rw [rows_const] at hl
  have hdet : 2 ≤ M * |(frame (reference δ l) p).det| := by
    calc
      2 = M * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by linarith)
  rw [evaluate_const]
  simp [strong, measured, reference_denominator hδ hj,
    metric_uu hδ, metric_ua hδ, metric_aa, hdet, hM]

private theorem uniform_rates (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p)
    {M : ℝ} (hM : ∀ s ∈ center δ, strong (evaluate δ M s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p r : Plane,
      |r.1| ≤ c → |r.2| ≤ c → safe ε (evaluate δ M ((l,p),r)) := by
  have hc (s : State) (hs : s ∈ center δ) : ContinuousAt (evaluate δ M) s :=
    evaluate_continuousAt δ M (center_det hδ hD s hs)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    ((compact_center δ).uniformContinuousAt_of_continuousAt (evaluate δ M) hc
      (Metric.dist_mem_uniformity (lt_min hε zero_lt_one)))
  refine ⟨ρ/2, by positivity, ?_⟩
  intro l hl p r h1 h2
  obtain ⟨q,hq,he⟩ := evaluate_reduce hδ M l p r
  rw [he]
  have hs : ((l,q), (0 : Plane)) ∈ center δ := ⟨⟨hl,hq⟩,rfl⟩
  refine safe_of_dist (hM _ hs) ?_
  have hd : dist (((l,q),0) : State) ((l,q),r) < ρ := by
    rw [Prod.dist_eq, dist_self, dist_zero_left, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, max_lt_iff, max_lt_iff]
    exact ⟨hρ, by linarith, by linarith⟩
  exact hsub (a := (((l,q),0),((l,q),r))) hd hs

end Compactness

end Slow

open Slow

theorem slow_estimates {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Set.Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ l : ℝ → ℝ, ContDiff ℝ ∞ l →
      (∀ u, l u ∈ Set.Icc (0 : ℝ) (π / 2)) →
      (∀ u, |deriv l u| ≤ c ∧ |deriv (deriv l) u| ≤ c) →
      Guard M (slow δ l) ∧ ∀ p : Plane,
        |du (slow δ l) p ⬝ᵥ du (slow δ l) p - (1 + du (angle δ l) p ^ 2)| ≤ ε ∧
        |du (slow δ l) p ⬝ᵥ da (slow δ l) p - du (angle δ l) p * da (angle δ l) p| ≤ ε ∧
        |da (slow δ l) p ⬝ᵥ da (slow δ l) p - da (angle δ l) p ^ 2| ≤ ε := by
  obtain ⟨M,hM,hm⟩ := center_margin hδ hD
  refine ⟨M,hM,fun ε hε => ?_⟩
  obtain ⟨c,hc,hr⟩ := uniform_rates hδ hD hm hε
  refine ⟨c,hc,fun l hl hI hsmall => ?_⟩
  have h (p : Plane) : safe ε (measured M (slow δ l) (angle δ l) p) := by
    rw [← evaluate_state δ M hl]
    exact hr (l p.1) (hI p.1) p (deriv l p.1,deriv (deriv l) p.1)
      (hsmall p.1).1 (hsmall p.1).2
  exact ⟨fun p => ⟨(h p).1,(h p).2.1⟩, fun p => (h p).2.2⟩

end HyperbolicSpace.Ribbon
end
end

-- HyperbolicSpace.Radial
section
noncomputable section
open scoped ContDiff Interval
open Set Filter MeasureTheory

namespace HyperbolicSpace.Annulus

def window (U u : ℝ) :=
  Real.smoothTransition (u+2) * Real.smoothTransition (U+2-u)

def radial (U : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∫ v in (0:ℝ)..u, window U v * f v

variable {U u C : ℝ} {f : ℝ → ℝ}

theorem window_smooth (U : ℝ) : ContDiff ℝ ∞ (window U) := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hs.comp (contDiff_id.add contDiff_const)).mul
    (hs.comp (contDiff_const.sub contDiff_id))

theorem window_nonneg (U u : ℝ) : 0 ≤ window U u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem window_le_one (U u : ℝ) : window U u ≤ 1 :=
  (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem window_one (hu : u ∈ Icc (-1) (U+1)) : window U u = 1 := by
  rw [window, Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ u+2),
    Real.smoothTransition.one_of_one_le (by linarith [hu.2] : 1 ≤ U+2-u), one_mul]

theorem window_zero_left (hu : u ≤ -2) (U : ℝ) : window U u = 0 := by
  rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : u+2 ≤ 0), zero_mul]

theorem window_zero_right (hu : U+2 ≤ u) : window U u = 0 := by
  rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : U+2-u ≤ 0), mul_zero]

@[simp] theorem radial_zero (U : ℝ) (f : ℝ → ℝ) : radial U f 0 = 0 := by
  simp [radial]

theorem radial_hasDerivAt (U : ℝ) (hf : Continuous f) (u : ℝ) :
    HasDerivAt (radial U f) (window U u * f u) u := by
  have hc := (window_smooth U).continuous.mul hf
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem radial_hasDerivAt_of_mem (hf : Continuous f) (hu : u ∈ Icc (-1) (U+1)) :
    HasDerivAt (radial U f) (f u) u := by
  simpa only [window_one hu, one_mul] using radial_hasDerivAt U hf u

theorem radial_deriv (hf : Continuous f) (hu : u ∈ Icc (-1) (U+1)) :
    deriv (radial U f) u = f u :=
  (radial_hasDerivAt_of_mem hf hu).deriv

theorem radial_smooth (U : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radial U f) := by
  have hd := radial_hasDerivAt U hf.continuous
  refine contDiff_infty_iff_deriv.mpr ⟨fun u => (hd u).differentiableAt, ?_⟩
  rw [show deriv (radial U f) = fun u => window U u * f u from
    funext (fun u => (hd u).deriv)]
  exact (window_smooth U).mul hf

theorem radial_abs_le (hU : 0 ≤ U) (hf : ∀ v, |f v| ≤ C) (u : ℝ) :
    |radial U f u| ≤ (U+4)*C := by
  let g := (Ι (0:ℝ) u).indicator (fun v => window U v * f v)
  have hs : Function.support g ⊆ Ioc (-2) (U+2) := by
    intro v hv
    change g v ≠ 0 at hv
    by_contra h
    have hz : window U v = 0 := by
      by_cases hl : -2 < v
      · exact window_zero_right (le_of_not_ge (fun hr => h ⟨hl,hr⟩))
      · exact window_zero_left (le_of_not_gt hl) U
    simp [g, hz] at hv
  have hb (v : ℝ) : ‖g v‖ ≤ C := by
    rw [Real.norm_eq_abs]
    by_cases hv : v ∈ Ι (0:ℝ) u
    · rw [show g v = _ from Set.indicator_of_mem hv _, abs_mul, abs_of_nonneg (window_nonneg U v)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (window_le_one U v)).trans (hf v)
    · rw [show g v = 0 from Set.indicator_of_notMem hv _, abs_zero]
      exact (abs_nonneg _).trans (hf v)
  rw [radial, ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq,
    ← integral_indicator measurableSet_uIoc, ← intervalIntegral.integral_eq_integral_of_support_subset hs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => hb v)).trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ U+2-(-2))]
  exact le_of_eq (by ring)

theorem smooth_of_fst (hf : ContDiff ℝ ∞ (fun p : Plane => f p.1)) : ContDiff ℝ ∞ f :=
  hf.comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ))))

theorem diff_radial (U : ℝ) (hf : Continuous f) (i : Bool) :
    diff i (fun p => radial U f p.1) =
      fun p => (window U p.1 * f p.1) * (dir i).1 := by
  funext p
  have h := (radial_hasDerivAt U hf p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  change fderiv ℝ (radial U f ∘ Prod.fst) p (dir i) = _
  rw [h.fderiv]
  rfl

section Families

variable {ι : Type} {L : Filter ι}

theorem controlled_window (L : Filter ι) (U : ι → ℝ) :
    Controlled L (fun t p => window (U t) p.1) := by
  have h := controlled_transition (L := L) (fun _ => 1) (fun _ => 2)
    (.of_forall fun _ => by norm_num)
  have k := controlled_transition (L := L) (fun _ => -1) (fun t => U t+2)
    (.of_forall fun _ => by norm_num)
  apply (h.mul k).congr
  apply Eventually.of_forall
  intro t
  funext p
  simp [window, sub_eq_neg_add]

theorem Controlled.smooth_fst {f : ι → ℝ → ℝ}
    (hf : Controlled L (fun t p => f t p.1)) : ∀ᶠ t in L, ContDiff ℝ ∞ (f t) :=
  hf.smooth.mono fun _ ht => smooth_of_fst ht

theorem controlled_radial {U : ι → ℝ} {f : ι → ℝ → ℝ}
    (hf : Controlled L (fun t p => f t p.1)) {M : ℝ}
    (hb : ∀ᶠ t in L, ∀ u, |radial (U t) (f t) u| ≤ M) :
    Controlled L (fun t p => radial (U t) (f t) p.1) := by
  obtain ⟨A,C,hA,hC,h⟩ := (controlled_window L U).mul hf
  refine ⟨A, |M|+C, hA, by positivity, ?_⟩
  filter_upwards [h, hb, hf.smooth_fst] with t ht hbt hs
  refine ⟨by positivity, (radial_smooth (U t) hs).comp contDiff_fst, ?_⟩
  intro l p
  cases l with
  | nil =>
    simpa only [pd_nil, List.length_nil, wt_zero, mul_one] using
      (hbt p.1).trans ((le_abs_self M).trans (le_add_of_nonneg_right hC))
  | cons i l =>
    rw [pd_cons, diff_radial _ hs.continuous]
    cases i with
    | false =>
      simp only [dir, Bool.false_eq_true, if_false, mul_one, List.length_cons]
      refine (ht.bound l p).trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg M)) ?_
        (wt_pos _ _).le (by positivity))
      apply Real.exp_monotone
      apply mul_le_mul_of_nonneg_left _ hA
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ l.length) 2
    | true =>
      simp only [dir, if_true, mul_zero]
      rw [show (fun _ : Plane => (0:ℝ)) = (0 : Scalar) from rfl, pd_zero,
        Pi.zero_apply, abs_zero]
      exact mul_nonneg (by positivity) (wt_pos _ _).le

end Families
end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Interpolation
section
noncomputable section
open scoped ContDiff
open Filter
namespace HyperbolicSpace.Annulus

private theorem derivative_on_line {g : Scalar} (hg : ContDiff ℝ ∞ g)
    (i : Bool) (p : Plane) (x : ℝ) :
    HasDerivAt (fun r : ℝ => g (p + r • dir i)) (diff i g (p + x • dir i)) x := by
  have d : HasDerivAt (fun r : ℝ => p + r • dir i) (dir i) x := by
    simpa using ((hasDerivAt_id' x).smul_const (dir i)).const_add p
  exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x d

private theorem diff_small_at {g : Scalar} {M r ε : ℝ} (i : Bool)
    (hg : ContDiff ℝ ∞ g) (hM : 0 ≤ M) (hr : 0 < r) (hm : M * r ≤ ε / 2)
    (h0 : ∀ p, |g p| ≤ ε * r / 4) (h2 : ∀ p, |diff i (diff i g) p| ≤ M)
    (p : Plane) : |diff i g p| ≤ ε := by
  let G := fun x : ℝ => g (p + x • dir i)
  let D := fun x : ℝ => diff i g (p + x • dir i)
  let H := fun x : ℝ => diff i (diff i g) (p + x • dir i)
  have hd (x : ℝ) : HasDerivAt G (D x) x := derivative_on_line hg i p x
  have hh (x : ℝ) : HasDerivAt D (H x) x :=
    derivative_on_line (diff_smooth hg i) i p x
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope G D hr
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hc' : |D c| ≤ ε / 2 := by
    rw [he, sub_zero, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    apply (abs_sub (G r) (G 0)).trans
    have hG (x) : |G x| ≤ ε * r / 4 := h0 _
    linarith [hG r, hG 0]
  obtain ⟨b,_,hb⟩ := exists_hasDerivAt_eq_slope D H hc.1
    (fun x _ => (hh x).continuousAt.continuousWithinAt) (fun x _ => hh x)
  have hdiff : |D 0 - D c| ≤ ε / 2 := by
    rw [sub_zero, eq_div_iff hc.1.ne'] at hb
    rw [abs_sub_comm, ← hb, abs_mul, abs_of_pos hc.1]
    exact (mul_le_mul (h2 _) hc.2.le hc.1.le hM).trans hm
  have hbound := abs_sub_le (D 0) (D c) 0
  rw [sub_zero, sub_zero] at hbound
  have : |D 0| ≤ ε := by linarith
  simpa [D] using this

variable {ι : Type} {L : Filter ι} {A C : ℝ} {f : ι → Scalar}

theorem pd_small (h : ∀ᶠ t in L, Control A C (f t))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |f t p| ≤ ε) (l : List Bool) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |pd l (f t) p| ≤ ε := by
  induction l using List.reverseRecOn with
  | nil => exact hs
  | append_singleton l i ih =>
    intro ε hε
    -- The absolute value avoids any nontriviality assumption on the filter.
    let M := |C| * wt A (l.length + 2)
    have hM : 0 ≤ M := mul_nonneg (abs_nonneg C) (wt_pos A _).le
    let r := ε / (2 * (M + 1))
    have hr : 0 < r := by unfold r; positivity
    have hm : M * r ≤ ε / 2 := by
      unfold r
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
      nlinarith
    filter_upwards [h, ih (ε * r / 4) (by positivity)] with t ht ht0
    have h2 (p) : |diff i (diff i (pd l (f t))) p| ≤ M := by
      have hb := ht.bound (l ++ [i,i]) p
      rw [pd_append, List.length_append] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (wt_pos A _).le)
    intro p
    rw [pd_append]
    exact diff_small_at i (pd_smooth ht.smooth l) hM hr hm ht0 h2 p

private theorem wt_tail (A C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * wt A n ≤ ε * wt (A+1) n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hc : C / ε ≤ Real.exp ((n:ℝ)^2) := by
    apply hN.le.trans
    apply (show (N : ℝ) ≤ n by exact_mod_cast hn).trans
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg ((n:ℝ) - 1)]
  have he : wt (A+1) n = Real.exp ((n:ℝ)^2) * wt A n := by
    unfold wt
    rw [← Real.exp_add]
    ring_nf
  rw [he, ← mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hc) (wt_pos _ _).le

theorem control_small (h : ∀ᶠ t in L, Control A C (f t))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |f t p| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, Control (A+1) ε (f t) := by
  intro ε hε
  obtain ⟨N,hN⟩ := wt_tail A C hε
  have hlo : ∀ᶠ t in L, ∀ l ∈ {l : List Bool | l.length ≤ N},
      ∀ p, |pd l (f t) p| ≤ ε * wt (A+1) l.length :=
    (eventually_all_finite (List.finite_length_le Bool N)).mpr fun l _ =>
      pd_small h hs l _ (mul_pos hε (wt_pos _ _))
  filter_upwards [h, hlo] with t ht hlow
  refine ⟨hε.le, ht.smooth, fun l p => ?_⟩
  rcases le_total l.length N with hl | hl
  · exact hlow l hl p
  · exact (ht.bound l p).trans (hN l.length hl)

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.MatrixControl
section
noncomputable section
open Filter
open scoped ContDiff Matrix

namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {a : ι → ℝ}

theorem UniformOne.congr {f g : ι → Scalar} (hf : UniformOne L a f) (e : f =ᶠ[L] g) :
    UniformOne L a g :=
  ⟨hf.val.congr e, fun i => (hf.deriv i).congr (e.mono fun _ h => congrArg (diff i) h)⟩

section Matrices

variable {N : Type} [Fintype N] [DecidableEq N]
    {M : ι → Plane → Matrix N N ℝ}

theorem uniform_det (ha : Tendsto a L atTop)
    (hm : ∀ i j, UniformOne L a (fun t p => M t p i j)) :
    UniformOne L a (fun t p => (M t p).det) := by
  simp only [Matrix.det_apply']
  apply uniformOne_sum
  intro σ _
  exact (uniformOne_const _ _ _).mul (uniformOne_prod _ ha fun i _ => hm _ _) ha

theorem uniform_inv_matrix (ha : Tendsto a L atTop)
    (hm : ∀ i j, UniformOne L a (fun t p => M t p i j))
    (hdet : Guarded L (fun t p => (M t p).det)) (i j : N) :
    UniformOne L a (fun t p => ((M t p)⁻¹) i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((uniform_det ha hm).inv ha hdet).mul ?_ ha
  apply uniform_det ha
  intro x y
  by_cases h : x = j
  · subst x
    simp only [Matrix.updateRow_self]
    exact uniformOne_const _ _ _
  · simp only [Matrix.updateRow_ne h]
    exact hm x y

end Matrices

variable {J : ι → Surface}

structure RegularFamily (L : Filter ι) (a : ι → ℝ) (J : ι → Surface) : Prop where
  large : Tendsto a L atTop
  smooth : ∀ᶠ t in L, ContDiff ℝ ∞ (J t)
  jets : ∀ (i : Fin 4) (l : List Bool), l.length ≤ 3 →
    Uniform L a (fun t => pd l (fun p => J t p i))
  frame_det : Guarded L (fun t p => (frame (J t) p).det)
  denom : Guarded L (fun t => denominator (J t))

theorem RegularFamily.jetOne (h : RegularFamily L a J) (i : Fin 4)
    (l : List Bool) (hl : l.length ≤ 2) :
    UniformOne L a (fun t => pd l (fun p => J t p i)) := by
  refine ⟨h.jets _ _ (by omega), fun k => ?_⟩
  simpa only [pd_append, pd_cons, pd_nil] using h.jets i (l ++ [k]) (by simp; omega)

namespace RegularFamily

theorem row (h : RegularFamily L a J) (i j : Fin 4) :
    UniformOne L a (fun t p => frame (J t) p i j) := by
  fin_cases i
  · apply (h.jetOne j [false] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    exact funext fun p => (du_apply ht p j).symm
  · apply (h.jetOne j [true] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    exact funext fun p => (da_apply ht p j).symm
  · apply (h.jetOne j [false,false] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    funext p
    change _ = du (du (J t)) p j
    rw [du_apply (du_smooth ht)]
    simp only [du_apply ht]
    rfl
  · apply (h.jetOne j [true,true] (by decide)).congr
    filter_upwards [h.smooth] with t ht
    funext p
    change _ = da (da (J t)) p j
    rw [da_apply (da_smooth ht)]
    simp only [da_apply ht]
    rfl

theorem mixed (h : RegularFamily L a J) (i : Fin 4) :
    UniformOne L a (fun t p => du (da (J t)) p i) := by
  apply (h.jetOne i [true,false] (by decide)).congr
  filter_upwards [h.smooth] with t ht
  funext p
  rw [du_apply (da_smooth ht)]
  simp only [da_apply ht]
  rfl

theorem invFrame (h : RegularFamily L a J) (i j : Fin 4) :
    UniformOne L a (fun t p => (frame (J t) p)⁻¹ i j) :=
  uniform_inv_matrix (M := fun t => frame (J t)) h.large h.row h.frame_det i j

theorem coeff (h : RegularFamily L a J) (i : Fin 4) :
    UniformOne L a (fun t => coefficient (J t) i) :=
  uniformOne_sum (F := fun j t p => du (da (J t)) p j * (frame (J t) p)⁻¹ j i)
    Finset.univ fun j _ => (h.mixed j).mul (h.invFrame j i) h.large

theorem weight (h : RegularFamily L a J) :
    UniformOne L a (fun t => scalarWeight (J t)) :=
  (uniformOne_const L a 2).mul (h.coeff 2) h.large

theorem denom_bound (h : RegularFamily L a J) :
    Uniform L a (fun t => denominator (J t)) :=
  (uniform_const L a 1).sub
    (((uniform_const L a 4).mul (h.coeff 2).val h.large).mul (h.coeff 3).val h.large)

theorem q (h : RegularFamily L a J) : Uniform L a (fun t => scalarQ (J t)) := by
  have hc := ((h.coeff 0).val.add ((h.coeff 1).val.mul h.weight.val h.large)).add
    ((h.coeff 3).val.mul (h.weight.deriv true) h.large)
  exact ((h.weight.deriv false).sub ((uniform_const L a 2).mul hc h.large)).div
    h.denom_bound h.large h.denom

theorem rhs (h : RegularFamily L a J) {H : ι → Tensor} (hh : ∀ i, Uniform L a (fun t => H t i)) :
    Uniform L a (fun t => scalarF (J t) (H t)) :=
  (((hh 1).sub ((h.coeff 2).val.mul (hh 0) h.large)).sub
    ((h.coeff 3).val.mul (hh 2) h.large)).div h.denom_bound h.large h.denom

end RegularFamily
end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.PrimitiveControl
section
noncomputable section
open scoped ContDiff Matrix
namespace HyperbolicSpace.Annulus

variable {f g : Scalar} {A C u : ℝ}

theorem diff_radial_angularPrimitive (hf : ContDiff ℝ ∞ f) :
    diff false (angularPrimitive f) = angularPrimitive (diff false f) :=
  funext (angularPrimitive_radial hf)

theorem diff_angle_angularPrimitive (hf : ContDiff ℝ ∞ f) :
    diff true (angularPrimitive f) = f :=
  funext (angularPrimitive_angular hf)

theorem pd_angularPrimitive_le (hf : ContDiff ℝ ∞ f)
    (hp : IsPeriodic (angularPrimitive f)) (l : List Bool) (hC : 0 ≤ C)
    (hb : ∀ m : List Bool, m.length ≤ l.length → ∀ θ : ℝ, |pd m f (u,θ)| ≤ C)
    (θ : ℝ) : |pd l (angularPrimitive f) (u,θ)| ≤ C * (2 * Real.pi) := by
  induction l generalizing f with
  | nil =>
    rw [pd_nil, ← Real.norm_eq_abs]
    exact norm_angularPrimitive_le (hp u)
      (fun s => by rw [Real.norm_eq_abs]; exact hb [] le_rfl s) θ
  | cons i l ih =>
    rw [pd_cons]
    cases i with
    | false =>
      rw [diff_radial_angularPrimitive hf]
      have hpd : IsPeriodic (angularPrimitive (diff false f)) := by
        rw [← diff_radial_angularPrimitive hf]
        exact hp.du
      exact ih (diff_smooth hf false) hpd (fun m hm => hb (false::m) (by simpa using hm))
    | true =>
      rw [diff_angle_angularPrimitive hf]
      exact (hb l (by simp) θ).trans (le_mul_of_one_le_right hC (by linarith [Real.pi_gt_three]))

theorem Control.angularPrimitive_of_periodic (hf : Control A C f) (hA : 0 ≤ A)
    (hp : IsPeriodic (angularPrimitive f)) :
    Control A (C * (2 * Real.pi)) (angularPrimitive f) := by
  have hc := hf.nonneg
  refine ⟨by positivity, angularPrimitive_smooth hf.smooth, ?_⟩
  intro l p
  rw [mul_right_comm]
  apply pd_angularPrimitive_le hf.smooth hp l (by unfold wt; positivity)
  intro m hm θ
  apply (hf.bound m (p.1,θ)).trans
  apply mul_le_mul_of_nonneg_left _ hc
  unfold wt
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) 2) hA)

theorem Control.angularPrimitive (hf : Control A C f) (hA : 0 ≤ A)
    (ho : ∀ t : ℝ, Function.Odd (fun θ => f (t,θ))) (hp : IsPeriodic f) :
    Control A (C * (2 * Real.pi)) (angularPrimitive f) :=
  hf.angularPrimitive_of_periodic hA (angularPrimitive_periodic hf.smooth.continuous ho hp)

def FlatOnParallel (u : ℝ) (f : Scalar) : Prop :=
  ∀ (l : List Bool) (θ : ℝ), pd l f (u,θ) = 0

theorem FlatOnParallel.diff (hf : FlatOnParallel u f) (i : Bool) :
    FlatOnParallel u (diff i f) :=
  fun l θ => hf (i::l) θ

theorem FlatOnParallel.add (hf : FlatOnParallel u f) (hg : FlatOnParallel u g)
    (hsf : ContDiff ℝ ∞ f) (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f+g) := by
  intro l θ
  rw [pd_add hsf hsg, Pi.add_apply, hf, hg, add_zero]

theorem FlatOnParallel.mul_right (hf : FlatOnParallel u f) (hsf : ContDiff ℝ ∞ f)
    (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f*g) := by
  intro l θ
  have h := pd_mul_abs hsf hsg l (u,θ) 0
    (fun a _ _ => by rw [hf a θ, abs_zero, zero_mul])
  simpa using h

theorem FlatOnParallel.mul_left (hg : FlatOnParallel u g) (hsf : ContDiff ℝ ∞ f)
    (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f*g) := by
  rw [mul_comm]
  exact hg.mul_right hsg hsf

theorem FlatOnParallel.sub (hf : FlatOnParallel u f) (hg : FlatOnParallel u g)
    (hsf : ContDiff ℝ ∞ f) (hsg : ContDiff ℝ ∞ g) : FlatOnParallel u (f-g) := by
  have he : f-g = f + (fun _ => (-1:ℝ)) * g := by
    ext p
    simp [sub_eq_add_neg]
  rw [he]
  exact hf.add (hg.mul_left contDiff_const hsg) hsf (contDiff_const.mul hsg)

theorem FlatOnParallel.div (hf : FlatOnParallel u f) (hsf : ContDiff ℝ ∞ f)
    (hsg : ContDiff ℝ ∞ g) (hne : ∀ x, g x ≠ 0) : FlatOnParallel u (f/g) := by
  rw [div_eq_mul_inv]
  exact hf.mul_right hsf (hsg.inv hne)

theorem FlatOnParallel.div_const (hf : FlatOnParallel u f) (hsf : ContDiff ℝ ∞ f)
    (c : ℝ) : FlatOnParallel u (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_right hsf (contDiff_const (c := c⁻¹))

theorem FlatOnParallel.angularPrimitive (hf : FlatOnParallel u f)
    (hsf : ContDiff ℝ ∞ f) : FlatOnParallel u (angularPrimitive f) := by
  intro l θ
  induction l generalizing f with
  | nil =>
    have h0 (t : ℝ) : f (u,t) = 0 := hf [] t
    simp [HyperbolicSpace.Annulus.angularPrimitive, h0]
  | cons i l ih =>
    rw [pd_cons]
    cases i with
    | false =>
      rw [diff_radial_angularPrimitive hsf]
      exact ih (hf.diff false) (diff_smooth hsf false)
    | true =>
      rw [diff_angle_angularPrimitive hsf]
      exact hf l θ

theorem FlatOnParallel.angularSolve (hf : FlatOnParallel u f)
    (hq : ContDiff ℝ ∞ g) (hsf : ContDiff ℝ ∞ f) :
    FlatOnParallel u (angularSolve g f) := by
  have h := angularPrimitive_smooth hq
  have hp := (hf.mul_left h.exp hsf).angularPrimitive (h.exp.mul hsf)
  exact hp.mul_left h.neg.exp (angularPrimitive_smooth (h.exp.mul hsf))

section Inverse

variable {J : Surface} {h : Tensor}

theorem scalarV_flat (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (hz : ∀ i, FlatOnParallel u (h i)) :
    FlatOnParallel u (scalarV J h) := by
  have hc (i : Fin 4) : ContDiff ℝ ∞ (coefficient J i) :=
    contDiff_iff_contDiffAt.mpr fun p => coefficient_smoothAt hJ.contDiffAt (hdet p) i
  have hden : ContDiff ℝ ∞ (denominator J) :=
    contDiff_iff_contDiffAt.mpr fun p => denominator_smoothAt hJ.contDiffAt (hdet p)
  have h1 := (hz 1).sub ((hz 0).mul_left (hc 2) (hh 0)) (hh 1) ((hc 2).mul (hh 0))
  have h2 := h1.sub ((hz 2).mul_left (hc 3) (hh 2)) ((hh 1).sub ((hc 2).mul (hh 0)))
    ((hc 3).mul (hh 2))
  have hF : FlatOnParallel u (scalarF J h) :=
    h2.div (((hh 1).sub ((hc 2).mul (hh 0))).sub ((hc 3).mul (hh 2))) hden hd
  exact hF.angularSolve (scalarQ_smooth hJ hdet hd) (scalarF_smooth hJ hh hdet hd)

theorem frameData_flat (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (hz : ∀ i, FlatOnParallel u (h i)) (i : Fin 4) :
    FlatOnParallel u (fun x => frameData J h x i) := by
  have hv := scalarV_flat hJ hh hdet hd hz
  have hs := scalarV_smooth hJ hh hdet hd
  have hw := scalarWeight_smooth hJ hdet
  have hwv := hv.mul_left hw hs
  fin_cases i
  · exact hv
  · exact hwv
  · exact (hv.diff false).sub ((hz 0).div_const (hh 0) 2)
      (du_smooth hs) ((hh 0).div_const 2)
  · exact (hwv.diff true).sub ((hz 2).div_const (hh 2) 2)
      (da_smooth (hw.mul hs)) ((hh 2).div_const 2)

theorem linearInverse_flat (hJ : ContDiff ℝ ∞ J) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hdet : ∀ x, (frame J x).det ≠ 0) (hd : ∀ x, denominator J x ≠ 0)
    (hz : ∀ i, FlatOnParallel u (h i)) (i : Fin 4) :
    FlatOnParallel u (fun x => linearInverse J h x i) := by
  let term := fun (j : Fin 4) (x : Plane) => (frame J x)⁻¹ i j * frameData J h x j
  have hA (j : Fin 4) : ContDiff ℝ ∞ (fun x => (frame J x)⁻¹ i j) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      inv_smoothAt (frame_smoothAt hJ.contDiffAt) (hdet p) i j
  have hB (j : Fin 4) : ContDiff ℝ ∞ (fun x => frameData J h x j) :=
    contDiff_iff_contDiffAt.mpr fun p => contDiffAt_pi.mp
      (frameData_smoothAt hJ.contDiffAt (fun k => (hh k).contDiffAt) (hdet p)
        (scalarV_smooth hJ hh hdet hd).contDiffAt) j
  have ht (j : Fin 4) : ContDiff ℝ ∞ (term j) := (hA j).mul (hB j)
  have hf (j : Fin 4) : FlatOnParallel u (term j) :=
    (frameData_flat hJ hh hdet hd hz j).mul_left (hA j) (hB j)
  have he : (fun x => linearInverse J h x i) = term 0 + term 1 + term 2 + term 3 := by
    ext p
    simp only [linearInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply, term]
  rw [he]
  exact (((hf 0).add (hf 1) (ht 0) (ht 1)).add (hf 2) ((ht 0).add (ht 1)) (ht 2)).add
    (hf 3) (((ht 0).add (ht 1)).add (ht 2)) (ht 3)

end Inverse

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.SolveControl
section
noncomputable section
open Filter
open scoped ContDiff Matrix
namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {a : ι → ℝ} {f g : ι → Scalar}

theorem Uniform.exp (hf : Uniform L a f) (ha : Tendsto a L atTop) :
    Uniform L a (fun t p => Real.exp (f t p)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨(1+2*C)*Real.exp C, by positivity, ?_⟩
  filter_upwards [h, ha.eventually (eventually_ge_atTop 1),
    ha.eventually (eventually_ge_atTop (2*C))] with t ht ht₁ ht₂
  exact ht.exp ht₁ ht₂

def OddPeriodic (f : Scalar) : Prop :=
  (∀ u, Function.Odd (fun θ => f (u,θ))) ∧ IsPeriodic f

theorem Uniform.primitive (hf : Uniform L a f) (ha : Tendsto a L atTop)
    (hs : ∀ᶠ t in L, OddPeriodic (f t)) : Uniform L a (fun t => angularPrimitive (f t)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C*(2*Real.pi), by positivity, ?_⟩
  filter_upwards [h, ha.eventually (eventually_ge_atTop 0), hs] with t ht ht₁ ht₂
  exact ht.angularPrimitive ht₁ ht₂.1 ht₂.2

theorem Uniform.solve (hf : Uniform L a f) (hg : Uniform L a g) (ha : Tendsto a L atTop)
    (hs : ∀ᶠ t in L, OddPeriodic (f t)) (ht : ∀ᶠ t in L, OddPeriodic (g t)) :
    Uniform L a (fun t => angularSolve (f t) (g t)) := by
  have hp := hf.primitive ha hs
  refine (hp.neg.exp ha).mul (((hp.exp ha).mul hg ha).primitive ha ?_) ha
  filter_upwards [hf.smooth,hs,ht] with t hsm hq hr
  constructor
  · intro u θ
    dsimp
    rw [show angularPrimitive (f t) (u,-θ) = angularPrimitive (f t) (u,θ)
      from angularPrimitive_even hq.1 u θ, show g t (u,-θ) = -g t (u,θ) from hr.1 u θ, mul_neg]
  · intro u θ
    exact congrArg₂ (· * ·) (congrArg Real.exp
      (angularPrimitive_periodic hsm.continuous hq.1 hq.2 u θ)) (hr.2 u θ)

variable {J : ι → Surface} {H : ι → Tensor}

theorem RegularFamily.v (h : RegularFamily L a J)
    (hh : ∀ i, Uniform L a (fun t => H t i))
    (hs : ∀ᶠ t in L, IsEquivariant (J t) ∧ IsPeriodic (J t) ∧
      IsInvariant (H t) ∧ ∀ i, IsPeriodic (H t i)) :
    Uniform L a (fun t => scalarV (J t) (H t)) := by
  apply h.q.solve (h.rhs hh) h.large
  · filter_upwards [h.smooth, h.frame_det.ne, hs] with t ht hd he
    exact ⟨scalarQ_odd ht he.1 hd, scalarQ_periodic he.2.1⟩
  · filter_upwards [h.smooth, h.frame_det.ne, hs] with t ht hd he
    exact ⟨scalarF_odd ht he.1 he.2.2.1 hd, scalarF_periodic he.2.1 he.2.2.2⟩

def OneLoss (L : Filter ι) (a : ι → ℝ) (f : ι → Scalar) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in L, ∀ s : ℝ, 0 < s →
    Control (a t+s) (C * Real.exp (a t + (a t)^2/s)) (f t)

theorem Uniform.loss (hf : Uniform L a f) (ha : Tendsto a L atTop) :
    OneLoss L a f := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ha.eventually (eventually_ge_atTop 0)] with t ht ht' s hs
  exact (ht.raise (le_add_of_nonneg_right hs.le)).mono
    (le_mul_of_one_le_right hC (Real.one_le_exp_iff.mpr (by
      exact add_nonneg ht' (div_nonneg (sq_nonneg _) hs.le))))

theorem Uniform.diff_loss (hf : Uniform L a f) (i : Bool) :
    OneLoss L a (fun t => diff i (f t)) := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,h.mono fun _ ht _ hs => ht.partialD i hs⟩

theorem OneLoss.add (hf : OneLoss L a f) (hg : OneLoss L a g) :
    OneLoss L a (fun t p => f t p + g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,k] with t ht kt s hs
  rw [add_mul]
  exact (ht s hs).add (kt s hs)

theorem OneLoss.mul_left (hg : OneLoss L a g) (hf : Uniform L a f)
    (ha : Tendsto a L atTop) : OneLoss L a (fun t p => f t p * g t p) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨3*C*D,by positivity,?_⟩
  filter_upwards [h,k,ha.eventually (eventually_ge_atTop 1)] with t ht kt h₁ s hs
  rw [mul_assoc (3*C)]
  exact (ht.raise (le_add_of_nonneg_right hs.le)).mul (kt s hs) (by linarith)

theorem oneLoss_sum {α : Type} (s : Finset α) {F : α → ι → Scalar}
    (ha : Tendsto a L atTop) (h : ∀ i ∈ s, OneLoss L a (F i)) :
    OneLoss L a (fun t p => ∑ i ∈ s, F i t p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (uniform_const L a 0).loss ha
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem RegularFamily.inverse_bound (h : RegularFamily L a J)
    (hh : ∀ i, Uniform L a (fun t => H t i))
    (hs : ∀ᶠ t in L, IsEquivariant (J t) ∧ IsPeriodic (J t) ∧
      IsInvariant (H t) ∧ ∀ i, IsPeriodic (H t i)) (i : Fin 4) :
    OneLoss L a (fun t p => linearInverse (J t) (H t) p i) := by
  have hv := h.v hh hs
  have hw := h.weight.val.mul hv h.large
  have he (j : Fin 3) : OneLoss L a (fun t p => -(H t j p / 2)) := by
    simp only [div_eq_mul_inv]
    exact ((hh j).mul (uniform_const L a 2⁻¹) h.large).neg.loss h.large
  have hd (j : Fin 4) : OneLoss L a (fun t p => frameData (J t) (H t) p j) := by
    fin_cases j
    · exact hv.loss h.large
    · exact hw.loss h.large
    · exact (hv.diff_loss false).add (he 0)
    · exact (hw.diff_loss true).add (he 2)
  exact oneLoss_sum (F := fun j t p => (frame (J t) p)⁻¹ i j * frameData (J t) (H t) p j)
    Finset.univ h.large fun j _ => (hd j).mul_left (h.invFrame i j).val h.large

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.InverseEstimate
section
noncomputable section
open Filter
open scoped ContDiff
namespace HyperbolicSpace.Annulus

structure Input (M : ℝ) where
  A : ℝ
  J : Surface
  H : Tensor
  surface : SurfaceControl A M J
  guard : Guard M J
  equivariant : IsEquivariant J
  periodic : IsPeriodic J
  invariant : IsInvariant H
  periodicH : ∀ i, IsPeriodic (H i)
  data : ∀ i, Control A 1 (H i)

namespace Input

variable {M : ℝ}

def scales (M : ℝ) : Filter (Input M) := comap Input.A atTop

theorem regular (hM : 0 ≤ M) : RegularFamily (scales M) Input.A Input.J := by
  refine ⟨tendsto_comap, .of_forall fun t => t.surface.smooth, ?_, ?_, ?_⟩
  · exact fun i l hl => ⟨M,hM,.of_forall fun t => t.surface i l hl⟩
  · exact ⟨M,hM,.of_forall fun t p => (t.guard p).1⟩
  · exact ⟨M,hM,.of_forall fun t p => (t.guard p).2⟩

theorem bound (hM : 0 ≤ M) (i : Fin 4) :
    OneLoss (scales M) Input.A (fun t p => linearInverse t.J t.H p i) :=
  (regular hM).inverse_bound (H := Input.H)
    (fun i => ⟨1, zero_le_one, .of_forall fun t => t.data i⟩)
    (.of_forall fun t => ⟨t.equivariant,t.periodic,t.invariant,t.periodicH⟩) i

theorem common_bound (hM : 0 ≤ M) :
    ∃ A₀ C : ℝ, 1 ≤ A₀ ∧ 0 ≤ C ∧ ∀ t : Input M, A₀ ≤ t.A →
      ∀ (i : Fin 4) (s : ℝ), 0 < s →
        Control (t.A+s) (C * Real.exp (t.A+t.A^2/s)) (fun p => linearInverse t.J t.H p i) := by
  choose c hc he using bound hM
  have hev := eventually_all.mpr he
  obtain ⟨A₀,hA⟩ := eventually_atTop.1 (eventually_comap.mp hev)
  refine ⟨max A₀ 1, ∑ i, c i, le_max_right _ _, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro t h i u hu
  exact (hA _ ((le_max_left _ _).trans h) t rfl i _ hu).mono
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hc j)
      (Finset.mem_univ i)) (Real.exp_pos _).le)

end Input

theorem Control.word {f : Scalar} {x y s C : ℝ}
    (hf : Control x C f) (hx : 0 ≤ x) (hs : 0 < s)
    (l : List Bool) (hy : x + l.length * s ≤ y) :
    Control y (C * Real.exp (l.length * (y+y^2/s))) (pd l f) := by
  induction l generalizing x C f with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, Real.exp_zero,
      mul_one, pd_nil] at hy ⊢
    exact hf.raise hy
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hy ⊢
    have hy' : x ≤ y := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) hs.le]
    have h := ih (hf.partialD i hs) (by positivity) (by linarith)
    refine h.mono ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf.nonneg
    linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hy' 2) hs.le]

private theorem loss_budget {C A y s : ℝ} (hc : 0 ≤ C) (ha : 1 ≤ A)
    (hy : A ≤ y) (hs : 0 < s) (hs' : s ≤ 1) (n : ℕ) (hn : n ≤ 3) :
    9 * (C * Real.exp (A+A^2/(s/4)) * Real.exp (n * (y+y^2/(s/4)))) ≤
      Real.exp ((9*C + 4*(y+4*y^2))/s) := by
  have hp : 0 ≤ y := by linarith
  have hn' : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 9*C ≤ Real.exp (9*C) by linarith [Real.add_one_le_exp (9*C)])
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h₁ := pow_le_pow_left₀ (by linarith : 0 ≤ A) hy 2
  have h₂ : 0 ≤ y+y^2/(s/4) := by positivity
  have h₃ := mul_le_mul_of_nonneg_right hn' h₂
  have h₄ := div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ s/4)
  have h₅ : 9*C + 4*(y+y^2/(s/4)) ≤ (9*C + 4*(y+4*y^2))/s := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs' hc, mul_le_mul_of_nonneg_left hs' hp]
  linarith

theorem inverse_estimate (M : ℝ) (hM : 0 ≤ M) (Amin : ℝ) :
    ∃ A₀ K : ℝ, 1 ≤ A₀ ∧ Amin ≤ A₀ ∧ 0 ≤ K ∧
      ∀ (t : Input M) (s : ℝ), A₀ ≤ t.A → 0 < s → t.A+s ≤ A₀+1 →
      SurfaceControl (t.A+s) (Real.exp (K/s) / 9) (linearInverse t.J t.H) := by
  obtain ⟨a,C,ha,hc,h⟩ := Input.common_bound hM
  let A₀ := max a Amin
  let b := A₀ + 1
  have ha' : 1 ≤ A₀ := ha.trans (le_max_left _ _)
  have hb : 0 ≤ b := by unfold b; linarith
  refine ⟨A₀, 9*C + 4*(b+4*b^2), ha', le_max_right _ _, by positivity, ?_⟩
  intro t s ht hs hy i l hl
  have h₁ : 1 ≤ t.A := ha'.trans ht
  have h₂ : 0 < s/4 := by positivity
  have hn : (l.length : ℝ) ≤ 3 := by exact_mod_cast hl
  have h₃ := h t ((le_max_left _ _).trans ht) i (s/4) h₂
  refine (h₃.word (y := t.A+s) (by linarith) h₂ l (by nlinarith)).mono ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 9), mul_comm _ 9]
  refine (loss_budget hc h₁ (le_add_of_nonneg_right hs.le) hs (by linarith) _ hl).trans ?_
  apply Real.exp_monotone
  apply div_le_div_of_nonneg_right _ hs.le
  have hh : t.A + s ≤ b := hy
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ t.A+s) hh 2]

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Quadratic
section
noncomputable section
open scoped ContDiff Matrix

namespace HyperbolicSpace.Annulus

def metric (J : Surface) : Tensor :=
  ![fun p => du J p ⬝ᵥ du J p,
    fun p => du J p ⬝ᵥ da J p,
    fun p => da J p ⬝ᵥ da J p]

def TensorControl (A C : ℝ) (h : Tensor) : Prop := ∀ i, Control A C (h i)

variable {A C : ℝ} {J V : Surface} {h : Tensor}

theorem metric_add (hJ : ContDiff ℝ ∞ J) (hV : ContDiff ℝ ∞ V) :
    metric (J + V) = metric J + metricVariation J V + metric V := by
  funext i p
  have hd := fderiv_add (hJ.differentiable (by simp) p) (hV.differentiable (by simp) p)
  have hu : du (J + V) p = du J p + du V p := by rw [du, hd]; rfl
  have ha : da (J + V) p = da J p + da V p := by rw [da, hd]; rfl
  fin_cases i <;> simp [metric, metricVariation, hu, ha, add_dotProduct,
    dotProduct_add, dotProduct_comm] <;> ring

theorem metricVariation_smul (_hJ : ContDiff ℝ ∞ J) (hV : ContDiff ℝ ∞ V) (x : ℝ) :
    metricVariation J (x • V) = x • metricVariation J V := by
  funext i p
  have hd := ((hV.differentiable (by simp) p).hasFDerivAt.const_smul x).fderiv
  have hu : du (x • V) p = x • du V p := by rw [du, hd]; rfl
  have ha : da (x • V) p = x • da V p := by rw [da, hd]; rfl
  fin_cases i <;> simp [metricVariation, hu, ha, dotProduct_smul] <;> ring

private theorem pd_smul_scalar {f : Scalar} (hf : ContDiff ℝ ∞ f)
    (x : ℝ) (l : List Bool) : pd l (x • f) = x • pd l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have hs : diff i (x • f) = x • diff i f := by
      funext p
      unfold diff
      rw [((hf.differentiable (by simp) p).hasFDerivAt.const_smul x).fderiv]
      rfl
    rw [pd_cons, hs, ih (diff_smooth hf i), pd_cons]

theorem SurfaceControl.smul (hv : SurfaceControl A C V) (x : ℝ) (ha : 1 ≤ A) :
    SurfaceControl A (3 * |x| * C) (x • V) := by
  intro i l hl
  change Control A _ (pd l (x • (fun p => V p i)))
  rw [pd_smul_scalar (contDiff_pi.mp hv.smooth i)]
  exact (hv i l hl).const_mul x ha

theorem TensorControl.smul (hh : TensorControl A C h) (x : ℝ) (ha : 1 ≤ A) :
    TensorControl A (3 * |x| * C) (x • h) :=
  fun i => (hh i).const_mul x ha

private theorem control_dot {U W : Surface} (hA : 1 ≤ A)
    (hu : ∀ j, Control A C (fun p => U p j))
    (hw : ∀ j, Control A C (fun p => W p j)) :
    Control A (36*C^2) (fun p => U p ⬝ᵥ W p) := by
  have hm (j : Fin 4) := (hu j).mul (hw j) hA
  have ht := (((hm 0).add (hm 1)).add (hm 2)).add (hm 3)
  simp only [dotProduct, Fin.sum_univ_four]
  exact ht.mono (by nlinarith [sq_nonneg C])

theorem metric_control (hA : 1 ≤ A) (hv : SurfaceControl A C V) :
    TensorControl A (36*C^2) (metric V) := by
  have hu (j : Fin 4) : Control A C (fun p => du V p j) := by
    simp_rw [du_apply hv.smooth]
    exact hv j [false] (by decide)
  have ha (j : Fin 4) : Control A C (fun p => da V p j) := by
    simp_rw [da_apply hv.smooth]
    exact hv j [true] (by decide)
  intro i
  fin_cases i
  · exact control_dot hA hu hu
  · exact control_dot hA hu ha
  · exact control_dot hA ha ha

theorem metric_invariant (hJ : ContDiff ℝ ∞ J) (he : IsEquivariant J) :
    IsInvariant (metric J) := by
  intro p i
  have hu (j : Fin 4) := du_reflect_apply hJ (fun x => he x j) p
  have ha (j : Fin 4) := da_reflect_apply hJ (fun x => he x j) p
  fin_cases i <;> norm_num [metric, dotProduct, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    simp only [hu, ha] <;> by_cases hj : j = 1 <;> simp [reflectionSign, hj]

theorem metric_periodic (hp : IsPeriodic J) (i : Fin 3) : IsPeriodic (metric J i) := by
  intro u θ
  change metric J i (turn (u, θ)) = metric J i (u, θ)
  fin_cases i <;> simp [metric, hp.du.turn_eq, hp.da.turn_eq]

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Majorant
section
noncomputable section

namespace HyperbolicSpace.Annulus

structure Schedule (A K δ : ℝ) where
  scale : ℕ → ℝ
  error : ℕ → ℝ
  size : ℕ → ℝ
  start : scale 0 = A
  lower : ∀ j, A ≤ scale j
  upper : ∀ j, scale j ≤ A + 1
  step : ∀ j, scale j < scale (j + 1)
  pos : ∀ j, 0 < error j
  nonneg : ∀ j, 0 ≤ size j
  cost : ∀ j, Real.exp (K / (scale (j + 1) - scale j)) * error j ≤ size j
  quadratic : ∀ j, 36 * size j ^ 2 ≤ error (j + 1)
  summable : Summable size
  small : ∑' j, size j ≤ δ

private theorem correction_bound {D δ : ℝ} (hd : 0 < δ) (hD : 3 ≤ D) (hm : 2 / δ ≤ D)
    (j : ℕ) : Real.exp (-D * (4/3)^j) ≤ δ / 2 * (1/2)^j := by
  have hb : 1 + (j : ℝ) * (1/3) ≤ (4/3 : ℝ)^j := by
    convert! one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/3 by norm_num) j using 2
    norm_num
  have h₁ : Real.exp (-D) ≤ δ / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have he : 2 / δ ≤ Real.exp D := hm.trans (by linarith [Real.add_one_le_exp D])
    linarith [(div_le_iff₀ hd).mp he]
  have h₂ : Real.exp (-1) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-D + j * (-1)) := by
      apply Real.exp_monotone
      nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ D by linarith),
        mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) j)]
    _ = Real.exp (-D) * Real.exp (-1)^j := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul h₁ (pow_le_pow_left₀ (Real.exp_pos _).le h₂ j)
      (by positivity) (by positivity)

theorem schedule_exists (A K δ : ℝ) (hK : 0 ≤ K) (hd : 0 < δ) :
    Nonempty (Schedule A K δ) := by
  let D : ℝ := 54 + 8*K + 2/δ
  let scale (j : ℕ) := A + 1 - (3/4 : ℝ)^j
  let error (j : ℕ) := Real.exp (-(D + 4*K) * (4/3)^j)
  let size (j : ℕ) := Real.exp (-D * (4/3)^j)
  have hd' : 0 < 2/δ := by positivity
  have hD : 54 + 8*K ≤ D := le_add_of_nonneg_right hd'.le
  have hgap (j : ℕ) : scale (j + 1) - scale j = (1/4 : ℝ) * (3/4)^j := by
    unfold scale
    rw [pow_succ]
    ring
  have hs (j : ℕ) : 0 ≤ size j := (Real.exp_pos _).le
  have hgeom : Summable (fun j : ℕ => δ / 2 * (1 / 2 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hb (j : ℕ) : size j ≤ δ / 2 * (1/2)^j :=
    correction_bound hd (by linarith) (by unfold D; linarith) j
  have hsum := Summable.of_nonneg_of_le hs hb hgeom
  refine ⟨⟨scale, error, size, ?_, ?_, ?_, ?_, fun _ => Real.exp_pos _, hs, ?_, ?_,
    hsum, ?_⟩⟩
  · simp [scale]
  · intro j
    unfold scale
    linarith [pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)]
  · intro j
    exact sub_le_self _ (by positivity : 0 ≤ (3/4 : ℝ)^j)
  · intro j
    rw [← sub_pos, hgap]
    positivity
  · intro j
    unfold error size
    rw [← Real.exp_add, Real.exp_le_exp, hgap, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    norm_num
    linarith
  · intro j
    have hp : 1 ≤ (4/3 : ℝ)^j := one_le_pow₀ (by norm_num)
    have h₁ : 36 ≤ Real.exp 36 := by linarith [Real.add_one_le_exp 36]
    unfold size error
    refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, pow_succ]
    linarith [mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ (4/3 : ℝ)^j)]
  · refine (hsum.tsum_le_tsum hb hgeom).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.CorrectionStep
section
noncomputable section
open Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Annulus

variable {J V : Surface} {H : Tensor} {A B C D : ℝ}

theorem SurfaceControl.mono (hJ : SurfaceControl A C J) (hc : C ≤ D) :
    SurfaceControl A D J := fun i l hl => (hJ i l hl).mono hc

theorem SurfaceControl.raise (hJ : SurfaceControl A C J) (ha : A ≤ B) :
    SurfaceControl B C J := fun i l hl => (hJ i l hl).raise ha

theorem SurfaceControl.add (hJ : SurfaceControl A C J) (hv : SurfaceControl A D V) :
    SurfaceControl A (C+D) (J+V) := by
  intro i l hl
  change Control A _ (pd l ((fun p => J p i) + fun p => V p i))
  rw [pd_add (contDiff_pi.mp hJ.smooth i) (contDiff_pi.mp hv.smooth i)]
  exact (hJ i l hl).add (hv i l hl)

theorem surfaceControl_zero (A : ℝ) : SurfaceControl A 0 0 := by
  intro i l hl
  change Control A 0 (pd l 0)
  rw [pd_zero]
  simpa only [abs_zero] using! control_const A 0

theorem TensorControl.mono (h : TensorControl A C H) (hc : C ≤ D) :
    TensorControl A D H := fun i => (h i).mono hc

theorem TensorControl.neg (h : TensorControl A C H) :
    TensorControl A C (-H) := fun i => (h i).neg

theorem IsInvariant.smul (h : IsInvariant H) (x : ℝ) : IsInvariant (x • H) := by
  intro p i
  simp only [Pi.smul_apply, smul_eq_mul, h p i]
  ring

theorem IsEquivariant.smul (h : IsEquivariant J) (x : ℝ) : IsEquivariant (x • J) := by
  intro p i
  simp only [Pi.smul_apply, smul_eq_mul, h p i]
  ring

theorem IsEquivariant.add (h : IsEquivariant J) (hv : IsEquivariant V) :
    IsEquivariant (J + V) := by
  intro p i
  simp only [Pi.add_apply, h p i, hv p i, mul_add]

theorem IsPeriodic.smul {E : Type} [SMul ℝ E] {f : Plane → E} (h : IsPeriodic f)
    (x : ℝ) : IsPeriodic (x • f) :=
  fun u θ => congrArg (x • ·) (h u θ)

theorem IsPeriodic.add {E : Type} [Add E] {f g : Plane → E} (h : IsPeriodic f)
    (k : IsPeriodic g) : IsPeriodic (f + g) :=
  fun u θ => congrArg₂ (· + ·) (h u θ) (k u θ)

def Vanishes (O : Set ℝ) (H : Tensor) : Prop := ∀ u ∈ O, ∀ i θ, H i (u,θ) = 0

def FixedOn (O : Set ℝ) (J : Surface) : Prop := ∀ u ∈ O, ∀ θ, J (u,θ) = 0

structure Compatible (O : Set ℝ) (H : Tensor) : Prop where
  invariant : IsInvariant H
  periodic : ∀ i, IsPeriodic (H i)
  vanishes : Vanishes O H

structure Allowed (O : Set ℝ) (J : Surface) : Prop where
  equivariant : IsEquivariant J
  periodic : IsPeriodic J
  fixed : FixedOn O J

theorem Allowed.add {O : Set ℝ} (hj : Allowed O J) (hv : Allowed O V) : Allowed O (J+V) :=
  ⟨hj.equivariant.add hv.equivariant, hj.periodic.add hv.periodic, fun u hu θ => by
    simp [hj.fixed u hu θ, hv.fixed u hu θ]⟩

theorem Allowed.metric_neg {O : Set ℝ} (hO : IsOpen O) (hv : Allowed O V)
    (hs : ContDiff ℝ ∞ V) : Compatible O (-metric V) := by
  constructor
  · intro p i
    simp only [Pi.neg_apply, metric_invariant hs hv.equivariant p i, mul_neg]
  · exact fun i u θ => congrArg Neg.neg (metric_periodic hv.periodic i u θ)
  · intro u hu i θ
    have he : V =ᶠ[𝓝 (u,θ)] (fun _ => 0) := by
      filter_upwards [(continuous_fst.tendsto (u,θ)).eventually (hO.eventually_mem hu)] with p hp
      exact hv.fixed p.1 hp p.2
    fin_cases i <;> simp [metric, du, da, he.fderiv_eq]

def StepBound (M a K : ℝ) : Prop :=
  ∀ (t : Input M) (s : ℝ), a ≤ t.A → 0 < s → t.A+s ≤ a+1 →
    SurfaceControl (t.A+s) (Real.exp (K/s) / 9) (linearInverse t.J t.H)

theorem correction_step {M a K ε s : ℝ} {O : Set ℝ}
    (hO : IsOpen O) (h : StepBound M a K) (ha : 1 ≤ a) (ha' : a ≤ A)
    (hs : 0 < s) (hup : A+s ≤ a+1) (hε : 0 < ε)
    (hJ : SurfaceControl A M J) (hg : Guard M J) (he : IsEquivariant J) (hp : IsPeriodic J)
    (hh : TensorControl A ε H) (hc : Compatible O H) :
    ∃ V : Surface, Allowed O V ∧ SurfaceControl (A+s) (Real.exp (K/s) * ε) V ∧
      metricVariation J V = H := by
  let x := 3*ε
  have hx : 0 < x := by unfold x; positivity
  have h₁ : TensorControl A 1 (x⁻¹ • H) := by
    refine (hh.smul x⁻¹ (ha.trans ha')).mono ?_
    rw [abs_of_pos (inv_pos.mpr hx)]
    unfold x
    field_simp
    exact le_rfl
  let t : Input M := ⟨A,J,x⁻¹ • H,hJ,hg,he,hp,hc.invariant.smul _,
    fun i => (hc.periodic i).smul _,h₁⟩
  let V := linearInverse t.J t.H
  have hV : SurfaceControl (A+s) (Real.exp (K/s)/9) V := h t s ha' hs hup
  have hH : ∀ i, ContDiff ℝ ∞ (t.H i) := fun i => (t.data i).smooth
  have hd := hg.det_ne
  have hn := hg.denominator_ne
  refine ⟨x • V, ⟨?_,?_,?_⟩,?_,?_⟩
  · exact (linearInverse_equivariant hJ.smooth hH hd hn he t.invariant).smul x
  · exact (linearInverse_periodic hJ.smooth hH hd hn he t.invariant hp t.periodicH).smul x
  · intro u hu θ
    have hz : ∀ᶠ v in 𝓝 u, ∀ i θ, t.H i (v,θ) = 0 := by
      filter_upwards [hO.eventually_mem hu] with v hv i θ
      change x⁻¹ * H i (v,θ) = 0
      rw [hc.vanishes v hv, mul_zero]
    rw [Pi.smul_apply, show V (u,θ) = 0 from linearInverse_eq_zero_of_collar J hz θ, smul_zero]
  · refine (hV.smul x (by linarith)).mono ?_
    rw [abs_of_pos hx]
    unfold x
    exact le_of_eq (by ring)
  · rw [metricVariation_smul hJ.smooth hV.smooth x,
      show metricVariation J V = x⁻¹ • H from metricVariation_linearInverse hJ.smooth hH hd hn]
    exact smul_inv_smul₀ hx.ne' H

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Limits
section
noncomputable section
open scoped ContDiff

namespace HyperbolicSpace.Annulus

variable {A : ℝ} {C : ℕ → ℝ} {f : ℕ → Scalar}

theorem summable_pd (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) (p : Plane) : Summable (fun n => pd l (f n) p) := by
  refine .of_norm_bounded (hc.mul_right (wt A l.length)) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact (hf n).bound l p

private def planeLinear (u v : ℝ) : Plane →L[ℝ] ℝ :=
  u • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem planeLinear_norm (u v : ℝ) : ‖planeLinear u v‖ ≤ |u| + |v| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))

private theorem planeLinear_eq (L : Plane →L[ℝ] ℝ) :
    L = planeLinear (L (dir false)) (L (dir true)) := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = x.1 • dir false + x.2 • dir true := by
    ext <;> simp [dir]
  calc
    L x = L (x.1 • dir false + x.2 • dir true) := congrArg L hx
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      change x.1 * L (dir false) + x.2 * L (dir true) =
        L (dir false) * x.1 + L (dir true) * x.2
      ring

private theorem hasFDerivAt_pd {g : Scalar} (hg : ContDiff ℝ ∞ g)
    (l : List Bool) (p : Plane) :
    HasFDerivAt (pd l g)
      (planeLinear (pd (l ++ [false]) g p) (pd (l ++ [true]) g p)) p := by
  rw [pd_append, pd_append]
  have hd := ((pd_smooth hg l).differentiable (by simp) p).hasFDerivAt
  rw [planeLinear_eq (fderiv ℝ (pd l g) p)] at hd
  exact hd

private theorem hasFDerivAt_pd_series (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) (p : Plane) :
    HasFDerivAt (fun x => ∑' n, pd l (f n) x)
      (planeLinear (∑' n, pd (l ++ [false]) (f n) p)
        (∑' n, pd (l ++ [true]) (f n) p)) p := by
  have hu := hc.mul_right (wt A (l.length + 1))
  have hd := hasFDerivAt_tsum (hu.add hu)
    (fun n x => hasFDerivAt_pd (hf n).smooth l x)
    (fun n x => (planeLinear_norm _ _).trans (add_le_add
      (by simpa using (hf n).bound (l ++ [false]) x)
      (by simpa using (hf n).bound (l ++ [true]) x)))
    (summable_pd hc hf l p) p
  have h₁ := summable_pd hc hf (l ++ [false]) p
  have h₂ := summable_pd hc hf (l ++ [true]) p
  unfold planeLinear at hd ⊢
  rw [(h₁.smul_const _).tsum_add (h₂.smul_const _), h₁.tsum_smul_const,
    h₂.tsum_smul_const] at hd
  exact hd

theorem pd_tsum (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) (p : Plane) :
    pd l (fun x => ∑' n, f n x) p = ∑' n, pd l (f n) p := by
  induction l using List.reverseRecOn generalizing p with
  | nil => rfl
  | append_singleton l i ih =>
    have he : pd l (fun x => ∑' n, f n x) = fun x => ∑' n, pd l (f n) x := funext ih
    rw [pd_append, he]
    change fderiv ℝ (fun x => ∑' n, pd l (f n) x) p (dir i) = _
    rw [(hasFDerivAt_pd_series hc hf l p).fderiv]
    cases i <;> simp [planeLinear, dir]

private theorem smooth_pd_series (hc : Summable C) (hf : ∀ n, Control A (C n) (f n))
    (l : List Bool) : ContDiff ℝ ∞ (fun x => ∑' n, pd l (f n) x) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing l with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p =>
      (hasFDerivAt_pd_series hc hf l p).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hasFDerivAt_pd_series hc hf l p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∑' n, pd l (f n) x) =
      fun x => planeLinear (∑' n, pd (l ++ [false]) (f n) x)
        (∑' n, pd (l ++ [true]) (f n) x) from
      funext fun x => (hasFDerivAt_pd_series hc hf l x).fderiv]
    exact ((ih (l ++ [false])).smul contDiff_const).add
      ((ih (l ++ [true])).smul contDiff_const)

theorem control_tsum (hc : Summable C) (hf : ∀ n, Control A (C n) (f n)) :
    Control A (∑' n, C n) (fun p => ∑' n, f n p) := by
  refine ⟨tsum_nonneg fun n => (hf n).nonneg, smooth_pd_series hc hf [], ?_⟩
  intro l p
  rw [pd_tsum hc hf, ← Real.norm_eq_abs, ← tsum_mul_right]
  have hn := (summable_pd hc hf l p).norm
  refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum ?_ (hc.mul_right _))
  intro n
  rw [Real.norm_eq_abs]
  exact (hf n).bound l p

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.LimitMetric
section
noncomputable section
open scoped ContDiff Matrix Topology
open Filter

namespace HyperbolicSpace.Annulus

variable {A : ℝ} {C : ℕ → ℝ} {V : ℕ → Surface} {J : Surface} {G : Tensor}

theorem smooth_series (hc : Summable C) (hv : ∀ n, SurfaceControl A (C n) (V n)) :
    ContDiff ℝ ∞ (fun p i => ∑' n, V n p i) := by
  apply contDiff_pi.mpr
  intro i
  have h (n : ℕ) : Control A (C n) (fun x => V n x i) := hv n i [] (by decide)
  exact (control_tsum hc h).smooth

private theorem tendsto_dot {U W : ℕ → Vec} {u w : Vec}
    (hu : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (u i)))
    (hw : ∀ i, Tendsto (fun n => W n i) atTop (𝓝 (w i))) :
    Tendsto (fun n => U n ⬝ᵥ W n) atTop (𝓝 (u ⬝ᵥ w)) := by
  unfold dotProduct
  exact tendsto_finsetSum _ (fun i _ => (hu i).mul (hw i))

theorem metric_limit (hJ : ContDiff ℝ ∞ J) (hc : Summable C)
    (hv : ∀ n, SurfaceControl A (C n) (V n))
    (h : ∀ i p, Tendsto (fun n : ℕ => metric (J + ∑ k ∈ Finset.range n, V k) i p)
      atTop (𝓝 (G i p))) :
    metric (J + fun p i => ∑' n, V n p i) = G := by
  let F (n : ℕ) : Surface := J + ∑ k ∈ Finset.range n, V k
  let H : Surface := J + fun p i => ∑' n, V n p i
  have h₀ : F 0 = J := by simp [F]
  have hs (n : ℕ) : F (n + 1) = F n + V n := by simp [F, Finset.sum_range_succ, add_assoc]
  have hf (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    induction n with
    | zero => rw [h₀]; exact hJ
    | succ n ih => rw [hs]; exact ih.add (hv n).smooth
  have hH : ContDiff ℝ ∞ H := hJ.add (smooth_series hc hv)
  funext j p
  have hd (i : Fin 4) (b : Bool) :
      Tendsto (fun n => diff b (fun x => F n x i) p) atTop
        (𝓝 (diff b (fun x => H x i) p)) := by
    have hv' (k : ℕ) : Control A (C k) (fun x => V k x i) := hv k i [] (by decide)
    have hpart (n : ℕ) : diff b (fun x => F n x i) p =
        diff b (fun x => J x i) p + ∑ k ∈ Finset.range n, pd [b] (fun x => V k x i) p := by
      induction n with
      | zero => simp [h₀]
      | succ n ih =>
        have he : (fun x => F (n + 1) x i) = (fun x => F n x i) + (fun x => V n x i) := by
          rw [hs]; rfl
        rw [he, diff_add (contDiff_pi.mp (hf n) i) (hv' n).smooth, Pi.add_apply,
          ih, Finset.sum_range_succ, add_assoc]
        rfl
    have hlim : diff b (fun x => H x i) p =
        diff b (fun x => J x i) p + ∑' k, pd [b] (fun x => V k x i) p := by
      change diff b ((fun x => J x i) + (fun x => ∑' k, V k x i)) p = _
      rw [diff_add (contDiff_pi.mp hJ i) (control_tsum hc hv').smooth, Pi.add_apply]
      exact congrArg (diff b (fun x => J x i) p + ·) (pd_tsum hc hv' [b] p)
    simp_rw [hpart, hlim]
    exact tendsto_const_nhds.add (summable_pd hc hv' [b] p).hasSum.tendsto_sum_nat
  have hu (i : Fin 4) : Tendsto (fun n => du (F n) p i) atTop (𝓝 (du H p i)) := by
    simp_rw [fun n => du_apply (hf n) p i, du_apply hH p i]
    exact hd i false
  have ha (i : Fin 4) : Tendsto (fun n => da (F n) p i) atTop (𝓝 (da H p i)) := by
    simp_rw [fun n => da_apply (hf n) p i, da_apply hH p i]
    exact hd i true
  suffices hmetric : Tendsto (fun n => metric (F n) j p) atTop (𝓝 (metric H j p)) from
    tendsto_nhds_unique hmetric (h j p)
  fin_cases j
  · exact tendsto_dot hu hu
  · exact tendsto_dot hu ha
  · exact tendsto_dot ha ha

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Newton
section
noncomputable section
open Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Annulus

theorem allowed_zero (O : Set ℝ) : Allowed O 0 := by
  exact ⟨fun p i => by simp, fun u θ => rfl, fun u hu θ => rfl⟩

structure Scheme (M a K δ : ℝ) (O : Set ℝ) (J : Surface) (G : Tensor) where
  schedule : Schedule a K δ
  openSet : IsOpen O
  scale_one : 1 ≤ a
  nonneg : 0 ≤ K
  small : δ ≤ M
  initial : SurfaceControl a M J
  equivariant : IsEquivariant J
  periodic : IsPeriodic J
  stable : ∀ B V, SurfaceControl B δ V → Guard (2*M) (J+V)
  estimate : StepBound (2*M) a K
  error : TensorControl a (schedule.error 0) (G - metric J)
  compatible : Compatible O (G - metric J)

namespace Scheme

variable {M a K δ : ℝ} {O : Set ℝ} {J : Surface} {G : Tensor}
    (S : Scheme M a K δ O J G)

structure Valid (n : ℕ) (W : Surface) : Prop where
  allowed : Allowed O W
  control : SurfaceControl (S.schedule.scale n) (∑ k ∈ Finset.range n, S.schedule.size k) W
  error : TensorControl (S.schedule.scale n) (S.schedule.error n) (G - metric (J+W))
  compatible : Compatible O (G - metric (J+W))

theorem start : S.Valid 0 0 := by
  refine ⟨allowed_zero O, ?_, ?_, ?_⟩
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact surfaceControl_zero _
  · simpa only [S.schedule.start, add_zero] using S.error
  · simpa only [add_zero] using S.compatible

theorem step {n : ℕ} {W : Surface} (hw : S.Valid n W) :
    ∃ V : Surface, S.Valid (n+1) (W+V) ∧ Allowed O V ∧
      SurfaceControl (S.schedule.scale (n+1)) (S.schedule.size n) V := by
  have hw₀ := hw.control.mono
    ((S.schedule.summable.sum_le_tsum _ (fun i _ => S.schedule.nonneg i)).trans S.schedule.small)
  have hj := ((S.initial.raise (S.schedule.lower n)).add hw₀).mono
    (show M + δ ≤ 2*M by linarith [S.small])
  have hs := S.schedule.step n
  obtain ⟨V,hv,hv₀,he⟩ := correction_step S.openSet S.estimate S.scale_one
    (S.schedule.lower n) (sub_pos.mpr hs) (by
      rw [add_sub_cancel]
      exact S.schedule.upper (n+1)) (S.schedule.pos n) hj (S.stable _ _ hw₀)
    (S.equivariant.add hw.allowed.equivariant) (S.periodic.add hw.allowed.periodic)
    hw.error hw.compatible
  rw [add_sub_cancel] at hv₀
  have hv₁ := hv₀.mono (S.schedule.cost n)
  have e : G - metric (J+(W+V)) = -metric V := by
    rw [← add_assoc, metric_add hj.smooth hv₁.smooth, he]
    abel
  refine ⟨V, ⟨hw.allowed.add hv, ?_, ?_, ?_⟩, hv, hv₁⟩
  · rw [Finset.sum_range_succ]
    exact (hw.control.raise hs.le).add hv₁
  · rw [e]
    exact (metric_control (S.scale_one.trans (S.schedule.lower _)) hv₁).neg.mono
      (S.schedule.quadratic n)
  · rw [e]
    exact hv.metric_neg S.openSet hv₁.smooth

theorem corrections :
    ∃ V : ℕ → Surface, (∀ n, S.Valid n (∑ k ∈ Finset.range n, V k)) ∧
      (∀ n, Allowed O (V n)) ∧ (∀ n, SurfaceControl (a+1) (S.schedule.size n) (V n)) := by
  let T (n : ℕ) := {W : Surface // S.Valid n W}
  let inc (n : ℕ) (w : T n) := (S.step w.property).choose
  let advance (n : ℕ) (w : T n) : T (n+1) :=
    ⟨w.val + inc n w, (S.step w.property).choose_spec.1⟩
  let W : ∀ n, T n := Nat.rec (motive := T) ⟨0, S.start⟩ advance
  let V := fun n => inc n (W n)
  have he (n) : ∑ k ∈ Finset.range n, V k = (W n).val := by
    induction n with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
    | succ n ih => rw [Finset.sum_range_succ, ih]
  refine ⟨V, fun n => ?_, fun n => (S.step (W n).property).choose_spec.2.1,
    fun n => (S.step (W n).property).choose_spec.2.2.raise (S.schedule.upper _)⟩
  rw [he]
  exact (W n).property

include S in
theorem solve :
    ∃ V : Surface, ContDiff ℝ ∞ V ∧ Allowed O V ∧ metric (J+V) = G := by
  obtain ⟨V,hv,hv₀,hv₁⟩ := S.corrections
  have hs := S.schedule.summable
  refine ⟨_, smooth_series hs hv₁, ⟨?_,?_,?_⟩, metric_limit S.initial.smooth hs hv₁ ?_⟩
  · intro p i
    dsimp only
    simp_rw [fun n => (hv₀ n).equivariant p i]
    rw [tsum_mul_left]
  · intro u θ
    funext i
    exact tsum_congr fun n => congrFun ((hv₀ n).periodic u θ) i
  · intro u hu θ
    funext i
    simp only [fun n => (hv₀ n).fixed u hu θ, Pi.zero_apply, tsum_zero]
  · intro i p
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs.tendsto_atTop_zero
    rw [dist_comm, Real.dist_eq]
    have h := ((hv n).error i).val p
    have hg := sub_pos.mpr (S.schedule.step n)
    exact h.trans ((le_mul_of_one_le_left (S.schedule.pos n).le
      (Real.one_le_exp_iff.mpr (div_nonneg S.nonneg hg.le))).trans (S.schedule.cost n))

end Scheme

theorem relative_correction (A M : ℝ) (hM : 1 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (J : Surface) (G : Tensor) (O : Set ℝ), IsOpen O →
      SurfaceControl A M J → Guard M J → IsEquivariant J → IsPeriodic J →
      TensorControl A ε (G - metric J) → Compatible O (G - metric J) →
      ∃ V : Surface, ContDiff ℝ ∞ V ∧ Allowed O V ∧ metric (J+V) = G := by
  obtain ⟨δ,hδ,hstable⟩ := guard_stable M hM
  obtain ⟨a,K,ha,hA,hK,hstep⟩ := inverse_estimate (2*M) (by linarith) A
  obtain ⟨s⟩ := schedule_exists a K (min δ M) hK (lt_min hδ (by linarith))
  refine ⟨s.error 0,s.pos 0,?_⟩
  intro J G O hO hJ hg he hp hH hc
  let S : Scheme M a K (min δ M) O J G :=
    ⟨s,hO,ha,hK,min_le_right _ _,hJ.raise hA,he,hp,
      fun B V hv => hstable A B J V hJ hg (hv.mono (min_le_left _ _)),
      hstep,fun i => (hH i).raise hA,hc⟩
  exact S.solve

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Small
section
noncomputable section
open Filter
open scoped ContDiff Matrix

namespace HyperbolicSpace.Annulus

variable {ι : Type} {L : Filter ι} {f g : ι → Scalar}

structure SmallFamily (L : Filter ι) (f : ι → Scalar) : Prop where
  controlled : Controlled L f
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ p, |f t p| ≤ ε

theorem SmallFamily.congr (hf : SmallFamily L f) (he : f =ᶠ[L] g) : SmallFamily L g :=
  ⟨hf.controlled.congr he, fun ε heps => ((hf.small ε heps).and he).mono fun _ h => h.2 ▸ h.1⟩

theorem SmallFamily.add (hf : SmallFamily L f) (hg : SmallFamily L g) :
    SmallFamily L (fun t p => f t p + g t p) := by
  refine ⟨hf.controlled.add hg.controlled, fun ε he => ?_⟩
  filter_upwards [hf.small (ε/2) (by positivity),hg.small (ε/2) (by positivity)] with t ht kt p
  exact (abs_add_le _ _).trans (by linarith [ht p,kt p])

theorem SmallFamily.neg (hf : SmallFamily L f) : SmallFamily L (fun t p => -f t p) :=
  ⟨hf.controlled.neg, fun ε he => (hf.small ε he).mono fun t ht p => by simpa using ht p⟩

theorem SmallFamily.sub (hf : SmallFamily L f) (hg : SmallFamily L g) :
    SmallFamily L (fun t p => f t p - g t p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem SmallFamily.mul (hf : SmallFamily L f) (hg : Controlled L g) :
    SmallFamily L (fun t p => f t p * g t p) := by
  refine ⟨hf.controlled.mul hg, fun ε he => ?_⟩
  obtain ⟨A,C,_,hc,h⟩ := hg
  have h₁ : 0 < C+1 := by linarith
  filter_upwards [hf.small (ε/(C+1)) (by positivity),h] with t ht kt p
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((kt.val p).trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg _)).trans ((le_div_iff₀ h₁).mp (ht p))

theorem SmallFamily.mul_left (hg : SmallFamily L g) (hf : Controlled L f) :
    SmallFamily L (fun t p => f t p * g t p) :=
  (hg.mul hf).congr (.of_forall fun _ => funext fun _ => mul_comm _ _)

theorem SmallFamily.diff (hf : SmallFamily L f) (i : Bool) :
    SmallFamily L (fun t => diff i (f t)) := by
  obtain ⟨A,C,h⟩ := hf.controlled.at_scale
  exact ⟨hf.controlled.diff i, pd_small h hf.small [i]⟩

theorem SmallFamily.pd (hf : SmallFamily L f) (l : List Bool) :
    SmallFamily L (fun t => pd l (f t)) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (hf.diff i)

theorem Controlled.pd (hf : Controlled L f) (l : List Bool) :
    Controlled L (fun t => pd l (f t)) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (hf.diff i)

theorem SmallFamily.at_scale (hf : SmallFamily L f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, Control A ε (f t) := by
  obtain ⟨A,C,hA,_,h⟩ := hf.controlled
  exact ⟨A+1,by positivity,control_small h hf.small⟩

theorem small_zero (L : Filter ι) : SmallFamily L (fun _ _ => 0) :=
  ⟨controlled_const _ _, fun ε h => .of_forall fun _ _ => by simpa using h.le⟩

variable {α : Type} [Finite α]

theorem controlled_common {F : α → ι → Scalar} (h : ∀ i, Controlled L (F i)) :
    ∃ A C : ℝ, ∀ᶠ t in L, ∀ i, Control A C (F i t) := by
  choose a c he using fun i => (h i).at_scale
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddAbove
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨A,C,eventually_all.mpr fun i => ?_⟩
  exact (he i).mono fun _ ht =>
    (ht.raise (hA (Set.mem_range_self i))).mono (hC (Set.mem_range_self i))

theorem small_common {F : α → ι → Scalar} (h : ∀ i, SmallFamily L (F i)) :
    ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, ∀ i, Control A ε (F i t) := by
  choose a _ he using fun i => (h i).at_scale
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddAbove
  refine ⟨A,fun ε hε => eventually_all.mpr fun i => ?_⟩
  exact (he i ε hε).mono fun _ ht => ht.raise (hA (Set.mem_range_self i))

variable {J V : ι → Surface} {H : ι → Tensor}

def ControlledSurface (L : Filter ι) (J : ι → Surface) : Prop :=
  ∀ i, Controlled L (fun t p => J t p i)

def SmallSurface (L : Filter ι) (J : ι → Surface) : Prop :=
  ∀ i, SmallFamily L (fun t p => J t p i)

def SmallTensor (L : Filter ι) (H : ι → Tensor) : Prop :=
  ∀ i, SmallFamily L (fun t => H t i)

theorem ControlledSurface.bounds (hJ : ControlledSurface L J) :
    ∃ A C : ℝ, ∀ᶠ t in L, SurfaceControl A C (J t) := by
  let S := {l : List Bool | l.length ≤ 3}
  let _ : Finite S := (List.finite_length_le Bool 3).to_subtype
  obtain ⟨A,C,h⟩ := controlled_common (α := Fin 4 × S)
    (F := fun z t => pd z.2.val (fun p => J t p z.1))
    (fun z => (hJ z.1).pd z.2.val)
  exact ⟨A,C,h.mono fun _ ht i l hl => ht (i,⟨l,hl⟩)⟩

theorem SmallSurface.bounds (hJ : SmallSurface L J) :
    ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, SurfaceControl A ε (J t) := by
  let S := {l : List Bool | l.length ≤ 3}
  let _ : Finite S := (List.finite_length_le Bool 3).to_subtype
  obtain ⟨A,h⟩ := small_common (α := Fin 4 × S)
    (F := fun z t => pd z.2.val (fun p => J t p z.1))
    (fun z => (hJ z.1).pd z.2.val)
  exact ⟨A,fun ε hε => (h ε hε).mono fun _ ht i l hl => ht (i,⟨l,hl⟩)⟩

theorem SmallTensor.bounds (h : SmallTensor L H) :
    ∃ A : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in L, TensorControl A ε (H t) :=
  small_common (F := fun i t => H t i) h

theorem ControlledSurface.smooth (hJ : ControlledSurface L J) : ∀ᶠ t in L, ContDiff ℝ ∞ (J t) :=
  (eventually_all.mpr (fun i => (hJ i).smooth)).mono fun _ ht => contDiff_pi.mpr ht

theorem SmallSurface.controlled (hv : SmallSurface L V) : ControlledSurface L V :=
  fun i => (hv i).controlled

theorem SmallSurface.metric_error (hv : SmallSurface L V) (hj : ControlledSurface L J) :
    SmallTensor L (fun t => metric (J t + V t) - metric (J t)) := by
  obtain ⟨A,C,hJ⟩ := hj.bounds
  obtain ⟨B,hV⟩ := hv.bounds
  have hc : ∀ᶠ t in L, 0 ≤ C := hJ.mono fun _ ht => (ht 0 [] (by simp)).nonneg
  have hu : ControlledSurface L (fun t => J t + V t) :=
    fun i => (hj i).add (hv i).controlled
  obtain ⟨D,E,hU⟩ := hu.bounds
  intro i
  refine ⟨?_,fun ε he => ?_⟩
  · refine ⟨max (max D A) 1, 36*E^2 + 36*C^2, le_trans zero_le_one (le_max_right _ _),
      by positivity, ?_⟩
    filter_upwards [hJ,hU] with t ht kt
    exact (metric_control (le_max_right _ _) (kt.raise
      ((le_max_left _ A).trans (le_max_left _ _))) i).sub
      (metric_control (le_max_right _ _) (ht.raise
        ((le_max_right D _).trans (le_max_left _ _))) i)
  · let b := min 1 (ε / (8*(|C|+1)))
    have hb : 0 < b := by unfold b; positivity
    have hb₁ : b ≤ 1 := min_le_left _ _
    have hsmall := (le_div_iff₀ (by positivity : (0:ℝ) < 8*(|C|+1))).mp
      (show b ≤ ε / (8*(|C|+1)) from min_le_right _ _)
    filter_upwards [hJ,hV b hb,hc] with t ht kt hc' p
    have hdiff (x y v w : ℝ) (hx : |x| ≤ C) (hy : |y| ≤ C) (hv : |v| ≤ b) (hw : |w| ≤ b) :
        |(x+v)*(y+w)-x*y| ≤ ε/4 := by
      rw [show (x+v)*(y+w)-x*y = x*w+v*y+v*w by ring]
      refine (abs_add_le _ _).trans ?_
      apply (add_le_add (abs_add_le _ _) le_rfl).trans
      rw [abs_mul, abs_mul, abs_mul]
      rw [abs_of_nonneg hc'] at hsmall
      nlinarith [mul_le_mul hx hw (abs_nonneg _) hc',
        mul_le_mul hv hy (abs_nonneg _) hb.le, mul_le_mul hv hw (abs_nonneg _) hb.le]
    have hd : fderiv ℝ (J t + V t) p = fderiv ℝ (J t) p + fderiv ℝ (V t) p :=
      fderiv_add (ht.smooth.differentiable (by simp) p) (kt.smooth.differentiable (by simp) p)
    have hu (j : Fin 4) : |du (J t) p j| ≤ C := ht.frame_bound p 0 j
    have ha (j : Fin 4) : |da (J t) p j| ≤ C := ht.frame_bound p 1 j
    have hU' (j : Fin 4) : |du (V t) p j| ≤ b := kt.frame_bound p 0 j
    have hA' (j : Fin 4) : |da (V t) p j| ≤ b := kt.frame_bound p 1 j
    have e₁ : du (J t+V t) p = du (J t) p + du (V t) p := by rw [du,hd]; rfl
    have e₂ : da (J t+V t) p = da (J t) p + da (V t) p := by rw [da,hd]; rfl
    have hd' {x y v w : Vec} (hx : ∀ j, |x j| ≤ C) (hy : ∀ j, |y j| ≤ C)
        (hv : ∀ j, |v j| ≤ b) (hw : ∀ j, |w j| ≤ b) :
        |(x+v) ⬝ᵥ (y+w) - x ⬝ᵥ y| ≤ ε := by
      unfold dotProduct
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j : Fin 4, ε/4 := Finset.sum_le_sum fun j _ => hdiff _ _ _ _ (hx j) (hy j) (hv j) (hw j)
        _ = ε := by simp; ring
    fin_cases i
    · change |du (J t+V t) p ⬝ᵥ du (J t+V t) p - du (J t) p ⬝ᵥ du (J t) p| ≤ ε
      rw [e₁]
      exact hd' hu hu hU' hU'
    · change |du (J t+V t) p ⬝ᵥ da (J t+V t) p - du (J t) p ⬝ᵥ da (J t) p| ≤ ε
      rw [e₁,e₂]
      exact hd' hu ha hU' hA'
    · change |da (J t+V t) p ⬝ᵥ da (J t+V t) p - da (J t) p ⬝ᵥ da (J t) p| ≤ ε
      rw [e₂]
      exact hd' ha ha hA' hA'

theorem Guard.mono {M N : ℝ} {j : Surface} (hg : Guard M j) (h : M ≤ N) : Guard N j :=
  fun p => ⟨(hg p).1.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)),
    (hg p).2.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

theorem family_correction {M : ℝ} {G : ι → Tensor} {O : ι → Set ℝ}
    (hj : ControlledSurface L J) (hv : SmallSurface L V)
    (hg : ∀ᶠ t in L, Guard M (J t))
    (hh : SmallTensor L (fun t => G t - metric (J t)))
    (hc : ∀ᶠ t in L, IsOpen (O t) ∧ IsEquivariant (J t + V t) ∧ IsPeriodic (J t + V t) ∧
      Compatible (O t) (G t - metric (J t+V t))) :
    ∀ᶠ t in L, ∃ F : Surface, ContDiff ℝ ∞ F ∧ IsPeriodic F ∧ metric F = G t ∧
      ∀ u ∈ O t, ∀ θ, F (u,θ) = (J t + V t) (u,θ) := by
  have herr : SmallTensor L (fun t => G t - metric (J t+V t)) := by
    intro i
    apply ((hh i).sub (hv.metric_error hj i)).congr
    exact .of_forall fun _ => funext fun _ => by simp only [Pi.sub_apply]; ring
  obtain ⟨A,C,hJ⟩ := hj.bounds
  obtain ⟨B,hV⟩ := hv.bounds
  obtain ⟨D,hD⟩ := herr.bounds
  let N := max (max C M) 1
  have hn : 1 ≤ N := le_max_right _ _
  have hC : C ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hM : M ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨δ,hδ,hd⟩ := guard_stable N hn
  let a := max A (max B D)
  obtain ⟨ε,hε,h⟩ := relative_correction a (2*N) (by linarith)
  filter_upwards [hc,hJ,hV (min 1 δ) (lt_min zero_lt_one hδ),hD ε hε,hg]
    with t hct hjt hvt hdt hgt
  have hs := hd A B _ _ (hjt.mono hC) (hgt.mono hM) (hvt.mono (min_le_right _ _))
  have h₁ := hjt.raise (show A ≤ a from le_max_left _ _)
  have h₂ := hvt.raise (show B ≤ a from (le_max_left B D).trans (le_max_right _ _))
  have h₃ : TensorControl a ε (G t - metric (J t+V t)) :=
    fun i => (hdt i).raise ((le_max_right B D).trans (le_max_right _ _))
  have h₄ := (h₁.add h₂).mono (show C + min 1 δ ≤ 2*N by linarith [min_le_left 1 δ])
  obtain ⟨W,hw,hw',heq⟩ := h _ _ _ hct.1 h₄ hs hct.2.1 hct.2.2.1 h₃ hct.2.2.2
  exact ⟨_, h₄.smooth.add hw, hct.2.2.1.add hw'.periodic, heq,
    fun u hu θ => by rw [Pi.add_apply, hw'.fixed u hu θ, add_zero]⟩

end HyperbolicSpace.Annulus
end
end

-- HyperbolicSpace.Warp
section
noncomputable section
open Filter Set
open scoped ContDiff Real Topology Matrix

namespace HyperbolicSpace.Warp

open Annulus Ribbon Blocks

abbrev Param := ℝ × ℝ

def regime : Filter Param := (atTop : Filter ℝ).curry (𝓝[>] 0)

def width (t : Param) := 3*t.1

def path (t : Param) (u : ℝ) := (π/2) * Real.smoothTransition (t.1⁻¹ * u + (-1))

def collars (t : Param) : Set ℝ := Ioo (-1) 1 ∪ Ioo (width t - 1) (width t + 1)

def exponent (t : Param) : ℝ → ℝ := radial (width t) (fun _ => t.2)

def w (t : Param) (u : ℝ) := Real.exp (exponent t u)

def ratio (l : ℝ) := Real.cos l ^ 2 + Real.sin l ^ 2 / 9

def radicand (B : ℝ) (t : Param) (u : ℝ) :=
  1 - (B + ratio (path t u)) * t.2^2 * w t u ^ 2

def speedChange (B : ℝ) (t : Param) (u : ℝ) := Real.sqrt (radicand B t u) - 1

def displacement (B : ℝ) (f : ℝ → ℝ) (t : Param) :=
  radial (width t) (fun u => speedChange B t u * f u)

def initial (δ : ℝ) (t : Param) := slow δ (path t)

def adjust (B δ : ℝ) (t : Param) (p : Plane) : Vec :=
  join4 ((w t p.1 - 1) • gamma (path t p.1) p.2 +
    displacement B (h₁ δ) t p.1 • binormal (path t p.1) p.2)
    (displacement B (z₁ δ) t p.1)

def phase (δ : ℝ) (t : Param) := angle δ (path t)

def target (B δ : ℝ) (t : Param) : Tensor :=
  ![fun p => (1 - B*t.2^2*w t p.1^2) + w t p.1^2 * du (phase δ t) p ^ 2,
    fun p => w t p.1^2 * du (phase δ t) p * da (phase δ t) p,
    fun p => w t p.1^2 * da (phase δ t) p ^ 2]

theorem eventually_width : ∀ᶠ t in regime, 2 ≤ t.1 ∧ 0 < width t := by
  rw [regime, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with T hT
  exact .of_forall fun _ => ⟨hT, by unfold width; dsimp; linarith⟩

theorem path_smooth (t : Param) : ContDiff ℝ ∞ (path t) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem path_range (t : Param) (u : ℝ) : path t u ∈ Icc (0:ℝ) (π/2) :=
  ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

theorem controlled_path : Controlled regime (fun t p => path t p.1) := by
  apply (controlled_const regime (π/2)).mul
  apply controlled_transition (L := regime) (fun t => t.1⁻¹) (fun _ => -1)
  filter_upwards [eventually_width] with t ht
  rw [abs_of_pos (inv_pos.mpr (by linarith [ht.1] : 0 < t.1))]
  exact inv_le_one_of_one_le₀ (by linarith [ht.1])

theorem exponent_eq {t : Param} {u : ℝ} (hu : u ∈ Icc (-1) (width t+1)) (hU : 0 < width t) :
    exponent t u = t.2 * u := by
  unfold exponent radial
  have h₀ : (0:ℝ) ∈ Icc (-1) (width t+1) := ⟨by norm_num,by linarith⟩
  have h : Set.uIcc 0 u ⊆ Icc (-1) (width t+1) :=
    uIcc_subset_Icc h₀ hu
  rw [intervalIntegral.integral_congr (g := fun _ => t.2)
    (fun v hv => by rw [window_one (h hv), one_mul])]
  simp [mul_comm]

end HyperbolicSpace.Warp
end
end

-- HyperbolicSpace.WarpBounds
section
noncomputable section
open Filter Set
open scoped ContDiff Real Topology Matrix
namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

theorem epsilon_small (K ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in regime, (width t + 4) * (|t.2| * K) ≤ ε := by
  rw [regime, eventually_curry_iff]
  apply Eventually.of_forall
  intro T
  have h : Continuous (fun x : ℝ => (3*T+4) * (|x| * K)) := by fun_prop
  have hev : ∀ᶠ y in 𝓝 ((3*T+4)*(|(0:ℝ)| * K)), y ≤ ε := ge_mem_nhds (by simpa using he)
  exact ((h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).eventually hev

theorem epsilon : SmallFamily regime (fun t _ => t.2) := by
  have h (e : ℝ) (he : 0 < e) : ∀ᶠ t in regime, |t.2| ≤ e := by
    rw [regime, eventually_curry_iff]
    exact .of_forall fun _ => (continuous_abs.continuousAt.tendsto
      (x := (0:ℝ)) |>.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (by simpa))
  exact ⟨controlled_param (h 1 zero_lt_one), fun e he => (h e he).mono fun _ ht _ => ht⟩

theorem small_radial {f : Param → ℝ → ℝ} {K : ℝ}
    (hf : Controlled regime (fun t p => f t p.1))
    (hb : ∀ᶠ t in regime, ∀ u, |f t u| ≤ |t.2| * K) :
    SmallFamily regime (fun t p => radial (width t) (f t) p.1) := by
  have h (e : ℝ) (he : 0 < e) :
      ∀ᶠ t in regime, ∀ u, |radial (width t) (f t) u| ≤ e := by
    filter_upwards [eventually_width,hb,epsilon_small K e he] with t hw ht hk u
    exact (radial_abs_le hw.2.le ht u).trans hk
  exact ⟨controlled_radial hf (h 1 zero_lt_one),fun e he =>
    (h e he).mono fun _ ht p => ht p.1⟩

theorem small_exponent : SmallFamily regime (fun t p => exponent t p.1) :=
  small_radial (f := fun t _ => t.2) (K := 1) epsilon.controlled
    (.of_forall fun _ _ => by simp)

theorem controlled_w : Controlled regime (fun t p => w t p.1) := small_exponent.controlled.exp

theorem small_w : SmallFamily regime (fun t p => w t p.1 - 1) := by
  refine ⟨controlled_w.sub (controlled_const _ 1), fun e he => ?_⟩
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := 0)) e he
  filter_upwards [small_exponent.small (δ/2) (by positivity)] with t ht p
  have hr := h (x := exponent t p.1) (by rw [Real.dist_eq, sub_zero]; linarith [ht p])
  simpa [Real.dist_eq, w] using hr.le

theorem ratio_controls (B : ℝ) :
    Controlled regime (fun t p => (B + ratio (path t p.1))*t.2*w t p.1 ^ 2) := by
  have h := controlled_path
  simp only [ratio, sq, div_eq_mul_inv]
  exact (((controlled_const _ B).add
    ((h.cos.mul h.cos).add ((h.sin.mul h.sin).mul (controlled_const _ 9⁻¹)))).mul
      epsilon.controlled).mul (controlled_w.mul controlled_w)

theorem radicand_eq (B : ℝ) (t : Param) (u : ℝ) :
    radicand B t u = 1 - t.2*((B + ratio (path t u))*t.2*w t u ^ 2) := by
  unfold radicand
  ring

theorem radicand_pos (B : ℝ) : ∀ᶠ t in regime, ∀ u, 1/2 ≤ radicand B t u := by
  filter_upwards [(epsilon.mul (ratio_controls B)).small (1/2) (by norm_num)] with t ht u
  rw [radicand_eq]
  linarith [(abs_le.mp (ht (u,0))).2]

theorem controlled_speedChange (B : ℝ) :
    Controlled regime (fun t p => speedChange B t p.1) := by
  have h : Controlled regime (fun t p => radicand B t p.1) :=
    ((controlled_const _ 1).sub (epsilon.controlled.mul (ratio_controls B))).congr
      (.of_forall fun t => funext fun p => (radicand_eq B t p.1).symm)
  exact (h.sqrt (by norm_num : (0:ℝ) < 1/2)
    ((radicand_pos B).mono fun _ ht p => ht p.1)).sub (controlled_const _ 1)

theorem abs_sqrt_sub {x : ℝ} (hx : 0 ≤ x) : |Real.sqrt x - 1| ≤ |1-x| := by
  calc
    _ ≤ |Real.sqrt x - 1| * |Real.sqrt x + 1| :=
      le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left
        (Real.sqrt_nonneg _)).trans (le_abs_self _))
    _ = _ := by rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hx, one_pow, abs_sub_comm]

theorem small_displacement (B : ℝ) {f : ℝ → ℝ}
    (hf : Controlled regime (fun _ p => f p.1)) :
    SmallFamily regime (fun t p => displacement B f t p.1) := by
  obtain ⟨A,C,h⟩ := ((ratio_controls B).mul hf).at_scale
  apply small_radial (f := fun t u => speedChange B t u * f u) (K := C)
    ((controlled_speedChange B).mul hf)
  filter_upwards [h, radicand_pos B] with t ht hr u
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (abs_sqrt_sub (by linarith [hr u] :
    0 ≤ radicand B t u)) (abs_nonneg (f u))).trans
  rw [radicand_eq, sub_sub_cancel, abs_mul, mul_assoc, ← abs_mul]
  exact mul_le_mul_of_nonneg_left (ht.val (u,0)) (abs_nonneg _)

theorem small_adjust (B δ : ℝ) : SmallSurface regime (adjust B δ) := by
  have h (j : Fin 3) := (small_w.mul (controlled_gamma controlled_path j)).add
    ((small_displacement B (controlled_h₁ δ)).mul (controlled_binormal controlled_path j))
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact small_displacement B (controlled_z₁ δ)

theorem controlled_initial (δ : ℝ) : ControlledSurface regime (initial δ) :=
  fun i => controlled_reference δ controlled_path i

theorem partial_radial {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (p : Plane) :
    diff false (fun q => f q.1) p = deriv f p.1 :=
  du_of_hasDerivAt (h.comp contDiff_fst) ((h.differentiable (by simp) p.1).hasDerivAt)

theorem transition_rate : ∃ K : ℝ, ∀ u, |deriv Real.smoothTransition u| ≤ K := by
  have h : Controlled (pure ()) (fun _ p => Real.smoothTransition p.1) := by
    simpa using controlled_transition (L := pure ()) (fun _ => 1) (fun _ => 0)
      (.of_forall fun _ => by norm_num)
  obtain ⟨A,C,hc⟩ := (h.diff false).at_scale
  obtain ⟨_,ht⟩ := hc.exists
  refine ⟨C,fun u => ?_⟩
  simpa only [partial_radial Real.smoothTransition.contDiff] using ht.val (u,0)

theorem path_deriv (t : Param) (u : ℝ) :
    deriv (path t) u = π/2 * (deriv Real.smoothTransition (t.1⁻¹*u + (-1)) * t.1⁻¹) := by
  have h := ((hasDerivAt_id' u).const_mul t.1⁻¹).add_const (-1)
  rw [mul_one] at h
  exact (((((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt).comp
    u h).const_mul (π/2)).deriv

theorem small_rate : SmallFamily regime (fun t p => deriv (path t) p.1) := by
  refine ⟨(controlled_path.diff false).congr (.of_forall fun t =>
    funext fun p => partial_radial (path_smooth t) p), fun e he => ?_⟩
  obtain ⟨K,hK⟩ := transition_rate
  rw [regime, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (π/2*K/e)] with T hT heT
  have ht : 0 < T := by linarith
  refine .of_forall fun x p => ?_
  rw [path_deriv, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < π/2)]
  change π/2 * (_ * |T⁻¹|) ≤ e
  rw [abs_of_pos (inv_pos.mpr ht), ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left (hK _) (by positivity : 0 ≤ π/2)).trans
    (by rw [mul_comm e]; exact (div_le_iff₀ he).mp heT)

theorem path_rates (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t in regime, ∀ u, |deriv (path t) u| ≤ c ∧ |deriv (deriv (path t)) u| ≤ c := by
  filter_upwards [small_rate.small c hc, (small_rate.diff false).small c hc] with t ht kt u
  refine ⟨ht (u,0),?_⟩
  have hs : ContDiff ℝ ∞ (deriv (path t)) := (contDiff_infty_iff_deriv.mp (path_smooth t)).2
  simpa only [partial_radial hs] using kt (u,0)

theorem controlled_phase (δ : ℝ) (i : Bool) :
    Controlled regime (fun t => diff i (phase δ t)) := by
  have hs := controlled_angle_shift δ controlled_path
  apply ((controlled_const _ (dir i).2).add (hs.diff i)).congr
  filter_upwards [hs.smooth] with t ht
  change _ = diff i (Prod.snd + (fun p : Plane => h δ p.1 * pitch (path t p.1) p.2))
  rw [diff_add contDiff_snd ht]
  funext p
  simp only [Pi.add_apply,diff, fderiv_snd]
  rfl

def flat (δ : ℝ) (t : Param) : Tensor :=
  ![fun p => 1 + du (phase δ t) p ^ 2, fun p => du (phase δ t) p * da (phase δ t) p,
    fun p => da (phase δ t) p ^ 2]

theorem controlled_flat (δ : ℝ) (i : Fin 3) :
    Controlled regime (fun t => flat δ t i) := by
  have hu := controlled_phase δ false
  have ha := controlled_phase δ true
  unfold flat
  simp only [sq]
  fin_cases i
  · exact (controlled_const _ 1).add (hu.mul hu)
  · exact hu.mul ha
  · exact ha.mul ha

theorem controlled_initial_metric (δ : ℝ) (i : Fin 3) :
    Controlled regime (fun t => Annulus.metric (initial δ t) i) := by
  obtain ⟨A,C,hJ⟩ := (controlled_initial δ).bounds
  exact ⟨max A 1,36*C^2,le_trans zero_le_one (le_max_right _ _),by positivity,
    hJ.mono fun _ ht => metric_control (le_max_right _ _) (ht.raise (le_max_left _ _)) i⟩

theorem flat_error {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    (∃ M, ∀ᶠ t in regime, Guard M (initial δ t)) ∧
    SmallTensor regime (fun t => flat δ t - Annulus.metric (initial δ t)) := by
  obtain ⟨M,_,hm⟩ := slow_estimates hδ hD
  constructor
  · obtain ⟨c,hc,hr⟩ := hm 1 zero_lt_one
    exact ⟨M,(path_rates c hc).mono fun t ht => (hr _ (path_smooth t) (path_range t) ht).1⟩
  intro i
  refine ⟨(controlled_flat δ i).sub (controlled_initial_metric δ i),fun e he => ?_⟩
  obtain ⟨c,hc,hr⟩ := hm e he
  filter_upwards [path_rates c hc] with t ht p
  have h := (hr _ (path_smooth t) (path_range t) ht).2 p
  simp only [Pi.sub_apply]
  rw [abs_sub_comm]
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem warp_error (B δ : ℝ) :
    SmallTensor regime (fun t => target B δ t - flat δ t) := by
  have hu : Controlled regime (fun t => du (phase δ t)) := controlled_phase δ false
  have ha : Controlled regime (fun t => da (phase δ t)) := controlled_phase δ true
  have hw := small_w.mul (controlled_w.add (controlled_const _ 1))
  have hb := ((epsilon.mul epsilon.controlled).mul_left
    (controlled_const _ B)).mul (controlled_w.mul controlled_w)
  intro i
  fin_cases i
  · apply (hb.neg.add (hw.mul (hu.mul hu))).congr
    exact .of_forall fun t => funext fun p => by simp [target,flat]; ring
  · apply (hw.mul (hu.mul ha)).congr
    exact .of_forall fun t => funext fun p => by simp [target,flat]; ring
  · apply (hw.mul (ha.mul ha)).congr
    exact .of_forall fun t => funext fun p => by simp [target,flat]; ring

theorem target_error (B δ : ℝ)
    (hf : SmallTensor regime (fun t => flat δ t - Annulus.metric (initial δ t))) :
    SmallTensor regime (fun t => target B δ t - Annulus.metric (initial δ t)) := by
  intro i
  apply ((warp_error B δ i).add (hf i)).congr
  exact .of_forall fun t => funext fun p => by simp only [Pi.sub_apply]; ring

end HyperbolicSpace.Warp
end
end

-- HyperbolicSpace.Unshear
section
noncomputable section
open scoped ContDiff Topology Real
open HyperbolicSpace.Annulus

namespace HyperbolicSpace.Ribbon

variable {Θ : Plane → ℝ}

theorem hasDerivAt_parallel (hΘ : ContDiff ℝ ∞ Θ) (u t : ℝ) :
    HasDerivAt (fun s => Θ (u, s)) (da Θ (u, t)) t :=
  (hΘ.differentiable (by simp) (u,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id' t))

theorem strictMono_parallel (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (u : ℝ) :
    StrictMono (fun t => Θ (u, t)) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_parallel hΘ u)
    (fun t => lt_of_lt_of_le (by norm_num) (hD (u,t)))

theorem surjective_parallel (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (u : ℝ) :
    Function.Surjective (fun t => Θ (u, t)) := by
  let f := fun t : ℝ => Θ (u,t)
  have hd : ∀ t : ℝ, HasDerivAt f (da Θ (u,t)) t := hasDerivAt_parallel hΘ u
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : Monotone (fun t : ℝ => f t - (1/2) * t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => da Θ (u,t) - (1/2) * 1)
    · exact fun t => (hd t).sub ((hasDerivAt_id' t).const_mul (1/2))
    · intro t
      simpa using sub_nonneg.mpr (hD (u,t))
  intro y
  let R := 2 * |y - f 0|
  have hR : 0 ≤ R := by unfold R; positivity
  have hlo := hm (neg_nonpos.mpr hR)
  have hhi := hm hR
  have hy : y ∈ Set.Icc (f (-R)) (f R) := by
    dsimp only [R] at *
    constructor
    · linarith [neg_le_abs (y - f 0)]
    · linarith [le_abs_self (y - f 0)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self hR) hc.continuousOn hy
  exact ⟨x, hx⟩

theorem shear_bijective (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) :
    Function.Bijective (shear Θ) := by
  constructor
  · rintro ⟨u,t⟩ ⟨u',t'⟩ he
    obtain ⟨rfl, ht⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((strictMono_parallel hΘ hD u).injective ht)
  · rintro ⟨u,t⟩
    obtain ⟨s, hs⟩ := surjective_parallel hΘ hD u t
    exact ⟨(u,s), Prod.ext rfl hs⟩

theorem unshear_shear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    unshear Θ (shear Θ p) = p :=
  Function.leftInverse_invFun (shear_bijective hΘ hD).1 p

theorem shear_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    shear Θ (unshear Θ p) = p :=
  Function.rightInverse_invFun (shear_bijective hΘ hD).2 p

theorem unshear_fst (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    (unshear Θ p).1 = p.1 := by
  have he := congrArg Prod.fst (shear_unshear hΘ hD p)
  exact he

theorem theta_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) (p : Plane) :
    Θ (unshear Θ p) = p.2 := congrArg Prod.snd (shear_unshear hΘ hD p)

theorem unshear_fixed (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {p : Plane} (hp : Θ p = p.2) : unshear Θ p = p := by
  have he : shear Θ p = p := Prod.ext rfl hp
  exact (congrArg (unshear Θ) he.symm).trans (unshear_shear hΘ hD p)

theorem unshear_on_parallel (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {u : ℝ} (hu : ∀ t : ℝ, Θ (u,t) = t) (t : ℝ) : unshear Θ (u,t) = (u,t) :=
  unshear_fixed hΘ hD (hu t)

theorem unshear_commutes (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {A : Plane → Plane} (ha : ∀ p, shear Θ (A p) = A (shear Θ p)) (p : Plane) :
    unshear Θ (A p) = A (unshear Θ p) := by
  apply (shear_bijective hΘ hD).1
  rw [shear_unshear hΘ hD, ha, shear_unshear hΘ hD]

theorem unshear_shift (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hperiod : ∀ u t, Θ (u,t + 2 * π) = Θ (u,t) + 2 * π) (u t : ℝ) :
    unshear Θ (u,t + 2 * π) = (u,(unshear Θ (u,t)).2 + 2 * π) := by
  have hs := unshear_commutes hΘ hD (A := fun x => (x.1,x.2 + 2 * π))
    (fun x => Prod.ext rfl (hperiod x.1 x.2)) (u,t)
  simpa only [unshear_fst hΘ hD] using hs

theorem unshear_neg (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hodd : ∀ u t, Θ (u,-t) = -Θ (u,t)) (u t : ℝ) :
    unshear Θ (u,-t) = (u,-(unshear Θ (u,t)).2) := by
  have hs := unshear_commutes hΘ hD (A := fun x => (x.1,-x.2))
    (fun x => Prod.ext rfl (hodd x.1 x.2)) (u,t)
  simpa only [unshear_fst hΘ hD] using hs

theorem unshear_radial_shift (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    {c : ℝ} (hperiod : ∀ u t, Θ (u + c,t) = Θ (u,t)) (u t : ℝ) :
    unshear Θ (u + c,t) = (u + c,(unshear Θ (u,t)).2) := by
  have hs := unshear_commutes hΘ hD (A := fun x => (x.1 + c,x.2))
    (fun x => Prod.ext rfl (hperiod x.1 x.2)) (u,t)
  simpa only [unshear_fst hΘ hD] using hs

theorem periodic_comp_unshear {E : Type} {J : Plane → E}
    (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hperiod : ∀ u t, Θ (u,t + 2 * π) = Θ (u,t) + 2 * π)
    (hJ : ∀ u, Function.Periodic (fun t => J (u,t)) (2 * π)) (u : ℝ) :
    Function.Periodic (fun t => (J ∘ unshear Θ) (u,t)) (2 * π) := by
  intro t
  simp only [Function.comp_apply, unshear_shift hΘ hD hperiod]
  exact (hJ u (unshear Θ (u,t)).2).trans
    (congrArg J (Prod.ext (unshear_fst hΘ hD (u,t)).symm rfl))

theorem contDiff_shear (hΘ : ContDiff ℝ ∞ Θ) : ContDiff ℝ ∞ (shear Θ) :=
  contDiff_fst.prodMk hΘ

theorem fderiv_shear (hΘ : ContDiff ℝ ∞ Θ) (p v : Plane) :
    fderiv ℝ (shear Θ) p v = (v.1, fderiv ℝ Θ p v) := by
  have hd := hasFDerivAt_fst.prodMk (hΘ.differentiable (by simp) p).hasFDerivAt
  unfold shear
  rw [hd.fderiv]
  rfl

theorem fderiv_shear_injective (hΘ : ContDiff ℝ ∞ Θ) {p : Plane} (hD : da Θ p ≠ 0) :
    Function.Injective (fderiv ℝ (shear Θ) p) := by
  intro v w he
  rw [fderiv_shear hΘ, fderiv_shear hΘ] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  rw [fderiv_decompose, fderiv_decompose Θ p w, h1, add_right_inj,
    smul_eq_mul, smul_eq_mul] at h2
  exact Prod.ext h1 (mul_right_cancel₀ hD h2)

theorem contDiff_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) :
    ContDiff ℝ ∞ (unshear Θ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  obtain ⟨q,rfl⟩ := (shear_bijective hΘ hD).2 p
  have hs : ContDiffAt ℝ ∞ (shear Θ) q := (contDiff_shear hΘ).contDiffAt
  let L := (fderiv ℝ (shear Θ) q).toLinearMap
  have hi : Function.Injective L :=
    fderiv_shear_injective hΘ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hD q)).ne'
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (shear Θ) (e : Plane →L[ℝ] Plane) q :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  apply (hs.to_localInverse hd hn).congr_of_eventuallyEq
  exact (hs.hasStrictFDerivAt' hd hn).localInverse_unique (g := unshear Θ)
    (Filter.Eventually.of_forall (unshear_shear hΘ hD))

theorem fderiv_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (p v : Plane) :
    (fderiv ℝ (unshear Θ) p v).1 = v.1 ∧
    fderiv ℝ Θ (unshear Θ p) (fderiv ℝ (unshear Θ) p v) = v.2 := by
  have hs := (contDiff_shear hΘ).differentiable (by simp) (unshear Θ p)
  have hi := (contDiff_unshear hΘ hD).differentiable (by simp) p
  have he : shear Θ ∘ unshear Θ = id := funext (shear_unshear hΘ hD)
  have hd := fderiv_comp p hs hi
  rw [he, fderiv_id] at hd
  have hv : fderiv ℝ (shear Θ) (unshear Θ p) (fderiv ℝ (unshear Θ) p v) = v :=
    DFunLike.congr_fun hd.symm v
  rw [fderiv_shear hΘ] at hv
  have hv₁ := congrArg Prod.fst hv
  exact ⟨hv₁, congrArg Prod.snd hv⟩

section Metric

variable {J : Surface} {a b : ℝ → ℝ}

theorem metric_unshear_on_of_differentiableAt
    (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p) {s : Set ℝ}
    (hJ : ∀ p : Plane, p.1 ∈ s → DifferentiableAt ℝ J p)
    (hm : ∀ p : Plane, p.1 ∈ s → ∀ v w : Plane,
      fderiv ℝ J p v ⬝ᵥ fderiv ℝ J p w =
        a p.1 * v.1 * w.1 + b p.1 * fderiv ℝ Θ p v * fderiv ℝ Θ p w)
    (p : Plane) (hp : p.1 ∈ s) (v w : Plane) :
    fderiv ℝ (J ∘ unshear Θ) p v ⬝ᵥ fderiv ℝ (J ∘ unshear Θ) p w =
      a p.1 * v.1 * w.1 + b p.1 * v.2 * w.2 := by
  have hq : (unshear Θ p).1 ∈ s := by rw [unshear_fst hΘ hD]; exact hp
  have hi := (contDiff_unshear hΘ hD).differentiable (by simp) p
  rw [fderiv_comp p (hJ _ hq) hi, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hm _ hq, unshear_fst hΘ hD,
    (fderiv_unshear hΘ hD p v).1, (fderiv_unshear hΘ hD p w).1,
    (fderiv_unshear hΘ hD p v).2, (fderiv_unshear hΘ hD p w).2]

theorem metric_unshear_on (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hJ : ContDiff ℝ ∞ J) {s : Set ℝ}
    (hm : ∀ p : Plane, p.1 ∈ s → ∀ v w : Plane,
      fderiv ℝ J p v ⬝ᵥ fderiv ℝ J p w =
        a p.1 * v.1 * w.1 + b p.1 * fderiv ℝ Θ p v * fderiv ℝ Θ p w)
    (p : Plane) (hp : p.1 ∈ s) (v w : Plane) :
    fderiv ℝ (J ∘ unshear Θ) p v ⬝ᵥ fderiv ℝ (J ∘ unshear Θ) p w =
      a p.1 * v.1 * w.1 + b p.1 * v.2 * w.2 :=
  metric_unshear_on_of_differentiableAt hΘ hD
    (fun q _ => hJ.differentiable (by simp) q) hm p hp v w

theorem metric_unshear (hΘ : ContDiff ℝ ∞ Θ) (hD : ∀ p, 1 / 2 ≤ da Θ p)
    (hJ : ContDiff ℝ ∞ J)
    (hm : ∀ p v w : Plane, fderiv ℝ J p v ⬝ᵥ fderiv ℝ J p w =
        a p.1 * v.1 * w.1 + b p.1 * fderiv ℝ Θ p v * fderiv ℝ Θ p w)
    (p v w : Plane) :
    fderiv ℝ (J ∘ unshear Θ) p v ⬝ᵥ fderiv ℝ (J ∘ unshear Θ) p w =
      a p.1 * v.1 * w.1 + b p.1 * v.2 * w.2 :=
  metric_unshear_on hΘ hD hJ (s := Set.univ) (fun q _ => hm q) p (Set.mem_univ _) v w

end Metric

theorem unsheared_reference_metric {δ l : ℝ} (hδ : 0 < δ)
    (hD : ∀ p, 1 / 2 ≤ jac δ l p) (p v w : Plane) :
    fderiv ℝ (reference δ l ∘ unshear (theta δ l)) p v ⬝ᵥ
      fderiv ℝ (reference δ l ∘ unshear (theta δ l)) p w =
        v.1 * w.1 + v.2 * w.2 := by
  have ha : ∀ q, 1 / 2 ≤ da (theta δ l) q := by
    intro q
    rw [da_theta]
    exact hD q
  simpa only [one_mul] using metric_unshear (a := fun _ => 1) (b := fun _ => 1)
    (contDiff_theta δ l) ha (contDiff_reference δ l)
    (fun q x y => by simpa only [one_mul] using reference_metric hδ l q x y) p v w

end HyperbolicSpace.Ribbon
end
end

-- HyperbolicSpace.WarpEnds
section
noncomputable section
open Filter Set
open scoped ContDiff Real Topology Matrix

namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

variable {t : Param} {B δ u : ℝ} {k : ℕ}

private def side (t : Param) (k : ℕ) (u : ℝ) : Prop :=
  (k = 0 ∧ u ∈ Ioo (-1) 1) ∨ (k = 1 ∧ u ∈ Ioo (width t - 1) (width t + 1))

private theorem side.mem (hu : side t k u) : u ∈ collars t :=
  hu.imp And.right And.right

private theorem side.near (hu : side t k u) : ∀ᶠ v in 𝓝 u, side t k v := by
  rcases hu with ⟨hk, h⟩ | ⟨hk, h⟩
  · filter_upwards [isOpen_Ioo.mem_nhds h] with v hv
    exact .inl ⟨hk, hv⟩
  · filter_upwards [isOpen_Ioo.mem_nhds h] with v hv
    exact .inr ⟨hk, hv⟩

private theorem side.in_window (hu : side t k u) (hT : 2 ≤ t.1) :
    u ∈ Icc (-1) (width t + 1) := by
  have hw : 0 < width t := by unfold width; linarith
  rcases hu with ⟨_, h₁, h₂⟩ | ⟨_, h₁, h₂⟩ <;> constructor <;> linarith

private theorem side.path_eq (hu : side t k u) (hT : 2 ≤ t.1) :
    (k = 0 ∧ path t u = 0) ∨ (k = 1 ∧ path t u = π / 2) := by
  have ht : 0 < t.1 := by linarith
  rcases hu with ⟨hk, _, h₂⟩ | ⟨hk, h₁, _⟩
  · have h : t.1⁻¹ * u ≤ 1 := (inv_mul_le_iff₀ ht).mpr (by linarith)
    left
    refine ⟨hk, ?_⟩
    rw [path, Real.smoothTransition.zero_of_nonpos (by linarith : t.1⁻¹ * u + -1 ≤ 0),
      mul_zero]
  · unfold width at h₁
    have h : 2 ≤ t.1⁻¹ * u := (le_inv_mul_iff₀ ht).mpr (by linarith)
    right
    refine ⟨hk, ?_⟩
    rw [path, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t.1⁻¹ * u + -1),
      mul_one]

private theorem side.weight (hu : side t k u) (hT : 2 ≤ t.1) :
    w t u = Real.exp (t.2 * u) := by
  rw [w, exponent_eq (hu.in_window hT) (by unfold width; linarith)]

private theorem side.phase_eq (hu : side t k u) (hT : 2 ≤ t.1) (δ θ : ℝ) :
    phase δ t (u, θ) = θ := by
  change theta δ (path t u) (u, θ) = _
  rcases hu.path_eq hT with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, theta_zero]
  · rw [h, theta_pi_div_two]

private theorem side.radicand_eq (hu : side t k u) (hT : 2 ≤ t.1) (B : ℝ) :
    radicand B t u = 1 - (B + ((1:ℝ)/3^k)^2) * t.2^2 * Real.exp (2*t.2*u) := by
  have hw : w t u ^ 2 = Real.exp (2*t.2*u) := by
    rw [hu.weight hT, mul_assoc 2, two_mul, Real.exp_add, sq]
  rw [radicand, hw]
  rcases hu.path_eq hT with ⟨hk, h⟩ | ⟨hk, h⟩ <;> norm_num [hk, h, ratio]

private def endH (B δ : ℝ) (t : Param) (k : ℕ) (u : ℝ) : ℝ :=
  (-1:ℝ)^k * (h δ u + displacement B (h₁ δ) t u)

private def endZ (B δ : ℝ) (t : Param) (u : ℝ) : ℝ :=
  z δ u + displacement B (z₁ δ) t u

private theorem side.seed_eq (hu : side t k u) (hT : 2 ≤ t.1) (B δ θ : ℝ) :
    (initial δ t + adjust B δ t) (u, θ) =
      circular t.2 k (endH B δ t k) (endZ B δ t) (u, θ) := by
  rcases hu.path_eq hT with ⟨hk, h⟩ | ⟨hk, h⟩
  · funext i
    fin_cases i <;> simp [initial, slow, adjust, hk, h, reference_zero, join4,
      gamma_zero, binormal_zero, circular, hu.weight hT, endH, endZ] <;> ring
  · funext i
    fin_cases i <;> simp [initial, slow, adjust, hk, h, reference_pi_div_two, join4,
      gamma_pi_div_two, binormal_pi_div_two, circular, hu.weight hT, endH, endZ] <;> ring

private theorem speedChange_continuous (B : ℝ) (t : Param) : Continuous (speedChange B t) := by
  have hw : Continuous (w t) :=
    (radial_smooth (width t) (contDiff_const (c := t.2))).continuous.rexp
  have hp := (path_smooth t).continuous
  unfold speedChange radicand ratio
  fun_prop

private theorem side.end_derivatives (hu : side t k u) (hT : 2 ≤ t.1) (hδ : 0 < δ) (B : ℝ) :
    HasDerivAt (endH B δ t k) ((-1:ℝ)^k * speed B t.2 k u * (-Real.sin (u/δ))) u ∧
    HasDerivAt (endZ B δ t) (speed B t.2 k u * Real.cos (u/δ)) u := by
  have hd (f : ℝ → ℝ) (hf : Continuous f) :
      HasDerivAt (displacement B f t) (speedChange B t u * f u) u :=
    radial_hasDerivAt_of_mem ((speedChange_continuous B t).mul hf) (hu.in_window hT)
  have he : speedChange B t u = speed B t.2 k u - 1 := by
    rw [speedChange, hu.radicand_eq hT, speed]
  constructor
  · have hh := ((hasDerivAt_h hδ u).add (hd (h₁ δ) (by unfold h₁; fun_prop))).const_mul
      ((-1:ℝ)^k)
    rw [he] at hh
    convert! hh using 1
    unfold h₁
    ring
  · have hz := (hasDerivAt_z hδ u).add (hd (z₁ δ) (by unfold z₁; fun_prop))
    rw [he] at hz
    convert! hz using 1
    unfold z₁
    ring

private theorem side.unshear_eq (hu : side t k u) (hT : 2 ≤ t.1) (δ θ : ℝ) :
    unshear (phase δ t) (u, θ) = (u, θ) := by
  have hex : ∃ q, shear (phase δ t) q = (u, θ) :=
    ⟨(u, θ), Prod.ext rfl (hu.phase_eq hT δ θ)⟩
  let q := unshear (phase δ t) (u, θ)
  have hy : shear (phase δ t) q = (u, θ) := Function.invFun_eq hex
  have he : q.1 = u := congrArg Prod.fst hy
  have hq : side t k q.1 := he.symm ▸ hu
  have hfix : shear (phase δ t) q = q := Prod.ext rfl (hq.phase_eq hT δ q.2)
  exact hfix.symm.trans hy

private theorem side.coreEnd (hu : side t k u) (hT : 2 ≤ t.1) (hδ : 0 < δ)
    {F : Surface} (he : ∀ v ∈ collars t, ∀ θ,
      F (v,θ) = (initial δ t + adjust B δ t) (v,θ)) :
    CoreEnd B t.2 δ u k (F ∘ unshear (phase δ t)) := by
  refine ⟨endH B δ t k, endZ B δ t, ?_⟩
  filter_upwards [hu.near] with v hv
  refine ⟨fun θ => ?_, hv.end_derivatives hT hδ B⟩
  rw [Function.comp_apply, hv.unshear_eq hT, he v hv.mem]
  exact hv.seed_eq hT B δ θ

theorem core_ends (hT : 2 ≤ t.1) (hδ : 0 < δ)
    {F : Surface} (he : ∀ u ∈ collars t, ∀ θ,
      F (u,θ) = (initial δ t + adjust B δ t) (u,θ)) :
    CoreEnd B t.2 δ 0 0 (F ∘ unshear (phase δ t)) ∧
    CoreEnd B t.2 δ (width t) 1 (F ∘ unshear (phase δ t)) := by
  have hlo : side t 0 0 := .inl ⟨rfl, by norm_num⟩
  have hhi : side t 1 (width t) := .inr ⟨rfl, by constructor <;> linarith⟩
  exact ⟨hlo.coreEnd hT hδ he, hhi.coreEnd hT hδ he⟩

private theorem circular_derivatives {H Z : ℝ → ℝ} {H' Z' : ℝ}
    (hH : HasDerivAt H H' u) (hZ : HasDerivAt Z Z' u) (ε θ : ℝ) (k : ℕ) :
    du (circular ε k H Z) (u,θ) =
      ![(-1:ℝ)^k * (1/3^k) * Real.exp (ε*u) * ε * Real.cos (3^k*θ),
        (1/3^k) * Real.exp (ε*u) * ε * Real.sin (3^k*θ), H', Z'] ∧
    da (circular ε k H Z) (u,θ) =
      ![-((-1:ℝ)^k) * Real.exp (ε*u) * Real.sin (3^k*θ),
        Real.exp (ε*u) * Real.cos (3^k*θ), 0, 0] := by
  have hd : DifferentiableAt ℝ (circular ε k H Z) (u, θ) := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · simp [circular]; fun_prop
    · simp [circular]; fun_prop
    · change DifferentiableAt ℝ (H ∘ Prod.fst) (u, θ)
      exact hH.differentiableAt.comp (u,θ) differentiableAt_fst
    · change DifferentiableAt ℝ (Z ∘ Prod.fst) (u, θ)
      exact hZ.differentiableAt.comp (u,θ) differentiableAt_fst
  constructor
  · have hdu := hd.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u θ))
    apply hdu.unique
    apply hasDerivAt_pi.mpr
    intro i
    have hw := ((hasDerivAt_id' u).const_mul ε).exp
    fin_cases i
    · convert! (hw.const_mul ((-1:ℝ)^k * (1/3^k))).mul_const (Real.cos (3^k*θ)) using 1
      simp [mul_assoc]
    · convert! (hw.const_mul ((1:ℝ)/3^k)).mul_const (Real.sin (3^k*θ)) using 1
      simp [mul_assoc]
    · exact hH
    · exact hZ
  · have hda := hd.hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_const θ u).prodMk (hasDerivAt_id' θ))
    apply hda.unique
    apply hasDerivAt_pi.mpr
    intro i
    have hx := (hasDerivAt_id' θ).const_mul ((3:ℝ)^k)
    fin_cases i
    · convert! hx.cos.const_mul ((-1:ℝ)^k * (1/3^k) * Real.exp (ε*u)) using 1
      simp
      field_simp
    · convert! hx.sin.const_mul ((1:ℝ)/3^k * Real.exp (ε*u)) using 1
      simp
      field_simp
    · exact hasDerivAt_const θ (H u)
    · exact hasDerivAt_const θ (Z u)

private theorem circular_products (s r W ε x y d a b : ℝ)
    (hs : s^2 = 1) (hxy : x^2 + y^2 = 1) (hab : a^2 + b^2 = 1) :
    let U : Vec := ![s*r*W*ε*x, r*W*ε*y, s*d*a, d*b]
    let V : Vec := ![-s*W*y, W*x, 0, 0]
    U ⬝ᵥ U = r^2 * W^2 * ε^2 + d^2 ∧ U ⬝ᵥ V = 0 ∧ V ⬝ᵥ V = W^2 := by
  simp [dotProduct, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((r*W*ε*x)^2 + (d*a)^2) * hs + (r*W*ε)^2 * hxy + d^2 * hab
  · linear_combination -(r*W^2*ε*x*y) * hs
  · linear_combination (W*y)^2 * hs + W^2 * hxy

private theorem side.metric_eq (hu : side t k u) (hT : 2 ≤ t.1) (hδ : 0 < δ)
    (hr : ∀ v, 1/2 ≤ radicand B t v) (θ : ℝ) (i : Fin 3) :
    target B δ t i (u,θ) = Annulus.metric (initial δ t + adjust B δ t) i (u,θ) := by
  let J := initial δ t + adjust B δ t
  let P := circular t.2 k (endH B δ t k) (endZ B δ t)
  have hnear : ∀ᶠ p : Plane in 𝓝 (u,θ), side t k p.1 :=
    (continuous_fst.tendsto (u,θ)).eventually hu.near
  have he : J =ᶠ[𝓝 (u,θ)] P := hnear.mono fun p hp => hp.seed_eq hT B δ p.2
  have hθ : phase δ t =ᶠ[𝓝 (u,θ)] Prod.snd := hnear.mono fun p hp => hp.phase_eq hT δ p.2
  have hθ' := (hasFDerivAt_snd (𝕜 := ℝ) (p := (u,θ))).congr_of_eventuallyEq hθ
  have hθu : du (phase δ t) (u,θ) = 0 := by rw [du, hθ'.fderiv]; rfl
  have hθa : da (phase δ t) (u,θ) = 1 := by rw [da, hθ'.fderiv]; rfl
  have hJu : du J (u,θ) = du P (u,θ) := DFunLike.congr_fun he.fderiv_eq (1,0)
  have hJa : da J (u,θ) = da P (u,θ) := DFunLike.congr_fun he.fderiv_eq (0,1)
  obtain ⟨hH, hZ⟩ := hu.end_derivatives hT hδ B
  obtain ⟨hU, hV⟩ := circular_derivatives hH hZ t.2 θ k
  have hs : ((-1:ℝ)^k)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  have hprod := circular_products ((-1:ℝ)^k) (1/3^k) (Real.exp (t.2*u)) t.2
    (Real.cos (3^k*θ)) (Real.sin (3^k*θ)) (speed B t.2 k u)
    (-Real.sin (u/δ)) (Real.cos (u/δ)) hs (Real.cos_sq_add_sin_sq _)
    (by rw [neg_sq, Real.sin_sq_add_cos_sq])
  dsimp only at hprod
  rw [← hU, ← hV, ← hJu, ← hJa, ← hu.weight hT] at hprod
  have hspeed : speed B t.2 k u ^ 2 =
      1 - (B + ((1:ℝ)/3^k)^2) * t.2^2 * w t u ^ 2 := by
    have hw : w t u ^ 2 = Real.exp (2*t.2*u) := by
      rw [hu.weight hT, mul_assoc 2, two_mul, Real.exp_add, sq]
    rw [speed, hw, ← hu.radicand_eq hT B, Real.sq_sqrt (by linarith [hr u])]
  rw [hspeed] at hprod
  change target B δ t i (u,θ) = Annulus.metric J i (u,θ)
  fin_cases i
  · simp [target, Annulus.metric, hθu, hprod.1]
    ring
  · simp [target, Annulus.metric, hθu, hprod.2.1]
  · simp [target, Annulus.metric, hθa, hprod.2.2]

theorem collar_exact (hT : 2 ≤ t.1) (hδ : 0 < δ) (hr : ∀ u, 1/2 ≤ radicand B t u) :
    Vanishes (collars t) (target B δ t - Annulus.metric (initial δ t + adjust B δ t)) := by
  intro u hu i θ
  have hk : ∃ k, side t k u := by
    rcases hu with h | h
    · exact ⟨0, .inl ⟨rfl, h⟩⟩
    · exact ⟨1, .inr ⟨rfl, h⟩⟩
  obtain ⟨k, hs⟩ := hk
  exact sub_eq_zero.mpr (hs.metric_eq hT hδ hr θ i)

end HyperbolicSpace.Warp
end
end

-- HyperbolicSpace.WarpSymmetry
section
noncomputable section
open Set
open scoped ContDiff Real Matrix

namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

theorem adjust_equivariant (B δ : ℝ) (t : Param) : IsEquivariant (adjust B δ t) := by
  rintro ⟨u,θ⟩ i
  have he : adjust B δ t (u,-θ) = reflect4 (adjust B δ t (u,θ)) := by
    simp only [adjust, gamma_neg, binormal_neg, reflect4_join4, reflect_add, reflect_smul]
  change adjust B δ t (u,-θ) i = reflectionSign i * adjust B δ t (u,θ) i
  rw [he]
  fin_cases i <;> simp [reflect4, reflectionSign]

theorem adjust_periodic (B δ : ℝ) (t : Param) : IsPeriodic (adjust B δ t) := by
  intro u θ
  simp only [adjust, gamma_periodic (path t u) θ, binormal_periodic (path t u) θ]

theorem target_invariant (B δ : ℝ) (t : Param) : IsInvariant (target B δ t) := by
  intro p i
  have hs : ContDiff ℝ ∞ (phase δ t) := contDiff_angle δ (path_smooth t)
  have he : ∀ q, phase δ t (Annulus.reflect q) = -1 * phase δ t q := by
    rintro ⟨u,θ⟩
    rw [neg_one_mul]
    exact angle_neg δ (path t) u θ
  have hfst : (Annulus.reflect p).1 = p.1 := rfl
  fin_cases i <;> simp [target, hfst, du_reflect hs he p, da_reflect hs he p]

theorem phase_deriv_turn (δ : ℝ) (t : Param) (p : Plane) :
    fderiv ℝ (phase δ t) (turn p) = fderiv ℝ (phase δ t) p := by
  let s : Plane := (0, 2*π)
  have hs (x : Plane) : x + s = turn x := by ext <;> simp [s, turn]
  have he : (fun x => phase δ t (x + s)) = (fun x => phase δ t x + 2*π) := by
    funext x
    rw [hs]
    exact angle_shift δ (path t) x.1 x.2
  rw [← hs, ← fderiv_comp_add_right, he, fderiv_add_const]

theorem target_periodic (B δ : ℝ) (t : Param) (i : Fin 3) :
    IsPeriodic (target B δ t i) := by
  intro u θ
  change target B δ t i (turn (u,θ)) = target B δ t i (u,θ)
  have hfst : (turn (u,θ)).1 = u := rfl
  fin_cases i <;> simp [target, du, da, hfst, phase_deriv_turn]

theorem compatible (B δ : ℝ) (t : Param) (hs : ContDiff ℝ ∞ (initial δ t + adjust B δ t))
    (hv : Vanishes (collars t) (target B δ t - Annulus.metric (initial δ t + adjust B δ t))) :
    IsOpen (collars t) ∧ IsEquivariant (initial δ t + adjust B δ t) ∧
    IsPeriodic (initial δ t + adjust B δ t) ∧
    Compatible (collars t) (target B δ t - Annulus.metric (initial δ t + adjust B δ t)) := by
  have he : IsEquivariant (initial δ t + adjust B δ t) :=
    (slow_equivariant δ (path t)).add (adjust_equivariant B δ t)
  have hp : IsPeriodic (initial δ t + adjust B δ t) :=
    (slow_periodic δ (path t)).add (adjust_periodic B δ t)
  refine ⟨isOpen_Ioo.union isOpen_Ioo, he, hp, ⟨?_, ?_, hv⟩⟩
  · intro p i
    simp only [Pi.sub_apply, target_invariant B δ t p i, metric_invariant hs he p i, mul_sub]
  · exact fun i u θ => congrArg₂ (· - ·) (target_periodic B δ t i u θ)
      (metric_periodic hp i u θ)

theorem unshear_metric (B δ : ℝ) (t : Param) (hU : 0 < width t)
    (hd : ∀ p, 1/2 ≤ da (phase δ t) p) (F : Surface) (hf : ContDiff ℝ ∞ F)
    (he : Annulus.metric F = target B δ t) :
    ∀ p : Plane, p.1 ∈ Icc 0 (width t) → ∀ x y,
      fderiv ℝ (F ∘ unshear (phase δ t)) p x ⬝ᵥ fderiv ℝ (F ∘ unshear (phase δ t)) p y =
        (1 - B*t.2^2*Real.exp (2*t.2*p.1))*x.1*y.1 + Real.exp (2*t.2*p.1)*x.2*y.2 := by
  refine metric_unshear_on (Θ := phase δ t)
    (a := fun u => 1 - B*t.2^2*Real.exp (2*t.2*u))
    (b := fun u => Real.exp (2*t.2*u)) (s := Icc 0 (width t))
    (contDiff_angle δ (path_smooth t)) hd hf ?_
  intro p hp x y
  have hu : p.1 ∈ Icc (-1) (width t + 1) :=
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hw : w t p.1 ^ 2 = Real.exp (2*t.2*p.1) := by
    rw [w, exponent_eq hu hU, sq, ← Real.exp_add]
    congr 1
    ring
  have huu := congrFun (congrFun he 0) p
  have hua := congrFun (congrFun he 1) p
  have haa := congrFun (congrFun he 2) p
  simp [Annulus.metric, target, hw] at huu hua haa
  simp only [fderiv_decompose, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (da F p) (du F p), huu, hua, haa]
  ring

end HyperbolicSpace.Warp
end
end

-- HyperbolicSpace.AnnulusCore
section
noncomputable section
open Filter Set
open scoped ContDiff Real Topology

namespace HyperbolicSpace.Warp
open Annulus Ribbon Blocks

theorem corrected (B : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∀ᶠ t in regime, ∃ F : Surface, ContDiff ℝ ∞ F ∧ IsPeriodic F ∧
      Annulus.metric F = target B δ t ∧
      ∀ u ∈ collars t, ∀ θ, F (u,θ) = (initial δ t + adjust B δ t) (u,θ) := by
  obtain ⟨⟨M,hM⟩,hf⟩ := flat_error hδ hD
  apply family_correction (controlled_initial δ) (small_adjust B δ) hM (target_error B δ hf)
  filter_upwards [eventually_width,radicand_pos B,(small_adjust B δ).controlled.smooth]
    with t ht hr hs
  exact compatible B δ t ((contDiff_slow δ (path_smooth t)).add hs) (collar_exact ht.1 hδ hr)

theorem eventually_core (B : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ l ∈ Icc (0 : ℝ) (π / 2), ∀ p, 1 / 2 ≤ jac δ l p) :
    ∀ᶠ t in regime, Core B t.2 δ (width t) := by
  filter_upwards [eventually_width, corrected B hδ hD] with t ht hf
  obtain ⟨F,hs,hp,hm,he⟩ := hf
  have hθ : ContDiff ℝ ∞ (phase δ t) := contDiff_angle δ (path_smooth t)
  have hd : ∀ p, 1/2 ≤ da (phase δ t) p :=
    da_angle_lower_bound hD (path_smooth t) (path_range t)
  exact ⟨F ∘ unshear (phase δ t), hs.comp (contDiff_unshear hθ hd),
    periodic_comp_unshear hθ hd (angle_shift δ (path t)) hp,
    unshear_metric B δ t ht.2 hd F hs hm, core_ends ht.1 hδ he⟩

theorem canCore : CanCore := by
  intro B _
  obtain ⟨δ,hδ,hD⟩ := exists_uniform_jac
  have he := eventually_core B hδ hD
  rw [regime, eventually_curry_iff] at he
  obtain ⟨T,ht,hu⟩ := (he.and (eventually_gt_atTop 0)).exists
  exact ⟨δ,3*T,hδ,by positivity,ht⟩

end HyperbolicSpace.Warp
end
end

-- HyperbolicSpace.FullStrip
section
noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks

variable {r : ℕ}

theorem Piece.join {a b c d : ℝ} {k l m : Levels r} (hbc : b < c) (hcd : c < d)
    (h₁ : Piece a b c k l) (h₂ : Piece a c d l m) : Piece a b d k m := by
  obtain ⟨J, u, v, hs, hi, hp, hlo, hmid⟩ := h₁
  obtain ⟨U, v', w, hs', hi', hp', hmid', hhi⟩ := h₂
  let t := v - v'
  let F : Point r → Space r := fun q => if q.1 ≤ c then J q else U q + t
  have left (p : Point r) (h : p.1 ≤ c) : F =ᶠ[𝓝 p] J := by
    rcases h.eq_or_lt with he | ht
    · filter_upwards [hmid p he, hmid' p he] with q hq hq'
      dsimp [F, t]
      split
      · rfl
      · rw [hq, hq']
        abel
    · have hn : ∀ᶠ q : Point r in 𝓝 p, q.1 < c :=
        continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)
      filter_upwards [hn] with q hq
      exact if_pos hq.le
  have right (p : Point r) (h : c < p.1) : F =ᶠ[𝓝 p] (fun q => U q + t) := by
    have hn : ∀ᶠ q : Point r in 𝓝 p, c < q.1 :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)
    filter_upwards [hn] with q hq
    exact if_neg hq.not_ge
  refine ⟨F, u, w + t, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h
    rcases le_or_gt p.1 c with hl | hr
    · exact (hs p ⟨h.1, hl⟩).congr_of_eventuallyEq (left p hl)
    · exact ((hs' p ⟨hr.le, h.2⟩).add contDiffAt_const).congr_of_eventuallyEq (right p hr)
  · intro p h x y
    rcases le_or_gt p.1 c with hl | hr
    · rw [(left p hl).fderiv_eq]
      exact hi p ⟨h.1, hl⟩ x y
    · have hd := ((hs' p ⟨hr.le, h.2⟩).differentiableAt (by simp)).hasFDerivAt
      rw [((hd.add_const t).congr_of_eventuallyEq (right p hr)).fderiv]
      exact hi' p ⟨hr.le, h.2⟩ x y
  · intro z p h
    have ht : Tendsto (shiftX a z) (𝓝 p) (𝓝 (shiftX a z p)) := by
      apply Continuous.continuousAt
      exact continuous_fst.prodMk (continuous_snd.add continuous_const)
    rcases le_or_gt p.1 c with hl | hr
    · filter_upwards [ht.eventually (left _ hl), left p hl, hp z p ⟨h.1, hl⟩]
        with q hq hq' hper
      exact hq.trans (hper.trans hq'.symm)
    · filter_upwards [ht.eventually (right _ hr), right p hr, hp' z p ⟨hr.le, h.2⟩]
        with q hq hq' hper
      exact hq.trans ((congrArg (· + t) hper).trans hq'.symm)
  · intro p h
    exact (left p (h.trans_le hbc.le)).trans (hlo p h)
  · intro p h
    filter_upwards [right p (h ▸ hcd), hhi p h] with q hq hq'
    exact hq.trans ((congrArg (· + t) hq').trans (add_assoc _ _ _))

theorem CanChange.to_levels (h : CanChange r) (l : Levels r)
    (hl : 0 < ∑ i, l i) (b c : ℝ) (hbc : b < c) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Piece a b c 0 l := by
  induction l using (measure (fun k : Levels r => ∑ i, k i)).wf.induction
      generalizing b c with
  | h l ih =>
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl.ne'
    let k := Function.update l i (l i - 1)
    have he : increment k i = l := by
      simp [increment, k, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
    have hsum : (∑ j, k j) < ∑ j, l j := by
      have hm := Finset.mem_univ i
      calc
        _ = l i - 1 + ∑ j ∈ Finset.univ \ {i}, l j :=
          Finset.sum_update_of_mem hm l _
        _ < l i + ∑ j ∈ Finset.univ \ {i}, l j := by omega
        _ = ∑ j, l j := by
          rw [← Finset.sum_update_of_mem hm l, Function.update_eq_self]
    rw [← he]
    by_cases hk : (∑ j, k j) = 0
    · have hz : k = 0 := funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hk j (Finset.mem_univ j)
      rw [hz]
      exact h b c hbc 0 i
    · obtain ⟨d, hbd, hdc⟩ := exists_between hbc
      filter_upwards [ih k hsum (Nat.pos_of_ne_zero hk) b d hbd, h d c hdc k i]
        with a h₁ h₂
      exact h₁.join hbd hdc h₂

theorem radialSum_two (a : ℝ) :
    radialSum a (fun _ : Fin r => 2) = radialSum a (0 : Levels r) / 81 := by
  unfold radialSum
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [radius]
  ring

theorem axial_shift (R t : ℝ) :
    axial (R / 81) (t + Real.log 9) = axial R t + axial (R / 81) (Real.log 9) := by
  let F (u : ℝ) := Real.sqrt (1 - R / 81 * Real.exp (2*u))
  have hf : Continuous F := by unfold F; fun_prop
  have he : axial R t = ∫ u in Real.log 9..t + Real.log 9, F u := by
    have hc := intervalIntegral.integral_comp_add_right (a := 0) (b := t) F (Real.log 9)
    rw [zero_add] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro u _
    have hexp : Real.exp (2*(u + Real.log 9)) = Real.exp (2*u) * 81 := by
      rw [mul_add, Real.exp_add, two_mul (Real.log 9), Real.exp_add,
        Real.exp_log (by norm_num : (0:ℝ) < 9)]
      ring
    dsimp [F]
    rw [hexp]
    congr 1
    ring
  rw [he, add_comm (∫ u in Real.log 9..t + Real.log 9, F u)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (Real.log 9))
    (hf.intervalIntegrable (Real.log 9) (t + Real.log 9))).symm

theorem circle_shift (a t x : ℝ) :
    circle a 2 (t + Real.log 9) (Real.exp (-Real.log 9) * x) = circle a 0 t x := by
  have harg : (9:ℝ)⁻¹ * x / (a / 9) = x / a := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have he := Real.exp_log (by norm_num : (0:ℝ) < 9)
  funext i
  fin_cases i <;> norm_num [circle, radius, Real.exp_neg, Real.exp_add, he, harg] <;> ring_nf

def endTranslation (a : ℝ) : Space r
  | none => ![0, axial (radialSum a (0 : Levels r) / 81) (Real.log 9)]
  | some _ => 0

theorem collar_shift (a : ℝ) (p : Point r) :
    collar a (fun _ => 2) (deck (Real.log 9) p) =
      collar a 0 p + endTranslation a := by
  funext j
  cases j with
  | none =>
    funext i
    fin_cases i <;> simp [collar, deck, endTranslation, radialSum_two, axial_shift]
  | some i =>
    rw [Pi.add_apply, endTranslation, add_zero]
    exact circle_shift a p.1 (p.2 i)

theorem Piece.hasStrip {a : ℝ} (ha : 0 < a)
    (h : Piece a 0 (Real.log 9) (0 : Levels r) (fun _ => 2)) : HasStrip r := by
  obtain ⟨J, v, w, hs, hi, hp, hlo, hhi⟩ := h
  refine ⟨Real.log 9, 2*Real.pi*a, blockMap r ∘ J, blockMap r (endTranslation a + w - v),
    Real.log_pos (by norm_num), by positivity, ?_, ?_, ?_, ?_⟩
  · intro p h
    exact (blockMap r).contDiff.contDiffAt.comp p (hs p h)
  · intro p h i j
    have hd := (blockMap r).hasFDerivAt.comp p
      ((hs p h).differentiableAt (by simp)).hasFDerivAt
    unfold velocity
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      blockMap_inner, hi p h, metric_basisVector]
  · intro p h
    have ht : Tendsto (deck (Real.log 9)) (𝓝 p) (𝓝 (deck (Real.log 9) p)) :=
      (contDiff_deck _).continuous.continuousAt
    have he : (deck (Real.log 9) p).1 = Real.log 9 := by simp [deck, h]
    filter_upwards [hlo _ h, ht.eventually (hhi _ he)] with q hq hq'
    rw [Function.comp_apply, Function.comp_apply, ← map_add]
    apply congrArg (blockMap r)
    rw [hq, hq', collar_shift]
    abel
  · intro z p h
    filter_upwards [hp z p ⟨h.1, h.2.le⟩] with q hq
    exact congrArg (blockMap r) hq

theorem hasStrip_of_change {r : ℕ} (hr : 1 ≤ r) (h : CanChange r) : HasStrip r := by
  have hn : 0 < ∑ _ : Fin r, (2 : ℕ) := by
    simp
    omega
  have he := h.to_levels (fun _ => 2) hn 0 (Real.log 9) (Real.log_pos (by norm_num))
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, hp⟩ := (hpos.and he).exists
  exact hp.hasStrip ha

end HyperbolicSpace.Blocks
end
end

-- HyperbolicSpace.Change
section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

variable {r : ℕ} {a b c : ℝ} {i : Fin r} {k : Levels r}

private theorem radius_pos (ha : 0 < a) (m : ℕ) : 0 < radius a m := by
  unfold radius
  positivity

private theorem orientation_sq (m : ℕ) : ((-1:ℝ)^m)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private def orbit (a : ℝ) (m : ℕ) (p : Plane) : Pair := circle a m p.1 p.2

private theorem orbit_smooth (a : ℝ) (m : ℕ) : ContDiff ℝ ∞ (orbit a m) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp [orbit, circle, div_eq_mul_inv] <;> fun_prop

private theorem orbit_deriv (ha : 0 < a) (m : ℕ) (p x : Plane) :
    fderiv ℝ (orbit a m) p x =
      let d := radius a m
      let θ := p.2 / d
      ![(-1:ℝ)^m * Real.exp p.1 * (d*x.1*Real.cos θ - x.2*Real.sin θ),
        Real.exp p.1 * (d*x.1*Real.sin θ + x.2*Real.cos θ)] := by
  let d := radius a m
  let s := (-1:ℝ)^m
  let l := fun t : ℝ => (p.1 + t*x.1,p.2 + t*x.2)
  have ht : HasDerivAt (fun t : ℝ => p.1 + t*x.1) x.1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x.1).const_add p.1
  have hu : HasDerivAt (fun t : ℝ => p.2 + t*x.2) x.2 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x.2).const_add p.2
  have hl : HasDerivAt l x 0 := ht.prodMk hu
  have h0 : l 0 = p := by simp [l]
  have hd := ((orbit_smooth a m).differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  rw [h0] at hd
  apply hd.unique
  have hθ := hu.div_const d
  have hdn : d ≠ 0 := (radius_pos ha m).ne'
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivAt
      (fun t => s*d*Real.exp (p.1+t*x.1)*Real.cos ((p.2+t*x.2)/d))
      (s*Real.exp p.1*(d*x.1*Real.cos (p.2/d) - x.2*Real.sin (p.2/d))) 0
    convert! (ht.exp.const_mul (s*d)).mul hθ.cos using 1
    simp only [zero_mul, add_zero]
    field_simp
    ring
  · change HasDerivAt
      (fun t => d*Real.exp (p.1+t*x.1)*Real.sin ((p.2+t*x.2)/d))
      (Real.exp p.1*(d*x.1*Real.sin (p.2/d) + x.2*Real.cos (p.2/d))) 0
    convert! (ht.exp.const_mul d).mul hθ.sin using 1
    simp only [zero_mul, add_zero]
    field_simp

private theorem orbit_metric (ha : 0 < a) (m : ℕ) (p x y : Plane) :
    fderiv ℝ (orbit a m) p x ⬝ᵥ fderiv ℝ (orbit a m) p y =
      (radius a m)^2 * Real.exp (2*p.1) * x.1 * y.1 + Real.exp (2*p.1) * x.2 * y.2 := by
  rw [orbit_deriv ha, orbit_deriv ha, two_mul, Real.exp_add]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize hs : (-1:ℝ)^m = s
  have hsq : s^2 = 1 := hs ▸ orientation_sq m
  generalize hθ : p.2 / radius a m = θ
  have htr := Real.sin_sq_add_cos_sq θ
  generalize Real.exp p.1 = E
  generalize radius a m = d
  linear_combination E^2 * ((d*x.1*Real.cos θ-x.2*Real.sin θ) *
    (d*y.1*Real.cos θ-y.2*Real.sin θ)) * hsq +
    E^2 * (d^2*x.1*y.1+x.2*y.2) * htr

private theorem orbit_periodic (ha : 0 < a) (m : ℕ) (t : ℝ) :
    Function.Periodic (fun x => circle a m t x) (2*Real.pi*radius a m) := by
  intro x
  have hd := (radius_pos ha m).ne'
  simp only [circle, add_div, mul_div_cancel_right₀ _ hd, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem common_period {E : Type} {F : ℝ → E} {m : ℕ}
    (h : Function.Periodic F (2*Real.pi*radius a m)) (z : ℤ) (x : ℝ) :
    F (x + z * (2*Real.pi*a)) = F x := by
  have he : ((3^m:ℕ) : ℝ) * (2*Real.pi*radius a m) = 2*Real.pi*a := by
    unfold radius
    push_cast
    field_simp
  rw [← he]
  exact ((h.nat_mul (3^m)).int_mul z) x

private def passive (k : Levels r) (i : Fin r) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ((3:ℝ)^(k i) / 3^(k j))^2

private theorem passive_nonneg (k : Levels r) (i : Fin r) : 0 ≤ passive k i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem passive_sum (k : Levels r) (i : Fin r) (a : ℝ) :
    passive k i * (radius a (k i))^2 =
      ∑ j ∈ Finset.univ.erase i, (radius a (k j))^2 := by
  rw [passive, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold radius
  rw [← mul_pow]
  congr 1
  field_simp

private theorem radius_add (a : ℝ) (n m : ℕ) :
    radius (radius a n) m = radius a (n+m) := by
  simp only [radius, pow_add]
  field_simp

private def relevel (k : Levels r) (i : Fin r) (m : ℕ) : Levels r :=
  Function.update k i (k i + m)

private theorem relevel_zero (k : Levels r) (i : Fin r) : relevel k i 0 = k := by
  simp [relevel]

private theorem radialSum_relevel (k : Levels r) (i : Fin r) (m : ℕ) (a : ℝ) :
    radialSum a (relevel k i m) =
      passive k i * (radius a (k i))^2 + (radius (radius a (k i)) m)^2 := by
  rw [radialSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), passive_sum, radius_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [relevel, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · rw [relevel, Function.update_self]

private def pick (i : Fin r) : Point r →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin r → ℝ)).prod
    ((ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin r → ℝ)))

private theorem pick_apply (i : Fin r) (x : Point r) : pick i x = (x.1, x.2 i) := rfl

private def coord (i : Fin 4) : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def angularPair (m : ℕ) : Vec →L[ℝ] Pair :=
  ContinuousLinearMap.pi ![((-1:ℝ)^m) • coord 0, coord 1]

private def axialPair : Vec →L[ℝ] Pair :=
  ContinuousLinearMap.pi ![coord 2, coord 3]

private theorem active_dot (m : ℕ) (x y : Vec) :
    axialPair x ⬝ᵥ axialPair y + angularPair m x ⬝ᵥ angularPair m y = x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  change x 2 * y 2 + x 3 * y 3 + ((-1:ℝ)^m * x 0 * ((-1:ℝ)^m * y 0) + x 1 * y 1) =
    x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3
  linear_combination (x 0 * y 0) * orientation_sq m

private def assemble (k : Levels r) (i : Fin r) (v : Vec) (P : Fin r → Pair) : Space r
  | none => axialPair v
  | some j => if j = i then angularPair (k i) v else P j

private theorem pairDot_assemble (k : Levels r) (i : Fin r) (v w : Vec)
    (P Q : Fin r → Pair) :
    pairDot (assemble k i v P) (assemble k i w Q) =
      v ⬝ᵥ w + ∑ j ∈ Finset.univ.erase i, P j ⬝ᵥ Q j := by
  rw [pairDot, Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_assoc]
  congr 1
  · simpa only [assemble, if_true] using active_dot (k i) v w
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [assemble, if_neg (Finset.mem_erase.mp hj).1]

private def pieceMap (a : ℝ) (k : Levels r) (i : Fin r) (F : Surface) (p : Point r) :
    Space r := assemble k i (F (pick i p)) (fun j => orbit a (k j) (pick j p))

private theorem pieceMap_smooth {F : Surface} {p : Point r} (a : ℝ) (k : Levels r)
    (hF : ContDiffAt ℝ ∞ F (pick i p)) :
    ContDiffAt ℝ ∞ (pieceMap a k i F) p := by
  have h := hF.comp p (pick i).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro j
  cases j with
  | none => exact axialPair.contDiff.contDiffAt.comp p h
  | some j =>
    by_cases hj : j = i
    · simp only [pieceMap, assemble, if_pos hj]
      exact (angularPair (k i)).contDiff.contDiffAt.comp p h
    · simp only [pieceMap, assemble, if_neg hj]
      exact ((orbit_smooth a (k j)).comp (pick j).contDiff).contDiffAt

private theorem pieceMap_deriv {F : Surface} {p : Point r} (a : ℝ) (k : Levels r)
    (hF : ContDiffAt ℝ ∞ F (pick i p)) (x : Point r) :
    fderiv ℝ (pieceMap a k i F) p x =
      assemble k i (fderiv ℝ F (pick i p) (pick i x))
        (fun j => fderiv ℝ (orbit a (k j)) (pick j p) (pick j x)) := by
  have hd := differentiableAt_pi.mp
    ((pieceMap_smooth a k hF).differentiableAt (by simp))
  have h := (hF.differentiableAt (by simp)).hasFDerivAt.comp p (pick i).hasFDerivAt
  rw [show fderiv ℝ (pieceMap a k i F) p = _ from fderiv_pi hd]
  funext j
  simp only [ContinuousLinearMap.pi_apply]
  cases j with
  | none =>
    change fderiv ℝ (axialPair ∘ (F ∘ pick i)) p x = _
    rw [(axialPair.hasFDerivAt.comp p h).fderiv]
    rfl
  | some j =>
    by_cases hj : j = i
    · simp only [pieceMap, assemble, if_pos hj]
      change fderiv ℝ (angularPair (k i) ∘ (F ∘ pick i)) p x = _
      rw [((angularPair (k i)).hasFDerivAt.comp p h).fderiv]
      rfl
    · simp only [pieceMap, assemble, if_neg hj]
      change fderiv ℝ (orbit a (k j) ∘ pick j) p x = _
      rw [(((orbit_smooth a (k j)).differentiable (by simp) _).hasFDerivAt.comp p
        (pick j).hasFDerivAt).fderiv]
      rfl

private theorem pieceMap_metric {F : Surface} {p : Point r} (ha : 0 < a)
    (hF : ContDiffAt ℝ ∞ F (pick i p))
    (hmet : ∀ x y, fderiv ℝ F (pick i p) x ⬝ᵥ fderiv ℝ F (pick i p) y =
       (1 - passive k i * (radius a (k i))^2 * Real.exp (2*p.1))*x.1*y.1 +
       Real.exp (2*p.1)*x.2*y.2) (x y : Point r) :
    pairDot (fderiv ℝ (pieceMap a k i F) p x) (fderiv ℝ (pieceMap a k i F) p y) =
      metric p x y := by
  rw [pieceMap_deriv a k hF, pieceMap_deriv a k hF, pairDot_assemble, hmet, passive_sum]
  simp only [orbit_metric ha, pick_apply, metric, Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ (fun j => x.2 j * y.2 j) (Finset.mem_univ i)]
  simp only [← Finset.sum_mul, mul_assoc (Real.exp (2*p.1)) (x.2 _),
    ← Finset.mul_sum]
  ring

private theorem pieceMap_periodic {F : Surface} (ha : 0 < a)
    (hper : ∀ t, Function.Periodic (fun x => F (t,x)) (2*Real.pi*radius a (k i)))
    (z : Fin r → ℤ) (p : Point r) :
    pieceMap a k i F (shiftX a z p) = pieceMap a k i F p := by
  unfold pieceMap
  apply congrArg₂ (assemble k i)
  · exact common_period (hper p.1) (z i) (p.2 i)
  · funext j
    exact common_period (orbit_periodic ha (k j) p.1) (z j) (p.2 j)

private theorem axialPair_endMap (k : Levels r) (i : Fin r) (a : ℝ)
    (m : ℕ) (p : Point r) :
    axialPair (endMap (passive k i) (radius a (k i)) m (pick i p)) =
      collar a (relevel k i m) p none := by
  simp only [collar, radialSum_relevel]
  funext j
  fin_cases j <;> rfl

private theorem angularPair_endMap (k : Levels r) (i : Fin r) (a : ℝ)
    (m : ℕ) (p : Point r) :
    angularPair (k i) (endMap (passive k i) (radius a (k i)) m (pick i p)) =
      collar a (relevel k i m) p (some i) := by
  rw [collar, relevel, Function.update_self]
  funext j
  fin_cases j
  · change (-1:ℝ)^(k i) * circle (radius a (k i)) m p.1 (p.2 i) 0 =
      circle a (k i+m) p.1 (p.2 i) 0
    simp only [circle, radius_add, pow_add, Matrix.cons_val_zero]
    ring
  · change circle (radius a (k i)) m p.1 (p.2 i) 1 = circle a (k i+m) p.1 (p.2 i) 1
    simp only [circle, radius_add, Matrix.cons_val_one]

private theorem pieceMap_end {F : Surface} {p : Point r} {m : ℕ} {v : Vec}
    (he : F (pick i p) =
      endMap (passive k i) (radius a (k i)) m (pick i p) + v) :
    pieceMap a k i F p = collar a (relevel k i m) p + assemble k i v 0 := by
  unfold pieceMap
  rw [he]
  funext j
  rw [Pi.add_apply]
  cases j with
  | none =>
    simp only [assemble, map_add, axialPair_endMap]
  | some j =>
    by_cases hj : j = i
    · subst j
      simp only [assemble, if_true, map_add, angularPair_endMap]
    · simp only [assemble, if_neg hj, collar, relevel, Function.update_of_ne hj,
        Pi.zero_apply, add_zero]
      rfl

private theorem piece_of_transition (ha : 0 < a)
    (h : Transition (passive k i) (radius a (k i)) b c) :
    Piece a b c k (increment k i) := by
  obtain ⟨F,v,w,hs,hm,hp,hb,hc⟩ := h
  refine ⟨pieceMap a k i F, assemble k i v 0, assemble k i w 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ht
    exact pieceMap_smooth a k (hs (pick i p) ht)
  · intro p ht
    exact pieceMap_metric ha (hs (pick i p) ht) (hm (pick i p) ht)
  · intro z p _
    exact .of_forall (pieceMap_periodic ha hp z)
  · intro p ht
    filter_upwards [((pick i).continuous.tendsto p).eventually (hb (pick i p) ht)] with q hq
    simpa only [relevel_zero] using pieceMap_end hq
  · intro p ht
    filter_upwards [((pick i).continuous.tendsto p).eventually (hc (pick i p) ht)] with q hq
    exact pieceMap_end hq

private theorem tendsto_radius (m : ℕ) :
    Tendsto (fun a => radius a m) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hc : Continuous (fun a => radius a m) := by
    unfold radius
    fun_prop
  have h := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto_nhdsWithin
    (t := Ioi 0) (fun _ ha => radius_pos ha m)
  simpa only [radius, zero_div] using h

theorem canChange_of_transition (h : CanTransition) (r : ℕ) : CanChange r := by
  intro b c hbc k i
  have ht := h (passive k i) (passive_nonneg k i) b c hbc
  filter_upwards [self_mem_nhdsWithin, (tendsto_radius (k i)).eventually ht] with a ha htr
  exact piece_of_transition ha htr

end HyperbolicSpace.Blocks
end
end

-- HyperbolicSpace.Turn
section
noncomputable section
open Set Filter
open scoped ContDiff Topology Real

namespace HyperbolicSpace.Blocks.Extension
open HyperbolicSpace.Annulus

def Fits (B d : ℝ) (F : Surface) (p : Plane) : Prop :=
  ContDiffAt ℝ ∞ F p ∧ ∀ x y, fderiv ℝ F p x ⬝ᵥ fderiv ℝ F p y =
    (1 - B * d^2 * Real.exp (2 * p.1)) * x.1 * y.1 + Real.exp (2 * p.1) * x.2 * y.2

def Period (d : ℝ) (F : Surface) : Prop :=
  ∀ t, Function.Periodic (fun x => F (t,x)) (2 * π * d)

def coeff (B d : ℝ) (k : ℕ) : ℝ := B*d^2 + (radius d k)^2

def radial (R t : ℝ) : ℝ := Real.sqrt (1 - R * Real.exp (2*t))

def TurningEnd (B d r : ℝ) (k : ℕ) (F : Surface) : Prop :=
  ∃ H Z φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    Match r F (revolution d k H Z) ∧
    ∀ᶠ t in 𝓝 r,
      HasDerivAt H ((-1:ℝ)^k * radial (coeff B d k) t * (-Real.sin (φ t))) t ∧
      HasDerivAt Z (radial (coeff B d k) t * Real.cos (φ t)) t

section Revolution

variable {d : ℝ} {k : ℕ} {H Z : ℝ → ℝ} {p : Plane}

theorem revolution_period (hd : 0 < d) (k : ℕ) (H Z : ℝ → ℝ) :
    Period d (revolution d k H Z) := by
  intro t x
  have he : (x + 2 * π * d) / radius d k =
      x / radius d k + (↑(3^k : ℕ) : ℝ) * (2 * π) := by
    unfold radius
    push_cast
    field_simp
  simp only [revolution, circle, he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private theorem smooth_revolution (d : ℝ) (k : ℕ)
    (hH : ContDiffAt ℝ ∞ H p.1) (hZ : ContDiffAt ℝ ∞ Z p.1) :
    ContDiffAt ℝ ∞ (revolution d k H Z) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · simp [revolution, circle]
    fun_prop
  · simp [revolution, circle]
    fun_prop
  · exact hH.comp p contDiffAt_fst
  · exact hZ.comp p contDiffAt_fst

private theorem fderiv_quad {f g j m : Plane → ℝ} {a b c e : Plane →L[ℝ] ℝ}
    (hf : HasFDerivAt f a p) (hg : HasFDerivAt g b p)
    (hj : HasFDerivAt j c p) (hm : HasFDerivAt m e p) (v : Plane) :
    fderiv ℝ (fun q => ![f q,g q,j q,m q]) p v = ![a v,b v,c v,e v] := by
  have ht : HasFDerivAt (fun q => ![f q,g q,j q,m q])
      (ContinuousLinearMap.pi ![a,b,c,e]) p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hj
    · exact hm
  rw [ht.fderiv]
  ext i
  fin_cases i <;> rfl

private theorem fderiv_revolution {h z : ℝ} (hd : 0 < d) (k : ℕ)
    (hH : HasDerivAt H h p.1) (hZ : HasDerivAt Z z p.1) (v : Plane) :
    fderiv ℝ (revolution d k H Z) p v =
    ![(-1:ℝ)^k * Real.exp p.1 * (radius d k * v.1 * Real.cos (p.2 / radius d k)
        - v.2 * Real.sin (p.2 / radius d k)),
      Real.exp p.1 * (radius d k * v.1 * Real.sin (p.2 / radius d k)
        + v.2 * Real.cos (p.2 / radius d k)), h*v.1,z*v.1] := by
  have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).exp
  have ha := ((hasDerivAt_id' p.2).div_const (radius d k)).comp_hasFDerivAt
    (𝕜 := ℝ) (f := Prod.snd) p hasFDerivAt_snd
  have h0 := (ht.const_mul ((-1:ℝ)^k * radius d k)).fun_mul ha.cos
  have h1 := (ht.const_mul (radius d k)).fun_mul ha.sin
  have he := fderiv_quad h0 h1 (hH.comp_hasFDerivAt p hasFDerivAt_fst)
    (hZ.comp_hasFDerivAt p hasFDerivAt_fst) v
  have hr : 0 < radius d k := by unfold radius; positivity
  unfold revolution
  simp only [circle, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine he.trans ?_
  ext i
  fin_cases i <;> simp
    <;> field_simp <;> ring

private theorem sign_sq (k : ℕ) : ((-1:ℝ)^k)^2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem circular_dot (σ b e C S u x v y : ℝ)
    (hσ : σ^2 = 1) (htr : C^2 + S^2 = 1) :
    σ*e*(b*u*C - x*S) * (σ*e*(b*v*C - y*S)) +
    e*(b*u*S + x*C) * (e*(b*v*S + y*C)) =
    e^2 * (b^2 * u * v + x*y) := by
  linear_combination e^2 * (b*u*C - x*S) * (b*v*C - y*S) * hσ +
    e^2 * (b^2 * u * v + x*y) * htr

theorem fits_revolution {B : ℝ} {h z : ℝ} (hd : 0 < d)
    (hHs : ContDiffAt ℝ ∞ H p.1) (hZs : ContDiffAt ℝ ∞ Z p.1)
    (hH : HasDerivAt H h p.1) (hZ : HasDerivAt Z z p.1)
    (hs : h^2 + z^2 = 1 - coeff B d k * Real.exp (2*p.1)) :
    Fits B d (revolution d k H Z) p := by
  refine ⟨smooth_revolution d k hHs hZs, fun x y => ?_⟩
  rw [fderiv_revolution hd k hH hZ, fderiv_revolution hd k hH hZ]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val]
  rw [circular_dot _ _ _ _ _ _ _ _ _ (sign_sq k) (Real.cos_sq_add_sin_sq _)]
  have he : Real.exp (2*p.1) = Real.exp p.1 ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [he] at hs ⊢
  unfold coeff at hs
  linear_combination x.1 * y.1 * hs

end Revolution

section Profiles

private def primitive (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  b + ∫ v in a..t, f v

private theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (a b t : ℝ) :
    HasDerivAt (primitive f a b) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add b

private theorem primitive_smooth {R : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ v, 0 < 1 - R * Real.exp (2*v) → ContDiffAt ℝ ∞ f v)
    (a b : ℝ) {t : ℝ} (ht : 0 < 1 - R * Real.exp (2*t)) :
    ContDiffAt ℝ ∞ (primitive f a b) t := by
  let U := {v : ℝ | 0 < 1 - R * Real.exp (2*v)}
  have ho : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hd : deriv (primitive f a b) = f := funext fun v => (primitive_deriv hf a b v).deriv
  have hc : ContDiffOn ℝ ∞ (primitive f a b) U := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen ho, hd]
    exact ⟨fun v _ => (primitive_deriv hf a b v).differentiableAt.differentiableWithinAt,
      fun v hv => (hs v hv).contDiffWithinAt⟩
  exact hc.contDiffAt (ho.mem_nhds ht)

private theorem radial_continuous (R : ℝ) : Continuous (radial R) := by
  unfold radial
  fun_prop

private theorem radial_smooth {R t : ℝ} (ht : 0 < 1 - R * Real.exp (2*t)) :
    ContDiffAt ℝ ∞ (radial R) t := by
  unfold radial
  exact ContDiffAt.sqrt (by fun_prop) ht.ne'

private theorem axial_deriv (R t : ℝ) : HasDerivAt (axial R) (radial R t) t :=
  intervalIntegral.integral_hasDerivAt_right ((radial_continuous R).intervalIntegrable 0 t)
    ((radial_continuous R).stronglyMeasurableAtFilter _ _) (radial_continuous R).continuousAt

private theorem local_difference {f g : ℝ → ℝ} {r : ℝ}
    (he : ∀ᶠ t in 𝓝 r, ∃ y, HasDerivAt f y t ∧ HasDerivAt g y t) :
    ∀ᶠ t in 𝓝 r, f t - g t = f r - g r := by
  obtain ⟨a,b,hr,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  have hd (v) (hv : v ∈ Ioo a b) : HasDerivAt (f - g) 0 v := by
    obtain ⟨y,hf,hg⟩ := hab hv
    simpa only [sub_self] using hf.sub hg
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  have hn := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f - g) (C := 0) (fun v hv => (hd v hv).differentiableAt)
    (fun v hv => by rw [(hd v hv).deriv, norm_zero]) (convex_Ioo a b) hr ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  exact hn

private theorem cut_angle {r s : ℝ} (hrs : r ≠ s) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ᶠ t in 𝓝 r, ψ t = φ t) ∧
      (∀ᶠ t in 𝓝 s, ψ t = 0) := by
  let x : ℝ → ℝ := fun t => 3 * ((t - s) / (r - s)) - 1
  have hx : ContDiff ℝ ∞ x := by unfold x; fun_prop
  have h₁ : 1 < x r := by simp [x, div_self (sub_ne_zero.mpr hrs)]; norm_num
  have h₀ : x s < 0 := by simp [x]
  refine ⟨fun t => Real.smoothTransition (x t) * φ t,
    (Real.smoothTransition.contDiff.fun_comp hx).mul hφ, ?_, ?_⟩
  · filter_upwards [hx.continuous.continuousAt.eventually (lt_mem_nhds h₁)] with t ht
    rw [Real.smoothTransition.one_of_one_le (le_of_lt ht), one_mul]
  · filter_upwards [hx.continuous.continuousAt.eventually (gt_mem_nhds h₀)] with t ht
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt ht), zero_mul]

private theorem profile_speed (R t v : ℝ) (k : ℕ) (ht : 0 < 1 - R * Real.exp (2*t)) :
    ((-1:ℝ)^k * radial R t * (-Real.sin v)) ^ 2 +
      (radial R t * Real.cos v) ^ 2 = 1 - R * Real.exp (2*t) := by
  have he : radial R t ^ 2 = 1 - R * Real.exp (2*t) := Real.sq_sqrt ht.le
  rw [mul_pow, mul_pow, mul_pow, sign_sq, one_mul, neg_sq, ← mul_add,
    Real.sin_sq_add_cos_sq, mul_one, he]

theorem turn {B d r s : ℝ} {k : ℕ} {F : Surface}
    (hd : 0 < d) (hrs : r ≠ s) (hend : TurningEnd B d r k F) :
    ∃ (L : Surface) (v : Vec), Period d L ∧
      (∀ p : Plane, 0 < 1 - coeff B d k * Real.exp (2*p.1) → Fits B d L p) ∧
      Match r F L ∧ Match s L (fun p => endMap B d k p + v) := by
  obtain ⟨H,Z,φ,hφ,hF,hder⟩ := hend
  obtain ⟨ψ,hψ,hr,hs⟩ := cut_angle hrs hφ
  let R := coeff B d k
  let f (t : ℝ) := (-1:ℝ)^k * radial R t * (-Real.sin (ψ t))
  let g (t : ℝ) := radial R t * Real.cos (ψ t)
  have hf : Continuous f :=
    (continuous_const.mul (radial_continuous R)).mul (Real.continuous_sin.comp hψ.continuous).neg
  have hg : Continuous g := (radial_continuous R).mul (Real.continuous_cos.comp hψ.continuous)
  let P := primitive f r (H r)
  let Q := primitive g r (Z r)
  have hp (t) : HasDerivAt P (f t) t := primitive_deriv hf _ _ _
  have hq (t) : HasDerivAt Q (g t) t := primitive_deriv hg _ _ _
  refine ⟨revolution d k P Q, ![0,0,P s,Q s - axial R s],
    revolution_period hd _ _ _, ?_, ?_, ?_⟩
  · intro p ht
    have hP : ContDiffAt ℝ ∞ P p.1 := primitive_smooth (R := R) hf
      (fun t hv => (contDiffAt_const.mul (radial_smooth hv)).mul hψ.contDiffAt.sin.neg)
      _ _ ht
    have hQ : ContDiffAt ℝ ∞ Q p.1 := primitive_smooth (R := R) hg
      (fun t hv => (radial_smooth hv).mul hψ.contDiffAt.cos) _ _ ht
    exact fits_revolution hd hP hQ (hp p.1) (hq p.1) (profile_speed R p.1 (ψ p.1) k ht)
  · have hP : ∀ᶠ t in 𝓝 r, P t - H t = P r - H r := by
      apply local_difference
      filter_upwards [hr,hder] with t ht hv
      exact ⟨f t, hp t, by simpa only [f, R, ht] using hv.1⟩
    have hQ : ∀ᶠ t in 𝓝 r, Q t - Z t = Q r - Z r := by
      apply local_difference
      filter_upwards [hr,hder] with t ht hv
      exact ⟨g t, hq t, by simpa only [g, R, ht] using hv.2⟩
    have hPr : P r = H r := by simp [P, primitive]
    have hQr : Q r = Z r := by simp [Q, primitive]
    unfold Match at hF ⊢
    filter_upwards [hF,hP,hQ] with t hft hpt hqt
    rw [hPr, sub_self, sub_eq_zero] at hpt
    rw [hQr, sub_self, sub_eq_zero] at hqt
    intro x
    simp only [hft x, revolution, hpt, hqt]
  · have hP : ∀ᶠ t in 𝓝 s, P t - 0 = P s - 0 := by
      apply local_difference (g := fun _ => 0)
      filter_upwards [hs] with t ht
      exact ⟨0, by simpa [f, ht] using hp t, hasDerivAt_const t 0⟩
    have hQ : ∀ᶠ t in 𝓝 s, Q t - axial R t = Q s - axial R s := by
      apply local_difference
      filter_upwards [hs] with t ht
      exact ⟨radial R t, by simpa [g, ht] using hq t, axial_deriv R t⟩
    unfold Match
    filter_upwards [hP,hQ] with t hpt hqt
    rw [sub_zero, sub_zero] at hpt
    intro x
    ext i
    fin_cases i <;> simp [revolution, endMap, hpt, R, coeff]
    change Q t = axial R t + (Q s - axial R s)
    linarith

end Profiles

end HyperbolicSpace.Blocks.Extension
end
end

-- HyperbolicSpace.Rescale
section
noncomputable section
open Set Filter
open scoped ContDiff Topology Real

namespace HyperbolicSpace.Blocks.Extension
open HyperbolicSpace.Annulus

def back (T ε t : ℝ) : ℝ := (t - T) / ε

def coords (T ε d : ℝ) (p : Plane) : Plane := (back T ε p.1, p.2 / d)

def rescale (T ε d : ℝ) (G : Surface) : Surface := fun p => ε • G (coords T ε d p)

variable {B d ε δ U : ℝ} {k : ℕ} {G : Surface}

private theorem scaled_exp (T t : ℝ) (hε : 0 < ε) (he : ε = d * Real.exp T) :
    ε * Real.exp (ε * back T ε t) = d * Real.exp t := by
  rw [back, mul_div_cancel₀ _ hε.ne']
  calc
    _ = d * Real.exp T * Real.exp (t - T) := by rw [he]
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_sub_cancel]

private theorem scaled_exp_sq (T t : ℝ) (hε : 0 < ε) (he : ε = d * Real.exp T) :
    ε^2 * Real.exp (2 * ε * back T ε t) = d^2 * Real.exp (2*t) := by
  rw [mul_assoc, two_mul, two_mul, Real.exp_add, Real.exp_add, ← sq, ← sq, ← mul_pow,
    scaled_exp T t hε he, mul_pow]

private theorem speed_eq (T t B : ℝ) (k : ℕ) (hε : 0 < ε) (he : ε = d * Real.exp T) :
    speed B ε k (back T ε t) = radial (coeff B d k) t := by
  unfold speed radial coeff radius
  rw [mul_assoc _ (ε^2), scaled_exp_sq T t hε he]
  congr 1
  ring

private theorem rescale_period (T ε : ℝ) (hd : 0 < d)
    (hp : ∀ u, Function.Periodic (fun θ => G (u,θ)) (2 * π)) :
    Period d (rescale T ε d G) := by
  intro t x
  simp only [rescale, coords]
  rw [add_div, mul_div_cancel_right₀ _ hd.ne']
  exact congrArg (ε • ·) (hp (back T ε t) (x / d))

private theorem back_deriv (T ε t : ℝ) : HasDerivAt (back T ε) (1 / ε) t :=
  ((hasDerivAt_id' t).sub_const T).div_const ε

private theorem scaled_deriv (T ε d : ℝ) (hG : ContDiff ℝ ∞ G) (p v : Plane) :
    fderiv ℝ (rescale T ε d G) p v =
      ε • fderiv ℝ G (coords T ε d p) (v.1 / ε, v.2 / d) := by
  have ht := (back_deriv T ε p.1).comp_hasFDerivAt (𝕜 := ℝ) (f := Prod.fst) p hasFDerivAt_fst
  have hx := ((hasDerivAt_id' p.2).div_const d).comp_hasFDerivAt (𝕜 := ℝ)
    (f := Prod.snd) p hasFDerivAt_snd
  have hd := ht.prodMk hx
  have he := ((hG.differentiable (by simp) _).hasFDerivAt.comp p hd).const_smul ε
  change fderiv ℝ (ε • (G ∘ coords T ε d)) p v = _
  have hr : HasFDerivAt (ε • (G ∘ coords T ε d))
      (ε • (fderiv ℝ G (coords T ε d p)).comp
        (((1 / ε) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / d) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := he
  rw [hr.fderiv]
  simp [div_eq_mul_inv, mul_comm]

private theorem scaled_metric_algebra (T t B x y v w : ℝ) (hd : 0 < d)
    (hε : 0 < ε) (he : ε = d * Real.exp T) :
    ε * (ε * ((1 - B*ε^2*Real.exp (2*ε*back T ε t)) * (x/ε) * (y/ε) +
      Real.exp (2*ε*back T ε t) * (v/d) * (w/d))) =
      (1 - B*d^2*Real.exp (2*t)) * x * y + Real.exp (2*t) * v * w := by
  calc
    _ = (1 - B * (ε^2 * Real.exp (2*ε*back T ε t))) * x * y +
        (ε^2 * Real.exp (2*ε*back T ε t)) / d^2 * v * w := by field_simp
    _ = _ := by rw [scaled_exp_sq T t hε he]; field_simp

private theorem rescale_fits (T : ℝ) (hd : 0 < d) (hε : 0 < ε) (he : ε = d * Real.exp T)
    (hG : ContDiff ℝ ∞ G)
    (hm : ∀ p, p.1 ∈ Icc 0 U → ∀ x y, fderiv ℝ G p x ⬝ᵥ fderiv ℝ G p y =
      (1 - B*ε^2*Real.exp (2*ε*p.1))*x.1*y.1 + Real.exp (2*ε*p.1)*x.2*y.2)
    (p : Plane) (hp : p.1 ∈ Icc T (T + ε*U)) :
    Fits B d (rescale T ε d G) p := by
  have hc : ContDiff ℝ ∞ (coords T ε d) := by unfold coords back; fun_prop
  have ht : (coords T ε d p).1 ∈ Icc 0 U :=
    ⟨div_nonneg (sub_nonneg.mpr hp.1) hε.le, (div_le_iff₀ hε).mpr (by linarith [hp.2])⟩
  refine ⟨((hG.comp hc).const_smul ε).contDiffAt, fun x y => ?_⟩
  rw [scaled_deriv T ε d hG, scaled_deriv T ε d hG, smul_dotProduct, dotProduct_smul,
    hm (coords T ε d p) ht, smul_eq_mul, smul_eq_mul]
  exact scaled_metric_algebra T p.1 B x.1 y.1 x.2 y.2 hd hε he

private def profile (T ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ε * f (back T ε t)

private theorem profile_deriv (T : ℝ) {f : ℝ → ℝ} {t v : ℝ} (hε : 0 < ε)
    (hf : HasDerivAt f v (back T ε t)) : HasDerivAt (profile T ε f) v t := by
  have hd := (hf.comp t (back_deriv T ε t)).const_mul ε
  rw [show ε * (v * (1 / ε)) = v by field_simp] at hd
  exact hd

private theorem rescale_circular (T : ℝ) (hε : 0 < ε) (he : ε = d * Real.exp T)
    (k : ℕ) (H Z : ℝ → ℝ) (p : Plane) :
    ε • circular ε k H Z (coords T ε d p) =
      revolution d k (profile T ε H) (profile T ε Z) p := by
  have hangle : 3^k * (p.2 / d) = p.2 / radius d k := by
    unfold radius
    rw [div_div_eq_mul_div]
    ring
  ext i
  fin_cases i <;> simp [circular, coords, revolution, circle, profile, hangle]
  · unfold radius
    linear_combination ((-1:ℝ)^k * (1/3^k) * Real.cos (p.2 / (d / 3^k))) *
      scaled_exp T p.1 hε he
  · unfold radius
    linear_combination ((1:ℝ)/3^k * Real.sin (p.2 / (d / 3^k))) * scaled_exp T p.1 hε he

private theorem rescale_turning (T : ℝ) {u : ℝ} (hε : 0 < ε) (he : ε = d * Real.exp T)
    (hend : CoreEnd B ε δ u k G) :
    TurningEnd B d (T + ε*u) k (rescale T ε d G) := by
  obtain ⟨H,Z,hcol⟩ := hend
  have ht : Tendsto (back T ε) (𝓝 (T + ε*u)) (𝓝 u) := by
    have hc : Continuous (back T ε) := by unfold back; fun_prop
    have heq : back T ε (T + ε*u) = u := by
      rw [back, add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne']
    simpa only [ContinuousAt, heq] using (hc.continuousAt (x := T + ε*u))
  refine ⟨profile T ε H, profile T ε Z, fun t => back T ε t / δ,
    by unfold back; fun_prop, ?_, ?_⟩
  · unfold Match
    filter_upwards [ht.eventually hcol] with t ht'
    intro x
    exact (congrArg (ε • ·) (ht'.1 (x / d))).trans (rescale_circular T hε he k H Z (t,x))
  · filter_upwards [ht.eventually hcol] with t ht'
    rw [← speed_eq T t B k hε he]
    exact ⟨profile_deriv T hε ht'.2.1, profile_deriv T hε ht'.2.2⟩

theorem rescaled_core (T : ℝ) (hd : 0 < d) (he : ε = d * Real.exp T)
    (hc : Core B ε δ U) :
    ∃ F : Surface, Period d F ∧ (∀ p, p.1 ∈ Icc T (T + ε*U) → Fits B d F p) ∧
      TurningEnd B d T 0 F ∧ TurningEnd B d (T + ε*U) 1 F := by
  have hε : 0 < ε := he.symm ▸ mul_pos hd (Real.exp_pos T)
  obtain ⟨G,hG,hp,hm,h0,h1⟩ := hc
  refine ⟨rescale T ε d G, rescale_period T ε hd hp, rescale_fits T hd hε he hG hm, ?_,
    rescale_turning T hε he h1⟩
  simpa only [mul_zero, add_zero] using rescale_turning T hε he h0

end HyperbolicSpace.Blocks.Extension
end
end

-- HyperbolicSpace.Extend
section
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace HyperbolicSpace.Blocks
open HyperbolicSpace.Annulus

namespace Extension

variable {B d b c r : ℝ} {L F G : Surface}

theorem Match.symm (he : Match r F G) : Match r G F :=
  he.mono fun _ ht x => (ht x).symm

theorem Match.trans {H : Surface} (he : Match r F G) (hf : Match r G H) :
    Match r F H :=
  (he.and hf).mono fun _ ht x => (ht.1 x).trans (ht.2 x)

theorem Match.germ (he : Match r F G) {p : Plane} (hp : p.1 = r) : F =ᶠ[𝓝 p] G := by
  subst r
  have hc : Tendsto Prod.fst (𝓝 p) (𝓝 p.1) := continuousAt_fst
  exact (hc.eventually he).mono fun q hq => hq q.2

theorem Fits.congr {p : Plane} (hf : Fits B d F p) (he : G =ᶠ[𝓝 p] F) : Fits B d G p := by
  refine ⟨hf.1.congr_of_eventuallyEq he, ?_⟩
  rw [he.fderiv_eq]
  exact hf.2

private def splice (r : ℝ) (L F : Surface) (p : Plane) : Vec :=
  if p.1 < r then L p else F p

private theorem splice_left (h : b < r) : Match b (splice r L F) L := by
  unfold Match
  filter_upwards [gt_mem_nhds h] with t ht
  intro x
  exact if_pos ht

private theorem splice_right (h : r < c) : Match c (splice r L F) F := by
  unfold Match
  filter_upwards [lt_mem_nhds h] with t ht
  intro x
  exact if_neg (not_lt.mpr (le_of_lt ht))

private theorem splice_period (r : ℝ) (hL : Period d L) (hF : Period d F) :
    Period d (splice r L F) := by
  intro t x
  by_cases ht : t < r
  · simp only [splice, if_pos ht]
    exact hL t x
  · simp only [splice, if_neg ht]
    exact hF t x

private theorem splice_fits
    (he : Match r L F)
    (hL : ∀ p : Plane, p.1 ∈ Icc b r → Fits B d L p)
    (hF : ∀ p : Plane, p.1 ∈ Icc r c → Fits B d F p)
    (p : Plane) (hp : p.1 ∈ Icc b c) : Fits B d (splice r L F) p := by
  rcases lt_trichotomy p.1 r with h | h | h
  · exact (hL p ⟨hp.1,h.le⟩).congr ((splice_left h).germ rfl)
  · refine (hF p ⟨h.ge,hp.2⟩).congr ?_
    filter_upwards [he.germ h] with q hq
    simp only [splice, hq, ite_self]
  · exact (hF p ⟨h.le,hp.2⟩).congr ((splice_right h).germ rfl)

private theorem eventually_radial (B c : ℝ) (hB : 0 ≤ B) (k : ℕ) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t ≤ c,
      0 < 1 - coeff B d k * Real.exp (2*t) := by
  let f (d : ℝ) := coeff B d k * Real.exp (2*c)
  have hf : Continuous f := by unfold f coeff radius; fun_prop
  have hz : f 0 < 1 := by simp [f, coeff, radius]
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), f d < 1 :=
    ((hf.continuousAt (x := 0)).eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall] with d hd
  intro t ht
  have hR : 0 ≤ coeff B d k := by unfold coeff; positivity
  exact sub_pos.mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith : 2*t ≤ 2*c)) hR) hd)

private theorem tendsto_scale (T : ℝ) :
    Tendsto (fun d : ℝ => d * Real.exp T) (𝓝[>] 0) (𝓝[>] 0) := by
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hd.mono fun _ h => mul_pos h (Real.exp_pos T)⟩
  have hc : Continuous (fun d : ℝ => d * Real.exp T) := by fun_prop
  simpa only [ContinuousAt, zero_mul] using
    (hc.continuousAt (x := 0)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem transition_of_core {T ε δ U : ℝ} (hd : 0 < d) (he : ε = d * Real.exp T)
    (hb : b < T) (hU : 0 < U) (hc : T + ε*U < c) (hcore : Core B ε δ U)
    (h0 : ∀ t ≤ c, 0 < 1 - coeff B d 0 * Real.exp (2*t))
    (h1 : ∀ t ≤ c, 0 < 1 - coeff B d 1 * Real.exp (2*t)) : Transition B d b c := by
  let S := T + ε*U
  have hε : 0 < ε := he.symm ▸ mul_pos hd (Real.exp_pos T)
  have hTS : T < S := lt_add_of_pos_right _ (mul_pos hε hU)
  obtain ⟨J,hp,hfit,hleft,hright⟩ := rescaled_core T hd he hcore
  obtain ⟨L,v,hLp,hLf,hLT,hLb⟩ := turn hd hb.ne' hleft
  obtain ⟨R,w,hRp,hRf,hRS,hRc⟩ := turn hd hc.ne hright
  let K := splice T L J
  let F := splice S K R
  have hK : ∀ p : Plane, p.1 ∈ Icc b S → Fits B d K p :=
    splice_fits hLT.symm (fun p hp => hLf p (h0 _ (hp.2.trans (hTS.trans hc).le))) hfit
  have hKS : Match S K J := splice_right hTS
  have hF : ∀ p : Plane, p.1 ∈ Icc b c → Fits B d F p :=
    splice_fits (hKS.trans hRS) hK (fun p hp => hRf p (h1 _ hp.2))
  have hFb : Match b F (fun p => endMap B d 0 p + v) :=
    (splice_left (hb.trans hTS)).trans ((splice_left hb).trans hLb)
  have hFc : Match c F (fun p => endMap B d 1 p + w) := (splice_right hc).trans hRc
  exact ⟨F,v,w,fun p h => (hF p h).1, fun p h => (hF p h).2,
    splice_period S (splice_period T hLp hp) hRp, fun _ h => hFb.germ h,
    fun _ h => hFc.germ h⟩

end Extension

open Extension

theorem canTransition_of_core (h : CanCore) : CanTransition := by
  intro B hB b c hbc
  obtain ⟨δ,U,_,hU,hcore⟩ := h B hB
  let T := (b + c) / 2
  have hT : b < T := by unfold T; linarith
  have ht : T < c := by unfold T; linarith
  have hscale := tendsto_scale T
  have hwidth : ∀ᶠ ε in 𝓝[>] (0 : ℝ), T + ε*U < c := by
    have hc : Continuous (fun ε : ℝ => T + ε*U) := by fun_prop
    exact ((hc.continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using ht : T + 0*U < c))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  filter_upwards [hpos,hscale.eventually hcore,hscale.eventually hwidth,
    eventually_radial B c hB 0,eventually_radial B c hB 1] with d hd hG hw h0 h1
  exact transition_of_core hd rfl hT hU hw hG h0 h1

end HyperbolicSpace.Blocks
end
end

-- HyperbolicSpace.Assembly
section
open scoped ContDiff

namespace HyperbolicSpace

theorem immersion_of_core (h : Blocks.CanCore) {r : ℕ} (hr : 1 ≤ r) :
    ∃ F : Point r → Target r, ContDiff ℝ ∞ F ∧ Isometric F :=
  immersion_of_strip (Blocks.hasStrip_of_change hr
    (Blocks.canChange_of_transition (Blocks.canTransition_of_core h) r))

end HyperbolicSpace
end

-- HyperbolicSpace.Immersion
section
open scoped ContDiff

namespace HyperbolicSpace

theorem theoremB :
    ∀ r : ℕ, 1 ≤ r → ∃ F : Point r → Target r,
      ContDiff ℝ ∞ F ∧ Isometric F := by
  intro r hr
  exact immersion_of_core Warp.canCore hr

end HyperbolicSpace
end

open scoped ContDiff
open OMA.S_isometric_immersion_hyperbolic_plane_r4 HyperbolicSpace

theorem OMA.solution : type_of% @OMA.S_isometric_immersion_hyperbolic_plane_r4.main := by
  obtain ⟨F, hs, hi⟩ := HyperbolicSpace.theoremB 1 le_rfl
  let g : ℝ × ℝ → Point 1 := fun p => (-Real.log p.2, fun _ => p.1)
  have hg : ContDiffOn ℝ ∞ g upperHalfPlane := by
    exact (contDiffOn_snd.log (fun p hp => ne_of_gt hp)).neg.prodMk
      (contDiffOn_pi.mpr fun _ => contDiffOn_fst)
  refine ⟨F ∘ g, hs.comp_contDiffOn hg, ?_⟩
  intro p hp v
  have h : 0 < p.2 := hp
  have h₁ := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).log h.ne'
  have h₂ := hasFDerivAt_pi.mpr (fun _ : Fin 1 => hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have dg : HasFDerivAt g _ p := h₁.neg.prodMk h₂
  change ‖fderiv ℝ (F ∘ g) p v‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, fderiv_comp p (hs.differentiable (by simp) _) (show DifferentiableAt ℝ g p from dg.differentiableAt),
    ContinuousLinearMap.comp_apply, (isometric_iff F).mp hi]
  rw [dg.fderiv]
  simp [g, metric, two_mul, Real.exp_add, Real.exp_neg, Real.exp_log h]
  field_simp
  ring
