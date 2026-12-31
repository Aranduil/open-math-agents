-- Full proof of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R2.H2.R1.H3.R1.H1:
-- No compact smooth 4-manifold without boundary is contractible.
--
-- Proof via smooth degree / Piola-Jacobi divergence invariance in stock Mathlib:
-- (1) Pure R^4 calculus engine: Piola-Jacobi divergence identity
--       d/dt (w(F(t,y)) * det(D_y F(t,y))) = div_y (w(F(t,y)) * adj(D_y F(t,y)) * d_t F(t,y)),
--     compact-support divergence vanishing via Fubini + 1D FTC, and covariant transformation
--     of the Piola field under orientation-preserving diffeomorphisms;
-- (2) Orientation of any compact contractible smooth 4-manifold via path-lifting of the
--     Jacobian-sign cocycle along the contracting homotopy, yielding a finite oriented ball atlas;
-- (3) Smooth partition of unity and degree integral degInt(g) = int_X g^* w, proving
--     degInt(id) = int_{R^4} w > 0, degInt(const) = 0, and d/dt degInt(G_t) = 0 for any
--     global smooth homotopy G : R x X -> X;
-- (4) Chart-by-chart smooth approximation of the extended contracting homotopy R x X -> X
--     on [0, 1] x X inside (-1/2, 3/2) x X via Mathlib's SmoothApprox, giving G(-1,.) = id
--     and G(2,.) = const, hence 0 < degInt(id) = degInt(const) = 0, contradiction.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace PoincareNoCompactContractibleH1

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold ContinuousMap Matrix

abbrev E4 := EuclideanSpace ℝ (Fin 4)

noncomputable def e4 (c : Fin 4) : E4 := EuclideanSpace.single c (1 : ℝ)

noncomputable def pderiv (f : E4 → ℝ) (c : Fin 4) (y : E4) : ℝ :=
  fderiv ℝ f y (e4 c)

noncomputable def jacMat (F : E4 → E4) (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r c => fderiv ℝ (fun z => F z r) y (e4 c)

noncomputable def piolaField (wBump : E4 → ℝ) (F : ℝ × E4 → E4) (t : ℝ) (y : E4) (c : Fin 4) : ℝ :=
  wBump (F (t, y)) * ∑ r : Fin 4, (jacMat (fun z => F (t, z)) y).adjugate c r *
    deriv (fun s => F (s, y) r) t

section PiolaJacobi

lemma coord_proj_fderiv (F : E4 → E4) (y : E4) (hF : DifferentiableAt ℝ F y) (r : Fin 4) (v : E4) :
    fderiv ℝ (fun z => F z r) y v = (fderiv ℝ F y v) r := by
  let pr : E4 →L[ℝ] ℝ := EuclideanSpace.proj r
  have h : HasFDerivAt (fun z => pr (F z)) (pr.comp (fderiv ℝ F y)) y :=
    pr.hasFDerivAt.comp y hF.hasFDerivAt
  simpa [pr] using congrArg (fun L : E4 →L[ℝ] ℝ => L v) h.fderiv

lemma jacMat_eq_toMatrix (F : E4 → E4) (y : E4) (hF : DifferentiableAt ℝ F y) :
    jacMat F y = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ F y).toLinearMap := by
  ext r c
  rw [jacMat, LinearMap.toMatrix_apply, coord_proj_fderiv F y hF r (e4 c)]
  simp [e4, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

lemma jacMat_det_eq (F : E4 → E4) (y : E4) (hF : DifferentiableAt ℝ F y) :
    (jacMat F y).det = LinearMap.det (fderiv ℝ F y).toLinearMap := by
  rw [jacMat_eq_toMatrix F y hF, LinearMap.det_toMatrix]

lemma jacMat_comp (F G : E4 → E4) (y : E4) (hG : DifferentiableAt ℝ G y)
    (hF : DifferentiableAt ℝ F (G y)) :
    jacMat (F ∘ G) y = jacMat F (G y) * jacMat G y := by
  rw [jacMat_eq_toMatrix (F ∘ G) y (hF.comp y hG),
    jacMat_eq_toMatrix F (G y) hF, jacMat_eq_toMatrix G y hG,
    fderiv_comp y hF hG]
  exact LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (fderiv ℝ F (G y)).toLinearMap (fderiv ℝ G y).toLinearMap

lemma pderiv_comp (ρ : E4 → ℝ) (τ : E4 → E4) (u : E4)
    (hτ : DifferentiableAt ℝ τ u) (hρ : DifferentiableAt ℝ ρ (τ u)) (c : Fin 4) :
    pderiv (ρ ∘ τ) c u = ∑ d : Fin 4, pderiv ρ d (τ u) * jacMat τ u d c := by
  have hfc : fderiv ℝ (ρ ∘ τ) u (e4 c) = fderiv ℝ ρ (τ u) (fderiv ℝ τ u (e4 c)) := by
    rw [fderiv_comp u hρ hτ]
    rfl
  rw [pderiv, hfc]
  have hexp : fderiv ℝ τ u (e4 c) = ∑ d : Fin 4, (jacMat τ u d c) • e4 d := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, e4, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (coord_proj_fderiv τ u hτ k (e4 c)).symm
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm, pderiv]

lemma piolaField_change_of_var (wBump : E4 → ℝ) (F : ℝ × E4 → E4) (τ : E4 → E4)
    (ρ : E4 → ℝ) (t : ℝ) (u : E4)
    (hτ : DifferentiableAt ℝ τ u)
    (hF : DifferentiableAt ℝ (fun z => F (t, z)) (τ u))
    (hρ : DifferentiableAt ℝ ρ (τ u)) :
    ∑ c : Fin 4, pderiv (ρ ∘ τ) c u * piolaField wBump (fun p => F (p.1, τ p.2)) t u c =
      (jacMat τ u).det * ∑ d : Fin 4, pderiv ρ d (τ u) * piolaField wBump F t (τ u) d := by
  let A := jacMat (fun z => F (t, z)) (τ u)
  let B := jacMat τ u
  let v : Fin 4 → ℝ := fun r => deriv (fun s => F (s, τ u) r) t
  have hAB : jacMat (fun z => F (t, τ z)) u = A * B :=
    jacMat_comp (fun z => F (t, z)) τ u hτ hF
  have hadj : (A * B).adjugate = B.adjugate * A.adjugate := Matrix.adjugate_mul_distrib A B
  have hmul_adj : B * (A * B).adjugate = B.det • A.adjugate := by
    rw [hadj, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have hstep1 : ∑ c : Fin 4, pderiv (ρ ∘ τ) c u * piolaField wBump (fun p => F (p.1, τ p.2)) t u c =
      ∑ c : Fin 4, (∑ d : Fin 4, pderiv ρ d (τ u) * B d c) *
        (wBump (F (t, τ u)) * ∑ r : Fin 4, (A * B).adjugate c r * v r) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [pderiv_comp ρ τ u hτ hρ c]
    simp only [piolaField, hAB, B, v]
  have hstep2 :
      ∑ c : Fin 4, (∑ d : Fin 4, pderiv ρ d (τ u) * B d c) *
        (wBump (F (t, τ u)) * ∑ r : Fin 4, (A * B).adjugate c r * v r) =
      wBump (F (t, τ u)) * ∑ d : Fin 4, pderiv ρ d (τ u) *
        ∑ r : Fin 4, (∑ c : Fin 4, B d c * (A * B).adjugate c r) * v r := by
    have hL : ∑ c : Fin 4, (∑ d : Fin 4, pderiv ρ d (τ u) * B d c) *
        (wBump (F (t, τ u)) * ∑ r : Fin 4, (A * B).adjugate c r * v r) =
        ∑ c : Fin 4, ∑ d : Fin 4, ∑ r : Fin 4,
          wBump (F (t, τ u)) * pderiv ρ d (τ u) * (B d c * (A * B).adjugate c r) * v r := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    have hR : wBump (F (t, τ u)) * ∑ d : Fin 4, pderiv ρ d (τ u) *
        ∑ r : Fin 4, (∑ c : Fin 4, B d c * (A * B).adjugate c r) * v r =
        ∑ d : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
          wBump (F (t, τ u)) * pderiv ρ d (τ u) * (B d c * (A * B).adjugate c r) * v r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => by ring)
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_comm]
  rw [hstep1, hstep2]
  calc wBump (F (t, τ u)) * ∑ d : Fin 4, pderiv ρ d (τ u) *
          ∑ r : Fin 4, (∑ c : Fin 4, B d c * (A * B).adjugate c r) * v r
      = wBump (F (t, τ u)) * ∑ d : Fin 4, pderiv ρ d (τ u) *
          ∑ r : Fin 4, (B.det * A.adjugate d r) * v r := by
        refine congrArg (wBump (F (t, τ u)) * ·) (Finset.sum_congr rfl (fun d _ => ?_))
        refine congrArg (pderiv ρ d (τ u) * ·) (Finset.sum_congr rfl (fun r _ => ?_))
        have hentry : (B * (A * B).adjugate) d r = (B.det • A.adjugate) d r :=
          congrFun (congrFun hmul_adj d) r
        simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using
          congrArg (· * v r) hentry
    _ = B.det * ∑ d : Fin 4, pderiv ρ d (τ u) *
          (wBump (F (t, τ u)) * ∑ r : Fin 4, A.adjugate d r * v r) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)

lemma adjugate_perm_sum (A : Matrix (Fin 4) (Fin 4) ℝ) (c r : Fin 4) :
    A.adjugate c r =
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
        (Equiv.Perm.sign π : ℝ) * ∏ i ∈ Finset.univ.erase r, A i (π i) := by
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_filter]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have hrow : A.updateRow r (Pi.single c 1) r (π r) = if π r = c then 1 else 0 := by
    rw [Matrix.updateRow_self, Pi.single_apply]
  have hprod : ∏ i ∈ Finset.univ.erase r, A.updateRow r (Pi.single c 1) i (π i) =
      ∏ i ∈ Finset.univ.erase r, A i (π i) := by
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]
  rw [hrow, hprod]
  split_ifs with h
  · simp
  · simp

lemma hasDerivAt_pderiv_of_contDiffAt (f : ℝ × E4 → ℝ) (t : ℝ) (y : E4)
    (hf : ContDiffAt ℝ 2 f (t, y)) (c : Fin 4) :
    HasDerivAt (fun s => pderiv (fun z => f (s, z)) c y)
      (fderiv ℝ (fun p : ℝ × E4 => fderiv ℝ f p (0, e4 c)) (t, y) (1, 0)) t := by
  have hfd : DifferentiableAt ℝ (fun p : ℝ × E4 => fderiv ℝ f p) (t, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun p : ℝ × E4 => fderiv ℝ f p (0, e4 c))
      (fderiv ℝ (fun p : ℝ × E4 => fderiv ℝ f p (0, e4 c)) (t, y)) (t, y) :=
    (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), e4 c) (t, y))).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (s, y)) (1, (0 : E4)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hder : HasDerivAt ((fun p : ℝ × E4 => fderiv ℝ f p (0, e4 c)) ∘ (fun s : ℝ => (s, y)))
      (fderiv ℝ (fun p : ℝ × E4 => fderiv ℝ f p (0, e4 c)) (t, y) (1, 0)) t :=
    hcomp.comp_hasDerivAt t hline
  have hev : (fun s => pderiv (fun z => f (s, z)) c y) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ f (s, y) (0, e4 c)) := by
    have hopen : ∀ᶠ p in 𝓝 (t, y), ContDiffAt ℝ 2 f p := hf.eventually (by norm_num)
    have hcont_line : ContinuousAt (fun s : ℝ => (s, y)) t :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont_line.preimage_mem_nhds hopen] with s hs
    have hs' : ContDiffAt ℝ 2 f (s, y) := hs
    have hfd_s : DifferentiableAt ℝ f (s, y) := hs'.differentiableAt (by norm_num)
    have hslice : HasFDerivAt (fun z : E4 => (s, z)) (ContinuousLinearMap.inr ℝ ℝ E4) y :=
      (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
    have hc : HasFDerivAt (fun z : E4 => f (s, z))
        ((fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E4)) y :=
      hfd_s.hasFDerivAt.comp y hslice
    simpa [pderiv] using congrArg (fun L : E4 →L[ℝ] ℝ => L (e4 c)) hc.fderiv
  exact hder.congr_of_eventuallyEq hev

lemma hasFDerivAt_deriv_of_contDiffAt (f : ℝ × E4 → ℝ) (t : ℝ) (y : E4)
    (hf : ContDiffAt ℝ 2 f (t, y)) (c : Fin 4) :
    DifferentiableAt ℝ (fun z => deriv (fun s => f (s, z)) t) y ∧
      pderiv (fun z => deriv (fun s => f (s, z)) t) c y =
        fderiv ℝ (fun p : ℝ × E4 => fderiv ℝ f p (0, e4 c)) (t, y) (1, 0) := by
  have hfd : DifferentiableAt ℝ (fun p : ℝ × E4 => fderiv ℝ f p) (t, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have hsymm_eq : fderiv ℝ (fun p : ℝ × E4 => fderiv ℝ f p) (t, y) (0, e4 c) (1, 0) =
      fderiv ℝ (fun p : ℝ × E4 => fderiv ℝ f p) (t, y) (1, 0) (0, e4 c) :=
    hsymm.eq (0, e4 c) (1, 0)
  have h1 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E4)) (t, y))
  have h2 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), e4 c) (t, y))
  have hslice : HasFDerivAt (fun z : E4 => (t, z)) (ContinuousLinearMap.inr ℝ ℝ E4) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have hcomp := h1.comp y hslice
  have hev : (fun z => deriv (fun s => f (s, z)) t) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ f (t, z) (1, 0)) := by
    have hopen : ∀ᶠ p in 𝓝 (t, y), ContDiffAt ℝ 2 f p := hf.eventually (by norm_num)
    have hcont_s : ContinuousAt (fun z : E4 => (t, z)) y :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont_s.preimage_mem_nhds hopen] with z hz
    have hz' : ContDiffAt ℝ 2 f (t, z) := hz
    have hfd_z : DifferentiableAt ℝ f (t, z) := hz'.differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ => (s, z)) (1, (0 : E4)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact (hfd_z.hasFDerivAt.comp_hasDerivAt t hline).deriv
  have hcomp' := hcomp.congr_of_eventuallyEq hev
  refine ⟨hcomp'.differentiableAt, ?_⟩
  rw [pderiv, hcomp'.fderiv, h2.fderiv]
  simpa using hsymm_eq

lemma pderiv_pderiv_comm (f : E4 → ℝ) (y : E4) (hf : ContDiffAt ℝ 2 f y) (c₁ c₂ : Fin 4) :
    pderiv (fun z => pderiv f c₂ z) c₁ y = pderiv (fun z => pderiv f c₁ z) c₂ y := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (e4 c₂) y)
  have h2 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (e4 c₁) y)
  rw [pderiv, pderiv]
  change fderiv ℝ (fun z => fderiv ℝ f z (e4 c₂)) y (e4 c₁) =
    fderiv ℝ (fun z => fderiv ℝ f z (e4 c₁)) y (e4 c₂)
  rw [h1.fderiv, h2.fderiv]
  simpa using (hf.isSymmSndFDerivAt (by norm_num)).eq (e4 c₁) (e4 c₂)

lemma div_adjugate_eq_zero (F : E4 → E4) (y : E4) (hF : ContDiffAt ℝ 2 F y) (r : Fin 4) :
    ∑ c : Fin 4, pderiv (fun z => (jacMat F z).adjugate c r) c y = 0 := by
  have hcoord : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun z => F z i) y :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp y hF
  have hp_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun z => jacMat F z i j) y := by
    intro i j
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun z => F z i)) y :=
      ((hcoord i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (e4 j) y)).differentiableAt
  have hadj_der : ∀ c : Fin 4, pderiv (fun z => (jacMat F z).adjugate c r) c y =
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
        (Equiv.Perm.sign π : ℝ) * ∑ i ∈ Finset.univ.erase r,
          (∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j)) *
            pderiv (fun z => jacMat F z i (π i)) c y := by
    intro c
    have hfun : (fun z => (jacMat F z).adjugate c r) = fun z =>
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
          (Equiv.Perm.sign π : ℝ) * ∏ i ∈ Finset.univ.erase r, jacMat F z i (π i) := by
      funext z
      exact adjugate_perm_sum (jacMat F z) c r
    rw [hfun]
    have hsum_fd : HasFDerivAt
        (fun z => ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
          (Equiv.Perm.sign π : ℝ) * ∏ i ∈ Finset.univ.erase r, jacMat F z i (π i))
        (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
          (Equiv.Perm.sign π : ℝ) • ∑ i ∈ Finset.univ.erase r,
            (∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j)) •
              fderiv ℝ (fun z => jacMat F z i (π i)) y) y := by
      refine HasFDerivAt.fun_sum (fun π _ => ?_)
      refine HasFDerivAt.const_mul ?_ (Equiv.Perm.sign π : ℝ)
      exact HasFDerivAt.finsetProd (fun i _ => (hp_diff i (π i)).hasFDerivAt)
    rw [pderiv, hsum_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, pderiv]
  simp_rw [hadj_der]
  let term : Equiv.Perm (Fin 4) → ℝ := fun π =>
    (Equiv.Perm.sign π : ℝ) * ∑ i ∈ Finset.univ.erase r,
      (∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j)) *
        pderiv (fun z => jacMat F z i (π i)) (π r) y
  have hcollapse :
      ∑ c : Fin 4, ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
        (Equiv.Perm.sign π : ℝ) * ∑ i ∈ Finset.univ.erase r,
          (∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j)) *
            pderiv (fun z => jacMat F z i (π i)) c y =
      ∑ i ∈ Finset.univ.erase r, ∑ π : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign π : ℝ) *
          (∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j)) *
            pderiv (fun z => jacMat F z i (π i)) (π r) y := by
    have h1 : ∀ c : Fin 4,
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
          (Equiv.Perm.sign π : ℝ) * ∑ i ∈ Finset.univ.erase r,
            (∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j)) *
              pderiv (fun z => jacMat F z i (π i)) c y =
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c), term π := by
      intro c
      refine Finset.sum_congr rfl (fun π hπ => ?_)
      have hc : π r = c := (Finset.mem_filter.mp hπ).2
      simp only [term, hc]
    simp_rw [h1]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin 4) => π r)
      (fun _ _ => Finset.mem_univ _)]
    simp only [term, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hcollapse]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hir : i ≠ r := Finset.ne_of_mem_erase hi
  let τ : Equiv.Perm (Fin 4) := Equiv.swap r i
  let g : Equiv.Perm (Fin 4) → ℝ := fun π =>
    (Equiv.Perm.sign π : ℝ) *
      (∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j)) *
        pderiv (fun z => jacMat F z i (π i)) (π r) y
  have hanti : ∀ π : Equiv.Perm (Fin 4), g (π * τ) = -g π := by
    intro π
    have hsign : (Equiv.Perm.sign (π * τ) : ℝ) = -(Equiv.Perm.sign π : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hir.symm]
      simp
    have hτr : (π * τ) r = π i := by simp [τ]
    have hτi : (π * τ) i = π r := by simp [τ]
    have hprod : ∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j ((π * τ) j) =
        ∏ j ∈ (Finset.univ.erase r).erase i, jacMat F y j (π j) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hjr : j ≠ r := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      simp [τ, Equiv.swap_apply_of_ne_of_ne hjr hji]
    have hcomm : pderiv (fun z => jacMat F z i (π r)) (π i) y =
        pderiv (fun z => jacMat F z i (π i)) (π r) y :=
      pderiv_pderiv_comm (fun z => F z i) y (hcoord i) (π i) (π r)
    simp only [g, hsign, hτr, hτi, hprod, hcomm]
    ring
  have hsum_eq : ∑ π : Equiv.Perm (Fin 4), g (π * τ) = ∑ π : Equiv.Perm (Fin 4), g π :=
    Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have hneg : ∑ π : Equiv.Perm (Fin 4), g π = -(∑ π : Equiv.Perm (Fin 4), g π) := by
    calc ∑ π : Equiv.Perm (Fin 4), g π
        = ∑ π : Equiv.Perm (Fin 4), g (π * τ) := hsum_eq.symm
      _ = ∑ π : Equiv.Perm (Fin 4), -g π := Finset.sum_congr rfl (fun π _ => hanti π)
      _ = -(∑ π : Equiv.Perm (Fin 4), g π) := Finset.sum_neg_distrib g
  linarith

lemma hasDerivAt_jacMat_det (F : ℝ × E4 → E4) (t : ℝ) (y : E4) (hF : ContDiffAt ℝ 2 F (t, y)) :
    HasDerivAt (fun s => (jacMat (fun z => F (s, z)) y).det)
      (∑ c : Fin 4, ∑ r : Fin 4, (jacMat (fun z => F (t, z)) y).adjugate c r *
        pderiv (fun z => deriv (fun s => F (s, z) r) t) c y) t := by
  have hcoord : ∀ r : Fin 4, ContDiffAt ℝ 2 (fun p : ℝ × E4 => F p r) (t, y) :=
    fun r => (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffAt.comp (t, y) hF
  have hentry : ∀ r c : Fin 4,
      HasDerivAt (fun s => jacMat (fun z => F (s, z)) y r c)
        (pderiv (fun z => deriv (fun s => F (s, z) r) t) c y) t := by
    intro r c
    rw [(hasFDerivAt_deriv_of_contDiffAt (fun p => F p r) t y (hcoord r) c).2]
    exact hasDerivAt_pderiv_of_contDiffAt (fun p => F p r) t y (hcoord r) c
  have hdet_eq : (fun s => (jacMat (fun z => F (s, z)) y).det) =
      fun s => ∑ π : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign π : ℝ) * ∏ r : Fin 4, jacMat (fun z => F (s, z)) y r (π r) := by
    funext s
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl (fun π _ => by simp)
  rw [hdet_eq]
  have hder : HasDerivAt
      (fun s => ∑ π : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign π : ℝ) * ∏ r : Fin 4, jacMat (fun z => F (s, z)) y r (π r))
      (∑ π : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign π : ℝ) * ∑ r : Fin 4,
          (∏ i ∈ Finset.univ.erase r, jacMat (fun z => F (t, z)) y i (π i)) *
            pderiv (fun z => deriv (fun s => F (s, z) r) t) (π r) y) t := by
    refine HasDerivAt.fun_sum (fun π _ => ?_)
    refine HasDerivAt.const_mul (Equiv.Perm.sign π : ℝ) ?_
    have hp := HasDerivAt.finsetProd (fun r (_ : r ∈ (Finset.univ : Finset (Fin 4))) => hentry r (π r))
    have hp' : HasDerivAt (fun s => ∏ r : Fin 4, jacMat (fun z => F (s, z)) y r (π r))
        (∑ r : Fin 4, (∏ i ∈ Finset.univ.erase r, jacMat (fun z => F (t, z)) y i (π i)) *
          pderiv (fun z => deriv (fun s => F (s, z) r) t) (π r) y) t := by
      have hfun : (∏ r : Fin 4, fun s => jacMat (fun z => F (s, z)) y r (π r)) =
          fun s => ∏ r : Fin 4, jacMat (fun z => F (s, z)) y r (π r) := by
        funext s; simp
      rw [hfun] at hp
      simpa [smul_eq_mul] using hp
    exact hp'
  refine hder.congr_deriv ?_
  let A := jacMat (fun z => F (t, z)) y
  let dv : Fin 4 → Fin 4 → ℝ := fun r c => pderiv (fun z => deriv (fun s => F (s, z) r) t) c y
  calc ∑ π : Equiv.Perm (Fin 4), (Equiv.Perm.sign π : ℝ) * ∑ r : Fin 4,
        (∏ i ∈ Finset.univ.erase r, A i (π i)) * dv r (π r)
      = ∑ r : Fin 4, ∑ π : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign π : ℝ) * ∏ i ∈ Finset.univ.erase r, A i (π i)) * dv r (π r) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ r : Fin 4, ∑ c : Fin 4,
          (∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
            (Equiv.Perm.sign π : ℝ) * ∏ i ∈ Finset.univ.erase r, A i (π i)) * dv r c := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin 4) => π r)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun π hπ => ?_)
        rw [(Finset.mem_filter.mp hπ).2]
    _ = ∑ c : Fin 4, ∑ r : Fin 4, A.adjugate c r * dv r c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun r _ => ?_))
        rw [adjugate_perm_sum]

lemma piola_jacobi_identity (wBump : E4 → ℝ) (F : ℝ × E4 → E4) (t : ℝ) (y : E4)
    (hF : ContDiffAt ℝ 2 F (t, y)) (hw : ContDiffAt ℝ 1 wBump (F (t, y))) :
    HasDerivAt (fun s => wBump (F (s, y)) * (jacMat (fun z => F (s, z)) y).det)
      (∑ c : Fin 4, pderiv (fun z => piolaField wBump F t z c) c y) t := by
  let A := jacMat (fun z => F (t, z)) y
  let v : Fin 4 → ℝ := fun r => deriv (fun s => F (s, y) r) t
  have hFt : ContDiffAt ℝ 2 (fun z => F (t, z)) y :=
    hF.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hFtdiff : DifferentiableAt ℝ (fun z => F (t, z)) y := hFt.differentiableAt (by norm_num)
  have hFtline : DifferentiableAt ℝ (fun s => F (s, y)) t :=
    (hF.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hwdiff : DifferentiableAt ℝ wBump (F (t, y)) := hw.differentiableAt (by norm_num)
  have hcoord : ∀ r : Fin 4, ContDiffAt ℝ 2 (fun p : ℝ × E4 => F p r) (t, y) :=
    fun r => (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffAt.comp (t, y) hF
  have hcoord_t : ∀ r : Fin 4, ContDiffAt ℝ 2 (fun z => F (t, z) r) y :=
    fun r => (hcoord r).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hw_t : HasDerivAt (fun s => wBump (F (s, y)))
      (∑ k : Fin 4, pderiv wBump k (F (t, y)) * v k) t := by
    have hc : HasDerivAt (fun s => wBump (F (s, y)))
        (fderiv ℝ wBump (F (t, y)) (deriv (fun s => F (s, y)) t)) t :=
      hwdiff.hasFDerivAt.comp_hasDerivAt t hFtline.hasDerivAt
    refine hc.congr_deriv ?_
    have hexp : deriv (fun s => F (s, y)) t = ∑ k : Fin 4, v k • e4 k := by
      ext r
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, e4, PiLp.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      let pr : E4 →L[ℝ] ℝ := EuclideanSpace.proj r
      exact ((pr.hasFDerivAt.comp_hasDerivAt t hFtline.hasDerivAt).deriv).symm
    rw [hexp, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm, pderiv]
  have hprod_der := hw_t.fun_mul (hasDerivAt_jacMat_det F t y hF)
  refine hprod_der.congr_deriv ?_
  have hadj_diff : ∀ c r : Fin 4,
      DifferentiableAt ℝ (fun z => (jacMat (fun u => F (t, u)) z).adjugate c r) y := by
    intro c r
    have hp_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun z => jacMat (fun u => F (t, u)) z i j) y := by
      intro i j
      have hfd : DifferentiableAt ℝ (fderiv ℝ (fun z => F (t, z) i)) y :=
        ((hcoord_t i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (e4 j) y)).differentiableAt
    have hfun : (fun z => (jacMat (fun u => F (t, u)) z).adjugate c r) = fun z =>
        ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
          (Equiv.Perm.sign π : ℝ) * ∏ i ∈ Finset.univ.erase r, jacMat (fun u => F (t, u)) z i (π i) := by
      funext z
      exact adjugate_perm_sum (jacMat (fun u => F (t, u)) z) c r
    rw [hfun]
    refine DifferentiableAt.fun_sum (fun π _ => ?_)
    exact (HasFDerivAt.finsetProd (fun i _ => (hp_diff i (π i)).hasFDerivAt)).differentiableAt.const_mul _
  have hv_diff : ∀ r : Fin 4, DifferentiableAt ℝ (fun z => deriv (fun s => F (s, z) r) t) y :=
    fun r => (hasFDerivAt_deriv_of_contDiffAt (fun p => F p r) t y (hcoord r) 0).1
  have hterm : ∀ c : Fin 4, pderiv (fun z => piolaField wBump F t z c) c y =
      pderiv (wBump ∘ fun z => F (t, z)) c y * (∑ r : Fin 4, A.adjugate c r * v r) +
      wBump (F (t, y)) * ∑ r : Fin 4,
        (pderiv (fun z => (jacMat (fun u => F (t, u)) z).adjugate c r) c y * v r +
         A.adjugate c r * pderiv (fun z => deriv (fun s => F (s, z) r) t) c y) := by
    intro c
    have hsum_fd : HasFDerivAt
        (fun z => ∑ r : Fin 4, (jacMat (fun u => F (t, u)) z).adjugate c r *
          deriv (fun s => F (s, z) r) t)
        (∑ r : Fin 4,
          ((jacMat (fun u => F (t, u)) y).adjugate c r •
            fderiv ℝ (fun z => deriv (fun s => F (s, z) r) t) y +
           deriv (fun s => F (s, y) r) t •
            fderiv ℝ (fun z => (jacMat (fun u => F (t, u)) z).adjugate c r) y)) y :=
      HasFDerivAt.fun_sum (fun r _ => (hadj_diff c r).hasFDerivAt.fun_mul (hv_diff r).hasFDerivAt)
    have hpf_fd : HasFDerivAt (fun z => piolaField wBump F t z c)
        (wBump (F (t, y)) •
          (∑ r : Fin 4,
            ((jacMat (fun u => F (t, u)) y).adjugate c r •
              fderiv ℝ (fun z => deriv (fun s => F (s, z) r) t) y +
             deriv (fun s => F (s, y) r) t •
              fderiv ℝ (fun z => (jacMat (fun u => F (t, u)) z).adjugate c r) y)) +
         (∑ r : Fin 4, A.adjugate c r * v r) • fderiv ℝ (wBump ∘ fun z => F (t, z)) y) y :=
      (hwdiff.comp y hFtdiff).hasFDerivAt.fun_mul hsum_fd
    rw [pderiv, hpf_fd.fderiv]
    simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, pderiv]
    rw [add_comm]
    refine congrArg₂ (· + ·) (by ring) (congrArg (wBump (F (t, y)) * ·)
      (Finset.sum_congr rfl (fun r _ => by ring)))
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ c : Fin 4, pderiv (wBump ∘ fun z => F (t, z)) c y * (∑ r : Fin 4, A.adjugate c r * v r) =
      (∑ k : Fin 4, pderiv wBump k (F (t, y)) * v k) * A.det := by
    have hL : ∑ c : Fin 4, pderiv (wBump ∘ fun z => F (t, z)) c y * (∑ r : Fin 4, A.adjugate c r * v r) =
        ∑ c : Fin 4, ∑ k : Fin 4, ∑ r : Fin 4,
          pderiv wBump k (F (t, y)) * (A k c * A.adjugate c r) * v r := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [pderiv_comp wBump (fun z => F (t, z)) y hFtdiff hwdiff c, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    have hR : ∑ k : Fin 4, pderiv wBump k (F (t, y)) *
        ∑ r : Fin 4, (∑ c : Fin 4, A k c * A.adjugate c r) * v r =
        ∑ k : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4,
          pderiv wBump k (F (t, y)) * (A k c * A.adjugate c r) * v r := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => by ring)
    have hswap : ∑ c : Fin 4, pderiv (wBump ∘ fun z => F (t, z)) c y * (∑ r : Fin 4, A.adjugate c r * v r) =
        ∑ k : Fin 4, pderiv wBump k (F (t, y)) *
          ∑ r : Fin 4, (∑ c : Fin 4, A k c * A.adjugate c r) * v r := by
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    rw [hswap]
    have hma : ∀ k r : Fin 4, ∑ c : Fin 4, A k c * A.adjugate c r =
        if k = r then A.det else 0 := by
      intro k r
      have h := congrFun (congrFun (Matrix.mul_adjugate A) k) r
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h
    calc ∑ k : Fin 4, pderiv wBump k (F (t, y)) *
            ∑ r : Fin 4, (∑ c : Fin 4, A k c * A.adjugate c r) * v r
        = ∑ k : Fin 4, pderiv wBump k (F (t, y)) * (A.det * v k) := by
          refine Finset.sum_congr rfl (fun k _ => congrArg (pderiv wBump k (F (t, y)) * ·) ?_)
          simp only [hma, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = (∑ k : Fin 4, pderiv wBump k (F (t, y)) * v k) * A.det := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => by ring)
  have h2 : ∑ c : Fin 4, wBump (F (t, y)) *
      ∑ r : Fin 4, (pderiv (fun z => (jacMat (fun u => F (t, u)) z).adjugate c r) c y * v r +
        A.adjugate c r * pderiv (fun z => deriv (fun s => F (s, z) r) t) c y) =
      wBump (F (t, y)) * ∑ c : Fin 4, ∑ r : Fin 4,
        A.adjugate c r * pderiv (fun z => deriv (fun s => F (s, z) r) t) c y := by
    rw [← Finset.mul_sum]
    refine congrArg (wBump (F (t, y)) * ·) ?_
    simp_rw [Finset.sum_add_distrib]
    have hzero : ∑ c : Fin 4, ∑ r : Fin 4,
        pderiv (fun z => (jacMat (fun u => F (t, u)) z).adjugate c r) c y * v r = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [← Finset.sum_mul, div_adjugate_eq_zero (fun z => F (t, z)) y hFt r, zero_mul]
    rw [hzero, zero_add]
  rw [h1, h2]

lemma integral_pderiv_eq_zero (h : E4 → ℝ) (hh : ContDiff ℝ 1 h) (hcp : HasCompactSupport h)
    (c : Fin 4) : ∫ y : E4, pderiv h c y = 0 := by
  have hp_cont : Continuous (fun y : E4 => pderiv h c y) :=
    (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hp_cp : HasCompactSupport (fun y : E4 => pderiv h c y) := by
    refine HasCompactSupport.of_support_subset_isCompact hcp.isCompact ?_
    intro y hy
    by_contra hnot
    have hopen : IsOpen (tsupport h)ᶜ := (isClosed_tsupport h).isOpen_compl
    have hev : h =ᶠ[𝓝 y] 0 := Filter.mem_of_superset (hopen.mem_nhds hnot)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz)
    have h0 : fderiv ℝ h y = 0 := by
      rw [hev.fderiv_eq]
      simp
    exact hy (by simp [pderiv, h0])
  have hint : Integrable (fun y : E4 => pderiv h c y) :=
    hp_cont.integrable_of_hasCompactSupport hp_cp
  let ePi : E4 ≃ᵐ (Fin 4 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
  let eSplit : (Fin 4 → ℝ) ≃ᵐ (ℝ × (Fin 3 → ℝ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) c
  let e : E4 ≃ᵐ (ℝ × (Fin 3 → ℝ)) := ePi.trans eSplit
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 4)).symm.trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) c)
  have hint_eq0 : ∫ y : E4, pderiv h c y =
      ∫ q : ℝ × (Fin 3 → ℝ), pderiv h c (e.symm q) ∂(volume.prod volume) := by
    have hc := hmp.integral_comp' (g := fun q : ℝ × (Fin 3 → ℝ) => pderiv h c (e.symm q))
    rw [← Measure.volume_eq_prod]
    simpa [e.symm_apply_apply] using hc
  rw [hint_eq0]
  have hint2 : Integrable (fun q : ℝ × (Fin 3 → ℝ) => pderiv h c (e.symm q)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp
      (by simpa [Function.comp_def, e.symm_apply_apply] using hint)
  rw [MeasureTheory.integral_prod_symm _ hint2]
  obtain ⟨R, hR⟩ := hcp.isCompact.isBounded.subset_closedBall (0 : E4)
  let M : ℝ := max R 0 + 1
  have hMpos : 0 < M := by positivity
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun w : Fin 3 → ℝ => ?_))
  let γ : ℝ → E4 := fun s => e.symm (s, w)
  have hγ_form : ∀ s' : ℝ, γ s' = γ 0 + s' • e4 c := by
    intro s'
    ext i
    by_cases hic : i = c
    · subst hic
      simp [γ, e, ePi, eSplit, e4, Fin.insertNth_apply_same]
    · rcases Fin.exists_succAbove_eq hic with ⟨j, rfl⟩
      simp [γ, e, ePi, eSplit, e4, hic, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNth_apply_succAbove]
  have hγ_der : ∀ s : ℝ, HasDerivAt γ (e4 c) s := by
    intro s
    have hfun : γ = fun s' : ℝ => γ 0 + s' • e4 c := funext hγ_form
    rw [hfun]
    have h1 := (hasDerivAt_const s (γ 0)).fun_add ((hasDerivAt_id s).smul_const (e4 c))
    simpa using h1
  have hγ_cont : Continuous γ := by
    have hfun : γ = fun s' : ℝ => γ 0 + s' • e4 c := funext hγ_form
    rw [hfun]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hder_eq : ∀ s : ℝ, HasDerivAt (fun s' => h (γ s')) (pderiv h c (γ s)) s :=
    fun s => (hh.differentiable (by norm_num) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_der s)
  have hvanish : ∀ s : ℝ, M ≤ |s| → h (γ s) = 0 := by
    intro s hs
    by_contra hne
    have hmem : γ s ∈ closedBall (0 : E4) R := hR (subset_tsupport h hne)
    have hnorm_le : ‖γ s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hsc : (γ s) c = s := by
      simp [γ, e, ePi, eSplit, Fin.insertNth_apply_same]
    have hcoord_le : |s| ≤ ‖γ s‖ := by
      calc |s| = ‖(γ s).ofLp c‖ := by rw [hsc, Real.norm_eq_abs]
        _ ≤ ‖γ s‖ := PiLp.norm_apply_le (γ s) c
    have : M ≤ R := le_trans hs (le_trans hcoord_le hnorm_le)
    linarith [le_max_left R 0]
  have hp_vanish : ∀ s : ℝ, M < |s| → pderiv h c (γ s) = 0 := by
    intro s hs
    have hev : (fun s' => h (γ s')) =ᶠ[𝓝 s] 0 := by
      have hopen : IsOpen {s' : ℝ | M < |s'|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hs] with s' hs'
      exact hvanish s' hs'.le
    have h0 : HasDerivAt (fun s' => h (γ s')) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hder_eq s).unique h0
  have hint_eq : ∫ s : ℝ, pderiv h c (γ s) = ∫ s in (-(M + 1))..(M + 1), pderiv h c (γ s) := by
    rw [intervalIntegral.integral_of_le (by linarith : -(M + 1) ≤ M + 1)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
    by_cases hs : s ∈ Set.Ioc (-(M + 1)) (M + 1)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have hgt : M < |s| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with h1 | h2
        · have : M + 1 ≤ -s := by linarith
          linarith [neg_le_abs s]
        · linarith [le_abs_self s]
      exact hp_vanish s hgt
  change ∫ s : ℝ, pderiv h c (γ s) = 0
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hder_eq s)
    ((hp_cont.comp hγ_cont).intervalIntegrable _ _)]
  rw [hvanish (M + 1) (by rw [abs_of_pos (by linarith)]; linarith),
    hvanish (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), sub_self]

end PiolaJacobi

section OrientedAtlas

open scoped unitInterval

structure BallAtlas (X : Type) [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] where
  m : ℕ
  hm : 0 < m
  φ : Fin m → OpenPartialHomeomorph X E4
  target_eq : ∀ i, (φ i).target = Metric.ball (0 : E4) 2
  smooth_to : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (φ i) (φ i).source
  smooth_symm : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (φ i).symm (Metric.ball (0 : E4) 2)
  cover_unit : ∀ x : X, ∃ i : Fin m, x ∈ (φ i).source ∧ ‖φ i x‖ < 1

structure OrientedBallAtlas (X : Type) [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] extends BallAtlas X where
  det_pos : ∀ i j : Fin m, ∀ x : X, x ∈ (φ i).source → x ∈ (φ j).source →
    0 < (jacMat (φ j ∘ (φ i).symm) (φ i x)).det

lemma exists_ball_chart_at {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (x : X) :
    ∃ ψ : OpenPartialHomeomorph X E4,
      x ∈ ψ.source ∧ ψ x = 0 ∧ ψ.target = Metric.ball (0 : E4) 2 ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ ψ.source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ.symm (Metric.ball (0 : E4) 2) := by
  let e := chartAt E4 x
  have hx_src : x ∈ e.source := mem_chart_source E4 x
  have hex_tgt : e x ∈ e.target := e.map_source hx_src
  rcases Metric.isOpen_iff.mp e.open_target (e x) hex_tgt with ⟨R, hRpos, hRball⟩
  let r : ℝ := R / 2
  have hrpos : 0 < r := by positivity
  have hrne : r ≠ 0 := hrpos.ne'
  let aff : E4 ≃ₜ E4 :=
    (Homeomorph.addRight (-e x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hrne))
  have haff_apply : ∀ y : E4, aff y = r⁻¹ • (y - e x) := by
    intro y; simp [aff, sub_eq_add_neg]
  have haff_symm : ∀ z : E4, aff.symm z = r • z + e x := by
    intro z
    simp [aff, Homeomorph.smulOfNeZero, Units.mk0, Homeomorph.addRight]
  have hball_sub : Metric.ball (0 : E4) 2 ⊆ aff '' e.target := by
    intro z hz
    refine ⟨aff.symm z, ?_, aff.apply_symm_apply z⟩
    apply hRball
    rw [Metric.mem_ball, haff_symm, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hrpos]
    have hz2 : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    calc r * ‖z‖ < r * 2 := mul_lt_mul_of_pos_left hz2 hrpos
      _ = R := by simp [r]
  let e1 : OpenPartialHomeomorph X E4 := e.transHomeomorph aff
  let ψ : OpenPartialHomeomorph X E4 :=
    e1.trans (OpenPartialHomeomorph.ofSet (Metric.ball (0 : E4) 2) Metric.isOpen_ball)
  have hψ_tgt : ψ.target = Metric.ball (0 : E4) 2 := by
    ext z
    simp only [ψ, e1, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, Set.mem_inter_iff,
      Set.mem_preimage, id_eq, and_iff_left_iff_imp]
    intro hz
    have hmem : z ∈ aff '' e.target := hball_sub hz
    rcases hmem with ⟨y, hy, rfl⟩
    simpa [OpenPartialHomeomorph.transHomeomorph_target] using hy
  have hψ_src_sub : ψ.source ⊆ e.source := fun y hy => hy.1
  have hx_ψ : x ∈ ψ.source := by
    refine ⟨hx_src, ?_⟩
    change aff (e x) ∈ Metric.ball (0 : E4) 2
    rw [haff_apply, sub_self, smul_zero]
    exact Metric.mem_ball_self (by norm_num)
  have hψx : ψ x = 0 := by
    change aff (e x) = 0
    rw [haff_apply, sub_self, smul_zero]
  have haff_cd : ContDiff ℝ ∞ aff := by
    have hfun : (aff : E4 → E4) = fun y => r⁻¹ • (y - e x) := funext haff_apply
    rw [hfun]
    exact (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have haff_symm_cd : ContDiff ℝ ∞ aff.symm := by
    have hfun : (aff.symm : E4 → E4) = fun z => r • z + e x := funext haff_symm
    rw [hfun]
    exact (contDiff_id.const_smul r).add contDiff_const
  have hsm_to : ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ ψ.source := by
    have he_cd : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e ψ.source :=
      (contMDiffOn_chart (H := E4) (x := x)).mono hψ_src_sub
    have ha_cd : ContMDiff (𝓡 4) (𝓡 4) ∞ aff := haff_cd.contMDiff
    exact ha_cd.comp_contMDiffOn he_cd
  have hsm_symm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ.symm (Metric.ball (0 : E4) 2) := by
    have hmaps : Set.MapsTo aff.symm (Metric.ball (0 : E4) 2) e.target := by
      intro z hz
      rcases hball_sub hz with ⟨y, hy, hyz⟩
      rwa [← hyz, aff.symm_apply_apply]
    have he_symm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e.symm e.target :=
      contMDiffOn_chart_symm (H := E4) (x := x)
    have ha_symm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ aff.symm (Metric.ball (0 : E4) 2) :=
      haff_symm_cd.contMDiff.contMDiffOn
    exact he_symm.comp ha_symm hmaps
  exact ⟨ψ, hx_ψ, hψx, hψ_tgt, hsm_to, hsm_symm⟩

lemma exists_ballAtlas {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] : Nonempty (BallAtlas X) := by
  choose ψ hψ_mem hψ_zero hψ_tgt hψ_to hψ_symm using fun x : X => exists_ball_chart_at (X := X) x
  let V : X → Set X := fun x => (ψ x).source ∩ (ψ x) ⁻¹' Metric.ball (0 : E4) 1
  have hVopen : ∀ x : X, IsOpen (V x) := fun x =>
    (ψ x).continuousOn_toFun.isOpen_inter_preimage (ψ x).open_source Metric.isOpen_ball
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, V x := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, hψ_mem x, ?_⟩
    simp [hψ_zero x]
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hVopen hcov
  have hFne : F.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ x₀)) with ⟨y, hyF, _⟩
    exact ⟨y, hyF⟩
  let eqF := F.equivFin.symm
  refine ⟨{
    m := F.card
    hm := Finset.card_pos.mpr hFne
    φ := fun i => ψ (eqF i).1
    target_eq := fun i => hψ_tgt (eqF i).1
    smooth_to := fun i => hψ_to (eqF i).1
    smooth_symm := fun i => hψ_symm (eqF i).1
    cover_unit := fun x => by
      rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ x)) with ⟨y, hyF, hxV⟩
      refine ⟨F.equivFin ⟨y, hyF⟩, ?_, ?_⟩
      · simpa [eqF] using hxV.1
      · simpa [eqF, Metric.mem_ball, dist_zero_right] using hxV.2
  }⟩

lemma trans_contDiffOn {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m) :
    ContDiffOn ℝ ∞ (A.φ j ∘ (A.φ i).symm)
      (Metric.ball (0 : E4) 2 ∩ (A.φ i).symm ⁻¹' (A.φ j).source) := by
  have hmaps : Set.MapsTo (A.φ i).symm
      (Metric.ball (0 : E4) 2 ∩ (A.φ i).symm ⁻¹' (A.φ j).source) (A.φ j).source :=
    fun _ hz => hz.2
  have hmd : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (A.φ j ∘ (A.φ i).symm)
      (Metric.ball (0 : E4) 2 ∩ (A.φ i).symm ⁻¹' (A.φ j).source) :=
    (A.smooth_to j).comp ((A.smooth_symm i).mono Set.inter_subset_left) hmaps
  exact contMDiffOn_iff_contDiffOn.mp hmd

lemma trans_open {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m) :
    IsOpen (Metric.ball (0 : E4) 2 ∩ (A.φ i).symm ⁻¹' (A.φ j).source) := by
  rw [← A.target_eq i]
  exact (A.φ i).isOpen_inter_preimage_symm (A.φ j).open_source

lemma trans_contDiffAt {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m) {x : X}
    (hi : x ∈ (A.φ i).source) (hj : x ∈ (A.φ j).source) :
    ContDiffAt ℝ ∞ (A.φ j ∘ (A.φ i).symm) (A.φ i x) := by
  have hmem : A.φ i x ∈ Metric.ball (0 : E4) 2 ∩ (A.φ i).symm ⁻¹' (A.φ j).source := by
    refine ⟨(A.target_eq i) ▸ (A.φ i).map_source hi, ?_⟩
    simpa [(A.φ i).left_inv hi] using hj
  exact (trans_contDiffOn A i j).contDiffAt ((trans_open A i j).mem_nhds hmem)

lemma trans_jacMat_mul {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j k : Fin A.m) {x : X}
    (hi : x ∈ (A.φ i).source) (hj : x ∈ (A.φ j).source) (hk : x ∈ (A.φ k).source) :
    jacMat (A.φ k ∘ (A.φ j).symm) (A.φ j x) * jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i x) =
      jacMat (A.φ k ∘ (A.φ i).symm) (A.φ i x) := by
  have h1 : DifferentiableAt ℝ (A.φ j ∘ (A.φ i).symm) (A.φ i x) :=
    (trans_contDiffAt A i j hi hj).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (A.φ k ∘ (A.φ j).symm) (A.φ j x) :=
    (trans_contDiffAt A j k hj hk).differentiableAt (by simp)
  have hval : (A.φ j ∘ (A.φ i).symm) (A.φ i x) = A.φ j x := by
    simp [(A.φ i).left_inv hi]
  have hcomp := jacMat_comp (A.φ k ∘ (A.φ j).symm) (A.φ j ∘ (A.φ i).symm) (A.φ i x) h1 (hval ▸ h2)
  rw [hval] at hcomp
  rw [← hcomp]
  have hev : ((A.φ k ∘ (A.φ j).symm) ∘ (A.φ j ∘ (A.φ i).symm)) =ᶠ[𝓝 (A.φ i x)]
      (A.φ k ∘ (A.φ i).symm) := by
    have hmem : A.φ i x ∈ Metric.ball (0 : E4) 2 ∩ (A.φ i).symm ⁻¹' (A.φ j).source := by
      refine ⟨(A.target_eq i) ▸ (A.φ i).map_source hi, ?_⟩
      simpa [(A.φ i).left_inv hi] using hj
    filter_upwards [(trans_open A i j).mem_nhds hmem] with z hz
    simp only [Function.comp_apply]
    rw [(A.φ j).left_inv hz.2]
  ext r c
  simp only [jacMat]
  have hevr : (fun z => (((A.φ k ∘ (A.φ j).symm) ∘ (A.φ j ∘ (A.φ i).symm)) z).ofLp r) =ᶠ[𝓝 (A.φ i x)]
      (fun z => ((A.φ k ∘ (A.φ i).symm) z).ofLp r) := hev.mono (fun z hz => congrArg (fun v : E4 => v.ofLp r) hz)
  rw [hevr.fderiv_eq]

lemma trans_jacMat_self {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i : Fin A.m) {x : X} (hi : x ∈ (A.φ i).source) :
    jacMat (A.φ i ∘ (A.φ i).symm) (A.φ i x) = 1 := by
  have hev : (A.φ i ∘ (A.φ i).symm) =ᶠ[𝓝 (A.φ i x)] id := by
    have hmem : A.φ i x ∈ (A.φ i).target := (A.φ i).map_source hi
    filter_upwards [(A.φ i).open_target.mem_nhds hmem] with z hz
    exact (A.φ i).right_inv hz
  rw [jacMat_eq_toMatrix _ _ (differentiableAt_id.congr_of_eventuallyEq hev)]
  rw [hev.fderiv_eq, fderiv_id]
  exact LinearMap.toMatrix_id _

lemma trans_det_ne_zero {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m) {x : X}
    (hi : x ∈ (A.φ i).source) (hj : x ∈ (A.φ j).source) :
    (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i x)).det ≠ 0 := by
  have hmul : (jacMat (A.φ i ∘ (A.φ j).symm) (A.φ j x)).det *
      (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i x)).det = 1 := by
    rw [← Matrix.det_mul, trans_jacMat_mul A i j i hi hj hi, trans_jacMat_self A i hi, Matrix.det_one]
  exact right_ne_zero_of_mul_eq_one hmul

noncomputable def transSign {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m) (x : X) : ℝ :=
  if 0 < (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i x)).det then 1 else -1

lemma transSign_mul_self {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m) (x : X) :
    transSign A i j x * transSign A i j x = 1 := by
  unfold transSign; split_ifs <;> norm_num

lemma transSign_self {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i : Fin A.m) {x : X} (hi : x ∈ (A.φ i).source) :
    transSign A i i x = 1 := by
  simp [transSign, trans_jacMat_self A i hi]

lemma transSign_cocycle {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j k : Fin A.m) {x : X}
    (hi : x ∈ (A.φ i).source) (hj : x ∈ (A.φ j).source) (hk : x ∈ (A.φ k).source) :
    transSign A j k x * transSign A i j x = transSign A i k x := by
  have h1 := trans_det_ne_zero A i j hi hj
  have h2 := trans_det_ne_zero A j k hj hk
  have hmul : (jacMat (A.φ k ∘ (A.φ j).symm) (A.φ j x)).det *
      (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i x)).det =
      (jacMat (A.φ k ∘ (A.φ i).symm) (A.φ i x)).det := by
    rw [← Matrix.det_mul, trans_jacMat_mul A i j k hi hj hk]
  unfold transSign
  rw [← hmul]
  rcases lt_or_gt_of_ne h2 with h2lt | h2gt <;> rcases lt_or_gt_of_ne h1 with h1lt | h1gt
  · rw [if_neg (not_lt.mpr h2lt.le), if_neg (not_lt.mpr h1lt.le),
      if_pos (mul_pos_of_neg_of_neg h2lt h1lt)]; norm_num
  · rw [if_neg (not_lt.mpr h2lt.le), if_pos h1gt,
      if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h2lt h1gt).le)]; norm_num
  · rw [if_pos h2gt, if_neg (not_lt.mpr h1lt.le),
      if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h2gt h1lt).le)]; norm_num
  · rw [if_pos h2gt, if_pos h1gt, if_pos (mul_pos h2gt h1gt)]; norm_num

lemma transSign_eventually_eq {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m) {x : X}
    (hi : x ∈ (A.φ i).source) (hj : x ∈ (A.φ j).source) :
    transSign A i j =ᶠ[𝓝 x] fun _ => transSign A i j x := by
  have hcont_det : ContinuousAt (fun z => (jacMat (A.φ j ∘ (A.φ i).symm) z).det) (A.φ i x) := by
    have hcd := trans_contDiffAt A i j hi hj
    have hentry_cont : ∀ r c : Fin 4, ContinuousAt (fun z => jacMat (A.φ j ∘ (A.φ i).symm) z r c) (A.φ i x) := by
      intro r c
      have hcoord : ContDiffAt ℝ 2 (fun z => ((A.φ j ∘ (A.φ i).symm) z).ofLp r) (A.φ i x) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffAt.comp (A.φ i x) hcd).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hfd_c : ContinuousAt (fderiv ℝ (fun z => ((A.φ j ∘ (A.φ i).symm) z).ofLp r)) (A.φ i x) :=
        (hcoord.fderiv_right (m := 1) (by norm_num)).continuousAt
      exact hfd_c.clm_apply continuousAt_const
    have hfun : (fun z => (jacMat (A.φ j ∘ (A.φ i).symm) z).det) =
        fun z => ∑ π : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign π : ℝ) * ∏ c : Fin 4, jacMat (A.φ j ∘ (A.φ i).symm) z (π c) c := by
      funext z
      rw [Matrix.det_apply']
    rw [hfun]
    have hprod_c : ∀ (π : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)),
        ContinuousAt (fun z => ∏ c ∈ s, jacMat (A.φ j ∘ (A.φ i).symm) z (π c) c) (A.φ i x) := by
      intro π s
      induction s using Finset.cons_induction with
      | empty => simpa using continuousAt_const
      | cons a s ha ih =>
        have hstep : (fun z => ∏ c ∈ Finset.cons a s ha, jacMat (A.φ j ∘ (A.φ i).symm) z (π c) c) =
            fun z => jacMat (A.φ j ∘ (A.φ i).symm) z (π a) a *
              ∏ c ∈ s, jacMat (A.φ j ∘ (A.φ i).symm) z (π c) c := by
          funext z; exact Finset.prod_cons ha
        rw [hstep]
        exact (hentry_cont (π a) a).mul ih
    have hsum_c : ∀ s : Finset (Equiv.Perm (Fin 4)),
        ContinuousAt (fun z => ∑ π ∈ s,
          (Equiv.Perm.sign π : ℝ) * ∏ c : Fin 4, jacMat (A.φ j ∘ (A.φ i).symm) z (π c) c) (A.φ i x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuousAt_const
      | cons π s hπ ih =>
        have hstep : (fun z => ∑ π' ∈ Finset.cons π s hπ,
            (Equiv.Perm.sign π' : ℝ) * ∏ c : Fin 4, jacMat (A.φ j ∘ (A.φ i).symm) z (π' c) c) =
            fun z => (Equiv.Perm.sign π : ℝ) * ∏ c : Fin 4, jacMat (A.φ j ∘ (A.φ i).symm) z (π c) c +
              ∑ π' ∈ s, (Equiv.Perm.sign π' : ℝ) * ∏ c : Fin 4, jacMat (A.φ j ∘ (A.φ i).symm) z (π' c) c := by
          funext z; exact Finset.sum_cons hπ
        rw [hstep]
        exact (continuousAt_const.mul (hprod_c π Finset.univ)).add ih
    exact hsum_c Finset.univ
  have hdet_x : ContinuousAt (fun y => (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i y)).det) x :=
    hcont_det.comp ((A.φ i).continuousAt hi)
  have hne := trans_det_ne_zero A i j hi hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : ∀ᶠ y in 𝓝 x, (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i y)).det < 0 :=
      hdet_x.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
    filter_upwards [hev] with y hy
    simp [transSign, not_lt.mpr hy.le, not_lt.mpr hlt.le]
  · have hev : ∀ᶠ y in 𝓝 x, 0 < (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i y)).det :=
      hdet_x.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
    filter_upwards [hev] with y hy
    simp [transSign, hy, hgt]

lemma exists_homotopy_step_count {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (H : C(I × X, X)) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : X, ∀ k : Fin N, ∃ j : Fin A.m,
      ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
        H (t, x) ∈ (A.φ j).source := by
  have hpt : ∀ (p : I × X), ∃ (r : ℝ) (U : Set X) (j : Fin A.m),
      0 < r ∧ IsOpen U ∧ p.2 ∈ U ∧
      ∀ (t : I) (y : X), dist t p.1 < r → y ∈ U → H (t, y) ∈ (A.φ j).source := by
    intro ⟨t, x⟩
    obtain ⟨j, hj, _⟩ := A.cover_unit (H (t, x))
    have hopen : IsOpen (H ⁻¹' (A.φ j).source) := (A.φ j).open_source.preimage H.continuous
    rcases isOpen_prod_iff.mp hopen t x hj with ⟨V, U, hVopen, hUopen, htV, hxU, hsub⟩
    rcases Metric.isOpen_iff.mp hVopen t htV with ⟨r, hrpos, hrball⟩
    exact ⟨r, U, j, hrpos, hUopen, hxU, fun t' y ht' hy => hsub ⟨hrball ht', hy⟩⟩
  have hfor_x : ∀ x : X, ∃ (δ : ℝ) (U : Set X), 0 < δ ∧ IsOpen U ∧ x ∈ U ∧
      ∀ (a b : ℝ), b - a ≤ δ → ∃ j : Fin A.m,
        ∀ (t : I) (y : X), a ≤ (t : ℝ) → (t : ℝ) ≤ b → y ∈ U → H (t, y) ∈ (A.φ j).source := by
    intro x
    choose r U j hr hU hxU hmap using fun t : I => hpt (t, x)
    have hcov : (Set.univ : Set I) ⊆ ⋃ t : I, Metric.ball t (r t / 2) := by
      intro t _
      exact Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (by linarith [hr t])⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun t : I => Metric.ball t (r t / 2)) (fun _ => Metric.isOpen_ball) hcov
    have hFne : F.Nonempty := by
      rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ (0 : I))) with ⟨t, htF, _⟩
      exact ⟨t, htF⟩
    obtain ⟨tMin, htMinF, htMin⟩ := Finset.exists_min_image F (fun t => r t / 2) hFne
    let δ : ℝ := r tMin / 2
    have hδ : 0 < δ := half_pos (hr tMin)
    let Ux : Set X := ⋂ t ∈ F, U t
    have hUx_open : IsOpen Ux := isOpen_biInter_finset (fun t _ => hU t)
    have hxUx : x ∈ Ux := Set.mem_iInter₂.mpr (fun t _ => hxU t)
    refine ⟨δ, Ux, hδ, hUx_open, hxUx, ?_⟩
    intro a b hab
    by_cases hne : ∃ t₀ : I, a ≤ (t₀ : ℝ) ∧ (t₀ : ℝ) ≤ b
    · rcases hne with ⟨t₀, ha0, hb0⟩
      rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ t₀)) with ⟨tc, htcF, ht0ball⟩
      refine ⟨j tc, fun t y hat htb hy => ?_⟩
      apply hmap tc t y ?_ (Set.mem_iInter₂.mp hy tc htcF)
      have hd1 : dist t t₀ ≤ δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        constructor <;> linarith
      have hd2 : dist t₀ tc < r tc / 2 := ht0ball
      have hd3 : δ ≤ r tc / 2 := htMin tc htcF
      linarith [dist_triangle t t₀ tc]
    · refine ⟨⟨0, A.hm⟩, fun t _ hat htb _ => False.elim (hne ⟨t, hat, htb⟩)⟩
  choose δ U hδ hU hxU hsub using hfor_x
  have hcovX : (Set.univ : Set X) ⊆ ⋃ x : X, U x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨FX, hFX⟩ := isCompact_univ.elim_finite_subcover U hU hcovX
  have hFXne : FX.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rcases Set.mem_iUnion₂.mp (hFX (Set.mem_univ x₀)) with ⟨y, hyF, _⟩
    exact ⟨y, hyF⟩
  obtain ⟨xMin, hxMinF, hxMin⟩ := Finset.exists_min_image FX δ hFXne
  have hδ0 : 0 < δ xMin := hδ xMin
  let N : ℕ := max 1 (Nat.ceil (1 / δ xMin))
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hNle : 1 / (N : ℝ) ≤ δ xMin := by
    have h1 : 1 / δ xMin ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_le_iff₀ hNreal]
    rw [div_le_iff₀ hδ0] at h1
    linarith
  refine ⟨N, hNpos, fun x k => ?_⟩
  rcases Set.mem_iUnion₂.mp (hFX (Set.mem_univ x)) with ⟨y, hyF, hxUy⟩
  have hlen : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) ≤ δ y := by
    have hsub_eq : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
    rw [hsub_eq]
    exact le_trans hNle (hxMin y hyF)
  obtain ⟨j, hj⟩ := hsub y ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) hlen
  exact ⟨j, fun t hat htb => hj t x hat htb hxUy⟩

lemma transSign_const_on_Icc {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (i j : Fin A.m)
    (γ : I → X) (hγ : Continuous γ) (a b : I) (hab : a ≤ b)
    (hi : ∀ t : I, a ≤ t → t ≤ b → γ t ∈ (A.φ i).source)
    (hj : ∀ t : I, a ≤ t → t ≤ b → γ t ∈ (A.φ j).source) :
    transSign A i j (γ a) = transSign A i j (γ b) := by
  let S : Set I := Set.Icc a b
  have hSconn : IsConnected S := isConnected_Icc hab
  let T : Set I := {t ∈ S | transSign A i j (γ t) = transSign A i j (γ a)}
  let U : Set I := {t ∈ S | transSign A i j (γ t) ≠ transSign A i j (γ a)}
  have hloc : ∀ t ∈ S, ∀ᶠ t' in 𝓝 t, transSign A i j (γ t') = transSign A i j (γ t) := by
    intro t ht
    exact hγ.continuousAt.preimage_mem_nhds (transSign_eventually_eq A i j (hi t ht.1 ht.2) (hj t ht.1 ht.2))
  have hTopen : IsOpen {t : I | ∃ V, IsOpen V ∧ t ∈ V ∧ ∀ t' ∈ V ∩ S,
      transSign A i j (γ t') = transSign A i j (γ a)} := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨V, hVopen, htV, hVeq⟩
    exact Filter.mem_of_superset (hVopen.mem_nhds htV) (fun s hs => ⟨V, hVopen, hs, hVeq⟩)
  have hUopen : IsOpen {t : I | ∃ V, IsOpen V ∧ t ∈ V ∧ ∀ t' ∈ V ∩ S,
      transSign A i j (γ t') ≠ transSign A i j (γ a)} := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨V, hVopen, htV, hVne⟩
    exact Filter.mem_of_superset (hVopen.mem_nhds htV) (fun s hs => ⟨V, hVopen, hs, hVne⟩)
  let O1 : Set I := {t : I | ∃ V, IsOpen V ∧ t ∈ V ∧ ∀ t' ∈ V ∩ S,
      transSign A i j (γ t') = transSign A i j (γ a)}
  let O2 : Set I := {t : I | ∃ V, IsOpen V ∧ t ∈ V ∧ ∀ t' ∈ V ∩ S,
      transSign A i j (γ t') ≠ transSign A i j (γ a)}
  have hcov : S ⊆ O1 ∪ O2 := by
    intro t ht
    rcases _root_.mem_nhds_iff.mp (hloc t ht) with ⟨V, hVsub, hVopen, htV⟩
    by_cases heq : transSign A i j (γ t) = transSign A i j (γ a)
    · left; exact ⟨V, hVopen, htV, fun t' ht' => (hVsub ht'.1).trans heq⟩
    · right; exact ⟨V, hVopen, htV, fun t' ht' => by rw [hVsub ht'.1]; exact heq⟩
  have hdisj : S ∩ (O1 ∩ O2) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht h1 h2
    rcases h1 with ⟨V1, _, ht1, h1⟩
    rcases h2 with ⟨V2, _, ht2, h2⟩
    exact h2 t ⟨ht2, ht⟩ (h1 t ⟨ht1, ht⟩)
  have haO1 : a ∈ S ∩ O1 := by
    refine ⟨⟨le_rfl, hab⟩, ?_⟩
    rcases _root_.mem_nhds_iff.mp (hloc a ⟨le_rfl, hab⟩) with ⟨V, hVsub, hVopen, haV⟩
    exact ⟨V, hVopen, haV, fun t' ht' => hVsub ht'.1⟩
  have hO2empty : (S ∩ O2).Nonempty → False := by
    intro hne2
    have hnot := hSconn.isPreconnected O1 O2 hTopen hUopen hcov ⟨a, haO1⟩ hne2
    rcases hnot with ⟨t, htS, ht1, ht2⟩
    have : t ∈ S ∩ (O1 ∩ O2) := ⟨htS, ht1, ht2⟩
    rw [hdisj] at this
    exact this
  have hbS : b ∈ S := ⟨hab, le_rfl⟩
  rcases hcov hbS with hb1 | hb2
  · rcases hb1 with ⟨V, _, hbV, hVeq⟩
    exact (hVeq b ⟨hbV, hbS⟩).symm
  · exact False.elim (hO2empty ⟨b, hbS, hb2⟩)

noncomputable def gridPt (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : I :=
  ⟨(k : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)⟩

lemma gridPt_zero (N : ℕ) (hN : 0 < N) : gridPt N hN 0 (Nat.zero_le N) = 0 := by
  ext; simp [gridPt]

lemma gridPt_self (N : ℕ) (hN : 0 < N) : gridPt N hN N le_rfl = 1 := by
  ext; simp [gridPt, (Nat.cast_pos.mpr hN).ne']

noncomputable def chainSign {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (H : C(I × X, X))
    (N : ℕ) (hN : 0 < N) (i₀ : Fin A.m) (i : Fin A.m) (x : X) (c : Fin N → Fin A.m) : ℝ :=
  transSign A i (c ⟨0, hN⟩) x *
    (∏ k : Fin (N - 1),
      transSign A (c ⟨k.1, by omega⟩) (c ⟨k.1 + 1, by omega⟩)
        (H (gridPt N hN (k.1 + 1) (by omega), x))) *
    transSign A (c ⟨N - 1, by omega⟩) i₀ (H (1, x))

lemma chainSign_indep {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (A : BallAtlas X) (H : C(I × X, X))
    (N : ℕ) (hN : 0 < N) (i₀ : Fin A.m) (i : Fin A.m) (x : X)
    (hH0 : H (0, x) = x) (hi : x ∈ (A.φ i).source) (hi₀ : H (1, x) ∈ (A.φ i₀).source)
    (c c' : Fin N → Fin A.m)
    (hc : ∀ k : Fin N, ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
      H (t, x) ∈ (A.φ (c k)).source)
    (hc' : ∀ k : Fin N, ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
      H (t, x) ∈ (A.φ (c' k)).source) :
    chainSign A H N hN i₀ i x c = chainSign A H N hN i₀ i x c' := by
  have hseg : ∀ k : Fin N,
      transSign A (c k) (c' k) (H (gridPt N hN k.1 (le_of_lt k.2), x)) =
      transSign A (c k) (c' k) (H (gridPt N hN (k.1 + 1) k.2, x)) := by
    intro k
    have hle : gridPt N hN k.1 (le_of_lt k.2) ≤ gridPt N hN (k.1 + 1) k.2 := by
      show ((k.1 : ℝ) / (N : ℝ)) ≤ (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ))
      push_cast
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
    refine transSign_const_on_Icc A (c k) (c' k) (fun t => H (t, x))
      (H.continuous.comp (continuous_id.prodMk continuous_const)) _ _ hle ?_ ?_
    · intro t h1 h2
      have h1' : (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ ((k.1 : ℝ) + 1) / (N : ℝ) := by
        have h := Subtype.coe_le_coe.mpr h2
        simpa [gridPt, Nat.cast_add] using h
      exact hc k t h1' h2'
    · intro t h1 h2
      have h1' : (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) := h1
      have h2' : (t : ℝ) ≤ ((k.1 : ℝ) + 1) / (N : ℝ) := by
        have h := Subtype.coe_le_coe.mpr h2
        simpa [gridPt, Nat.cast_add] using h
      exact hc' k t h1' h2'
  have hmem_l : ∀ k : Fin N, H (gridPt N hN k.1 (le_of_lt k.2), x) ∈ (A.φ (c k)).source := by
    intro k
    apply hc k _ le_rfl
    show (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 : ℝ) + 1) / (N : ℝ)
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have hmem_r : ∀ k : Fin N, H (gridPt N hN (k.1 + 1) k.2, x) ∈ (A.φ (c k)).source := by
    intro k
    apply hc k _ _ (by simp [gridPt])
    show (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have hmem_l' : ∀ k : Fin N, H (gridPt N hN k.1 (le_of_lt k.2), x) ∈ (A.φ (c' k)).source := by
    intro k
    apply hc' k _ le_rfl
    show (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 : ℝ) + 1) / (N : ℝ)
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have hmem_r' : ∀ k : Fin N, H (gridPt N hN (k.1 + 1) k.2, x) ∈ (A.φ (c' k)).source := by
    intro k
    apply hc' k _ _ (by simp [gridPt])
    show (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  let stepFactor : (Fin N → Fin A.m) → ℕ → ℝ := fun d k =>
    if hk : k + 1 < N then
      transSign A (d ⟨k, by omega⟩) (d ⟨k + 1, hk⟩)
        (H (gridPt N hN (k + 1) (le_of_lt hk), x))
    else 1
  have hpref : ∀ (m : ℕ) (hm : m < N),
      transSign A i (c ⟨0, hN⟩) x *
        (∏ k ∈ Finset.range m, stepFactor c k) *
        transSign A (c ⟨m, hm⟩) (c' ⟨m, hm⟩) (H (gridPt N hN (m + 1) hm, x)) =
      transSign A i (c' ⟨0, hN⟩) x *
        (∏ k ∈ Finset.range m, stepFactor c' k) := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      rw [← hseg ⟨0, hN⟩, gridPt_zero, hH0]
      rw [mul_comm, transSign_cocycle A i (c ⟨0, hN⟩) (c' ⟨0, hN⟩) hi
        (by simpa [gridPt_zero, hH0] using hmem_l ⟨0, hN⟩)
        (by simpa [gridPt_zero, hH0] using hmem_l' ⟨0, hN⟩)]
    | succ m ih =>
      intro hm
      have hm' : m < N := by omega
      have hih := ih hm'
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      let pM := H (gridPt N hN (m + 1) hm', x)
      have hsf_c : stepFactor c m = transSign A (c ⟨m, hm'⟩) (c ⟨m + 1, hm⟩) pM := by
        simp [stepFactor, hm, pM]
      have hsf_c' : stepFactor c' m = transSign A (c' ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM := by
        simp [stepFactor, hm, pM]
      rw [hsf_c, hsf_c']
      have h_cm : pM ∈ (A.φ (c ⟨m, hm'⟩)).source := hmem_r ⟨m, hm'⟩
      have h_cm' : pM ∈ (A.φ (c' ⟨m, hm'⟩)).source := hmem_r' ⟨m, hm'⟩
      have h_cm1 : pM ∈ (A.φ (c ⟨m + 1, hm⟩)).source := hmem_l ⟨m + 1, hm⟩
      have h_cm1' : pM ∈ (A.φ (c' ⟨m + 1, hm⟩)).source := hmem_l' ⟨m + 1, hm⟩
      have hstep : transSign A (c ⟨m, hm'⟩) (c ⟨m + 1, hm⟩) pM *
          transSign A (c ⟨m + 1, hm⟩) (c' ⟨m + 1, hm⟩) pM =
          transSign A (c ⟨m, hm'⟩) (c' ⟨m, hm'⟩) pM *
          transSign A (c' ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM := by
        have h1 : transSign A (c ⟨m + 1, hm⟩) (c' ⟨m + 1, hm⟩) pM *
            transSign A (c ⟨m, hm'⟩) (c ⟨m + 1, hm⟩) pM =
            transSign A (c ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM :=
          transSign_cocycle A _ _ _ h_cm h_cm1 h_cm1'
        have h2 : transSign A (c' ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM *
            transSign A (c ⟨m, hm'⟩) (c' ⟨m, hm'⟩) pM =
            transSign A (c ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM :=
          transSign_cocycle A _ _ _ h_cm h_cm' h_cm1'
        linarith [mul_comm (transSign A (c ⟨m, hm'⟩) (c ⟨m + 1, hm⟩) pM)
            (transSign A (c ⟨m + 1, hm⟩) (c' ⟨m + 1, hm⟩) pM),
          mul_comm (transSign A (c ⟨m, hm'⟩) (c' ⟨m, hm'⟩) pM)
            (transSign A (c' ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM)]
      rw [← hseg ⟨m + 1, hm⟩]
      calc transSign A i (c ⟨0, hN⟩) x *
            ((∏ k ∈ Finset.range m, stepFactor c k) *
              transSign A (c ⟨m, hm'⟩) (c ⟨m + 1, hm⟩) pM) *
            transSign A (c ⟨m + 1, hm⟩) (c' ⟨m + 1, hm⟩) pM
          = (transSign A i (c ⟨0, hN⟩) x * (∏ k ∈ Finset.range m, stepFactor c k)) *
            (transSign A (c ⟨m, hm'⟩) (c ⟨m + 1, hm⟩) pM *
              transSign A (c ⟨m + 1, hm⟩) (c' ⟨m + 1, hm⟩) pM) := by ring
        _ = (transSign A i (c ⟨0, hN⟩) x * (∏ k ∈ Finset.range m, stepFactor c k) *
              transSign A (c ⟨m, hm'⟩) (c' ⟨m, hm'⟩) pM) *
            transSign A (c' ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM := by rw [hstep]; ring
        _ = transSign A i (c' ⟨0, hN⟩) x *
              ((∏ k ∈ Finset.range m, stepFactor c' k) *
              transSign A (c' ⟨m, hm'⟩) (c' ⟨m + 1, hm⟩) pM) := by rw [hih]; ring
  have hfin := hpref (N - 1) (by omega)
  have hgridN : gridPt N hN (N - 1 + 1) (by omega) = 1 := by
    have hEq : N - 1 + 1 = N := by omega
    ext; simp [gridPt, hEq, (Nat.cast_pos.mpr hN).ne']
  rw [hgridN] at hfin
  have hprod_fin : ∀ d : Fin N → Fin A.m,
      (∏ k : Fin (N - 1), transSign A (d ⟨k.1, by omega⟩) (d ⟨k.1 + 1, by omega⟩)
        (H (gridPt N hN (k.1 + 1) (by omega), x))) =
      ∏ k ∈ Finset.range (N - 1), stepFactor d k := by
    intro d
    rw [← Fin.prod_univ_eq_prod_range (fun k => stepFactor d k)]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    have hlt : k.1 + 1 < N := by omega
    simp [stepFactor, hlt]
  have hlast : transSign A (c ⟨N - 1, by omega⟩) i₀ (H (1, x)) =
      transSign A (c ⟨N - 1, by omega⟩) (c' ⟨N - 1, by omega⟩) (H (1, x)) *
      transSign A (c' ⟨N - 1, by omega⟩) i₀ (H (1, x)) := by
    rw [mul_comm]
    exact (transSign_cocycle A _ _ _
      (by simpa [hgridN] using hmem_r ⟨N - 1, by omega⟩)
      (by simpa [hgridN] using hmem_r' ⟨N - 1, by omega⟩) hi₀).symm
  unfold chainSign
  rw [hprod_fin c, hprod_fin c', hlast]
  calc transSign A i (c ⟨0, hN⟩) x * (∏ k ∈ Finset.range (N - 1), stepFactor c k) *
        (transSign A (c ⟨N - 1, by omega⟩) (c' ⟨N - 1, by omega⟩) (H (1, x)) *
          transSign A (c' ⟨N - 1, by omega⟩) i₀ (H (1, x)))
      = (transSign A i (c ⟨0, hN⟩) x * (∏ k ∈ Finset.range (N - 1), stepFactor c k) *
          transSign A (c ⟨N - 1, by omega⟩) (c' ⟨N - 1, by omega⟩) (H (1, x))) *
        transSign A (c' ⟨N - 1, by omega⟩) i₀ (H (1, x)) := by ring
    _ = transSign A i (c' ⟨0, hN⟩) x * (∏ k ∈ Finset.range (N - 1), stepFactor c' k) *
          transSign A (c' ⟨N - 1, by omega⟩) i₀ (H (1, x)) := by rw [hfin]

noncomputable def refl0Lin : E4 ≃ₗ[ℝ] E4 where
  toFun v := WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then -v.ofLp i else v.ofLp i)
  invFun v := WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then -v.ofLp i else v.ofLp i)
  map_add' u v := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv v := by
    ext i
    change (if i = 0 then -(if i = 0 then -v.ofLp i else v.ofLp i) else if i = 0 then -v.ofLp i else v.ofLp i) = v.ofLp i
    split_ifs <;> ring
  right_inv v := by
    ext i
    change (if i = 0 then -(if i = 0 then -v.ofLp i else v.ofLp i) else if i = 0 then -v.ofLp i else v.ofLp i) = v.ofLp i
    split_ifs <;> ring

noncomputable def refl0 : E4 ≃ₜ E4 :=
  refl0Lin.toContinuousLinearEquiv.toHomeomorph

lemma refl0_apply (v : E4) (i : Fin 4) : (refl0 v).ofLp i = if i = 0 then -v.ofLp i else v.ofLp i :=
  rfl

lemma refl0_symm_eq : refl0.symm = refl0 := by
  ext v i; rfl

lemma refl0_norm (v : E4) : ‖refl0 v‖ = ‖v‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [refl0_apply]
  split_ifs <;> simp

lemma refl0_contDiff : ContDiff ℝ ∞ refl0 :=
  refl0Lin.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

lemma jacMat_refl0 (y : E4) : (jacMat refl0 y).det = -1 := by
  have hmat : jacMat refl0 y = Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1) := by
    ext r c
    have hlin : (fun z : E4 => (refl0 z).ofLp r) =
        fun z => (if r = 0 then (-1 : ℝ) else 1) * (EuclideanSpace.proj r z) := by
      funext z
      rw [refl0_apply]
      split_ifs <;> simp
    rw [jacMat, hlin]
    have hfd : HasFDerivAt (fun z : E4 => (if r = 0 then (-1 : ℝ) else 1) * (EuclideanSpace.proj r z))
        ((if r = 0 then (-1 : ℝ) else 1) • EuclideanSpace.proj (𝕜 := ℝ) r) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.const_mul _
    rw [hfd.fderiv]
    simp only [smul_apply, smul_eq_mul, Matrix.diagonal_apply, e4]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  rw [hmat, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_four]

lemma exists_oriented_ballAtlas {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X] :
    Nonempty (OrientedBallAtlas X) := by
  obtain ⟨x₀, hhom⟩ := (contractible_iff_id_nullhomotopic X).mp ‹ContractibleSpace X›
  obtain ⟨H⟩ := hhom
  let _ : Nonempty X := ⟨x₀⟩
  obtain ⟨A⟩ := exists_ballAtlas (X := X)
  obtain ⟨N, hN, hstep⟩ := exists_homotopy_step_count A H.toContinuousMap
  obtain ⟨i₀, hi₀, _⟩ := A.cover_unit x₀
  have hH0 : ∀ x : X, H.toContinuousMap (0, x) = x := fun x => H.map_zero_left x
  have hH1 : ∀ x : X, H.toContinuousMap (1, x) = x₀ := fun x => H.map_one_left x
  choose cOf hcOf using hstep
  let epsPt : Fin A.m → X → ℝ := fun i x =>
    chainSign A H.toContinuousMap N hN i₀ i x (cOf x)
  have heps_eq : ∀ (i : Fin A.m) (x : X) (c : Fin N → Fin A.m),
      x ∈ (A.φ i).source →
      (∀ k : Fin N, ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
        H.toContinuousMap (t, x) ∈ (A.φ (c k)).source) →
      epsPt i x = chainSign A H.toContinuousMap N hN i₀ i x c :=
    fun i x c hi hc => chainSign_indep A H.toContinuousMap N hN i₀ i x (hH0 x) hi
      (by simpa [hH1 x] using hi₀) (cOf x) c (hcOf x) hc
  have heps_cocycle : ∀ (i j : Fin A.m) (x : X),
      x ∈ (A.φ i).source → x ∈ (A.φ j).source →
      epsPt j x = transSign A j i x * epsPt i x := by
    intro i j x hi hj
    simp only [epsPt, chainSign]
    have h0 : x ∈ (A.φ (cOf x ⟨0, hN⟩)).source := by
      have h := hcOf x ⟨0, hN⟩ 0 (by simp) (by positivity)
      simpa [hH0 x] using h
    have hc := transSign_cocycle A j i (cOf x ⟨0, hN⟩) hj hi h0
    rw [← hc]
    ring
  have heps_loc : ∀ (i : Fin A.m) (x : X), x ∈ (A.φ i).source →
      epsPt i =ᶠ[𝓝 x] fun _ => epsPt i x := by
    intro i x hi
    -- Tube lemma: cOf x remains valid on an open neighborhood U of x!
    have hvalid_k : ∀ k : Fin N, ∀ᶠ y in 𝓝 x,
        ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
          H.toContinuousMap (t, y) ∈ (A.φ (cOf x k)).source := by
      intro k
      let K : Set I := {t : I | (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ)}
      have hKcp : IsCompact K := by
        have hcl : IsClosed K :=
          (isClosed_le continuous_const continuous_subtype_val).inter
            (isClosed_le continuous_subtype_val continuous_const)
        exact hcl.isCompact
      have hopen : IsOpen (H.toContinuousMap ⁻¹' (A.φ (cOf x k)).source) :=
        (A.φ (cOf x k)).open_source.preimage H.toContinuousMap.continuous
      have hsub : K ×ˢ ({x} : Set X) ⊆ H.toContinuousMap ⁻¹' (A.φ (cOf x k)).source := by
        rintro ⟨t, y⟩ ⟨ht, hy⟩
        have hyx : y = x := hy
        change H.toContinuousMap (t, y) ∈ (A.φ (cOf x k)).source
        rw [hyx]
        exact hcOf x k t ht.1 ht.2
      obtain ⟨U, V, hUopen, hVopen, hKU, hxV, hUVsub⟩ :=
        generalized_tube_lemma hKcp isCompact_singleton hopen hsub
      filter_upwards [hVopen.mem_nhds (hxV rfl)] with y hy t h1 h2
      exact hUVsub ⟨hKU ⟨h1, h2⟩, hy⟩
    have hvalid_all : ∀ᶠ y in 𝓝 x, ∀ k : Fin N,
        ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
          H.toContinuousMap (t, y) ∈ (A.φ (cOf x k)).source :=
      Filter.eventually_all.mpr hvalid_k
    have h0_ev : ∀ᶠ y in 𝓝 x, transSign A i (cOf x ⟨0, hN⟩) y = transSign A i (cOf x ⟨0, hN⟩) x := by
      have h0x : x ∈ (A.φ (cOf x ⟨0, hN⟩)).source := by
        have h := hcOf x ⟨0, hN⟩ 0 (by simp) (by positivity)
        simpa [hH0 x] using h
      exact transSign_eventually_eq A i (cOf x ⟨0, hN⟩) hi h0x
    have hmid_ev : ∀ k : Fin (N - 1), ∀ᶠ y in 𝓝 x,
        transSign A (cOf x ⟨k.1, by omega⟩) (cOf x ⟨k.1 + 1, by omega⟩)
          (H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), y)) =
        transSign A (cOf x ⟨k.1, by omega⟩) (cOf x ⟨k.1 + 1, by omega⟩)
          (H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), x)) := by
      intro k
      have hm1 : H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), x) ∈
          (A.φ (cOf x ⟨k.1, by omega⟩)).source := by
        apply hcOf x ⟨k.1, by omega⟩ _ _ (by simp [gridPt])
        show (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)
        push_cast; exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
      have hm2 : H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), x) ∈
          (A.φ (cOf x ⟨k.1 + 1, by omega⟩)).source := by
        apply hcOf x ⟨k.1 + 1, by omega⟩ _ (by simp [gridPt])
        show ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (((k.1 + 1 : ℕ) : ℝ) + 1) / (N : ℝ)
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
      have hcont : ContinuousAt (fun y => H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), y)) x :=
        (H.toContinuousMap.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      exact hcont.preimage_mem_nhds (transSign_eventually_eq A _ _ hm1 hm2)
    have hmid_all := Filter.eventually_all.mpr hmid_ev
    filter_upwards [(A.φ i).open_source.mem_nhds hi, hvalid_all, h0_ev, hmid_all] with y hyi hyval hy0 hymid
    rw [heps_eq i y (cOf x) hyi hyval]
    simp only [epsPt, chainSign, hH1 y, hH1 x, hy0]
    congr 2
    refine Finset.prod_congr rfl (fun k _ => hymid k)
  -- Each (A.φ i).source is connected (homeomorphic to ball 0 2), so epsPt i is constant on (A.φ i).source!
  have hconst_i : ∀ i : Fin A.m, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ (A.φ i).source, epsPt i x = s := by
    intro i
    let xC : X := (A.φ i).symm 0
    have h0tgt : (0 : E4) ∈ (A.φ i).target := by
      rw [A.target_eq i]; exact Metric.mem_ball_self (by norm_num)
    have hxC : xC ∈ (A.φ i).source := (A.φ i).map_target h0tgt
    have hsign_val : epsPt i xC = 1 ∨ epsPt i xC = -1 := by
      have hsq : epsPt i xC * epsPt i xC = 1 := by
        simp only [epsPt, chainSign]
        have hpm : ∀ a b y, transSign A a b y * transSign A a b y = 1 := transSign_mul_self A
        have hprod_sq : (∏ k : Fin (N - 1),
            transSign A (cOf xC ⟨k.1, by omega⟩) (cOf xC ⟨k.1 + 1, by omega⟩)
              (H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), xC))) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one (fun k _ => ?_)
          rw [sq]; exact hpm _ _ _
        calc (transSign A i (cOf xC ⟨0, hN⟩) xC *
                (∏ k : Fin (N - 1), transSign A (cOf xC ⟨k.1, by omega⟩) (cOf xC ⟨k.1 + 1, by omega⟩)
                  (H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), xC))) *
                transSign A (cOf xC ⟨N - 1, by omega⟩) i₀ (H.toContinuousMap (1, xC))) *
              (transSign A i (cOf xC ⟨0, hN⟩) xC *
                (∏ k : Fin (N - 1), transSign A (cOf xC ⟨k.1, by omega⟩) (cOf xC ⟨k.1 + 1, by omega⟩)
                  (H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), xC))) *
                transSign A (cOf xC ⟨N - 1, by omega⟩) i₀ (H.toContinuousMap (1, xC)))
            = (transSign A i (cOf xC ⟨0, hN⟩) xC * transSign A i (cOf xC ⟨0, hN⟩) xC) *
              ((∏ k : Fin (N - 1), transSign A (cOf xC ⟨k.1, by omega⟩) (cOf xC ⟨k.1 + 1, by omega⟩)
                (H.toContinuousMap (gridPt N hN (k.1 + 1) (by omega), xC))) ^ 2) *
              (transSign A (cOf xC ⟨N - 1, by omega⟩) i₀ (H.toContinuousMap (1, xC)) *
                transSign A (cOf xC ⟨N - 1, by omega⟩) i₀ (H.toContinuousMap (1, xC))) := by ring
          _ = 1 * 1 * 1 := by rw [hpm, hprod_sq, hpm]
          _ = 1 := by ring
      rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr hm1
    refine ⟨epsPt i xC, hsign_val, fun x hx => ?_⟩
    have hconn_ball : IsConnected (Metric.ball (0 : E4) 2) :=
      (convex_ball (0 : E4) 2).isConnected (Metric.nonempty_ball.mpr (by norm_num))
    have hsrc_eq : (A.φ i).source = (A.φ i).symm '' Metric.ball (0 : E4) 2 := by
      rw [← A.target_eq i, (A.φ i).symm_image_target_eq_source]
    have hconn_src : IsConnected (A.φ i).source := by
      rw [hsrc_eq]
      exact hconn_ball.image (A.φ i).symm ((A.φ i).continuousOn_symm.mono (by rw [A.target_eq i]))
    let O1 : Set X := {y ∈ (A.φ i).source | epsPt i y = epsPt i xC}
    let O2 : Set X := {y ∈ (A.φ i).source | epsPt i y ≠ epsPt i xC}
    have hO1 : IsOpen O1 := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hyi, hyeq⟩
      filter_upwards [(A.φ i).open_source.mem_nhds hyi, heps_loc i y hyi] with z hzi hzeq
      exact ⟨hzi, hzeq.trans hyeq⟩
    have hO2 : IsOpen O2 := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hyi, hyne⟩
      filter_upwards [(A.φ i).open_source.mem_nhds hyi, heps_loc i y hyi] with z hzi hzeq
      exact ⟨hzi, fun h => hyne (hzeq.symm.trans h)⟩
    have hcov : (A.φ i).source ⊆ O1 ∪ O2 := fun y hy => by
      by_cases h : epsPt i y = epsPt i xC
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    by_contra hne
    have hnot := hconn_src.isPreconnected O1 O2 hO1 hO2 hcov
      ⟨xC, hxC, hxC, rfl⟩ ⟨x, hx, hx, hne⟩
    rcases hnot with ⟨y, _, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact h2 h1
  choose ε hε_pm hε_eq using hconst_i
  -- Flip charts with ε i = -1 using refl0
  let φ' : Fin A.m → OpenPartialHomeomorph X E4 := fun i =>
    if ε i = 1 then A.φ i else (A.φ i).transHomeomorph refl0
  have hφ'_src : ∀ i, (φ' i).source = (A.φ i).source := by
    intro i; unfold φ'; split_ifs <;> rfl
  have hφ'_tgt : ∀ i, (φ' i).target = Metric.ball (0 : E4) 2 := by
    intro i; unfold φ'; split_ifs
    · exact A.target_eq i
    · change refl0.symm ⁻¹' (A.φ i).target = Metric.ball (0 : E4) 2
      rw [A.target_eq i, refl0_symm_eq]
      ext z; simp [Metric.mem_ball, dist_zero_right, refl0_norm]
  have hφ'_sm_to : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (φ' i) (φ' i).source := by
    intro i; unfold φ'; split_ifs
    · exact A.smooth_to i
    · exact refl0_contDiff.contMDiff.comp_contMDiffOn (A.smooth_to i)
  have hφ'_sm_symm : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (φ' i).symm (Metric.ball (0 : E4) 2) := by
    intro i; unfold φ'; split_ifs
    · exact A.smooth_symm i
    · have hmaps : Set.MapsTo refl0.symm (Metric.ball (0 : E4) 2) (Metric.ball (0 : E4) 2) := by
        intro z hz; rw [refl0_symm_eq]; simpa [Metric.mem_ball, dist_zero_right, refl0_norm] using hz
      have hrc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ refl0.symm (Metric.ball (0 : E4) 2) := by
        rw [refl0_symm_eq]; exact refl0_contDiff.contMDiff.contMDiffOn
      exact (A.smooth_symm i).comp hrc hmaps
  have hφ'_cov : ∀ x : X, ∃ i : Fin A.m, x ∈ (φ' i).source ∧ ‖φ' i x‖ < 1 := by
    intro x
    obtain ⟨i, hi, hlt⟩ := A.cover_unit x
    refine ⟨i, (hφ'_src i).symm ▸ hi, ?_⟩
    unfold φ'; split_ifs
    · exact hlt
    · simpa [refl0_norm] using hlt
  have hφ'_det : ∀ i j : Fin A.m, ∀ x : X, x ∈ (φ' i).source → x ∈ (φ' j).source →
      0 < (jacMat (φ' j ∘ (φ' i).symm) (φ' i x)).det := by
    intro i j x hi' hj'
    have hi : x ∈ (A.φ i).source := (hφ'_src i) ▸ hi'
    have hj : x ∈ (A.φ j).source := (hφ'_src j) ▸ hj'
    have hts : transSign A i j x = ε i * ε j := by
      have hcc := heps_cocycle i j x hi hj
      rw [hε_eq i x hi, hε_eq j x hj] at hcc
      have hsymm : transSign A j i x = transSign A i j x := by
        have h1 := transSign_cocycle A i j i hi hj hi
        rw [transSign_self A i hi] at h1
        have h2 := transSign_mul_self A i j x
        have hne : transSign A i j x ≠ 0 := by unfold transSign; split_ifs <;> norm_num
        exact mul_right_cancel₀ hne (h1.trans h2.symm)
      rw [hsymm] at hcc
      rcases hε_pm i with hi1 | him1
      · rcases hε_pm j with hj1 | hjm1
        · rw [hi1, hj1] at hcc ⊢; linarith
        · rw [hi1, hjm1] at hcc ⊢; linarith
      · rcases hε_pm j with hj1 | hjm1
        · rw [him1, hj1] at hcc ⊢; linarith
        · rw [him1, hjm1] at hcc ⊢; linarith
    have hdet_ne := trans_det_ne_zero A i j hi hj
    have hcd := trans_contDiffAt A i j hi hj
    have hdiff_ij : DifferentiableAt ℝ (A.φ j ∘ (A.φ i).symm) (A.φ i x) :=
      hcd.differentiableAt (by simp)
    have hdiff_r : ∀ z, DifferentiableAt ℝ refl0 z := fun z => refl0_contDiff.differentiable (by simp) z
    have hdet_rel : (jacMat (φ' j ∘ (φ' i).symm) (φ' i x)).det =
        (ε i * ε j) * (jacMat (A.φ j ∘ (A.φ i).symm) (A.φ i x)).det := by
      unfold φ'
      split_ifs with hj1 hi1 hi1
      · rw [hi1, hj1]; ring
      · have hei : ε i = -1 := (hε_pm i).resolve_left hi1
        rw [hei, hj1]
        have hcomp : (A.φ j ∘ ((A.φ i).transHomeomorph refl0).symm) =
            (A.φ j ∘ (A.φ i).symm) ∘ refl0 := by
          funext z; simp [refl0_symm_eq]
        have hrx : refl0 (((A.φ i).transHomeomorph refl0) x) = A.φ i x := by
          change refl0 (refl0 (A.φ i x)) = A.φ i x
          exact refl0Lin.left_inv (A.φ i x)
        rw [hcomp, jacMat_comp _ _ _ (hdiff_r _) (hrx ▸ hdiff_ij), Matrix.det_mul, jacMat_refl0, hrx]
        ring
      · have hej : ε j = -1 := (hε_pm j).resolve_left hj1
        rw [hi1, hej]
        have hcomp : ((A.φ j).transHomeomorph refl0 ∘ (A.φ i).symm) =
            refl0 ∘ (A.φ j ∘ (A.φ i).symm) := rfl
        rw [hcomp, jacMat_comp _ _ _ hdiff_ij (hdiff_r _), Matrix.det_mul, jacMat_refl0]
        ring
      · have hei : ε i = -1 := (hε_pm i).resolve_left hi1
        have hej : ε j = -1 := (hε_pm j).resolve_left hj1
        rw [hei, hej]
        have hcomp : ((A.φ j).transHomeomorph refl0 ∘ ((A.φ i).transHomeomorph refl0).symm) =
            refl0 ∘ ((A.φ j ∘ (A.φ i).symm) ∘ refl0) := by
          funext z; simp [refl0_symm_eq]
        have hrx : refl0 (((A.φ i).transHomeomorph refl0) x) = A.φ i x := by
          change refl0 (refl0 (A.φ i x)) = A.φ i x
          exact refl0Lin.left_inv (A.φ i x)
        have hd2 : DifferentiableAt ℝ ((A.φ j ∘ (A.φ i).symm) ∘ refl0)
            (((A.φ i).transHomeomorph refl0) x) :=
          (hrx ▸ hdiff_ij).comp _ (hdiff_r _)
        rw [hcomp, jacMat_comp _ _ _ hd2 (hdiff_r _), Matrix.det_mul, jacMat_refl0,
          jacMat_comp _ _ _ (hdiff_r _) (hrx ▸ hdiff_ij), Matrix.det_mul, jacMat_refl0, hrx]
        ring
    rw [hdet_rel]
    unfold transSign at hts
    rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
    · rw [if_neg (not_lt.mpr hlt.le)] at hts
      rw [← hts]; linarith
    · rw [if_pos hgt] at hts
      rw [← hts]; linarith
  exact ⟨{
    m := A.m
    hm := A.hm
    φ := φ'
    target_eq := hφ'_tgt
    smooth_to := hφ'_sm_to
    smooth_symm := hφ'_sm_symm
    cover_unit := hφ'_cov
    det_pos := hφ'_det
  }⟩

end OrientedAtlas

section SmoothDegree

open scoped Classical

noncomputable def bumpAtlas : ContDiffBump (0 : E4) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

noncomputable def bumpTarget : ContDiffBump (0 : E4) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def rawBump {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) (x : X) : ℝ :=
  if x ∈ (O.φ i).source then bumpAtlas (O.φ i x) else 0

noncomputable def rawSum {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (x : X) : ℝ :=
  ∑ i : Fin O.m, rawBump O i x

noncomputable def pou {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) (x : X) : ℝ :=
  rawBump O i x / rawSum O x

lemma rawBump_nonneg {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) (x : X) :
    0 ≤ rawBump O i x := by
  unfold rawBump; split_ifs
  · exact bumpAtlas.nonneg
  · exact le_rfl

lemma rawBump_eq_zero_of_ge {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) {x : X}
    (hx : x ∈ (O.φ i).source) (hn : 3 / 2 ≤ ‖O.φ i x‖) : rawBump O i x = 0 := by
  simp only [rawBump, hx, ↓reduceIte]
  exact bumpAtlas.zero_of_le_dist (by simpa [bumpAtlas, dist_zero_right] using hn)

lemma rawBump_contMDiff {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (rawBump O i) := by
  intro x
  by_cases hx : x ∈ (O.φ i).source
  · have hev : rawBump O i =ᶠ[𝓝 x] fun y => bumpAtlas (O.φ i y) := by
      filter_upwards [(O.φ i).open_source.mem_nhds hx] with y hy
      simp [rawBump, hy]
    have hcd : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => bumpAtlas (O.φ i y)) x :=
      bumpAtlas.contDiff.contMDiff.contMDiffAt.comp x
        ((O.smooth_to i).contMDiffAt ((O.φ i).open_source.mem_nhds hx))
    exact hcd.congr_of_eventuallyEq hev
  · let K : Set X := (O.φ i).symm '' Metric.closedBall (0 : E4) (3 / 2)
    have hKsub_tgt : Metric.closedBall (0 : E4) (3 / 2) ⊆ (O.φ i).target := by
      rw [O.target_eq i]
      exact Metric.closedBall_subset_ball (by norm_num)
    have hKcp : IsCompact K :=
      (isCompact_closedBall (0 : E4) (3 / 2)).image_of_continuousOn
        ((O.φ i).continuousOn_symm.mono hKsub_tgt)
    have hKcl : IsClosed K := hKcp.isClosed
    have hxK : x ∉ K := by
      rintro ⟨z, hz, rfl⟩
      exact hx ((O.φ i).map_target (hKsub_tgt hz))
    have hev : rawBump O i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hKcl.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyi : y ∈ (O.φ i).source
      · apply rawBump_eq_zero_of_ge O i hyi
        by_contra hlt
        push Not at hlt
        apply hy
        exact ⟨O.φ i y, by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le,
          (O.φ i).left_inv hyi⟩
      · simp [rawBump, hyi]
    exact contMDiffAt_const.congr_of_eventuallyEq hev

lemma rawSum_ge_one {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (x : X) :
    1 ≤ rawSum O x := by
  obtain ⟨i, hi, hlt⟩ := O.cover_unit x
  have hi1 : rawBump O i x = 1 := by
    simp only [rawBump, hi, ↓reduceIte]
    exact bumpAtlas.one_of_mem_closedBall (by simpa [bumpAtlas, Metric.mem_closedBall, dist_zero_right] using hlt.le)
  calc (1 : ℝ) = rawBump O i x := hi1.symm
    _ ≤ ∑ j : Fin O.m, rawBump O j x :=
      Finset.single_le_sum (fun j _ => rawBump_nonneg O j x) (Finset.mem_univ i)

lemma rawSum_contMDiff {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (rawSum O) := by
  intro x
  have hsum : ∀ s : Finset (Fin O.m), ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ s, rawBump O i y) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using contMDiffAt_const
    | cons i s hi ih =>
      have hstep : (fun y => ∑ j ∈ Finset.cons i s hi, rawBump O j y) =
          fun y => rawBump O i y + ∑ j ∈ s, rawBump O j y := by
        funext y; exact Finset.sum_cons hi
      rw [hstep]
      exact (rawBump_contMDiff O i x).add ih
  exact hsum Finset.univ

lemma pou_contMDiff {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (pou O i) := by
  intro x
  have hne : rawSum O x ≠ 0 := by linarith [rawSum_ge_one O x]
  have hinv : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => (rawSum O y)⁻¹) x :=
    (contDiffAt_inv ℝ hne).contMDiffAt.comp x (rawSum_contMDiff O x)
  have hpair : ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => (rawBump O i y, (rawSum O y)⁻¹)) x :=
    (rawBump_contMDiff O i x).prodMk hinv
  have hpair' : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y => (rawBump O i y, (rawSum O y)⁻¹)) x := by
    rw [contMDiffAt_iff] at hpair ⊢
    simpa [extChartAt_prod, extChartAt_model_space_eq_id, chartAt_self_eq] using hpair
  have hmul : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞
      ((fun p : ℝ × ℝ => p.1 * p.2) ∘ fun y => (rawBump O i y, (rawSum O y)⁻¹)) x :=
    contDiff_mul.contMDiff.contMDiffAt.comp x hpair'
  have hEq : pou O i = (fun p : ℝ × ℝ => p.1 * p.2) ∘ fun y => (rawBump O i y, (rawSum O y)⁻¹) := by
    funext y; simp [pou, div_eq_mul_inv]
  rw [hEq]
  exact hmul

lemma pou_sum_one {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (x : X) :
    ∑ i : Fin O.m, pou O i x = 1 := by
  simp only [pou, ← Finset.sum_div]
  change rawSum O x / rawSum O x = 1
  exact div_self (by linarith [rawSum_ge_one O x])

lemma pou_eq_zero_of_notMem {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) {x : X}
    (hx : x ∉ (O.φ i).source) : pou O i x = 0 := by
  simp [pou, rawBump, hx]

lemma pou_eq_zero_of_norm_ge {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) {x : X}
    (hx : x ∈ (O.φ i).source) (hn : 3 / 2 ≤ ‖O.φ i x‖) : pou O i x = 0 := by
  simp [pou, rawBump_eq_zero_of_ge O i hx hn]

noncomputable def pouChart {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) (y : E4) : ℝ :=
  if y ∈ Metric.ball (0 : E4) 2 then pou O i ((O.φ i).symm y) else 0

lemma pouChart_eq_zero_of_ge {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) {y : E4}
    (hy : 3 / 2 ≤ ‖y‖) : pouChart O i y = 0 := by
  unfold pouChart
  split_ifs with h
  · have hmem : (O.φ i).symm y ∈ (O.φ i).source := (O.φ i).map_target (O.target_eq i ▸ h)
    have hri : O.φ i ((O.φ i).symm y) = y := (O.φ i).right_inv (O.target_eq i ▸ h)
    exact pou_eq_zero_of_norm_ge O i hmem (by rwa [hri])
  · rfl

lemma pouChart_contDiff {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) :
    ContDiff ℝ ∞ (pouChart O i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.ball (0 : E4) 2
  · have hev : pouChart O i =ᶠ[𝓝 y] fun z => pou O i ((O.φ i).symm z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      simp [pouChart, hz]
    have hmd : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z => pou O i ((O.φ i).symm z)) y :=
      (pou_contMDiff O i _).comp y ((O.smooth_symm i).contMDiffAt (Metric.isOpen_ball.mem_nhds hy))
    exact (contMDiffAt_iff_contDiffAt.mp hmd).congr_of_eventuallyEq hev
  · have hy_gt : 3 / 2 < ‖y‖ := by
      have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      linarith
    have hev : pouChart O i =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hy_gt] with z hz
      exact pouChart_eq_zero_of_ge O i (le_of_lt hz)
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma pouChart_hasCompactSupport {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (i : Fin O.m) :
    HasCompactSupport (pouChart O i) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (3 / 2)) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hy (pouChart_eq_zero_of_ge O i hgt.le)

noncomputable def targetChart {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) : OpenPartialHomeomorph X E4 :=
  O.φ ⟨0, O.hm⟩

noncomputable def localPullback {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (g : X → X) (i : Fin O.m) (y : E4) : ℝ :=
  if y ∈ Metric.ball (0 : E4) 2 ∧ g ((O.φ i).symm y) ∈ (targetChart O).source then
    pou O i ((O.φ i).symm y) * bumpTarget (targetChart O (g ((O.φ i).symm y))) *
      (jacMat (fun z => targetChart O (g ((O.φ i).symm z))) y).det
  else 0

noncomputable def degInt {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (g : X → X) : ℝ :=
  ∑ i : Fin O.m, ∫ y : E4, localPullback O g i y

lemma degInt_const {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (x₀ : X) :
    degInt O (fun _ => x₀) = 0 := by
  unfold degInt
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hzero : ∀ y : E4, localPullback O (fun _ => x₀) i y = 0 := by
    intro y
    unfold localPullback
    split_ifs
    · have hmat : jacMat (fun _ : E4 => targetChart O x₀) y = 0 := by
        ext r c
        simp [jacMat]
      rw [hmat, Matrix.det_zero]
      ring
    · rfl
  simp [hzero]

lemma integral_bumpTarget_pos : 0 < ∫ z : E4, bumpTarget z := by
  have hpos : 0 < volume (Metric.ball (0 : E4) (1 / 2)) :=
    Metric.measure_ball_pos volume (0 : E4) (by norm_num)
  have hfin : volume (Metric.ball (0 : E4) (1 / 2)) < ⊤ := measure_ball_lt_top
  have hball_int : 0 < ∫ z in Metric.ball (0 : E4) (1 / 2), bumpTarget z := by
    have heq : ∫ z in Metric.ball (0 : E4) (1 / 2), bumpTarget z =
        ∫ _ in Metric.ball (0 : E4) (1 / 2), (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
      exact bumpTarget.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    rw [heq, setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have hint : Integrable (bumpTarget : E4 → ℝ) :=
    bumpTarget.continuous.integrable_of_hasCompactSupport bumpTarget.hasCompactSupport
  have hle : ∫ z in Metric.ball (0 : E4) (1 / 2), bumpTarget z ≤ ∫ z : E4, bumpTarget z :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall (fun _ => bumpTarget.nonneg))
  linarith

lemma degInt_id_pos {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) :
    0 < degInt O id := by
  let ψ := targetChart O
  have hchart_eq : ∀ i : Fin O.m,
      ∫ y : E4, localPullback O id i y =
        ∫ z in Metric.ball (0 : E4) 2, pou O i (ψ.symm z) * bumpTarget z := by
    intro i
    let U : Set E4 := Metric.ball (0 : E4) 2 ∩ (O.φ i).symm ⁻¹' ψ.source
    have hUopen : IsOpen U := trans_open O.toBallAtlas i ⟨0, O.hm⟩
    let τ : E4 → E4 := ψ ∘ (O.φ i).symm
    have hLHS_set : ∫ y : E4, localPullback O id i y =
        ∫ y in U, pou O i ((O.φ i).symm y) * bumpTarget (τ y) * (jacMat τ y).det := by
      rw [← integral_indicator hUopen.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
      by_cases hy : y ∈ U
      · rw [Set.indicator_of_mem hy]
        have h1 : y ∈ Metric.ball (0 : E4) 2 := hy.1
        have h2 : (O.φ i).symm y ∈ (targetChart O).source := hy.2
        simp only [localPullback, id_eq, h1, h2, and_self, ↓reduceIte]
        rfl
      · rw [Set.indicator_of_notMem hy]
        have hnot : ¬ (y ∈ Metric.ball (0 : E4) 2 ∧ (O.φ i).symm y ∈ (targetChart O).source) := hy
        simp only [localPullback, id_eq, hnot, ↓reduceIte]
    rw [hLHS_set]
    have hτ_cd : ∀ y ∈ U, ContDiffAt ℝ ∞ τ y := fun y hy =>
      (trans_contDiffOn O.toBallAtlas i ⟨0, O.hm⟩).contDiffAt (hUopen.mem_nhds hy)
    have hτ_fd : ∀ y ∈ U, HasFDerivWithinAt τ (fderiv ℝ τ y) U y := fun y hy =>
      ((hτ_cd y hy).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hτ_inj : Set.InjOn τ U := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have hm1 : (O.φ i).symm y₁ ∈ ψ.source := hy₁.2
      have hm2 : (O.φ i).symm y₂ ∈ ψ.source := hy₂.2
      have hx : (O.φ i).symm y₁ = (O.φ i).symm y₂ := by
        calc (O.φ i).symm y₁ = ψ.symm (τ y₁) := (ψ.left_inv hm1).symm
          _ = ψ.symm (τ y₂) := congrArg ψ.symm hEq
          _ = (O.φ i).symm y₂ := ψ.left_inv hm2
      calc y₁ = O.φ i ((O.φ i).symm y₁) := ((O.φ i).right_inv (O.target_eq i ▸ hy₁.1)).symm
        _ = O.φ i ((O.φ i).symm y₂) := congrArg (O.φ i) hx
        _ = y₂ := (O.φ i).right_inv (O.target_eq i ▸ hy₂.1)
    have hdet_pos_U : ∀ y ∈ U, 0 < (jacMat τ y).det := by
      intro y hy
      have hx_i : (O.φ i).symm y ∈ (O.φ i).source := (O.φ i).map_target (O.target_eq i ▸ hy.1)
      have hx_0 : (O.φ i).symm y ∈ ψ.source := hy.2
      have hri : O.φ i ((O.φ i).symm y) = y := (O.φ i).right_inv (O.target_eq i ▸ hy.1)
      simpa [hri, τ, ψ, targetChart] using O.det_pos i ⟨0, O.hm⟩ ((O.φ i).symm y) hx_i hx_0
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) hUopen.measurableSet hτ_fd hτ_inj
      (fun z : E4 => pou O i (ψ.symm z) * bumpTarget z)
    have hLHS_cov : ∫ y in U, pou O i ((O.φ i).symm y) * bumpTarget (τ y) * (jacMat τ y).det =
        ∫ y in U, |(fderiv ℝ τ y).det| • (pou O i (ψ.symm (τ y)) * bumpTarget (τ y)) := by
      refine setIntegral_congr_fun hUopen.measurableSet (fun y hy => ?_)
      have hdiff : DifferentiableAt ℝ τ y := (hτ_cd y hy).differentiableAt (by simp)
      have hdet_eq : (fderiv ℝ τ y).det = (jacMat τ y).det := (jacMat_det_eq τ y hdiff).symm
      rw [hdet_eq, abs_of_pos (hdet_pos_U y hy), smul_eq_mul]
      have hli : ψ.symm (τ y) = (O.φ i).symm y := ψ.left_inv hy.2
      rw [hli]
      ring
    rw [hLHS_cov, ← hcov]
    have himg_sub : τ '' U ⊆ Metric.ball (0 : E4) 2 := by
      rintro _ ⟨y, hy, rfl⟩
      exact (O.target_eq ⟨0, O.hm⟩) ▸ ψ.map_source hy.2
    have hτU_meas : MeasurableSet (τ '' U) := by
      have hopen_img : IsOpen (τ '' U) := by
        have heq_img : τ '' U = Metric.ball (0 : E4) 2 ∩ ψ.symm ⁻¹' (O.φ i).source := by
          ext z
          constructor
          · rintro ⟨y, hy, rfl⟩
            refine ⟨(O.target_eq ⟨0, O.hm⟩) ▸ ψ.map_source hy.2, ?_⟩
            change ψ.symm (τ y) ∈ (O.φ i).source
            rw [show ψ.symm (τ y) = (O.φ i).symm y from ψ.left_inv hy.2]
            exact (O.φ i).map_target (O.target_eq i ▸ hy.1)
          · rintro ⟨hz, hz_src⟩
            refine ⟨O.φ i (ψ.symm z), ⟨(O.target_eq i) ▸ (O.φ i).map_source hz_src, ?_⟩, ?_⟩
            · rw [Set.mem_preimage, (O.φ i).left_inv hz_src]
              exact ψ.map_target ((O.target_eq ⟨0, O.hm⟩) ▸ hz)
            · simp only [τ, Function.comp_apply, (O.φ i).left_inv hz_src]
              exact ψ.right_inv ((O.target_eq ⟨0, O.hm⟩) ▸ hz)
        rw [heq_img]
        exact trans_open O.toBallAtlas ⟨0, O.hm⟩ i
      exact hopen_img.measurableSet
    rw [← integral_indicator hτU_meas, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    by_cases hz : z ∈ τ '' U
    · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (himg_sub hz)]
    · rw [Set.indicator_of_notMem hz]
      by_cases hz2 : z ∈ Metric.ball (0 : E4) 2
      · rw [Set.indicator_of_mem hz2]
        have hnot_src : ψ.symm z ∉ (O.φ i).source := by
          intro hsrc
          apply hz
          refine ⟨O.φ i (ψ.symm z), ⟨(O.target_eq i) ▸ (O.φ i).map_source hsrc, ?_⟩, ?_⟩
          · rw [Set.mem_preimage, (O.φ i).left_inv hsrc]
            exact ψ.map_target ((O.target_eq ⟨0, O.hm⟩) ▸ hz2)
          · simp only [τ, Function.comp_apply, (O.φ i).left_inv hsrc]
            exact ψ.right_inv ((O.target_eq ⟨0, O.hm⟩) ▸ hz2)
        rw [pou_eq_zero_of_notMem O i hnot_src, zero_mul]
      · rw [Set.indicator_of_notMem hz2]
  have hint_i : ∀ i : Fin O.m,
      IntegrableOn (fun z : E4 => pou O i (ψ.symm z) * bumpTarget z) (Metric.ball (0 : E4) 2) volume := by
    intro i
    let f : E4 → ℝ := fun z => if z ∈ Metric.ball (0 : E4) 2 then pou O i (ψ.symm z) * bumpTarget z else 0
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Metric.ball (0 : E4) 2
      · have hev : f =ᶠ[𝓝 z] fun w => pou O i (ψ.symm w) * bumpTarget w := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          simp only [f, hw, ↓reduceIte]
        have hc1 : ContinuousAt (fun w => pou O i (ψ.symm w)) z :=
          ((pou_contMDiff O i _).continuousAt).comp
            ((O.smooth_symm ⟨0, O.hm⟩).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz))
        exact (hc1.mul bumpTarget.continuous.continuousAt).congr_of_eventuallyEq hev
      · have hgt : 1 < ‖z‖ := by
          have : 2 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
          linarith
        have hev : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {w : E4 | (1 : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
          filter_upwards [hopen.mem_nhds hgt] with w hw
          unfold f
          split_ifs
          · rw [bumpTarget.zero_of_le_dist (by simpa [bumpTarget, dist_zero_right] using hw.le), mul_zero]
          · rfl
        exact continuousAt_const.congr_of_eventuallyEq hev
    have hf_cp : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) 1) ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      apply hz
      unfold f
      split_ifs
      · rw [bumpTarget.zero_of_le_dist (by simpa [bumpTarget, dist_zero_right] using hgt.le), mul_zero]
      · rfl
    have hf_int : IntegrableOn f (Metric.ball (0 : E4) 2) volume :=
      (hf_cont.integrable_of_hasCompactSupport hf_cp).integrableOn
    refine hf_int.congr_fun (fun z hz => by simp only [f, hz, ↓reduceIte]) measurableSet_ball
  unfold degInt
  simp_rw [hchart_eq]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint_i i)]
  have hsum_eq : ∫ z in Metric.ball (0 : E4) 2, ∑ i : Fin O.m, pou O i (ψ.symm z) * bumpTarget z =
      ∫ z : E4, bumpTarget z := by
    have h1 : ∫ z in Metric.ball (0 : E4) 2, ∑ i : Fin O.m, pou O i (ψ.symm z) * bumpTarget z =
        ∫ z in Metric.ball (0 : E4) 2, bumpTarget z := by
      refine setIntegral_congr_fun measurableSet_ball (fun z _ => ?_)
      rw [← Finset.sum_mul, pou_sum_one, one_mul]
    rw [h1, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
    by_cases hz : z ∈ Metric.ball (0 : E4) 2
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      have hge : 1 ≤ ‖z‖ := by
        have : 2 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        linarith
      exact (bumpTarget.zero_of_le_dist (by simpa [bumpTarget, dist_zero_right] using hge)).symm
  rw [hsum_eq]
  exact integral_bumpTarget_pos

noncomputable def chartPiola {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X) (i : Fin O.m)
    (t : ℝ) (y : E4) (c : Fin 4) : ℝ :=
  if y ∈ Metric.ball (0 : E4) 2 ∧ G (t, (O.φ i).symm y) ∈ (targetChart O).source then
    piolaField bumpTarget (fun p => targetChart O (G (p.1, (O.φ i).symm p.2))) t y c
  else 0

noncomputable def chartDensity {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X) (i : Fin O.m)
    (t : ℝ) (y : E4) : ℝ :=
  localPullback O (fun x => G (t, x)) i y

lemma chart_local_smooth_map {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m)
    (t : ℝ) (y : E4) (hy : y ∈ Metric.ball (0 : E4) 2)
    (hGt : G (t, (O.φ i).symm y) ∈ (targetChart O).source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E4 => targetChart O (G (p.1, (O.φ i).symm p.2))) (t, y) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞
      (fun p : ℝ × E4 => (p.1, (O.φ i).symm p.2)) (t, y) :=
    contMDiffAt_fst.prodMk
      (((O.smooth_symm i).contMDiffAt (Metric.isOpen_ball.mem_nhds hy)).comp (t, y) contMDiffAt_snd)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun p : ℝ × E4 => G (p.1, (O.φ i).symm p.2)) (t, y) :=
    (hG _).comp (t, y) h1
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun p : ℝ × E4 => targetChart O (G (p.1, (O.φ i).symm p.2))) (t, y) :=
    ((O.smooth_to ⟨0, O.hm⟩).contMDiffAt ((targetChart O).open_source.mem_nhds hGt)).comp (t, y) h2
  rw [contMDiffAt_iff] at h3
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, chartAt_self_eq, Function.comp_def,
    contDiffWithinAt_univ] using h3.2

lemma chart_local_vanish_outside_target {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : Continuous G) (i : Fin O.m) (t : ℝ) (y : E4) (hy : y ∈ Metric.ball (0 : E4) 2)
    (hnot : G (t, (O.φ i).symm y) ∉ (targetChart O).source) :
    ∀ᶠ p : ℝ × E4 in 𝓝 (t, y),
      chartDensity O G i p.1 p.2 = 0 ∧ ∀ c : Fin 4, chartPiola O G i p.1 p.2 c = 0 := by
  let ψ := targetChart O
  let K : Set X := ψ.symm '' Metric.closedBall (0 : E4) 1
  have hKsub : Metric.closedBall (0 : E4) 1 ⊆ ψ.target := by
    change Metric.closedBall (0 : E4) 1 ⊆ (O.φ ⟨0, O.hm⟩).target
    rw [O.target_eq ⟨0, O.hm⟩]; exact Metric.closedBall_subset_ball (by norm_num)
  have hKcl : IsClosed K :=
    ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (ψ.continuousOn_symm.mono hKsub)).isClosed
  have hnotK : G (t, (O.φ i).symm y) ∉ K := by
    rintro ⟨z, hz, hEq⟩
    exact hnot (hEq ▸ ψ.map_target (hKsub hz))
  have hcont : ContinuousAt (fun p : ℝ × E4 => G (p.1, (O.φ i).symm p.2)) (t, y) :=
    hG.continuousAt.comp (continuousAt_fst.prodMk
      (((O.φ i).continuousOn_symm.continuousAt
        (by rw [O.target_eq i]; exact Metric.isOpen_ball.mem_nhds hy)).comp continuousAt_snd))
  filter_upwards [hcont.preimage_mem_nhds (hKcl.isOpen_compl.mem_nhds hnotK),
    (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨Set.mem_univ t, hy⟩] with p hpK hpB
  have hzero_b : ∀ hmem : G (p.1, (O.φ i).symm p.2) ∈ ψ.source,
      bumpTarget (ψ (G (p.1, (O.φ i).symm p.2))) = 0 := by
    intro hmem
    apply bumpTarget.zero_of_le_dist
    rw [dist_zero_right]
    change (1 : ℝ) ≤ ‖ψ (G (p.1, (O.φ i).symm p.2))‖
    by_contra hlt
    push Not at hlt
    apply hpK
    exact ⟨ψ (G (p.1, (O.φ i).symm p.2)),
      by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le,
      ψ.left_inv hmem⟩
  constructor
  · unfold chartDensity localPullback
    split_ifs with h
    · rw [hzero_b h.2]; ring
    · rfl
  · intro c
    unfold chartPiola piolaField
    split_ifs with h
    · rw [hzero_b h.2]; ring
    · rfl

lemma piolaField_contDiffAt (F : ℝ × E4 → E4) (t : ℝ) (y : E4)
    (hF : ContDiffAt ℝ ∞ F (t, y)) (c : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E4 => piolaField bumpTarget F p.1 p.2 c) (t, y) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => bumpTarget (F p)) (t, y) :=
    bumpTarget.contDiff.contDiffAt.comp (t, y) hF
  have hcoord : ∀ r : Fin 4, ContDiffAt ℝ ∞ (fun p : ℝ × E4 => (F p).ofLp r) (t, y) :=
    fun r => (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffAt.comp (t, y) hF
  have hentry : ∀ r j : Fin 4,
      ContDiffAt ℝ ∞ (fun p : ℝ × E4 => jacMat (fun z => F (p.1, z)) p.2 r j) (t, y) := by
    intro r j
    have hev : (fun p : ℝ × E4 => jacMat (fun z => F (p.1, z)) p.2 r j) =ᶠ[𝓝 (t, y)]
        fun p => fderiv ℝ (fun q : ℝ × E4 => (F q).ofLp r) p (0, e4 j) := by
      have hopen : ∀ᶠ q in 𝓝 (t, y), ContDiffAt ℝ 1 (fun q => (F q).ofLp r) q :=
        ((hcoord r).of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by norm_num)
      filter_upwards [hopen] with q hq
      have hfd : DifferentiableAt ℝ (fun q => (F q).ofLp r) q := hq.differentiableAt (by norm_num)
      have hslice : HasFDerivAt (fun z : E4 => (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ E4) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      have hc := hfd.hasFDerivAt.comp q.2 hslice
      simpa [jacMat, Function.comp_def] using congrArg (fun L : E4 →L[ℝ] ℝ => L (e4 j)) hc.fderiv
    have hcd_f : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => fderiv ℝ (fun q : ℝ × E4 => (F q).ofLp r) p (0, e4 j)) (t, y) :=
      ((hcoord r).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact hcd_f.congr_of_eventuallyEq hev
  have hv : ∀ r : Fin 4, ContDiffAt ℝ ∞ (fun p : ℝ × E4 => deriv (fun s => (F (s, p.2)).ofLp r) p.1) (t, y) := by
    intro r
    have hev : (fun p : ℝ × E4 => deriv (fun s => (F (s, p.2)).ofLp r) p.1) =ᶠ[𝓝 (t, y)]
        fun p => fderiv ℝ (fun q : ℝ × E4 => (F q).ofLp r) p (1, 0) := by
      have hopen : ∀ᶠ q in 𝓝 (t, y), ContDiffAt ℝ 1 (fun q => (F q).ofLp r) q :=
        ((hcoord r).of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by norm_num)
      filter_upwards [hopen] with q hq
      have hfd : DifferentiableAt ℝ (fun q => (F q).ofLp r) q := hq.differentiableAt (by norm_num)
      have hline : HasDerivAt (fun s : ℝ => (s, q.2)) (1, (0 : E4)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact (hfd.hasFDerivAt.comp_hasDerivAt q.1 hline).deriv
    have hcd_f : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => fderiv ℝ (fun q : ℝ × E4 => (F q).ofLp r) p (1, 0)) (t, y) :=
      ((hcoord r).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact hcd_f.congr_of_eventuallyEq hev
  have hadj : ∀ r : Fin 4,
      ContDiffAt ℝ ∞ (fun p : ℝ × E4 => (jacMat (fun z => F (p.1, z)) p.2).adjugate c r) (t, y) := by
    intro r
    have hfun : (fun p : ℝ × E4 => (jacMat (fun z => F (p.1, z)) p.2).adjugate c r) =
        fun p => ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun π => π r = c),
          (Equiv.Perm.sign π : ℝ) * ∏ i ∈ Finset.univ.erase r, jacMat (fun z => F (p.1, z)) p.2 i (π i) := by
      funext p; exact adjugate_perm_sum _ c r
    rw [hfun]
    have hprod_cd : ∀ (π : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)),
        ContDiffAt ℝ ∞ (fun p : ℝ × E4 => ∏ i ∈ s, jacMat (fun z => F (p.1, z)) p.2 i (π i)) (t, y) := by
      intro π s
      induction s using Finset.cons_induction with
      | empty => simpa using contDiffAt_const
      | cons a s ha ih =>
        have hstep : (fun p : ℝ × E4 => ∏ i ∈ Finset.cons a s ha, jacMat (fun z => F (p.1, z)) p.2 i (π i)) =
            fun p => jacMat (fun z => F (p.1, z)) p.2 a (π a) *
              ∏ i ∈ s, jacMat (fun z => F (p.1, z)) p.2 i (π i) := by
          funext p; exact Finset.prod_cons ha
        rw [hstep]; exact (hentry a (π a)).mul ih
    exact ContDiffAt.sum (fun π _ => contDiffAt_const.mul (hprod_cd π _))
  exact h1.mul (ContDiffAt.sum (fun r _ => (hadj r).mul (hv r)))

lemma chartPiola_contDiffAt_on_ball {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m)
    (t : ℝ) (y : E4) (hy : y ∈ Metric.ball (0 : E4) 2) (c : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E4 => chartPiola O G i p.1 p.2 c) (t, y) := by
  by_cases hGt : G (t, (O.φ i).symm y) ∈ (targetChart O).source
  · have hcont : ContinuousAt (fun p : ℝ × E4 => G (p.1, (O.φ i).symm p.2)) (t, y) :=
      hG.continuous.continuousAt.comp (continuousAt_fst.prodMk
        (((O.φ i).continuousOn_symm.continuousAt
          (by rw [O.target_eq i]; exact Metric.isOpen_ball.mem_nhds hy)).comp continuousAt_snd))
    have hev : (fun p : ℝ × E4 => chartPiola O G i p.1 p.2 c) =ᶠ[𝓝 (t, y)]
        fun p => piolaField bumpTarget (fun q => targetChart O (G (q.1, (O.φ i).symm q.2))) p.1 p.2 c := by
      filter_upwards [hcont.preimage_mem_nhds ((targetChart O).open_source.mem_nhds hGt),
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨Set.mem_univ t, hy⟩] with p hpS hpB
      have hpS' : G (p.1, (O.φ i).symm p.2) ∈ (targetChart O).source := hpS
      have hpB' : p.2 ∈ Metric.ball (0 : E4) 2 := hpB.2
      simp only [chartPiola, hpB', hpS', and_self, ↓reduceIte]
    exact (piolaField_contDiffAt _ t y (chart_local_smooth_map O G hG i t y hy hGt) c).congr_of_eventuallyEq hev
  · have hev := chart_local_vanish_outside_target O G hG.continuous i t y hy hGt
    exact contDiffAt_const.congr_of_eventuallyEq (hev.mono (fun p hp => hp.2 c))

lemma pou_chartPiola_contDiff {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (c : Fin 4) :
    ContDiff ℝ ∞ (fun p : ℝ × E4 => pouChart O i p.2 * chartPiola O G i p.1 p.2 c) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, y⟩
  by_cases hy : y ∈ Metric.ball (0 : E4) 2
  · exact ((pouChart_contDiff O i).contDiffAt.comp (t, y) contDiffAt_snd).mul
      (chartPiola_contDiffAt_on_ball O G hG i t y hy c)
  · have hy_gt : 3 / 2 < ‖y‖ := by
      have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      linarith
    have hev : (fun p : ℝ × E4 => pouChart O i p.2 * chartPiola O G i p.1 p.2 c) =ᶠ[𝓝 (t, y)]
        fun _ => (0 : ℝ) := by
      have hopen : IsOpen {p : ℝ × E4 | (3 / 2 : ℝ) < ‖p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [hopen.mem_nhds hy_gt] with p hp
      rw [pouChart_eq_zero_of_ge O i (le_of_lt hp), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma chartDensity_hasDerivAt {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (t : ℝ) (y : E4) :
    HasDerivAt (fun s => chartDensity O G i s y)
      (pouChart O i y * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y) t := by
  by_cases hy : y ∈ Metric.ball (0 : E4) 2
  · by_cases hGt : G (t, (O.φ i).symm y) ∈ (targetChart O).source
    · let F : ℝ × E4 → E4 := fun p => targetChart O (G (p.1, (O.φ i).symm p.2))
      have hF : ContDiffAt ℝ ∞ F (t, y) := chart_local_smooth_map O G hG i t y hy hGt
      have hcont : ContinuousAt (fun p : ℝ × E4 => G (p.1, (O.φ i).symm p.2)) (t, y) :=
        hG.continuous.continuousAt.comp (continuousAt_fst.prodMk
          (((O.φ i).continuousOn_symm.continuousAt
            (by rw [O.target_eq i]; exact Metric.isOpen_ball.mem_nhds hy)).comp continuousAt_snd))
      have hopen_p : ∀ᶠ p : ℝ × E4 in 𝓝 (t, y), p.2 ∈ Metric.ball (0 : E4) 2 ∧
          G (p.1, (O.φ i).symm p.2) ∈ (targetChart O).source := by
        filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨Set.mem_univ t, hy⟩,
          hcont.preimage_mem_nhds ((targetChart O).open_source.mem_nhds hGt)] with p hp1 hp2
        exact ⟨hp1.2, hp2⟩
      have hev_s : (fun s => chartDensity O G i s y) =ᶠ[𝓝 t]
          fun s => pouChart O i y * (bumpTarget (F (s, y)) * (jacMat (fun z => F (s, z)) y).det) := by
        have hline : ContinuousAt (fun s : ℝ => (s, y)) t := continuousAt_id.prodMk continuousAt_const
        filter_upwards [hline.preimage_mem_nhds hopen_p] with s hs
        simp only [chartDensity, localPullback, pouChart, hy, hs.2, and_self, ↓reduceIte, F]
        ring
      have hev_c : ∀ c : Fin 4, (fun z => chartPiola O G i t z c) =ᶠ[𝓝 y]
          fun z => piolaField bumpTarget F t z c := by
        intro c
        have hslice : ContinuousAt (fun z : E4 => (t, z)) y := continuousAt_const.prodMk continuousAt_id
        filter_upwards [hslice.preimage_mem_nhds hopen_p] with z hz
        simp only [chartPiola, hz.1, hz.2, and_self, ↓reduceIte, F]
      have hpiola := piola_jacobi_identity bumpTarget F t y
        (hF.of_le (WithTop.coe_le_coe.mpr le_top))
        (bumpTarget.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      have hder := (hpiola.const_mul (pouChart O i y)).congr_of_eventuallyEq hev_s
      refine hder.congr_deriv (congrArg (pouChart O i y * ·) (Finset.sum_congr rfl (fun c _ => ?_)))
      simp only [pderiv, (hev_c c).fderiv_eq]
    · have hev := chart_local_vanish_outside_target O G hG.continuous i t y hy hGt
      have hev_s : (fun s => chartDensity O G i s y) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hev] with s hs
        exact hs.1
      have hev_c : ∀ c : Fin 4, (fun z => chartPiola O G i t z c) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        intro c
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hev] with z hz
        exact hz.2 c
      have hzero : pouChart O i y * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y = 0 := by
        have hsum0 : ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y = 0 :=
          Finset.sum_eq_zero (fun c _ => by simp [pderiv, (hev_c c).fderiv_eq])
        rw [hsum0, mul_zero]
      rw [hzero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_s
  · have hp0 : pouChart O i y = 0 := by simp [pouChart, hy]
    have hd0 : ∀ s : ℝ, chartDensity O G i s y = 0 := fun s => by simp [chartDensity, localPullback, hy]
    rw [hp0, zero_mul]
    have hfun : (fun s => chartDensity O G i s y) = fun _ => (0 : ℝ) := funext hd0
    rw [hfun]
    exact hasDerivAt_const t (0 : ℝ)

lemma chartDensity_deriv_continuous {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) :
    Continuous (fun p : ℝ × E4 =>
      pouChart O i p.2 * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i p.1 z c) c p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, y⟩
  by_cases hy : y ∈ Metric.ball (0 : E4) 2
  · have hcp_c : ∀ c : Fin 4, ContinuousAt
        (fun p : ℝ × E4 => pderiv (fun z => chartPiola O G i p.1 z c) c p.2) (t, y) := by
      intro c
      have hcd := chartPiola_contDiffAt_on_ball O G hG i t y hy c
      have hopen : ∀ᶠ q in 𝓝 (t, y), ContDiffAt ℝ 1 (fun p : ℝ × E4 => chartPiola O G i p.1 p.2 c) q :=
        (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by norm_num)
      have hev : (fun p : ℝ × E4 => pderiv (fun z => chartPiola O G i p.1 z c) c p.2) =ᶠ[𝓝 (t, y)]
          fun p => fderiv ℝ (fun q : ℝ × E4 => chartPiola O G i q.1 q.2 c) p (0, e4 c) := by
        filter_upwards [hopen] with q hq
        have hfd : DifferentiableAt ℝ (fun q : ℝ × E4 => chartPiola O G i q.1 q.2 c) q :=
          hq.differentiableAt (by norm_num)
        have hslice : HasFDerivAt (fun z : E4 => (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ E4) q.2 :=
          (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
        have hc := hfd.hasFDerivAt.comp q.2 hslice
        simpa [pderiv, Function.comp_def] using congrArg (fun L : E4 →L[ℝ] ℝ => L (e4 c)) hc.fderiv
      have hcd2 : ContDiffAt ℝ 2 (fun p : ℝ × E4 => chartPiola O G i p.1 p.2 c) (t, y) :=
        hcd.of_le (WithTop.coe_le_coe.mpr le_top)
      have hcd_fd : ContinuousAt
          (fun p : ℝ × E4 => fderiv ℝ (fun q : ℝ × E4 => chartPiola O G i q.1 q.2 c) p (0, e4 c)) (t, y) :=
        ((hcd2.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
      exact hcd_fd.congr_of_eventuallyEq hev
    have hsum_c : ∀ s : Finset (Fin 4), ContinuousAt
        (fun p : ℝ × E4 => ∑ c ∈ s, pderiv (fun z => chartPiola O G i p.1 z c) c p.2) (t, y) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuousAt_const
      | cons c s hc ih =>
        have hstep : (fun p : ℝ × E4 => ∑ c' ∈ Finset.cons c s hc,
            pderiv (fun z => chartPiola O G i p.1 z c') c' p.2) =
            fun p => pderiv (fun z => chartPiola O G i p.1 z c) c p.2 +
              ∑ c' ∈ s, pderiv (fun z => chartPiola O G i p.1 z c') c' p.2 := by
          funext p; exact Finset.sum_cons hc
        rw [hstep]
        exact (hcp_c c).add ih
    exact (((pouChart_contDiff O i).continuous.continuousAt).comp continuousAt_snd).mul
      (hsum_c Finset.univ)
  · have hy_gt : 3 / 2 < ‖y‖ := by
      have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      linarith
    have hev : (fun p : ℝ × E4 =>
        pouChart O i p.2 * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i p.1 z c) c p.2) =ᶠ[𝓝 (t, y)]
        fun _ => (0 : ℝ) := by
      have hopen : IsOpen {p : ℝ × E4 | (3 / 2 : ℝ) < ‖p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [hopen.mem_nhds hy_gt] with p hp
      rw [pouChart_eq_zero_of_ge O i (le_of_lt hp), zero_mul]
    exact continuousAt_const.congr_of_eventuallyEq hev

lemma chartDensity_continuous {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) :
    Continuous (fun p : ℝ × E4 => chartDensity O G i p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, y⟩
  by_cases hy : y ∈ Metric.ball (0 : E4) 2
  · by_cases hGt : G (t, (O.φ i).symm y) ∈ (targetChart O).source
    · let F : ℝ × E4 → E4 := fun p => targetChart O (G (p.1, (O.φ i).symm p.2))
      have hF : ContDiffAt ℝ ∞ F (t, y) := chart_local_smooth_map O G hG i t y hy hGt
      have hcont : ContinuousAt (fun p : ℝ × E4 => G (p.1, (O.φ i).symm p.2)) (t, y) :=
        hG.continuous.continuousAt.comp (continuousAt_fst.prodMk
          (((O.φ i).continuousOn_symm.continuousAt
            (by rw [O.target_eq i]; exact Metric.isOpen_ball.mem_nhds hy)).comp continuousAt_snd))
      have hev : (fun p : ℝ × E4 => chartDensity O G i p.1 p.2) =ᶠ[𝓝 (t, y)]
          fun p => pouChart O i p.2 * bumpTarget (F p) * (jacMat (fun z => F (p.1, z)) p.2).det := by
        filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨Set.mem_univ t, hy⟩,
          hcont.preimage_mem_nhds ((targetChart O).open_source.mem_nhds hGt)] with p hp1 hp2
        have hp1' : p.2 ∈ Metric.ball (0 : E4) 2 := hp1.2
        have hp2' : G (p.1, (O.φ i).symm p.2) ∈ (targetChart O).source := hp2
        simp only [chartDensity, localPullback, pouChart, hp1', hp2', and_self, ↓reduceIte, F]
      have hentry : ∀ r c : Fin 4,
          ContDiffAt ℝ ∞ (fun p : ℝ × E4 => jacMat (fun z => F (p.1, z)) p.2 r c) (t, y) := by
        intro r c
        have hcoord : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => (F p).ofLp r) (t, y) :=
          (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.contDiffAt.comp (t, y) hF
        have hev' : (fun p : ℝ × E4 => jacMat (fun z => F (p.1, z)) p.2 r c) =ᶠ[𝓝 (t, y)]
            fun p => fderiv ℝ (fun q : ℝ × E4 => (F q).ofLp r) p (0, e4 c) := by
          have hopen : ∀ᶠ q in 𝓝 (t, y), ContDiffAt ℝ 1 (fun q => (F q).ofLp r) q :=
            (hcoord.of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by norm_num)
          filter_upwards [hopen] with q hq
          have hfd := hq.differentiableAt (by norm_num)
          have hslice : HasFDerivAt (fun z : E4 => (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ E4) q.2 :=
            (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
          have hc := hfd.hasFDerivAt.comp q.2 hslice
          simpa [jacMat, Function.comp_def] using congrArg (fun L : E4 →L[ℝ] ℝ => L (e4 c)) hc.fderiv
        exact ((hcoord.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq hev'
      have hdet : ContDiffAt ℝ ∞ (fun p : ℝ × E4 => (jacMat (fun z => F (p.1, z)) p.2).det) (t, y) := by
        have hfun : (fun p : ℝ × E4 => (jacMat (fun z => F (p.1, z)) p.2).det) =
            fun p => ∑ π : Equiv.Perm (Fin 4),
              (Equiv.Perm.sign π : ℝ) * ∏ c : Fin 4, jacMat (fun z => F (p.1, z)) p.2 (π c) c := by
          funext p; rw [Matrix.det_apply']
        rw [hfun]
        have hprod_cd : ∀ (π : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)),
            ContDiffAt ℝ ∞ (fun p : ℝ × E4 => ∏ c ∈ s, jacMat (fun z => F (p.1, z)) p.2 (π c) c) (t, y) := by
          intro π s
          induction s using Finset.cons_induction with
          | empty => simpa using contDiffAt_const
          | cons a s ha ih =>
            have hstep : (fun p : ℝ × E4 => ∏ c ∈ Finset.cons a s ha, jacMat (fun z => F (p.1, z)) p.2 (π c) c) =
                fun p => jacMat (fun z => F (p.1, z)) p.2 (π a) a *
                  ∏ c ∈ s, jacMat (fun z => F (p.1, z)) p.2 (π c) c := by
              funext p; exact Finset.prod_cons ha
            rw [hstep]; exact (hentry (π a) a).mul ih
        exact ContDiffAt.sum (fun π _ => contDiffAt_const.mul (hprod_cd π Finset.univ))
      have hcd_prod : ContDiffAt ℝ ∞
          (fun p : ℝ × E4 => pouChart O i p.2 * bumpTarget (F p) * (jacMat (fun z => F (p.1, z)) p.2).det) (t, y) :=
        (((pouChart_contDiff O i).contDiffAt.comp (t, y) contDiffAt_snd).mul
          (bumpTarget.contDiff.contDiffAt.comp (t, y) hF)).mul hdet
      exact hcd_prod.continuousAt.congr_of_eventuallyEq hev
    · have hev := chart_local_vanish_outside_target O G hG.continuous i t y hy hGt
      exact continuousAt_const.congr_of_eventuallyEq (hev.mono (fun p hp => hp.1))
  · have hy_gt : 3 / 2 < ‖y‖ := by
      have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      linarith
    have hev : (fun p : ℝ × E4 => chartDensity O G i p.1 p.2) =ᶠ[𝓝 (t, y)] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {p : ℝ × E4 | (3 / 2 : ℝ) < ‖p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [hopen.mem_nhds hy_gt] with p hp
      unfold chartDensity localPullback
      split_ifs with h
      · have h0 : pou O i ((O.φ i).symm p.2) = 0 := by
          have := pouChart_eq_zero_of_ge O i (le_of_lt hp)
          simpa [pouChart, h.1] using this
        rw [h0]; ring
      · rfl
    exact continuousAt_const.congr_of_eventuallyEq hev

lemma hasDerivAt_integral_chartDensity {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (t : ℝ) :
    HasDerivAt (fun s => ∫ y : E4, chartDensity O G i s y)
      (∫ y : E4, pouChart O i y * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y) t := by
  let F' : ℝ → E4 → ℝ := fun s y =>
    pouChart O i y * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i s z c) c y
  have hF'_cont : Continuous (fun p : ℝ × E4 => F' p.1 p.2) := chartDensity_deriv_continuous O G hG i
  have hK_cont : Continuous (fun p : ℝ × E4 => chartDensity O G i p.1 p.2) := chartDensity_continuous O G hG i
  let Kset : Set (ℝ × E4) := Metric.closedBall t 1 ×ˢ Metric.closedBall (0 : E4) (3 / 2)
  have hKcp : IsCompact Kset := (isCompact_closedBall t 1).prod (isCompact_closedBall (0 : E4) (3 / 2))
  obtain ⟨C, hC⟩ := (hKcp.image (continuous_norm.comp hF'_cont)).bddAbove
  let M : ℝ := max C 0
  let bound : E4 → ℝ := (Metric.closedBall (0 : E4) (3 / 2)).indicator (fun _ => M)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hK_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (chartDensity O G i s) volume :=
    Filter.Eventually.of_forall (fun s => (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hK_int : Integrable (chartDensity O G i t) volume := by
    refine (hK_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (3 / 2)) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    apply hy
    change chartDensity O G i t y = 0
    unfold chartDensity localPullback
    split_ifs with h
    · have h0 : pou O i ((O.φ i).symm y) = 0 := by
        have := pouChart_eq_zero_of_ge O i hgt.le
        simpa [pouChart, h.1] using this
      rw [h0]; ring
    · rfl
  have hF'_meas : AEStronglyMeasurable (F' t) volume :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball t 1, ‖F' s y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall (fun y s hs => ?_)
    dsimp only [bound]
    by_cases hy : y ∈ Metric.closedBall (0 : E4) (3 / 2)
    · rw [Set.indicator_of_mem hy]
      have hmem : (s, y) ∈ Kset := ⟨Metric.ball_subset_closedBall hs, hy⟩
      have hleC : ‖F' s y‖ ≤ C := hC ⟨(s, y), hmem, rfl⟩
      exact le_trans hleC (le_max_left C 0)
    · rw [Set.indicator_of_notMem hy]
      have hgt : 3 / 2 < ‖y‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hy; linarith
      have hp0 : pouChart O i y = 0 := pouChart_eq_zero_of_ge O i hgt.le
      simp [F', hp0]
  have h_diff : ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball t 1, HasDerivAt (fun s' => chartDensity O G i s' y) (F' s y) s :=
    Filter.Eventually.of_forall (fun y s _ => chartDensity_hasDerivAt O G hG i s y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    hK_meas hK_int hF'_meas h_bound hbound_int h_diff).2

lemma integrable_pou_pderiv_piola {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (t : ℝ) (c : Fin 4) :
    Integrable (fun y : E4 => pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y) volume := by
  have hcont : Continuous (fun y : E4 => pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E4) 2
    · have hcd : ContDiffAt ℝ 2 (fun z => chartPiola O G i t z c) y :=
        ((chartPiola_contDiffAt_on_ball O G hG i t y hy c).comp y
          (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hc2 : ContinuousAt (fun z => pderiv (fun w => chartPiola O G i t w c) c z) y :=
        ((hcd.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
      exact ((pouChart_contDiff O i).continuous.continuousAt).mul hc2
    · have hgt : 3 / 2 < ‖y‖ := by
        have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        linarith
      have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : (fun z => pouChart O i z * pderiv (fun w => chartPiola O G i t w c) c z) =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.mem_of_superset (hopen.mem_nhds hgt) (fun z hz => by
          show pouChart O i z * pderiv (fun w => chartPiola O G i t w c) c z = 0
          rw [pouChart_eq_zero_of_ge O i (le_of_lt hz), zero_mul])
      exact continuousAt_const.congr_of_eventuallyEq hev
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (3 / 2)) ?_
  intro y hy; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hy (by
    show pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y = 0
    rw [pouChart_eq_zero_of_ge O i hgt.le, zero_mul])

lemma integrable_pderiv_pou_piola {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (t : ℝ) (c : Fin 4) :
    Integrable (fun y : E4 => pderiv (pouChart O i) c y * chartPiola O G i t y c) volume := by
  have hcont : Continuous (fun y : E4 => pderiv (pouChart O i) c y * chartPiola O G i t y c) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ Metric.ball (0 : E4) 2
    · have hc1 : ContinuousAt (fun z => pderiv (pouChart O i) c z) y :=
        ((pouChart_contDiff O i).continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const
      have hc2 : ContinuousAt (fun z => chartPiola O G i t z c) y :=
        ((chartPiola_contDiffAt_on_ball O G hG i t y hy c).comp y
          (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      exact hc1.mul hc2
    · have hgt : 3 / 2 < ‖y‖ := by
        have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        linarith
      have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : (fun z => pderiv (pouChart O i) c z * chartPiola O G i t z c) =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.mem_of_superset (hopen.mem_nhds hgt) (fun z hz => by
          have hev_p : pouChart O i =ᶠ[𝓝 z] fun _ => 0 :=
            Filter.mem_of_superset (hopen.mem_nhds hz) (fun w hw => pouChart_eq_zero_of_ge O i (le_of_lt hw))
          simp [pderiv, hev_p.fderiv_eq])
      exact continuousAt_const.congr_of_eventuallyEq hev
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (3 / 2)) ?_
  intro y hy; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hev_p : pouChart O i =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (hopen.mem_nhds hgt) (fun w hw => pouChart_eq_zero_of_ge O i (le_of_lt hw))
  exact hy (by simp [pderiv, hev_p.fderiv_eq])

lemma pderiv_pou_chartPiola {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (t : ℝ) (c : Fin 4) (y : E4) :
    pderiv (fun z => pouChart O i z * chartPiola O G i t z c) c y =
      pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y +
        pderiv (pouChart O i) c y * chartPiola O G i t y c := by
  by_cases hy : y ∈ Metric.ball (0 : E4) 2
  · have hd1 : DifferentiableAt ℝ (pouChart O i) y :=
      (pouChart_contDiff O i).differentiable (by simp) y
    have hd2 : DifferentiableAt ℝ (fun z => chartPiola O G i t z c) y :=
      ((chartPiola_contDiffAt_on_ball O G hG i t y hy c).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hmul := hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt
    rw [pderiv, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, pderiv]
    ring
  · have hgt : 3 / 2 < ‖y‖ := by
      have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      linarith
    have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hev_p : pouChart O i =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (hopen.mem_nhds hgt) (fun z hz => pouChart_eq_zero_of_ge O i (le_of_lt hz))
    have hev_h : (fun z => pouChart O i z * chartPiola O G i t z c) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      hev_p.mono (fun z hz => by dsimp only; rw [hz, zero_mul])
    simp only [pderiv, hev_h.fderiv_eq, hev_p.fderiv_eq, pouChart_eq_zero_of_ge O i (le_of_lt hgt),
      fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, add_zero]

lemma integral_pou_div_term_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (t : ℝ) (c : Fin 4) :
    ∫ y : E4, (pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y +
      pderiv (pouChart O i) c y * chartPiola O G i t y c) = 0 := by
  have hslice : ContDiff ℝ ∞ (fun y : E4 => (t, y)) :=
    (contDiff_const (c := t)).prodMk contDiff_id
  have hh_cd : ContDiff ℝ 1 (fun y : E4 => pouChart O i y * chartPiola O G i t y c) :=
    ((pou_chartPiola_contDiff O G hG i c).comp hslice).of_le (WithTop.coe_le_coe.mpr le_top)
  have hh_cp : HasCompactSupport (fun y : E4 => pouChart O i y * chartPiola O G i t y c) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (3 / 2)) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hy (by
      show pouChart O i y * chartPiola O G i t y c = 0
      rw [pouChart_eq_zero_of_ge O i hgt.le, zero_mul])
  rw [show (fun y : E4 => pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y +
      pderiv (pouChart O i) c y * chartPiola O G i t y c) =
      pderiv (fun z => pouChart O i z * chartPiola O G i t z c) c from
      funext (fun y => (pderiv_pou_chartPiola O G hG i t c y).symm)]
  exact integral_pderiv_eq_zero _ hh_cd hh_cp c

lemma integral_pou_div_eq_neg_grad {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (i : Fin O.m) (t : ℝ) :
    ∫ y : E4, pouChart O i y * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y =
      -(∫ y : E4, ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c) := by
  have hsum_zero : ∑ c : Fin 4,
      ((∫ y : E4, pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y) +
       (∫ y : E4, pderiv (pouChart O i) c y * chartPiola O G i t y c)) = 0 := by
    refine Finset.sum_eq_zero (fun c _ => ?_)
    rw [← integral_add (integrable_pou_pderiv_piola O G hG i t c) (integrable_pderiv_pou_piola O G hG i t c)]
    exact integral_pou_div_term_zero O G hG i t c
  rw [Finset.sum_add_distrib] at hsum_zero
  have hL : ∫ y : E4, pouChart O i y * ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y =
      ∑ c : Fin 4, ∫ y : E4, pouChart O i y * pderiv (fun z => chartPiola O G i t z c) c y := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum Finset.univ (fun c _ => integrable_pou_pderiv_piola O G hG i t c)
  have hR : ∫ y : E4, ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c =
      ∑ c : Fin 4, ∫ y : E4, pderiv (pouChart O i) c y * chartPiola O G i t y c :=
    integral_finsetSum Finset.univ (fun c _ => integrable_pderiv_pou_piola O G hG i t c)
  rw [hL, hR]
  linarith

lemma sum_integral_grad_pou_piola_eq_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) (t : ℝ) :
    ∑ i : Fin O.m, ∫ y : E4, ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c = 0 := by
  -- For each (i, k), define the chart-k pullback of pou i:
  let pouIn : Fin O.m → Fin O.m → E4 → ℝ := fun i k u =>
    if u ∈ Metric.ball (0 : E4) 2 then pou O i ((O.φ k).symm u) else 0
  have hpouIn_cd : ∀ i k : Fin O.m, ∀ u ∈ Metric.ball (0 : E4) 2,
      ContDiffAt ℝ ∞ (pouIn i k) u := by
    intro i k u hu
    have hev : pouIn i k =ᶠ[𝓝 u] fun w => pou O i ((O.φ k).symm w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
      simp only [pouIn, hw, ↓reduceIte]
    have hmd : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun w => pou O i ((O.φ k).symm w)) u :=
      (pou_contMDiff O i _).comp u ((O.smooth_symm k).contMDiffAt (Metric.isOpen_ball.mem_nhds hu))
    exact (contMDiffAt_iff_contDiffAt.mp hmd).congr_of_eventuallyEq hev
  -- Key change-of-variables identity between (i, k) and (k, i):
  have hcov_ik : ∀ i k : Fin O.m,
      ∫ y : E4, pouIn k i y * ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c =
      ∫ u : E4, pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c := by
    intro i k
    let Uik : Set E4 := Metric.ball (0 : E4) 2 ∩ (O.φ i).symm ⁻¹' (O.φ k).source
    let Uki : Set E4 := Metric.ball (0 : E4) 2 ∩ (O.φ k).symm ⁻¹' (O.φ i).source
    have hUik_open : IsOpen Uik := trans_open O.toBallAtlas i k
    have hUki_open : IsOpen Uki := trans_open O.toBallAtlas k i
    let τ : E4 → E4 := O.φ i ∘ (O.φ k).symm
    have hτ_img : τ '' Uki = Uik := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(O.target_eq i) ▸ (O.φ i).map_source hu.2, ?_⟩
        change (O.φ i).symm (O.φ i ((O.φ k).symm u)) ∈ (O.φ k).source
        rw [(O.φ i).left_inv hu.2]
        exact (O.φ k).map_target (O.target_eq k ▸ hu.1)
      · intro hy
        refine ⟨O.φ k ((O.φ i).symm y), ⟨(O.target_eq k) ▸ (O.φ k).map_source hy.2, ?_⟩, ?_⟩
        · change (O.φ k).symm (O.φ k ((O.φ i).symm y)) ∈ (O.φ i).source
          rw [(O.φ k).left_inv hy.2]
          exact (O.φ i).map_target (O.target_eq i ▸ hy.1)
        · simp only [τ, Function.comp_apply, (O.φ k).left_inv hy.2]
          exact (O.φ i).right_inv (O.target_eq i ▸ hy.1)
    have hLHS_set : ∫ y : E4, pouIn k i y * ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c =
        ∫ y in Uik, pouIn k i y * ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c := by
      rw [← integral_indicator hUik_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
      by_cases hy : y ∈ Uik
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        by_cases hy2 : y ∈ Metric.ball (0 : E4) 2
        · have hnotk : (O.φ i).symm y ∉ (O.φ k).source := fun hk => hy ⟨hy2, hk⟩
          simp only [pouIn, hy2, ↓reduceIte, pou_eq_zero_of_notMem O k hnotk, zero_mul]
        · simp only [pouIn, hy2, ↓reduceIte, zero_mul]
    have hRHS_set : ∫ u : E4, pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c =
        ∫ u in Uki, pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c := by
      rw [← integral_indicator hUki_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
      by_cases hu : u ∈ Uki
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]
        by_cases hu2 : u ∈ Metric.ball (0 : E4) 2
        · have hnoti : (O.φ k).symm u ∉ (O.φ i).source := fun hi => hu ⟨hu2, hi⟩
          -- On a neighborhood of u inside ball 0 2, either pou O i ((O.φ k).symm w) = 0 (outside K_i)
          -- Actually pou O i vanishes outside compact K_i ⊆ (O.φ i).source!
          let Ki : Set X := (O.φ i).symm '' Metric.closedBall (0 : E4) (3 / 2)
          have hKisub : Metric.closedBall (0 : E4) (3 / 2) ⊆ (O.φ i).target := by
            rw [O.target_eq i]; exact Metric.closedBall_subset_ball (by norm_num)
          have hKicl : IsClosed Ki :=
            ((isCompact_closedBall (0 : E4) (3 / 2)).image_of_continuousOn
              ((O.φ i).continuousOn_symm.mono hKisub)).isClosed
          have hnotKi : (O.φ k).symm u ∉ Ki := by
            rintro ⟨z, hz, hEq⟩; exact hnoti (hEq ▸ (O.φ i).map_target (hKisub hz))
          have hcont_k : ContinuousAt (O.φ k).symm u :=
            (O.φ k).continuousOn_symm.continuousAt (O.target_eq k ▸ Metric.isOpen_ball.mem_nhds hu2)
          have hev0 : pouIn i k =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hu2,
              hcont_k.preimage_mem_nhds (hKicl.isOpen_compl.mem_nhds hnotKi)] with w hw2 hwK
            simp only [pouIn, hw2, ↓reduceIte]
            by_cases hwi : (O.φ k).symm w ∈ (O.φ i).source
            · apply pou_eq_zero_of_norm_ge O i hwi
              by_contra hlt; push Not at hlt
              exact hwK ⟨O.φ i ((O.φ k).symm w),
                by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le,
                (O.φ i).left_inv hwi⟩
            · exact pou_eq_zero_of_notMem O i hwi
          have hsum0 : ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c = 0 :=
            Finset.sum_eq_zero (fun c _ => by simp [pderiv, hev0.fderiv_eq])
          change pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c = 0
          rw [hsum0, mul_zero]
        · change pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c = 0
          simp only [pouChart, hu2, ↓reduceIte, zero_mul]
    rw [hLHS_set, hRHS_set, ← hτ_img]
    have hτ_cd : ∀ u ∈ Uki, ContDiffAt ℝ ∞ τ u := fun u hu =>
      (trans_contDiffOn O.toBallAtlas k i).contDiffAt (hUki_open.mem_nhds hu)
    have hτ_fd : ∀ u ∈ Uki, HasFDerivWithinAt τ (fderiv ℝ τ u) Uki u := fun u hu =>
      ((hτ_cd u hu).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hτ_inj : Set.InjOn τ Uki := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hx : (O.φ k).symm u₁ = (O.φ k).symm u₂ := by
        calc (O.φ k).symm u₁ = (O.φ i).symm (τ u₁) := ((O.φ i).left_inv hu₁.2).symm
          _ = (O.φ i).symm (τ u₂) := congrArg (O.φ i).symm hEq
          _ = (O.φ k).symm u₂ := (O.φ i).left_inv hu₂.2
      calc u₁ = O.φ k ((O.φ k).symm u₁) := ((O.φ k).right_inv (O.target_eq k ▸ hu₁.1)).symm
        _ = O.φ k ((O.φ k).symm u₂) := congrArg (O.φ k) hx
        _ = u₂ := (O.φ k).right_inv (O.target_eq k ▸ hu₂.1)
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) hUki_open.measurableSet hτ_fd hτ_inj]
    refine setIntegral_congr_fun hUki_open.measurableSet (fun u hu => ?_)
    have hτu_in : τ u ∈ Uik := hτ_img ▸ ⟨u, hu, rfl⟩
    have hτ_diff : DifferentiableAt ℝ τ u := (hτ_cd u hu).differentiableAt (by simp)
    have hdet_pos : 0 < (jacMat τ u).det := by
      have hx_k : (O.φ k).symm u ∈ (O.φ k).source := (O.φ k).map_target (O.target_eq k ▸ hu.1)
      have hri : O.φ k ((O.φ k).symm u) = u := (O.φ k).right_inv (O.target_eq k ▸ hu.1)
      simpa [hri, τ] using O.det_pos k i ((O.φ k).symm u) hx_k hu.2
    change |LinearMap.det (fderiv ℝ τ u : E4 →ₗ[ℝ] E4)| • _ = _
    rw [(jacMat_det_eq τ u hτ_diff).symm, abs_of_pos hdet_pos, smul_eq_mul]
    have hpou_eq : pouIn k i (τ u) = pouChart O k u := by
      simp only [pouIn, pouChart, hτu_in.1, hu.1, ↓reduceIte]
      have hli : (O.φ i).symm (τ u) = (O.φ k).symm u := (O.φ i).left_inv hu.2
      rw [hli]
    rw [hpou_eq]
    by_cases hGt : G (t, (O.φ k).symm u) ∈ (targetChart O).source
    · have hGt_i : G (t, (O.φ i).symm (τ u)) ∈ (targetChart O).source := by
        simpa [τ, (O.φ i).left_inv hu.2] using hGt
      let Fi : ℝ × E4 → E4 := fun p => targetChart O (G (p.1, (O.φ i).symm p.2))
      let Fk : ℝ × E4 → E4 := fun p => targetChart O (G (p.1, (O.φ k).symm p.2))
      have hFi_cd : ContDiffAt ℝ ∞ Fi (t, τ u) := chart_local_smooth_map O G hG i t (τ u) hτu_in.1 hGt_i
      have hFi_diff : DifferentiableAt ℝ (fun z => Fi (t, z)) (τ u) :=
        (hFi_cd.comp (τ u) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have hρ_diff : DifferentiableAt ℝ (pouChart O i) (τ u) :=
        (pouChart_contDiff O i).differentiable (by simp) (τ u)
      have hpou_comp : (pouChart O i ∘ τ) =ᶠ[𝓝 u] pouIn i k := by
        filter_upwards [hUki_open.mem_nhds hu] with w hw
        have hτw : τ w ∈ Uik := hτ_img ▸ ⟨w, hw, rfl⟩
        simp only [Function.comp_apply, pouChart, pouIn, hτw.1, hw.1, ↓reduceIte]
        rw [show (O.φ i).symm (τ w) = (O.φ k).symm w from (O.φ i).left_inv hw.2]
      have hF_comp : (fun p : ℝ × E4 => Fi (p.1, τ p.2)) =ᶠ[𝓝 (t, u)] Fk := by
        filter_upwards [(isOpen_univ.prod hUki_open).mem_nhds ⟨Set.mem_univ t, hu⟩] with p hp
        simp only [Fi, Fk]
        rw [show (O.φ i).symm (τ p.2) = (O.φ k).symm p.2 from (O.φ i).left_inv hp.2.2]
      have hpf_eq : ∀ c : Fin 4,
          piolaField bumpTarget (fun p => Fi (p.1, τ p.2)) t u c = chartPiola O G k t u c := by
        intro c
        simp only [chartPiola, hu.1, hGt, and_self, ↓reduceIte]
        have h1 : Fi (t, τ u) = Fk (t, u) := hF_comp.self_of_nhds
        have h2 : jacMat (fun z => Fi (t, τ z)) u = jacMat (fun z => Fk (t, z)) u := by
          ext r j
          have hev_z : (fun z => (Fi (t, τ z)).ofLp r) =ᶠ[𝓝 u] fun z => (Fk (t, z)).ofLp r :=
            Filter.mem_of_superset
              ((continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hF_comp)
              (fun z hz => congrArg (fun v : E4 => v.ofLp r) hz)
          simp only [jacMat, hev_z.fderiv_eq]
        have h3 : ∀ r : Fin 4, deriv (fun s => (Fi (s, τ u)).ofLp r) t =
            deriv (fun s => (Fk (s, u)).ofLp r) t := by
          intro r
          have hev_s : (fun s => (Fi (s, τ u)).ofLp r) =ᶠ[𝓝 t] fun s => (Fk (s, u)).ofLp r :=
            Filter.mem_of_superset
              ((continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hF_comp)
              (fun s hs => congrArg (fun v : E4 => v.ofLp r) hs)
          exact hev_s.deriv_eq
        simp only [piolaField, h1, h2, h3, Fk]
      have hpf_i : ∀ d : Fin 4, chartPiola O G i t (τ u) d = piolaField bumpTarget Fi t (τ u) d :=
        fun d => by simp only [chartPiola, hτu_in.1, hGt_i, and_self, ↓reduceIte, Fi]
      have hcov_pt := piolaField_change_of_var bumpTarget Fi τ (pouChart O i) t u hτ_diff hFi_diff hρ_diff
      have hLHS_pt : ∑ c : Fin 4, pderiv (pouChart O i ∘ τ) c u *
          piolaField bumpTarget (fun p => Fi (p.1, τ p.2)) t u c =
          ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [pderiv, hpou_comp.fderiv_eq, hpf_eq c]; rfl
      have hRHS_pt : ∑ d : Fin 4, pderiv (pouChart O i) d (τ u) * chartPiola O G i t (τ u) d =
          ∑ d : Fin 4, pderiv (pouChart O i) d (τ u) * piolaField bumpTarget Fi t (τ u) d :=
        Finset.sum_congr rfl (fun d _ => by rw [hpf_i d])
      rw [hRHS_pt, ← hLHS_pt, hcov_pt]
      ring
    · have hGt_i : G (t, (O.φ i).symm (τ u)) ∉ (targetChart O).source := by
        simpa [τ, (O.φ i).left_inv hu.2] using hGt
      have h0k : ∀ c, chartPiola O G k t u c = 0 := fun c => by simp [chartPiola, hGt]
      have h0i : ∀ d, chartPiola O G i t (τ u) d = 0 := fun d => by simp [chartPiola, hGt_i]
      simp [h0k, h0i]
  -- Integrability of each (i, k) term:
  have hint_ik : ∀ i k : Fin O.m,
      Integrable (fun u : E4 => pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c) volume := by
    intro i k
    have hcont : Continuous (fun u : E4 => pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c) := by
      rw [continuous_iff_continuousAt]
      intro u
      by_cases hu : u ∈ Metric.ball (0 : E4) 2
      · have hc_c : ∀ c : Fin 4, ContinuousAt (fun z => pderiv (pouIn i k) c z * chartPiola O G k t z c) u := by
          intro c
          have hc1 : ContinuousAt (fun z => pderiv (pouIn i k) c z) u :=
            (((hpouIn_cd i k u hu).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).continuousAt).clm_apply
              continuousAt_const
          have hc2 : ContinuousAt (fun z => chartPiola O G k t z c) u :=
            ((chartPiola_contDiffAt_on_ball O G hG k t u hu c).comp u
              (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
          exact hc1.mul hc2
        have hsum_c : ∀ s : Finset (Fin 4), ContinuousAt
            (fun z => ∑ c ∈ s, pderiv (pouIn i k) c z * chartPiola O G k t z c) u := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using continuousAt_const
          | cons c s hc ih =>
            have hstep : (fun z => ∑ c' ∈ Finset.cons c s hc, pderiv (pouIn i k) c' z * chartPiola O G k t z c') =
                fun z => pderiv (pouIn i k) c z * chartPiola O G k t z c +
                  ∑ c' ∈ s, pderiv (pouIn i k) c' z * chartPiola O G k t z c' := by
              funext z; exact Finset.sum_cons hc
            rw [hstep]; exact (hc_c c).add ih
        exact ((pouChart_contDiff O k).continuous.continuousAt).mul (hsum_c Finset.univ)
      · have hgt : 3 / 2 < ‖u‖ := by
          have : 2 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
          linarith
        have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have hev : (fun z => pouChart O k z * ∑ c : Fin 4, pderiv (pouIn i k) c z * chartPiola O G k t z c) =ᶠ[𝓝 u] fun _ => 0 :=
          Filter.mem_of_superset (hopen.mem_nhds hgt) (fun z hz => by
            show pouChart O k z * ∑ c : Fin 4, pderiv (pouIn i k) c z * chartPiola O G k t z c = 0
            rw [pouChart_eq_zero_of_ge O k (le_of_lt hz), zero_mul])
        exact continuousAt_const.congr_of_eventuallyEq hev
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (3 / 2)) ?_
    intro u hu; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hu (by
      show pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c = 0
      rw [pouChart_eq_zero_of_ge O k hgt.le, zero_mul])
  have hint_ki_y : ∀ i k : Fin O.m,
      Integrable (fun y : E4 => pouIn k i y * ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c) volume := by
    intro i k
    have hcont : Continuous (fun y : E4 => pouIn k i y * ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ Metric.ball (0 : E4) 2
      · have hc_c : ∀ c : Fin 4, ContinuousAt (fun z => pderiv (pouChart O i) c z * chartPiola O G i t z c) y := by
          intro c
          have hc1 : ContinuousAt (fun z => pderiv (pouChart O i) c z) y :=
            ((pouChart_contDiff O i).continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const
          have hc2 : ContinuousAt (fun z => chartPiola O G i t z c) y :=
            ((chartPiola_contDiffAt_on_ball O G hG i t y hy c).comp y
              (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
          exact hc1.mul hc2
        have hsum_c : ∀ s : Finset (Fin 4), ContinuousAt
            (fun z => ∑ c ∈ s, pderiv (pouChart O i) c z * chartPiola O G i t z c) y := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using continuousAt_const
          | cons c s hc ih =>
            have hstep : (fun z => ∑ c' ∈ Finset.cons c s hc, pderiv (pouChart O i) c' z * chartPiola O G i t z c') =
                fun z => pderiv (pouChart O i) c z * chartPiola O G i t z c +
                  ∑ c' ∈ s, pderiv (pouChart O i) c' z * chartPiola O G i t z c' := by
              funext z; exact Finset.sum_cons hc
            rw [hstep]; exact (hc_c c).add ih
        exact ((hpouIn_cd k i y hy).continuousAt).mul (hsum_c Finset.univ)
      · have hgt : 3 / 2 < ‖y‖ := by
          have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
          linarith
        have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have hev : (fun z => pouIn k i z * ∑ c : Fin 4, pderiv (pouChart O i) c z * chartPiola O G i t z c) =ᶠ[𝓝 y] fun _ => 0 :=
          Filter.mem_of_superset (hopen.mem_nhds hgt) (fun z hz => by
            have hev_p : pouChart O i =ᶠ[𝓝 z] fun _ => 0 :=
              Filter.mem_of_superset (hopen.mem_nhds hz) (fun w hw => pouChart_eq_zero_of_ge O i (le_of_lt hw))
            have hs0 : ∑ c : Fin 4, pderiv (pouChart O i) c z * chartPiola O G i t z c = 0 :=
              Finset.sum_eq_zero (fun c _ => by simp [pderiv, hev_p.fderiv_eq])
            show pouIn k i z * ∑ c : Fin 4, pderiv (pouChart O i) c z * chartPiola O G i t z c = 0
            rw [hs0, mul_zero])
        exact continuousAt_const.congr_of_eventuallyEq hev
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (3 / 2)) ?_
    intro y hy; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hev_p : pouChart O i =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.mem_of_superset (hopen.mem_nhds hgt) (fun w hw => pouChart_eq_zero_of_ge O i (le_of_lt hw))
    have hs0 : ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c = 0 :=
      Finset.sum_eq_zero (fun c _ => by simp [pderiv, hev_p.fderiv_eq])
    exact hy (by change pouIn k i y * ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c = 0; rw [hs0, mul_zero])
  have hinsert : ∀ i : Fin O.m,
      ∫ y : E4, ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c =
      ∑ k : Fin O.m, ∫ y : E4, pouIn k i y * ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c := by
    intro i
    rw [← integral_finsetSum Finset.univ (fun k _ => hint_ki_y i k)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    dsimp only
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ Metric.ball (0 : E4) 2
    · have hsum1 : ∑ k : Fin O.m, pouIn k i y = 1 := by
        simp only [pouIn, hy, ↓reduceIte]
        exact pou_sum_one O ((O.φ i).symm y)
      rw [hsum1, one_mul]
    · have hgt : 3 / 2 < ‖y‖ := by
        have : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        linarith
      have hopen : IsOpen {z : E4 | (3 / 2 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev_p : pouChart O i =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.mem_of_superset (hopen.mem_nhds hgt) (fun w hw => pouChart_eq_zero_of_ge O i (le_of_lt hw))
      have hs0 : ∑ c : Fin 4, pderiv (pouChart O i) c y * chartPiola O G i t y c = 0 :=
        Finset.sum_eq_zero (fun c _ => by simp [pderiv, hev_p.fderiv_eq])
      rw [hs0, mul_zero]
  simp_rw [hinsert, hcov_ik]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [← integral_finsetSum Finset.univ (fun i _ => hint_ik i k)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun u => ?_))
  change ∑ i : Fin O.m, pouChart O k u * ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c = 0
  by_cases hu : u ∈ Metric.ball (0 : E4) 2
  · rw [← Finset.mul_sum]
    have hsum_zero : ∑ i : Fin O.m, ∑ c : Fin 4, pderiv (pouIn i k) c u * chartPiola O G k t u c = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      rw [← Finset.sum_mul]
      have hfd_sum : HasFDerivAt (fun z : E4 => ∑ i : Fin O.m, pouIn i k z)
          (∑ i : Fin O.m, fderiv ℝ (pouIn i k) u) u :=
        HasFDerivAt.fun_sum (fun i _ => ((hpouIn_cd i k u hu).differentiableAt (by simp)).hasFDerivAt)
      have hev_one : (fun z : E4 => ∑ i : Fin O.m, pouIn i k z) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z hz
        simp only [pouIn, hz, ↓reduceIte]
        exact pou_sum_one O ((O.φ k).symm z)
      have hfd_zero : (∑ i : Fin O.m, fderiv ℝ (pouIn i k) u) = 0 := by
        rw [← hfd_sum.fderiv, hev_one.fderiv_eq]
        simp
      have hp0 : ∑ i : Fin O.m, pderiv (pouIn i k) c u = 0 := by
        have := congrArg (fun L : E4 →L[ℝ] ℝ => L (e4 c)) hfd_zero
        simpa [FunLike.coe_sum, Finset.sum_apply, pderiv] using this
      rw [hp0, zero_mul]
    rw [hsum_zero, mul_zero]
  · simp [pouChart, hu]

lemma degInt_homotopy_invariant {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (G : ℝ × X → X)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G) :
    degInt O (fun x => G (-1, x)) = degInt O (fun x => G (2, x)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => degInt O (fun x => G (s, x))) 0 t := by
    intro t
    have hsum : HasDerivAt (fun s => ∑ i : Fin O.m, ∫ y : E4, chartDensity O G i s y)
        (∑ i : Fin O.m, ∫ y : E4, pouChart O i y *
          ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y) t :=
      HasDerivAt.fun_sum (fun i _ => hasDerivAt_integral_chartDensity O G hG i t)
    have hzero : ∑ i : Fin O.m, ∫ y : E4, pouChart O i y *
        ∑ c : Fin 4, pderiv (fun z => chartPiola O G i t z c) c y = 0 := by
      simp_rw [integral_pou_div_eq_neg_grad O G hG _ t, Finset.sum_neg_distrib]
      rw [sum_integral_grad_pou_piola_eq_zero O G hG t, neg_zero]
    rw [hzero] at hsum
    exact hsum
  exact is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) (-1) 2

end SmoothDegree

/- ==========================================================================
   SECTION 4: Chart-by-chart smooth approximation of the contracting homotopy
   ========================================================================== -/

section SmoothHomotopyApprox

open scoped unitInterval

lemma contMDiffAt_prod_to_contDiffAt_E4 {f : ℝ × E4 → E4} {p : ℝ × E4}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ f p) :
    ContDiffAt ℝ ∞ f p := by
  rw [contMDiffAt_iff] at hf
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, chartAt_self_eq, Function.comp_def,
    contDiffWithinAt_univ] using hf.2

lemma contDiffAt_E4_to_contMDiffAt_prod {f : ℝ × E4 → E4} {p : ℝ × E4}
    (hf : ContDiffAt ℝ ∞ f p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ f p := by
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, chartAt_self_eq, Function.comp_def,
    contDiffWithinAt_univ] using hf

lemma exists_ball_chart_in_open {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (x : X) {W : Set X} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ ψ : OpenPartialHomeomorph X E4,
      x ∈ ψ.source ∧ ψ x = 0 ∧ ψ.source ⊆ W ∧ ψ.target = Metric.ball (0 : E4) 2 ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ ψ.source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ.symm (Metric.ball (0 : E4) 2) := by
  rcases exists_ball_chart_at x with ⟨ψ₀, hx0, hψ0x, hψ0tgt, hψ0to, hψ0symm⟩
  have hopen : IsOpen (ψ₀.target ∩ ψ₀.symm ⁻¹' W) := ψ₀.isOpen_inter_preimage_symm hW
  have h0mem : (0 : E4) ∈ ψ₀.target ∩ ψ₀.symm ⁻¹' W := by
    refine ⟨?_, ?_⟩
    · rw [hψ0tgt]; exact Metric.mem_ball_self (by norm_num)
    · change ψ₀.symm 0 ∈ W
      rw [← hψ0x, ψ₀.left_inv hx0]; exact hxW
  rcases Metric.isOpen_iff.mp hopen 0 h0mem with ⟨R, hRpos, hRball⟩
  let r : ℝ := min 1 (R / 2)
  have hrpos : 0 < r := lt_min one_pos (half_pos hRpos)
  have hrne : r ≠ 0 := hrpos.ne'
  let sc : E4 ≃ₜ E4 := Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hrne)
  have hsc_apply : ∀ y : E4, sc y = r⁻¹ • y := fun y => by
    simp [sc, Homeomorph.smulOfNeZero, Units.mk0]
  have hsc_symm : ∀ z : E4, sc.symm z = r • z := fun z => by
    simp [sc, Homeomorph.smulOfNeZero, Units.mk0]
  have hball_sub : Metric.ball (0 : E4) 2 ⊆ sc '' (ψ₀.target ∩ ψ₀.symm ⁻¹' W) := by
    intro z hz
    refine ⟨sc.symm z, ?_, sc.apply_symm_apply z⟩
    apply hRball
    rw [Metric.mem_ball, hsc_symm, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
    have hz2 : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hrR : r ≤ R / 2 := min_le_right _ _
    nlinarith
  let e1 : OpenPartialHomeomorph X E4 := ψ₀.transHomeomorph sc
  let ψ : OpenPartialHomeomorph X E4 :=
    e1.trans (OpenPartialHomeomorph.ofSet (Metric.ball (0 : E4) 2) Metric.isOpen_ball)
  have hψ_tgt : ψ.target = Metric.ball (0 : E4) 2 := by
    ext z
    simp only [ψ, e1, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, Set.mem_inter_iff,
      Set.mem_preimage, id_eq, and_iff_left_iff_imp]
    intro hz
    rcases hball_sub hz with ⟨y, hy, rfl⟩
    simpa [OpenPartialHomeomorph.transHomeomorph_target] using hy.1
  have hψ_src_sub_0 : ψ.source ⊆ ψ₀.source := fun y hy => hy.1
  have hψ_src_sub_W : ψ.source ⊆ W := by
    intro y hy
    have hmem : ψ y ∈ Metric.ball (0 : E4) 2 := by rw [← hψ_tgt]; exact ψ.map_source hy
    rcases hball_sub hmem with ⟨u, hu, hu_eq⟩
    have hψy : ψ y = sc (ψ₀ y) := rfl
    have hu_eq' : u = ψ₀ y := sc.injective (hu_eq.trans hψy)
    have : ψ₀.symm (ψ₀ y) ∈ W := hu_eq' ▸ hu.2
    rwa [ψ₀.left_inv hy.1] at this
  have hx_ψ : x ∈ ψ.source := by
    refine ⟨hx0, ?_⟩
    change sc (ψ₀ x) ∈ Metric.ball (0 : E4) 2
    rw [hψ0x, hsc_apply, smul_zero]
    exact Metric.mem_ball_self (by norm_num)
  have hψx : ψ x = 0 := by
    change sc (ψ₀ x) = 0
    rw [hψ0x, hsc_apply, smul_zero]
  have hsc_cd : ContDiff ℝ ∞ sc := by
    rw [show (sc : E4 → E4) = fun y => r⁻¹ • y from funext hsc_apply]
    exact contDiff_id.const_smul r⁻¹
  have hsc_symm_cd : ContDiff ℝ ∞ sc.symm := by
    rw [show (sc.symm : E4 → E4) = fun z => r • z from funext hsc_symm]
    exact contDiff_id.const_smul r
  have hsm_to : ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ ψ.source :=
    hsc_cd.contMDiff.comp_contMDiffOn (hψ0to.mono hψ_src_sub_0)
  have hsm_symm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ.symm (Metric.ball (0 : E4) 2) := by
    have hsub : sc.symm '' Metric.ball (0 : E4) 2 ⊆ Metric.ball (0 : E4) 2 := by
      rintro _ ⟨z, hz, rfl⟩
      rcases hball_sub hz with ⟨u, hu, hu_eq⟩
      have : sc.symm z = u := by rw [← hu_eq, sc.symm_apply_apply]
      rw [this, ← hψ0tgt]; exact hu.1
    have h1 : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (fun z => ψ₀.symm (sc.symm z)) (Metric.ball (0 : E4) 2) :=
      hψ0symm.comp hsc_symm_cd.contMDiff.contMDiffOn (fun z hz => hsub ⟨z, hz, rfl⟩)
    exact h1.congr (fun z _ => rfl)
  exact ⟨ψ, hx_ψ, hψx, hψ_src_sub_W, hψ_tgt, hsm_to, hsm_symm⟩

def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampUnit_of_le_zero {t : ℝ} (ht : t ≤ 0) : clampUnit t = 0 := by
  apply Subtype.ext
  change max 0 (min 1 t) = 0
  rw [min_eq_right (le_trans ht zero_le_one), max_eq_left ht]

lemma clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnit t = 1 := by
  apply Subtype.ext
  change max 0 (min 1 t) = 1
  rw [min_eq_left ht, max_eq_right zero_le_one]

structure SmoothPatch {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) where
  α : OpenPartialHomeomorph (ℝ × X) (ℝ × E4)
  l : Fin O.m
  target_eq : α.target = Metric.ball (0 : ℝ × E4) 2
  smooth_to : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ α α.source
  smooth_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ α.symm α.target
  time_sub : ∀ q ∈ α.source, q.1 ∈ Ioo (-1 / 2 : ℝ) (3 / 2)

def SmoothPatch.V {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) : Set (ℝ × X) :=
  P.α.source ∩ P.α ⁻¹' Metric.ball (0 : ℝ × E4) 1

def SmoothPatch.K {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) : Set (ℝ × X) :=
  P.α.symm '' Metric.closedBall (0 : ℝ × E4) (7 / 4)

def SmoothPatch.Oset {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) : Set X :=
  (O.φ P.l).source ∩ (O.φ P.l) ⁻¹' Metric.ball (0 : E4) (3 / 2)

lemma SmoothPatch.isOpen_V {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) :
    IsOpen P.V :=
  P.α.isOpen_inter_preimage Metric.isOpen_ball

lemma SmoothPatch.isOpen_Oset {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) :
    IsOpen P.Oset :=
  (O.φ P.l).isOpen_inter_preimage Metric.isOpen_ball

lemma SmoothPatch.K_subset_source {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) :
    P.K ⊆ P.α.source := by
  rintro _ ⟨z, hz, rfl⟩
  apply P.α.map_target
  rw [P.target_eq]
  exact Metric.closedBall_subset_ball (by norm_num) hz

lemma SmoothPatch.isCompact_K {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) :
    IsCompact P.K := by
  have hsub : Metric.closedBall (0 : ℝ × E4) (7 / 4) ⊆ P.α.target := by
    rw [P.target_eq]; exact Metric.closedBall_subset_ball (by norm_num)
  exact (isCompact_closedBall (0 : ℝ × E4) (7 / 4)).image_of_continuousOn
    (P.α.continuousOn_symm.mono hsub)

lemma SmoothPatch.V_subset_K {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] {O : OrientedBallAtlas X} (P : SmoothPatch O) :
    P.V ⊆ P.K := by
  intro q hq
  refine ⟨P.α q, ?_, P.α.left_inv hq.1⟩
  exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hq.2)

lemma exists_smoothPatch_at {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X) (Hext : ℝ × X → X)
    (hHext : Continuous Hext) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : X) :
    ∃ P : SmoothPatch O, (t, x) ∈ P.V ∧ Hext '' P.α.source ⊆ P.Oset := by
  rcases O.cover_unit (Hext (t, x)) with ⟨l, hl_src, hl_norm⟩
  let Oset : Set X := (O.φ l).source ∩ (O.φ l) ⁻¹' Metric.ball (0 : E4) (3 / 2)
  have hOset_open : IsOpen Oset := (O.φ l).isOpen_inter_preimage Metric.isOpen_ball
  have hH_mem : Hext (t, x) ∈ Oset := by
    refine ⟨hl_src, ?_⟩
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    linarith
  have hpre : Hext ⁻¹' Oset ∈ 𝓝 (t, x) := hHext.continuousAt.preimage_mem_nhds (hOset_open.mem_nhds hH_mem)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  rcases hpre with ⟨U1, hU1, U2, hU2, hUsub⟩
  rcases Metric.mem_nhds_iff.mp hU1 with ⟨δ', hδ'pos, hδ'sub⟩
  rcases mem_nhds_iff.mp hU2 with ⟨W, hWU2, hWopen, hxW⟩
  let δ : ℝ := min (δ' / 3) (1 / 8)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδne : δ ≠ 0 := hδpos.ne'
  rcases exists_ball_chart_in_open x hWopen hxW with ⟨ψ, hxψ, hψx, hψW, hψtgt, hψto, hψsymm⟩
  let aff1 : ℝ ≃ₜ ℝ :=
    (Homeomorph.addRight (-t)).trans (Homeomorph.smulOfNeZero δ⁻¹ (inv_ne_zero hδne))
  have haff1_apply : ∀ s : ℝ, aff1 s = δ⁻¹ * (s - t) := fun s => by
    simp [aff1, Homeomorph.smulOfNeZero, Units.mk0, Homeomorph.addRight, sub_eq_add_neg]; ring
  have haff1_symm : ∀ u : ℝ, aff1.symm u = t + δ * u := fun u => by
    simp [aff1, Homeomorph.smulOfNeZero, Units.mk0, Homeomorph.addRight, add_comm]
  let ρ : OpenPartialHomeomorph ℝ ℝ :=
    (aff1.toOpenPartialHomeomorph).trans
      (OpenPartialHomeomorph.ofSet (Metric.ball (0 : ℝ) 2) Metric.isOpen_ball)
  have hρ_tgt : ρ.target = Metric.ball (0 : ℝ) 2 := by
    ext u
    simp [ρ]
  have hρ_src : ∀ s : ℝ, s ∈ ρ.source ↔ |s - t| < 2 * δ := by
    intro s
    simp only [ρ, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.ofSet_source,
      Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, Metric.mem_ball,
      dist_zero_right, Real.norm_eq_abs, haff1_apply, abs_mul, abs_inv, abs_of_pos hδpos]
    constructor
    · intro h; calc |s - t| = δ * (δ⁻¹ * |s - t|) := by field_simp [hδne]
        _ < δ * 2 := mul_lt_mul_of_pos_left h hδpos
        _ = 2 * δ := by ring
    · intro h; calc δ⁻¹ * |s - t| < δ⁻¹ * (2 * δ) := mul_lt_mul_of_pos_left h (inv_pos.mpr hδpos)
        _ = 2 := by field_simp [hδne]
  let α : OpenPartialHomeomorph (ℝ × X) (ℝ × E4) := ρ.prod ψ
  have hα_tgt : α.target = Metric.ball (0 : ℝ × E4) 2 := by
    ext ⟨u, y⟩
    simp only [α, OpenPartialHomeomorph.prod_target, hρ_tgt, hψtgt, Set.mem_prod,
      Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.fst_zero, Prod.snd_zero]
  have hα_to : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ α α.source := by
    have hρ_cd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ aff1 := by
      have : ContDiff ℝ ∞ (fun s : ℝ => δ⁻¹ * (s - t)) :=
        contDiff_const.mul (contDiff_id.sub contDiff_const)
      simpa [show (aff1 : ℝ → ℝ) = fun s => δ⁻¹ * (s - t) from funext haff1_apply] using this.contMDiff
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × X => α q |>.1) α.source :=
      (hρ_cd.comp contMDiff_fst).contMDiffOn
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun q : ℝ × X => α q |>.2) α.source :=
      hψto.comp contMDiff_snd.contMDiffOn (fun q hq => hq.2)
    exact h1.prodMk h2
  have hα_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ α.symm α.target := by
    have hρs_cd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ aff1.symm := by
      have : ContDiff ℝ ∞ (fun u : ℝ => t + δ * u) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      simpa [show (aff1.symm : ℝ → ℝ) = fun u => t + δ * u from funext haff1_symm] using this.contMDiff
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × E4 => α.symm z |>.1) α.target :=
      (hρs_cd.comp contMDiff_fst).contMDiffOn
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun z : ℝ × E4 => α.symm z |>.2) α.target :=
      hψsymm.comp contMDiff_snd.contMDiffOn (fun z hz => by
        have hz' : z ∈ ρ.target ×ˢ ψ.target := hz
        exact hψtgt ▸ hz'.2)
    exact h1.prodMk h2
  have htime : ∀ q ∈ α.source, q.1 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := by
    intro q hq
    have h1 : |q.1 - t| < 2 * δ := (hρ_src q.1).mp hq.1
    have hδ18 : δ ≤ 1 / 8 := min_le_right _ _
    have habs := abs_lt.mp h1
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let P : SmoothPatch O := ⟨α, l, hα_tgt, hα_to, hα_symm, htime⟩
  refine ⟨P, ?_, ?_⟩
  · have htρ : t ∈ ρ.source := (hρ_src t).mpr (by rw [sub_self, abs_zero]; linarith)
    refine ⟨⟨htρ, hxψ⟩, ?_⟩
    show α (t, x) ∈ Metric.ball (0 : ℝ × E4) 1
    have h0 : α (t, x) = (0, 0) := Prod.ext (by change aff1 t = 0; rw [haff1_apply, sub_self, mul_zero]) hψx
    rw [h0]; exact Metric.mem_ball_self zero_lt_one
  · rintro _ ⟨q, hq, rfl⟩
    apply hUsub
    refine ⟨hδ'sub ?_, hWU2 (hψW hq.2)⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |q.1 - t| < 2 * δ := (hρ_src q.1).mp hq.1
    have hδ3 : δ ≤ δ' / 3 := min_le_left _ _
    linarith

lemma exists_finite_smoothPatch_cover {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X)
    (Hext : ℝ × X → X) (hHext : Continuous Hext) :
    ∃ (p : ℕ) (P : Fin p → SmoothPatch O),
      (Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X)) ⊆ ⋃ j : Fin p, (P j).V ∧
      ∀ j : Fin p, Hext '' (P j).K ⊆ (P j).Oset := by
  let K0 : Set (ℝ × X) := Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X)
  have hK0 : IsCompact K0 := isCompact_Icc.prod isCompact_univ
  have hchoice : ∀ q : K0, ∃ P : SmoothPatch O, (q : ℝ × X) ∈ P.V ∧ Hext '' P.α.source ⊆ P.Oset :=
    fun q => exists_smoothPatch_at O Hext hHext q.1.1 q.2.1 q.1.2
  choose Pf hPfV hPfO using hchoice
  have hcov : K0 ⊆ ⋃ q : K0, (Pf q).V := fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hPfV ⟨q, hq⟩⟩
  rcases hK0.elim_finite_subcover (fun q : K0 => (Pf q).V) (fun q => (Pf q).isOpen_V) hcov with ⟨s, hs⟩
  let eqv := s.equivFin
  refine ⟨s.card, fun j => Pf (eqv.symm j).1, ?_, ?_⟩
  · intro q hq
    rcases Set.mem_iUnion₂.mp (hs hq) with ⟨r, hr, hqr⟩
    exact Set.mem_iUnion.mpr ⟨eqv ⟨r, hr⟩, by simpa [eqv.symm_apply_apply] using hqr⟩
  · intro j
    exact Set.Subset.trans (Set.image_mono (Pf (eqv.symm j).1).K_subset_source)
      (hPfO (eqv.symm j).1)

lemma smooth_approx_step {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] (O : OrientedBallAtlas X)
    (Hext : ℝ × X → X) {p : ℕ} (P : Fin p → SmoothPatch O) (k : Fin p)
    {W : Set (ℝ × X)} (hWopen : IsOpen W)
    (G : ℝ × X → X) (hG_cont : Continuous G)
    (hG_out : ∀ q : ℝ × X, q.1 ∉ Ioo (-1 / 2 : ℝ) (3 / 2) → G q = Hext q)
    (hG_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G W)
    (hG_in : ∀ r : Fin p, G '' (P r).K ⊆ (P r).Oset) :
    ∃ G' : ℝ × X → X,
      Continuous G' ∧
      (∀ q : ℝ × X, q.1 ∉ Ioo (-1 / 2 : ℝ) (3 / 2) → G' q = Hext q) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G' (W ∪ (P k).V) ∧
      (∀ r : Fin p, G' '' (P r).K ⊆ (P r).Oset) := by
  classical
  let α := (P k).α
  let ψ := O.φ (P k).l
  let K := (P k).K
  -- Step 1: Choose uniform tolerance ε > 0 preserving G'' (P r).K ⊆ (P r).Oset for all r.
  have hε_each : ∀ r : Fin p, ∃ εr : ℝ, 0 < εr ∧
      Metric.thickening εr ((fun q => ψ (G q)) '' ((P r).K ∩ K)) ⊆
        (ψ.target ∩ ψ.symm ⁻¹' (P r).Oset) ∩ Metric.ball (0 : E4) (3 / 2) := by
    intro r
    have hCr_cp : IsCompact ((P r).K ∩ K) := (P r).isCompact_K.inter (P k).isCompact_K
    have hψG_cont : ContinuousOn (fun q => ψ (G q)) ((P r).K ∩ K) :=
      ψ.continuousOn.comp hG_cont.continuousOn (fun q hq => (hG_in k ⟨q, hq.2, rfl⟩).1)
    have hSr_cp : IsCompact ((fun q => ψ (G q)) '' ((P r).K ∩ K)) :=
      hCr_cp.image_of_continuousOn hψG_cont
    have hTr_open : IsOpen ((ψ.target ∩ ψ.symm ⁻¹' (P r).Oset) ∩ Metric.ball (0 : E4) (3 / 2)) :=
      (ψ.isOpen_inter_preimage_symm (P r).isOpen_Oset).inter Metric.isOpen_ball
    have hSr_sub : (fun q => ψ (G q)) '' ((P r).K ∩ K) ⊆
        (ψ.target ∩ ψ.symm ⁻¹' (P r).Oset) ∩ Metric.ball (0 : E4) (3 / 2) := by
      rintro _ ⟨q, hq, rfl⟩
      have hGk : G q ∈ (P k).Oset := hG_in k ⟨q, hq.2, rfl⟩
      have hGr : G q ∈ (P r).Oset := hG_in r ⟨q, hq.1, rfl⟩
      refine ⟨⟨ψ.map_source hGk.1, ?_⟩, hGk.2⟩
      change ψ.symm (ψ (G q)) ∈ (P r).Oset
      rwa [ψ.left_inv hGk.1]
    exact hSr_cp.exists_thickening_subset_open hTr_open hSr_sub
  choose εf hεf_pos hεf_sub using hε_each
  let ε : ℝ := Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ εf
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff ⟨k, Finset.mem_univ k⟩).mpr (fun r _ => hεf_pos r)
  have hε_le : ∀ r : Fin p, ε ≤ εf r := fun r => Finset.inf'_le εf (Finset.mem_univ r)
  -- Step 2: Compactly supported continuous extension of ψ ∘ G ∘ α.symm on closedBall 0 (3/2).
  let bExt : ContDiffBump (0 : ℝ × E4) := ⟨3 / 2, 13 / 8, by norm_num, by norm_num⟩
  let fExt : ℝ × E4 → E4 := fun z =>
    if z ∈ Metric.ball (0 : ℝ × E4) (7 / 4) then bExt z • ψ (G (α.symm z)) else 0
  have hfExt_cont : Continuous fExt := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℝ × E4) (7 / 4)
    · have hsub : Metric.ball (0 : ℝ × E4) (7 / 4) ⊆ α.target := by
        rw [(P k).target_eq]; exact Metric.ball_subset_ball (by norm_num)
      have hαs_ca : ContinuousAt α.symm z :=
        α.continuousOn_symm.continuousAt (α.open_target.mem_nhds (hsub hz))
      have hGz_mem : G (α.symm z) ∈ ψ.source :=
        (hG_in k ⟨α.symm z, ⟨z, Metric.ball_subset_closedBall hz, rfl⟩, rfl⟩).1
      have hGα_ca : ContinuousAt (fun w => G (α.symm w)) z :=
        (hG_cont.continuousAt (x := α.symm z)).comp hαs_ca
      have hψG_ca : ContinuousAt (fun w => ψ (G (α.symm w))) z :=
        ContinuousAt.comp (g := ψ) (f := fun w => G (α.symm w))
          (ψ.continuousOn.continuousAt (ψ.open_source.mem_nhds hGz_mem)) hGα_ca
      have hmul_ca : ContinuousAt (fun w => bExt w • ψ (G (α.symm w))) z :=
        bExt.continuous.continuousAt.smul hψG_ca
      exact hmul_ca.congr (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
        (fun w hw => by
          change bExt w • ψ (G (α.symm w)) = fExt w
          simp only [fExt, if_pos hw]))
    · have hgt : 13 / 8 < ‖z‖ := by
        have : 7 / 4 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        linarith
      have hopen : IsOpen {w : ℝ × E4 | (13 / 8 : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hev : fExt =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.mem_of_superset (hopen.mem_nhds hgt) (fun w hw => by
          have hb0 : bExt w = 0 := bExt.zero_of_le_dist (by
            change (13 / 8 : ℝ) ≤ dist w 0; rw [dist_zero_right]; exact le_of_lt hw)
          show fExt w = 0
          simp only [fExt]
          split_ifs
          · rw [hb0, zero_smul]
          · rfl)
      exact continuousAt_const.congr_of_eventuallyEq hev
  have hfExt_cp : HasCompactSupport fExt := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × E4) (13 / 8)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hb0 : bExt z = 0 := bExt.zero_of_le_dist (by
      change (13 / 8 : ℝ) ≤ dist z 0; rw [dist_zero_right]; exact hgt.le)
    apply hz
    show fExt z = 0
    simp only [fExt]
    split_ifs
    · rw [hb0, zero_smul]
    · rfl
  have hfExt_uc : UniformContinuous fExt := hfExt_cp.uniformContinuous_of_continuous hfExt_cont
  rcases hfExt_uc.exists_contDiff_dist_le hε_pos with ⟨u, hu_cd, hu_dist⟩
  -- Step 3: Blend ψ ∘ G and u using smooth cutoff bCut supported in closedBall 0 (3/2).
  let bCut : ContDiffBump (0 : ℝ × E4) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let U' : Set (ℝ × X) := α.source ∩ α ⁻¹' Metric.ball (0 : ℝ × E4) (7 / 4)
  have hU'_open : IsOpen U' := α.isOpen_inter_preimage Metric.isOpen_ball
  have hU'_sub_K : U' ⊆ K := fun q hq =>
    ⟨α q, Metric.ball_subset_closedBall hq.2, α.left_inv hq.1⟩
  let wBlend : ℝ × X → E4 := fun q =>
    (1 - bCut (α q)) • ψ (G q) + bCut (α q) • u (α q)
  let G' : ℝ × X → X := fun q => if q ∈ U' then ψ.symm (wBlend q) else G q
  have hwBlend_dist : ∀ q ∈ U', dist (wBlend q) (ψ (G q)) < ε := by
    intro q hq
    by_cases hle : ‖α q‖ ≤ 3 / 2
    · have hf_eq : fExt (α q) = ψ (G q) := by
        have hmem : α q ∈ Metric.ball (0 : ℝ × E4) (7 / 4) := hq.2
        have hb1 : bExt (α q) = 1 := bExt.one_of_mem_closedBall (by
          simpa [Metric.mem_closedBall, dist_zero_right] using hle)
        simp only [fExt, hmem, ↓reduceIte, hb1, one_smul, α.left_inv hq.1]
      have hdist_u : dist (u (α q)) (ψ (G q)) < ε := hf_eq ▸ hu_dist (α q)
      have hdiff : wBlend q - ψ (G q) = bCut (α q) • (u (α q) - ψ (G q)) := by
        simp only [wBlend, sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (bCut.nonneg)]
      have hle1 : bCut (α q) ≤ 1 := bCut.le_one
      have hnn : 0 ≤ ‖u (α q) - ψ (G q)‖ := norm_nonneg _
      have hlt : ‖u (α q) - ψ (G q)‖ < ε := by simpa [dist_eq_norm] using hdist_u
      calc bCut (α q) * ‖u (α q) - ψ (G q)‖ ≤ 1 * ‖u (α q) - ψ (G q)‖ :=
            mul_le_mul_of_nonneg_right hle1 hnn
        _ = ‖u (α q) - ψ (G q)‖ := one_mul _
        _ < ε := hlt
    · push Not at hle
      have hb0 : bCut (α q) = 0 := bCut.zero_of_le_dist (by
        change (3 / 2 : ℝ) ≤ dist (α q) 0; rw [dist_zero_right]; exact hle.le)
      have hw_eq : wBlend q = ψ (G q) := by simp [wBlend, hb0]
      rw [hw_eq, dist_self]; exact hε_pos
  have hwBlend_mem_tgt : ∀ q ∈ U', wBlend q ∈ ψ.target := by
    intro q hq
    have hqK : q ∈ K := hU'_sub_K hq
    have hmem_th : wBlend q ∈ Metric.thickening (εf k) ((fun p => ψ (G p)) '' (K ∩ K)) := by
      rw [Metric.mem_thickening_iff]
      exact ⟨ψ (G q), ⟨q, ⟨hqK, hqK⟩, rfl⟩, lt_of_lt_of_le (hwBlend_dist q hq) (hε_le k)⟩
    exact (hεf_sub k hmem_th).1.1
  let Kcut : Set (ℝ × X) := α.symm '' Metric.closedBall (0 : ℝ × E4) (3 / 2)
  have hKcut_cl : IsClosed Kcut := by
    have hsub : Metric.closedBall (0 : ℝ × E4) (3 / 2) ⊆ α.target := by
      rw [(P k).target_eq]; exact Metric.closedBall_subset_ball (by norm_num)
    exact ((isCompact_closedBall (0 : ℝ × E4) (3 / 2)).image_of_continuousOn
      (α.continuousOn_symm.mono hsub)).isClosed
  have hG'_eq_G_outside : ∀ q : ℝ × X, q ∉ Kcut → G' q = G q := by
    intro q hq
    by_cases hU : q ∈ U'
    · have hgt : 3 / 2 < ‖α q‖ := by
        by_contra hle; push Not at hle
        exact hq ⟨α q, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, α.left_inv hU.1⟩
      have hb0 : bCut (α q) = 0 := bCut.zero_of_le_dist (by
        change (3 / 2 : ℝ) ≤ dist (α q) 0; rw [dist_zero_right]; exact hgt.le)
      have hw_eq : wBlend q = ψ (G q) := by simp [wBlend, hb0]
      have hGq_src : G q ∈ ψ.source := (hG_in k ⟨q, hU'_sub_K hU, rfl⟩).1
      simp only [G', hU, ↓reduceIte, hw_eq, ψ.left_inv hGq_src]
    · simp only [G', hU, ↓reduceIte]
  refine ⟨G', ?_, ?_, ?_, ?_⟩
  · -- Continuity of G'
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hU : q ∈ U'
    · have hα_ca : ContinuousAt α q := α.continuousOn.continuousAt (α.open_source.mem_nhds hU.1)
      have hGq_src : G q ∈ ψ.source := (hG_in k ⟨q, hU'_sub_K hU, rfl⟩).1
      have hψG_ca : ContinuousAt (fun p => ψ (G p)) q :=
        (ψ.continuousOn.continuousAt (ψ.open_source.mem_nhds hGq_src)).comp hG_cont.continuousAt
      have hb_ca : ContinuousAt (fun p => bCut (α p)) q := bCut.continuous.continuousAt.comp hα_ca
      have hu_ca : ContinuousAt (fun p => u (α p)) q := hu_cd.continuous.continuousAt.comp hα_ca
      have hw_ca : ContinuousAt wBlend q :=
        ((continuousAt_const.sub hb_ca).smul hψG_ca).add (hb_ca.smul hu_ca)
      have hψs_ca : ContinuousAt (fun p => ψ.symm (wBlend p)) q :=
        (ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds (hwBlend_mem_tgt q hU))).comp hw_ca
      exact hψs_ca.congr (Filter.mem_of_superset (hU'_open.mem_nhds hU)
        (fun p hp => by
          change ψ.symm (wBlend p) = G' p
          simp only [G', if_pos hp]))
    · have hnotK : q ∉ Kcut := by
        rintro ⟨z, hz, rfl⟩
        apply hU
        have hz2 : z ∈ α.target := by
          rw [(P k).target_eq]; exact Metric.closedBall_subset_ball (by norm_num) hz
        refine ⟨α.map_target hz2, ?_⟩
        rw [Set.mem_preimage, α.right_inv hz2]
        exact Metric.closedBall_subset_ball (by norm_num) hz
      exact hG_cont.continuousAt.congr (Filter.mem_of_superset (hKcut_cl.isOpen_compl.mem_nhds hnotK)
        (fun p hp => (hG'_eq_G_outside p hp).symm))
  · -- Agreement outside Ioo (-1/2) (3/2)
    intro q hq
    have hnotK : q ∉ Kcut := by
      rintro ⟨z, hz, rfl⟩
      have hz2 : z ∈ α.target := by
        rw [(P k).target_eq]; exact Metric.closedBall_subset_ball (by norm_num) hz
      exact hq ((P k).time_sub (α.symm z) (α.map_target hz2))
    rw [hG'_eq_G_outside q hnotK, hG_out q hq]
  · -- Smoothness on W ∪ (P k).V
    intro q hq
    have hW_or_V : q ∈ W ∨ q ∈ (P k).V := hq
    rcases hW_or_V with hqW | hqV
    · by_cases hU : q ∈ U'
      · -- q ∈ W ∩ U': blend in chart coordinates ℝ × E4
        have hα_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ α q :=
          (P k).smooth_to.contMDiffAt (α.open_source.mem_nhds hU.1)
        have hαs_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ α.symm (α q) :=
          (P k).smooth_symm.contMDiffAt (α.open_target.mem_nhds (α.map_source hU.1))
        have hG_sm_q : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G q :=
          hG_sm.contMDiffAt (hWopen.mem_nhds hqW)
        have hGq_src : G q ∈ ψ.source := (hG_in k ⟨q, hU'_sub_K hU, rfl⟩).1
        have hψ_sm : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ (G q) :=
          (O.smooth_to (P k).l).contMDiffAt (ψ.open_source.mem_nhds hGq_src)
        have hψGα_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun z => ψ (G (α.symm z))) (α q) := by
          have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun z => G (α.symm z)) (α q) := by
            have hG' : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G (α.symm (α q)) := by
              simpa [α.left_inv hU.1] using hG_sm_q
            exact hG'.comp (α q) hαs_sm
          have hψ' : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ (G (α.symm (α q))) := by
            simpa [α.left_inv hU.1] using hψ_sm
          exact hψ'.comp (α q) h1
        have hψGα_cd : ContDiffAt ℝ ∞ (fun z => ψ (G (α.symm z))) (α q) :=
          contMDiffAt_prod_to_contDiffAt_E4 hψGα_sm
        have hloc_cd : ContDiffAt ℝ ∞
            (fun z => (1 - bCut z) • ψ (G (α.symm z)) + bCut z • u z) (α q) :=
          ((contDiffAt_const.sub bCut.contDiff.contDiffAt).smul hψGα_cd).add
            (bCut.contDiff.contDiffAt.smul hu_cd.contDiffAt)
        have hloc_md : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞
            (fun z => (1 - bCut z) • ψ (G (α.symm z)) + bCut z • u z) (α q) :=
          contDiffAt_E4_to_contMDiffAt_prod hloc_cd
        have hw_md : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ wBlend q := by
          have hcomp := hloc_md.comp q hα_sm
          refine hcomp.congr_of_eventuallyEq ?_
          filter_upwards [α.open_source.mem_nhds hU.1] with p hp
          simp only [Function.comp_apply, wBlend, α.left_inv hp]
        have hψs_md : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ.symm (wBlend q) :=
          (O.smooth_symm (P k).l).contMDiffAt
            ((O.target_eq (P k).l ▸ ψ.open_target).mem_nhds (O.target_eq (P k).l ▸ hwBlend_mem_tgt q hU))
        have hG'_md : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G' q :=
          (hψs_md.comp q hw_md).congr_of_eventuallyEq
            (Filter.mem_of_superset (hU'_open.mem_nhds hU)
              (fun p hp => by
                change G' p = ψ.symm (wBlend p)
                simp only [G', if_pos hp]))
        exact hG'_md.contMDiffWithinAt
      · -- q ∈ W \ U': G' = G near q
        have hnotK : q ∉ Kcut := by
          rintro ⟨z, hz, rfl⟩
          apply hU
          have hz2 : z ∈ α.target := by
            rw [(P k).target_eq]; exact Metric.closedBall_subset_ball (by norm_num) hz
          refine ⟨α.map_target hz2, ?_⟩
          rw [Set.mem_preimage, α.right_inv hz2]
          exact Metric.closedBall_subset_ball (by norm_num) hz
        have hG_sm_q : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G q :=
          hG_sm.contMDiffAt (hWopen.mem_nhds hqW)
        exact (hG_sm_q.congr_of_eventuallyEq
          (Filter.mem_of_superset (hKcut_cl.isOpen_compl.mem_nhds hnotK)
            (fun p hp => hG'_eq_G_outside p hp))).contMDiffWithinAt
    · -- q ∈ (P k).V: bCut = 1 on V, so G' = ψ.symm ∘ u ∘ α near q
      have hU : q ∈ U' := ⟨hqV.1, Metric.ball_subset_ball (by norm_num) hqV.2⟩
      have hα_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ α q :=
        (P k).smooth_to.contMDiffAt (α.open_source.mem_nhds hqV.1)
      have hu_md : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ u (α q) :=
        contDiffAt_E4_to_contMDiffAt_prod hu_cd.contDiffAt
      have hb1_q : bCut (α q) = 1 := bCut.one_of_mem_closedBall (Metric.ball_subset_closedBall hqV.2)
      have hwq_eq : wBlend q = u (α q) := by simp [wBlend, hb1_q]
      have hψs_md : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ.symm (u (α q)) := by
        have hmem : u (α q) ∈ ψ.target := hwq_eq ▸ hwBlend_mem_tgt q hU
        exact (O.smooth_symm (P k).l).contMDiffAt
          ((O.target_eq (P k).l ▸ ψ.open_target).mem_nhds (O.target_eq (P k).l ▸ hmem))
      have hG'_md : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G' q := by
        refine (hψs_md.comp q (hu_md.comp q hα_sm)).congr_of_eventuallyEq ?_
        filter_upwards [(P k).isOpen_V.mem_nhds hqV] with p hp
        have hpU : p ∈ U' := ⟨hp.1, Metric.ball_subset_ball (by norm_num) hp.2⟩
        have hb1_p : bCut (α p) = 1 := bCut.one_of_mem_closedBall (Metric.ball_subset_closedBall hp.2)
        simp only [G', hpU, ↓reduceIte, wBlend, hb1_p, sub_self, zero_smul, one_smul, zero_add,
          Function.comp_apply]
      exact hG'_md.contMDiffWithinAt
  · -- Invariant 4: G' '' (P r).K ⊆ (P r).Oset for all r
    intro r
    rintro _ ⟨q, hqr, rfl⟩
    by_cases hU : q ∈ U'
    · have hqK : q ∈ K := hU'_sub_K hU
      have hmem_th : wBlend q ∈ Metric.thickening (εf r) ((fun p => ψ (G p)) '' ((P r).K ∩ K)) := by
        rw [Metric.mem_thickening_iff]
        exact ⟨ψ (G q), ⟨q, ⟨hqr, hqK⟩, rfl⟩, lt_of_lt_of_le (hwBlend_dist q hU) (hε_le r)⟩
      have hmem_O : ψ.symm (wBlend q) ∈ (P r).Oset := (hεf_sub r hmem_th).1.2
      simpa [G', hU] using hmem_O
    · simpa [G', hU] using hG_in r ⟨q, hqr, rfl⟩

lemma exists_smooth_contracting_homotopy {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X]
    (O : OrientedBallAtlas X) :
    ∃ (x₀ : X) (G : ℝ × X → X),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G ∧
      (∀ x : X, G (-1, x) = x₀) ∧
      (∀ x : X, G (2, x) = x) := by
  let e : X ≃ₕ Unit := (ContractibleSpace.hequiv_unit X).some
  let x₀ : X := e.invFun ()
  let H : ContinuousMap.Homotopy (e.invFun.comp e.toFun) (ContinuousMap.id X) := e.left_inv.some
  let Hext : ℝ × X → X := fun q => H (clampUnit q.1, q.2)
  have hHext_cont : Continuous Hext :=
    H.continuous.comp ((continuous_clampUnit.comp continuous_fst).prodMk continuous_snd)
  have hHext_neg : ∀ q : ℝ × X, q.1 ≤ 0 → Hext q = x₀ := by
    intro q hq
    change H (clampUnit q.1, q.2) = e.invFun ()
    rw [clampUnit_of_le_zero hq]
    simp
  have hHext_pos : ∀ q : ℝ × X, 1 ≤ q.1 → Hext q = q.2 := by
    intro q hq
    change H (clampUnit q.1, q.2) = q.2
    rw [clampUnit_of_one_le hq]
    simp
  rcases exists_finite_smoothPatch_cover O Hext hHext_cont with ⟨p, P, hcov, hK_in⟩
  let W0 : Set (ℝ × X) := (Iio (0 : ℝ) ∪ Ioi (1 : ℝ)) ×ˢ Set.univ
  have hW0_open : IsOpen W0 := (isOpen_Iio.union isOpen_Ioi).prod isOpen_univ
  have hHext_sm0 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ Hext W0 := by
    intro q hq
    rcases hq.1 with hlt | hgt
    · have hopen : IsOpen (Iio (0 : ℝ) ×ˢ (Set.univ : Set X)) := isOpen_Iio.prod isOpen_univ
      have hev : Hext =ᶠ[𝓝 q] fun _ => x₀ :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨hlt, Set.mem_univ _⟩)
          (fun r hr => hHext_neg r (le_of_lt hr.1))
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hopen : IsOpen (Ioi (1 : ℝ) ×ˢ (Set.univ : Set X)) := isOpen_Ioi.prod isOpen_univ
      have hev : Hext =ᶠ[𝓝 q] Prod.snd :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨hgt, Set.mem_univ _⟩)
          (fun r hr => hHext_pos r (le_of_lt hr.1))
      exact (contMDiffAt_snd.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hind : ∀ n : ℕ, n ≤ p →
      ∃ G : ℝ × X → X,
        Continuous G ∧
        (∀ q : ℝ × X, q.1 ∉ Ioo (-1 / 2 : ℝ) (3 / 2) → G q = Hext q) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G
          (W0 ∪ ⋃ j : Fin p, if j.1 < n then (P j).V else ∅) ∧
        (∀ r : Fin p, G '' (P r).K ⊆ (P r).Oset) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨Hext, hHext_cont, fun _ _ => rfl, ?_, hK_in⟩
      simpa using hHext_sm0
    | succ n ih =>
      intro hnp
      rcases ih (Nat.le_of_succ_le hnp) with ⟨G, hGc, hGo, hGs, hGi⟩
      let Wn : Set (ℝ × X) := W0 ∪ ⋃ j : Fin p, if j.1 < n then (P j).V else ∅
      have hWn_open : IsOpen Wn :=
        hW0_open.union (isOpen_iUnion (fun j => by split_ifs; exact (P j).isOpen_V; exact isOpen_empty))
      let kn : Fin p := ⟨n, hnp⟩
      rcases smooth_approx_step O Hext P kn hWn_open G hGc hGo hGs hGi with
        ⟨G', hG'c, hG'o, hG's, hG'i⟩
      refine ⟨G', hG'c, hG'o, ?_, hG'i⟩
      have hW_eq : Wn ∪ (P kn).V = W0 ∪ ⋃ j : Fin p, if j.1 < n + 1 then (P j).V else ∅ := by
        ext q
        simp only [Wn, Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro ((hq | ⟨j, hj⟩) | hqk)
          · exact Or.inl hq
          · split_ifs at hj with hjn
            · exact Or.inr ⟨j, by rw [if_pos (Nat.lt_succ_of_lt hjn)]; exact hj⟩
            · exact False.elim hj
          · exact Or.inr ⟨kn, by rw [if_pos (Nat.lt_succ_self n)]; exact hqk⟩
        · rintro (hq | ⟨j, hj⟩)
          · exact Or.inl (Or.inl hq)
          · split_ifs at hj with hjs
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hjs with hlt | heq
              · exact Or.inl (Or.inr ⟨j, by rw [if_pos hlt]; exact hj⟩)
              · have hj_eq : j = kn := Fin.ext heq
                exact Or.inr (hj_eq ▸ hj)
            · exact False.elim hj
      exact hW_eq ▸ hG's
  rcases hind p le_rfl with ⟨G, _, hGo, hGs, _⟩
  have hUniv : (W0 ∪ ⋃ j : Fin p, if j.1 < p then (P j).V else ∅) = Set.univ := by
    ext q
    simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_iUnion]
    by_cases h0 : q.1 < 0
    · exact Or.inl ⟨Or.inl h0, Set.mem_univ _⟩
    · by_cases h1 : 1 < q.1
      · exact Or.inl ⟨Or.inr h1, Set.mem_univ _⟩
      · have hqI : q ∈ Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set X) :=
          ⟨⟨le_of_not_gt h0, le_of_not_gt h1⟩, Set.mem_univ _⟩
        rcases Set.mem_iUnion.mp (hcov hqI) with ⟨j, hj⟩
        exact Or.inr ⟨j, by rw [if_pos j.isLt]; exact hj⟩
  have hG_glob : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ G := by
    rw [← contMDiffOn_univ, ← hUniv]
    exact hGs
  refine ⟨x₀, G, hG_glob, ?_, ?_⟩
  · intro x
    have hnot : (-1 : ℝ) ∉ Ioo (-1 / 2 : ℝ) (3 / 2) := by intro h; linarith [h.1]
    rw [hGo (-1, x) hnot, hHext_neg (-1, x) (by norm_num)]
  · intro x
    have hnot : (2 : ℝ) ∉ Ioo (-1 / 2 : ℝ) (3 / 2) := by intro h; linarith [h.2]
    rw [hGo (2, x) hnot, hHext_pos (2, x) (by norm_num)]

theorem no_compact_contractible_smooth_four_manifold
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X] : False := by
  rcases exists_oriented_ballAtlas (X := X) with ⟨O⟩
  rcases exists_smooth_contracting_homotopy O with ⟨x₀, G, hG, hGneg, hGpos⟩
  have hinv := degInt_homotopy_invariant O G hG
  have h1 : (fun x => G (-1, x)) = fun _ => x₀ := funext hGneg
  have h2 : (fun x => G (2, x)) = id := funext hGpos
  rw [h1, h2, degInt_const O x₀] at hinv
  have hpos : 0 < degInt O id := degInt_id_pos O
  linarith

end SmoothHomotopyApprox

end PoincareNoCompactContractibleH1

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro X _ _ _ _ _ _ hComp _
  exact False.elim (PoincareNoCompactContractibleH1.no_compact_contractible_smooth_four_manifold X)
