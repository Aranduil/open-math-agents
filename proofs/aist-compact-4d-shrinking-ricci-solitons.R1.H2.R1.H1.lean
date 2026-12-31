import OMAReductions.R_aist_compact_4d_shrinking_ricci_solitons_R1_H2_R1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact

/-
Proof of `aist-compact-4d-shrinking-ricci-solitons.R1.H2.R1.H1`:
Every non-trivial compact connected four-dimensional gradient shrinking Ricci soliton
has strictly positive scalar curvature everywhere.

Author: Xavier Butler (with AI research assistance).
-/

namespace RicciSolitonScalarPosH1

open Bundle Matrix Filter Topology
open scoped Bundle ContDiff Manifold
open OMA.S_aist_compact_4d_shrinking_ricci_solitons

section Model4Calculus

private lemma basisVec_ofLp (i j : Fin 4) :
    (basisVec i).ofLp j = if j = i then (1 : ℝ) else 0 := by
  simp [basisVec]

private lemma eq_sum_basisVec (v : Model4) :
    v = ∑ i : Fin 4, v.ofLp i • basisVec i := by
  ext j
  simp [basisVec_ofLp]

private lemma linear_combo_basisVec_ofLp (c : Fin 4 → ℝ) (j : Fin 4) :
    (∑ i : Fin 4, c i • basisVec i).ofLp j = c j := by
  simp [basisVec_ofLp]

private lemma linear_combo_basisVec_ne_zero {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    (∑ i : Fin 4, c i • basisVec i) ≠ 0 := by
  intro h
  apply hc
  ext j
  have hj := congr_arg (fun v : Model4 => v.ofLp j) h
  simpa [linear_combo_basisVec_ofLp] using hj

private lemma sum_one_mul (c : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * c j = c i := by
  simp [Matrix.one_apply]

private lemma sum_one_mul' (c : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * c i = c j := by
  simp [Matrix.one_apply]

private lemma sum_mul_one (c : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i : Fin 4, c i * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = c j := by
  simp [Matrix.one_apply]

private lemma sum_mul_one' (c : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j : Fin 4, c j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = c i := by
  simp [Matrix.one_apply]

private lemma fderiv_apply_eq_sum_partialDeriv (φ : Model4 → ℝ) (y v : Model4) :
    fderiv ℝ φ y v = ∑ i : Fin 4, v.ofLp i * partialDeriv φ i y := by
  conv_lhs => rw [eq_sum_basisVec v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rfl

private lemma partialDeriv_const (c : ℝ) (i : Fin 4) (y : Model4) :
    partialDeriv (fun _ : Model4 => c) i y = 0 := by
  simp [partialDeriv]

private lemma partialDeriv_congr {φ ψ : Model4 → ℝ} {y : Model4}
    (h : φ =ᶠ[𝓝 y] ψ) (i : Fin 4) :
    partialDeriv φ i y = partialDeriv ψ i y := by
  unfold partialDeriv
  rw [h.fderiv_eq]

private lemma partialDeriv_add {φ ψ : Model4 → ℝ} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (i : Fin 4) :
    partialDeriv (fun z => φ z + ψ z) i y = partialDeriv φ i y + partialDeriv ψ i y := by
  unfold partialDeriv
  rw [show (fun z => φ z + ψ z) = φ + ψ from rfl, fderiv_add hφ hψ]
  rfl

private lemma partialDeriv_sub {φ ψ : Model4 → ℝ} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (i : Fin 4) :
    partialDeriv (fun z => φ z - ψ z) i y = partialDeriv φ i y - partialDeriv ψ i y := by
  unfold partialDeriv
  rw [show (fun z => φ z - ψ z) = φ - ψ from rfl, fderiv_sub hφ hψ]
  rfl

private lemma partialDeriv_neg {φ : Model4 → ℝ} {y : Model4} (i : Fin 4) :
    partialDeriv (fun z => -φ z) i y = -partialDeriv φ i y := by
  unfold partialDeriv
  rw [show (fun z => -φ z) = -φ from rfl, fderiv_neg]
  rfl

private lemma partialDeriv_const_mul {φ : Model4 → ℝ} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (c : ℝ) (i : Fin 4) :
    partialDeriv (fun z => c * φ z) i y = c * partialDeriv φ i y := by
  unfold partialDeriv
  rw [fderiv_const_mul hφ]
  rfl

private lemma partialDeriv_mul {φ ψ : Model4 → ℝ} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (i : Fin 4) :
    partialDeriv (fun z => φ z * ψ z) i y =
      partialDeriv φ i y * ψ y + φ y * partialDeriv ψ i y := by
  unfold partialDeriv
  rw [show (fun z => φ z * ψ z) = φ * ψ from rfl, fderiv_mul hφ hψ]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_mul3 {f g h : Model4 → ℝ} {y : Model4}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (hh : DifferentiableAt ℝ h y)
    (i : Fin 4) :
    partialDeriv (fun z => f z * g z * h z) i y =
      partialDeriv f i y * g y * h y + f y * partialDeriv g i y * h y +
      f y * g y * partialDeriv h i y := by
  rw [partialDeriv_mul (hf.fun_mul hg) hh i, partialDeriv_mul hf hg i]
  ring

private lemma partialDeriv_sum {ι : Type*} (s : Finset ι) (F : ι → Model4 → ℝ) {y : Model4}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) y) (i : Fin 4) :
    partialDeriv (fun z => ∑ a ∈ s, F a z) i y = ∑ a ∈ s, partialDeriv (F a) i y := by
  unfold partialDeriv
  rw [fderiv_fun_sum hF, _root_.sum_apply]

private lemma partialDeriv_ofLp_comp {φ : Model4 → Model4} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (a i : Fin 4) :
    partialDeriv (fun z => (φ z).ofLp a) i y = (fderiv ℝ φ y (basisVec i)).ofLp a := by
  let pa : Model4 →L[ℝ] ℝ := EuclideanSpace.proj a
  have hcomp : HasFDerivAt (fun z => pa (φ z)) (pa.comp (fderiv ℝ φ y)) y :=
    pa.hasFDerivAt.comp y hφ.hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ (fun z => pa (φ z)) y (basisVec i) = pa (fderiv ℝ φ y (basisVec i))
  rw [hcomp.fderiv]
  rfl

private lemma partialDeriv_comp {h : Model4 → ℝ} {φ : Model4 → Model4} {y : Model4}
    (hh : DifferentiableAt ℝ h (φ y)) (hφ : DifferentiableAt ℝ φ y) (i : Fin 4) :
    partialDeriv (fun z => h (φ z)) i y =
      ∑ a : Fin 4, partialDeriv (fun z => (φ z).ofLp a) i y * partialDeriv h a (φ y) := by
  have hcomp : fderiv ℝ (h ∘ φ) y = (fderiv ℝ h (φ y)).comp (fderiv ℝ φ y) :=
    fderiv_comp y hh hφ
  have hlhs : partialDeriv (fun z => h (φ z)) i y =
      fderiv ℝ h (φ y) (fderiv ℝ φ y (basisVec i)) := by
    unfold partialDeriv
    change fderiv ℝ (h ∘ φ) y (basisVec i) = _
    rw [hcomp]
    rfl
  rw [hlhs, fderiv_apply_eq_sum_partialDeriv]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv_ofLp_comp hφ a i]

private lemma partialDeriv_contDiffAt {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y) (i : Fin 4) :
    ContDiffAt ℝ ∞ (partialDeriv φ i) y := by
  let Li : (Model4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := hφ.fderiv_right (m := ∞) (by simp)
  exact Li.contDiff.contDiffAt.comp y hf

private lemma partialDeriv_partialDeriv_eq_snd_fderiv {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ 2 φ y) (j k : Fin 4) :
    partialDeriv (partialDeriv φ k) j y =
      fderiv ℝ (fderiv ℝ φ) y (basisVec j) (basisVec k) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let Lk : (Model4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec k)
  have hcomp : HasFDerivAt (fun z => partialDeriv φ k z)
      (Lk.comp (fderiv ℝ (fderiv ℝ φ) y)) y := by
    change HasFDerivAt (Lk ∘ fderiv ℝ φ) (Lk.comp (fderiv ℝ (fderiv ℝ φ) y)) y
    exact Lk.hasFDerivAt.comp y hdf.hasFDerivAt
  change fderiv ℝ (fun z => partialDeriv φ k z) y (basisVec j) = _
  rw [hcomp.fderiv]
  rfl

private lemma partialDeriv_comm {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ 2 φ y) (j k : Fin 4) :
    partialDeriv (partialDeriv φ k) j y = partialDeriv (partialDeriv φ j) k y := by
  rw [partialDeriv_partialDeriv_eq_snd_fderiv hφ j k,
      partialDeriv_partialDeriv_eq_snd_fderiv hφ k j]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq (basisVec j) (basisVec k)

private lemma contDiffAt_infty_to_two {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ 2 φ y :=
  hφ.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)

private lemma contDiffAt_infty_diff {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y) : DifferentiableAt ℝ φ y :=
  hφ.differentiableAt (by simp)

private lemma contDiffAt_finset_prod {ι : Type*} (s : Finset ι) {F : ι → Model4 → ℝ}
    {y : Model4} (hF : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) y) :
    ContDiffAt ℝ ∞ (fun z => ∏ i ∈ s, F i z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
  | insert a t ha ih =>
    have heq : (fun z => ∏ i ∈ insert a t, F i z) =
        fun z => F a z * ∏ i ∈ t, F i z := by
      ext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_det {A : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y) :
    ContDiffAt ℝ ∞ (fun z => (A z).det) y := by
  have hdet : (fun z => (A z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, A z (σ i) i := by
    ext z
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
  exact contDiffAt_finset_prod Finset.univ fun i _ => hA (σ i) i

private lemma contDiffAt_adjugate {A : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => (A z).adjugate i j) y := by
  have hadj : (fun z => (A z).adjugate i j) =
      fun z => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin 4, (Matrix.updateRow (A z) j (Pi.single i (1 : ℝ))) (σ k) k := by
    ext z
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hadj]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
  refine contDiffAt_finset_prod Finset.univ fun k _ => ?_
  by_cases hk : σ k = j
  · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
    exact hA (σ k) k

private lemma contDiffAt_matrix_inv {A : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y)
    (hdet : (A y).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => (A z)⁻¹ i j) y := by
  have hinv : (fun z => (A z)⁻¹ i j) =
      fun z => (A z).det⁻¹ * (A z).adjugate i j := by
    ext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv]
  exact ((contDiffAt_det hA).inv hdet).mul (contDiffAt_adjugate hA i j)

private lemma partialDeriv_matrix_inv {A : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) y)
    (hdet : (A y).det ≠ 0) (d a b : Fin 4) :
    partialDeriv (fun z => (A z)⁻¹ a b) d y =
      -∑ r : Fin 4, ∑ s : Fin 4,
        (A y)⁻¹ a r * partialDeriv (fun z => A z r s) d y * (A y)⁻¹ s b := by
  have hdet_ev : ∀ᶠ z in 𝓝 y, (A z).det ≠ 0 :=
    ((contDiffAt_det hA).continuousAt).eventually_ne hdet
  have hprod_const : ∀ r : Fin 4,
      (fun z => ∑ s : Fin 4, (A z)⁻¹ a s * A z s r) =ᶠ[𝓝 y]
        fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) a r := by
    intro r
    filter_upwards [hdet_ev] with z hz
    have hmul : (A z)⁻¹ * A z = 1 := Matrix.nonsing_inv_mul (A z) (isUnit_iff_ne_zero.mpr hz)
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul a) r
  have hrow : ∀ r : Fin 4,
      ∑ s : Fin 4, (partialDeriv (fun z => (A z)⁻¹ a s) d y * A y s r +
        (A y)⁻¹ a s * partialDeriv (fun z => A z s r) d y) = 0 := by
    intro r
    have h0 := partialDeriv_congr (hprod_const r) d
    rw [partialDeriv_const] at h0
    have hps := partialDeriv_sum Finset.univ (fun s z => (A z)⁻¹ a s * A z s r)
      (fun s _ => (contDiffAt_infty_diff (contDiffAt_matrix_inv hA hdet a s)).mul
        (contDiffAt_infty_diff (hA s r))) d
    rw [hps] at h0
    have h1 : ∀ s : Fin 4,
        partialDeriv (fun z => (A z)⁻¹ a s * A z s r) d y =
          partialDeriv (fun z => (A z)⁻¹ a s) d y * A y s r +
            (A y)⁻¹ a s * partialDeriv (fun z => A z s r) d y := fun s =>
      partialDeriv_mul (contDiffAt_infty_diff (contDiffAt_matrix_inv hA hdet a s))
        (contDiffAt_infty_diff (hA s r)) d
    simpa [h1] using h0
  have hmulR : A y * (A y)⁻¹ = 1 := Matrix.mul_nonsing_inv (A y) (isUnit_iff_ne_zero.mpr hdet)
  have hcomb :
      ∑ r : Fin 4, (∑ s : Fin 4, (partialDeriv (fun z => (A z)⁻¹ a s) d y * A y s r +
        (A y)⁻¹ a s * partialDeriv (fun z => A z s r) d y)) * (A y)⁻¹ r b = 0 := by
    simp [hrow]
  have hsplit :
      ∑ r : Fin 4, (∑ s : Fin 4, (partialDeriv (fun z => (A z)⁻¹ a s) d y * A y s r +
        (A y)⁻¹ a s * partialDeriv (fun z => A z s r) d y)) * (A y)⁻¹ r b =
      partialDeriv (fun z => (A z)⁻¹ a b) d y +
        ∑ r : Fin 4, ∑ s : Fin 4,
          (A y)⁻¹ a r * partialDeriv (fun z => A z r s) d y * (A y)⁻¹ s b := by
    simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      have hterm : ∀ s : Fin 4,
          ∑ r : Fin 4, partialDeriv (fun z => (A z)⁻¹ a s) d y * A y s r * (A y)⁻¹ r b =
            partialDeriv (fun z => (A z)⁻¹ a s) d y * (1 : Matrix (Fin 4) (Fin 4) ℝ) s b := by
        intro s
        calc ∑ r : Fin 4, partialDeriv (fun z => (A z)⁻¹ a s) d y * A y s r * (A y)⁻¹ r b
            = partialDeriv (fun z => (A z)⁻¹ a s) d y *
                ∑ r : Fin 4, A y s r * (A y)⁻¹ r b := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => by ring
          _ = partialDeriv (fun z => (A z)⁻¹ a s) d y * (A y * (A y)⁻¹) s b := by
                rw [Matrix.mul_apply]
          _ = partialDeriv (fun z => (A z)⁻¹ a s) d y * (1 : Matrix (Fin 4) (Fin 4) ℝ) s b := by
                rw [hmulR]
      simp_rw [hterm]
      exact sum_mul_one (fun s => partialDeriv (fun z => (A z)⁻¹ a s) d y) b
    · rw [Finset.sum_comm]
  linarith

end Model4Calculus

section CoordinateTensors

private noncomputable def christoffel (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (k i j : Fin 4) (y : Model4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, (g y)⁻¹ k l *
    (partialDeriv (fun z => g z j l) i y +
     partialDeriv (fun z => g z i l) j y -
     partialDeriv (fun z => g z i j) l y)

private noncomputable def riemann (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (l i j k : Fin 4) (y : Model4) : ℝ :=
  partialDeriv (christoffel g l j k) i y -
  partialDeriv (christoffel g l i k) j y +
  ∑ m : Fin 4,
    (christoffel g l i m y * christoffel g m j k y -
     christoffel g l j m y * christoffel g m i k y)

private noncomputable def ricci (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (j k : Fin 4) (y : Model4) : ℝ :=
  ∑ i : Fin 4, riemann g i i j k y

private noncomputable def scalarCurv (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ) (y : Model4) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * ricci g j k y

private noncomputable def covHess (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (u : Model4 → ℝ) (j k : Fin 4) (y : Model4) : ℝ :=
  partialDeriv (partialDeriv u k) j y -
    ∑ l : Fin 4, christoffel g l j k y * partialDeriv u l y

private noncomputable def laplacian (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (u : Model4 → ℝ) (y : Model4) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * covHess g u j k y

private lemma christoffel_symm (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : ∀ z i j, g z i j = g z j i) (k i j : Fin 4) (y : Model4) :
    christoffel g k i j y = christoffel g k j i y := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hfun : (fun z => g z i j) = (fun z => g z j i) := by
    ext z; exact hsym z i j
  rw [hfun]
  ring

private lemma christoffel_contDiffAt {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (hdet : (g y).det ≠ 0) (k i j : Fin 4) :
    ContDiffAt ℝ ∞ (christoffel g k i j) y := by
  unfold christoffel
  refine ContDiffAt.mul contDiffAt_const (ContDiffAt.sum fun l _ => ?_)
  refine (contDiffAt_matrix_inv hg hdet k l).mul ?_
  exact ((partialDeriv_contDiffAt (hg j l) i).add (partialDeriv_contDiffAt (hg i l) j)).sub
    (partialDeriv_contDiffAt (hg i j) l)

private lemma riemann_contDiffAt {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (hdet : (g y).det ≠ 0) (l i j k : Fin 4) :
    ContDiffAt ℝ ∞ (riemann g l i j k) y := by
  unfold riemann
  refine ((partialDeriv_contDiffAt (christoffel_contDiffAt hg hdet l j k) i).sub
    (partialDeriv_contDiffAt (christoffel_contDiffAt hg hdet l i k) j)).add ?_
  refine ContDiffAt.sum fun m _ => ?_
  exact ((christoffel_contDiffAt hg hdet l i m).mul (christoffel_contDiffAt hg hdet m j k)).sub
    ((christoffel_contDiffAt hg hdet l j m).mul (christoffel_contDiffAt hg hdet m i k))

private lemma ricci_contDiffAt {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (hdet : (g y).det ≠ 0) (j k : Fin 4) :
    ContDiffAt ℝ ∞ (ricci g j k) y :=
  ContDiffAt.sum fun i _ => riemann_contDiffAt hg hdet i i j k

private lemma scalarCurv_contDiffAt {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (hdet : (g y).det ≠ 0) :
    ContDiffAt ℝ ∞ (scalarCurv g) y :=
  ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    (contDiffAt_matrix_inv hg hdet j k).mul (ricci_contDiffAt hg hdet j k)

private lemma christoffel_congr {g₁ g₂ : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (h : ∀ i j, (fun z => g₁ z i j) =ᶠ[𝓝 y] fun z => g₂ z i j) (k i j : Fin 4) :
    christoffel g₁ k i j y = christoffel g₂ k i j y := by
  have heq : g₁ y = g₂ y := by
    ext a b; exact (h a b).eq_of_nhds
  unfold christoffel
  rw [heq]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialDeriv_congr (h j l) i, partialDeriv_congr (h i l) j, partialDeriv_congr (h i j) l]

private lemma riemann_congr {g₁ g₂ : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (h : ∀ i j, (fun z => g₁ z i j) =ᶠ[𝓝 y] fun z => g₂ z i j) (l i j k : Fin 4) :
    riemann g₁ l i j k y = riemann g₂ l i j k y := by
  have hG : ∀ a b c, christoffel g₁ a b c =ᶠ[𝓝 y] christoffel g₂ a b c := by
    intro a b c
    have hall : ∀ᶠ z in 𝓝 y, ∀ p q, (fun w => g₁ w p q) =ᶠ[𝓝 z] fun w => g₂ w p q := by
      have h1 : ∀ p q, ∀ᶠ z in 𝓝 y, (fun w => g₁ w p q) =ᶠ[𝓝 z] fun w => g₂ w p q :=
        fun p q => (h p q).eventually_nhds
      rw [eventually_all]
      intro p
      rw [eventually_all]
      exact fun q => h1 p q
    filter_upwards [hall] with z hz
    exact christoffel_congr hz a b c
  unfold riemann
  rw [partialDeriv_congr (hG l j k) i, partialDeriv_congr (hG l i k) j]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(hG l i m).eq_of_nhds, (hG m j k).eq_of_nhds, (hG l j m).eq_of_nhds, (hG m i k).eq_of_nhds]

private lemma ricci_congr {g₁ g₂ : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (h : ∀ i j, (fun z => g₁ z i j) =ᶠ[𝓝 y] fun z => g₂ z i j) (j k : Fin 4) :
    ricci g₁ j k y = ricci g₂ j k y :=
  Finset.sum_congr rfl fun i _ => riemann_congr h i i j k

private lemma scalarCurv_congr {g₁ g₂ : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (h : ∀ i j, (fun z => g₁ z i j) =ᶠ[𝓝 y] fun z => g₂ z i j) :
    scalarCurv g₁ y = scalarCurv g₂ y := by
  have heq : g₁ y = g₂ y := by ext a b; exact (h a b).eq_of_nhds
  unfold scalarCurv
  rw [heq]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [ricci_congr h j k]

end CoordinateTensors

section PullbackLaws

/-- Jacobian matrix `J(z)_{a j} = ∂_j (φ(z)_a)` of a map `φ : Model4 → Model4`. -/
private noncomputable def jacMat (φ : Model4 → Model4) (z : Model4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a j => partialDeriv (fun w => (φ w).ofLp a) j z

/-- Pullback of a metric matrix field `g'` along `φ : Model4 → Model4`. -/
private noncomputable def pullbackMetric (φ : Model4 → Model4)
    (g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ) (z : Model4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (jacMat φ z)ᵀ * g' (φ z) * jacMat φ z

private lemma jacMat_contDiffAt {φ : Model4 → Model4} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y) (a j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => jacMat φ z a j) y := by
  have hcomp : ContDiffAt ℝ ∞ (fun w => (φ w).ofLp a) y :=
    (EuclideanSpace.proj a : Model4 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hφ
  exact partialDeriv_contDiffAt hcomp j

private lemma jacMat_partialDeriv_comm {φ : Model4 → Model4} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y) (c i j : Fin 4) :
    partialDeriv (fun z => jacMat φ z c j) i y =
      partialDeriv (fun z => jacMat φ z c i) j y := by
  have hcomp : ContDiffAt ℝ 2 (fun w => (φ w).ofLp c) y :=
    contDiffAt_infty_to_two ((EuclideanSpace.proj c : Model4 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hφ)
  exact partialDeriv_comm hcomp i j

private lemma pullbackMetric_apply (φ : Model4 → Model4)
    (g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ) (z : Model4) (i j : Fin 4) :
    pullbackMetric φ g' z i j =
      ∑ a : Fin 4, ∑ b : Fin 4, jacMat φ z a i * jacMat φ z b j * g' (φ z) a b := by
  unfold pullbackMetric
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma pullbackMetric_contDiffAt {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y)
    (hg' : ∀ a b, ContDiffAt ℝ ∞ (fun w => g' w a b) (φ y)) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => pullbackMetric φ g' z i j) y := by
  have heq : (fun z => pullbackMetric φ g' z i j) =
      fun z => ∑ a : Fin 4, ∑ b : Fin 4, jacMat φ z a i * jacMat φ z b j * g' (φ z) a b := by
    ext z; exact pullbackMetric_apply φ g' z i j
  rw [heq]
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
  exact ((jacMat_contDiffAt hφ a i).mul (jacMat_contDiffAt hφ b j)).mul
    ((hg' a b).comp y hφ)

private lemma pullbackMetric_det_ne_zero {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hJ : (jacMat φ y).det ≠ 0) (hdet' : (g' (φ y)).det ≠ 0) :
    (pullbackMetric φ g' y).det ≠ 0 := by
  unfold pullbackMetric
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hJ hdet') hJ

private lemma pullbackMetric_inv {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hJ : (jacMat φ y).det ≠ 0) (hdet' : (g' (φ y)).det ≠ 0) :
    (pullbackMetric φ g' y)⁻¹ =
      (jacMat φ y)⁻¹ * (g' (φ y))⁻¹ * ((jacMat φ y)⁻¹)ᵀ := by
  set J := jacMat φ y
  set G := g' (φ y)
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet'
  have hJtu : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have hprod : (Jᵀ * G * J) * (J⁻¹ * G⁻¹ * (J⁻¹)ᵀ) = 1 := by
    calc (Jᵀ * G * J) * (J⁻¹ * G⁻¹ * (J⁻¹)ᵀ)
        = ((Jᵀ * G) * (J * J⁻¹)) * (G⁻¹ * (J⁻¹)ᵀ) := by simp [Matrix.mul_assoc]
      _ = (Jᵀ * (G * G⁻¹)) * (J⁻¹)ᵀ := by
            rw [Matrix.mul_nonsing_inv J hJu, Matrix.mul_one]
            simp [Matrix.mul_assoc]
      _ = Jᵀ * (Jᵀ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv G hGu, Matrix.mul_one, Matrix.transpose_nonsing_inv]
      _ = 1 := Matrix.mul_nonsing_inv Jᵀ hJtu
  have hdetP : IsUnit (Jᵀ * G * J).det :=
    isUnit_iff_ne_zero.mpr (pullbackMetric_det_ne_zero hJ hdet')
  calc (pullbackMetric φ g' y)⁻¹
      = (Jᵀ * G * J)⁻¹ * ((Jᵀ * G * J) * (J⁻¹ * G⁻¹ * (J⁻¹)ᵀ)) := by
          rw [hprod, Matrix.mul_one]; rfl
    _ = ((Jᵀ * G * J)⁻¹ * (Jᵀ * G * J)) * (J⁻¹ * G⁻¹ * (J⁻¹)ᵀ) := by
          rw [← Matrix.mul_assoc]
    _ = J⁻¹ * G⁻¹ * (J⁻¹)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hdetP, Matrix.one_mul]

private lemma partialDeriv_pullbackMetric {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y)
    (hg' : ∀ a b, ContDiffAt ℝ ∞ (fun w => g' w a b) (φ y))
    (hsym' : ∀ a b, g' (φ y) a b = g' (φ y) b a)
    (k i j : Fin 4) :
    partialDeriv (fun z => pullbackMetric φ g' z i j) k y =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (partialDeriv (fun z => jacMat φ z a i) k y * jacMat φ y b j * g' (φ y) a b +
         jacMat φ y a i * partialDeriv (fun z => jacMat φ z b j) k y * g' (φ y) a b +
         jacMat φ y a i * jacMat φ y b j *
           ∑ c : Fin 4, jacMat φ y c k * partialDeriv (fun w => g' w a b) c (φ y)) := by
  have heq : (fun z => pullbackMetric φ g' z i j) =
      fun z => ∑ a : Fin 4, ∑ b : Fin 4, jacMat φ z a i * jacMat φ z b j * g' (φ z) a b := by
    ext z; exact pullbackMetric_apply φ g' z i j
  rw [heq]
  have hdiff_ab : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun z => jacMat φ z a i * jacMat φ z b j * g' (φ z) a b) y := fun a b =>
    ((contDiffAt_infty_diff (jacMat_contDiffAt hφ a i)).mul
      (contDiffAt_infty_diff (jacMat_contDiffAt hφ b j))).mul
      (contDiffAt_infty_diff ((hg' a b).comp y hφ))
  rw [partialDeriv_sum Finset.univ
    (fun a z => ∑ b : Fin 4, jacMat φ z a i * jacMat φ z b j * g' (φ z) a b)
    (fun a _ => DifferentiableAt.fun_sum fun b _ => hdiff_ab a b) k]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv_sum Finset.univ
    (fun b z => jacMat φ z a i * jacMat φ z b j * g' (φ z) a b)
    (fun b _ => hdiff_ab a b) k]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := contDiffAt_infty_diff (jacMat_contDiffAt hφ a i)
  have h2 := contDiffAt_infty_diff (jacMat_contDiffAt hφ b j)
  have h3 : DifferentiableAt ℝ (fun z => g' (φ z) a b) y :=
    ((hg' a b).comp y hφ).differentiableAt (by simp)
  rw [partialDeriv_mul3 h1 h2 h3 k,
      partialDeriv_comp (contDiffAt_infty_diff (hg' a b)) (hφ.differentiableAt (by simp)) k]
  have _ := hsym' a b
  rfl

private lemma pullback_christoffel_contracted {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y)
    (hg' : ∀ a b, ContDiffAt ℝ ∞ (fun w => g' w a b) (φ y))
    (hsym' : ∀ a b, g' (φ y) a b = g' (φ y) b a)
    (hJ : (jacMat φ y).det ≠ 0) (hdet' : (g' (φ y)).det ≠ 0)
    (d i j : Fin 4) :
    ∑ k : Fin 4, jacMat φ y d k * christoffel (pullbackMetric φ g') k i j y =
      ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a i * jacMat φ y b j * christoffel g' d a b (φ y) +
      partialDeriv (fun z => jacMat φ z d j) i y := by
  set J := jacMat φ y
  set G := g' (φ y)
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet'
  have hJGinv : ∀ l : Fin 4,
      ∑ k : Fin 4, J d k * (pullbackMetric φ g' y)⁻¹ k l =
        ∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r := by
    intro l
    rw [pullbackMetric_inv hJ hdet']
    have hmul : J * (J⁻¹ * G⁻¹ * (J⁻¹)ᵀ) = G⁻¹ * (J⁻¹)ᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJu, Matrix.one_mul]
    have hcomp := congr_fun (congr_fun hmul d) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hcomp
  have hbracket : ∀ l : Fin 4,
      partialDeriv (fun z => pullbackMetric φ g' z j l) i y +
      partialDeriv (fun z => pullbackMetric φ g' z i l) j y -
      partialDeriv (fun z => pullbackMetric φ g' z i j) l y =
      2 * (∑ a : Fin 4, ∑ b : Fin 4,
            partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b) +
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        J a i * J b j * J c l *
          (partialDeriv (fun w => g' w b c) a (φ y) +
           partialDeriv (fun w => g' w a c) b (φ y) -
           partialDeriv (fun w => g' w a b) c (φ y)) := by
    intro l
    rw [partialDeriv_pullbackMetric hφ hg' hsym' i j l,
        partialDeriv_pullbackMetric hφ hg' hsym' j i l,
        partialDeriv_pullbackMetric hφ hg' hsym' l i j]
    have hJpart :
        (∑ a : Fin 4, ∑ b : Fin 4,
          (partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b +
           J a j * partialDeriv (fun z => jacMat φ z b l) i y * G a b)) +
        (∑ a : Fin 4, ∑ b : Fin 4,
          (partialDeriv (fun z => jacMat φ z a i) j y * J b l * G a b +
           J a i * partialDeriv (fun z => jacMat φ z b l) j y * G a b)) -
        (∑ a : Fin 4, ∑ b : Fin 4,
          (partialDeriv (fun z => jacMat φ z a i) l y * J b j * G a b +
           J a i * partialDeriv (fun z => jacMat φ z b j) l y * G a b)) =
        2 * ∑ a : Fin 4, ∑ b : Fin 4,
          partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b := by
      have hcomm1 : ∀ a, partialDeriv (fun z => jacMat φ z a i) j y =
          partialDeriv (fun z => jacMat φ z a j) i y := fun a => jacMat_partialDeriv_comm hφ a j i
      have hcomm2 : ∀ b, partialDeriv (fun z => jacMat φ z b l) i y =
          partialDeriv (fun z => jacMat φ z b i) l y := fun b => jacMat_partialDeriv_comm hφ b i l
      have hcomm3 : ∀ b, partialDeriv (fun z => jacMat φ z b l) j y =
          partialDeriv (fun z => jacMat φ z b j) l y := fun b => jacMat_partialDeriv_comm hφ b j l
      have hswap :
          ∑ a : Fin 4, ∑ b : Fin 4,
            J a j * partialDeriv (fun z => jacMat φ z b l) i y * G a b =
          ∑ a : Fin 4, ∑ b : Fin 4,
            partialDeriv (fun z => jacMat φ z a i) l y * J b j * G a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hcomm2 a, hsym' b a]; ring
      have hcancel2 :
          ∑ a : Fin 4, ∑ b : Fin 4,
            J a i * partialDeriv (fun z => jacMat φ z b l) j y * G a b =
          ∑ a : Fin 4, ∑ b : Fin 4,
            J a i * partialDeriv (fun z => jacMat φ z b j) l y * G a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hcomm3 b]
      have hdouble :
          ∑ a : Fin 4, ∑ b : Fin 4,
            partialDeriv (fun z => jacMat φ z a i) j y * J b l * G a b =
          ∑ a : Fin 4, ∑ b : Fin 4,
            partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hcomm1 a]
      simp_rw [Finset.sum_add_distrib]
      linarith
    have hgpart :
        (∑ a : Fin 4, ∑ b : Fin 4, J a j * J b l *
          ∑ c : Fin 4, J c i * partialDeriv (fun w => g' w a b) c (φ y)) +
        (∑ a : Fin 4, ∑ b : Fin 4, J a i * J b l *
          ∑ c : Fin 4, J c j * partialDeriv (fun w => g' w a b) c (φ y)) -
        (∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j *
          ∑ c : Fin 4, J c l * partialDeriv (fun w => g' w a b) c (φ y)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          J a i * J b j * J c l *
            (partialDeriv (fun w => g' w b c) a (φ y) +
             partialDeriv (fun w => g' w a c) b (φ y) -
             partialDeriv (fun w => g' w a b) c (φ y)) := by
      have ht1 :
          ∑ a : Fin 4, ∑ b : Fin 4, J a j * J b l *
            ∑ c : Fin 4, J c i * partialDeriv (fun w => g' w a b) c (φ y) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            J a i * J b j * J c l * partialDeriv (fun w => g' w b c) a (φ y) := by
        simp_rw [Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      have ht2 :
          ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b l *
            ∑ c : Fin 4, J c j * partialDeriv (fun w => g' w a b) c (φ y) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            J a i * J b j * J c l * partialDeriv (fun w => g' w a c) b (φ y) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      have ht3 :
          ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j *
            ∑ c : Fin 4, J c l * partialDeriv (fun w => g' w a b) c (φ y) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            J a i * J b j * J c l * partialDeriv (fun w => g' w a b) c (φ y) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      rw [ht1, ht2, ht3]
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [Finset.sum_add_distrib] at hJpart ⊢
    linarith
  have hJJ : ∀ b r : Fin 4, ∑ l : Fin 4, J b l * J⁻¹ l r =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) b r := fun b r => by
    simpa [Matrix.mul_apply] using
      congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJu) b) r
  have hGG : ∀ a : Fin 4, ∑ r : Fin 4, G⁻¹ d r * G a r =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) d a := fun a => by
    have h1 : ∑ r : Fin 4, G⁻¹ d r * G a r = (G⁻¹ * G) d a := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => by rw [hsym' a r]
    rw [h1, Matrix.nonsing_inv_mul G hGu]
  have hp1 :
      (1 / 2 : ℝ) * ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
        (2 * ∑ a : Fin 4, ∑ b : Fin 4,
          partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b) =
      partialDeriv (fun z => jacMat φ z d j) i y := by
    have hstep :
        ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b) =
        partialDeriv (fun z => jacMat φ z d j) i y := by
      calc ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
            (∑ a : Fin 4, ∑ b : Fin 4,
              partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b)
          = ∑ l : Fin 4, ∑ r : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              partialDeriv (fun z => jacMat φ z a j) i y * G⁻¹ d r * G a b * (J b l * J⁻¹ l r) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4, ∑ l : Fin 4,
              partialDeriv (fun z => jacMat φ z a j) i y * G⁻¹ d r * G a b * (J b l * J⁻¹ l r) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ a : Fin 4, partialDeriv (fun z => jacMat φ z a j) i y *
              ∑ r : Fin 4, G⁻¹ d r *
                ∑ b : Fin 4, G a b * (∑ l : Fin 4, J b l * J⁻¹ l r) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ a : Fin 4, partialDeriv (fun z => jacMat φ z a j) i y *
              (∑ r : Fin 4, G⁻¹ d r * G a r) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun r _ => ?_
              congr 1
              simp_rw [hJJ]
              exact sum_mul_one (fun b => G a b) r
        _ = partialDeriv (fun z => jacMat φ z d j) i y := by
              simp_rw [hGG]
              exact sum_mul_one' (fun a => partialDeriv (fun z => jacMat φ z a j) i y) d
    calc (1 / 2 : ℝ) * ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
          (2 * ∑ a : Fin 4, ∑ b : Fin 4,
            partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b)
        = ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
            (∑ a : Fin 4, ∑ b : Fin 4,
              partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = partialDeriv (fun z => jacMat φ z d j) i y := hstep
  have hp2 :
      (1 / 2 : ℝ) * ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          J a i * J b j * J c l *
            (partialDeriv (fun w => g' w b c) a (φ y) +
             partialDeriv (fun w => g' w a c) b (φ y) -
             partialDeriv (fun w => g' w a b) c (φ y))) =
      ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j * christoffel g' d a b (φ y) := by
    let B : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
      partialDeriv (fun w => g' w b c) a (φ y) +
      partialDeriv (fun w => g' w a c) b (φ y) -
      partialDeriv (fun w => g' w a b) c (φ y)
    have hstep :
        ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J a i * J b j * J c l * B a b c) =
        ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j *
          ∑ r : Fin 4, G⁻¹ d r * B a b r := by
      calc ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
            (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J a i * J b j * J c l * B a b c)
          = ∑ l : Fin 4, ∑ r : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              J a i * J b j * G⁻¹ d r * B a b c * (J c l * J⁻¹ l r) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4, ∑ c : Fin 4, ∑ l : Fin 4,
              J a i * J b j * G⁻¹ d r * B a b c * (J c l * J⁻¹ l r) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j *
              ∑ r : Fin 4, G⁻¹ d r *
                ∑ c : Fin 4, B a b c * (∑ l : Fin 4, J c l * J⁻¹ l r) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j *
              ∑ r : Fin 4, G⁻¹ d r * B a b r := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun r _ => ?_
              congr 1
              simp_rw [hJJ]
              exact sum_mul_one (fun c => B a b c) r
    calc (1 / 2 : ℝ) * ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J a i * J b j * J c l * B a b c)
        = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j *
            ∑ r : Fin 4, G⁻¹ d r * B a b r := by rw [hstep]
      _ = ∑ a : Fin 4, ∑ b : Fin 4, J a i * J b j * christoffel g' d a b (φ y) := by
            unfold christoffel
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
  calc ∑ k : Fin 4, J d k * christoffel (pullbackMetric φ g') k i j y
      = (1 / 2 : ℝ) * ∑ l : Fin 4, (∑ k : Fin 4, J d k * (pullbackMetric φ g' y)⁻¹ k l) *
          (partialDeriv (fun z => pullbackMetric φ g' z j l) i y +
           partialDeriv (fun z => pullbackMetric φ g' z i l) j y -
           partialDeriv (fun z => pullbackMetric φ g' z i j) l y) := by
          unfold christoffel
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (1 / 2 : ℝ) * ∑ l : Fin 4, (∑ r : Fin 4, G⁻¹ d r * J⁻¹ l r) *
          (2 * (∑ a : Fin 4, ∑ b : Fin 4,
            partialDeriv (fun z => jacMat φ z a j) i y * J b l * G a b) +
           ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            J a i * J b j * J c l *
              (partialDeriv (fun w => g' w b c) a (φ y) +
               partialDeriv (fun w => g' w a c) b (φ y) -
               partialDeriv (fun w => g' w a b) c (φ y))) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => by rw [hJGinv l, hbracket l]
    _ = ∑ a : Fin 4, ∑ b : Fin 4,
          J a i * J b j * christoffel g' d a b (φ y) +
        partialDeriv (fun z => jacMat φ z d j) i y := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          linarith

private lemma pullback_covHess {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {u' : Model4 → ℝ} {y : Model4}
    (hφ_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ φ z)
    (hg' : ∀ a b, ContDiffAt ℝ ∞ (fun w => g' w a b) (φ y))
    (hsym' : ∀ a b, g' (φ y) a b = g' (φ y) b a)
    (hu'_ev : ∀ᶠ w in 𝓝 (φ y), ContDiffAt ℝ ∞ u' w)
    (hJ : (jacMat φ y).det ≠ 0) (hdet' : (g' (φ y)).det ≠ 0)
    (j k : Fin 4) :
    covHess (pullbackMetric φ g') (u' ∘ φ) j k y =
      ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a j * jacMat φ y b k * covHess g' u' a b (φ y) := by
  have hφ : ContDiffAt ℝ ∞ φ y := hφ_ev.self_of_nhds
  have hu' : ContDiffAt ℝ ∞ u' (φ y) := hu'_ev.self_of_nhds
  have h1st : partialDeriv (u' ∘ φ) k =ᶠ[𝓝 y]
      fun z => ∑ c : Fin 4, jacMat φ z c k * partialDeriv u' c (φ z) := by
    have hu'_comp : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ u' (φ z) := hφ.continuousAt.eventually hu'_ev
    filter_upwards [hφ_ev, hu'_comp] with z hzφ hzu'
    exact partialDeriv_comp (contDiffAt_infty_diff hzu') (hzφ.differentiableAt (by simp)) k
  have h2nd : partialDeriv (partialDeriv (u' ∘ φ) k) j y =
      ∑ c : Fin 4, (partialDeriv (fun z => jacMat φ z c k) j y * partialDeriv u' c (φ y) +
        jacMat φ y c k * ∑ a : Fin 4, jacMat φ y a j * partialDeriv (partialDeriv u' c) a (φ y)) := by
    rw [partialDeriv_congr h1st j]
    have hdiff : ∀ c : Fin 4,
        DifferentiableAt ℝ (fun z => jacMat φ z c k * partialDeriv u' c (φ z)) y := fun c =>
      (contDiffAt_infty_diff (jacMat_contDiffAt hφ c k)).fun_mul
        (((partialDeriv_contDiffAt hu' c).comp y hφ).differentiableAt (by simp))
    rw [partialDeriv_sum Finset.univ (fun c z => jacMat φ z c k * partialDeriv u' c (φ z))
      (fun c _ => hdiff c) j]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hdu : DifferentiableAt ℝ (fun z => partialDeriv u' c (φ z)) y :=
      ((partialDeriv_contDiffAt hu' c).comp y hφ).differentiableAt (by simp)
    rw [partialDeriv_mul (contDiffAt_infty_diff (jacMat_contDiffAt hφ c k)) hdu j,
      partialDeriv_comp (contDiffAt_infty_diff (partialDeriv_contDiffAt hu' c))
        (hφ.differentiableAt (by simp)) j]
    rfl
  have hGsum :
      ∑ l : Fin 4, christoffel (pullbackMetric φ g') l j k y * partialDeriv (u' ∘ φ) l y =
      ∑ c : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4,
          jacMat φ y a j * jacMat φ y b k * christoffel g' c a b (φ y) +
        partialDeriv (fun z => jacMat φ z c k) j y) * partialDeriv u' c (φ y) := by
    have hdl : ∀ l : Fin 4,
        partialDeriv (u' ∘ φ) l y = ∑ c : Fin 4, jacMat φ y c l * partialDeriv u' c (φ y) := fun l =>
      partialDeriv_comp (contDiffAt_infty_diff hu') (hφ.differentiableAt (by simp)) l
    simp_rw [hdl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← pullback_christoffel_contracted hφ hg' hsym' hJ hdet' c j k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  unfold covHess
  rw [h2nd, hGsum]
  have hmain :
      ∑ c : Fin 4, jacMat φ y c k *
        (∑ a : Fin 4, jacMat φ y a j * partialDeriv (partialDeriv u' c) a (φ y)) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a j * jacMat φ y b k * partialDeriv (partialDeriv u' b) a (φ y) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hchr :
      ∑ c : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a j * jacMat φ y b k * christoffel g' c a b (φ y)) * partialDeriv u' c (φ y) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a j * jacMat φ y b k *
          (∑ c : Fin 4, christoffel g' c a b (φ y) * partialDeriv u' c (φ y)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  linarith

private lemma pullback_riemann_contracted {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hφ_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ φ z)
    (hg'_ev : ∀ᶠ w in 𝓝 (φ y), ∀ a b, ContDiffAt ℝ ∞ (fun v => g' v a b) w)
    (hsym' : ∀ᶠ w in 𝓝 (φ y), ∀ a b, g' w a b = g' w b a)
    (hJ : (jacMat φ y).det ≠ 0) (hdet' : (g' (φ y)).det ≠ 0)
    (d i j k : Fin 4) :
    ∑ l : Fin 4, jacMat φ y d l * riemann (pullbackMetric φ g') l i j k y =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a i * jacMat φ y b j * jacMat φ y c k * riemann g' d a b c (φ y) := by
  have hφ : ContDiffAt ℝ ∞ φ y := hφ_ev.self_of_nhds
  have hg' : ∀ a b, ContDiffAt ℝ ∞ (fun w => g' w a b) (φ y) := hg'_ev.self_of_nhds
  set g := pullbackMetric φ g'
  have hg : ∀ a b, ContDiffAt ℝ ∞ (fun z => g z a b) y := fun a b =>
    pullbackMetric_contDiffAt hφ hg' a b
  have hdetg : (g y).det ≠ 0 := pullbackMetric_det_ne_zero hJ hdet'
  have hG_diff : ∀ l a b, DifferentiableAt ℝ (christoffel g l a b) y := fun l a b =>
    contDiffAt_infty_diff (christoffel_contDiffAt hg hdetg l a b)
  have hG'_diff : ∀ a b c, DifferentiableAt ℝ (christoffel g' a b c) (φ y) := fun a b c =>
    contDiffAt_infty_diff (christoffel_contDiffAt hg' hdet' a b c)
  have hT_ev : ∀ r s : Fin 4,
      (fun z => ∑ l : Fin 4, jacMat φ z d l * christoffel g l r s z) =ᶠ[𝓝 y]
      (fun z => ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ z a r * jacMat φ z b s * christoffel g' d a b (φ z) +
        partialDeriv (fun w => jacMat φ w d s) r z) := by
    intro r s
    have hg'_comp : ∀ᶠ z in 𝓝 y, ∀ a b, ContDiffAt ℝ ∞ (fun w => g' w a b) (φ z) :=
      hφ.continuousAt.eventually hg'_ev
    have hsym_comp : ∀ᶠ z in 𝓝 y, ∀ a b, g' (φ z) a b = g' (φ z) b a :=
      hφ.continuousAt.eventually hsym'
    have hJ_ev : ∀ᶠ z in 𝓝 y, (jacMat φ z).det ≠ 0 :=
      (contDiffAt_det (fun a b => jacMat_contDiffAt hφ a b)).continuousAt.eventually_ne hJ
    have hdet'_ev : ∀ᶠ z in 𝓝 y, (g' (φ z)).det ≠ 0 :=
      hφ.continuousAt.eventually ((contDiffAt_det hg').continuousAt.eventually_ne hdet')
    filter_upwards [hφ_ev, hg'_comp, hsym_comp, hJ_ev, hdet'_ev] with z hzφ hzg' hzsym hzJ hzdet'
    exact pullback_christoffel_contracted hzφ hzg' hzsym hzJ hzdet' d r s
  have hhalf : ∀ p q : Fin 4,
      ∑ l : Fin 4, jacMat φ y d l *
        (partialDeriv (christoffel g l q k) p y +
          ∑ m : Fin 4, christoffel g l p m y * christoffel g m q k y) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        (partialDeriv (fun z => jacMat φ z a q) p y * jacMat φ y b k * christoffel g' d a b (φ y) +
         jacMat φ y a q * partialDeriv (fun z => jacMat φ z b k) p y * christoffel g' d a b (φ y) +
         jacMat φ y a q * jacMat φ y b k *
           ∑ c : Fin 4, jacMat φ y c p * partialDeriv (christoffel g' d a b) c (φ y))) +
      partialDeriv (fun z => partialDeriv (fun w => jacMat φ w d k) q z) p y +
      ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a p * christoffel g' d a b (φ y) *
          (∑ r : Fin 4, ∑ s : Fin 4,
            jacMat φ y r q * jacMat φ y s k * christoffel g' b r s (φ y) +
           partialDeriv (fun z => jacMat φ z b k) q y) := by
    intro p q
    have hstep1 :
        ∑ l : Fin 4, jacMat φ y d l * partialDeriv (christoffel g l q k) p y =
        partialDeriv (fun z => ∑ l : Fin 4, jacMat φ z d l * christoffel g l q k z) p y -
          ∑ l : Fin 4, partialDeriv (fun z => jacMat φ z d l) p y * christoffel g l q k y := by
      have hsum :
          partialDeriv (fun z => ∑ l : Fin 4, jacMat φ z d l * christoffel g l q k z) p y =
          ∑ l : Fin 4, (partialDeriv (fun z => jacMat φ z d l) p y * christoffel g l q k y +
            jacMat φ y d l * partialDeriv (christoffel g l q k) p y) := by
        rw [partialDeriv_sum Finset.univ (fun l z => jacMat φ z d l * christoffel g l q k z)
          (fun l _ => (contDiffAt_infty_diff (jacMat_contDiffAt hφ d l)).mul (hG_diff l q k)) p]
        refine Finset.sum_congr rfl fun l _ =>
          partialDeriv_mul (contDiffAt_infty_diff (jacMat_contDiffAt hφ d l)) (hG_diff l q k) p
      rw [hsum, Finset.sum_add_distrib]
      ring
    have hstep2 :
        ∑ l : Fin 4, jacMat φ y d l *
          ∑ m : Fin 4, christoffel g l p m y * christoffel g m q k y =
        ∑ m : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4,
            jacMat φ y a p * jacMat φ y b m * christoffel g' d a b (φ y) +
          partialDeriv (fun z => jacMat φ z d m) p y) * christoffel g m q k y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← (hT_ev p m).eq_of_nhds, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hstep3 :
        ∑ m : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4,
            jacMat φ y a p * jacMat φ y b m * christoffel g' d a b (φ y)) *
            christoffel g m q k y =
        ∑ a : Fin 4, ∑ b : Fin 4,
          jacMat φ y a p * christoffel g' d a b (φ y) *
            (∑ r : Fin 4, ∑ s : Fin 4,
              jacMat φ y r q * jacMat φ y s k * christoffel g' b r s (φ y) +
             partialDeriv (fun z => jacMat φ z b k) q y) := by
      calc ∑ m : Fin 4, (∑ a : Fin 4, ∑ b : Fin 4,
              jacMat φ y a p * jacMat φ y b m * christoffel g' d a b (φ y)) *
              christoffel g m q k y
          = ∑ a : Fin 4, ∑ b : Fin 4,
              jacMat φ y a p * christoffel g' d a b (φ y) *
                (∑ m : Fin 4, jacMat φ y b m * christoffel g m q k y) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [pullback_christoffel_contracted hφ hg' hsym'.self_of_nhds hJ hdet' b q k]
    have hstep4 :
        partialDeriv (fun z => ∑ l : Fin 4, jacMat φ z d l * christoffel g l q k z) p y =
        (∑ a : Fin 4, ∑ b : Fin 4,
          (partialDeriv (fun z => jacMat φ z a q) p y * jacMat φ y b k * christoffel g' d a b (φ y) +
           jacMat φ y a q * partialDeriv (fun z => jacMat φ z b k) p y * christoffel g' d a b (φ y) +
           jacMat φ y a q * jacMat φ y b k *
             ∑ c : Fin 4, jacMat φ y c p * partialDeriv (christoffel g' d a b) c (φ y))) +
        partialDeriv (fun z => partialDeriv (fun w => jacMat φ w d k) q z) p y := by
      rw [partialDeriv_congr (hT_ev q k) p]
      have hterm_diff : ∀ a b : Fin 4,
          DifferentiableAt ℝ (fun z => jacMat φ z a q * jacMat φ z b k * christoffel g' d a b (φ z)) y :=
        fun a b => ((contDiffAt_infty_diff (jacMat_contDiffAt hφ a q)).mul
          (contDiffAt_infty_diff (jacMat_contDiffAt hφ b k))).mul
          (contDiffAt_infty_diff ((christoffel_contDiffAt hg' hdet' d a b).comp y hφ))
      have hd1 : DifferentiableAt ℝ
          (fun z => ∑ a : Fin 4, ∑ b : Fin 4,
            jacMat φ z a q * jacMat φ z b k * christoffel g' d a b (φ z)) y :=
        DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hterm_diff a b
      have hd2 : DifferentiableAt ℝ
          (fun z => partialDeriv (fun w => jacMat φ w d k) q z) y :=
        contDiffAt_infty_diff (partialDeriv_contDiffAt (jacMat_contDiffAt hφ d k) q)
      rw [partialDeriv_add hd1 hd2 p]
      congr 1
      rw [partialDeriv_sum Finset.univ
        (fun a z => ∑ b : Fin 4, jacMat φ z a q * jacMat φ z b k * christoffel g' d a b (φ z))
        (fun a _ => DifferentiableAt.fun_sum fun b _ => hterm_diff a b) p]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [partialDeriv_sum Finset.univ
        (fun b z => jacMat φ z a q * jacMat φ z b k * christoffel g' d a b (φ z))
        (fun b _ => hterm_diff a b) p]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 := contDiffAt_infty_diff (jacMat_contDiffAt hφ a q)
      have h2 := contDiffAt_infty_diff (jacMat_contDiffAt hφ b k)
      have h3 : DifferentiableAt ℝ (fun z => christoffel g' d a b (φ z)) y :=
        ((christoffel_contDiffAt hg' hdet' d a b).comp y hφ).differentiableAt (by simp)
      rw [partialDeriv_mul3 h1 h2 h3 p,
          partialDeriv_comp (hG'_diff d a b) (hφ.differentiableAt (by simp)) p]
      rfl
    have hsplit :
        ∑ l : Fin 4, jacMat φ y d l *
          (partialDeriv (christoffel g l q k) p y +
            ∑ m : Fin 4, christoffel g l p m y * christoffel g m q k y) =
        (∑ l : Fin 4, jacMat φ y d l * partialDeriv (christoffel g l q k) p y) +
        (∑ l : Fin 4, jacMat φ y d l *
          ∑ m : Fin 4, christoffel g l p m y * christoffel g m q k y) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hstep1, hstep2]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hstep3, hstep4]
    simp_rw [Finset.sum_add_distrib]
    ring
  have hlhs :
      ∑ l : Fin 4, jacMat φ y d l * riemann g l i j k y =
      (∑ l : Fin 4, jacMat φ y d l *
        (partialDeriv (christoffel g l j k) i y +
          ∑ m : Fin 4, christoffel g l i m y * christoffel g m j k y)) -
      (∑ l : Fin 4, jacMat φ y d l *
        (partialDeriv (christoffel g l i k) j y +
          ∑ m : Fin 4, christoffel g l j m y * christoffel g m i k y)) := by
    unfold riemann
    simp_rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [hlhs, hhalf i j, hhalf j i]
  have hcomm_d2 :
      partialDeriv (fun z => partialDeriv (fun w => jacMat φ w d k) j z) i y =
      partialDeriv (fun z => partialDeriv (fun w => jacMat φ w d k) i z) j y :=
    partialDeriv_comm (contDiffAt_infty_to_two (jacMat_contDiffAt hφ d k)) i j
  have hcomm_J : ∀ a : Fin 4,
      partialDeriv (fun z => jacMat φ z a j) i y =
      partialDeriv (fun z => jacMat φ z a i) j y := fun a =>
    jacMat_partialDeriv_comm hφ a i j
  have hc1 :
      ∑ a : Fin 4, ∑ b : Fin 4,
        partialDeriv (fun z => jacMat φ z a j) i y * jacMat φ y b k * christoffel g' d a b (φ y) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        partialDeriv (fun z => jacMat φ z a i) j y * jacMat φ y b k * christoffel g' d a b (φ y) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hcomm_J a]
  have hsym_cross :
      (∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a j * partialDeriv (fun z => jacMat φ z b k) i y * christoffel g' d a b (φ y)) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a i * christoffel g' d a b (φ y) * partialDeriv (fun z => jacMat φ z b k) j y) =
      (∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a i * partialDeriv (fun z => jacMat φ z b k) j y * christoffel g' d a b (φ y)) +
      (∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a j * christoffel g' d a b (φ y) * partialDeriv (fun z => jacMat φ z b k) i y) := by
    have h1 : ∀ p q : Fin 4,
        ∑ a : Fin 4, ∑ b : Fin 4,
          jacMat φ y a p * christoffel g' d a b (φ y) * partialDeriv (fun z => jacMat φ z b k) q y =
        ∑ a : Fin 4, ∑ b : Fin 4,
          jacMat φ y a p * partialDeriv (fun z => jacMat φ z b k) q y * christoffel g' d a b (φ y) :=
      fun p q => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1 i j, h1 j i, add_comm]
  have hd_term : ∀ p q : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a q * jacMat φ y b k *
          ∑ c : Fin 4, jacMat φ y c p * partialDeriv (christoffel g' d a b) c (φ y) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a p * jacMat φ y b q * jacMat φ y c k *
          partialDeriv (christoffel g' d b c) a (φ y) := by
    intro p q
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hq_term : ∀ p q : Fin 4,
      ∑ a : Fin 4, ∑ b : Fin 4,
        jacMat φ y a p * christoffel g' d a b (φ y) *
          ∑ r : Fin 4, ∑ s : Fin 4,
            jacMat φ y r q * jacMat φ y s k * christoffel g' b r s (φ y) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a p * jacMat φ y b q * jacMat φ y c k *
          ∑ m : Fin 4, christoffel g' d a m (φ y) * christoffel g' m b c (φ y) := by
    intro p q
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => by ring
  have hrhs :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a i * jacMat φ y b j * jacMat φ y c k * riemann g' d a b c (φ y) =
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a i * jacMat φ y b j * jacMat φ y c k *
          partialDeriv (christoffel g' d b c) a (φ y)) -
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a j * jacMat φ y b i * jacMat φ y c k *
          partialDeriv (christoffel g' d b c) a (φ y)) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a i * jacMat φ y b j * jacMat φ y c k *
          ∑ m : Fin 4, christoffel g' d a m (φ y) * christoffel g' m b c (φ y)) -
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y a j * jacMat φ y b i * jacMat φ y c k *
          ∑ m : Fin 4, christoffel g' d a m (φ y) * christoffel g' m b c (φ y)) := by
    unfold riemann
    have hsw1 :
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          jacMat φ y a i * jacMat φ y b j * jacMat φ y c k *
            partialDeriv (christoffel g' d a c) b (φ y) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          jacMat φ y a j * jacMat φ y b i * jacMat φ y c k *
            partialDeriv (christoffel g' d b c) a (φ y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    have hsw2 :
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          jacMat φ y a i * jacMat φ y b j * jacMat φ y c k *
            ∑ m : Fin 4, christoffel g' d b m (φ y) * christoffel g' m a c (φ y) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          jacMat φ y a j * jacMat φ y b i * jacMat φ y c k *
            ∑ m : Fin 4, christoffel g' d a m (φ y) * christoffel g' m b c (φ y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    simp_rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [hsw1, hsw2]
    ring
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hd_term i j, hd_term j i, hq_term i j, hq_term j i, hrhs, hcomm_d2]
  linarith

private lemma pullback_ricci {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hφ_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ φ z)
    (hg'_ev : ∀ᶠ w in 𝓝 (φ y), ∀ a b, ContDiffAt ℝ ∞ (fun v => g' v a b) w)
    (hsym' : ∀ᶠ w in 𝓝 (φ y), ∀ a b, g' w a b = g' w b a)
    (hJ : (jacMat φ y).det ≠ 0) (hdet' : (g' (φ y)).det ≠ 0)
    (j k : Fin 4) :
    ricci (pullbackMetric φ g') j k y =
      ∑ b : Fin 4, ∑ c : Fin 4,
        jacMat φ y b j * jacMat φ y c k * ricci g' b c (φ y) := by
  set J := jacMat φ y
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hKJ : ∀ i l : Fin 4, ∑ d : Fin 4, J⁻¹ i d * J d l =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i l := fun i l => by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.nonsing_inv_mul J hJu) i) l
  have hJK : ∀ a d : Fin 4, ∑ i : Fin 4, J a i * J⁻¹ i d =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) a d := fun a d => by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJu) a) d
  calc ricci (pullbackMetric φ g') j k y
      = ∑ i : Fin 4, ∑ l : Fin 4, (∑ d : Fin 4, J⁻¹ i d * J d l) *
          riemann (pullbackMetric φ g') l i j k y := by
          unfold ricci
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [hKJ]
          exact (sum_one_mul (fun l => riemann (pullbackMetric φ g') l i j k y) i).symm
    _ = ∑ i : Fin 4, ∑ d : Fin 4, J⁻¹ i d *
          ∑ l : Fin 4, J d l * riemann (pullbackMetric φ g') l i j k y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i : Fin 4, ∑ d : Fin 4, J⁻¹ i d *
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            J a i * J b j * J c k * riemann g' d a b c (φ y) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => by
            rw [pullback_riemann_contracted hφ_ev hg'_ev hsym' hJ hdet' d i j k]
    _ = ∑ b : Fin 4, ∑ c : Fin 4, J b j * J c k *
          ∑ d : Fin 4, ∑ a : Fin 4, (∑ i : Fin 4, J a i * J⁻¹ i d) *
            riemann g' d a b c (φ y) := by
          have hlhs' :
              ∑ i : Fin 4, ∑ d : Fin 4, J⁻¹ i d *
                ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                  J a i * J b j * J c k * riemann g' d a b c (φ y) =
              ∑ i : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                J b j * J c k * ((J a i * J⁻¹ i d) * riemann g' d a b c (φ y)) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => by ring
          rw [hlhs']
          -- Reorder (i, d, a, b, c) → (b, c, d, a, i)
          have hreord :
              ∑ i : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
                J b j * J c k * (J a i * J⁻¹ i d * riemann g' d a b c (φ y)) =
              ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ i : Fin 4,
                J b j * J c k * (J a i * J⁻¹ i d * riemann g' d a b c (φ y)) := by
            -- First move `i` to innermost: (i, d, a, b, c) → (d, a, b, c, i)
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext d; arg 2; ext a; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext d; arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            -- Now (d, a, b, c, i) → (b, c, d, a, i): move `b` to front, then `c` to 2nd
            conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hreord]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ b : Fin 4, ∑ c : Fin 4, J b j * J c k * ricci g' b c (φ y) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          congr 1
          unfold ricci
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [hJK]
          exact sum_one_mul' (fun a => riemann g' d a b c (φ y)) d

private lemma pullback_scalarCurv {φ : Model4 → Model4}
    {g' : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hφ_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ φ z)
    (hg'_ev : ∀ᶠ w in 𝓝 (φ y), ∀ a b, ContDiffAt ℝ ∞ (fun v => g' v a b) w)
    (hsym' : ∀ᶠ w in 𝓝 (φ y), ∀ a b, g' w a b = g' w b a)
    (hJ : (jacMat φ y).det ≠ 0) (hdet' : (g' (φ y)).det ≠ 0) :
    scalarCurv (pullbackMetric φ g') y = scalarCurv g' (φ y) := by
  set J := jacMat φ y
  set G := g' (φ y)
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hJK : ∀ a r : Fin 4, ∑ j : Fin 4, J a j * J⁻¹ j r =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) a r := fun a r => by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.mul_nonsing_inv J hJu) a) r
  have hinv_entry : ∀ j k : Fin 4,
      (pullbackMetric φ g' y)⁻¹ j k =
        ∑ r : Fin 4, ∑ s : Fin 4, J⁻¹ j r * G⁻¹ r s * J⁻¹ k s := by
    intro j k
    rw [pullbackMetric_inv hJ hdet', Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold scalarCurv
  simp_rw [hinv_entry, pullback_ricci hφ_ev hg'_ev hsym' hJ hdet']
  calc ∑ j : Fin 4, ∑ k : Fin 4,
        (∑ r : Fin 4, ∑ s : Fin 4, J⁻¹ j r * G⁻¹ r s * J⁻¹ k s) *
        (∑ b : Fin 4, ∑ c : Fin 4, J b j * J c k * ricci g' b c (φ y))
      = ∑ j : Fin 4, ∑ k : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          G⁻¹ r s * ((J b j * J⁻¹ j r) * (J c k * J⁻¹ k s) * ricci g' b c (φ y)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ r : Fin 4, ∑ s : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          G⁻¹ r s * ((J b j * J⁻¹ j r) * (J c k * J⁻¹ k s) * ricci g' b c (φ y)) := by
          -- (j, k, r, s, b, c) → (r, s, b, c, j, k)
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = ∑ r : Fin 4, ∑ s : Fin 4, G⁻¹ r s *
          ∑ b : Fin 4, ∑ c : Fin 4,
            (∑ j : Fin 4, J b j * J⁻¹ j r) * (∑ k : Fin 4, J c k * J⁻¹ k s) *
              ricci g' b c (φ y) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ r : Fin 4, ∑ s : Fin 4, G⁻¹ r s * ricci g' r s (φ y) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          congr 1
          simp_rw [hJK, mul_assoc]
          have h1 : ∀ b : Fin 4,
              ∑ c : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) b r *
                ((1 : Matrix (Fin 4) (Fin 4) ℝ) c s * ricci g' b c (φ y)) =
              (1 : Matrix (Fin 4) (Fin 4) ℝ) b r * ricci g' b s (φ y) := fun b => by
            rw [← Finset.mul_sum, sum_one_mul' (fun c => ricci g' b c (φ y)) s]
          simp_rw [h1]
          exact sum_one_mul' (fun b => ricci g' b s (φ y)) r

end PullbackLaws

section NormalCoordinatesAndSolitonPDE

private lemma inv_symm_of_symm {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ i j, A i j = A j i) (i j : Fin 4) :
    A⁻¹ i j = A⁻¹ j i := by
  have hAt : Aᵀ = A := by ext a b; exact hsym b a
  have h1 : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun h1 j) i

private lemma partialDeriv_metric_eq_christoffel {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0) (l i j : Fin 4) :
    partialDeriv (fun z => g z i j) l y =
      ∑ m : Fin 4, (g y m j * christoffel g m l i y + g y i m * christoffel g m l j y) := by
  have hgu : IsUnit (g y).det := isUnit_iff_ne_zero.mpr hdet
  have hgg : ∀ a b : Fin 4, ∑ m : Fin 4, g y a m * (g y)⁻¹ m b =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := fun a b => by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.mul_nonsing_inv (g y) hgu) a) b
  have hterm : ∀ a b c : Fin 4,
      ∑ m : Fin 4, g y a m * christoffel g m b c y =
        (1 / 2 : ℝ) * (partialDeriv (fun z => g z c a) b y +
          partialDeriv (fun z => g z b a) c y - partialDeriv (fun z => g z b c) a y) := by
    intro a b c
    unfold christoffel
    calc ∑ m : Fin 4, g y a m * ((1 / 2 : ℝ) * ∑ r : Fin 4, (g y)⁻¹ m r *
            (partialDeriv (fun z => g z c r) b y + partialDeriv (fun z => g z b r) c y -
             partialDeriv (fun z => g z b c) r y))
        = (1 / 2 : ℝ) * ∑ r : Fin 4, (∑ m : Fin 4, g y a m * (g y)⁻¹ m r) *
            (partialDeriv (fun z => g z c r) b y + partialDeriv (fun z => g z b r) c y -
             partialDeriv (fun z => g z b c) r y) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = (1 / 2 : ℝ) * (partialDeriv (fun z => g z c a) b y +
            partialDeriv (fun z => g z b a) c y - partialDeriv (fun z => g z b c) a y) := by
            congr 1
            simp_rw [hgg]
            exact sum_one_mul (fun r => partialDeriv (fun z => g z c r) b y +
              partialDeriv (fun z => g z b r) c y - partialDeriv (fun z => g z b c) r y) a
  have hs1 : ∑ m : Fin 4, g y m j * christoffel g m l i y =
      ∑ m : Fin 4, g y j m * christoffel g m l i y :=
    Finset.sum_congr rfl fun m _ => by rw [hsym y m j]
  rw [Finset.sum_add_distrib, hs1, hterm j l i, hterm i l j]
  have hf1 : (fun z => g z l i) = (fun z => g z i l) := by ext z; exact hsym z l i
  have hf2 : (fun z => g z l j) = (fun z => g z j l) := by ext z; exact hsym z l j
  have hf3 : (fun z => g z j i) = (fun z => g z i j) := by ext z; exact hsym z j i
  rw [hf1, hf2, hf3]
  ring

private lemma partialDeriv_metric_zero_of_christoffel_zero
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0) (l i j : Fin 4) :
    partialDeriv (fun z => g z i j) l y = 0 := by
  rw [partialDeriv_metric_eq_christoffel hsym hdet l i j]
  simp [hG0]

private lemma partialDeriv_inv_zero_of_christoffel_zero
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0) (l i j : Fin 4) :
    partialDeriv (fun z => (g z)⁻¹ i j) l y = 0 := by
  rw [partialDeriv_matrix_inv hg hdet l i j]
  simp [partialDeriv_metric_zero_of_christoffel_zero hsym hdet hG0]

private lemma partialDeriv_mul_of_left_deriv_zero {u v : Model4 → ℝ} {y : Model4} {a : Fin 4}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y)
    (hdu : partialDeriv u a y = 0) :
    partialDeriv (fun z => u z * v z) a y = u y * partialDeriv v a y := by
  rw [partialDeriv_mul hu hv a, hdu]
  ring

private lemma partialDeriv2_mul_of_vanish {u v : Model4 → ℝ} {y : Model4} {a b : Fin 4}
    (hu : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ u z) (hv : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ v z)
    (hv0 : v y = 0) (hdua : partialDeriv u a y = 0) (hdub : partialDeriv u b y = 0) :
    partialDeriv (partialDeriv (fun z => u z * v z) b) a y =
      u y * partialDeriv (partialDeriv v b) a y := by
  have h1st : partialDeriv (fun z => u z * v z) b =ᶠ[𝓝 y]
      fun z => partialDeriv u b z * v z + u z * partialDeriv v b z := by
    filter_upwards [hu, hv] with z hzu hzv
    exact partialDeriv_mul (contDiffAt_infty_diff hzu) (contDiffAt_infty_diff hzv) b
  rw [partialDeriv_congr h1st a]
  have hu0 := hu.self_of_nhds
  have hv0' := hv.self_of_nhds
  have hd1 : DifferentiableAt ℝ (fun z => partialDeriv u b z * v z) y :=
    (contDiffAt_infty_diff (partialDeriv_contDiffAt hu0 b)).fun_mul (contDiffAt_infty_diff hv0')
  have hd2 : DifferentiableAt ℝ (fun z => u z * partialDeriv v b z) y :=
    (contDiffAt_infty_diff hu0).fun_mul (contDiffAt_infty_diff (partialDeriv_contDiffAt hv0' b))
  rw [partialDeriv_add hd1 hd2 a,
      partialDeriv_mul (contDiffAt_infty_diff (partialDeriv_contDiffAt hu0 b))
        (contDiffAt_infty_diff hv0') a,
      partialDeriv_mul (contDiffAt_infty_diff hu0)
        (contDiffAt_infty_diff (partialDeriv_contDiffAt hv0' b)) a,
      hv0, hdua, hdub]
  ring

private lemma partialDeriv_christoffel_of_zero {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0) (a k i j : Fin 4) :
    partialDeriv (christoffel g k i j) a y =
      (1 / 2 : ℝ) * ∑ l : Fin 4, (g y)⁻¹ k l *
        (partialDeriv (partialDeriv (fun z => g z j l) i) a y +
         partialDeriv (partialDeriv (fun z => g z i l) j) a y -
         partialDeriv (partialDeriv (fun z => g z i j) l) a y) := by
  unfold christoffel
  have hBdiff : ∀ l : Fin 4, DifferentiableAt ℝ
      (fun z => partialDeriv (fun w => g w j l) i z +
        partialDeriv (fun w => g w i l) j z - partialDeriv (fun w => g w i j) l z) y := fun l =>
    ((contDiffAt_infty_diff (partialDeriv_contDiffAt (hg j l) i)).add
      (contDiffAt_infty_diff (partialDeriv_contDiffAt (hg i l) j))).sub
      (contDiffAt_infty_diff (partialDeriv_contDiffAt (hg i j) l))
  have htdiff : ∀ l : Fin 4, DifferentiableAt ℝ
      (fun z => (g z)⁻¹ k l *
        (partialDeriv (fun w => g w j l) i z +
         partialDeriv (fun w => g w i l) j z -
         partialDeriv (fun w => g w i j) l z)) y := fun l =>
    (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet k l)).fun_mul (hBdiff l)
  rw [partialDeriv_const_mul (DifferentiableAt.fun_sum fun l _ => htdiff l),
      partialDeriv_sum Finset.univ
        (fun l z => (g z)⁻¹ k l *
          (partialDeriv (fun w => g w j l) i z +
           partialDeriv (fun w => g w i l) j z -
           partialDeriv (fun w => g w i j) l z))
        (fun l _ => htdiff l) a]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [partialDeriv_mul_of_left_deriv_zero
        (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet k l)) (hBdiff l)
        (partialDeriv_inv_zero_of_christoffel_zero hg hsym hdet hG0 a k l)]
  congr 1
  have hd1 := contDiffAt_infty_diff (partialDeriv_contDiffAt (hg j l) i)
  have hd2 := contDiffAt_infty_diff (partialDeriv_contDiffAt (hg i l) j)
  have hd3 := contDiffAt_infty_diff (partialDeriv_contDiffAt (hg i j) l)
  rw [partialDeriv_sub (hd1.fun_add hd2) hd3 a, partialDeriv_add hd1 hd2 a]

private lemma partialDeriv2_christoffel_of_zero {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0) (a b k i j : Fin 4) :
    partialDeriv (partialDeriv (christoffel g k i j) b) a y =
      (1 / 2 : ℝ) * ∑ l : Fin 4, (g y)⁻¹ k l *
        (partialDeriv (partialDeriv (partialDeriv (fun z => g z j l) i) b) a y +
         partialDeriv (partialDeriv (partialDeriv (fun z => g z i l) j) b) a y -
         partialDeriv (partialDeriv (partialDeriv (fun z => g z i j) l) b) a y) := by
  have hg := hg_ev.self_of_nhds
  have hdet_ev : ∀ᶠ z in 𝓝 y, (g z).det ≠ 0 :=
    (contDiffAt_det hg).continuousAt.eventually_ne hdet
  have hinv_ev : ∀ l : Fin 4, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (fun w => (g w)⁻¹ k l) z := fun l => by
    filter_upwards [hg_ev, hdet_ev] with z hzg hzdet
    exact contDiffAt_matrix_inv hzg hzdet k l
  have hB_ev : ∀ l : Fin 4, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞
      (fun w => partialDeriv (fun v => g v j l) i w +
        partialDeriv (fun v => g v i l) j w - partialDeriv (fun v => g v i j) l w) z := fun l => by
    filter_upwards [hg_ev] with z hzg
    exact ((partialDeriv_contDiffAt (hzg j l) i).add
      (partialDeriv_contDiffAt (hzg i l) j)).sub (partialDeriv_contDiffAt (hzg i j) l)
  have h1st : partialDeriv (christoffel g k i j) b =ᶠ[𝓝 y]
      fun z => (1 / 2 : ℝ) * ∑ l : Fin 4,
        partialDeriv (fun w => (g w)⁻¹ k l *
          (partialDeriv (fun v => g v j l) i w +
           partialDeriv (fun v => g v i l) j w -
           partialDeriv (fun v => g v i j) l w)) b z := by
    filter_upwards [hg_ev, hdet_ev] with z hzg hzdet
    unfold christoffel
    have htd : ∀ l : Fin 4, DifferentiableAt ℝ
        (fun w => (g w)⁻¹ k l *
          (partialDeriv (fun v => g v j l) i w +
           partialDeriv (fun v => g v i l) j w -
           partialDeriv (fun v => g v i j) l w)) z := fun l =>
      (contDiffAt_infty_diff (contDiffAt_matrix_inv hzg hzdet k l)).fun_mul
        (((contDiffAt_infty_diff (partialDeriv_contDiffAt (hzg j l) i)).fun_add
          (contDiffAt_infty_diff (partialDeriv_contDiffAt (hzg i l) j))).fun_sub
          (contDiffAt_infty_diff (partialDeriv_contDiffAt (hzg i j) l)))
    rw [partialDeriv_const_mul (DifferentiableAt.fun_sum fun l _ => htd l),
        partialDeriv_sum Finset.univ
          (fun l w => (g w)⁻¹ k l *
            (partialDeriv (fun v => g v j l) i w +
             partialDeriv (fun v => g v i l) j w -
             partialDeriv (fun v => g v i j) l w))
          (fun l _ => htd l) b]
  rw [partialDeriv_congr h1st a]
  have htd2 : ∀ l : Fin 4, DifferentiableAt ℝ
      (partialDeriv (fun w => (g w)⁻¹ k l *
        (partialDeriv (fun v => g v j l) i w +
         partialDeriv (fun v => g v i l) j w -
         partialDeriv (fun v => g v i j) l w)) b) y := fun l =>
    contDiffAt_infty_diff (partialDeriv_contDiffAt
      ((hinv_ev l).self_of_nhds.mul (hB_ev l).self_of_nhds) b)
  rw [partialDeriv_const_mul (DifferentiableAt.fun_sum fun l _ => htd2 l),
      partialDeriv_sum Finset.univ
        (fun l z => partialDeriv (fun w => (g w)⁻¹ k l *
          (partialDeriv (fun v => g v j l) i w +
           partialDeriv (fun v => g v i l) j w -
           partialDeriv (fun v => g v i j) l w)) b z)
        (fun l _ => htd2 l) a]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hB0 : partialDeriv (fun v => g v j l) i y +
      partialDeriv (fun v => g v i l) j y -
      partialDeriv (fun v => g v i j) l y = 0 := by
    simp [partialDeriv_metric_zero_of_christoffel_zero hsym hdet hG0]
  rw [partialDeriv2_mul_of_vanish (hinv_ev l) (hB_ev l) hB0
        (partialDeriv_inv_zero_of_christoffel_zero hg hsym hdet hG0 a k l)
        (partialDeriv_inv_zero_of_christoffel_zero hg hsym hdet hG0 b k l)]
  congr 1
  have hB_b : partialDeriv
      (fun w => partialDeriv (fun v => g v j l) i w +
        partialDeriv (fun v => g v i l) j w - partialDeriv (fun v => g v i j) l w) b =ᶠ[𝓝 y]
      fun z => partialDeriv (partialDeriv (fun v => g v j l) i) b z +
        partialDeriv (partialDeriv (fun v => g v i l) j) b z -
        partialDeriv (partialDeriv (fun v => g v i j) l) b z := by
    filter_upwards [hg_ev] with z hzg
    have hd1 := contDiffAt_infty_diff (partialDeriv_contDiffAt (hzg j l) i)
    have hd2 := contDiffAt_infty_diff (partialDeriv_contDiffAt (hzg i l) j)
    have hd3 := contDiffAt_infty_diff (partialDeriv_contDiffAt (hzg i j) l)
    rw [partialDeriv_sub (hd1.fun_add hd2) hd3 b, partialDeriv_add hd1 hd2 b]
  rw [partialDeriv_congr hB_b a]
  have hd1 := contDiffAt_infty_diff (partialDeriv_contDiffAt (partialDeriv_contDiffAt (hg j l) i) b)
  have hd2 := contDiffAt_infty_diff (partialDeriv_contDiffAt (partialDeriv_contDiffAt (hg i l) j) b)
  have hd3 := contDiffAt_infty_diff (partialDeriv_contDiffAt (partialDeriv_contDiffAt (hg i j) l) b)
  rw [partialDeriv_sub (hd1.fun_add hd2) hd3 a, partialDeriv_add hd1 hd2 a]

private lemma partialDeriv_ricci_of_christoffel_zero
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) y) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0) (a j k : Fin 4) :
    partialDeriv (ricci g j k) a y =
      ∑ i : Fin 4,
        (partialDeriv (partialDeriv (christoffel g i j k) i) a y -
         partialDeriv (partialDeriv (christoffel g i i k) j) a y) := by
  unfold ricci riemann
  have hGdiff : ∀ p q r, DifferentiableAt ℝ (christoffel g p q r) y := fun p q r =>
    contDiffAt_infty_diff (christoffel_contDiffAt hg hdet p q r)
  have hterm : ∀ i : Fin 4, DifferentiableAt ℝ
      (fun z => partialDeriv (christoffel g i j k) i z -
        partialDeriv (christoffel g i i k) j z +
        ∑ m : Fin 4, (christoffel g i i m z * christoffel g m j k z -
          christoffel g i j m z * christoffel g m i k z)) y := fun i =>
    ((contDiffAt_infty_diff (partialDeriv_contDiffAt (christoffel_contDiffAt hg hdet i j k) i)).fun_sub
      (contDiffAt_infty_diff (partialDeriv_contDiffAt (christoffel_contDiffAt hg hdet i i k) j))).fun_add
      (DifferentiableAt.fun_sum fun m _ =>
        ((hGdiff i i m).fun_mul (hGdiff m j k)).fun_sub ((hGdiff i j m).fun_mul (hGdiff m i k)))
  rw [partialDeriv_sum Finset.univ
    (fun i z => partialDeriv (christoffel g i j k) i z -
      partialDeriv (christoffel g i i k) j z +
      ∑ m : Fin 4, (christoffel g i i m z * christoffel g m j k z -
        christoffel g i j m z * christoffel g m i k z))
    (fun i _ => hterm i) a]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd1 := contDiffAt_infty_diff (partialDeriv_contDiffAt (christoffel_contDiffAt hg hdet i j k) i)
  have hd2 := contDiffAt_infty_diff (partialDeriv_contDiffAt (christoffel_contDiffAt hg hdet i i k) j)
  have hdq : ∀ m : Fin 4, DifferentiableAt ℝ
      (fun z => christoffel g i i m z * christoffel g m j k z -
        christoffel g i j m z * christoffel g m i k z) y := fun m =>
    ((hGdiff i i m).fun_mul (hGdiff m j k)).fun_sub ((hGdiff i j m).fun_mul (hGdiff m i k))
  rw [partialDeriv_add (hd1.fun_sub hd2) (DifferentiableAt.fun_sum fun m _ => hdq m) a,
      partialDeriv_sub hd1 hd2 a,
      partialDeriv_sum Finset.univ
        (fun m z => christoffel g i i m z * christoffel g m j k z -
          christoffel g i j m z * christoffel g m i k z)
        (fun m _ => hdq m) a]
  have hzero : ∑ m : Fin 4, partialDeriv
      (fun z => christoffel g i i m z * christoffel g m j k z -
        christoffel g i j m z * christoffel g m i k z) a y = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [partialDeriv_sub ((hGdiff i i m).fun_mul (hGdiff m j k))
          ((hGdiff i j m).fun_mul (hGdiff m i k)) a,
        partialDeriv_mul (hGdiff i i m) (hGdiff m j k) a,
        partialDeriv_mul (hGdiff i j m) (hGdiff m i k) a]
    simp [hG0]
  rw [hzero, add_zero]

private lemma partialDeriv3_comm12 {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y) (a b c : Fin 4) :
    partialDeriv (partialDeriv (partialDeriv φ c) b) a y =
      partialDeriv (partialDeriv (partialDeriv φ c) a) b y :=
  partialDeriv_comm (contDiffAt_infty_to_two (partialDeriv_contDiffAt hφ c)) a b

private lemma partialDeriv3_comm23 {φ : Model4 → ℝ} {y : Model4}
    (hφ_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ φ z) (a b c : Fin 4) :
    partialDeriv (partialDeriv (partialDeriv φ c) b) a y =
      partialDeriv (partialDeriv (partialDeriv φ b) c) a y := by
  have heq : partialDeriv (partialDeriv φ c) b =ᶠ[𝓝 y] partialDeriv (partialDeriv φ b) c := by
    filter_upwards [hφ_ev] with z hzf
    exact partialDeriv_comm (contDiffAt_infty_to_two hzf) b c
  exact partialDeriv_congr heq a

private lemma bianchi_of_christoffel_zero
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0) (i : Fin 4) :
    2 * ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * partialDeriv (ricci g i k) j y =
      partialDeriv (scalarCurv g) i y := by
  have hg := hg_ev.self_of_nhds
  have hgsym_inv : ∀ a b, (g y)⁻¹ a b = (g y)⁻¹ b a := inv_symm_of_symm (hsym y)
  -- Helper: third derivative of g_{pq}
  let D3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c p q =>
    partialDeriv (partialDeriv (partialDeriv (fun z => g z p q) c) b) a y
  have hD3_pq : ∀ a b c p q, D3 a b c p q = D3 a b c q p := fun a b c p q => by
    show partialDeriv (partialDeriv (partialDeriv (fun z => g z p q) c) b) a y =
      partialDeriv (partialDeriv (partialDeriv (fun z => g z q p) c) b) a y
    have hfun : (fun z => g z p q) = (fun z => g z q p) := by ext z; exact hsym z p q
    rw [hfun]
  have hD3_12 : ∀ a b c p q, D3 a b c p q = D3 b a c p q := fun a b c p q =>
    partialDeriv3_comm12 (hg p q) a b c
  have hD3_23 : ∀ a b c p q, D3 a b c p q = D3 a c b p q := fun a b c p q => by
    have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (fun w => g w p q) z := by
      filter_upwards [hg_ev] with z hzg; exact hzg p q
    exact partialDeriv3_comm23 hev a b c
  have hD3_13 : ∀ a b c p q, D3 a b c p q = D3 c b a p q := fun a b c p q => by
    rw [hD3_12 a b c, hD3_23 b a c, hD3_12 b c a]
  -- Formula for partialDeriv (ricci g r s) a y in terms of D3
  have hdRic : ∀ a r s : Fin 4,
      partialDeriv (ricci g r s) a y =
        (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4, (g y)⁻¹ m l *
          (D3 a m s r l - D3 a m l r s - D3 a r s m l + D3 a r l m s) := by
    intro a r s
    rw [partialDeriv_ricci_of_christoffel_zero hg hdet hG0 a r s]
    have hstep : ∀ m : Fin 4,
        partialDeriv (partialDeriv (christoffel g m r s) m) a y -
        partialDeriv (partialDeriv (christoffel g m m s) r) a y =
        (1 / 2 : ℝ) * ∑ l : Fin 4, (g y)⁻¹ m l *
          (D3 a m s r l - D3 a m l r s - D3 a r s m l + D3 a r l m s) := by
      intro m
      rw [partialDeriv2_christoffel_of_zero hg_ev hsym hdet hG0 a m m r s,
          partialDeriv2_christoffel_of_zero hg_ev hsym hdet hG0 a r m m s]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_sub]
      congr 1
      have h1 : D3 a m r s l = D3 a r m s l := hD3_23 a m r s l
      show (D3 a m r s l + D3 a m s r l - D3 a m l r s) -
           (D3 a r m s l + D3 a r s m l - D3 a r l m s) =
           D3 a m s r l - D3 a m l r s - D3 a r s m l + D3 a r l m s
      linarith
    simp_rw [hstep, ← Finset.mul_sum]
  -- Simplify RHS = partialDeriv (scalarCurv g) i y
  have hrhs : partialDeriv (scalarCurv g) i y =
      ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * partialDeriv (ricci g j k) i y := by
    unfold scalarCurv
    have htd : ∀ j k : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ j k * ricci g j k z) y :=
      fun j k => (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet j k)).fun_mul
        (contDiffAt_infty_diff (ricci_contDiffAt hg hdet j k))
    rw [partialDeriv_sum Finset.univ
          (fun j z => ∑ k : Fin 4, (g z)⁻¹ j k * ricci g j k z)
          (fun j _ => DifferentiableAt.fun_sum fun k _ => htd j k) i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_sum Finset.univ
          (fun k z => (g z)⁻¹ j k * ricci g j k z) (fun k _ => htd j k) i]
    refine Finset.sum_congr rfl fun k _ =>
      partialDeriv_mul_of_left_deriv_zero
        (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet j k))
        (contDiffAt_infty_diff (ricci_contDiffAt hg hdet j k))
        (partialDeriv_inv_zero_of_christoffel_zero hg hsym hdet hG0 i j k)
  rw [hrhs]
  simp_rw [hdRic]
  -- Compute LHS = ∑ j k m l, g^{jk} g^{ml} (D3 j m k i l - D3 j m l i k - D3 j i k m l + D3 j i l m k)
  have hlhs_eq :
      2 * ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
        ((1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4, (g y)⁻¹ m l *
          (D3 j m k i l - D3 j m l i k - D3 j i k m l + D3 j i l m k)) =
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
        (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 i j l m k - D3 i j k m l) := by
    have h1 :
        2 * ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ((1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4, (g y)⁻¹ m l *
            (D3 j m k i l - D3 j m l i k - D3 j i k m l + D3 j i l m k)) =
        ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l *
            (D3 j m k i l - D3 j m l i k - D3 j i k m l + D3 j i l m k) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h1]
    have hcancel :
        ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 j m k i l - D3 j m l i k) = 0 := by
      have hswap :
          ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
            (g y)⁻¹ j k * (g y)⁻¹ m l * D3 j m l i k =
          ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
            (g y)⁻¹ j k * (g y)⁻¹ m l * D3 j m k i l := by
        -- Swap (j, k) ↔ (m, l)
        conv_lhs =>
          arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs =>
          arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by
            rw [hD3_12 j m l i k]; ring
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hrest :
        ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (-D3 j i k m l + D3 j i l m k) =
        ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 i j l m k - D3 i j k m l) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hD3_12 j i k m l, hD3_12 j i l m k]; ring
    have hsplit :
        ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l *
            (D3 j m k i l - D3 j m l i k - D3 j i k m l + D3 j i l m k) =
        (∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 j m k i l - D3 j m l i k)) +
        (∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (-D3 j i k m l + D3 j i l m k)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit, hcancel, zero_add, hrest]
  -- Compute RHS = (1/2) ∑ j k m l, g^{jk} g^{ml} (D3 i m k j l - D3 i m l j k - D3 i j k m l + D3 i j l m k)
  have hrhs_eq :
      ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
        ((1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4, (g y)⁻¹ m l *
          (D3 i m k j l - D3 i m l j k - D3 i j k m l + D3 i j l m k)) =
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
        (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 i j l m k - D3 i j k m l) := by
    have h1 :
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ((1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4, (g y)⁻¹ m l *
            (D3 i m k j l - D3 i m l j k - D3 i j k m l + D3 i j l m k)) =
        (1 / 2 : ℝ) * (∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 i m k j l - D3 i m l j k) +
         ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 i j l m k - D3 i j k m l)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hpair :
        ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 i m k j l - D3 i m l j k) =
        ∑ j : Fin 4, ∑ k : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4,
          (g y)⁻¹ j k * (g y)⁻¹ m l * (D3 i j l m k - D3 i j k m l) := by
      conv_lhs =>
        arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      conv_lhs =>
        arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by
          rw [hD3_pq i m l j k, hD3_pq i m k j l, hD3_23 i m k l j, hD3_23 i m l k j]
          ring
    rw [h1, hpair]
    ring
  rw [hlhs_eq, hrhs_eq]

private lemma ricci_identity_of_christoffel_zero
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {u : Model4 → ℝ} {y : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0)
    (hu_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ u z) (i : Fin 4) :
    ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * partialDeriv (covHess g u i k) j y -
      partialDeriv (laplacian g u) i y =
    ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * ricci g i m y * partialDeriv u l y := by
  have hg := hg_ev.self_of_nhds
  have hu := hu_ev.self_of_nhds
  have hgsym_inv : ∀ a b, (g y)⁻¹ a b = (g y)⁻¹ b a := inv_symm_of_symm (hsym y)
  have hdHess : ∀ a r s : Fin 4,
      partialDeriv (covHess g u r s) a y =
        partialDeriv (partialDeriv (partialDeriv u s) r) a y -
        ∑ l : Fin 4, partialDeriv (christoffel g l r s) a y * partialDeriv u l y := by
    intro a r s
    unfold covHess
    have hd1 := contDiffAt_infty_diff (partialDeriv_contDiffAt (partialDeriv_contDiffAt hu s) r)
    have htd : ∀ l : Fin 4, DifferentiableAt ℝ
        (fun z => christoffel g l r s z * partialDeriv u l z) y := fun l =>
      (contDiffAt_infty_diff (christoffel_contDiffAt hg hdet l r s)).fun_mul
        (contDiffAt_infty_diff (partialDeriv_contDiffAt hu l))
    rw [partialDeriv_sub hd1 (DifferentiableAt.fun_sum fun l _ => htd l) a,
        partialDeriv_sum Finset.univ
          (fun l z => christoffel g l r s z * partialDeriv u l z) (fun l _ => htd l) a]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [partialDeriv_mul (contDiffAt_infty_diff (christoffel_contDiffAt hg hdet l r s))
          (contDiffAt_infty_diff (partialDeriv_contDiffAt hu l)) a, hG0 l r s, zero_mul, add_zero]
  have hdLap : partialDeriv (laplacian g u) i y =
      ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * partialDeriv (covHess g u j k) i y := by
    unfold laplacian
    have hcov_diff : ∀ j k : Fin 4, ContDiffAt ℝ ∞ (covHess g u j k) y := fun j k =>
      (partialDeriv_contDiffAt (partialDeriv_contDiffAt hu k) j).sub
        (ContDiffAt.sum fun l _ =>
          (christoffel_contDiffAt hg hdet l j k).mul (partialDeriv_contDiffAt hu l))
    have htd : ∀ j k : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ j k * covHess g u j k z) y :=
      fun j k => (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet j k)).fun_mul
        (contDiffAt_infty_diff (hcov_diff j k))
    rw [partialDeriv_sum Finset.univ
          (fun j z => ∑ k : Fin 4, (g z)⁻¹ j k * covHess g u j k z)
          (fun j _ => DifferentiableAt.fun_sum fun k _ => htd j k) i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_sum Finset.univ
          (fun k z => (g z)⁻¹ j k * covHess g u j k z) (fun k _ => htd j k) i]
    refine Finset.sum_congr rfl fun k _ =>
      partialDeriv_mul_of_left_deriv_zero
        (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet j k))
        (contDiffAt_infty_diff (hcov_diff j k))
        (partialDeriv_inv_zero_of_christoffel_zero hg hsym hdet hG0 i j k)
  rw [hdLap]
  simp_rw [hdHess]
  -- Cancel the 3rd derivatives of u using Schwarz symmetry
  have hlhs_simp :
      ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
        (partialDeriv (partialDeriv (partialDeriv u k) i) j y -
          ∑ l : Fin 4, partialDeriv (christoffel g l i k) j y * partialDeriv u l y) -
      ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
        (partialDeriv (partialDeriv (partialDeriv u k) j) i y -
          ∑ l : Fin 4, partialDeriv (christoffel g l j k) i y * partialDeriv u l y) =
      ∑ l : Fin 4, (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
        (partialDeriv (christoffel g l j k) i y - partialDeriv (christoffel g l i k) j y)) *
        partialDeriv u l y := by
    have hcomm_u : ∀ j k : Fin 4,
        partialDeriv (partialDeriv (partialDeriv u k) i) j y =
        partialDeriv (partialDeriv (partialDeriv u k) j) i y := fun j k =>
      partialDeriv3_comm12 hu j i k
    have hre :
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          (∑ l : Fin 4, partialDeriv (christoffel g l j k) i y * partialDeriv u l y) -
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          (∑ l : Fin 4, partialDeriv (christoffel g l i k) j y * partialDeriv u l y) =
        ∑ l : Fin 4, (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          (partialDeriv (christoffel g l j k) i y - partialDeriv (christoffel g l i k) j y)) *
          partialDeriv u l y := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hA :
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          (partialDeriv (partialDeriv (partialDeriv u k) i) j y -
            ∑ l : Fin 4, partialDeriv (christoffel g l i k) j y * partialDeriv u l y) =
        (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          partialDeriv (partialDeriv (partialDeriv u k) j) i y) -
        (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ∑ l : Fin 4, partialDeriv (christoffel g l i k) j y * partialDeriv u l y) := by
      simp_rw [hcomm_u, mul_sub, Finset.sum_sub_distrib]
    have hB :
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          (partialDeriv (partialDeriv (partialDeriv u k) j) i y -
            ∑ l : Fin 4, partialDeriv (christoffel g l j k) i y * partialDeriv u l y) =
        (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          partialDeriv (partialDeriv (partialDeriv u k) j) i y) -
        (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ∑ l : Fin 4, partialDeriv (christoffel g l j k) i y * partialDeriv u l y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hA, hB]
    have hsub :
        (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          partialDeriv (partialDeriv (partialDeriv u k) j) i y -
         ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ∑ l : Fin 4, partialDeriv (christoffel g l i k) j y * partialDeriv u l y) -
        (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          partialDeriv (partialDeriv (partialDeriv u k) j) i y -
         ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ∑ l : Fin 4, partialDeriv (christoffel g l j k) i y * partialDeriv u l y) =
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ∑ l : Fin 4, partialDeriv (christoffel g l j k) i y * partialDeriv u l y -
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          ∑ l : Fin 4, partialDeriv (christoffel g l i k) j y * partialDeriv u l y := by ring
    rw [hsub, hre]
  rw [hlhs_simp]
  have hcoeff : ∀ l : Fin 4,
      ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
        (partialDeriv (christoffel g l j k) i y - partialDeriv (christoffel g l i k) j y) =
      ∑ m : Fin 4, (g y)⁻¹ l m * ricci g i m y := by
    intro l
    let D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b p q =>
      partialDeriv (partialDeriv (fun z => g z p q) b) a y
    have hD2_ab : ∀ a b p q, D2 a b p q = D2 b a p q := fun a b p q =>
      partialDeriv_comm (contDiffAt_infty_to_two (hg p q)) a b
    have hL :
        ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
          (partialDeriv (christoffel g l j k) i y - partialDeriv (christoffel g l i k) j y) =
        (1 / 2 : ℝ) * ∑ m : Fin 4, (g y)⁻¹ l m *
          ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
            (D2 i k j m - D2 i m j k - D2 j k i m + D2 j m i k) := by
      have hsub : ∀ j k : Fin 4,
          partialDeriv (christoffel g l j k) i y - partialDeriv (christoffel g l i k) j y =
          (1 / 2 : ℝ) * ∑ m : Fin 4, (g y)⁻¹ l m *
            (D2 i k j m - D2 i m j k - D2 j k i m + D2 j m i k) := fun j k => by
        rw [partialDeriv_christoffel_of_zero hg hsym hdet hG0 i l j k,
            partialDeriv_christoffel_of_zero hg hsym hdet hG0 j l i k]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_sub]
        congr 1
        have h1 : D2 j i k m = D2 i j k m := hD2_ab j i k m
        show (D2 i j k m + D2 i k j m - D2 i m j k) -
             (D2 j i k m + D2 j k i m - D2 j m i k) = _
        linarith
      simp_rw [hsub, Finset.mul_sum]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hR :
        ∑ m : Fin 4, (g y)⁻¹ l m * ricci g i m y =
        (1 / 2 : ℝ) * ∑ m : Fin 4, (g y)⁻¹ l m *
          ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
            (D2 i k j m - D2 i m j k - D2 j k i m + D2 j m i k) := by
      have hric0 : ∀ m : Fin 4,
          ricci g i m y = (1 / 2 : ℝ) * ∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k *
            (D2 i k j m - D2 i m j k - D2 j k i m + D2 j m i k) := fun m => by
        unfold ricci riemann
        have hq0 : ∀ j : Fin 4,
            ∑ r : Fin 4, (christoffel g j j r y * christoffel g r i m y -
              christoffel g j i r y * christoffel g r j m y) = 0 := fun j => by
          simp [hG0]
        simp_rw [hq0, add_zero]
        have hsub : ∀ j : Fin 4,
            partialDeriv (christoffel g j i m) j y - partialDeriv (christoffel g j j m) i y =
            (1 / 2 : ℝ) * ∑ k : Fin 4, (g y)⁻¹ j k *
              (D2 i k j m - D2 i m j k - D2 j k i m + D2 j m i k) := fun j => by
          rw [partialDeriv_christoffel_of_zero hg hsym hdet hG0 j j i m,
              partialDeriv_christoffel_of_zero hg hsym hdet hG0 i j j m]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_sub]
          congr 1
          have h1 : D2 j i m k = D2 i j m k := hD2_ab j i m k
          show (D2 j i m k + D2 j m i k - D2 j k i m) -
               (D2 i j m k + D2 i m j k - D2 i k j m) = _
          linarith
        simp_rw [hsub, ← Finset.mul_sum]
      simp_rw [hric0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hL, hR]
  simp_rw [hcoeff, Finset.sum_mul]

/-- Explicit quadratic normal coordinate chart centered at `y₀` for a metric `g`. -/
private noncomputable def normalCoords (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (y₀ x : Model4) : Model4 :=
  WithLp.toLp 2 fun k : Fin 4 =>
    y₀.ofLp k + x.ofLp k -
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, christoffel g k a b y₀ * x.ofLp a * x.ofLp b

private lemma normalCoords_zero (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ) (y₀ : Model4) :
    normalCoords g y₀ 0 = y₀ := by
  ext k
  simp [normalCoords]

private lemma normalCoords_contDiff (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ) (y₀ : Model4) :
    ContDiff ℝ ∞ (normalCoords g y₀) := by
  rw [contDiff_piLp]
  intro k
  change ContDiff ℝ ∞ fun x : Model4 =>
    y₀.ofLp k + x.ofLp k -
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, christoffel g k a b y₀ * x.ofLp a * x.ofLp b
  have hproj : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Model4 => x.ofLp i) := fun i =>
    (EuclideanSpace.proj i : Model4 →L[ℝ] ℝ).contDiff
  refine (contDiff_const.add (hproj k)).sub (contDiff_const.mul ?_)
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
  exact (contDiff_const.mul (hproj a)).mul (hproj b)

private lemma partialDeriv_ofLp_coord (k i : Fin 4) (x : Model4) :
    partialDeriv (fun z : Model4 => z.ofLp k) i x =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) k i := by
  have h : (fun z : Model4 => z.ofLp k) = (EuclideanSpace.proj k : Model4 →L[ℝ] ℝ) := rfl
  unfold partialDeriv
  rw [h, ContinuousLinearMap.fderiv]
  change (basisVec i).ofLp k = _
  rw [basisVec_ofLp, Matrix.one_apply]

private lemma jacMat_normalCoords (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : ∀ z i j, g z i j = g z j i) (y₀ x : Model4) (k i : Fin 4) :
    jacMat (normalCoords g y₀) x k i =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) k i -
        ∑ b : Fin 4, christoffel g k i b y₀ * x.ofLp b := by
  unfold jacMat
  rw [Matrix.of_apply]
  change partialDeriv (fun z : Model4 =>
    y₀.ofLp k + z.ofLp k -
      (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, christoffel g k a b y₀ * z.ofLp a * z.ofLp b) i x = _
  have hp : ∀ r : Fin 4, DifferentiableAt ℝ (fun z : Model4 => z.ofLp r) x := fun r =>
    (EuclideanSpace.proj r : Model4 →L[ℝ] ℝ).differentiableAt
  have hq : ∀ a b : Fin 4, DifferentiableAt ℝ
      (fun z : Model4 => christoffel g k a b y₀ * z.ofLp a * z.ofLp b) x := fun a b =>
    ((differentiableAt_const _).fun_mul (hp a)).fun_mul (hp b)
  rw [partialDeriv_sub ((differentiableAt_const _).fun_add (hp k))
        ((differentiableAt_const _).fun_mul
          (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hq a b)) i,
      partialDeriv_add (differentiableAt_const _) (hp k) i,
      partialDeriv_const, zero_add, partialDeriv_ofLp_coord,
      partialDeriv_const_mul
        (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => hq a b),
      partialDeriv_sum Finset.univ
        (fun a z => ∑ b : Fin 4, christoffel g k a b y₀ * z.ofLp a * z.ofLp b)
        (fun a _ => DifferentiableAt.fun_sum fun b _ => hq a b) i]
  congr 1
  have hinner : ∀ a : Fin 4,
      partialDeriv (fun z => ∑ b : Fin 4, christoffel g k a b y₀ * z.ofLp a * z.ofLp b) i x =
      ∑ b : Fin 4, (christoffel g k a b y₀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * x.ofLp b +
        christoffel g k a b y₀ * x.ofLp a * (1 : Matrix (Fin 4) (Fin 4) ℝ) b i) := by
    intro a
    rw [partialDeriv_sum Finset.univ
          (fun b z => christoffel g k a b y₀ * z.ofLp a * z.ofLp b) (fun b _ => hq a b) i]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_mul3 (differentiableAt_const _) (hp a) (hp b) i,
        partialDeriv_const, zero_mul, zero_mul, zero_add,
        partialDeriv_ofLp_coord, partialDeriv_ofLp_coord]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hs1 : ∑ a : Fin 4, ∑ b : Fin 4,
      christoffel g k a b y₀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * x.ofLp b =
      ∑ b : Fin 4, christoffel g k i b y₀ * x.ofLp b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : ∀ a : Fin 4,
        christoffel g k a b y₀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * x.ofLp b =
        (christoffel g k a b y₀ * x.ofLp b) * (1 : Matrix (Fin 4) (Fin 4) ℝ) a i := fun a => by ring
    simp_rw [h1]
    exact sum_mul_one (fun a => christoffel g k a b y₀ * x.ofLp b) i
  have hs2 : ∑ a : Fin 4, ∑ b : Fin 4,
      christoffel g k a b y₀ * x.ofLp a * (1 : Matrix (Fin 4) (Fin 4) ℝ) b i =
      ∑ b : Fin 4, christoffel g k i b y₀ * x.ofLp b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ∑ b : Fin 4, christoffel g k a b y₀ * x.ofLp a * (1 : Matrix (Fin 4) (Fin 4) ℝ) b i =
        christoffel g k a i y₀ * x.ofLp a :=
      sum_mul_one (fun b => christoffel g k a b y₀ * x.ofLp a) i
    rw [h2, christoffel_symm g hsym k a i y₀]
  rw [hs1, hs2]
  ring

private lemma jacMat_normalCoords_zero (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : ∀ z i j, g z i j = g z j i) (y₀ : Model4) :
    jacMat (normalCoords g y₀) 0 = 1 := by
  ext k i
  rw [jacMat_normalCoords g hsym y₀ 0 k i]
  simp

private lemma partialDeriv_jacMat_normalCoords_zero (g : Model4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : ∀ z i j, g z i j = g z j i) (y₀ : Model4) (k j i : Fin 4) :
    partialDeriv (fun z => jacMat (normalCoords g y₀) z k i) j 0 =
      -christoffel g k j i y₀ := by
  have heq : (fun z => jacMat (normalCoords g y₀) z k i) =
      fun z => (1 : Matrix (Fin 4) (Fin 4) ℝ) k i -
        ∑ b : Fin 4, christoffel g k i b y₀ * z.ofLp b := by
    ext z; exact jacMat_normalCoords g hsym y₀ z k i
  rw [heq]
  have hp : ∀ b : Fin 4, DifferentiableAt ℝ (fun z : Model4 => christoffel g k i b y₀ * z.ofLp b) 0 :=
    fun b => (differentiableAt_const _).fun_mul (EuclideanSpace.proj b : Model4 →L[ℝ] ℝ).differentiableAt
  rw [partialDeriv_sub (differentiableAt_const _) (DifferentiableAt.fun_sum fun b _ => hp b) j,
      partialDeriv_const, zero_sub,
      partialDeriv_sum Finset.univ
        (fun b z => christoffel g k i b y₀ * z.ofLp b) (fun b _ => hp b) j]
  congr 1
  have h1 : ∀ b : Fin 4,
      partialDeriv (fun z => christoffel g k i b y₀ * z.ofLp b) j 0 =
      christoffel g k i b y₀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) b j := fun b => by
    have hpb : DifferentiableAt ℝ (fun z : Model4 => z.ofLp b) 0 :=
      (EuclideanSpace.proj b : Model4 →L[ℝ] ℝ).differentiableAt
    rw [partialDeriv_const_mul hpb, partialDeriv_ofLp_coord]
  simp_rw [h1]
  rw [sum_mul_one (fun b => christoffel g k i b y₀) j, christoffel_symm g hsym k i j y₀]

private lemma christoffel_pullback_normalCoords_zero
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {y₀ : Model4}
    (hg : ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) y₀)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y₀).det ≠ 0) (k i j : Fin 4) :
    christoffel (pullbackMetric (normalCoords g y₀) g) k i j 0 = 0 := by
  have hφ : ContDiffAt ℝ ∞ (normalCoords g y₀) 0 := (normalCoords_contDiff g y₀).contDiffAt
  have hJ0 : jacMat (normalCoords g y₀) 0 = 1 := jacMat_normalCoords_zero g hsym y₀
  have hJdet : (jacMat (normalCoords g y₀) 0).det ≠ 0 := by rw [hJ0, Matrix.det_one]; exact one_ne_zero
  have h0 : normalCoords g y₀ 0 = y₀ := normalCoords_zero g y₀
  have hcon := pullback_christoffel_contracted hφ (by rwa [h0]) (by rw [h0]; exact hsym y₀)
    hJdet (by rwa [h0]) k i j
  rw [hJ0, h0] at hcon
  have hlhs : ∑ r : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) k r *
      christoffel (pullbackMetric (normalCoords g y₀) g) r i j 0 =
      christoffel (pullbackMetric (normalCoords g y₀) g) k i j 0 :=
    sum_one_mul (fun r => christoffel (pullbackMetric (normalCoords g y₀) g) r i j 0) k
  have hrhs1 : ∑ a : Fin 4, ∑ b : Fin 4,
      (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * (1 : Matrix (Fin 4) (Fin 4) ℝ) b j *
        christoffel g k a b y₀ = christoffel g k i j y₀ := by
    have h1 : ∀ a : Fin 4,
        ∑ b : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * (1 : Matrix (Fin 4) (Fin 4) ℝ) b j *
          christoffel g k a b y₀ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * christoffel g k a j y₀ := fun a => by
      have ha : ∀ b : Fin 4,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * (1 : Matrix (Fin 4) (Fin 4) ℝ) b j *
            christoffel g k a b y₀ =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) b j *
            ((1 : Matrix (Fin 4) (Fin 4) ℝ) a i * christoffel g k a b y₀) := fun b => by ring
      simp_rw [ha]
      exact sum_one_mul' (fun b => (1 : Matrix (Fin 4) (Fin 4) ℝ) a i * christoffel g k a b y₀) j
    simp_rw [h1]
    exact sum_one_mul' (fun a => christoffel g k a j y₀) i
  rw [hlhs, hrhs1, partialDeriv_jacMat_normalCoords_zero g hsym y₀ k i j] at hcon
  linarith

private lemma soliton_grad_scalarCurv_at_normal
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {f : Model4 → ℝ} {lam : ℝ} {y : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0)
    (hf_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z)
    (hsol : ∀ᶠ z in 𝓝 y, ∀ j k : Fin 4, ricci g j k z + covHess g f j k z = lam * g z j k)
    (i : Fin 4) :
    partialDeriv (scalarCurv g) i y =
      2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * ricci g i m y * partialDeriv f l y := by
  have hg := hg_ev.self_of_nhds
  have hf := hf_ev.self_of_nhds
  have hdet_ev : ∀ᶠ z in 𝓝 y, (g z).det ≠ 0 := (contDiffAt_det hg).continuousAt.eventually_ne hdet
  -- Step 1: trace gives `scalarCurv g z + laplacian g f z = 4 * lam` near `y`
  have htr_ev : (fun z => scalarCurv g z + laplacian g f z) =ᶠ[𝓝 y] fun _ => 4 * lam := by
    filter_upwards [hdet_ev, hsol] with z hzdet hzsol
    unfold scalarCurv laplacian
    have hmul : (g z)⁻¹ * g z = 1 := Matrix.nonsing_inv_mul (g z) (isUnit_iff_ne_zero.mpr hzdet)
    calc ∑ j : Fin 4, ∑ k : Fin 4, (g z)⁻¹ j k * ricci g j k z +
          ∑ j : Fin 4, ∑ k : Fin 4, (g z)⁻¹ j k * covHess g f j k z
        = ∑ j : Fin 4, ∑ k : Fin 4, (g z)⁻¹ j k * (lam * g z j k) := by
            simp_rw [← Finset.sum_add_distrib, ← mul_add, hzsol]
      _ = lam * ∑ j : Fin 4, ∑ k : Fin 4, (g z)⁻¹ j k * g z k j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [hsym z j k]; ring
      _ = 4 * lam := by
            have h1 : ∀ j : Fin 4, ∑ k : Fin 4, (g z)⁻¹ j k * g z k j = 1 := fun j => by
              simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul j) j
            simp [h1]
            ring
  have hdLap : partialDeriv (laplacian g f) i y = -partialDeriv (scalarCurv g) i y := by
    have h0 := partialDeriv_congr htr_ev i
    rw [partialDeriv_const] at h0
    have hcov_diff : ∀ j k : Fin 4, ContDiffAt ℝ ∞ (covHess g f j k) y := fun j k =>
      (partialDeriv_contDiffAt (partialDeriv_contDiffAt hf k) j).sub
        (ContDiffAt.sum fun l _ =>
          (christoffel_contDiffAt hg hdet l j k).mul (partialDeriv_contDiffAt hf l))
    have hLap_diff : DifferentiableAt ℝ (laplacian g f) y :=
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet j k)).fun_mul
          (contDiffAt_infty_diff (hcov_diff j k))
    rw [partialDeriv_add (contDiffAt_infty_diff (scalarCurv_contDiffAt hg hdet)) hLap_diff i] at h0
    linarith
  -- Step 2: differentiate `ricci g i k + covHess g f i k = lam * g · i k` in `j` at `y`
  have hdsol : ∀ j k : Fin 4,
      partialDeriv (ricci g i k) j y + partialDeriv (covHess g f i k) j y = 0 := by
    intro j k
    have heq : (fun z => ricci g i k z + covHess g f i k z) =ᶠ[𝓝 y] fun z => lam * g z i k := by
      filter_upwards [hsol] with z hzsol; exact hzsol i k
    have h0 := partialDeriv_congr heq j
    have hcov_d : DifferentiableAt ℝ (covHess g f i k) y :=
      contDiffAt_infty_diff ((partialDeriv_contDiffAt (partialDeriv_contDiffAt hf k) i).sub
        (ContDiffAt.sum fun l _ =>
          (christoffel_contDiffAt hg hdet l i k).mul (partialDeriv_contDiffAt hf l)))
    rw [partialDeriv_add (contDiffAt_infty_diff (ricci_contDiffAt hg hdet i k)) hcov_d j,
        partialDeriv_const_mul (contDiffAt_infty_diff (hg i k)),
        partialDeriv_metric_zero_of_christoffel_zero hsym hdet hG0 j i k, mul_zero] at h0
    exact h0
  have hsum0 :
      (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * partialDeriv (ricci g i k) j y) +
      (∑ j : Fin 4, ∑ k : Fin 4, (g y)⁻¹ j k * partialDeriv (covHess g f i k) j y) = 0 := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hdsol, mul_zero, Finset.sum_const_zero]
  have hB := bianchi_of_christoffel_zero hg_ev hsym hdet hG0 i
  have hR := ricci_identity_of_christoffel_zero hg_ev hsym hdet hG0 hf_ev i
  linarith

private lemma soliton_grad_scalarCurv
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {f : Model4 → ℝ} {lam : ℝ} {y₀ : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y₀, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y₀).det ≠ 0)
    (hf_ev : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ f z)
    (hsol : ∀ᶠ z in 𝓝 y₀, ∀ j k : Fin 4, ricci g j k z + covHess g f j k z = lam * g z j k)
    (i : Fin 4) :
    partialDeriv (scalarCurv g) i y₀ =
      2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y₀)⁻¹ l m * ricci g i m y₀ * partialDeriv f l y₀ := by
  let ψ := normalCoords g y₀
  let gtilde := pullbackMetric ψ g
  let ftilde := f ∘ ψ
  have hψ_all : ∀ z, ContDiffAt ℝ ∞ ψ z := fun z => (normalCoords_contDiff g y₀).contDiffAt
  have hψ0 : ψ 0 = y₀ := normalCoords_zero g y₀
  have hJ0 : jacMat ψ 0 = 1 := jacMat_normalCoords_zero g hsym y₀
  have hJdet0 : (jacMat ψ 0).det ≠ 0 := by rw [hJ0, Matrix.det_one]; exact one_ne_zero
  have hψ_cont : ContinuousAt ψ 0 := (hψ_all 0).continuousAt
  have hg_comp : ∀ᶠ z in 𝓝 0, ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) (ψ z) :=
    hψ_cont.eventually (by rw [hψ0]; exact hg_ev)
  have hgtilde_ev : ∀ᶠ z in 𝓝 0, ∀ a b, ContDiffAt ℝ ∞ (fun w => gtilde w a b) z := by
    filter_upwards [hg_comp] with z hzg a b
    exact pullbackMetric_contDiffAt (hψ_all z) hzg a b
  have hgtilde_sym : ∀ z a b, gtilde z a b = gtilde z b a := fun z a b => by
    dsimp only [gtilde]
    rw [pullbackMetric_apply, pullbackMetric_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hsym (ψ z) r s]; ring
  have hgtilde_det : (gtilde 0).det ≠ 0 :=
    pullbackMetric_det_ne_zero hJdet0 (by rwa [hψ0])
  have hG0 : ∀ k a b, christoffel gtilde k a b 0 = 0 :=
    christoffel_pullback_normalCoords_zero hg_ev.self_of_nhds hsym hdet
  have hftilde_ev : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ ftilde z := by
    have hf_comp : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f (ψ z) := hψ_cont.eventually (by rwa [hψ0])
    filter_upwards [hf_comp] with z hzf
    exact hzf.comp z (hψ_all z)
  have hJdet_ev : ∀ᶠ z in 𝓝 0, (jacMat ψ z).det ≠ 0 :=
    (contDiffAt_det (fun a b => jacMat_contDiffAt (hψ_all 0) a b)).continuousAt.eventually_ne hJdet0
  have hdet_comp : ∀ᶠ z in 𝓝 0, (g (ψ z)).det ≠ 0 :=
    hψ_cont.eventually (by rw [hψ0]; exact (contDiffAt_det hg_ev.self_of_nhds).continuousAt.eventually_ne hdet)
  have hsol_comp : ∀ᶠ z in 𝓝 0, ∀ j k : Fin 4,
      ricci g j k (ψ z) + covHess g f j k (ψ z) = lam * g (ψ z) j k :=
    hψ_cont.eventually (by rwa [hψ0])
  have hg_ev_nhds : ∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 (ψ z), ∀ a b, ContDiffAt ℝ ∞ (fun v => g v a b) w :=
    hψ_cont.eventually (by rw [hψ0]; exact hg_ev.eventually_nhds)
  have hf_ev_nhds : ∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 (ψ z), ContDiffAt ℝ ∞ f w :=
    hψ_cont.eventually (by rw [hψ0]; exact hf_ev.eventually_nhds)
  have hsol_tilde : ∀ᶠ z in 𝓝 0, ∀ j k : Fin 4,
      ricci gtilde j k z + covHess gtilde ftilde j k z = lam * gtilde z j k := by
    filter_upwards [hg_ev_nhds, hf_ev_nhds, hJdet_ev, hdet_comp, hsol_comp] with
      z hzg hzf hzJ hzdet hzsol j k
    have hsym_ev : ∀ᶠ w in 𝓝 (ψ z), ∀ a b, g w a b = g w b a := Eventually.of_forall (fun w => hsym w)
    dsimp only [gtilde, ftilde]
    rw [pullback_ricci (Eventually.of_forall hψ_all) hzg hsym_ev hzJ hzdet j k,
        pullback_covHess (Eventually.of_forall hψ_all) hzg.self_of_nhds (hsym (ψ z)) hzf hzJ hzdet j k,
        pullbackMetric_apply]
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hzsol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hgrad0 := soliton_grad_scalarCurv_at_normal hgtilde_ev hgtilde_sym hgtilde_det hG0
    hftilde_ev hsol_tilde i
  -- Relate `scalarCurv gtilde`, `gtilde 0`, `ricci gtilde`, `partialDeriv ftilde` at `0` back to `g, f` at `y₀`
  have hR_ev : scalarCurv gtilde =ᶠ[𝓝 0] (scalarCurv g) ∘ ψ := by
    filter_upwards [hg_ev_nhds, hJdet_ev, hdet_comp] with z hzg hzJ hzdet
    exact pullback_scalarCurv (Eventually.of_forall hψ_all) hzg
      (Eventually.of_forall fun w => hsym w) hzJ hzdet
  have hdR0 : partialDeriv (scalarCurv gtilde) i 0 = partialDeriv (scalarCurv g) i y₀ := by
    rw [partialDeriv_congr hR_ev i]
    change partialDeriv (fun z => scalarCurv g (ψ z)) i 0 = partialDeriv (scalarCurv g) i y₀
    rw [partialDeriv_comp (contDiffAt_infty_diff (by rw [hψ0]; exact scalarCurv_contDiffAt hg_ev.self_of_nhds hdet))
          ((hψ_all 0).differentiableAt (by simp)) i]
    have hjac : ∀ a : Fin 4, partialDeriv (fun z => (ψ z).ofLp a) i 0 =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a i := fun a => by
      simpa [jacMat] using congr_fun (congr_fun hJ0 a) i
    simp_rw [hjac, hψ0]
    exact sum_one_mul' (fun a => partialDeriv (scalarCurv g) a y₀) i
  have hg0 : gtilde 0 = g y₀ := by
    show (jacMat ψ 0)ᵀ * g (ψ 0) * jacMat ψ 0 = g y₀
    rw [hJ0, hψ0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hric0 : ∀ m : Fin 4, ricci gtilde i m 0 = ricci g i m y₀ := fun m => by
    rw [pullback_ricci (Eventually.of_forall hψ_all) (by rw [hψ0]; exact hg_ev)
          (Eventually.of_forall fun w => hsym w) hJdet0 (by rwa [hψ0]) i m, hJ0, hψ0]
    have h1 : ∀ b : Fin 4, ∑ c : Fin 4,
        (1 : Matrix (Fin 4) (Fin 4) ℝ) b i * (1 : Matrix (Fin 4) (Fin 4) ℝ) c m * ricci g b c y₀ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) b i * ricci g b m y₀ := fun b => by
      have hb : ∀ c : Fin 4,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) b i * (1 : Matrix (Fin 4) (Fin 4) ℝ) c m * ricci g b c y₀ =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) c m * ((1 : Matrix (Fin 4) (Fin 4) ℝ) b i * ricci g b c y₀) :=
        fun c => by ring
      simp_rw [hb]
      exact sum_one_mul' (fun c => (1 : Matrix (Fin 4) (Fin 4) ℝ) b i * ricci g b c y₀) m
    simp_rw [h1]
    exact sum_one_mul' (fun b => ricci g b m y₀) i
  have hdf0 : ∀ l : Fin 4, partialDeriv ftilde l 0 = partialDeriv f l y₀ := fun l => by
    change partialDeriv (fun z => f (ψ z)) l 0 = partialDeriv f l y₀
    rw [partialDeriv_comp (contDiffAt_infty_diff (by rw [hψ0]; exact hf_ev.self_of_nhds))
          ((hψ_all 0).differentiableAt (by simp)) l]
    have hjac : ∀ a : Fin 4, partialDeriv (fun z => (ψ z).ofLp a) l 0 =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a l := fun a => by
      simpa [jacMat] using congr_fun (congr_fun hJ0 a) l
    simp_rw [hjac, hψ0]
    exact sum_one_mul' (fun a => partialDeriv f a y₀) l
  rw [hdR0, hg0] at hgrad0
  simpa [hric0, hdf0] using hgrad0

private lemma soliton_laplacian_termA
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {f : Model4 → ℝ} {lam : ℝ} {y : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0)
    (hf_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z)
    (hsol : ∀ᶠ z in 𝓝 y, ∀ j k : Fin 4, ricci g j k z + covHess g f j k z = lam * g z j k) :
    ∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
      (2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
        (partialDeriv (ricci g i m) j y * partialDeriv f l y)) =
    ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * partialDeriv f l y * partialDeriv (scalarCurv g) m y := by
  have hB : ∀ m : Fin 4,
      2 * ∑ j : Fin 4, ∑ i : Fin 4, (g y)⁻¹ j i * partialDeriv (ricci g m i) j y =
      partialDeriv (scalarCurv g) m y := fun m =>
    bianchi_of_christoffel_zero hg_ev hsym hdet hG0 m
  have hric_sym_ev : ∀ a b : Fin 4, ricci g a b =ᶠ[𝓝 y] ricci g b a := fun a b => by
    filter_upwards [hf_ev, hsol] with z hzf hzsol
    have h1 := hzsol a b
    have h2 := hzsol b a
    have hc := partialDeriv_comm (contDiffAt_infty_to_two hzf) a b
    have hGsym : ∀ l : Fin 4, christoffel g l a b z = christoffel g l b a z :=
      fun l => christoffel_symm g hsym l a b z
    unfold covHess at h1 h2
    have hsum_eq : ∑ l : Fin 4, christoffel g l a b z * partialDeriv f l z =
        ∑ l : Fin 4, christoffel g l b a z * partialDeriv f l z :=
      Finset.sum_congr rfl fun l _ => by rw [hGsym l]
    rw [hc, hsum_eq, hsym z a b] at h1
    linarith
  have hgsym_inv := inv_symm_of_symm (hsym y)
  calc ∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
        (2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
          (partialDeriv (ricci g i m) j y * partialDeriv f l y))
      = ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * partialDeriv f l y *
          (2 * ∑ j : Fin 4, ∑ i : Fin 4, (g y)⁻¹ j i * partialDeriv (ricci g m i) j y) := by
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [partialDeriv_congr (hric_sym_ev i m) j, hgsym_inv i j]
          ring
    _ = ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * partialDeriv f l y *
          partialDeriv (scalarCurv g) m y :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [hB m]

private lemma soliton_laplacian_termB
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {f : Model4 → ℝ} {lam : ℝ} {y : Model4}
    (hdet : (g y).det ≠ 0) (hG0 : ∀ k a b, christoffel g k a b y = 0)
    (hsol0 : ∀ j k : Fin 4, ricci g j k y + covHess g f j k y = lam * g y j k) :
    ∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
      (2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
        (ricci g i m y * partialDeriv (partialDeriv f l) j y)) =
    2 * lam * scalarCurv g y -
    2 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
      (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * ricci g j l y := by
  have hhess0 : ∀ j l : Fin 4,
      partialDeriv (partialDeriv f l) j y = lam * g y j l - ricci g j l y := fun j l => by
    have h0 := hsol0 j l
    unfold covHess at h0
    simp [hG0] at h0
    linarith
  simp_rw [hhess0]
  have hgu : IsUnit (g y).det := isUnit_iff_ne_zero.mpr hdet
  have hgg : ∀ i l : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * g y j l =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i l := fun i l => by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.nonsing_inv_mul (g y) hgu) i) l
  have hpart1 :
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
        (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * (lam * g y j l) =
      lam * scalarCurv g y := by
    have hinner : ∀ i : Fin 4,
        ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
          (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * (lam * g y j l) =
        lam * ∑ m : Fin 4, (g y)⁻¹ i m * ricci g i m y := by
      intro i
      calc ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
            (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * (lam * g y j l)
          = ∑ m : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4,
              (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * (lam * g y j l) := by
              conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_comm]
        _ = lam * ∑ m : Fin 4,
              (∑ l : Fin 4, (∑ j : Fin 4, (g y)⁻¹ i j * g y j l) * (g y)⁻¹ l m) * ricci g i m y := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = lam * ∑ m : Fin 4, (g y)⁻¹ i m * ricci g i m y := by
              congr 1
              refine Finset.sum_congr rfl fun m _ => ?_
              congr 1
              simp_rw [hgg]
              exact sum_one_mul (fun l => (g y)⁻¹ l m) i
    simp_rw [hinner, ← Finset.mul_sum]
    rfl
  have hsplitB :
      ∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
        (2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
          (ricci g i m y * (lam * g y j l - ricci g j l y))) =
      2 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
        (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * (lam * g y j l)) -
      2 * (∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
        (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * ricci g j l y) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsplitB, hpart1]
  ring

private lemma soliton_laplacian_scalarCurv_at_normal
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {f : Model4 → ℝ} {lam : ℝ} {y : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hdet : (g y).det ≠ 0)
    (hG0 : ∀ k a b, christoffel g k a b y = 0)
    (hf_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z)
    (hsol : ∀ᶠ z in 𝓝 y, ∀ j k : Fin 4, ricci g j k z + covHess g f j k z = lam * g z j k) :
    laplacian g (scalarCurv g) y =
      (∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * partialDeriv f l y * partialDeriv (scalarCurv g) m y) +
      2 * lam * scalarCurv g y -
      2 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
        (g y)⁻¹ i j * (g y)⁻¹ l m * ricci g i m y * ricci g j l y := by
  have hg := hg_ev.self_of_nhds
  have hf := hf_ev.self_of_nhds
  have hdet_ev : ∀ᶠ z in 𝓝 y, (g z).det ≠ 0 := (contDiffAt_det hg).continuousAt.eventually_ne hdet
  have hgrad_ev : ∀ i : Fin 4, partialDeriv (scalarCurv g) i =ᶠ[𝓝 y]
      fun z => 2 * ∑ l : Fin 4, ∑ m : Fin 4, (g z)⁻¹ l m * ricci g i m z * partialDeriv f l z := by
    intro i
    filter_upwards [hg_ev.eventually_nhds, hdet_ev, hf_ev.eventually_nhds, hsol.eventually_nhds] with
      z hzg hzdet hzf hzsol
    exact soliton_grad_scalarCurv hzg hsym hzdet hzf hzsol i
  have hlap0 : laplacian g (scalarCurv g) y =
      ∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * partialDeriv (partialDeriv (scalarCurv g) i) j y := by
    unfold laplacian covHess
    simp only [hG0, zero_mul, Finset.sum_const_zero, sub_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact partialDeriv_comm (contDiffAt_infty_to_two (scalarCurv_contDiffAt hg hdet)) i j
  have hd2R : ∀ i j : Fin 4,
      partialDeriv (partialDeriv (scalarCurv g) i) j y =
      2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
        (partialDeriv (ricci g i m) j y * partialDeriv f l y +
         ricci g i m y * partialDeriv (partialDeriv f l) j y) := by
    intro i j
    rw [partialDeriv_congr (hgrad_ev i) j]
    have htd : ∀ l m : Fin 4, DifferentiableAt ℝ
        (fun z => (g z)⁻¹ l m * ricci g i m z * partialDeriv f l z) y := fun l m =>
      ((contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet l m)).fun_mul
        (contDiffAt_infty_diff (ricci_contDiffAt hg hdet i m))).fun_mul
        (contDiffAt_infty_diff (partialDeriv_contDiffAt hf l))
    rw [partialDeriv_const_mul
          (DifferentiableAt.fun_sum fun l _ => DifferentiableAt.fun_sum fun m _ => htd l m),
        partialDeriv_sum Finset.univ
          (fun l z => ∑ m : Fin 4, (g z)⁻¹ l m * ricci g i m z * partialDeriv f l z)
          (fun l _ => DifferentiableAt.fun_sum fun m _ => htd l m) j]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [partialDeriv_sum Finset.univ
          (fun m z => (g z)⁻¹ l m * ricci g i m z * partialDeriv f l z)
          (fun m _ => htd l m) j]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [partialDeriv_mul3 (contDiffAt_infty_diff (contDiffAt_matrix_inv hg hdet l m))
          (contDiffAt_infty_diff (ricci_contDiffAt hg hdet i m))
          (contDiffAt_infty_diff (partialDeriv_contDiffAt hf l)) j,
        partialDeriv_inv_zero_of_christoffel_zero hg hsym hdet hG0 j l m]
    ring
  rw [hlap0]
  simp_rw [hd2R]
  have hsplit_all :
      ∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
        (2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
          (partialDeriv (ricci g i m) j y * partialDeriv f l y +
           ricci g i m y * partialDeriv (partialDeriv f l) j y)) =
      (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
        (2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
          (partialDeriv (ricci g i m) j y * partialDeriv f l y))) +
      (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
        (2 * ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m *
          (ricci g i m y * partialDeriv (partialDeriv f l) j y))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit_all,
      soliton_laplacian_termA hg_ev hsym hdet hG0 hf_ev hsol,
      soliton_laplacian_termB hdet hG0 hsol.self_of_nhds]
  ring

private lemma posDef_ricci_norm_sq_nonneg
    {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.PosDef) (hB : ∀ i j, B i j = B j i) :
    0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
      A i j * A l m * B i m * B j l := by
  have hAh : A.IsHermitian := hA.isHermitian
  let μ := hAh.eigenvalues
  let U := (hAh.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  have hμ_pos : ∀ a : Fin 4, 0 < μ a := hA.eigenvalues_pos
  have hspec : A = U * Matrix.diagonal μ * Uᵀ := by
    have h := hAh.spectral_theorem
    simpa [U, μ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hA_entry : ∀ p q : Fin 4, A p q = ∑ a : Fin 4, μ a * U p a * U q a := fun p q => by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ => by ring
  let C : Fin 4 → Fin 4 → ℝ := fun a b => ∑ p : Fin 4, ∑ q : Fin 4, U p a * B p q * U q b
  have hCsym : ∀ a b, C a b = C b a := fun a b => by
    unfold C
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hB q p]; ring
  have hquad :
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4, A i j * A l m * B i m * B j l =
      ∑ a : Fin 4, ∑ b : Fin 4, μ a * μ b * (C a b) ^ 2 := by
    simp_rw [hA_entry]
    calc ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
          (∑ a : Fin 4, μ a * U i a * U j a) * (∑ b : Fin 4, μ b * U l b * U m b) * B i m * B j l
        = ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            μ a * μ b * (U i a * B i m * U m b) * (U j a * B j l * U l b) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ m : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
            μ a * μ b * (U i a * B i m * U m b) * (U j a * B j l * U l b) := by
            -- Move `a` to front, then `b` to 2nd, then `m` after `i`
            conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext l; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext l; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ a : Fin 4, ∑ b : Fin 4, μ a * μ b * (C a b) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hC2 : μ a * μ b * (C a b) ^ 2 =
                μ a * μ b * (∑ i : Fin 4, ∑ m : Fin 4, U i a * B i m * U m b) *
                  (∑ j : Fin 4, ∑ l : Fin 4, U j a * B j l * U l b) := by
              change μ a * μ b * (C a b) ^ 2 = μ a * μ b * C a b * C a b
              ring
            rw [hC2]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hquad]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (le_of_lt (hμ_pos a)) (le_of_lt (hμ_pos b))) (sq_nonneg _)

private lemma soliton_elliptic_ineq
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {f : Model4 → ℝ} {lam : ℝ} {y₀ : Model4}
    (hg_ev : ∀ᶠ z in 𝓝 y₀, ∀ i j, ContDiffAt ℝ ∞ (fun w => g w i j) z)
    (hsym : ∀ z i j, g z i j = g z j i) (hpos : (g y₀).PosDef)
    (hf_ev : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ f z)
    (hsol : ∀ᶠ z in 𝓝 y₀, ∀ j k : Fin 4, ricci g j k z + covHess g f j k z = lam * g z j k) :
    laplacian g (scalarCurv g) y₀ -
      (∑ l : Fin 4, ∑ m : Fin 4, (g y₀)⁻¹ l m * partialDeriv f l y₀ * partialDeriv (scalarCurv g) m y₀) -
      2 * lam * scalarCurv g y₀ ≤ 0 := by
  have hdet : (g y₀).det ≠ 0 := ne_of_gt hpos.det_pos
  let ψ := normalCoords g y₀
  let gtilde := pullbackMetric ψ g
  let ftilde := f ∘ ψ
  have hψ_all : ∀ z, ContDiffAt ℝ ∞ ψ z := fun z => (normalCoords_contDiff g y₀).contDiffAt
  have hψ0 : ψ 0 = y₀ := normalCoords_zero g y₀
  have hJ0 : jacMat ψ 0 = 1 := jacMat_normalCoords_zero g hsym y₀
  have hJdet0 : (jacMat ψ 0).det ≠ 0 := by rw [hJ0, Matrix.det_one]; exact one_ne_zero
  have hψ_cont : ContinuousAt ψ 0 := (hψ_all 0).continuousAt
  have hg_comp : ∀ᶠ z in 𝓝 0, ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) (ψ z) :=
    hψ_cont.eventually (by rw [hψ0]; exact hg_ev)
  have hgtilde_ev : ∀ᶠ z in 𝓝 0, ∀ a b, ContDiffAt ℝ ∞ (fun w => gtilde w a b) z := by
    filter_upwards [hg_comp] with z hzg a b
    exact pullbackMetric_contDiffAt (hψ_all z) hzg a b
  have hgtilde_sym : ∀ z a b, gtilde z a b = gtilde z b a := fun z a b => by
    dsimp only [gtilde]
    rw [pullbackMetric_apply, pullbackMetric_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hsym (ψ z) r s]; ring
  have hgtilde_det : (gtilde 0).det ≠ 0 :=
    pullbackMetric_det_ne_zero hJdet0 (by rwa [hψ0])
  have hG0 : ∀ k a b, christoffel gtilde k a b 0 = 0 :=
    christoffel_pullback_normalCoords_zero hg_ev.self_of_nhds hsym hdet
  have hftilde_ev : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ ftilde z := by
    have hf_comp : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f (ψ z) := hψ_cont.eventually (by rwa [hψ0])
    filter_upwards [hf_comp] with z hzf
    exact hzf.comp z (hψ_all z)
  have hJdet_ev : ∀ᶠ z in 𝓝 0, (jacMat ψ z).det ≠ 0 :=
    (contDiffAt_det (fun a b => jacMat_contDiffAt (hψ_all 0) a b)).continuousAt.eventually_ne hJdet0
  have hdet_comp : ∀ᶠ z in 𝓝 0, (g (ψ z)).det ≠ 0 :=
    hψ_cont.eventually (by rw [hψ0]; exact (contDiffAt_det hg_ev.self_of_nhds).continuousAt.eventually_ne hdet)
  have hsol_comp : ∀ᶠ z in 𝓝 0, ∀ j k : Fin 4,
      ricci g j k (ψ z) + covHess g f j k (ψ z) = lam * g (ψ z) j k :=
    hψ_cont.eventually (by rwa [hψ0])
  have hg_ev_nhds : ∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 (ψ z), ∀ a b, ContDiffAt ℝ ∞ (fun v => g v a b) w :=
    hψ_cont.eventually (by rw [hψ0]; exact hg_ev.eventually_nhds)
  have hf_ev_nhds : ∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 (ψ z), ContDiffAt ℝ ∞ f w :=
    hψ_cont.eventually (by rw [hψ0]; exact hf_ev.eventually_nhds)
  have hsol_tilde : ∀ᶠ z in 𝓝 0, ∀ j k : Fin 4,
      ricci gtilde j k z + covHess gtilde ftilde j k z = lam * gtilde z j k := by
    filter_upwards [hg_ev_nhds, hf_ev_nhds, hJdet_ev, hdet_comp, hsol_comp] with
      z hzg hzf hzJ hzdet hzsol j k
    have hsym_ev : ∀ᶠ w in 𝓝 (ψ z), ∀ a b, g w a b = g w b a := Eventually.of_forall (fun w => hsym w)
    dsimp only [gtilde, ftilde]
    rw [pullback_ricci (Eventually.of_forall hψ_all) hzg hsym_ev hzJ hzdet j k,
        pullback_covHess (Eventually.of_forall hψ_all) hzg.self_of_nhds (hsym (ψ z)) hzf hzJ hzdet j k,
        pullbackMetric_apply]
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hzsol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hlap_eq := soliton_laplacian_scalarCurv_at_normal hgtilde_ev hgtilde_sym hgtilde_det hG0
    hftilde_ev hsol_tilde
  -- Relate all quantities at `0` back to `g, f` at `y₀`
  have hg0 : gtilde 0 = g y₀ := by
    show (jacMat ψ 0)ᵀ * g (ψ 0) * jacMat ψ 0 = g y₀
    rw [hJ0, hψ0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hR_ev : scalarCurv gtilde =ᶠ[𝓝 0] (scalarCurv g) ∘ ψ := by
    filter_upwards [hg_ev_nhds, hJdet_ev, hdet_comp] with z hzg hzJ hzdet
    exact pullback_scalarCurv (Eventually.of_forall hψ_all) hzg
      (Eventually.of_forall fun w => hsym w) hzJ hzdet
  have hR0 : scalarCurv gtilde 0 = scalarCurv g y₀ := by
    simpa [hψ0] using hR_ev.eq_of_nhds
  have hR_smooth_ev : ∀ᶠ w in 𝓝 y₀, ContDiffAt ℝ ∞ (scalarCurv g) w := by
    have hdet_y : ∀ᶠ w in 𝓝 y₀, (g w).det ≠ 0 :=
      (contDiffAt_det hg_ev.self_of_nhds).continuousAt.eventually_ne hdet
    filter_upwards [hg_ev, hdet_y] with w hwg hwdet
    exact scalarCurv_contDiffAt hwg hwdet
  have hcov_R : ∀ j k : Fin 4, covHess gtilde (scalarCurv gtilde) j k 0 = covHess g (scalarCurv g) j k y₀ := by
    intro j k
    have h1 : covHess gtilde (scalarCurv gtilde) j k 0 = covHess gtilde ((scalarCurv g) ∘ ψ) j k 0 := by
      unfold covHess
      have hd1 : partialDeriv (scalarCurv gtilde) k =ᶠ[𝓝 0] partialDeriv ((scalarCurv g) ∘ ψ) k := by
        filter_upwards [hR_ev.eventually_nhds] with z hz
        exact partialDeriv_congr hz k
      rw [partialDeriv_congr hd1 j]
      simp [hG0]
    rw [h1, pullback_covHess (Eventually.of_forall hψ_all)
          (by rw [hψ0]; exact hg_ev.self_of_nhds) (by rw [hψ0]; exact hsym y₀)
          (by rw [hψ0]; exact hR_smooth_ev) hJdet0 (by rwa [hψ0]) j k, hJ0, hψ0]
    have ha : ∀ a : Fin 4, ∑ b : Fin 4,
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a j * (1 : Matrix (Fin 4) (Fin 4) ℝ) b k *
          covHess g (scalarCurv g) a b y₀ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a j * covHess g (scalarCurv g) a k y₀ := fun a => by
      have hb : ∀ b : Fin 4,
          (1 : Matrix (Fin 4) (Fin 4) ℝ) a j * (1 : Matrix (Fin 4) (Fin 4) ℝ) b k *
            covHess g (scalarCurv g) a b y₀ =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) b k *
            ((1 : Matrix (Fin 4) (Fin 4) ℝ) a j * covHess g (scalarCurv g) a b y₀) := fun b => by ring
      simp_rw [hb]
      exact sum_one_mul' (fun b => (1 : Matrix (Fin 4) (Fin 4) ℝ) a j * covHess g (scalarCurv g) a b y₀) k
    simp_rw [ha]
    exact sum_one_mul' (fun a => covHess g (scalarCurv g) a k y₀) j
  have hlap_R : laplacian gtilde (scalarCurv gtilde) 0 = laplacian g (scalarCurv g) y₀ := by
    unfold laplacian
    rw [hg0]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hcov_R j k]
  have hdR0 : ∀ m : Fin 4, partialDeriv (scalarCurv gtilde) m 0 = partialDeriv (scalarCurv g) m y₀ := fun m => by
    rw [partialDeriv_congr hR_ev m]
    change partialDeriv (fun z => scalarCurv g (ψ z)) m 0 = partialDeriv (scalarCurv g) m y₀
    rw [partialDeriv_comp (contDiffAt_infty_diff (by rw [hψ0]; exact scalarCurv_contDiffAt hg_ev.self_of_nhds hdet))
          ((hψ_all 0).differentiableAt (by simp)) m]
    have hjac : ∀ a : Fin 4, partialDeriv (fun z => (ψ z).ofLp a) m 0 =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a m := fun a => by
      simpa [jacMat] using congr_fun (congr_fun hJ0 a) m
    simp_rw [hjac, hψ0]
    exact sum_one_mul' (fun a => partialDeriv (scalarCurv g) a y₀) m
  have hdf0 : ∀ l : Fin 4, partialDeriv ftilde l 0 = partialDeriv f l y₀ := fun l => by
    change partialDeriv (fun z => f (ψ z)) l 0 = partialDeriv f l y₀
    rw [partialDeriv_comp (contDiffAt_infty_diff (by rw [hψ0]; exact hf_ev.self_of_nhds))
          ((hψ_all 0).differentiableAt (by simp)) l]
    have hjac : ∀ a : Fin 4, partialDeriv (fun z => (ψ z).ofLp a) l 0 =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) a l := fun a => by
      simpa [jacMat] using congr_fun (congr_fun hJ0 a) l
    simp_rw [hjac, hψ0]
    exact sum_one_mul' (fun a => partialDeriv f a y₀) l
  have hric_sym_tilde : ∀ a b : Fin 4, ricci gtilde a b 0 = ricci gtilde b a 0 := fun a b => by
    have h1 := hsol_tilde.self_of_nhds a b
    have h2 := hsol_tilde.self_of_nhds b a
    unfold covHess at h1 h2
    simp only [hG0, zero_mul, Finset.sum_const_zero, sub_zero] at h1 h2
    have hc := partialDeriv_comm (contDiffAt_infty_to_two hftilde_ev.self_of_nhds) a b
    rw [hc, hgtilde_sym 0 a b] at h1
    linarith
  have hnorm_nn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
      (gtilde 0)⁻¹ i j * (gtilde 0)⁻¹ l m * ricci gtilde i m 0 * ricci gtilde j l 0 := by
    rw [hg0]
    exact posDef_ricci_norm_sq_nonneg hpos.inv hric_sym_tilde
  rw [hlap_R, hg0, hR0] at hlap_eq
  simp_rw [hdf0, hdR0] at hlap_eq
  rw [hg0] at hnorm_nn
  linarith

end NormalCoordinatesAndSolitonPDE

section ManifoldChartBridge

variable (M : Type) [TopologicalSpace M] [ChartedSpace Model4 M]

private lemma metricInChart_isSymm
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) (y : Model4) :
    (metricInChart M p y).IsSymm := by
  ext i j
  simp only [metricInChart, Matrix.transpose_apply, Matrix.of_apply]
  exact real_inner_comm _ _

private lemma metricInChart_comm
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) (y : Model4) (i j : Fin 4) :
    metricInChart M p y i j = metricInChart M p y j i := by
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun (metricInChart_isSymm M p y) j) i

private lemma mfderiv_extChartAt_comp_symm [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p)
      ((extChartAt (𝓘(ℝ, Model4)) p).symm y)).comp
      (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) =
      ContinuousLinearMap.id ℝ Model4 := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hq : e.symm y ∈ (chartAt Model4 p).source := by
    rw [← extChartAt_source (𝓘(ℝ, Model4)) p]
    exact e.map_target hy
  have h_nhds : e.target ∈ 𝓝 y := (isOpen_extChartAt_target p).mem_nhds hy
  have hde : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e (e.symm y) :=
    (contMDiffAt_extChartAt' (n := ∞) hq).mdifferentiableAt (by simp)
  have hds : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt h_nhds).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hde hds
  rw [← hcomp]
  have heq : (e ∘ e.symm) =ᶠ[𝓝 y] (id : Model4 → Model4) := by
    filter_upwards [h_nhds] with z hz
    exact e.right_inv hz
  rw [heq.mfderiv_eq, mfderiv_id]
  rfl

private lemma mfderiv_extChartAt_symm_injective [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    Function.Injective
      (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) := by
  intro u v huv
  have hid := mfderiv_extChartAt_comp_symm M p hy
  have h1 : (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p)
      ((extChartAt (𝓘(ℝ, Model4)) p).symm y))
      ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) u) = u :=
    congr_arg (fun L => L u) hid
  have h2 : (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p)
      ((extChartAt (𝓘(ℝ, Model4)) p).symm y))
      ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm y) v) = v :=
    congr_arg (fun L => L v) hid
  rw [← h1, ← h2, huv]

private lemma metricInChart_posDef [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    (metricInChart M p y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨metricInChart_isSymm M p y, ?_⟩
  intro c hc
  let e := extChartAt (𝓘(ℝ, Model4)) p
  let d := mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y
  let v : Model4 := ∑ i : Fin 4, c i • basisVec i
  have hv : v ≠ 0 := linear_combo_basisVec_ne_zero hc
  have hdv : d v ≠ 0 := by
    intro h0
    apply hv
    apply mfderiv_extChartAt_symm_injective M p hy
    change d v = d 0
    rw [h0, map_zero]
  have hquad : star c ⬝ᵥ (metricInChart M p y *ᵥ c) = inner ℝ (d v) (d v) := by
    have hdv_sum : d v = ∑ i : Fin 4, c i • d (basisVec i) := by
      have h1 : d v = ∑ i : Fin 4, d (c i • basisVec i) :=
        map_sum (d : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (e.symm y))
          (fun i => c i • basisVec i) Finset.univ
      rw [h1]
      refine Finset.sum_congr rfl fun i _ =>
        (d : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (e.symm y)).map_smul (c i) (basisVec i)
    rw [hdv_sum, inner_sum]
    simp only [dotProduct, mulVec, star_trivial, metricInChart, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    have hinner : inner ℝ ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y) (basisVec i))
        ((mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm y) (basisVec j)) =
        inner ℝ (d (basisVec j)) (d (basisVec i)) :=
      real_inner_comm _ _
    rw [hinner]
    ring
  rw [hquad, real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdv)

private lemma metricInChart_contDiffAt [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => metricInChart M p z i j) y := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  have hnhds : e.target ∈ 𝓝 y := hopen.mem_nhds hy
  have htm : ContMDiffOn (𝓘(ℝ, Model4).tangent) (𝓘(ℝ, Model4).tangent) ∞
      (tangentMapWithin (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm e.target)
      (Bundle.TotalSpace.proj ⁻¹' e.target) :=
    (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffOn_tangentMapWithin
      (m := ∞) (by simp) hopen.uniqueMDiffOn
  have hsec : ∀ k : Fin 4, ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4).tangent) ∞
      (fun z : Model4 =>
        (Bundle.TotalSpace.mk' Model4 (e.symm z)
          (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm z (basisVec k)) :
          TangentBundle (𝓘(ℝ, Model4)) M)) y := by
    intro k
    let σ : Model4 → TangentBundle (𝓘(ℝ, Model4)) Model4 :=
      fun z => Bundle.TotalSpace.mk' Model4 z (basisVec k)
    have hσ : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4).tangent) ∞ σ y := by
      rw [contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, by simpa [σ] using contMDiffAt_const⟩
    have hpre_nhds : (Bundle.TotalSpace.proj ⁻¹' e.target : Set (TangentBundle (𝓘(ℝ, Model4)) Model4)) ∈
        𝓝 (σ y) :=
      (hopen.preimage (FiberBundle.continuous_proj Model4 (TangentSpace (𝓘(ℝ, Model4))))).mem_nhds hy
    have htm_at : ContMDiffAt (𝓘(ℝ, Model4).tangent) (𝓘(ℝ, Model4).tangent) ∞
        (tangentMapWithin (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm e.target) (σ y) :=
      htm.contMDiffAt hpre_nhds
    have hcomp := htm_at.comp y hσ
    have heq : (fun z : Model4 =>
        (Bundle.TotalSpace.mk' Model4 (e.symm z)
          (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm z (basisVec k)) :
          TangentBundle (𝓘(ℝ, Model4)) M)) =ᶠ[𝓝 y]
        ((tangentMapWithin (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm e.target) ∘ σ) := by
      filter_upwards [hnhds] with z hz
      simp only [Function.comp_apply, σ, tangentMapWithin, Bundle.TotalSpace.mk']
      congr 1
      rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffWithinAt hz)
        (((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (hopen.mem_nhds hz)).mdifferentiableAt (by simp))]
    exact hcomp.congr_of_eventuallyEq heq
  have hinner : ContMDiffAt (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞
      (fun z => inner ℝ
        (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm z (basisVec i))
        (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm z (basisVec j))) y :=
    (hsec i).inner_bundle (hsec j)
  exact hinner.contDiffAt

private lemma metricInChart_eq_pullback_near [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    let e_p := extChartAt (𝓘(ℝ, Model4)) p
    let q := e_p.symm y
    let e_q := extChartAt (𝓘(ℝ, Model4)) q
    let φ : Model4 → Model4 := e_q ∘ e_p.symm
    (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ φ z) ∧
    (jacMat φ y).det ≠ 0 ∧
    (∀ i j : Fin 4, (fun z => metricInChart M p z i j) =ᶠ[𝓝 y]
      fun z => pullbackMetric φ (metricInChart M q) z i j) ∧
    (∀ f : M → ℝ, funInChart M f p =ᶠ[𝓝 y] (funInChart M f q) ∘ φ) := by
  intro e_p q e_q φ
  have hopen_p : IsOpen e_p.target := isOpen_extChartAt_target p
  have hopen_q_src : IsOpen e_q.source := isOpen_extChartAt_source q
  have hopen_q_tgt : IsOpen e_q.target := isOpen_extChartAt_target q
  have hq_src : q ∈ e_q.source := mem_extChartAt_source q
  have hcont_symm : ContinuousOn e_p.symm e_p.target := (contMDiffOn_extChartAt_symm (n := ∞) p).continuousOn
  have hU_nhds : e_p.target ∩ e_p.symm ⁻¹' e_q.source ∈ 𝓝 y := by
    have h1 : e_p.target ∈ 𝓝 y := hopen_p.mem_nhds hy
    have h2 : e_p.symm ⁻¹' e_q.source ∈ 𝓝 y :=
      (hcont_symm.continuousAt h1).preimage_mem_nhds (hopen_q_src.mem_nhds hq_src)
    exact Filter.inter_mem h1 h2
  have hφ_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ φ z := by
    filter_upwards [hU_nhds] with z hz
    have hds : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ e_p.symm z :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (hopen_p.mem_nhds hz.1)
    have hqz : e_p.symm z ∈ (chartAt Model4 q).source := by
      rw [← extChartAt_source (𝓘(ℝ, Model4)) q]; exact hz.2
    have hde : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ e_q (e_p.symm z) :=
      contMDiffAt_extChartAt' (n := ∞) hqz
    exact (hde.comp z hds).contDiffAt
  have hJdet : (jacMat φ y).det ≠ 0 := by
    let ψ : Model4 → Model4 := e_p ∘ e_q.symm
    have hφy : φ y = e_q q := rfl
    have hφy_tgt : φ y ∈ e_q.target := mem_extChartAt_target q
    have hψ_at : ContDiffAt ℝ ∞ ψ (φ y) := by
      have hds : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ e_q.symm (φ y) :=
        (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt (hopen_q_tgt.mem_nhds hφy_tgt)
      have hqp : e_q.symm (φ y) ∈ (chartAt Model4 p).source := by
        have hleft : e_q.symm (φ y) = q := e_q.left_inv hq_src
        rw [hleft, ← extChartAt_source (𝓘(ℝ, Model4)) p]
        exact e_p.map_target hy
      have hde : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ e_p (e_q.symm (φ y)) :=
        contMDiffAt_extChartAt' (n := ∞) hqp
      exact (hde.comp (φ y) hds).contDiffAt
    have hcomp_id : (ψ ∘ φ) =ᶠ[𝓝 y] id := by
      filter_upwards [hU_nhds] with z hz
      show e_p (e_q.symm (e_q (e_p.symm z))) = z
      rw [e_q.left_inv hz.2, e_p.right_inv hz.1]
    have hmul : jacMat ψ (φ y) * jacMat φ y = 1 := by
      ext a j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h0 : partialDeriv (fun z => (ψ (φ z)).ofLp a) j y =
          partialDeriv (fun z => z.ofLp a) j y := by
        refine partialDeriv_congr ?_ j
        filter_upwards [hcomp_id] with z hz
        exact congr_arg (fun v : Model4 => v.ofLp a) hz
      rw [partialDeriv_ofLp_coord, Matrix.one_apply] at h0
      have hψa : DifferentiableAt ℝ (fun z : Model4 => (ψ z).ofLp a) (φ y) :=
        ((EuclideanSpace.proj a : Model4 →L[ℝ] ℝ).contDiff.contDiffAt.comp (φ y) hψ_at).differentiableAt (by simp)
      rw [partialDeriv_comp hψa (hφ_ev.self_of_nhds.differentiableAt (by simp)) j] at h0
      have hsum_eq : ∑ x : Fin 4, jacMat ψ (φ y) a x * jacMat φ y x j =
          ∑ x : Fin 4, partialDeriv (fun z => (φ z).ofLp x) j y *
            partialDeriv (fun z => (ψ z).ofLp a) x (φ y) :=
        Finset.sum_congr rfl fun x _ => by
          unfold jacMat; rw [Matrix.of_apply, Matrix.of_apply]; ring
      rw [hsum_eq, h0]
    intro hdet0
    have h1 := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmet_ev : ∀ i j : Fin 4, (fun z => metricInChart M p z i j) =ᶠ[𝓝 y]
      fun z => pullbackMetric φ (metricInChart M q) z i j := by
    intro i j
    filter_upwards [hU_nhds, hφ_ev] with z hz hzφ
    have hφz_tgt : φ z ∈ e_q.target := e_q.map_source hz.2
    have hsymm_eq : e_p.symm =ᶠ[𝓝 z] e_q.symm ∘ φ := by
      have hUz : e_p.target ∩ e_p.symm ⁻¹' e_q.source ∈ 𝓝 z := by
        have h1 : e_p.target ∈ 𝓝 z := hopen_p.mem_nhds hz.1
        have h2 : e_p.symm ⁻¹' e_q.source ∈ 𝓝 z :=
          (hcont_symm.continuousAt h1).preimage_mem_nhds (hopen_q_src.mem_nhds hz.2)
        exact Filter.inter_mem h1 h2
      filter_upwards [hUz] with w hw
      show e_p.symm w = e_q.symm (e_q (e_p.symm w))
      exact (e_q.left_inv hw.2).symm
    have hdeq : mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_p.symm z =
        (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_q.symm (φ z)).comp
          (fderiv ℝ φ z) := by
      have hd_eqs : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_q.symm (φ z) :=
        ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt (hopen_q_tgt.mem_nhds hφz_tgt)).mdifferentiableAt (by simp)
      have hd_φ : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) φ z :=
        (hzφ.differentiableAt (by simp)).mdifferentiableAt
      rw [hsymm_eq.mfderiv_eq, mfderiv_comp z hd_eqs hd_φ, mfderiv_eq_fderiv]
      rfl
    have hvec : ∀ k : Fin 4,
        mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_p.symm z (basisVec k) =
        ∑ a : Fin 4, jacMat φ z a k •
          mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_q.symm (φ z) (basisVec a) := by
      intro k
      let dq : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (e_q.symm (φ z)) :=
        mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_q.symm (φ z)
      have happ : mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_p.symm z (basisVec k) =
          dq (fderiv ℝ φ z (basisVec k)) :=
        congr_arg (fun L => L (basisVec k)) hdeq
      rw [happ]
      conv_lhs => rw [eq_sum_basisVec (fderiv ℝ φ z (basisVec k))]
      rw [map_sum dq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dq.map_smul, ← partialDeriv_ofLp_comp (hzφ.differentiableAt (by simp)) a k]
      rfl
    have hqz_eq : e_p.symm z = e_q.symm (φ z) := (e_q.left_inv hz.2).symm
    rw [pullbackMetric_apply]
    simp only [metricInChart, Matrix.of_apply]
    change inner ℝ (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_p.symm z (basisVec i))
      (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_p.symm z (basisVec j)) = _
    rw [hvec i, hvec j]
    have hlin : ∀ (u v : Fin 4 → TangentSpace (𝓘(ℝ, Model4)) (e_p.symm z)) (c d : Fin 4 → ℝ),
        inner ℝ (∑ a : Fin 4, c a • u a) (∑ b : Fin 4, d b • v b) =
        ∑ a : Fin 4, ∑ b : Fin 4, c a * d b * inner ℝ (u a) (v b) := by
      intro u v c d
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    have hcast_inner : ∀ {x₁ x₂ : M} (hx : x₁ = x₂) (u v : Model4),
        @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) x₁) _ u v =
        @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) x₂) _ u v := fun hx _ _ => by subst hx; rfl
    refine (hlin (fun a => mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_q.symm (φ z) (basisVec a))
                 (fun b => mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e_q.symm (φ z) (basisVec b))
                 (fun a => jacMat φ z a i) (fun b => jacMat φ z b j)).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact hcast_inner hqz_eq _ _
  have hf_ev : ∀ f : M → ℝ, funInChart M f p =ᶠ[𝓝 y] (funInChart M f q) ∘ φ := by
    intro f
    filter_upwards [hU_nhds] with z hz
    show f (e_p.symm z) = f (e_q.symm (e_q (e_p.symm z)))
    rw [e_q.left_inv hz.2]
  exact ⟨hφ_ev, hJdet, hmet_ev, hf_ev⟩

/-- Global scalar curvature function `R(q) = ∑ j k, g^{jk}(e_q q) Ric_{jk}(e_q q)` on `M`. -/
private noncomputable def globalScalarCurv
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)] (q : M) : ℝ :=
  scalarCurv (metricInChart M q) (extChartAt (𝓘(ℝ, Model4)) q q)

private lemma globalScalarCurv_eq_def
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)] (q : M) :
    globalScalarCurv M q =
      ∑ j : Fin 4, ∑ k : Fin 4,
        invMetricInChart M q (extChartAt (𝓘(ℝ, Model4)) q q) j k *
          ricciInChart M q j k (extChartAt (𝓘(ℝ, Model4)) q q) := rfl

private lemma scalarCurv_chart_eq_global [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    scalarCurv (metricInChart M p) y =
      globalScalarCurv M ((extChartAt (𝓘(ℝ, Model4)) p).symm y) := by
  let q := (extChartAt (𝓘(ℝ, Model4)) p).symm y
  let φ := (extChartAt (𝓘(ℝ, Model4)) q) ∘ (extChartAt (𝓘(ℝ, Model4)) p).symm
  obtain ⟨hφ_ev, hJdet, hmet_ev, _⟩ := metricInChart_eq_pullback_near M p hy
  have hq_tgt : φ y ∈ (extChartAt (𝓘(ℝ, Model4)) q).target := mem_extChartAt_target q
  have hgq_ev : ∀ᶠ w in 𝓝 (φ y), ∀ a b, ContDiffAt ℝ ∞ (fun v => metricInChart M q v a b) w := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hq_tgt] with w hw a b
    exact metricInChart_contDiffAt M q hw a b
  have hdetq : (metricInChart M q (φ y)).det ≠ 0 :=
    ne_of_gt (metricInChart_posDef M q hq_tgt).det_pos
  rw [scalarCurv_congr hmet_ev,
      pullback_scalarCurv hφ_ev hgq_ev (Eventually.of_forall fun w => metricInChart_comm M q w)
        hJdet hdetq]
  rfl

private lemma globalScalarCurv_continuous [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)] :
    Continuous (globalScalarCurv M) := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hp_src : p ∈ e.source := mem_extChartAt_source p
  have hp_tgt : e p ∈ e.target := mem_extChartAt_target p
  have hR_cont : ContinuousAt (scalarCurv (metricInChart M p)) (e p) :=
    (scalarCurv_contDiffAt (fun a b => metricInChart_contDiffAt M p hp_tgt a b)
      (ne_of_gt (metricInChart_posDef M p hp_tgt).det_pos)).continuousAt
  have hp_chart : p ∈ (chartAt Model4 p).source := by
    rw [← extChartAt_source (𝓘(ℝ, Model4)) p]; exact hp_src
  have he_cont : ContinuousAt e p := (contMDiffAt_extChartAt' (n := ∞) hp_chart).continuousAt
  have hcomp : ContinuousAt (scalarCurv (metricInChart M p) ∘ e) p := hR_cont.comp he_cont
  have heq : globalScalarCurv M =ᶠ[𝓝 p] scalarCurv (metricInChart M p) ∘ e := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hp_src] with x hx
    have h1 := scalarCurv_chart_eq_global M p (e.map_source hx)
    rw [e.left_inv hx] at h1
    exact h1.symm
  exact hcomp.congr heq.symm

private lemma soliton_eq_on_target [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (j k : Fin 4) :
    ricci (metricInChart M p) j k y + covHess (metricInChart M p) (funInChart M f p) j k y =
      lam * metricInChart M p y j k := by
  let q := (extChartAt (𝓘(ℝ, Model4)) p).symm y
  let φ := (extChartAt (𝓘(ℝ, Model4)) q) ∘ (extChartAt (𝓘(ℝ, Model4)) p).symm
  obtain ⟨hφ_ev, hJdet, hmet_ev, hf_ev⟩ := metricInChart_eq_pullback_near M p hy
  have hq_tgt : φ y ∈ (extChartAt (𝓘(ℝ, Model4)) q).target := mem_extChartAt_target q
  have hgq_ev : ∀ᶠ w in 𝓝 (φ y), ∀ a b, ContDiffAt ℝ ∞ (fun v => metricInChart M q v a b) w := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hq_tgt] with w hw a b
    exact metricInChart_contDiffAt M q hw a b
  have hfq_ev : ∀ᶠ w in 𝓝 (φ y), ContDiffAt ℝ ∞ (funInChart M f q) w := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hq_tgt] with w hw
    have h_esymm : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ (extChartAt (𝓘(ℝ, Model4)) q).symm w :=
      (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hw)
    exact (hsol.1.contMDiffAt.comp w h_esymm).contDiffAt
  have hdetq : (metricInChart M q (φ y)).det ≠ 0 :=
    ne_of_gt (metricInChart_posDef M q hq_tgt).det_pos
  have hcov_congr : covHess (metricInChart M p) (funInChart M f p) j k y =
      covHess (pullbackMetric φ (metricInChart M q)) ((funInChart M f q) ∘ φ) j k y := by
    unfold covHess
    have h1st : partialDeriv (funInChart M f p) k =ᶠ[𝓝 y] partialDeriv ((funInChart M f q) ∘ φ) k := by
      filter_upwards [(hf_ev f).eventually_nhds] with z hz; exact partialDeriv_congr hz k
    rw [partialDeriv_congr h1st j]
    congr 1
    refine Finset.sum_congr rfl fun l _ => by
      rw [christoffel_congr hmet_ev l j k, partialDeriv_congr (hf_ev f) l]
  rw [ricci_congr hmet_ev j k, hcov_congr, (hmet_ev j k).eq_of_nhds,
      pullback_ricci hφ_ev hgq_ev (Eventually.of_forall fun w => metricInChart_comm M q w) hJdet hdetq j k,
      pullback_covHess hφ_ev hgq_ev.self_of_nhds (metricInChart_comm M q (φ y)) hfq_ev hJdet hdetq j k,
      pullbackMetric_apply]
  have hsol_q : ∀ a b : Fin 4,
      ricci (metricInChart M q) a b (φ y) + covHess (metricInChart M q) (funInChart M f q) a b (φ y) =
        lam * metricInChart M q (φ y) a b := fun a b => hsol.2.2 q a b
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hab := hsol_q a b
  calc jacMat φ y a j * jacMat φ y b k * ricci (metricInChart M q) a b (φ y) +
        jacMat φ y a j * jacMat φ y b k * covHess (metricInChart M q) (funInChart M f q) a b (φ y)
      = jacMat φ y a j * jacMat φ y b k *
          (ricci (metricInChart M q) a b (φ y) + covHess (metricInChart M q) (funInChart M f q) a b (φ y)) := by ring
    _ = jacMat φ y a j * jacMat φ y b k * (lam * metricInChart M q (φ y) a b) := by rw [hab]
    _ = lam * (jacMat φ y a j * jacMat φ y b k * metricInChart M q (φ y) a b) := by ring

private lemma globalScalarCurv_chart_elliptic [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    (p : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) :
    let g := metricInChart M p
    let u := globalScalarCurv M ∘ (extChartAt (𝓘(ℝ, Model4)) p).symm
    let fp := funInChart M f p
    let b : Fin 4 → ℝ := fun k =>
      -(∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * christoffel g k i j y) -
        ∑ l : Fin 4, (g y)⁻¹ l k * partialDeriv fp l y
    (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * partialDeriv (partialDeriv u j) i y) +
      (∑ k : Fin 4, b k * partialDeriv u k y) - 2 * lam * u y ≤ 0 := by
  intro g u fp b
  have hopen : IsOpen (extChartAt (𝓘(ℝ, Model4)) p).target := isOpen_extChartAt_target p
  have hnhds : (extChartAt (𝓘(ℝ, Model4)) p).target ∈ 𝓝 y := hopen.mem_nhds hy
  have hg_ev : ∀ᶠ z in 𝓝 y, ∀ a b, ContDiffAt ℝ ∞ (fun w => g w a b) z := by
    filter_upwards [hnhds] with z hz a b; exact metricInChart_contDiffAt M p hz a b
  have hf_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ fp z := by
    filter_upwards [hnhds] with z hz
    have h_esymm := (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (hopen.mem_nhds hz)
    exact (hsol.1.contMDiffAt.comp z h_esymm).contDiffAt
  have hsol_ev : ∀ᶠ z in 𝓝 y, ∀ j k : Fin 4, ricci g j k z + covHess g fp j k z = lam * g z j k := by
    filter_upwards [hnhds] with z hz j k; exact soliton_eq_on_target M hsol p hz j k
  have hineq := soliton_elliptic_ineq hg_ev (metricInChart_comm M p) (metricInChart_posDef M p hy)
    hf_ev hsol_ev
  have hu_ev : u =ᶠ[𝓝 y] scalarCurv g := by
    filter_upwards [hnhds] with z hz; exact (scalarCurv_chart_eq_global M p hz).symm
  have hu_y : u y = scalarCurv g y := hu_ev.eq_of_nhds
  have hdu : ∀ k : Fin 4, partialDeriv u k y = partialDeriv (scalarCurv g) k y := fun k =>
    partialDeriv_congr hu_ev k
  have hd2u : ∀ i j : Fin 4, partialDeriv (partialDeriv u j) i y =
      partialDeriv (partialDeriv (scalarCurv g) j) i y := fun i j => by
    have h1 : partialDeriv u j =ᶠ[𝓝 y] partialDeriv (scalarCurv g) j := by
      filter_upwards [hu_ev.eventually_nhds] with z hz; exact partialDeriv_congr hz j
    exact partialDeriv_congr h1 i
  have hrew :
      (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * partialDeriv (partialDeriv u j) i y) +
        (∑ k : Fin 4, b k * partialDeriv u k y) - 2 * lam * u y =
      laplacian g (scalarCurv g) y -
        (∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * partialDeriv fp l y * partialDeriv (scalarCurv g) m y) -
        2 * lam * scalarCurv g y := by
    simp_rw [hd2u, hdu, hu_y]
    have hlap_split : laplacian g (scalarCurv g) y =
        (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * partialDeriv (partialDeriv (scalarCurv g) j) i y) -
        (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
          ∑ k : Fin 4, christoffel g k i j y * partialDeriv (scalarCurv g) k y) := by
      unfold laplacian covHess
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hb_split : ∑ k : Fin 4, b k * partialDeriv (scalarCurv g) k y =
        -(∑ k : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * christoffel g k i j y) *
          partialDeriv (scalarCurv g) k y) -
        (∑ k : Fin 4, (∑ l : Fin 4, (g y)⁻¹ l k * partialDeriv fp l y) *
          partialDeriv (scalarCurv g) k y) := by
      unfold b
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hswap1 :
        ∑ k : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j * christoffel g k i j y) *
          partialDeriv (scalarCurv g) k y =
        ∑ i : Fin 4, ∑ j : Fin 4, (g y)⁻¹ i j *
          ∑ k : Fin 4, christoffel g k i j y * partialDeriv (scalarCurv g) k y := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hswap2 :
        ∑ k : Fin 4, (∑ l : Fin 4, (g y)⁻¹ l k * partialDeriv fp l y) *
          partialDeriv (scalarCurv g) k y =
        ∑ l : Fin 4, ∑ m : Fin 4, (g y)⁻¹ l m * partialDeriv fp l y * partialDeriv (scalarCurv g) m y := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hlap_split, hb_split, hswap1, hswap2]
    ring
  linarith

end ManifoldChartBridge

section MaximumPrinciples

private lemma deriv2_nonneg_of_isLocalMin {g : ℝ → ℝ} (hmin : IsLocalMin g 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    0 ≤ deriv (deriv g) 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have hd_eq : ∀ h : ℝ → ℝ, deriv h = fun t => fderiv ℝ h t 1 := fun _ => rfl
  have hd_diff : ContDiffAt ℝ 1 (deriv g) 0 := by
    rw [hd_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hg.fderiv_right (m := 1) (by norm_num))
  have hd2_cont : ContinuousAt (deriv (deriv g)) 0 := by
    rw [hd_eq (deriv g)]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
      (hd_diff.fderiv_right (m := 0) (by norm_num))).continuousAt
  have hd2_neg : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (deriv g) t < 0 := hd2_cont.eventually (gt_mem_nhds hlt)
  have hd_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv g) t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (deriv g) t := hd_diff.eventually (by decide)
    filter_upwards [h1] with t ht; exact ht.differentiableAt one_ne_zero
  have hg_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t := by
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g t := hg.eventually (by decide)
    filter_upwards [h2] with t ht; exact ht.differentiableAt (by norm_num)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      g 0 ≤ g t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧ deriv (deriv g) t < 0 :=
    hmin.and (hg_diff_ev.and (hd_diff_ev.and hd2_neg))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  have hsub : Set.Icc (0 : ℝ) (δ / 2) ⊆ Metric.ball (0 : ℝ) δ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hanti_dg : StrictAntiOn (deriv g) (Set.Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
      (fun t ht => (hδ (hsub ht)).2.2.1.continuousAt.continuousWithinAt)
      (fun t ht => (hδ (hsub (Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)))).2.2.2)
  have hdg_neg : ∀ t ∈ Set.Ioo (0 : ℝ) (δ / 2), deriv g t < 0 := fun t ht => by
    have h := hanti_dg (Set.left_mem_Icc.mpr (by linarith)) (Set.Ioo_subset_Icc_self ht) ht.1
    linarith
  have hanti_g : StrictAntiOn g (Set.Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
      (fun t ht => (hδ (hsub ht)).2.1.continuousAt.continuousWithinAt)
      (fun t ht => hdg_neg t (by simpa [interior_Icc] using ht))
  have hgt : g (δ / 2) < g 0 :=
    hanti_g (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hge : g 0 ≤ g (δ / 2) := (hδ (hsub (Set.right_mem_Icc.mpr (by linarith)))).1
  linarith

private lemma directional_deriv2_eq_quad {u : Model4 → ℝ} {y : Model4}
    (hu : ContDiffAt ℝ 2 u y) (v : Model4) :
    deriv (deriv (fun t : ℝ => u (y + t • v))) 0 =
      ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * v.ofLp j * partialDeriv (partialDeriv u j) i y := by
  let γ : ℝ → Model4 := fun t => y + t • v
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    simpa [γ] using (hasDerivAt_id t).smul_const v |>.const_add y
  have hu_ev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 u z := hu.eventually (by decide)
  have h1st : deriv (u ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ j : Fin 4, v.ofLp j * partialDeriv u j (γ t) := by
    have hcomp_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (γ t) :=
      (hγ_cd.continuous.continuousAt).eventually (by rwa [hγ0])
    filter_upwards [hcomp_ev] with t ht
    have hhd : HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) v) t :=
      (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    rw [hhd.deriv, fderiv_apply_eq_sum_partialDeriv]
  have hpd_diff : ∀ j : Fin 4, DifferentiableAt ℝ (partialDeriv u j) y := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).contDiff.contDiffAt.comp y
      (hu.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  change deriv (deriv (u ∘ γ)) 0 = _
  rw [h1st.deriv_eq]
  have hhd_sum : HasDerivAt (fun t => ∑ j : Fin 4, v.ofLp j * partialDeriv u j (γ t))
      (∑ j : Fin 4, v.ofLp j * (fderiv ℝ (partialDeriv u j) y v)) 0 := by
    have hterm : ∀ j : Fin 4, HasDerivAt (fun t => v.ofLp j * partialDeriv u j (γ t))
        (v.ofLp j * (fderiv ℝ (partialDeriv u j) y v)) 0 := fun j => by
      have h1 : HasDerivAt (fun t => partialDeriv u j (γ t))
          (fderiv ℝ (partialDeriv u j) y v) 0 := by
        have hpd_j : HasFDerivAt (partialDeriv u j) (fderiv ℝ (partialDeriv u j) y) (γ 0) := by
          rw [hγ0]; exact (hpd_diff j).hasFDerivAt
        exact hpd_j.comp_hasDerivAt 0 (hγ_deriv 0)
      exact h1.const_mul (v.ofLp j)
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  rw [hhd_sum.deriv]
  simp_rw [fderiv_apply_eq_sum_partialDeriv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma posDef_trace_hess_nonneg_of_isLocalMin {u : Model4 → ℝ} {y : Model4}
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hmin : IsLocalMin u y) (hu : ContDiffAt ℝ 2 u y)
    (hA : A.PosDef) :
    0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, A i j * partialDeriv (partialDeriv u j) i y := by
  have hAh : A.IsHermitian := hA.isHermitian
  let μ := hAh.eigenvalues
  let U := (hAh.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  have hμ_pos : ∀ a : Fin 4, 0 < μ a := hA.eigenvalues_pos
  have hspec : A = U * Matrix.diagonal μ * Uᵀ := by
    have h := hAh.spectral_theorem
    simpa [U, μ, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hA_entry : ∀ i j : Fin 4, A i j = ∑ a : Fin 4, μ a * U i a * U j a := fun i j => by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hquad :
      ∑ i : Fin 4, ∑ j : Fin 4, A i j * partialDeriv (partialDeriv u j) i y =
      ∑ a : Fin 4, μ a * ∑ i : Fin 4, ∑ j : Fin 4,
        U i a * U j a * partialDeriv (partialDeriv u j) i y := by
    simp_rw [hA_entry, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  refine Finset.sum_nonneg fun a _ => mul_nonneg (le_of_lt (hμ_pos a)) ?_
  let v : Model4 := WithLp.toLp 2 (fun i : Fin 4 => U i a)
  have hv_cd : ContDiffAt ℝ 2 (fun t : ℝ => u (y + t • v)) 0 := by
    have hγ : ContDiffAt ℝ 2 (fun t : ℝ => y + t • v) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hu0 : ContDiffAt ℝ 2 u (y + (0 : ℝ) • v) := by simpa using hu
    exact hu0.comp 0 hγ
  have hv_min : IsLocalMin (fun t : ℝ => u (y + t • v)) 0 := by
    have hγ_cont : ContinuousAt (fun t : ℝ => y + t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmin_ev : ∀ᶠ z in 𝓝 y, u y ≤ u z := hmin
    have hmin' : ∀ᶠ z in 𝓝 (y + (0 : ℝ) • v), u (y + (0 : ℝ) • v) ≤ u z := by
      simpa only [zero_smul, add_zero] using hmin_ev
    exact hγ_cont.eventually hmin'
  have hnn := deriv2_nonneg_of_isLocalMin hv_min hv_cd
  rw [directional_deriv2_eq_quad hu v] at hnn
  exact hnn

private lemma globalScalarCurv_nonneg
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    (hnonempty : Nonempty M) (p : M) :
    0 ≤ globalScalarCurv M p := by
  obtain ⟨p₀, _, hp₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (globalScalarCurv_continuous M).continuousOn
  have hp₀_le : ∀ q : M, globalScalarCurv M p₀ ≤ globalScalarCurv M q :=
    fun q => hp₀_min (Set.mem_univ q)
  let e := extChartAt (𝓘(ℝ, Model4)) p₀
  let y₀ := e p₀
  have hy₀ : y₀ ∈ e.target := mem_extChartAt_target p₀
  let u := globalScalarCurv M ∘ e.symm
  have hu_min : IsLocalMin u y₀ := by
    refine Filter.Eventually.of_forall fun z => ?_
    change globalScalarCurv M (e.symm y₀) ≤ globalScalarCurv M (e.symm z)
    rw [e.left_inv (mem_extChartAt_source p₀)]
    exact hp₀_le (e.symm z)
  have hu_cd : ContDiffAt ℝ ∞ u y₀ := by
    have heq : u =ᶠ[𝓝 y₀] scalarCurv (metricInChart M p₀) := by
      filter_upwards [(isOpen_extChartAt_target p₀).mem_nhds hy₀] with z hz
      exact (scalarCurv_chart_eq_global M p₀ hz).symm
    exact (scalarCurv_contDiffAt (fun a b => metricInChart_contDiffAt M p₀ hy₀ a b)
      (ne_of_gt (metricInChart_posDef M p₀ hy₀).det_pos)).congr_of_eventuallyEq heq
  have hdu0 : ∀ k : Fin 4, partialDeriv u k y₀ = 0 := fun k => by
    unfold partialDeriv
    rw [hu_min.fderiv_eq_zero]
    rfl
  have hhess_nn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
      (metricInChart M p₀ y₀)⁻¹ i j * partialDeriv (partialDeriv u j) i y₀ :=
    posDef_trace_hess_nonneg_of_isLocalMin hu_min (contDiffAt_infty_to_two hu_cd)
      (metricInChart_posDef M p₀ hy₀).inv
  have hell := globalScalarCurv_chart_elliptic M hsol p₀ hy₀
  change (∑ i : Fin 4, ∑ j : Fin 4, (metricInChart M p₀ y₀)⁻¹ i j * partialDeriv (partialDeriv u j) i y₀) +
      (∑ k : Fin 4, (-(∑ i : Fin 4, ∑ j : Fin 4, (metricInChart M p₀ y₀)⁻¹ i j *
          christoffel (metricInChart M p₀) k i j y₀) -
        ∑ l : Fin 4, (metricInChart M p₀ y₀)⁻¹ l k * partialDeriv (funInChart M f p₀) l y₀) *
          partialDeriv u k y₀) - 2 * lam * u y₀ ≤ 0 at hell
  simp only [hdu0, mul_zero, Finset.sum_const_zero, add_zero] at hell
  have huy₀ : u y₀ = globalScalarCurv M p₀ := by
    change globalScalarCurv M (e.symm (e p₀)) = globalScalarCurv M p₀
    rw [e.left_inv (mem_extChartAt_source p₀)]
  rw [huy₀] at hell
  have hR0_nn : 0 ≤ globalScalarCurv M p₀ := by nlinarith [hsol.2.1]
  exact hR0_nn.trans (hp₀_le p)

private lemma norm_sq_sub_eq_sum (x x₀ : Model4) :
    ‖x - x₀‖ ^ 2 = ∑ k : Fin 4, (x.ofLp k - x₀.ofLp k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private lemma partialDeriv_norm_sq_sub (x₀ x : Model4) (i : Fin 4) :
    partialDeriv (fun z : Model4 => ‖z - x₀‖ ^ 2) i x = 2 * (x.ofLp i - x₀.ofLp i) := by
  have heq : (fun z : Model4 => ‖z - x₀‖ ^ 2) =
      fun z => ∑ k : Fin 4, (z.ofLp k - x₀.ofLp k) ^ 2 := by
    ext z; exact norm_sq_sub_eq_sum z x₀
  rw [heq]
  have hd : ∀ k : Fin 4, DifferentiableAt ℝ (fun z : Model4 => (z.ofLp k - x₀.ofLp k) ^ 2) x :=
    fun k => (((EuclideanSpace.proj k : Model4 →L[ℝ] ℝ).differentiableAt).fun_sub
      (differentiableAt_const _)).pow 2
  rw [partialDeriv_sum Finset.univ (fun k z => (z.ofLp k - x₀.ofLp k) ^ 2) (fun k _ => hd k) i]
  have hterm : ∀ k : Fin 4,
      partialDeriv (fun z : Model4 => (z.ofLp k - x₀.ofLp k) ^ 2) i x =
      (2 * (x.ofLp k - x₀.ofLp k)) * (1 : Matrix (Fin 4) (Fin 4) ℝ) k i := fun k => by
    have hsq : (fun z : Model4 => (z.ofLp k - x₀.ofLp k) ^ 2) =
        fun z => (z.ofLp k - x₀.ofLp k) * (z.ofLp k - x₀.ofLp k) := by ext z; ring
    have hpk : DifferentiableAt ℝ (fun z : Model4 => z.ofLp k) x :=
      (EuclideanSpace.proj k : Model4 →L[ℝ] ℝ).differentiableAt
    have hlin : DifferentiableAt ℝ (fun z : Model4 => z.ofLp k - x₀.ofLp k) x :=
      hpk.fun_sub (differentiableAt_const _)
    rw [hsq, partialDeriv_mul hlin hlin i,
        partialDeriv_sub hpk (differentiableAt_const _) i,
        partialDeriv_const, sub_zero, partialDeriv_ofLp_coord]
    ring
  simp_rw [hterm]
  exact sum_mul_one (fun k => 2 * (x.ofLp k - x₀.ofLp k)) i

private lemma partialDeriv_hopf_barrier (x₀ : Model4) (α r : ℝ) (x : Model4) (i : Fin 4) :
    partialDeriv (fun z : Model4 => Real.exp (-α * ‖z - x₀‖ ^ 2) - Real.exp (-α * r ^ 2)) i x =
      (-2 * α * (x.ofLp i - x₀.ofLp i)) * Real.exp (-α * ‖x - x₀‖ ^ 2) := by
  have hnsq_diff : DifferentiableAt ℝ (fun z : Model4 => ‖z - x₀‖ ^ 2) x := by
    have heq : (fun z : Model4 => ‖z - x₀‖ ^ 2) =
        fun z => ∑ k : Fin 4, (z.ofLp k - x₀.ofLp k) ^ 2 := by ext z; exact norm_sq_sub_eq_sum z x₀
    rw [heq]
    exact DifferentiableAt.fun_sum fun k _ =>
      (((EuclideanSpace.proj k : Model4 →L[ℝ] ℝ).differentiableAt).fun_sub
        (differentiableAt_const _)).pow 2
  have hexp_diff : DifferentiableAt ℝ (fun z : Model4 => Real.exp (-α * ‖z - x₀‖ ^ 2)) x :=
    ((differentiableAt_const (-α)).fun_mul hnsq_diff).exp
  rw [partialDeriv_sub hexp_diff (differentiableAt_const _) i, partialDeriv_const, sub_zero]
  have hf : HasFDerivAt (Real.exp ∘ fun z : Model4 => -α * ‖z - x₀‖ ^ 2)
      (Real.exp (-α * ‖x - x₀‖ ^ 2) • fderiv ℝ (fun z : Model4 => -α * ‖z - x₀‖ ^ 2) x) x :=
    (Real.hasDerivAt_exp (-α * ‖x - x₀‖ ^ 2)).comp_hasFDerivAt x
      (((differentiableAt_const (-α)).fun_mul hnsq_diff).hasFDerivAt)
  unfold partialDeriv
  change fderiv ℝ (Real.exp ∘ fun z : Model4 => -α * ‖z - x₀‖ ^ 2) x (basisVec i) = _
  rw [hf.fderiv, _root_.smul_apply, smul_eq_mul]
  have hlin : fderiv ℝ (fun z : Model4 => -α * ‖z - x₀‖ ^ 2) x (basisVec i) =
      (-α) * (2 * (x.ofLp i - x₀.ofLp i)) := by
    change partialDeriv (fun z : Model4 => -α * ‖z - x₀‖ ^ 2) i x = _
    rw [partialDeriv_const_mul hnsq_diff (-α) i, partialDeriv_norm_sq_sub]
  rw [hlin]
  ring

private lemma partialDeriv2_hopf_barrier (x₀ : Model4) (α r : ℝ) (x : Model4) (i j : Fin 4) :
    partialDeriv
      (partialDeriv (fun z : Model4 => Real.exp (-α * ‖z - x₀‖ ^ 2) - Real.exp (-α * r ^ 2)) j) i x =
      (4 * α ^ 2 * (x.ofLp i - x₀.ofLp i) * (x.ofLp j - x₀.ofLp j) -
        2 * α * (1 : Matrix (Fin 4) (Fin 4) ℝ) j i) * Real.exp (-α * ‖x - x₀‖ ^ 2) := by
  have heq : partialDeriv (fun z : Model4 => Real.exp (-α * ‖z - x₀‖ ^ 2) - Real.exp (-α * r ^ 2)) j =
      fun z => (-2 * α * (z.ofLp j - x₀.ofLp j)) * Real.exp (-α * ‖z - x₀‖ ^ 2) := by
    ext z; exact partialDeriv_hopf_barrier x₀ α r z j
  rw [heq]
  have hnsq_diff : DifferentiableAt ℝ (fun z : Model4 => ‖z - x₀‖ ^ 2) x := by
    have hs : (fun z : Model4 => ‖z - x₀‖ ^ 2) =
        fun z => ∑ k : Fin 4, (z.ofLp k - x₀.ofLp k) ^ 2 := by ext z; exact norm_sq_sub_eq_sum z x₀
    rw [hs]
    exact DifferentiableAt.fun_sum fun k _ =>
      (((EuclideanSpace.proj k : Model4 →L[ℝ] ℝ).differentiableAt).fun_sub
        (differentiableAt_const _)).pow 2
  have hlin_diff : DifferentiableAt ℝ (fun z : Model4 => -2 * α * (z.ofLp j - x₀.ofLp j)) x :=
    (differentiableAt_const _).fun_mul
      (((EuclideanSpace.proj j : Model4 →L[ℝ] ℝ).differentiableAt).fun_sub (differentiableAt_const _))
  have hexp_diff : DifferentiableAt ℝ (fun z : Model4 => Real.exp (-α * ‖z - x₀‖ ^ 2)) x :=
    ((differentiableAt_const (-α)).fun_mul hnsq_diff).exp
  rw [partialDeriv_mul hlin_diff hexp_diff i]
  have hd1 : partialDeriv (fun z : Model4 => -2 * α * (z.ofLp j - x₀.ofLp j)) i x =
      -2 * α * (1 : Matrix (Fin 4) (Fin 4) ℝ) j i := by
    have hpj : DifferentiableAt ℝ (fun z : Model4 => z.ofLp j) x :=
      (EuclideanSpace.proj j : Model4 →L[ℝ] ℝ).differentiableAt
    rw [partialDeriv_const_mul (hpj.fun_sub (differentiableAt_const _)),
        partialDeriv_sub hpj (differentiableAt_const _) i,
        partialDeriv_const, sub_zero, partialDeriv_ofLp_coord]
  have hd2 : partialDeriv (fun z : Model4 => Real.exp (-α * ‖z - x₀‖ ^ 2)) i x =
      (-2 * α * (x.ofLp i - x₀.ofLp i)) * Real.exp (-α * ‖x - x₀‖ ^ 2) := by
    have h0 := partialDeriv_hopf_barrier x₀ α r x i
    rw [partialDeriv_sub hexp_diff (differentiableAt_const _) i, partialDeriv_const, sub_zero] at h0
    exact h0
  rw [hd1, hd2]
  ring

private lemma hopf_barrier_contDiff (x₀ : Model4) (α r : ℝ) :
    ContDiff ℝ 2 (fun z : Model4 => Real.exp (-α * ‖z - x₀‖ ^ 2) - Real.exp (-α * r ^ 2)) := by
  have hnsq : ContDiff ℝ 2 (fun z : Model4 => ‖z - x₀‖ ^ 2) := by
    have hs : (fun z : Model4 => ‖z - x₀‖ ^ 2) =
        fun z => ∑ k : Fin 4, (z.ofLp k - x₀.ofLp k) ^ 2 := by ext z; exact norm_sq_sub_eq_sum z x₀
    rw [hs]
    exact ContDiff.sum fun k _ =>
      ((EuclideanSpace.proj k : Model4 →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2
  exact ((contDiff_const.mul hnsq).exp).sub contDiff_const

private lemma hopf_barrier_exists
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {b : Model4 → Fin 4 → ℝ}
    {lam : ℝ} {U : Set Model4} {x₀ z₀ : Model4} {r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hz₀_dist : ‖z₀ - x₀‖ = r)
    (hball_sub : Metric.closedBall x₀ r ⊆ U)
    (hg_cont : ∀ i j, ContinuousOn (fun x => (g x)⁻¹ i j) U)
    (hg_pos : ∀ x ∈ U, ((g x)⁻¹).PosDef)
    (hb_cont : ∀ k, ContinuousOn (fun x => b x k) U) :
    ∃ α : ℝ, 0 < α ∧
      ∀ x : Model4, r / 2 ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ r →
        let v : Model4 → ℝ := fun z => Real.exp (-α * ‖z - x₀‖ ^ 2) - Real.exp (-α * r ^ 2)
        0 < (∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * partialDeriv (partialDeriv v j) i x) +
          (∑ k : Fin 4, b x k * partialDeriv v k x) - 2 * lam * v x := by
  let A : Set Model4 := {x : Model4 | r / 2 ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ r}
  have hA_sub : A ⊆ U := fun x hx => hball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have hA_compact : IsCompact A := by
    have hclosed : IsClosed A :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    exact (isCompact_closedBall x₀ r).of_isClosed_subset hclosed
      (fun x hx => by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have hA_nonempty : A.Nonempty := ⟨z₀, ⟨by rw [hz₀_dist]; linarith, by rw [hz₀_dist]⟩⟩
  let Q : Model4 → ℝ := fun x =>
    ∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * (x.ofLp i - x₀.ofLp i) * (x.ofLp j - x₀.ofLp j)
  have hQ_cont : ContinuousOn Q A := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((hg_cont i j).mono hA_sub).mul
      (((EuclideanSpace.proj i : Model4 →L[ℝ] ℝ).continuous.sub continuous_const).continuousOn)).mul
      (((EuclideanSpace.proj j : Model4 →L[ℝ] ℝ).continuous.sub continuous_const).continuousOn)
  obtain ⟨xq, hxqA, hxq_min⟩ := hA_compact.exists_isMinOn hA_nonempty hQ_cont
  have hc₀_pos : 0 < Q xq := by
    let dx : Fin 4 → ℝ := fun i => xq.ofLp i - x₀.ofLp i
    have hne : dx ≠ 0 := by
      intro h0
      have hnorm0 : ‖xq - x₀‖ = 0 := by
        have hsq : ‖xq - x₀‖ ^ 2 = 0 := by
          rw [norm_sq_sub_eq_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi : dx i = 0 := congr_fun h0 i
          simp [dx] at hi
          simp [hi]
        exact sq_eq_zero_iff.mp hsq
      linarith [hxqA.1]
    have hpd : 0 < star dx ⬝ᵥ ((g xq)⁻¹ *ᵥ dx) :=
      ((Matrix.posDef_iff_dotProduct_mulVec.mp (hg_pos xq (hA_sub hxqA))).2) hne
    have heq : Q xq = star dx ⬝ᵥ ((g xq)⁻¹ *ᵥ dx) := by
      simp only [Q, dx, dotProduct, mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [heq]
  set c₀ := Q xq
  let Bcoef : Model4 → ℝ := fun x =>
    2 * (∑ i : Fin 4, (g x)⁻¹ i i) + 2 * (∑ k : Fin 4, b x k * (x.ofLp k - x₀.ofLp k))
  have hB_cont : ContinuousOn Bcoef A := by
    refine (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => (hg_cont i i).mono hA_sub)).add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
        ((hb_cont k).mono hA_sub).mul
          (((EuclideanSpace.proj k : Model4 →L[ℝ] ℝ).continuous.sub continuous_const).continuousOn)))
  obtain ⟨xb, hxbA, hxb_max⟩ := hA_compact.exists_isMaxOn hA_nonempty hB_cont
  set M₀ := max 0 (Bcoef xb)
  have hM₀_ge : ∀ x ∈ A, Bcoef x ≤ M₀ := fun x hx => (hxb_max hx).trans (le_max_right _ _)
  have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
  set α : ℝ := max 1 ((M₀ + 2 * lam + 1) / (4 * c₀)) + 1
  have hα_pos : 0 < α := by positivity
  have hα_ge1 : 1 ≤ α := by linarith [le_max_left 1 ((M₀ + 2 * lam + 1) / (4 * c₀))]
  have hα_quad : 0 < 4 * α ^ 2 * c₀ - α * M₀ - 2 * lam := by
    have h1 : (M₀ + 2 * lam + 1) / (4 * c₀) < α := by
      linarith [le_max_right 1 ((M₀ + 2 * lam + 1) / (4 * c₀))]
    have h2 : M₀ + 2 * lam + 1 < 4 * α * c₀ := by
      have h1' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * c₀)).mp h1
      linarith
    nlinarith [sq_nonneg (α - 1)]
  refine ⟨α, hα_pos, fun x hx1 hx2 => ?_⟩
  intro v
  have hxA : x ∈ A := ⟨hx1, hx2⟩
  have hQge : c₀ ≤ Q x := hxq_min hxA
  have hBle : Bcoef x ≤ M₀ := hM₀_ge x hxA
  have hexp_pos : 0 < Real.exp (-α * ‖x - x₀‖ ^ 2) := Real.exp_pos _
  have h2nd :
      ∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * partialDeriv (partialDeriv v j) i x =
      (4 * α ^ 2 * Q x - 2 * α * ∑ i : Fin 4, (g x)⁻¹ i i) * Real.exp (-α * ‖x - x₀‖ ^ 2) := by
    have hsub : ∀ i j : Fin 4,
        (g x)⁻¹ i j * partialDeriv (partialDeriv v j) i x =
        (4 * α ^ 2 * ((g x)⁻¹ i j * (x.ofLp i - x₀.ofLp i) * (x.ofLp j - x₀.ofLp j)) -
          2 * α * ((g x)⁻¹ i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) j i)) *
          Real.exp (-α * ‖x - x₀‖ ^ 2) := fun i j => by
      dsimp only [v]
      rw [partialDeriv2_hopf_barrier]; ring
    have htr : ∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) j i =
        ∑ i : Fin 4, (g x)⁻¹ i i :=
      Finset.sum_congr rfl fun i _ => sum_mul_one (fun j => (g x)⁻¹ i j) i
    calc ∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * partialDeriv (partialDeriv v j) i x
        = (∑ i : Fin 4, ∑ j : Fin 4,
            (4 * α ^ 2 * ((g x)⁻¹ i j * (x.ofLp i - x₀.ofLp i) * (x.ofLp j - x₀.ofLp j)) -
              2 * α * ((g x)⁻¹ i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) j i))) *
            Real.exp (-α * ‖x - x₀‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => hsub i j
      _ = (4 * α ^ 2 * Q x - 2 * α * ∑ i : Fin 4, (g x)⁻¹ i i) * Real.exp (-α * ‖x - x₀‖ ^ 2) := by
            congr 1
            rw [← htr]
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            rfl
  have h1st :
      ∑ k : Fin 4, b x k * partialDeriv v k x =
      (-2 * α * ∑ k : Fin 4, b x k * (x.ofLp k - x₀.ofLp k)) * Real.exp (-α * ‖x - x₀‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [v]
    rw [partialDeriv_hopf_barrier]; ring
  rw [h2nd, h1st]
  have hfact :
      (4 * α ^ 2 * Q x - 2 * α * ∑ i : Fin 4, (g x)⁻¹ i i) * Real.exp (-α * ‖x - x₀‖ ^ 2) +
      (-2 * α * ∑ k : Fin 4, b x k * (x.ofLp k - x₀.ofLp k)) * Real.exp (-α * ‖x - x₀‖ ^ 2) -
      2 * lam * (Real.exp (-α * ‖x - x₀‖ ^ 2) - Real.exp (-α * r ^ 2)) =
      (4 * α ^ 2 * Q x - α * Bcoef x - 2 * lam) * Real.exp (-α * ‖x - x₀‖ ^ 2) +
      2 * lam * Real.exp (-α * r ^ 2) := by
    dsimp only [Bcoef]; ring
  change 0 < (4 * α ^ 2 * Q x - 2 * α * ∑ i : Fin 4, (g x)⁻¹ i i) * Real.exp (-α * ‖x - x₀‖ ^ 2) +
    (-2 * α * ∑ k : Fin 4, b x k * (x.ofLp k - x₀.ofLp k)) * Real.exp (-α * ‖x - x₀‖ ^ 2) -
    2 * lam * (Real.exp (-α * ‖x - x₀‖ ^ 2) - Real.exp (-α * r ^ 2))
  rw [hfact]
  have hlead : 0 < 4 * α ^ 2 * Q x - α * Bcoef x - 2 * lam := by nlinarith
  have htail : 0 < 2 * lam * Real.exp (-α * r ^ 2) := by positivity
  nlinarith

private lemma hopf_annulus_contradiction
    {g : Model4 → Matrix (Fin 4) (Fin 4) ℝ} {b : Model4 → Fin 4 → ℝ}
    {u : Model4 → ℝ} {lam : ℝ} {U : Set Model4} {x₀ z₀ : Model4} {r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hz₀_dist : ‖z₀ - x₀‖ = r)
    (hball_sub : Metric.closedBall x₀ r ⊆ U) (hU_open : IsOpen U)
    (hg_cont : ∀ i j, ContinuousOn (fun x => (g x)⁻¹ i j) U)
    (hg_pos : ∀ x ∈ U, ((g x)⁻¹).PosDef)
    (hb_cont : ∀ k, ContinuousOn (fun x => b x k) U)
    (hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hu_nn : ∀ x ∈ U, 0 ≤ u x)
    (hu_pos_ball : ∀ x ∈ Metric.ball x₀ r, 0 < u x)
    (hu_z₀ : u z₀ = 0)
    (hell : ∀ x ∈ U,
      (∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * partialDeriv (partialDeriv u j) i x) +
      (∑ k : Fin 4, b x k * partialDeriv u k x) - 2 * lam * u x ≤ 0) :
    False := by
  let A : Set Model4 := {x : Model4 | r / 2 ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ r}
  have hA_sub : A ⊆ U := fun x hx => hball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have hA_compact : IsCompact A := by
    have hclosed : IsClosed A :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    exact (isCompact_closedBall x₀ r).of_isClosed_subset hclosed
      (fun x hx => by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2)
  have hA_nonempty : A.Nonempty := ⟨z₀, ⟨by rw [hz₀_dist]; linarith, by rw [hz₀_dist]⟩⟩
  obtain ⟨α, hα_pos, hLv_pos'⟩ := hopf_barrier_exists hlam hr hz₀_dist hball_sub hg_cont hg_pos hb_cont
  let v : Model4 → ℝ := fun x => Real.exp (-α * ‖x - x₀‖ ^ 2) - Real.exp (-α * r ^ 2)
  have hLv_pos : ∀ x ∈ A,
      0 < (∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * partialDeriv (partialDeriv v j) i x) +
        (∑ k : Fin 4, b x k * partialDeriv v k x) - 2 * lam * v x :=
    fun x hx => hLv_pos' x hx.1 hx.2
  -- 4. Minimum of u on the inner sphere S_in = {x | ‖x - x₀‖ = r / 2}
  let Sin : Set Model4 := {x : Model4 | ‖x - x₀‖ = r / 2}
  have hSin_sub_ball : Sin ⊆ Metric.ball x₀ r := fun x hx => by
    rw [Metric.mem_ball, dist_eq_norm, hx]; linarith
  have hSin_sub_A : Sin ⊆ A := fun x hx => by
    exact ⟨by rw [hx], by rw [hx]; linarith⟩
  have hSin_compact : IsCompact Sin :=
    hA_compact.of_isClosed_subset
      (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const) hSin_sub_A
  have hSin_nonempty : Sin.Nonempty := by
    refine ⟨x₀ + (1 / 2 : ℝ) • (z₀ - x₀), ?_⟩
    show ‖x₀ + (1 / 2 : ℝ) • (z₀ - x₀) - x₀‖ = r / 2
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hz₀_dist]
    ring
  have hu_cont_A : ContinuousOn u A := fun x hx => (hu_cd x (hA_sub hx)).continuousAt.continuousWithinAt
  obtain ⟨xs, hxsSin, hxs_min⟩ := hSin_compact.exists_isMinOn hSin_nonempty (hu_cont_A.mono hSin_sub_A)
  have hm_pos : 0 < u xs := hu_pos_ball xs (hSin_sub_ball hxsSin)
  let Vmax : ℝ := Real.exp (-α * (r / 2) ^ 2) - Real.exp (-α * r ^ 2)
  have hVmax_pos : 0 < Vmax := by
    have hlt : -α * r ^ 2 < -α * (r / 2) ^ 2 := by nlinarith [mul_pos hα_pos (sq_pos_of_pos hr)]
    exact sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
  set ε : ℝ := u xs / (2 * Vmax)
  have hε_pos : 0 < ε := by positivity
  -- 5. Show w := u - ε * v ≥ 0 everywhere on A
  let w : Model4 → ℝ := fun x => u x - ε * v x
  have hw_cont : ContinuousOn w A :=
    hu_cont_A.sub (continuousOn_const.mul (hopf_barrier_contDiff x₀ α r).continuous.continuousOn)
  obtain ⟨xm, hxmA, hxm_min⟩ := hA_compact.exists_isMinOn hA_nonempty hw_cont
  have hwm_nn : 0 ≤ w xm := by
    by_contra hwm_neg
    push Not at hwm_neg
    -- xm cannot lie on inner sphere (‖xm - x₀‖ = r / 2)
    have hnot_in : r / 2 < ‖xm - x₀‖ := by
      rcases lt_or_eq_of_le hxmA.1 with hlt | heq
      · exact hlt
      · exfalso
        have hmem : xm ∈ Sin := heq.symm
        have huxm : u xs ≤ u xm := hxs_min hmem
        have hvxm : v xm = Vmax := by
          change Real.exp (-α * ‖xm - x₀‖ ^ 2) - Real.exp (-α * r ^ 2) = Vmax
          rw [← heq]
        have hwxm : w xm = u xm - u xs / 2 := by
          change u xm - ε * v xm = u xm - u xs / 2
          rw [hvxm]
          dsimp only [ε]
          field_simp [ne_of_gt hVmax_pos]
        linarith
    -- xm cannot lie on outer sphere (‖xm - x₀‖ = r)
    have hnot_out : ‖xm - x₀‖ < r := by
      rcases lt_or_eq_of_le hxmA.2 with hlt | heq
      · exact hlt
      · exfalso
        have hvxm : v xm = 0 := by
          change Real.exp (-α * ‖xm - x₀‖ ^ 2) - Real.exp (-α * r ^ 2) = 0
          rw [heq, sub_self]
        have hwxm : w xm = u xm := by change u xm - ε * v xm = u xm; rw [hvxm, mul_zero, sub_zero]
        linarith [hu_nn xm (hA_sub hxmA)]
    -- Hence xm is an interior point of A, so w has a local minimum at xm!
    have hA_nhds : A ∈ 𝓝 xm := by
      let Aint : Set Model4 := {x : Model4 | r / 2 < ‖x - x₀‖ ∧ ‖x - x₀‖ < r}
      have hopen_int : IsOpen Aint :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
      exact Filter.mem_of_superset (hopen_int.mem_nhds ⟨hnot_in, hnot_out⟩)
        (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hw_locmin : IsLocalMin w xm := by
      filter_upwards [hA_nhds] with x hx; exact hxm_min hx
    have hw_cd : ContDiffAt ℝ 2 w xm :=
      (hu_cd xm (hA_sub hxmA)).sub (contDiffAt_const.mul (hopf_barrier_contDiff x₀ α r).contDiffAt)
    have hdw0 : ∀ k : Fin 4, partialDeriv w k xm = 0 := fun k => by
      unfold partialDeriv; rw [hw_locmin.fderiv_eq_zero]; rfl
    have hhess_w_nn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
        (g xm)⁻¹ i j * partialDeriv (partialDeriv w j) i xm :=
      posDef_trace_hess_nonneg_of_isLocalMin hw_locmin hw_cd (hg_pos xm (hA_sub hxmA))
    -- Linearity of L: L(w)(xm) = L(u)(xm) - ε * L(v)(xm) < 0
    have hdw_eq : ∀ k : Fin 4, partialDeriv w k xm = partialDeriv u k xm - ε * partialDeriv v k xm := by
      intro k
      have hu_d := (hu_cd xm (hA_sub hxmA)).differentiableAt (by norm_num)
      have hv_d : DifferentiableAt ℝ v xm :=
        ((hopf_barrier_contDiff x₀ α r).contDiffAt (x := xm)).differentiableAt (by norm_num)
      change partialDeriv (fun z => u z - ε * v z) k xm = _
      rw [partialDeriv_sub hu_d ((differentiableAt_const ε).fun_mul hv_d) k,
          partialDeriv_const_mul hv_d]
    have hd2w_eq : ∀ i j : Fin 4,
        partialDeriv (partialDeriv w j) i xm =
          partialDeriv (partialDeriv u j) i xm - ε * partialDeriv (partialDeriv v j) i xm := by
      intro i j
      have h1st_ev : partialDeriv w j =ᶠ[𝓝 xm] fun z => partialDeriv u j z - ε * partialDeriv v j z := by
        filter_upwards [hU_open.mem_nhds (hA_sub hxmA)] with z hz
        have hu_d := (hu_cd z hz).differentiableAt (by norm_num)
        have hv_d : DifferentiableAt ℝ v z :=
          ((hopf_barrier_contDiff x₀ α r).contDiffAt (x := z)).differentiableAt (by norm_num)
        change partialDeriv (fun q => u q - ε * v q) j z = _
        rw [partialDeriv_sub hu_d ((differentiableAt_const ε).fun_mul hv_d) j,
            partialDeriv_const_mul hv_d]
      rw [partialDeriv_congr h1st_ev i]
      have hdu_d : DifferentiableAt ℝ (partialDeriv u j) xm :=
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).contDiff.contDiffAt.comp xm
          ((hu_cd xm (hA_sub hxmA)).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have hdv_d : DifferentiableAt ℝ (partialDeriv v j) xm :=
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec j)).contDiff.contDiffAt.comp xm
          ((hopf_barrier_contDiff x₀ α r).contDiffAt.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      rw [partialDeriv_sub hdu_d ((differentiableAt_const ε).fun_mul hdv_d) i,
          partialDeriv_const_mul hdv_d]
    have hLw_eq :
        (∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv w j) i xm) +
        (∑ k : Fin 4, b xm k * partialDeriv w k xm) - 2 * lam * w xm =
        ((∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv u j) i xm) +
          (∑ k : Fin 4, b xm k * partialDeriv u k xm) - 2 * lam * u xm) -
        ε * ((∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv v j) i xm) +
          (∑ k : Fin 4, b xm k * partialDeriv v k xm) - 2 * lam * v xm) := by
      have h2split :
          ∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv w j) i xm =
          (∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv u j) i xm) -
          ε * (∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv v j) i xm) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [hd2w_eq i j]; ring
      have h1split :
          ∑ k : Fin 4, b xm k * partialDeriv w k xm =
          (∑ k : Fin 4, b xm k * partialDeriv u k xm) -
          ε * (∑ k : Fin 4, b xm k * partialDeriv v k xm) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [hdw_eq k]; ring
      rw [h2split, h1split]
      change _ - 2 * lam * (u xm - ε * v xm) = _
      ring
    have hLw_neg :
        (∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv w j) i xm) +
        (∑ k : Fin 4, b xm k * partialDeriv w k xm) - 2 * lam * w xm < 0 := by
      rw [hLw_eq]
      have h1 := hell xm (hA_sub hxmA)
      have h2 := hLv_pos xm hxmA
      nlinarith
    have hLw_ge :
        0 ≤ (∑ i : Fin 4, ∑ j : Fin 4, (g xm)⁻¹ i j * partialDeriv (partialDeriv w j) i xm) +
        (∑ k : Fin 4, b xm k * partialDeriv w k xm) - 2 * lam * w xm := by
      simp only [hdw0, mul_zero, Finset.sum_const_zero, add_zero]
      nlinarith
    linarith
  have hw_nn : ∀ x ∈ A, 0 ≤ w x := fun x hx => hwm_nn.trans (hxm_min hx)
  -- 6. Differentiate along the inward radial ray γ(t) = z₀ - t • (z₀ - x₀) at t = 0⁺
  let γ : ℝ → Model4 := fun t => z₀ - t • (z₀ - x₀)
  have hγ_sub : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), γ t ∈ A := fun t ht => by
    have hdiff : γ t - x₀ = (1 - t) • (z₀ - x₀) := by
      dsimp only [γ]; module
    have hnorm : ‖γ t - x₀‖ = (1 - t) * r := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), hz₀_dist]
    exact ⟨by rw [hnorm]; nlinarith [ht.2], by rw [hnorm]; nlinarith [ht.1]⟩
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγ_deriv : HasDerivAt γ (-(z₀ - x₀)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (z₀ - x₀)) (z₀ - x₀) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (z₀ - x₀)
    have h2 := (hasDerivAt_const (0 : ℝ) z₀).fun_sub h1
    simpa [γ] using h2
  have hu_locmin_z₀ : IsLocalMin u z₀ := by
    filter_upwards [hU_open.mem_nhds (hA_sub (by exact ⟨by rw [hz₀_dist]; linarith, by rw [hz₀_dist]⟩))] with x hx
    rw [hu_z₀]; exact hu_nn x hx
  have hduγ : HasDerivAt (u ∘ γ) 0 0 := by
    have h0 : HasFDerivAt u (fderiv ℝ u z₀) (γ 0) := by
      rw [hγ0]
      exact ((hu_cd z₀ (hA_sub ⟨by rw [hz₀_dist]; linarith, by rw [hz₀_dist]⟩)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hcomp := h0.comp_hasDerivAt 0 hγ_deriv
    rw [hu_locmin_z₀.fderiv_eq_zero] at hcomp
    simpa using hcomp
  have hdvγ : HasDerivAt (v ∘ γ) (2 * α * r ^ 2 * Real.exp (-α * r ^ 2)) 0 := by
    have heq : (v ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ =>
        Real.exp (-α * (1 - t) ^ 2 * r ^ 2) - Real.exp (-α * r ^ 2) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
      change Real.exp (-α * ‖γ t - x₀‖ ^ 2) - Real.exp (-α * r ^ 2) = _
      have hdiff : γ t - x₀ = (1 - t) • (z₀ - x₀) := by dsimp only [γ]; module
      have hnorm : ‖γ t - x₀‖ = (1 - t) * r := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith [Set.mem_Iio.mp ht]), hz₀_dist]
      rw [hnorm]; ring_nf
    have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-α * (1 - t) ^ 2 * r ^ 2) - Real.exp (-α * r ^ 2))
        (2 * α * r ^ 2 * Real.exp (-α * r ^ 2)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
        simpa using h
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2) 0 := by
        have hb := ha.fun_pow 2
        simpa using hb
      have h2 : HasDerivAt (fun t : ℝ => -α * (1 - t) ^ 2 * r ^ 2) (2 * α * r ^ 2) 0 := by
        have hc := (h1.const_mul (-α)).mul_const (r ^ 2)
        have hval : (-α) * (-2) * r ^ 2 = 2 * α * r ^ 2 := by ring
        rw [hval] at hc
        exact hc
      have h3 := (h2.exp).sub_const (Real.exp (-α * r ^ 2))
      have hval2 : Real.exp (-α * (1 - (0 : ℝ)) ^ 2 * r ^ 2) * (2 * α * r ^ 2) =
          2 * α * r ^ 2 * Real.exp (-α * r ^ 2) := by
        have h0' : -α * (1 - (0 : ℝ)) ^ 2 * r ^ 2 = -α * r ^ 2 := by ring
        rw [h0']; ring
      rw [hval2] at h3
      exact h3
    exact hd_exp.congr_of_eventuallyEq heq
  have hvγ0 : (v ∘ γ) 0 = 0 := by
    change Real.exp (-α * ‖γ 0 - x₀‖ ^ 2) - Real.exp (-α * r ^ 2) = 0
    rw [hγ0, hz₀_dist, sub_self]
  have huγ0 : (u ∘ γ) 0 = 0 := by
    change u (γ 0) = 0; rw [hγ0, hu_z₀]
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ε * (t⁻¹ * ((v ∘ γ) t - (v ∘ γ) 0)) ≤ t⁻¹ * ((u ∘ γ) t - (u ∘ γ) 0) := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hmem] with t ht
    have hwt : 0 ≤ u (γ t) - ε * v (γ t) := hw_nn (γ t) (hγ_sub t ht)
    rw [hvγ0, huγ0, sub_zero, sub_zero]
    have ht_inv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht.1)
    have hmul := mul_le_mul_of_nonneg_left (show ε * v (γ t) ≤ u (γ t) by linarith) ht_inv_nn
    simpa [Function.comp_apply, mul_left_comm] using hmul
  have ht_u : Tendsto (fun t : ℝ => t⁻¹ * ((u ∘ γ) t - (u ∘ γ) 0)) (𝓝[>] 0) (𝓝 0) := by
    simpa [slope_def_field, div_eq_inv_mul] using hduγ.tendsto_slope_zero_right
  have ht_v : Tendsto (fun t : ℝ => ε * (t⁻¹ * ((v ∘ γ) t - (v ∘ γ) 0))) (𝓝[>] 0)
      (𝓝 (ε * (2 * α * r ^ 2 * Real.exp (-α * r ^ 2)))) := by
    have h1 : Tendsto (fun t : ℝ => t⁻¹ * ((v ∘ γ) t - (v ∘ γ) 0)) (𝓝[>] 0)
        (𝓝 (2 * α * r ^ 2 * Real.exp (-α * r ^ 2))) := by
      simpa [slope_def_field, div_eq_inv_mul] using hdvγ.tendsto_slope_zero_right
    exact h1.const_mul ε
  have hle0 : ε * (2 * α * r ^ 2 * Real.exp (-α * r ^ 2)) ≤ 0 :=
    le_of_tendsto_of_tendsto ht_v ht_u hslope_le
  have hpos_final : 0 < ε * (2 * α * r ^ 2 * Real.exp (-α * r ^ 2)) := by positivity
  linarith

private lemma globalScalarCurv_pos
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Model4 M] [IsManifold (𝓘(ℝ, Model4)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
      (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientShrinkingRicciSoliton M f lam)
    (hpos_ex : ∃ p_pos : M, 4 * lam < globalScalarCurv M p_pos)
    (p : M) :
    0 < globalScalarCurv M p := by
  obtain ⟨p_pos, hp_pos⟩ := hpos_ex
  have hR_nn : ∀ q : M, 0 ≤ globalScalarCurv M q :=
    globalScalarCurv_nonneg M hsol ⟨p_pos⟩
  by_contra hnotpos
  have hRp0 : globalScalarCurv M p = 0 := le_antisymm (not_lt.mp hnotpos) (hR_nn p)
  -- Let P = {q : M | 0 < globalScalarCurv M q}. It is open, nonempty, and ≠ univ.
  let P : Set M := {q : M | 0 < globalScalarCurv M q}
  have hP_open : IsOpen P := isOpen_lt continuous_const (globalScalarCurv_continuous M)
  have hP_nonempty : P.Nonempty := ⟨p_pos, show 0 < globalScalarCurv M p_pos by linarith [hsol.2.1]⟩
  have hP_ne_univ : P ≠ Set.univ := fun h => by
    have hp_mem : p ∈ P := by rw [h]; trivial
    have hp_pos' : 0 < globalScalarCurv M p := hp_mem
    linarith
  -- Since M is connected, P is not closed, so ∃ p_* ∈ closure P \ P
  have hP_not_closed : ¬ IsClosed P := fun hcl => by
    rcases isClopen_iff.mp ⟨hcl, hP_open⟩ with hemp | huniv
    · exact hP_nonempty.ne_empty hemp
    · exact hP_ne_univ huniv
  have hfront : (closure P \ P).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hP_not_closed (closure_subset_iff_isClosed.mp h)
  obtain ⟨p_star, hp_star_cl, hp_star_notP⟩ := hfront
  have hRpstar0 : globalScalarCurv M p_star = 0 :=
    le_antisymm (not_lt.mp hp_star_notP) (hR_nn p_star)
  -- Work in the chart e := extChartAt p_star around y_star := e p_star
  let e := extChartAt (𝓘(ℝ, Model4)) p_star
  let y_star := e p_star
  have hy_star : y_star ∈ e.target := mem_extChartAt_target p_star
  have hopen_tgt : IsOpen e.target := isOpen_extChartAt_target p_star
  obtain ⟨δ', hδ'_pos, hball_δ'⟩ := Metric.isOpen_iff.mp hopen_tgt y_star hy_star
  set δ : ℝ := δ' / 4 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall y_star (3 * δ) ⊆ e.target := fun x hx =>
    hball_δ' (by
      rw [Metric.mem_ball]
      have hle : dist x y_star ≤ 3 * δ := Metric.mem_closedBall.mp hx
      linarith)
  -- Since p_star ∈ closure P, pick x₀ ∈ ball y_star δ with e.symm x₀ ∈ P
  have hp_star_chart : p_star ∈ (chartAt Model4 p_star).source := by
    rw [← extChartAt_source (𝓘(ℝ, Model4)) p_star]; exact mem_extChartAt_source p_star
  have hpre_nhds : e ⁻¹' Metric.ball y_star δ ∩ e.source ∈ 𝓝 p_star :=
    Filter.inter_mem
      ((contMDiffAt_extChartAt' (n := ∞) hp_star_chart).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds y_star hδ_pos))
      ((isOpen_extChartAt_source p_star).mem_nhds (mem_extChartAt_source p_star))
  obtain ⟨q₀, hq₀_nhds, hq₀_P⟩ := mem_closure_iff_nhds.mp hp_star_cl _ hpre_nhds
  let x₀ := e q₀
  have hx₀_ball : x₀ ∈ Metric.ball y_star δ := hq₀_nhds.1
  let u : Model4 → ℝ := globalScalarCurv M ∘ e.symm
  have hu_x₀_pos : 0 < u x₀ := by
    change 0 < globalScalarCurv M (e.symm (e q₀))
    rw [e.left_inv hq₀_nhds.2]
    exact hq₀_P
  have hu_ystar : u y_star = 0 := by
    change globalScalarCurv M (e.symm (e p_star)) = 0
    rw [e.left_inv (mem_extChartAt_source p_star)]
    exact hRpstar0
  -- Find closest zero z₀ of u in closedBall y_star (2 * δ) to x₀
  let K : Set Model4 := Metric.closedBall y_star (2 * δ) ∩ {z : Model4 | u z = 0}
  have hK_sub_tgt : K ⊆ e.target := fun z hz =>
    hcb_sub (Metric.closedBall_subset_closedBall (by linarith) hz.1)
  have hu_cont_tgt : ContinuousOn u e.target := fun z hz =>
    ((globalScalarCurv_continuous M).continuousAt.comp_continuousWithinAt
      ((contMDiffOn_extChartAt_symm (n := ∞) p_star).continuousOn z hz))
  have hK_compact : IsCompact K := by
    have hK_closed : IsClosed K := by
      have hcb_cl : IsClosed (Metric.closedBall y_star (2 * δ)) := Metric.isClosed_closedBall
      have hcb_sub_tgt : Metric.closedBall y_star (2 * δ) ⊆ e.target :=
        (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_sub
      have heqK : K = Metric.closedBall y_star (2 * δ) ∩
          ((fun z => u z) ⁻¹' {0}) := rfl
      have hcont_cb : ContinuousOn u (Metric.closedBall y_star (2 * δ)) :=
        hu_cont_tgt.mono hcb_sub_tgt
      exact hcont_cb.preimage_isClosed_of_isClosed hcb_cl isClosed_singleton
    exact (isCompact_closedBall y_star (2 * δ)).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_nonempty : K.Nonempty := ⟨y_star, Metric.mem_closedBall_self (by linarith), hu_ystar⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty
    (continuous_id.sub continuous_const).norm.continuousOn
  set r : ℝ := ‖z₀ - x₀‖
  have hr_pos : 0 < r := by
    have hne : z₀ ≠ x₀ := fun h => by
      have h0 : u x₀ = 0 := h ▸ hz₀K.2
      linarith
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hr_lt_δ : r < δ := by
    have hle : r ≤ ‖y_star - x₀‖ := hz₀_min ⟨Metric.mem_closedBall_self (by linarith), hu_ystar⟩
    have hlt : ‖y_star - x₀‖ < δ := by
      rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hx₀_ball
    linarith
  have hball_sub_cb2 : Metric.closedBall x₀ r ⊆ Metric.closedBall y_star (2 * δ) := fun x hx => by
    rw [Metric.mem_closedBall]
    have h1 : dist x x₀ ≤ r := Metric.mem_closedBall.mp hx
    have h2 : dist x₀ y_star < δ := Metric.mem_ball.mp hx₀_ball
    linarith [dist_triangle x x₀ y_star]
  have hball_sub_tgt : Metric.closedBall x₀ r ⊆ e.target :=
    hball_sub_cb2.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_sub)
  have hu_pos_ball : ∀ x ∈ Metric.ball x₀ r, 0 < u x := fun x hx => by
    have hnn : 0 ≤ u x := hR_nn (e.symm x)
    rcases lt_or_eq_of_le hnn with hpos | heq0
    · exact hpos
    · exfalso
      have hxK : x ∈ K := ⟨hball_sub_cb2 (Metric.ball_subset_closedBall hx), heq0.symm⟩
      have hge : r ≤ ‖x - x₀‖ := hz₀_min hxK
      have hlt : ‖x - x₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hx
      linarith
  -- Apply Hopf's boundary-point lemma on the chart target U = e.target
  let g := metricInChart M p_star
  let fp := funInChart M f p_star
  let b : Model4 → Fin 4 → ℝ := fun x k =>
    -(∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j * christoffel g k i j x) -
      ∑ l : Fin 4, (g x)⁻¹ l k * partialDeriv fp l x
  have hg_cont : ∀ i j : Fin 4, ContinuousOn (fun x => (g x)⁻¹ i j) e.target := fun i j x hx =>
    (contDiffAt_matrix_inv (fun a b => metricInChart_contDiffAt M p_star hx a b)
      (ne_of_gt (metricInChart_posDef M p_star hx).det_pos) i j).continuousAt.continuousWithinAt
  have hb_cont : ∀ k : Fin 4, ContinuousOn (fun x => b x k) e.target := by
    intro k x hx
    have hgs := fun a b => metricInChart_contDiffAt M p_star hx a b
    have hdet := ne_of_gt (metricInChart_posDef M p_star hx).det_pos
    have hfp : ContDiffAt ℝ ∞ fp x :=
      (hsol.1.contMDiffAt.comp x
        ((contMDiffOn_extChartAt_symm (n := ∞) p_star).contMDiffAt (hopen_tgt.mem_nhds hx))).contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun z => -(∑ i : Fin 4, ∑ j : Fin 4, (g z)⁻¹ i j * christoffel g k i j z) -
        ∑ l : Fin 4, (g z)⁻¹ l k * partialDeriv fp l z) x :=
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (contDiffAt_matrix_inv hgs hdet i j).mul (christoffel_contDiffAt hgs hdet k i j)).neg).sub
        (ContDiffAt.sum fun l _ =>
          (contDiffAt_matrix_inv hgs hdet l k).mul (partialDeriv_contDiffAt hfp l))
    exact h1.continuousAt.continuousWithinAt
  have hu_cd : ∀ x ∈ e.target, ContDiffAt ℝ 2 u x := fun x hx => by
    have heq : u =ᶠ[𝓝 x] scalarCurv g := by
      filter_upwards [hopen_tgt.mem_nhds hx] with z hz
      exact (scalarCurv_chart_eq_global M p_star hz).symm
    exact contDiffAt_infty_to_two ((scalarCurv_contDiffAt
      (fun a b => metricInChart_contDiffAt M p_star hx a b)
      (ne_of_gt (metricInChart_posDef M p_star hx).det_pos)).congr_of_eventuallyEq heq)
  exact hopf_annulus_contradiction hsol.2.1 hr_pos rfl hball_sub_tgt hopen_tgt
    hg_cont (fun x hx => (metricInChart_posDef M p_star hx).inv) hb_cont hu_cd
    (fun x _ => hR_nn (e.symm x)) hu_pos_ball hz₀K.2
    (fun x hx => globalScalarCurv_chart_elliptic M hsol p_star hx)

end MaximumPrinciples

end RicciSolitonScalarPosH1

theorem OMA.solution : OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1_H2_R1.H1 := by
  intro M _ _ _ _ _ _ _ _ _ f lam hsol _ hpos p
  exact RicciSolitonScalarPosH1.globalScalarCurv_pos M hsol hpos p

