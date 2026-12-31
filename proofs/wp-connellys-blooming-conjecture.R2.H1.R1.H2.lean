import OMAReductions.R_wp_connellys_blooming_conjecture_R2_H1_R1
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Dimension.Finrank

/-
Proof of `wp-connellys-blooming-conjecture.R2.H1.R1.H2`:
Static uniqueness of planar developments of a convex polyhedral net up to a planar rigid motion
(rotation, optional reflection, and translation).

Author: Xavier Butler (with AI research assistance).
-/

namespace ConnellyBloomingUniquenessH2

open Set Filter Topology Metric Real
open OMA.S_wp_connellys_blooming_conjecture
open scoped RealInnerProductSpace BigOperators Classical

/- ============================================================================
   Section 1: Planar rigid motions, 2D right-isosceles rigidity, and reflections
   ============================================================================ -/

private structure PlaneIso where
  c : ℝ
  s : ℝ
  σ : ℝ
  a : ℝ
  b : ℝ
  hcs : c ^ 2 + s ^ 2 = 1
  hσ : σ = 1 ∨ σ = -1

private def PlaneIso.lin (T : PlaneIso) (v : Paper) : Paper :=
  !₂[T.c * v 0 - T.s * (T.σ * v 1), T.s * v 0 + T.c * (T.σ * v 1)]

private def PlaneIso.apply (T : PlaneIso) (p : Paper) : Paper :=
  !₂[T.c * p 0 - T.s * (T.σ * p 1) + T.a, T.s * p 0 + T.c * (T.σ * p 1) + T.b]

private lemma PlaneIso.apply_eq_lin_add (T : PlaneIso) (p : Paper) :
    T.apply p = T.lin p + !₂[T.a, T.b] := by
  ext i
  fin_cases i <;> simp [PlaneIso.apply, PlaneIso.lin]

private lemma PlaneIso.lin_sub (T : PlaneIso) (p q : Paper) :
    T.lin (p - q) = T.apply p - T.apply q := by
  ext i
  fin_cases i <;> simp [PlaneIso.apply, PlaneIso.lin] <;> ring

private lemma PlaneIso.lin_add (T : PlaneIso) (u v : Paper) :
    T.lin (u + v) = T.lin u + T.lin v := by
  ext i
  fin_cases i <;> simp [PlaneIso.lin] <;> ring

private lemma PlaneIso.lin_smul (T : PlaneIso) (r : ℝ) (u : Paper) :
    T.lin (r • u) = r • T.lin u := by
  ext i
  fin_cases i <;> simp [PlaneIso.lin] <;> ring

private lemma PlaneIso.lin_neg (T : PlaneIso) (u : Paper) :
    T.lin (-u) = -T.lin u := by
  ext i
  fin_cases i <;> simp [PlaneIso.lin] <;> ring

private lemma PlaneIso.continuous_apply (T : PlaneIso) : Continuous T.apply := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private lemma PlaneIso.exists_angle (T : PlaneIso) :
    ∃ θ : ℝ, Real.cos θ = T.c ∧ Real.sin θ = T.s := by
  have hc1 : -1 ≤ T.c := by nlinarith [T.hcs, sq_nonneg T.s]
  have hc2 : T.c ≤ 1 := by nlinarith [T.hcs, sq_nonneg T.s]
  have hs_sq : Real.sqrt (1 - T.c ^ 2) ^ 2 = T.s ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [T.hcs, sq_nonneg T.s])]
    linarith [T.hcs]
  by_cases hs : 0 ≤ T.s
  · refine ⟨Real.arccos T.c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos]
    nlinarith [Real.sqrt_nonneg (1 - T.c ^ 2), hs, hs_sq]
  · refine ⟨-Real.arccos T.c, by rw [Real.cos_neg, Real.cos_arccos hc1 hc2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos]
    nlinarith [Real.sqrt_nonneg (1 - T.c ^ 2), hs, hs_sq]

private def proj2 (p : Space) : Paper := !₂[p 0, p 1]

private lemma continuous_proj2 : Continuous proj2 := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private lemma dist_proj2_eq {p q : Space} (hp : p 2 = 0) (hq : q 2 = 0) :
    dist (proj2 p) (proj2 q) = dist p q := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three, Real.dist_eq,
    proj2, hp, hq]

private lemma space_eq_of_proj2_eq {p q : Space} (hp : p 2 = 0) (hq : q 2 = 0)
    (h : proj2 p = proj2 q) : p = q := by
  ext i
  fin_cases i
  · exact congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h) 0
  · exact congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h) 1
  · exact hp.trans hq.symm

private lemma paper_norm_sq (v : Paper) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma paper_inner_eq (u v : Paper) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma ortho2_rows {x0 x1 y0 y1 : ℝ}
    (h1 : x0 ^ 2 + x1 ^ 2 = 1) (h2 : y0 ^ 2 + y1 ^ 2 = 1) (hd : x0 * y0 + x1 * y1 = 0) :
    x0 ^ 2 + y0 ^ 2 = 1 ∧ x1 ^ 2 + y1 ^ 2 = 1 ∧ x0 * x1 + y0 * y1 = 0 := by
  let τ : ℝ := x0 * y1 - x1 * y0
  have hτ2 : τ ^ 2 = 1 := by
    have hid : τ ^ 2 + (x0 * y0 + x1 * y1) ^ 2 = (x0 ^ 2 + x1 ^ 2) * (y0 ^ 2 + y1 ^ 2) := by
      dsimp [τ]; ring
    rw [h1, h2, hd] at hid
    linarith
  have hy0 : y0 = -τ * x1 := by
    have : y0 - (-τ * x1) = y0 * (1 - (x0 ^ 2 + x1 ^ 2)) + x0 * (x0 * y0 + x1 * y1) := by
      dsimp [τ]; ring
    rw [h1, hd] at this; linarith
  have hy1 : y1 = τ * x0 := by
    have : y1 - τ * x0 = y1 * (1 - (x0 ^ 2 + x1 ^ 2)) + x1 * (x0 * y0 + x1 * y1) := by
      dsimp [τ]; ring
    rw [h1, hd] at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hy0]; linear_combination x1 ^ 2 * hτ2 + h1
  · rw [hy1]; linear_combination x0 ^ 2 * hτ2 + h1
  · rw [hy0, hy1]; linear_combination -(x0 * x1) * hτ2

private lemma paper_ortho_basis_decomp {e₁ e₂ v : Paper}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    v = ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂ := by
  have h1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := paper_norm_sq e₁; rw [h1] at this; linarith
  have h2sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have := paper_norm_sq e₂; rw [h2] at this; linarith
  have hd : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by
    simpa [paper_inner_eq] using h12
  obtain ⟨hrow0, hrow1, hrow01⟩ := ortho2_rows h1sq h2sq hd
  ext i
  fin_cases i
  · change v 0 = (⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, paper_inner_eq]
    linear_combination -(v 0) * hrow0 - (v 1) * hrow01
  · change v 1 = (⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, paper_inner_eq]
    linear_combination -(v 0) * hrow01 - (v 1) * hrow1

private lemma inner_eq_of_dist_eq {x y z x' y' z' : Paper}
    (hxy : dist x' y' = dist x y) (hxz : dist x' z' = dist x z) (hyz : dist y' z' = dist y z) :
    ⟪y' - x', z' - x'⟫ = ⟪y - x, z - x⟫ := by
  have h1 : ‖y' - x'‖ = ‖y - x‖ := by simpa [dist_eq_norm, norm_sub_rev] using hxy
  have h2 : ‖z' - x'‖ = ‖z - x‖ := by simpa [dist_eq_norm, norm_sub_rev] using hxz
  have h3 : ‖(y' - x') - (z' - x')‖ = ‖(y - x) - (z - x)‖ := by
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hyz
  have hsq1 : ‖(y' - x') - (z' - x')‖ ^ 2 =
      ‖y' - x'‖ ^ 2 - 2 * ⟪y' - x', z' - x'⟫ + ‖z' - x'‖ ^ 2 := norm_sub_sq_real _ _
  have hsq2 : ‖(y - x) - (z - x)‖ ^ 2 =
      ‖y - x‖ ^ 2 - 2 * ⟪y - x, z - x⟫ + ‖z - x‖ ^ 2 := norm_sub_sq_real _ _
  rw [h1, h2, h3] at hsq1
  linarith

private lemma planeIso_of_orthonormal_frames {e₁ e₂ e₁' e₂' p₀ p₀' : Paper}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (h1' : ‖e₁'‖ = 1) (h2' : ‖e₂'‖ = 1) (h12' : ⟪e₁', e₂'⟫ = 0) :
    ∃ T : PlaneIso, ∀ p : Paper,
      T.apply p = p₀' + ⟪p - p₀, e₁⟫ • e₁' + ⟪p - p₀, e₂⟫ • e₂' := by
  let c : ℝ := e₁ 0 * e₁' 0 + e₂ 0 * e₂' 0
  let s : ℝ := e₁ 0 * e₁' 1 + e₂ 0 * e₂' 1
  let d : ℝ := e₁ 1 * e₁' 0 + e₂ 1 * e₂' 0
  let e : ℝ := e₁ 1 * e₁' 1 + e₂ 1 * e₂' 1
  have h1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by have := paper_norm_sq e₁; rw [h1] at this; linarith
  have h2sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by have := paper_norm_sq e₂; rw [h2] at this; linarith
  have hd12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by simpa [paper_inner_eq] using h12
  have h1sq' : e₁' 0 ^ 2 + e₁' 1 ^ 2 = 1 := by have := paper_norm_sq e₁'; rw [h1'] at this; linarith
  have h2sq' : e₂' 0 ^ 2 + e₂' 1 ^ 2 = 1 := by have := paper_norm_sq e₂'; rw [h2'] at this; linarith
  have hd12' : e₁' 0 * e₂' 0 + e₁' 1 * e₂' 1 = 0 := by simpa [paper_inner_eq] using h12'
  obtain ⟨hr0, hr1, hr01⟩ := ortho2_rows h1sq h2sq hd12
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have : c ^ 2 + s ^ 2 =
        e₁ 0 ^ 2 * (e₁' 0 ^ 2 + e₁' 1 ^ 2) + e₂ 0 ^ 2 * (e₂' 0 ^ 2 + e₂' 1 ^ 2) +
          2 * e₁ 0 * e₂ 0 * (e₁' 0 * e₂' 0 + e₁' 1 * e₂' 1) := by dsimp [c, s]; ring
    rw [h1sq', h2sq', hd12'] at this
    linarith [hr0]
  have hde : d ^ 2 + e ^ 2 = 1 := by
    have : d ^ 2 + e ^ 2 =
        e₁ 1 ^ 2 * (e₁' 0 ^ 2 + e₁' 1 ^ 2) + e₂ 1 ^ 2 * (e₂' 0 ^ 2 + e₂' 1 ^ 2) +
          2 * e₁ 1 * e₂ 1 * (e₁' 0 * e₂' 0 + e₁' 1 * e₂' 1) := by dsimp [d, e]; ring
    rw [h1sq', h2sq', hd12'] at this
    linarith [hr1]
  have hcdse : c * d + s * e = 0 := by
    have : c * d + s * e =
        e₁ 0 * e₁ 1 * (e₁' 0 ^ 2 + e₁' 1 ^ 2) + e₂ 0 * e₂ 1 * (e₂' 0 ^ 2 + e₂' 1 ^ 2) +
          (e₁ 0 * e₂ 1 + e₂ 0 * e₁ 1) * (e₁' 0 * e₂' 0 + e₁' 1 * e₂' 1) := by dsimp [c, s, d, e]; ring
    rw [h1sq', h2sq', hd12'] at this
    linarith [hr01]
  have hdet_sq : (c * e - s * d) ^ 2 = 1 := by
    have hid : (c * e - s * d) ^ 2 + (c * d + s * e) ^ 2 = (c ^ 2 + s ^ 2) * (d ^ 2 + e ^ 2) := by
      ring
    rw [hcs, hde, hcdse] at hid
    linarith
  let σ : ℝ := c * e - s * d
  have hσ : σ = 1 ∨ σ = -1 := by
    have hfac : (σ - 1) * (σ + 1) = 0 := by dsimp [σ]; linarith [hdet_sq]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hd_eq : d = -s * σ := by
    have : d - (-s * σ) = d * (1 - (c ^ 2 + s ^ 2)) + c * (c * d + s * e) := by dsimp [σ]; ring
    rw [hcs, hcdse] at this
    linarith
  have he_eq : e = c * σ := by
    have : e - c * σ = e * (1 - (c ^ 2 + s ^ 2)) + s * (c * d + s * e) := by dsimp [σ]; ring
    rw [hcs, hcdse] at this
    linarith
  let a : ℝ := p₀' 0 - (c * p₀ 0 + d * p₀ 1)
  let b : ℝ := p₀' 1 - (s * p₀ 0 + e * p₀ 1)
  refine ⟨⟨c, s, σ, a, b, hcs, hσ⟩, fun p => ?_⟩
  ext i
  fin_cases i
  · change c * p 0 - s * (σ * p 1) + a =
      (p₀' + ⟪p - p₀, e₁⟫ • e₁' + ⟪p - p₀, e₂⟫ • e₂') 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, paper_inner_eq, PiLp.sub_apply]
    have h1 : -s * (σ * p 1) = d * p 1 := by rw [hd_eq]; ring
    rw [sub_eq_add_neg, show -(s * (σ * p 1)) = -s * (σ * p 1) by ring, h1]
    dsimp [c, d, a]
    ring
  · change s * p 0 + c * (σ * p 1) + b =
      (p₀' + ⟪p - p₀, e₁⟫ • e₁' + ⟪p - p₀, e₂⟫ • e₂') 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, paper_inner_eq, PiLp.sub_apply]
    have h1 : c * (σ * p 1) = e * p 1 := by rw [he_eq]; ring
    rw [h1]
    dsimp [s, e, b]
    ring

private lemma exists_planeIso_of_right_isosceles {U : Set Paper} {G F : Paper → Paper}
    (hdist : ∀ x ∈ U, ∀ y ∈ U, dist (F x) (F y) = dist (G x) (G y))
    {p₀ p₁ p₂ : Paper} (hp₀ : p₀ ∈ U) (hp₁ : p₁ ∈ U) (hp₂ : p₂ ∈ U)
    {d : ℝ} (hd : 0 < d)
    (h01 : ‖G p₁ - G p₀‖ = d) (h02 : ‖G p₂ - G p₀‖ = d) (h12 : ‖G p₁ - G p₂‖ ^ 2 = 2 * d ^ 2) :
    ∃ T : PlaneIso, ∀ x ∈ U, F x = T.apply (G x) := by
  let e₁ : Paper := d⁻¹ • (G p₁ - G p₀)
  let e₂ : Paper := d⁻¹ • (G p₂ - G p₀)
  let e₁' : Paper := d⁻¹ • (F p₁ - F p₀)
  let e₂' : Paper := d⁻¹ • (F p₂ - F p₀)
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have he1 : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), h01, inv_mul_cancel₀ hd_ne]
  have he2 : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), h02, inv_mul_cancel₀ hd_ne]
  have hinner12 : ⟪G p₁ - G p₀, G p₂ - G p₀⟫ = 0 := by
    have hsq := norm_sub_sq_real (G p₁ - G p₀) (G p₂ - G p₀)
    have hsub : (G p₁ - G p₀) - (G p₂ - G p₀) = G p₁ - G p₂ := by abel
    rw [hsub, h01, h02, h12] at hsq
    linarith
  have he12 : ⟪e₁, e₂⟫ = 0 := by
    simp [e₁, e₂, inner_smul_left, inner_smul_right, hinner12]
  have h01' : ‖F p₁ - F p₀‖ = d := by
    have := hdist p₁ hp₁ p₀ hp₀; simpa [dist_eq_norm, h01] using this
  have h02' : ‖F p₂ - F p₀‖ = d := by
    have := hdist p₂ hp₂ p₀ hp₀; simpa [dist_eq_norm, h02] using this
  have he1' : ‖e₁'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), h01', inv_mul_cancel₀ hd_ne]
  have he2' : ‖e₂'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), h02', inv_mul_cancel₀ hd_ne]
  have hinner12' : ⟪F p₁ - F p₀, F p₂ - F p₀⟫ = 0 := by
    rw [inner_eq_of_dist_eq (hdist p₀ hp₀ p₁ hp₁) (hdist p₀ hp₀ p₂ hp₂) (hdist p₁ hp₁ p₂ hp₂)]
    exact hinner12
  have he12' : ⟪e₁', e₂'⟫ = 0 := by
    simp [e₁', e₂', inner_smul_left, inner_smul_right, hinner12']
  obtain ⟨T, hT⟩ := planeIso_of_orthonormal_frames he1 he2 he12 he1' he2' he12' (p₀ := G p₀) (p₀' := F p₀)
  refine ⟨T, fun x hx => ?_⟩
  rw [hT (G x)]
  have hx1 : ⟪F x - F p₀, e₁'⟫ = ⟪G x - G p₀, e₁⟫ := by
    simp only [e₁, e₁', inner_smul_right]
    congr 1
    exact inner_eq_of_dist_eq (hdist p₀ hp₀ x hx) (hdist p₀ hp₀ p₁ hp₁) (hdist x hx p₁ hp₁)
  have hx2 : ⟪F x - F p₀, e₂'⟫ = ⟪G x - G p₀, e₂⟫ := by
    simp only [e₂, e₂', inner_smul_right]
    congr 1
    exact inner_eq_of_dist_eq (hdist p₀ hp₀ x hx) (hdist p₀ hp₀ p₂ hp₂) (hdist x hx p₂ hp₂)
  have hdec := paper_ortho_basis_decomp he1' he2' he12' (v := F x - F p₀)
  rw [hx1, hx2] at hdec
  calc F x = F p₀ + (F x - F p₀) := by abel
    _ = F p₀ + (⟪G x - G p₀, e₁⟫ • e₁' + ⟪G x - G p₀, e₂⟫ • e₂') := by rw [hdec]
    _ = F p₀ + ⟪G x - G p₀, e₁⟫ • e₁' + ⟪G x - G p₀, e₂⟫ • e₂' := by abel

private lemma planeIso_eq_of_lin_eq_on_ortho {T₁ T₂ : PlaneIso} {q₀ e₁ e₂ : Paper}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (h0 : T₁.apply q₀ = T₂.apply q₀)
    (he1 : T₁.lin e₁ = T₂.lin e₁) (he2 : T₁.lin e₂ = T₂.lin e₂) :
    T₁ = T₂ := by
  have hlin_all : ∀ v : Paper, T₁.lin v = T₂.lin v := by
    intro v
    conv_lhs => rw [paper_ortho_basis_decomp h1 h2 h12 (v := v)]
    conv_rhs => rw [paper_ortho_basis_decomp h1 h2 h12 (v := v)]
    rw [T₁.lin_add, T₁.lin_smul, T₁.lin_smul, T₂.lin_add, T₂.lin_smul, T₂.lin_smul, he1, he2]
  have h_e0 := hlin_all !₂[1, 0]
  have h_e1 := hlin_all !₂[0, 1]
  have hc : T₁.c = T₂.c := by
    have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h_e0) 0
    simpa [PlaneIso.lin] using this
  have hs : T₁.s = T₂.s := by
    have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h_e0) 1
    simpa [PlaneIso.lin] using this
  have h_sσ : -T₁.s * T₁.σ = -T₂.s * T₂.σ := by
    have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h_e1) 0
    simpa [PlaneIso.lin] using this
  have h_cσ : T₁.c * T₁.σ = T₂.c * T₂.σ := by
    have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h_e1) 1
    simpa [PlaneIso.lin] using this
  have hσ : T₁.σ = T₂.σ := by
    rw [hc] at h_cσ
    rw [hs] at h_sσ
    have h1' : (T₂.c ^ 2 + T₂.s ^ 2) * T₁.σ = (T₂.c ^ 2 + T₂.s ^ 2) * T₂.σ := by
      linear_combination T₂.c * h_cσ - T₂.s * h_sσ
    rw [T₂.hcs, one_mul, one_mul] at h1'
    exact h1'
  have hab : !₂[T₁.a, T₁.b] = !₂[T₂.a, T₂.b] := by
    have hq := h0
    rw [T₁.apply_eq_lin_add, T₂.apply_eq_lin_add, hlin_all q₀] at hq
    exact add_left_cancel hq
  have ha : T₁.a = T₂.a := by
    have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) hab) 0
    simpa using this
  have hb : T₁.b = T₂.b := by
    have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) hab) 1
    simpa using this
  cases T₁; cases T₂
  simp only [PlaneIso.mk.injEq]
  exact ⟨hc, hs, hσ, ha, hb⟩

private lemma planeIso_eq_of_eq_on_right_isosceles {T₁ T₂ : PlaneIso}
    {q₀ q₁ q₂ : Paper} {d : ℝ} (hd : 0 < d)
    (h01 : ‖q₁ - q₀‖ = d) (h02 : ‖q₂ - q₀‖ = d) (h12 : ‖q₁ - q₂‖ ^ 2 = 2 * d ^ 2)
    (heq0 : T₁.apply q₀ = T₂.apply q₀) (heq1 : T₁.apply q₁ = T₂.apply q₁)
    (heq2 : T₁.apply q₂ = T₂.apply q₂) : T₁ = T₂ := by
  let e₁ : Paper := d⁻¹ • (q₁ - q₀)
  let e₂ : Paper := d⁻¹ • (q₂ - q₀)
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have he1 : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), h01, inv_mul_cancel₀ hd_ne]
  have he2 : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), h02, inv_mul_cancel₀ hd_ne]
  have hinner : ⟪q₁ - q₀, q₂ - q₀⟫ = 0 := by
    have hsq := norm_sub_sq_real (q₁ - q₀) (q₂ - q₀)
    have hsub : (q₁ - q₀) - (q₂ - q₀) = q₁ - q₂ := by abel
    rw [hsub, h01, h02, h12] at hsq
    linarith
  have he12 : ⟪e₁, e₂⟫ = 0 := by
    simp [e₁, e₂, inner_smul_left, inner_smul_right, hinner]
  refine planeIso_eq_of_lin_eq_on_ortho he1 he2 he12 heq0 ?_ ?_
  · rw [T₁.lin_smul, T₂.lin_smul, T₁.lin_sub, T₂.lin_sub, heq1, heq0]
  · rw [T₁.lin_smul, T₂.lin_smul, T₁.lin_sub, T₂.lin_sub, heq2, heq0]

private lemma PlaneIso.lin_norm (T : PlaneIso) (v : Paper) : ‖T.lin v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [paper_norm_sq, paper_norm_sq]
  simp only [PlaneIso.lin, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hσ2 : T.σ ^ 2 = 1 := by rcases T.hσ with h | h <;> rw [h] <;> norm_num
  have h1 : (T.c * v 0 - T.s * (T.σ * v 1)) ^ 2 + (T.s * v 0 + T.c * (T.σ * v 1)) ^ 2 =
      (T.c ^ 2 + T.s ^ 2) * (v 0 ^ 2 + T.σ ^ 2 * v 1 ^ 2) := by ring
  rw [h1, T.hcs, hσ2]
  ring

private lemma PlaneIso.lin_inner (T : PlaneIso) (u v : Paper) : ⟪T.lin u, T.lin v⟫ = ⟪u, v⟫ := by
  have h1 := norm_sub_sq_real (T.lin u) (T.lin v)
  have h2 := norm_sub_sq_real u v
  have hsub : T.lin u - T.lin v = T.lin (u - v) := by
    rw [sub_eq_add_neg, ← T.lin_neg, ← T.lin_add, sub_eq_add_neg]
  rw [hsub, T.lin_norm, T.lin_norm, T.lin_norm] at h1
  linarith

private lemma paper_ortho_eq_pm {e u v : Paper}
    (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hue : ⟪u, e⟫ = 0) (hve : ⟪v, e⟫ = 0) :
    v = u ∨ v = -u := by
  have hdec := paper_ortho_basis_decomp he hu (by rw [real_inner_comm]; exact hue) (v := v)
  rw [hve, zero_smul, zero_add] at hdec
  have hn : |⟪v, u⟫| = 1 := by
    have := congrArg norm hdec
    rw [hv, norm_smul, hu, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rcases eq_or_eq_neg_of_abs_eq hn with h | h
  · left; rw [h, one_smul] at hdec; exact hdec
  · right; rw [h, neg_one_smul] at hdec; exact hdec

private lemma planeIso_hinge_flip {T₁ T₂ : PlaneIso}
    {q₀ q₁ y₁ y₂ : Paper} {d : ℝ} (hd : 0 < d)
    (h01 : ‖q₁ - q₀‖ = d)
    (hy10 : ‖y₁ - q₀‖ = d) (hy11 : ‖y₁ - q₁‖ ^ 2 = 2 * d ^ 2)
    (hy20 : ‖y₂ - q₀‖ = d) (hy21 : ‖y₂ - q₁‖ ^ 2 = 2 * d ^ 2)
    (hyne : y₁ ≠ y₂)
    (heq0 : T₁.apply q₀ = T₂.apply q₀) (heq1 : T₁.apply q₁ = T₂.apply q₁)
    (hfne : T₁.apply y₁ ≠ T₂.apply y₂) : T₁ = T₂ := by
  let e₁ : Paper := d⁻¹ • (q₁ - q₀)
  let e₂ : Paper := d⁻¹ • (y₁ - q₀)
  let e₂' : Paper := d⁻¹ • (y₂ - q₀)
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have he1 : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), h01, inv_mul_cancel₀ hd_ne]
  have he2 : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hy10, inv_mul_cancel₀ hd_ne]
  have he2' : ‖e₂'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hy20, inv_mul_cancel₀ hd_ne]
  have h12_raw : ⟪y₁ - q₀, q₁ - q₀⟫ = 0 := by
    have hsq := norm_sub_sq_real (y₁ - q₀) (q₁ - q₀)
    have hsub : (y₁ - q₀) - (q₁ - q₀) = y₁ - q₁ := by abel
    rw [hsub, hy10, h01, hy11] at hsq
    linarith
  have h12'_raw : ⟪y₂ - q₀, q₁ - q₀⟫ = 0 := by
    have hsq := norm_sub_sq_real (y₂ - q₀) (q₁ - q₀)
    have hsub : (y₂ - q₀) - (q₁ - q₀) = y₂ - q₁ := by abel
    rw [hsub, hy20, h01, hy21] at hsq
    linarith
  have he21 : ⟪e₂, e₁⟫ = 0 := by simp [e₁, e₂, inner_smul_left, inner_smul_right, h12_raw]
  have he2'1 : ⟪e₂', e₁⟫ = 0 := by simp [e₁, e₂', inner_smul_left, inner_smul_right, h12'_raw]
  have he2'_eq : e₂' = -e₂ := by
    rcases paper_ortho_eq_pm he1 he2 he2' he21 he2'1 with h | h
    · exfalso; apply hyne
      have hsub : y₂ - q₀ = y₁ - q₀ := by
        have := congrArg (fun v : Paper => d • v) h
        simpa [e₂, e₂', smul_smul, mul_inv_cancel₀ hd_ne] using this
      exact (sub_left_inj.mp hsub).symm
    · exact h
  have hy2_sub : y₂ - q₀ = -(y₁ - q₀) := by
    have := congrArg (fun v : Paper => d • v) he2'_eq
    simpa [e₂, e₂', smul_smul, mul_inv_cancel₀ hd_ne] using this
  have hTe1 : T₁.lin e₁ = T₂.lin e₁ := by
    rw [T₁.lin_smul, T₂.lin_smul, T₁.lin_sub, T₂.lin_sub, heq1, heq0]
  have hT2e2 : T₂.lin e₂ = T₁.lin e₂ ∨ T₂.lin e₂ = -T₁.lin e₂ := by
    refine paper_ortho_eq_pm (e := T₁.lin e₁) (u := T₁.lin e₂) (v := T₂.lin e₂)
      (by rw [T₁.lin_norm, he1]) (by rw [T₁.lin_norm, he2]) (by rw [T₂.lin_norm, he2])
      (by rw [T₁.lin_inner, he21]) (by rw [hTe1, T₂.lin_inner, he21])
  rcases hT2e2 with heq | hneg
  · exact planeIso_eq_of_lin_eq_on_ortho he1 he2 (by rw [real_inner_comm]; exact he21) heq0 hTe1
      heq.symm
  · exfalso; apply hfne
    have hT2y2 : T₂.apply y₂ - T₂.apply q₀ = T₁.apply y₁ - T₁.apply q₀ := by
      rw [← T₂.lin_sub, hy2_sub, T₂.lin_neg, ← T₁.lin_sub]
      have h1 : y₁ - q₀ = d • e₂ := by simp [e₂, smul_smul, mul_inv_cancel₀ hd_ne]
      rw [h1, T₂.lin_smul, T₁.lin_smul, hneg, smul_neg, neg_neg]
    rw [← heq0] at hT2y2
    exact (sub_left_inj.mp hT2y2).symm

/- ============================================================================
   Section 2: 3D Convex Polytope Facet Presentation (Weyl-Minkowski in R^3)
   ============================================================================ -/

private def cross3 (u v : Space) : Space :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma space_inner_eq (u v : Space) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma space_norm_sq (u : Space) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private lemma inner_cross3_left (u v : Space) : ⟪cross3 u v, u⟫ = 0 := by
  simp [space_inner_eq, cross3]; ring

private lemma inner_cross3_right (u v : Space) : ⟪cross3 u v, v⟫ = 0 := by
  simp [space_inner_eq, cross3]; ring

private lemma cross3_norm_sq (u v : Space) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [space_norm_sq, space_norm_sq, space_norm_sq, space_inner_eq]
  simp [cross3]; ring

private lemma cross3_ne_zero_of_not_mem_span {u v : Space}
    (hu : u ≠ 0) (hv : v ∉ Submodule.span ℝ ({u} : Set Space)) :
    cross3 u v ≠ 0 := by
  intro h0
  apply hv
  have hnorm0 : ‖cross3 u v‖ ^ 2 = 0 := by simp [h0]
  rw [cross3_norm_sq] at hnorm0
  let r : ℝ := ⟪u, v⟫ / ‖u‖ ^ 2
  have hu2 : ‖u‖ ^ 2 ≠ 0 := by positivity
  have hdiff : ‖v - r • u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm,
      mul_pow, sq_abs]
    dsimp [r]
    field_simp [hu2]
    linarith
  have hveq : v = r • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  rw [hveq]
  exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton u))

private lemma exists_mem_ne_and_not_span_of_finrank_eq_two {A : Finset Space}
    (hrk : Module.finrank ℝ (vectorSpan ℝ (A : Set Space)) = 2) :
    ∃ v₁ ∈ A, ∃ v₂ ∈ A, ∃ v₃ ∈ A, cross3 (v₂ - v₁) (v₃ - v₁) ≠ 0 := by
  have hne : (A : Set Space).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, vectorSpan_empty, finrank_bot] at hrk
    omega
  obtain ⟨v₁, hv₁⟩ := hne
  have hv₁_mem : v₁ ∈ A := hv₁
  have hspan_eq : vectorSpan ℝ (A : Set Space) =
      Submodule.span ℝ ((fun w => w - v₁) '' (A : Set Space)) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hv₁]
    rfl
  have hex2 : ∃ v₂ ∈ A, v₂ - v₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : vectorSpan ℝ (A : Set Space) = ⊥ := by
      rw [hspan_eq, Submodule.span_eq_bot]
      rintro _ ⟨w, hw, rfl⟩
      exact hall w hw
    rw [hbot, finrank_bot] at hrk
    omega
  obtain ⟨v₂, hv₂, hv₂ne⟩ := hex2
  have hex3 : ∃ v₃ ∈ A, v₃ - v₁ ∉ Submodule.span ℝ ({v₂ - v₁} : Set Space) := by
    by_contra hall
    push Not at hall
    have hle : vectorSpan ℝ (A : Set Space) ≤ Submodule.span ℝ ({v₂ - v₁} : Set Space) := by
      rw [hspan_eq, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact hall w hw
    have hfin := Submodule.finrank_mono hle
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({v₂ - v₁} : Set Space)) ≤ 1 := by
      rw [finrank_span_singleton hv₂ne]
    omega
  obtain ⟨v₃, hv₃, hv₃ns⟩ := hex3
  exact ⟨v₁, hv₁_mem, v₂, hv₂, v₃, hv₃, cross3_ne_zero_of_not_mem_span hv₂ne hv₃ns⟩

private lemma exists_nonzero_ortho_of_finrank_le_two {W : Submodule ℝ Space}
    (hW : Module.finrank ℝ W ≤ 2) : ∃ u : Space, u ≠ 0 ∧ u ∈ Wᗮ := by
  have hdim : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = Module.finrank ℝ Space :=
    Submodule.finrank_add_finrank_orthogonal W
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have hpos : 0 < Module.finrank ℝ Wᗮ := by omega
  have hne : Wᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨u, huW, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨u, hune, huW⟩

private noncomputable def supportVal (S : Finset Space) (hS : S.Nonempty) (m : Space) : ℝ :=
  S.sup' hS (fun v => ⟪m, v⟫)

private lemma inner_le_supportVal {S : Finset Space} (hS : S.Nonempty) (m : Space)
    {v : Space} (hv : v ∈ S) : ⟪m, v⟫ ≤ supportVal S hS m :=
  Finset.le_sup' (f := fun w => ⟪m, w⟫) hv

private lemma exists_mem_eq_supportVal {S : Finset Space} (hS : S.Nonempty) (m : Space) :
    ∃ v ∈ S, ⟪m, v⟫ = supportVal S hS m := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun w => ⟪m, w⟫)
  exact ⟨v, hv, hmax.symm⟩

private lemma inner_le_supportVal_convexHull {S : Finset Space} (hS : S.Nonempty) (m : Space)
    {x : Space} (hx : x ∈ convexHull ℝ (S : Set Space)) :
    ⟪m, x⟫ ≤ supportVal S hS m := by
  have hconv : Convex ℝ {z : Space | ⟪m, z⟫ ≤ supportVal S hS m} := by
    intro a ha b hb s t hs ht hst
    change ⟪m, s • a + t • b⟫ ≤ supportVal S hS m
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc s * ⟪m, a⟫ + t * ⟪m, b⟫
        ≤ s * supportVal S hS m + t * supportVal S hS m :=
          add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
      _ = (s + t) * supportVal S hS m := by ring
      _ = supportVal S hS m := by rw [hst, one_mul]
  exact convexHull_min (fun v hv => inner_le_supportVal hS m hv) hconv hx

private lemma inner_lt_supportVal_of_mem_interior {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {m : Space} (hm : m ≠ 0) : ⟪m, p₀⟫ < supportVal S hS m := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  let q : Space := p₀ + (ε / (2 * ‖m‖)) • m
  have hq_dist : dist q p₀ < ε := by
    rw [dist_eq_norm, show q - p₀ = (ε / (2 * ‖m‖)) • m by dsimp [q]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hmpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
    calc ε / (2 * ‖m‖) * ‖m‖ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hq_mem : q ∈ convexHull ℝ (S : Set Space) := interior_subset (hball hq_dist)
  have hq_le := inner_le_supportVal_convexHull hS m hq_mem
  have hq_in : ⟪m, q⟫ = ⟪m, p₀⟫ + (ε / (2 * ‖m‖)) * ‖m‖ ^ 2 := by
    dsimp [q]
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos : 0 < (ε / (2 * ‖m‖)) * ‖m‖ ^ 2 := by positivity
  linarith

private noncomputable def activeVerts (S : Finset Space) (hS : S.Nonempty) (m : Space) :
    Finset Space :=
  S.filter (fun v => ⟪m, v⟫ = supportVal S hS m)

private lemma activeVerts_nonempty {S : Finset Space} (hS : S.Nonempty) (m : Space) :
    (activeVerts S hS m).Nonempty := by
  obtain ⟨v, hv, heq⟩ := exists_mem_eq_supportVal hS m
  exact ⟨v, Finset.mem_filter.mpr ⟨hv, heq⟩⟩

private lemma finrank_activeVerts_le_two {S : Finset Space} (hS : S.Nonempty)
    {m : Space} (hm : m ≠ 0) :
    Module.finrank ℝ (vectorSpan ℝ (activeVerts S hS m : Set Space)) ≤ 2 := by
  have hle : vectorSpan ℝ (activeVerts S hS m : Set Space) ≤ (Submodule.span ℝ ({m} : Set Space))ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ (Submodule.span ℝ ({m} : Set Space))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rw [inner_sub_left, real_inner_comm, ha', real_inner_comm, hb', sub_self]
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({m} : Set Space)) +
      Module.finrank ℝ (Submodule.span ℝ ({m} : Set Space))ᗮ = Module.finrank ℝ Space :=
    Submodule.finrank_add_finrank_orthogonal _
  have h3 : Module.finrank ℝ (Submodule.span ℝ ({m} : Set Space)) = 1 :=
    finrank_span_singleton hm
  have h4 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  omega

private lemma exists_facet_normal_separating {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {y : Space} (hy : y ∉ convexHull ℝ (S : Set Space)) :
    ∃ n : Space, ‖n‖ = 1 ∧
      (∃ v₁ ∈ S, ∃ v₂ ∈ S, ∃ v₃ ∈ S,
        ⟪n, v₁⟫ = supportVal S hS n ∧ ⟪n, v₂⟫ = supportVal S hS n ∧
        ⟪n, v₃⟫ = supportVal S hS n ∧ cross3 (v₂ - v₁) (v₃ - v₁) ≠ 0) ∧
      supportVal S hS n < ⟪n, y⟫ := by
  -- Step 1: Nearest point in compact P = convexHull ℝ S gives an initial separating normal.
  have hPcomp : IsCompact (convexHull ℝ (S : Set Space)) := S.finite_toSet.isCompact_convexHull ℝ
  have hPne : (convexHull ℝ (S : Set Space)).Nonempty := ⟨p₀, interior_subset hp₀⟩
  obtain ⟨q, hqP, hqmin⟩ := hPcomp.exists_isMinOn hPne (continuous_id.dist continuous_const).continuousOn
  have hqy : y ≠ q := fun h => hy (h ▸ hqP)
  have hm0_sep : supportVal S hS (y - q) < ⟪y - q, y⟫ := by
    have hle : ∀ x ∈ convexHull ℝ (S : Set Space), ⟪y - q, x⟫ ≤ ⟪y - q, q⟫ := by
      intro x hx
      by_contra hlt
      push Not at hlt
      have hdiff : 0 < ⟪y - q, x - q⟫ := by rw [inner_sub_right]; linarith
      have hxne : x ≠ q := fun h => by subst h; simp at hdiff
      have hnorm_pos : 0 < ‖x - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
      let t : ℝ := min 1 (⟪y - q, x - q⟫ / ‖x - q‖ ^ 2)
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hdiff (by positivity))
      have ht1 : t ≤ 1 := min_le_left _ _
      let z : Space := (1 - t) • q + t • x
      have hzP : z ∈ convexHull ℝ (S : Set Space) :=
        (convex_convexHull ℝ _ ) hqP hx (by linarith) (le_of_lt ht0) (by ring)
      have hmin_z : dist q y ≤ dist z y := hqmin hzP
      have hsq : ‖z - y‖ ^ 2 < ‖q - y‖ ^ 2 := by
        have hzy : z - y = (q - y) + t • (x - q) := by dsimp [z]; module
        rw [hzy, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          inner_smul_right, show ⟪q - y, x - q⟫ = -⟪y - q, x - q⟫ by rw [← neg_sub, inner_neg_left]]
        have ht_le : t * ‖x - q‖ ^ 2 ≤ ⟪y - q, x - q⟫ := by
          have := min_le_right 1 (⟪y - q, x - q⟫ / ‖x - q‖ ^ 2)
          have hpos : 0 < ‖x - q‖ ^ 2 := by positivity
          exact (le_div_iff₀ hpos).mp this
        nlinarith
      have hlt_dist : dist z y < dist q y := by
        rw [dist_eq_norm, dist_eq_norm]
        nlinarith [norm_nonneg (z - y), norm_nonneg (q - y)]
      linarith
    have hsup_le : supportVal S hS (y - q) ≤ ⟪y - q, q⟫ := by
      obtain ⟨v, hv, heq⟩ := exists_mem_eq_supportVal hS (y - q)
      rw [← heq]
      exact hle v (subset_convexHull ℝ _ hv)
    have hstrict : ⟪y - q, q⟫ < ⟪y - q, y⟫ := by
      have hnyq : 0 < ‖y - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqy)
      have hpos : 0 < ‖y - q‖ ^ 2 := by positivity
      have : ⟪y - q, y⟫ - ⟪y - q, q⟫ = ‖y - q‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    linarith
  -- Step 2: Maximize active-vertex dimension among separating normals via finite Nat choice.
  let Pdim (k : ℕ) : Prop :=
    ∃ m : Space, supportVal S hS m < ⟪m, y⟫ ∧
      Module.finrank ℝ (vectorSpan ℝ (activeVerts S hS m : Set Space)) = k
  have hstep : ∀ k < 2, Pdim k → ∃ k', k < k' ∧ k' ≤ 2 ∧ Pdim k' := by
    intro k hk ⟨m, hmy, hmk⟩
    have hm_ne : m ≠ 0 := by
      intro h0
      subst h0
      have : supportVal S hS 0 = 0 := by
        obtain ⟨v, _, heq⟩ := exists_mem_eq_supportVal hS 0
        simpa using heq.symm
      rw [this] at hmy
      simp at hmy
    obtain ⟨v₀, hv₀⟩ := activeVerts_nonempty hS m
    have hv₀S : v₀ ∈ S := (Finset.mem_filter.mp hv₀).1
    have hv₀eq : ⟪m, v₀⟫ = supportVal S hS m := (Finset.mem_filter.mp hv₀).2
    let W : Submodule ℝ Space :=
      vectorSpan ℝ (activeVerts S hS m : Set Space) ⊔ Submodule.span ℝ ({y - v₀} : Set Space)
    have hWdim : Module.finrank ℝ W ≤ 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq
        (vectorSpan ℝ (activeVerts S hS m : Set Space))
        (Submodule.span ℝ ({y - v₀} : Set Space))
      have h2 : Module.finrank ℝ (Submodule.span ℝ ({y - v₀} : Set Space)) ≤ 1 := by
        by_cases h0 : y - v₀ = 0
        · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
          exact Nat.zero_le 1
        · rw [finrank_span_singleton h0]
      dsimp only [W]
      omega
    obtain ⟨u₀, hu₀ne, hu₀W⟩ := exists_nonzero_ortho_of_finrank_le_two hWdim
    have hu_orient : ∃ u : Space, u ≠ 0 ∧ u ∈ Wᗮ ∧ ∃ v ∈ S, ⟪u, v₀⟫ < ⟪u, v⟫ := by
      by_cases hex : ∃ v ∈ S, ⟪u₀, v₀⟫ < ⟪u₀, v⟫
      · exact ⟨u₀, hu₀ne, hu₀W, hex⟩
      · push Not at hex
        refine ⟨-u₀, neg_ne_zero.mpr hu₀ne, Wᗮ.neg_mem hu₀W, ?_⟩
        by_contra hall
        push Not at hall
        have hall_eq : ∀ v ∈ S, ⟪u₀, v⟫ = ⟪u₀, v₀⟫ := by
          intro v hv
          have h1 := hex v hv
          have h2 := hall v hv
          simp only [inner_neg_left, neg_le_neg_iff] at h2
          linarith
        have hsup_eq : supportVal S hS u₀ = ⟪u₀, v₀⟫ := by
          obtain ⟨v, hv, heq⟩ := exists_mem_eq_supportVal hS u₀
          rw [← heq, hall_eq v hv]
        have hsup_neg : supportVal S hS (-u₀) = -⟪u₀, v₀⟫ := by
          obtain ⟨v, hv, heq⟩ := exists_mem_eq_supportVal hS (-u₀)
          rw [← heq, inner_neg_left, hall_eq v hv]
        have hlt1 := inner_lt_supportVal_of_mem_interior hS hp₀ hu₀ne
        have hlt2 := inner_lt_supportVal_of_mem_interior hS hp₀ (neg_ne_zero.mpr hu₀ne)
        rw [hsup_eq] at hlt1
        rw [hsup_neg, inner_neg_left] at hlt2
        linarith
    obtain ⟨u, hune, huW, v_pos, hv_pos_S, hv_pos_gt⟩ := hu_orient
    have hu_active : ∀ v ∈ activeVerts S hS m, ⟪u, v⟫ = ⟪u, v₀⟫ := by
      intro v hv
      have hv_mem : v - v₀ ∈ W :=
        Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hv₀))
      have h0 : ⟪u, v - v₀⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W u).mp huW (v - v₀) hv_mem
      rw [inner_sub_right] at h0
      linarith
    have hu_y : ⟪u, y⟫ = ⟪u, v₀⟫ := by
      have hy_mem : y - v₀ ∈ W :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have h0 : ⟪u, y - v₀⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W u).mp huW (y - v₀) hy_mem
      rw [inner_sub_right] at h0
      linarith
    let Spos : Finset Space := S.filter (fun v => ⟪u, v₀⟫ < ⟪u, v⟫)
    have hSpos_ne : Spos.Nonempty := ⟨v_pos, Finset.mem_filter.mpr ⟨hv_pos_S, hv_pos_gt⟩⟩
    let ratio (v : Space) : ℝ := (supportVal S hS m - ⟪m, v⟫) / (⟪u, v⟫ - ⟪u, v₀⟫)
    obtain ⟨vstar, hvstar_mem, hvstar_min⟩ := Finset.exists_min_image Spos ratio hSpos_ne
    have hvstar_S : vstar ∈ S := (Finset.mem_filter.mp hvstar_mem).1
    have hvstar_gt : ⟪u, v₀⟫ < ⟪u, vstar⟫ := (Finset.mem_filter.mp hvstar_mem).2
    have hvstar_not_act : vstar ∉ activeVerts S hS m := by
      intro hmem
      have := hu_active vstar hmem
      linarith
    have hvstar_lt : ⟪m, vstar⟫ < supportVal S hS m := by
      have hle := inner_le_supportVal hS m hvstar_S
      have hne : ⟪m, vstar⟫ ≠ supportVal S hS m := fun heq =>
        hvstar_not_act (Finset.mem_filter.mpr ⟨hvstar_S, heq⟩)
      exact lt_of_le_of_ne hle hne
    let t : ℝ := ratio vstar
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    let m' : Space := m + t • u
    have hm'_le : ∀ v ∈ S, ⟪m', v⟫ ≤ ⟪m', v₀⟫ := by
      intro v hv
      have hexp : ⟪m', v⟫ - ⟪m', v₀⟫ = (⟪m, v⟫ - supportVal S hS m) + t * (⟪u, v⟫ - ⟪u, v₀⟫) := by
        dsimp [m']
        rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hv₀eq]
        simp only [conj_trivial]
        ring
      by_cases hgt : ⟪u, v₀⟫ < ⟪u, v⟫
      · have hv_pos : v ∈ Spos := Finset.mem_filter.mpr ⟨hv, hgt⟩
        have htle : t ≤ ratio v := hvstar_min v hv_pos
        have hmul : t * (⟪u, v⟫ - ⟪u, v₀⟫) ≤ supportVal S hS m - ⟪m, v⟫ :=
          (le_div_iff₀ (by linarith)).mp htle
        linarith
      · have hle_m := inner_le_supportVal hS m hv
        have hmul : t * (⟪u, v⟫ - ⟪u, v₀⟫) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (by linarith)
        linarith
    have hsup' : supportVal S hS m' = ⟪m', v₀⟫ := by
      apply le_antisymm
      · obtain ⟨v, hv, heq⟩ := exists_mem_eq_supportVal hS m'
        rw [← heq]
        exact hm'_le v hv
      · exact inner_le_supportVal hS m' hv₀S
    have hm'_sep : supportVal S hS m' < ⟪m', y⟫ := by
      rw [hsup']
      dsimp [m']
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hu_y, hv₀eq]
      simp only [conj_trivial]
      linarith
    have hm'_ne : m' ≠ 0 := by
      intro h0
      rw [h0] at hm'_sep
      have : supportVal S hS 0 = 0 := by
        obtain ⟨v, _, heq⟩ := exists_mem_eq_supportVal hS 0
        simpa using heq.symm
      rw [this] at hm'_sep
      simp at hm'_sep
    have hact_sub : activeVerts S hS m ⊆ activeVerts S hS m' := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, ?_⟩
      rw [hsup']
      dsimp [m']
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        (Finset.mem_filter.mp hv).2, hv₀eq, hu_active v hv]
    have hvstar_act' : vstar ∈ activeVerts S hS m' := by
      refine Finset.mem_filter.mpr ⟨hvstar_S, ?_⟩
      rw [hsup']
      have hden : ⟪u, vstar⟫ - ⟪u, v₀⟫ ≠ 0 := by linarith
      dsimp [m', t, ratio]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hv₀eq]
      simp only [conj_trivial]
      field_simp [hden]
      ring
    have hsub_lt : vectorSpan ℝ (activeVerts S hS m : Set Space) <
        vectorSpan ℝ (activeVerts S hS m' : Set Space) := by
      refine lt_of_le_of_ne (vectorSpan_mono ℝ (Finset.coe_subset.mpr hact_sub)) ?_
      intro heq
      have hmem : vstar - v₀ ∈ vectorSpan ℝ (activeVerts S hS m : Set Space) := by
        rw [heq]
        exact vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hvstar_act')
          (Finset.mem_coe.mpr (hact_sub hv₀))
      have horth : ⟪u, vstar - v₀⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W u).mp huW (vstar - v₀) (Submodule.mem_sup_left hmem)
      rw [inner_sub_right] at horth
      linarith
    have hdim_lt : k < Module.finrank ℝ (vectorSpan ℝ (activeVerts S hS m' : Set Space)) := by
      rw [← hmk]
      exact Submodule.finrank_lt_finrank_of_lt hsub_lt
    exact ⟨_, hdim_lt, finrank_activeVerts_le_two hS hm'_ne, ⟨m', hm'_sep, rfl⟩⟩
  -- Apply at most two dimension-increasing tilts starting from m₀ = y - q.
  have hdim0 : Module.finrank ℝ (vectorSpan ℝ (activeVerts S hS (y - q) : Set Space)) ≤ 2 :=
    finrank_activeVerts_le_two hS (sub_ne_zero.mpr hqy)
  have hP2 : Pdim 2 := by
    let k₀ := Module.finrank ℝ (vectorSpan ℝ (activeVerts S hS (y - q) : Set Space))
    have h0 : Pdim k₀ := ⟨y - q, hm0_sep, rfl⟩
    by_cases hk0 : k₀ = 2
    · exact hk0 ▸ h0
    · obtain ⟨k₁, hk01, hk1le, h1⟩ := hstep k₀ (by omega) h0
      by_cases hk1 : k₁ = 2
      · exact hk1 ▸ h1
      · obtain ⟨k₂, hk12, hk2le, h2⟩ := hstep k₁ (by omega) h1
        have hk2 : k₂ = 2 := by omega
        exact hk2 ▸ h2
  obtain ⟨m, hmy, hm2⟩ := hP2
  have hm_ne : m ≠ 0 := by
    intro h0; subst h0
    have : supportVal S hS 0 = 0 := by
      obtain ⟨v, _, heq⟩ := exists_mem_eq_supportVal hS 0; simpa using heq.symm
    rw [this] at hmy; simp at hmy
  let n : Space := ‖m‖⁻¹ • m
  have hmnorm : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
  have hn1 : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmnorm),
      inv_mul_cancel₀ (ne_of_gt hmnorm)]
  have hsup_scale : supportVal S hS n = ‖m‖⁻¹ * supportVal S hS m := by
    apply le_antisymm
    · obtain ⟨v, hv, heq⟩ := exists_mem_eq_supportVal hS n
      rw [← heq]
      dsimp [n]
      rw [inner_smul_left]
      simp only [conj_trivial]
      exact mul_le_mul_of_nonneg_left (inner_le_supportVal hS m hv) (by positivity)
    · obtain ⟨v, hv, heq⟩ := exists_mem_eq_supportVal hS m
      rw [← heq]
      have := inner_le_supportVal hS n hv
      dsimp [n] at this
      rw [inner_smul_left] at this
      simpa only [conj_trivial] using this
  have hny : supportVal S hS n < ⟪n, y⟫ := by
    rw [hsup_scale]
    dsimp [n]
    rw [inner_smul_left]
    simp only [conj_trivial]
    exact mul_lt_mul_of_pos_left hmy (inv_pos.mpr hmnorm)
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, hcross⟩ := exists_mem_ne_and_not_span_of_finrank_eq_two hm2
  have hscale_v : ∀ v ∈ activeVerts S hS m, ⟪n, v⟫ = supportVal S hS n := by
    intro v hv
    rw [hsup_scale]
    dsimp [n]
    rw [inner_smul_left, (Finset.mem_filter.mp hv).2]
    simp only [conj_trivial]
  exact ⟨n, hn1, ⟨v₁, (Finset.mem_filter.mp hv₁).1, v₂, (Finset.mem_filter.mp hv₂).1,
    v₃, (Finset.mem_filter.mp hv₃).1, hscale_v v₁ hv₁, hscale_v v₂ hv₂, hscale_v v₃ hv₃,
    hcross⟩, hny⟩

private lemma unit_eq_pm_cross3_of_ortho {u v n : Space}
    (hc : cross3 u v ≠ 0) (hn1 : ‖n‖ = 1) (hu : ⟪n, u⟫ = 0) (hv : ⟪n, v⟫ = 0) :
    n = ‖cross3 u v‖⁻¹ • cross3 u v ∨ n = -(‖cross3 u v‖⁻¹ • cross3 u v) := by
  let w : Space := ‖cross3 u v‖⁻¹ • cross3 u v
  have hcn : 0 < ‖cross3 u v‖ := norm_pos_iff.mpr hc
  have hw1 : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcn), inv_mul_cancel₀ (ne_of_gt hcn)]
  have hwu : ⟪w, u⟫ = 0 := by
    simp [w, inner_smul_left, inner_cross3_left]
  have hwv : ⟪w, v⟫ = 0 := by
    simp [w, inner_smul_left, inner_cross3_right]
  have hcross_nw : cross3 n w = 0 := by
    have hu' : n 0 * u 0 + n 1 * u 1 + n 2 * u 2 = 0 := by simpa [space_inner_eq] using hu
    have hv' : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0 := by simpa [space_inner_eq] using hv
    have hnw : cross3 n (cross3 u v) = 0 := by
      ext i
      fin_cases i
      · change n 1 * (u 0 * v 1 - u 1 * v 0) - n 2 * (u 2 * v 0 - u 0 * v 2) = 0
        linear_combination u 0 * hv' - v 0 * hu'
      · change n 2 * (u 1 * v 2 - u 2 * v 1) - n 0 * (u 0 * v 1 - u 1 * v 0) = 0
        linear_combination u 1 * hv' - v 1 * hu'
      · change n 0 * (u 2 * v 0 - u 0 * v 2) - n 1 * (u 1 * v 2 - u 2 * v 1) = 0
        linear_combination u 2 * hv' - v 2 * hu'
    ext i
    have hi := congrFun (congrArg (fun z : Space => (z : Fin 3 → ℝ)) hnw) i
    fin_cases i
    · change n 1 * (‖cross3 u v‖⁻¹ * (u 0 * v 1 - u 1 * v 0)) -
        n 2 * (‖cross3 u v‖⁻¹ * (u 2 * v 0 - u 0 * v 2)) = 0
      change n 1 * (u 0 * v 1 - u 1 * v 0) - n 2 * (u 2 * v 0 - u 0 * v 2) = 0 at hi
      linear_combination ‖cross3 u v‖⁻¹ * hi
    · change n 2 * (‖cross3 u v‖⁻¹ * (u 1 * v 2 - u 2 * v 1)) -
        n 0 * (‖cross3 u v‖⁻¹ * (u 0 * v 1 - u 1 * v 0)) = 0
      change n 2 * (u 1 * v 2 - u 2 * v 1) - n 0 * (u 0 * v 1 - u 1 * v 0) = 0 at hi
      linear_combination ‖cross3 u v‖⁻¹ * hi
    · change n 0 * (‖cross3 u v‖⁻¹ * (u 2 * v 0 - u 0 * v 2)) -
        n 1 * (‖cross3 u v‖⁻¹ * (u 1 * v 2 - u 2 * v 1)) = 0
      change n 0 * (u 2 * v 0 - u 0 * v 2) - n 1 * (u 1 * v 2 - u 2 * v 1) = 0 at hi
      linear_combination ‖cross3 u v‖⁻¹ * hi
  have hsq : ⟪n, w⟫ ^ 2 = 1 := by
    have h0 : ‖cross3 n w‖ ^ 2 = 0 := by simp [hcross_nw]
    rw [cross3_norm_sq, hn1, hw1] at h0
    linarith
  have hfac : (⟪n, w⟫ - 1) * (⟪n, w⟫ + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · left
    have hin : ⟪n, w⟫ = 1 := by linarith
    have hd : ‖n - w‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hn1, hw1, hin]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
  · right
    have hin : ⟪n, w⟫ = -1 := by linarith
    have hd : ‖n + w‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hn1, hw1, hin]; ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))

private noncomputable def facetNormals (S : Finset Space) (hS : S.Nonempty) : Finset Space :=
  ((S ×ˢ (S ×ˢ S)).biUnion fun t =>
    let w := cross3 (t.2.1 - t.1) (t.2.2 - t.1)
    if w = 0 then ∅
    else {‖w‖⁻¹ • w, -(‖w‖⁻¹ • w)}).filter fun n =>
      ∃ v₁ ∈ S, ∃ v₂ ∈ S, ∃ v₃ ∈ S,
        ⟪n, v₁⟫ = supportVal S hS n ∧ ⟪n, v₂⟫ = supportVal S hS n ∧
        ⟪n, v₃⟫ = supportVal S hS n ∧ cross3 (v₂ - v₁) (v₃ - v₁) ≠ 0

private lemma facetNormals_norm_eq_one {S : Finset Space} (hS : S.Nonempty)
    {n : Space} (hn : n ∈ facetNormals S hS) : ‖n‖ = 1 := by
  have hmem := (Finset.mem_filter.mp hn).1
  rcases Finset.mem_biUnion.mp hmem with ⟨t, _, ht⟩
  dsimp only at ht
  split_ifs at ht with hw
  · simp at ht
  · have hpos : 0 < ‖cross3 (t.2.1 - t.1) (t.2.2 - t.1)‖ := norm_pos_iff.mpr hw
    rcases Finset.mem_insert.mp ht with rfl | ht2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    · rw [Finset.mem_singleton.mp ht2, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma facetNormals_has_triple {S : Finset Space} (hS : S.Nonempty)
    {n : Space} (hn : n ∈ facetNormals S hS) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ∃ v₃ ∈ S,
      ⟪n, v₁⟫ = supportVal S hS n ∧ ⟪n, v₂⟫ = supportVal S hS n ∧
      ⟪n, v₃⟫ = supportVal S hS n ∧ cross3 (v₂ - v₁) (v₃ - v₁) ≠ 0 :=
  (Finset.mem_filter.mp hn).2

private lemma mem_convexHull_iff_facetNormals {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space))) (x : Space) :
    x ∈ convexHull ℝ (S : Set Space) ↔ ∀ n ∈ facetNormals S hS, ⟪n, x⟫ ≤ supportVal S hS n := by
  constructor
  · intro hx n _
    exact inner_le_supportVal_convexHull hS n hx
  · intro hall
    by_contra hnot
    obtain ⟨n, hn1, ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h1, h2, h3, hcross⟩, hgt⟩ :=
      exists_facet_normal_separating hS hp₀ hnot
    have hn_mem : n ∈ facetNormals S hS := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨(v₁, v₂, v₃),
        Finset.mem_product.mpr ⟨hv₁, Finset.mem_product.mpr ⟨hv₂, hv₃⟩⟩, ?_⟩,
        ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h1, h2, h3, hcross⟩⟩
      dsimp only
      rw [if_neg hcross]
      have ho1 : ⟪n, v₂ - v₁⟫ = 0 := by rw [inner_sub_right, h2, h1, sub_self]
      have ho2 : ⟪n, v₃ - v₁⟫ = 0 := by rw [inner_sub_right, h3, h1, sub_self]
      rcases unit_eq_pm_cross3_of_ortho hcross hn1 ho1 ho2 with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    linarith [hall n hn_mem]

private noncomputable def facetSet (S : Finset Space) (hS : S.Nonempty) (n : Space) : Set Space :=
  {x ∈ convexHull ℝ (S : Set Space) | ⟪n, x⟫ = supportVal S hS n}

private lemma facetSet_isExposed {S : Finset Space} (hS : S.Nonempty) (n : Space) :
    IsExposed ℝ (convexHull ℝ (S : Set Space)) (facetSet S hS n) := by
  intro _
  refine ⟨innerSL ℝ n, ?_⟩
  ext x
  simp only [facetSet, mem_ofPred_eq, innerSL_apply_apply]
  constructor
  · rintro ⟨hx, heq⟩
    exact ⟨hx, fun y hy => by rw [heq]; exact inner_le_supportVal_convexHull hS n hy⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, le_antisymm (inner_le_supportVal_convexHull hS n hx) ?_⟩
    obtain ⟨v, hv, hveq⟩ := exists_mem_eq_supportVal hS n
    rw [← hveq]
    exact hmax v (subset_convexHull ℝ _ hv)

private lemma facetSet_finrank_eq_two {S : Finset Space} (hS : S.Nonempty)
    {n : Space} (hn : n ∈ facetNormals S hS) :
    Module.finrank ℝ (vectorSpan ℝ (facetSet S hS n)) = 2 := by
  have hn1 : ‖n‖ = 1 := facetNormals_norm_eq_one hS hn
  have hn_ne : n ≠ 0 := by intro h0; rw [h0, norm_zero] at hn1; norm_num at hn1
  have hle : Module.finrank ℝ (vectorSpan ℝ (facetSet S hS n)) ≤ 2 := by
    have hsub : vectorSpan ℝ (facetSet S hS n) ≤ (Submodule.span ℝ ({n} : Set Space))ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change a - b ∈ (Submodule.span ℝ ({n} : Set Space))ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_comm, ha.2, real_inner_comm, hb.2, sub_self]
    have h1 := Submodule.finrank_mono hsub
    have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({n} : Set Space))
    have h3 : Module.finrank ℝ (Submodule.span ℝ ({n} : Set Space)) = 1 :=
      finrank_span_singleton hn_ne
    have h4 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h1, h2, h3, hcross⟩ := facetNormals_has_triple hS hn
  have hv1f : v₁ ∈ facetSet S hS n := ⟨subset_convexHull ℝ _ hv₁, h1⟩
  have hv2f : v₂ ∈ facetSet S hS n := ⟨subset_convexHull ℝ _ hv₂, h2⟩
  have hv3f : v₃ ∈ facetSet S hS n := ⟨subset_convexHull ℝ _ hv₃, h3⟩
  have hu_ne : v₂ - v₁ ≠ 0 := by
    intro h0; apply hcross; rw [h0]; ext i; fin_cases i <;> simp [cross3]
  have hv_ns : v₃ - v₁ ∉ Submodule.span ℝ ({v₂ - v₁} : Set Space) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    apply hcross
    rw [← hr]
    ext i; fin_cases i <;> simp [cross3] <;> ring
  have hlt : Submodule.span ℝ ({v₂ - v₁} : Set Space) < vectorSpan ℝ (facetSet S hS n) := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact vsub_mem_vectorSpan ℝ hv2f hv1f
    · intro heq
      apply hv_ns
      rw [heq]
      exact vsub_mem_vectorSpan ℝ hv3f hv1f
  have hgt1 : 1 < Module.finrank ℝ (vectorSpan ℝ (facetSet S hS n)) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_span_singleton hu_ne] at this
  omega

private lemma mem_intrinsicInterior_facetSet {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {n : Space}
    {z : Space} (hzP : z ∈ convexHull ℝ (S : Set Space)) (hzn : ⟪n, z⟫ = supportVal S hS n)
    (hstrict : ∀ n' ∈ facetNormals S hS, n' ≠ n → ⟪n', z⟫ < supportVal S hS n') :
    z ∈ intrinsicInterior ℝ (facetSet S hS n) := by
  classical
  have hzf : z ∈ facetSet S hS n := ⟨hzP, hzn⟩
  let others : Finset Space := (facetNormals S hS).erase n
  have hex_eta : ∃ η > 0, ∀ n' ∈ others, ∀ w ∈ Metric.ball z η, ⟪n', w⟫ < supportVal S hS n' := by
    by_cases ho : others.Nonempty
    · obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image others (fun n' => supportVal S hS n' - ⟪n', z⟫) ho
      have hne0 : n₀ ≠ n := (Finset.mem_erase.mp hn₀).1
      have hm0 : n₀ ∈ facetNormals S hS := (Finset.mem_erase.mp hn₀).2
      have hpos : 0 < supportVal S hS n₀ - ⟪n₀, z⟫ := by linarith [hstrict n₀ hm0 hne0]
      refine ⟨(supportVal S hS n₀ - ⟪n₀, z⟫) / 2, by linarith, fun n' hn' w hw => ?_⟩
      have hn'mem : n' ∈ facetNormals S hS := (Finset.mem_erase.mp hn').2
      have hn'1 : ‖n'‖ = 1 := facetNormals_norm_eq_one hS hn'mem
      have hdiff : ⟪n', w - z⟫ ≤ ‖w - z‖ := by
        calc ⟪n', w - z⟫ ≤ |⟪n', w - z⟫| := le_abs_self _
          _ ≤ ‖n'‖ * ‖w - z‖ := abs_real_inner_le_norm _ _
          _ = ‖w - z‖ := by rw [hn'1, one_mul]
      have hdist : ‖w - z‖ < (supportVal S hS n₀ - ⟪n₀, z⟫) / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hle_min := hmin n' hn'
      rw [inner_sub_right] at hdiff
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at ho
      exact ⟨1, zero_lt_one, fun n' hn' => by simp [ho] at hn'⟩
  obtain ⟨η, hη, hball⟩ := hex_eta
  rw [mem_intrinsicInterior]
  refine ⟨⟨z, subset_affineSpan ℝ _ hzf⟩, mem_interior.mpr ⟨Metric.ball ⟨z, subset_affineSpan ℝ _ hzf⟩ η,
    ?_, Metric.isOpen_ball, Metric.mem_ball_self hη⟩, rfl⟩
  intro w hw
  have hw_ball : (w : Space) ∈ Metric.ball z η := by
    simpa [Metric.mem_ball, Subtype.dist_eq] using hw
  have hw_plane : ⟪n, (w : Space)⟫ = supportVal S hS n := by
    have hsub : affineSpan ℝ (facetSet S hS n) ≤
        AffineSubspace.mk' z (Submodule.span ℝ ({n} : Set Space))ᗮ := by
      rw [affineSpan_le]
      intro u hu
      change u -ᵥ z ∈ (Submodule.span ℝ ({n} : Set Space))ᗮ
      change u - z ∈ (Submodule.span ℝ ({n} : Set Space))ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_comm, hu.2, real_inner_comm, hzn, sub_self]
    have hmem := hsub w.2
    change (w : Space) - z ∈ (Submodule.span ℝ ({n} : Set Space))ᗮ at hmem
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left] at hmem
    rw [real_inner_comm] at hzn ⊢
    linarith
  refine ⟨(mem_convexHull_iff_facetNormals hS hp₀ w).mpr fun n' hn' => ?_, hw_plane⟩
  by_cases hEq : n' = n
  · rw [hEq, hw_plane]
  · exact le_of_lt (hball n' (Finset.mem_erase.mpr ⟨hEq, hn'⟩) w hw_ball)

private noncomputable def activeFacets (S : Finset Space) (hS : S.Nonempty) (z : Space) :
    Finset Space :=
  (facetNormals S hS).filter (fun n => ⟪n, z⟫ = supportVal S hS n)

private def polyVerts (S : Finset Space) (hS : S.Nonempty) : Set Space :=
  {z ∈ frontier (convexHull ℝ (S : Set Space)) |
    Submodule.span ℝ (activeFacets S hS z : Set Space) = ⊤}

private lemma polyVerts_finite {S : Finset Space} (hS : S.Nonempty) :
    (polyVerts S hS).Finite := by
  have hsub : polyVerts S hS ⊆ ⋃ A ∈ (facetNormals S hS).powerset.filter
      (fun A : Finset Space => Submodule.span ℝ (A : Set Space) = ⊤),
      {z : Space | ∀ n ∈ A, ⟪n, z⟫ = supportVal S hS n} := by
    intro z hz
    refine mem_iUnion₂.mpr ⟨activeFacets S hS z, Finset.mem_filter.mpr ⟨?_, hz.2⟩, ?_⟩
    · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun A hA => ?_).subset hsub
  have htop : Submodule.span ℝ (A : Set Space) = ⊤ := (Finset.mem_filter.mp hA).2
  refine Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ => ?_
  have horth : z₁ - z₂ ∈ (Submodule.span ℝ (A : Set Space))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
        rw [inner_add_left, hx, hy, add_zero])
      (fun r x _ hx => by rw [inner_smul_left, hx, mul_zero]) hv
    intro n hn
    rw [inner_sub_right, hz₁ n hn, hz₂ n hn, sub_self]
  rw [htop] at horth
  have h0 : ⟪z₁ - z₂, z₁ - z₂⟫ = 0 := (Submodule.mem_orthogonal ⊤ _).mp horth (z₁ - z₂) trivial
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma activeFacets_card_one_or_two {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {z : Space} (hz : z ∈ frontier (convexHull ℝ (S : Set Space)))
    (hnotv : z ∉ polyVerts S hS) :
    (∃ n ∈ facetNormals S hS, activeFacets S hS z = {n}) ∨
    (∃ n₁ ∈ facetNormals S hS, ∃ n₂ ∈ facetNormals S hS,
      n₁ ≠ n₂ ∧ cross3 n₁ n₂ ≠ 0 ∧ activeFacets S hS z = {n₁, n₂}) := by
  classical
  have hPclosed : IsClosed (convexHull ℝ (S : Set Space)) :=
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hzP : z ∈ convexHull ℝ (S : Set Space) := by
    have := hz.1; rwa [hPclosed.closure_eq] at this
  have hact_ne : (activeFacets S hS z).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hstrict : ∀ n ∈ facetNormals S hS, ⟪n, z⟫ < supportVal S hS n := by
      intro n hn
      have hle := inner_le_supportVal_convexHull hS n hzP
      have hne : ⟪n, z⟫ ≠ supportVal S hS n := by
        intro heq
        have : n ∈ activeFacets S hS z := Finset.mem_filter.mpr ⟨hn, heq⟩
        simp [hempty] at this
      exact lt_of_le_of_ne hle hne
    -- Every facet inequality is strict at z, so z ∈ interior P, contradicting z ∈ frontier P.
    have hFne : (facetNormals S hS).Nonempty := by
      by_contra hFe
      rw [Finset.not_nonempty_iff_eq_empty] at hFe
      have htop : ∀ x : Space, x ∈ convexHull ℝ (S : Set Space) := fun x =>
        (mem_convexHull_iff_facetNormals hS hp₀ x).mpr (fun n hn => by simp [hFe] at hn)
      have hbd := (S.finite_toSet.isCompact_convexHull ℝ).isBounded
      rw [Metric.isBounded_iff_subset_closedBall 0] at hbd
      rcases hbd with ⟨R, hR⟩
      have hmem := hR (htop !₂[|R| + 1, 0, 0])
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hnorm : ‖(!₂[|R| + 1, 0, 0] : Space)‖ = |R| + 1 := by
        have hsq := space_norm_sq (!₂[|R| + 1, 0, 0] : Space)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsq
        nlinarith [norm_nonneg (!₂[|R| + 1, 0, 0] : Space), abs_nonneg R]
      linarith [le_abs_self R]
    obtain ⟨n₀, hn₀, hmin⟩ := Finset.exists_min_image (facetNormals S hS)
      (fun n => supportVal S hS n - ⟪n, z⟫) hFne
    have hpos : 0 < supportVal S hS n₀ - ⟪n₀, z⟫ := by linarith [hstrict n₀ hn₀]
    have hzint : z ∈ interior (convexHull ℝ (S : Set Space)) := by
      refine mem_interior.mpr ⟨Metric.ball z ((supportVal S hS n₀ - ⟪n₀, z⟫) / 2),
        fun w hw => ?_, Metric.isOpen_ball, Metric.mem_ball_self (by linarith)⟩
      rw [mem_convexHull_iff_facetNormals hS hp₀]
      intro n hn
      have hn1 : ‖n‖ = 1 := facetNormals_norm_eq_one hS hn
      have hdiff : ⟪n, w - z⟫ ≤ ‖w - z‖ := by
        calc ⟪n, w - z⟫ ≤ |⟪n, w - z⟫| := le_abs_self _
          _ ≤ ‖n‖ * ‖w - z‖ := abs_real_inner_le_norm _ _
          _ = ‖w - z‖ := by rw [hn1, one_mul]
      have hdist : ‖w - z‖ < (supportVal S hS n₀ - ⟪n₀, z⟫) / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [inner_sub_right] at hdiff
      linarith [hmin n hn]
    exact hz.2 hzint
  have hnot_top : Submodule.span ℝ (activeFacets S hS z : Set Space) ≠ ⊤ := fun h => hnotv ⟨hz, h⟩
  have hdim_le2 : Module.finrank ℝ (Submodule.span ℝ (activeFacets S hS z : Set Space)) ≤ 2 := by
    have hlt : Submodule.span ℝ (activeFacets S hS z : Set Space) < ⊤ := lt_top_iff_ne_top.mpr hnot_top
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_top, finrank_euclideanSpace_fin] at hfin
    omega
  -- Check that no two distinct active normals are antipodal (since ⟨n, p₀ - z⟩ < 0 for all active n).
  have hneg_lt : ∀ n ∈ activeFacets S hS z, ⟪n, p₀ - z⟫ < 0 := by
    intro n hn
    have hnf : n ∈ facetNormals S hS := (Finset.mem_filter.mp hn).1
    have hnz : ⟪n, z⟫ = supportVal S hS n := (Finset.mem_filter.mp hn).2
    have hn1 : ‖n‖ = 1 := facetNormals_norm_eq_one hS hnf
    have hnne : n ≠ 0 := by intro h0; rw [h0, norm_zero] at hn1; norm_num at hn1
    have hlt := inner_lt_supportVal_of_mem_interior hS hp₀ hnne
    rw [inner_sub_right, hnz]
    linarith
  have hcross_ne : ∀ n₁ ∈ activeFacets S hS z, ∀ n₂ ∈ activeFacets S hS z,
      n₁ ≠ n₂ → cross3 n₁ n₂ ≠ 0 := by
    intro n₁ hn₁ n₂ hn₂ hne h0
    have h1 : ‖n₁‖ = 1 := facetNormals_norm_eq_one hS (Finset.mem_filter.mp hn₁).1
    have h2 : ‖n₂‖ = 1 := facetNormals_norm_eq_one hS (Finset.mem_filter.mp hn₂).1
    have hsq : ⟪n₁, n₂⟫ ^ 2 = 1 := by
      have h0' : ‖cross3 n₁ n₂‖ ^ 2 = 0 := by simp [h0]
      rw [cross3_norm_sq, h1, h2] at h0'; linarith
    have hfac : (⟪n₁, n₂⟫ - 1) * (⟪n₁, n₂⟫ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hp | hm
    · have hd : ‖n₁ - n₂‖ ^ 2 = 0 := by rw [norm_sub_sq_real, h1, h2]; linarith
      exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd)))
    · have hd : ‖n₁ + n₂‖ ^ 2 = 0 := by rw [norm_add_sq_real, h1, h2]; linarith
      have heq : n₂ = -n₁ := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
      have ha1 := hneg_lt n₁ hn₁
      have ha2 := hneg_lt n₂ hn₂
      rw [heq, inner_neg_left] at ha2
      linarith
  -- Now prove (activeFacets S hS z).card ≤ 2.
  have hcard_le2 : (activeFacets S hS z).card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨n₁, hn₁, n₂, hn₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (activeFacets S hS z).card)
    have herase_ne : ((activeFacets S hS z).erase n₁ |>.erase n₂).Nonempty := by
      have h1 : 2 < (activeFacets S hS z).card := hgt
      have h2 : ((activeFacets S hS z).erase n₁).card = (activeFacets S hS z).card - 1 :=
        Finset.card_erase_of_mem hn₁
      have hn2e : n₂ ∈ (activeFacets S hS z).erase n₁ := Finset.mem_erase.mpr ⟨h12.symm, hn₂⟩
      have h3 : (((activeFacets S hS z).erase n₁).erase n₂).card =
          ((activeFacets S hS z).erase n₁).card - 1 := Finset.card_erase_of_mem hn2e
      exact Finset.card_pos.mp (by omega)
    obtain ⟨n₃, hn₃'⟩ := herase_ne
    have h23 : n₃ ≠ n₂ := (Finset.mem_erase.mp hn₃').1
    have hn₃e : n₃ ∈ (activeFacets S hS z).erase n₁ := (Finset.mem_erase.mp hn₃').2
    have h13 : n₃ ≠ n₁ := (Finset.mem_erase.mp hn₃e).1
    have hn₃ : n₃ ∈ activeFacets S hS z := (Finset.mem_erase.mp hn₃e).2
    -- Since span (activeFacets) has dim ≤ 2 and n₁, n₂ are linearly independent, n₃ ∈ span {n₁, n₂}.
    have hspan_eq : Submodule.span ℝ ({n₁, n₂} : Set Space) =
        Submodule.span ℝ (activeFacets S hS z : Set Space) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        intro v hv
        rcases hv with rfl | rfl
        · exact Submodule.subset_span (Finset.mem_coe.mpr hn₁)
        · exact Submodule.subset_span (Finset.mem_coe.mpr hn₂)
      · have hc12 : cross3 n₁ n₂ ≠ 0 := hcross_ne n₁ hn₁ n₂ hn₂ h12
        have hn1_ne : n₁ ≠ 0 := by intro h0; apply hc12; rw [h0]; ext i; fin_cases i <;> simp [cross3]
        have hn2_ns : n₂ ∉ Submodule.span ℝ ({n₁} : Set Space) := by
          intro hmem; rw [Submodule.mem_span_singleton] at hmem; rcases hmem with ⟨r, hr⟩
          apply hc12; rw [← hr]; ext i; fin_cases i <;> simp [cross3] <;> ring
        have hlt : Submodule.span ℝ ({n₁} : Set Space) < Submodule.span ℝ ({n₁, n₂} : Set Space) := by
          refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
          intro heq; apply hn2_ns; rw [heq]; exact Submodule.subset_span (by simp)
        have hfin12 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ ({n₁, n₂} : Set Space)) := by
          have := Submodule.finrank_lt_finrank_of_lt hlt
          rw [finrank_span_singleton hn1_ne] at this; omega
        have hmono : Module.finrank ℝ (Submodule.span ℝ ({n₁, n₂} : Set Space)) ≤
            Module.finrank ℝ (Submodule.span ℝ (activeFacets S hS z : Set Space)) :=
          Submodule.finrank_mono (Submodule.span_le.mpr fun v hv => by
            rcases hv with rfl | rfl
            · exact Submodule.subset_span (Finset.mem_coe.mpr hn₁)
            · exact Submodule.subset_span (Finset.mem_coe.mpr hn₂))
        omega
    have hn₃_mem : n₃ ∈ Submodule.span ℝ ({n₁, n₂} : Set Space) := by
      rw [hspan_eq]; exact Submodule.subset_span (Finset.mem_coe.mpr hn₃)
    rw [Submodule.mem_span_pair] at hn₃_mem
    rcases hn₃_mem with ⟨a, b, hab⟩
    have ha_ne : a ≠ 0 := by
      intro ha0; rw [ha0, zero_smul, zero_add] at hab
      apply hcross_ne n₂ hn₂ n₃ hn₃ h23.symm
      rw [← hab]; ext i; fin_cases i <;> simp [cross3] <;> ring
    have hb_ne : b ≠ 0 := by
      intro hb0; rw [hb0, zero_smul, add_zero] at hab
      apply hcross_ne n₁ hn₁ n₃ hn₃ h13.symm
      rw [← hab]; ext i; fin_cases i <;> simp [cross3] <;> ring
    -- Since a • n₁ + b • n₂ = n₃ and all three have negative inner product with p₀ - z,
    -- one of the three is a strictly positive linear combination of the other two!
    have hpos_comb : ∃ m₁ m₂ m₃ : Space, m₁ ∈ activeFacets S hS z ∧ m₂ ∈ activeFacets S hS z ∧
        m₃ ∈ activeFacets S hS z ∧ m₁ ≠ m₃ ∧
        ∃ r₁ r₃ : ℝ, 0 < r₁ ∧ 0 < r₃ ∧ m₂ = r₁ • m₁ + r₃ • m₃ := by
      rcases lt_or_gt_of_ne ha_ne with ha | ha <;> rcases lt_or_gt_of_ne hb_ne with hb | hb
      · -- a < 0, b < 0: impossible because ⟨n₃, p₀ - z⟩ < 0 while a ⟨n₁, p₀ - z⟩ + b ⟨n₂, p₀ - z⟩ > 0
        exfalso
        have h1 := hneg_lt n₁ hn₁
        have h2 := hneg_lt n₂ hn₂
        have h3 := hneg_lt n₃ hn₃
        rw [← hab, inner_add_left, inner_smul_left, inner_smul_left] at h3
        simp only [conj_trivial] at h3
        nlinarith
      · -- a < 0, b > 0: n₂ = (-a/b) • n₁ + (1/b) • n₃
        exact ⟨n₁, n₂, n₃, hn₁, hn₂, hn₃, h13.symm, -a / b, 1 / b, div_pos (by linarith) hb,
          div_pos zero_lt_one hb, by
            have h1 : b • n₂ = (-a) • n₁ + n₃ := by
              rw [← hab, neg_smul]; abel
            have := congrArg (fun v : Space => b⁻¹ • v) h1
            simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hb), one_smul] at this
            rw [this]; congr 1 <;> congr 1 <;> ring⟩
      · -- a > 0, b < 0: n₁ = (-b/a) • n₂ + (1/a) • n₃
        exact ⟨n₂, n₁, n₃, hn₂, hn₁, hn₃, h23.symm, -b / a, 1 / a, div_pos (by linarith) ha,
          div_pos zero_lt_one ha, by
            have h1 : a • n₁ = (-b) • n₂ + n₃ := by
              rw [← hab, neg_smul]; abel
            have := congrArg (fun v : Space => a⁻¹ • v) h1
            simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul] at this
            rw [this]; congr 1 <;> congr 1 <;> ring⟩
      · -- a > 0, b > 0: n₃ = a • n₁ + b • n₂
        exact ⟨n₁, n₃, n₂, hn₁, hn₃, hn₂, h12, a, b, ha, hb, hab.symm⟩
    obtain ⟨m₁, m₂, m₃, hm₁, hm₂, hm₃, h13ne, r₁, r₃, hr₁, hr₃, hm2eq⟩ := hpos_comb
    -- Then facetSet m₂ lies in {x | ⟨m₁, x - z⟩ = 0 ∧ ⟨m₃, x - z⟩ = 0}, which has dim ≤ 1, contradicting finrank = 2!
    have hsub_line : vectorSpan ℝ (facetSet S hS m₂) ≤
        (Submodule.span ℝ ({m₁, m₃} : Set Space))ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hfac_zero : ∀ w ∈ facetSet S hS m₂, ⟪m₁, w - z⟫ = 0 ∧ ⟪m₃, w - z⟫ = 0 := by
        intro w hw
        have hle1 : ⟪m₁, w - z⟫ ≤ 0 := by
          rw [inner_sub_right, (Finset.mem_filter.mp hm₁).2]
          linarith [inner_le_supportVal_convexHull hS m₁ hw.1]
        have hle3 : ⟪m₃, w - z⟫ ≤ 0 := by
          rw [inner_sub_right, (Finset.mem_filter.mp hm₃).2]
          linarith [inner_le_supportVal_convexHull hS m₃ hw.1]
        have hsum0 : r₁ * ⟪m₁, w - z⟫ + r₃ * ⟪m₃, w - z⟫ = 0 := by
          have : ⟪m₂, w - z⟫ = 0 := by
            rw [inner_sub_right, hw.2, (Finset.mem_filter.mp hm₂).2, sub_self]
          rw [hm2eq, inner_add_left, inner_smul_left, inner_smul_left] at this
          simpa only [conj_trivial] using this
        constructor <;> nlinarith
      obtain ⟨hx1, hx3⟩ := hfac_zero x hx
      obtain ⟨hy1, hy3⟩ := hfac_zero y hy
      change x - y ∈ (Submodule.span ℝ ({m₁, m₃} : Set Space))ᗮ
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
          rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha => by rw [inner_smul_left, ha, mul_zero]) hv
      intro m hm
      rcases hm with rfl | rfl
      · rw [show x - y = (x - z) - (y - z) by abel, inner_sub_right, hx1, hy1, sub_self]
      · rw [show x - y = (x - z) - (y - z) by abel, inner_sub_right, hx3, hy3, sub_self]
    have hfin_m2 := facetSet_finrank_eq_two hS (Finset.mem_filter.mp hm₂).1
    have hmono := Submodule.finrank_mono hsub_line
    have horth_dim := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({m₁, m₃} : Set Space))
    have hc13 : cross3 m₁ m₃ ≠ 0 := hcross_ne m₁ hm₁ m₃ hm₃ h13ne
    have hm1_ne : m₁ ≠ 0 := by intro h0; apply hc13; rw [h0]; ext i; fin_cases i <;> simp [cross3]
    have hm3_ns : m₃ ∉ Submodule.span ℝ ({m₁} : Set Space) := by
      intro hmem; rw [Submodule.mem_span_singleton] at hmem; rcases hmem with ⟨r, hr⟩
      apply hc13; rw [← hr]; ext i; fin_cases i <;> simp [cross3] <;> ring
    have hlt : Submodule.span ℝ ({m₁} : Set Space) < Submodule.span ℝ ({m₁, m₃} : Set Space) := by
      refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
      intro heq; apply hm3_ns; rw [heq]; exact Submodule.subset_span (by simp)
    have hfin13 : 2 ≤ Module.finrank ℝ (Submodule.span ℝ ({m₁, m₃} : Set Space)) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [finrank_span_singleton hm1_ne] at this; omega
    have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
    omega
  -- Conclude card = 1 or card = 2.
  have hcard_pos : 0 < (activeFacets S hS z).card := Finset.card_pos.mpr hact_ne
  rcases (by omega : (activeFacets S hS z).card = 1 ∨ (activeFacets S hS z).card = 2) with hc1 | hc2
  · obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hc1
    have hnf : n ∈ facetNormals S hS := (Finset.mem_filter.mp (hn ▸ Finset.mem_singleton_self n)).1
    exact Or.inl ⟨n, hnf, hn⟩
  · obtain ⟨n₁, n₂, hne, heq⟩ := Finset.card_eq_two.mp hc2
    have hn₁a : n₁ ∈ activeFacets S hS z := heq ▸ Finset.mem_insert_self _ _
    have hn₂a : n₂ ∈ activeFacets S hS z := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact Or.inr ⟨n₁, (Finset.mem_filter.mp hn₁a).1, n₂, (Finset.mem_filter.mp hn₂a).1,
      hne, hcross_ne n₁ hn₁a n₂ hn₂a hne, heq⟩

/- ============================================================================
   Section 3: Topology of the cut disk and connectedness of Ω = interior D \ S_D
   ============================================================================ -/

private def det2 (u v : Paper) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma finite_quad_roots {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    {t : ℝ | A * t ^ 2 + B * t + C = 0}.Finite := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hAB.resolve_left (not_not.mpr hA)
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
    change A * t₁ ^ 2 + B * t₁ + C = 0 at ht₁
    change A * t₂ ^ 2 + B * t₂ + C = 0 at ht₂
    rw [hA] at ht₁ ht₂
    have hmul : B * (t₁ - t₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB)
  · by_cases hne : ({t : ℝ | A * t ^ 2 + B * t + C = 0}).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      change A * t₀ ^ 2 + B * t₀ + C = 0 at ht₀
      have hsub : {t : ℝ | A * t ^ 2 + B * t + C = 0} ⊆ ({t₀, -(t₀ + B / A)} : Set ℝ) := by
        intro t ht
        change A * t ^ 2 + B * t + C = 0 at ht
        have hfac : (t - t₀) * (A * (t + t₀) + B) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · right
          have : A * (t + (t₀ + B / A)) = 0 := by field_simp [hA]; linarith
          have h0 := (mul_eq_zero.mp this).resolve_left hA
          exact Set.mem_singleton_iff.mpr (by linarith)
      exact ((Set.finite_singleton _).insert t₀).subset hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty

private lemma isConnected_closedBall_sdiff_finite {F : Set Paper} (hF : F.Finite) :
    IsConnected (Metric.closedBall (0 : Paper) 1 \ F) := by
  let para : ℝ → Paper := fun t => !₂[t, t ^ 2]
  have hpara_ball : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), para t ∈ Metric.closedBall (0 : Paper) 1 := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖para t‖ ^ 2 = t ^ 2 + (t ^ 2) ^ 2 := by
      rw [paper_norm_sq]; simp [para]
    have ht1 : t ^ 2 < 1 / 4 := by nlinarith [ht.1, ht.2]
    nlinarith [norm_nonneg (para t), hsq, ht1]
  have hpara_inj : Function.Injective para := by
    intro t₁ t₂ h
    have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h) 0
    simpa [para] using this
  have hbad_collin : ∀ p q : Paper, p ≠ q →
      {t : ℝ | det2 (para t - p) (q - p) = 0}.Finite := by
    intro p q hpq
    have hne : -(q 0 - p 0) ≠ 0 ∨ (q 1 - p 1) ≠ 0 := by
      by_contra h
      push Not at h
      apply hpq
      ext i
      fin_cases i
      · change p 0 = q 0; linarith [h.1]
      · change p 1 = q 1; linarith [h.2]
    have heq : {t : ℝ | det2 (para t - p) (q - p) = 0} =
        {t : ℝ | -(q 0 - p 0) * t ^ 2 + (q 1 - p 1) * t +
          (p 1 * (q 0 - p 0) - p 0 * (q 1 - p 1)) = 0} := by
      ext t
      simp only [mem_ofPred_eq, det2, para, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact finite_quad_roots hne
  have hne_set : (Metric.closedBall (0 : Paper) 1 \ F).Nonempty := by
    have hbad : (para ⁻¹' F).Finite := hF.preimage hpara_inj.injOn
    have hinf : (Set.Ioo (0 : ℝ) (1 / 2) \ para ⁻¹' F).Infinite :=
      (Set.Ioo_infinite (by norm_num)).sdiff hbad
    obtain ⟨t, ht⟩ := hinf.nonempty
    exact ⟨para t, hpara_ball t ht.1, ht.2⟩
  refine ⟨hne_set, ?_⟩
  obtain ⟨a, ha⟩ := hne_set
  have hseg_conn : ∀ b ∈ Metric.closedBall (0 : Paper) 1 \ F,
      ∃ s : Set Paper, IsPreconnected s ∧ s ⊆ Metric.closedBall (0 : Paper) 1 \ F ∧
        a ∈ s ∧ b ∈ s := by
    intro b hb
    let bad : Set ℝ :=
      (para ⁻¹' F) ∪
      (⋃ f ∈ F, {t : ℝ | det2 (para t - a) (f - a) = 0}) ∪
      (⋃ f ∈ F, {t : ℝ | det2 (para t - b) (f - b) = 0})
    have hbad_fin : bad.Finite := by
      refine ((hF.preimage hpara_inj.injOn).union ?_).union ?_
      · exact hF.biUnion fun f hf => hbad_collin a f (fun h => ha.2 (h ▸ hf))
      · exact hF.biUnion fun f hf => hbad_collin b f (fun h => hb.2 (h ▸ hf))
    obtain ⟨t, htIoo, htnot⟩ := ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 2)).sdiff hbad_fin).nonempty
    let c : Paper := para t
    have hc_ball : c ∈ Metric.closedBall (0 : Paper) 1 := hpara_ball t htIoo
    have hc_notF : c ∉ F := fun hcF => htnot (Or.inl (Or.inl hcF))
    let γ₁ : ℝ → Paper := fun s => (1 - s) • a + s • c
    let γ₂ : ℝ → Paper := fun s => (1 - s) • c + s • b
    have hγ₁_sub : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ Metric.closedBall (0 : Paper) 1 \ F := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨(convex_closedBall (0 : Paper) 1) ha.1 hc_ball (by linarith [hs.2]) hs.1 (by ring), ?_⟩
      intro hf
      apply htnot
      refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨γ₁ s, hf, ?_⟩))
      change det2 (c - a) (γ₁ s - a) = 0
      have hdiff : γ₁ s - a = s • (c - a) := by dsimp [γ₁]; module
      rw [hdiff]
      simp [det2]; ring
    have hγ₂_sub : γ₂ '' Set.Icc (0 : ℝ) 1 ⊆ Metric.closedBall (0 : Paper) 1 \ F := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨(convex_closedBall (0 : Paper) 1) hc_ball hb.1 (by linarith [hs.2]) hs.1 (by ring), ?_⟩
      intro hf
      apply htnot
      refine Or.inr (mem_iUnion₂.mpr ⟨γ₂ s, hf, ?_⟩)
      change det2 (c - b) (γ₂ s - b) = 0
      have hdiff : γ₂ s - b = (1 - s) • (c - b) := by dsimp [γ₂]; module
      rw [hdiff]
      simp [det2]; ring
    have hconn1 : IsPreconnected (γ₁ '' Set.Icc (0 : ℝ) 1) :=
      (isPreconnected_Icc).image γ₁ (by dsimp [γ₁]; fun_prop)
    have hconn2 : IsPreconnected (γ₂ '' Set.Icc (0 : ℝ) 1) :=
      (isPreconnected_Icc).image γ₂ (by dsimp [γ₂]; fun_prop)
    have hc1 : c ∈ γ₁ '' Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ₁]⟩
    have hc2 : c ∈ γ₂ '' Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ₂]⟩
    refine ⟨γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1,
      hconn1.union c hc1 hc2 hconn2,
      Set.union_subset hγ₁_sub hγ₂_sub,
      Or.inl ⟨0, left_mem_Icc.mpr zero_le_one, by simp [γ₁]⟩,
      Or.inr ⟨1, right_mem_Icc.mpr zero_le_one, by simp [γ₂]⟩⟩
  -- A set in which every point shares a preconnected subset with `a` is preconnected.
  intro U V hU hV hsub hU_ne hV_ne
  obtain ⟨x, hxS, hxU⟩ := hU_ne
  obtain ⟨y, hyS, hyV⟩ := hV_ne
  obtain ⟨sx, hsx_conn, hsx_sub, hax, hxx⟩ := hseg_conn x hxS
  obtain ⟨sy, hsy_conn, hsy_sub, hay, hyy⟩ := hseg_conn y hyS
  have hU_or_V : a ∈ U ∨ a ∈ V := hsub ha
  rcases hU_or_V with haU | haV
  · have hcov : sy ⊆ U ∪ V := hsy_sub.trans hsub
    obtain ⟨w, hw_sy, hwU, hwV⟩ := hsy_conn U V hU hV hcov ⟨a, hay, haU⟩ ⟨y, hyy, hyV⟩
    exact ⟨w, hsy_sub hw_sy, hwU, hwV⟩
  · have hcov : sx ⊆ U ∪ V := hsx_sub.trans hsub
    obtain ⟨w, hw_sx, hwU, hwV⟩ := hsx_conn U V hU hV hcov ⟨x, hxx, hxU⟩ ⟨a, hax, haV⟩
    exact ⟨w, hsx_sub hw_sx, hwU, hwV⟩

private lemma triangle_det2_ne_zero {v : Fin 3 → Paper}
    (hint : (interior (triangle v)).Nonempty) :
    det2 (v 1 - v 0) (v 2 - v 0) ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  -- Find a nonzero vector w orthogonal to both v 1 - v 0 and v 2 - v 0.
  have hex_w : ∃ w : Paper, w ≠ 0 ∧ ⟪w, v 1 - v 0⟫ = 0 ∧ ⟪w, v 2 - v 0⟫ = 0 := by
    by_cases h1 : v 1 - v 0 = 0
    · by_cases h2 : v 2 - v 0 = 0
      · exact ⟨!₂[1, 0], by intro h; have := congrFun (congrArg (fun z : Paper => (z : Fin 2 → ℝ)) h) 0; simp at this,
          by simp [h1], by simp [h2]⟩
      · refine ⟨!₂[-(v 2 - v 0) 1, (v 2 - v 0) 0], ?_, by simp [h1], by simp [paper_inner_eq]; ring⟩
        intro hw
        apply h2
        ext i
        have h0' := congrFun (congrArg (fun z : Paper => (z : Fin 2 → ℝ)) hw) 0
        have h1' := congrFun (congrArg (fun z : Paper => (z : Fin 2 → ℝ)) hw) 1
        fin_cases i
        · change (v 2 - v 0) 0 = 0; simpa using h1'
        · change (v 2 - v 0) 1 = 0; simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0'; linarith
    · refine ⟨!₂[-(v 1 - v 0) 1, (v 1 - v 0) 0], ?_, by simp [paper_inner_eq]; ring, ?_⟩
      · intro hw
        apply h1
        ext i
        have h0' := congrFun (congrArg (fun z : Paper => (z : Fin 2 → ℝ)) hw) 0
        have h1' := congrFun (congrArg (fun z : Paper => (z : Fin 2 → ℝ)) hw) 1
        fin_cases i
        · change (v 1 - v 0) 0 = 0; simpa using h1'
        · change (v 1 - v 0) 1 = 0; simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0'; linarith
      · simp only [paper_inner_eq, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
        have h0' : (v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 1 1 - v 0 1) * (v 2 0 - v 0 0) = 0 := by
          simpa [det2] using h0
        linarith
  obtain ⟨w, hw_ne, hw1, hw2⟩ := hex_w
  have hplane : ∀ x ∈ triangle v, ⟪w, x⟫ = ⟪w, v 0⟫ := by
    have hconv : Convex ℝ {x : Paper | ⟪w, x⟫ = ⟪w, v 0⟫} := by
      intro a ha b hb s t _ _ hst
      change ⟪w, s • a + t • b⟫ = ⟪w, v 0⟫
      rw [inner_add_right, inner_smul_right, inner_smul_right, ha, hb]
      calc s * ⟪w, v 0⟫ + t * ⟪w, v 0⟫ = (s + t) * ⟪w, v 0⟫ := by ring
        _ = ⟪w, v 0⟫ := by rw [hst, one_mul]
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · rfl
    · change ⟪w, v 1⟫ = ⟪w, v 0⟫; rw [inner_sub_right] at hw1; linarith
    · change ⟪w, v 2⟫ = ⟪w, v 0⟫; rw [inner_sub_right] at hw2; linarith
  have hqw : ⟪w, q⟫ = ⟪w, v 0⟫ := hplane q (interior_subset hq)
  let q' : Paper := q + (ε / (2 * ‖w‖)) • w
  have hq'_mem : q' ∈ triangle v := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, show q' - q = (ε / (2 * ‖w‖)) • w by dsimp [q']; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    calc ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hq'w := hplane q' hq'_mem
  dsimp [q'] at hq'w
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hqw] at hq'w
  have hpos : 0 < (ε / (2 * ‖w‖)) * ‖w‖ ^ 2 := by positivity
  linarith

private lemma triangle_halfspaces {v : Fin 3 → Paper}
    (hint : (interior (triangle v)).Nonempty) :
    ∃ (n : Fin 3 → Paper) (c : Fin 3 → ℝ),
      (∀ i, ‖n i‖ = 1) ∧
      ∀ x : Paper, x ∈ triangle v ↔ ∀ i : Fin 3, ⟪n i, x⟫ ≤ c i := by
  have hΔ : det2 (v 1 - v 0) (v 2 - v 0) ≠ 0 := triangle_det2_ne_zero hint
  let Δ : ℝ := det2 (v 1 - v 0) (v 2 - v 0)
  let m1 : Paper := !₂[(v 2 - v 0) 1 / Δ, -((v 2 - v 0) 0) / Δ]
  let m2 : Paper := !₂[-((v 1 - v 0) 1) / Δ, (v 1 - v 0) 0 / Δ]
  let m0 : Paper := -(m1 + m2)
  have hm1_eval : ∀ x : Paper, ⟪m1, x - v 0⟫ = det2 (x - v 0) (v 2 - v 0) / Δ := by
    intro x; simp [m1, paper_inner_eq, det2]; ring
  have hm2_eval : ∀ x : Paper, ⟪m2, x - v 0⟫ = det2 (v 1 - v 0) (x - v 0) / Δ := by
    intro x; simp [m2, paper_inner_eq, det2]; ring
  have hreconst : ∀ x : Paper,
      (1 - ⟪m1, x - v 0⟫ - ⟪m2, x - v 0⟫) • v 0 + ⟪m1, x - v 0⟫ • v 1 + ⟪m2, x - v 0⟫ • v 2 = x := by
    intro x
    rw [hm1_eval, hm2_eval]
    have hcancel : ∀ a : ℝ, Δ * (a / Δ) = a := fun a => mul_div_cancel₀ a hΔ
    let a1 : ℝ := det2 (x - v 0) (v 2 - v 0)
    let a2 : ℝ := det2 (v 1 - v 0) (x - v 0)
    ext i
    fin_cases i
    · change (1 - a1 / Δ - a2 / Δ) * v 0 0 + (a1 / Δ) * v 1 0 + (a2 / Δ) * v 2 0 = x 0
      apply mul_left_cancel₀ hΔ
      have h1 : Δ * ((1 - a1 / Δ - a2 / Δ) * v 0 0 + (a1 / Δ) * v 1 0 + (a2 / Δ) * v 2 0) =
          (Δ - a1 - a2) * v 0 0 + a1 * v 1 0 + a2 * v 2 0 := by
        linear_combination (v 1 0 - v 0 0) * hcancel a1 + (v 2 0 - v 0 0) * hcancel a2
      rw [h1]
      dsimp [Δ, a1, a2, det2]
      ring
    · change (1 - a1 / Δ - a2 / Δ) * v 0 1 + (a1 / Δ) * v 1 1 + (a2 / Δ) * v 2 1 = x 1
      apply mul_left_cancel₀ hΔ
      have h1 : Δ * ((1 - a1 / Δ - a2 / Δ) * v 0 1 + (a1 / Δ) * v 1 1 + (a2 / Δ) * v 2 1) =
          (Δ - a1 - a2) * v 0 1 + a1 * v 1 1 + a2 * v 2 1 := by
        linear_combination (v 1 1 - v 0 1) * hcancel a1 + (v 2 1 - v 0 1) * hcancel a2
      rw [h1]
      dsimp [Δ, a1, a2, det2]
      ring
  have hdet_self : ∀ u : Paper, det2 u u = 0 := fun u => by simp [det2]; ring
  have hm1_ne : m1 ≠ 0 := by
    intro h0
    have := hm1_eval (v 1)
    rw [h0, inner_zero_left] at this
    have h1 : det2 (v 1 - v 0) (v 2 - v 0) / Δ = 1 := div_self hΔ
    linarith
  have hm2_ne : m2 ≠ 0 := by
    intro h0
    have := hm2_eval (v 2)
    rw [h0, inner_zero_left] at this
    have h1 : det2 (v 1 - v 0) (v 2 - v 0) / Δ = 1 := div_self hΔ
    linarith
  have hm0_ne : m0 ≠ 0 := by
    intro h0
    have h1 : ⟪m1, v 1 - v 0⟫ = 1 := by rw [hm1_eval]; exact div_self hΔ
    have h2 : ⟪m2, v 1 - v 0⟫ = 0 := by rw [hm2_eval, hdet_self, zero_div]
    have h3 : ⟪m0, v 1 - v 0⟫ = 0 := by rw [h0, inner_zero_left]
    dsimp [m0] at h3
    rw [inner_neg_left, inner_add_left, h1, h2] at h3
    linarith
  -- Outward raw normals: -m1 (for t1 ≥ 0), -m2 (for t2 ≥ 0), -m0 (for t0 ≥ 0).
  let raw : Fin 3 → Paper := ![(-m0), (-m1), (-m2)]
  let rawc : Fin 3 → ℝ := ![1 + ⟪-m0, v 0⟫, ⟪-m1, v 0⟫, ⟪-m2, v 0⟫]
  have hraw_ne : ∀ i : Fin 3, raw i ≠ 0 := by
    intro i; fin_cases i <;> simp [raw, hm0_ne, hm1_ne, hm2_ne]
  let n : Fin 3 → Paper := fun i => ‖raw i‖⁻¹ • raw i
  let c : Fin 3 → ℝ := fun i => ‖raw i‖⁻¹ * rawc i
  refine ⟨n, c, fun i => ?_, fun x => ?_⟩
  · have hpos : 0 < ‖raw i‖ := norm_pos_iff.mpr (hraw_ne i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ (ne_of_gt hpos)]
  · have hiff_bary : (∀ i : Fin 3, ⟪n i, x⟫ ≤ c i) ↔
        0 ≤ 1 - ⟪m1, x - v 0⟫ - ⟪m2, x - v 0⟫ ∧ 0 ≤ ⟪m1, x - v 0⟫ ∧ 0 ≤ ⟪m2, x - v 0⟫ := by
      have hscale : ∀ i : Fin 3, ⟪n i, x⟫ ≤ c i ↔ ⟪raw i, x⟫ ≤ rawc i := fun i => by
        have hpos : 0 < ‖raw i‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hraw_ne i))
        dsimp [n, c]
        rw [inner_smul_left]
        simp only [conj_trivial]
        exact mul_le_mul_iff_right₀ hpos
      constructor
      · intro hall
        have h0 := (hscale 0).mp (hall 0)
        have h1 := (hscale 1).mp (hall 1)
        have h2 := (hscale 2).mp (hall 2)
        dsimp only [raw, rawc, m0] at h0 h1 h2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          inner_neg_left, neg_neg, inner_add_left] at h0 h1 h2
        rw [inner_sub_right, inner_sub_right]
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h2⟩ i
        rw [hscale i]
        rw [inner_sub_right] at h0 h1 h2
        rw [inner_sub_right] at h0
        fin_cases i
        · change ⟪-m0, x⟫ ≤ 1 + ⟪-m0, v 0⟫
          simp only [m0, neg_neg, inner_add_left]
          linarith
        · change ⟪-m1, x⟫ ≤ ⟪-m1, v 0⟫
          simp only [inner_neg_left]
          linarith
        · change ⟪-m2, x⟫ ≤ ⟪-m2, v 0⟫
          simp only [inner_neg_left]
          linarith
    rw [hiff_bary]
    constructor
    · intro hx
      have hconv : Convex ℝ {y : Paper | 0 ≤ 1 - ⟪m1, y - v 0⟫ - ⟪m2, y - v 0⟫ ∧
          0 ≤ ⟪m1, y - v 0⟫ ∧ 0 ≤ ⟪m2, y - v 0⟫} := by
        intro a ha b hb s t hs ht hst
        have hlin : ∀ m : Paper, ⟪m, (s • a + t • b) - v 0⟫ =
            s * ⟪m, a - v 0⟫ + t * ⟪m, b - v 0⟫ := fun m => by
          have : (s • a + t • b) - v 0 = s • (a - v 0) + t • (b - v 0) := by
            calc (s • a + t • b) - v 0 = (s • a + t • b) - (s + t) • v 0 := by rw [hst, one_smul]
              _ = s • (a - v 0) + t • (b - v 0) := by module
          rw [this, inner_add_right, inner_smul_right, inner_smul_right]
        refine ⟨?_, ?_, ?_⟩
        · rw [hlin m1, hlin m2]; nlinarith [ha.1, hb.1, hs, ht, hst]
        · rw [hlin m1]; nlinarith [ha.2.1, hb.2.1, hs, ht]
        · rw [hlin m2]; nlinarith [ha.2.2, hb.2.2, hs, ht]
      refine convexHull_min ?_ hconv hx
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simp
      · have h1 : ⟪m1, v 1 - v 0⟫ = 1 := by rw [hm1_eval]; exact div_self hΔ
        have h2 : ⟪m2, v 1 - v 0⟫ = 0 := by rw [hm2_eval, hdet_self, zero_div]
        simp [h1, h2]
      · have h1 : ⟪m1, v 2 - v 0⟫ = 0 := by rw [hm1_eval, hdet_self, zero_div]
        have h2 : ⟪m2, v 2 - v 0⟫ = 1 := by rw [hm2_eval]; exact div_self hΔ
        simp [h1, h2]
    · rintro ⟨ht0, ht1, ht2⟩
      let t0 := 1 - ⟪m1, x - v 0⟫ - ⟪m2, x - v 0⟫
      let t1 := ⟪m1, x - v 0⟫
      let t2 := ⟪m2, x - v 0⟫
      rw [← hreconst x]
      have h0 : v 0 ∈ triangle v := subset_convexHull ℝ _ ⟨0, rfl⟩
      have h1 : v 1 ∈ triangle v := subset_convexHull ℝ _ ⟨1, rfl⟩
      have h2 : v 2 ∈ triangle v := subset_convexHull ℝ _ ⟨2, rfl⟩
      by_cases h12 : t1 + t2 = 0
      · have ht10 : t1 = 0 := by linarith
        have ht20 : t2 = 0 := by linarith
        have ht01 : t0 = 1 := by dsimp [t0]; linarith
        change t0 • v 0 + t1 • v 1 + t2 • v 2 ∈ triangle v
        rw [ht01, ht10, ht20]; simpa using h0
      · have hpos : 0 < t1 + t2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w : Paper := (t1 / (t1 + t2)) • v 1 + (t2 / (t1 + t2)) • v 2
        have hw : w ∈ triangle v :=
          (convex_convexHull ℝ _) h1 h2 (div_nonneg ht1 (le_of_lt hpos))
            (div_nonneg ht2 (le_of_lt hpos)) (by field_simp [h12])
        have hcomb : t0 • v 0 + (t1 + t2) • w ∈ triangle v :=
          (convex_convexHull ℝ _) h0 hw ht0 (le_of_lt hpos) (by dsimp [t0]; ring)
        have heq : t0 • v 0 + (t1 + t2) • w = t0 • v 0 + t1 • v 1 + t2 • v 2 := by
          dsimp [w]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
        rwa [heq] at hcomb

private lemma isCompact_of_isCutDisk {D : Set Paper} {folded : Paper → Space}
    (hcut : IsCutDisk D folded) : IsCompact D := by
  obtain ⟨⟨eD⟩, _, _⟩ := hcut
  have hcb : IsCompact (Metric.closedBall (0 : Paper) 1) := isCompact_closedBall 0 1
  let _ : CompactSpace (Metric.closedBall (0 : Paper) 1) := isCompact_iff_compactSpace.mp hcb
  let _ : CompactSpace D := eD.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

private lemma subset_closure_interior_of_isCutDisk {D : Set Paper} {folded : Paper → Space}
    (hcut : IsCutDisk D folded) : D ⊆ closure (interior D) := by
  obtain ⟨_, _, cells, hD_eq, hcells⟩ := hcut
  intro x hx
  rw [hD_eq] at hx
  rcases mem_iUnion₂.mp hx with ⟨v, hv, hxv⟩
  have hsub : triangle v ⊆ D := by
    rw [hD_eq]; exact subset_biUnion_of_mem hv
  have hint_sub : interior (triangle v) ⊆ interior D := interior_mono hsub
  obtain ⟨q, hq⟩ := (hcells v hv).1
  have hx_cl : x ∈ closure (interior (triangle v)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖q - x‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : Paper := (1 - t) • x + t • q
    refine ⟨y, ?_, ?_⟩
    · have hconv : Convex ℝ (triangle v) := convex_convexHull ℝ _
      obtain ⟨δ, hδ, hqball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
      refine mem_interior.mpr ⟨Metric.ball y (t * δ), fun z hz => ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
      let q' : Paper := q + t⁻¹ • (z - y)
      have hq'ball : q' ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, dist_eq_norm, show q' - q = t⁻¹ • (z - y) by dsimp [q']; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
        have hzy : ‖z - y‖ < t * δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc t⁻¹ * ‖z - y‖ < t⁻¹ * (t * δ) := mul_lt_mul_of_pos_left hzy (inv_pos.mpr ht0)
          _ = δ := by field_simp [ne_of_gt ht0]
      have hz_eq : z = (1 - t) • x + t • q' := by
        dsimp [q', y]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
        abel
      rw [hz_eq]
      exact hconv hxv (interior_subset (hqball hq'ball)) (by linarith) (le_of_lt ht0) (by ring)
    · rw [dist_eq_norm, show x - y = -(t • (q - x)) by dsimp [y]; module,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have htle : t ≤ ε / (2 * (‖q - x‖ + 1)) := min_le_right _ _
      have hpos : 0 < ‖q - x‖ + 1 := by positivity
      calc t * ‖q - x‖ ≤ (ε / (2 * (‖q - x‖ + 1))) * ‖q - x‖ :=
            mul_le_mul_of_nonneg_right htle (norm_nonneg _)
        _ < (ε / (2 * (‖q - x‖ + 1))) * (‖q - x‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
  exact closure_mono hint_sub hx_cl

private lemma subset_closure_sdiff_finite_of_open {O F : Set Paper}
    (hO : IsOpen O) (hF : F.Finite) : O ⊆ closure (O \ F) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let r : ℝ := min ε δ
  have hr : 0 < r := lt_min hε hδ
  have hinf : (Metric.ball x r).Infinite := by
    let ray : ℝ → Paper := fun t => x + !₂[t, 0]
    have hinj : Function.Injective ray := by
      intro t₁ t₂ h
      have := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) h) 0
      simp only [ray, PiLp.add_apply, Matrix.cons_val_zero] at this
      linarith
    refine ((Set.Ioo_infinite hr).image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, show ray t - x = !₂[t, 0] by dsimp [ray]; abel]
    have hsq : ‖(!₂[t, 0] : Paper)‖ ^ 2 = t ^ 2 := by rw [paper_norm_sq]; simp
    nlinarith [norm_nonneg (!₂[t, 0] : Paper), ht.1, ht.2]
  obtain ⟨y, hyb, hynF⟩ := (hinf.sdiff hF).nonempty
  have hyO : y ∈ O := hball (Metric.ball_subset_ball (min_le_right _ _) hyb)
  have hydist : dist x y < ε := by
    rw [dist_comm]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hyb) (min_le_left _ _)
  exact ⟨y, ⟨hyO, hynF⟩, hydist⟩

private lemma isConnected_interior_sdiff_finite_of_isCutDisk {D : Set Paper}
    {folded : Paper → Space} (hcut : IsCutDisk D folded)
    {S : Set Paper} (hS : S.Finite) :
    IsConnected (interior D \ S) := by
  have hD_cl_int : D ⊆ closure (interior D) := subset_closure_interior_of_isCutDisk hcut
  obtain ⟨⟨eD⟩, _, cells, hD_eq, hcells⟩ := hcut
  have hD_ne : D.Nonempty := ⟨eD.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩, (eD.symm _).2⟩
  have hΩ_dense : D ⊆ closure (interior D \ S) := by
    intro x hx
    have hxcl := hD_cl_int hx
    have hsub : closure (interior D) ⊆ closure (interior D \ S) :=
      closure_minimal (subset_closure_sdiff_finite_of_open isOpen_interior hS) isClosed_closure
    exact hsub hxcl
  have hΩ_ne : (interior D \ S).Nonempty := by
    obtain ⟨x, hx⟩ := hD_ne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have := hΩ_dense hx
    rw [hempty, closure_empty] at this
    exact this
  refine ⟨hΩ_ne, ?_⟩
  -- For each cell v ∈ cells, choose its 3 unit edge normals and thresholds.
  have htri_hs : ∀ v : Fin 3 → Paper, v ∈ cells →
      ∃ (n : Fin 3 → Paper) (c : Fin 3 → ℝ),
        (∀ i, ‖n i‖ = 1) ∧ ∀ x : Paper, x ∈ triangle v ↔ ∀ i : Fin 3, ⟪n i, x⟫ ≤ c i :=
    fun v hv => triangle_halfspaces (hcells v hv).1
  let nCell : (v : Fin 3 → Paper) → Paper × ℝ → Prop := fun v e =>
    ∃ hv : v ∈ cells, ∃ i : Fin 3,
      e = ((Classical.choose (htri_hs v hv)) i, (Classical.choose (Classical.choose_spec (htri_hs v hv))) i)
  let edgeList (v : Fin 3 → Paper) : Finset (Paper × ℝ) :=
    if hv : v ∈ cells then
      Finset.univ.image fun i : Fin 3 =>
        ((Classical.choose (htri_hs v hv)) i,
          (Classical.choose (Classical.choose_spec (htri_hs v hv))) i)
    else ∅
  let allEdges : Finset (Paper × ℝ) := cells.biUnion edgeList
  let Vcross : Set Paper :=
    ⋃ e₁ ∈ allEdges, ⋃ e₂ ∈ allEdges,
      if det2 e₁.1 e₂.1 ≠ 0 then {x : Paper | ⟪e₁.1, x⟫ = e₁.2 ∧ ⟪e₂.1, x⟫ = e₂.2} else ∅
  have hVcross_fin : Vcross.Finite := by
    refine (Finset.finite_toSet allEdges).biUnion fun e₁ _ =>
      (Finset.finite_toSet allEdges).biUnion fun e₂ _ => ?_
    split_ifs with hdet
    · refine Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ => ?_
      have hd1 : e₁.1 0 * (x₁ 0 - x₂ 0) + e₁.1 1 * (x₁ 1 - x₂ 1) = 0 := by
        have h1 : ⟪e₁.1, x₁ - x₂⟫ = 0 := by rw [inner_sub_right, hx₁.1, hx₂.1, sub_self]
        simpa [paper_inner_eq] using h1
      have hd2 : e₂.1 0 * (x₁ 0 - x₂ 0) + e₂.1 1 * (x₁ 1 - x₂ 1) = 0 := by
        have h2 : ⟪e₂.1, x₁ - x₂⟫ = 0 := by rw [inner_sub_right, hx₁.2, hx₂.2, sub_self]
        simpa [paper_inner_eq] using h2
      have h0 : det2 e₁.1 e₂.1 * (x₁ 0 - x₂ 0) = 0 := by
        dsimp [det2]; linear_combination e₂.1 1 * hd1 - e₁.1 1 * hd2
      have h1 : det2 e₁.1 e₂.1 * (x₁ 1 - x₂ 1) = 0 := by
        dsimp [det2]; linear_combination -e₂.1 0 * hd1 + e₁.1 0 * hd2
      ext i
      fin_cases i
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet)
    · exact Set.finite_empty
  -- Prove Ω = interior D \ S is preconnected by contradiction via D \ K ≃ₜ closedBall \ eD '' K.
  intro U V hU hV hcov hUne hVne
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hUV_disj : ∀ x ∈ interior D \ S, ¬ (x ∈ U ∧ x ∈ V) := by
    intro x hx hboth
    have : x ∈ (interior D \ S) ∩ (U ∩ V) := ⟨hx, hboth⟩
    rw [hdisj] at this
    exact this
  let U' : Set Paper := (interior D \ S) ∩ U
  let V' : Set Paper := (interior D \ S) ∩ V
  have hU'_open : IsOpen U' := (isOpen_interior.sdiff hS.isClosed).inter hU
  have hV'_open : IsOpen V' := (isOpen_interior.sdiff hS.isClosed).inter hV
  have hD_cov : D ⊆ closure U' ∪ closure V' := by
    have h1 : interior D \ S ⊆ U' ∪ V' := fun x hx => by
      rcases hcov hx with hxU | hxV
      · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr ⟨hx, hxV⟩
    calc D ⊆ closure (interior D \ S) := hΩ_dense
      _ ⊆ closure (U' ∪ V') := closure_mono h1
      _ = closure U' ∪ closure V' := closure_union
  let K : Set Paper := D ∩ (closure U' ∩ closure V')
  -- Show K ⊆ S ∪ Vcross, hence K is finite!
  have hK_sub : K ⊆ S ∪ Vcross := by
    intro x ⟨hxD, hxUcl, hxVcl⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hxnotS, hxnotV⟩ := hnot
    -- First, x cannot be in interior D, since then x ∈ U' or x ∈ V', contradicting closure membership.
    have hxnotInt : x ∉ interior D := by
      intro hxInt
      have hxΩ : x ∈ interior D \ S := ⟨hxInt, hxnotS⟩
      rcases hcov hxΩ with hxU | hxV
      · have hU'nhds : U' ∈ 𝓝 x := hU'_open.mem_nhds ⟨hxΩ, hxU⟩
        obtain ⟨y, hyU', hyV'⟩ := mem_closure_iff_nhds.mp hxVcl U' hU'nhds
        exact hUV_disj y hyU'.1 ⟨hyU'.2, hyV'.2⟩
      · have hV'nhds : V' ∈ 𝓝 x := hV'_open.mem_nhds ⟨hxΩ, hxV⟩
        obtain ⟨y, hyV', hyU'⟩ := mem_closure_iff_nhds.mp hxUcl V' hV'nhds
        exact hUV_disj y hyU'.1 ⟨hyU'.2, hyV'.2⟩
    -- Pick a triangle v₀ ∈ cells containing x; since x ∉ interior D, some edge (n₀, c₀) is active at x.
    have hxD' := hxD
    rw [hD_eq] at hxD'
    obtain ⟨v₀, hv₀, hxv₀⟩ := mem_iUnion₂.mp hxD'
    let nFun (v : Fin 3 → Paper) (hv : v ∈ cells) : Fin 3 → Paper := Classical.choose (htri_hs v hv)
    let cFun (v : Fin 3 → Paper) (hv : v ∈ cells) : Fin 3 → ℝ :=
      Classical.choose (Classical.choose_spec (htri_hs v hv))
    have hn_norm : ∀ v (hv : v ∈ cells) (i : Fin 3), ‖nFun v hv i‖ = 1 :=
      fun v hv => (Classical.choose_spec (Classical.choose_spec (htri_hs v hv))).1
    have htri_iff : ∀ v (hv : v ∈ cells) (y : Paper),
        y ∈ triangle v ↔ ∀ i : Fin 3, ⟪nFun v hv i, y⟫ ≤ cFun v hv i :=
      fun v hv => (Classical.choose_spec (Classical.choose_spec (htri_hs v hv))).2
    have hex_act0 : ∃ i₀ : Fin 3, ⟪nFun v₀ hv₀ i₀, x⟫ = cFun v₀ hv₀ i₀ := by
      by_contra hall
      push Not at hall
      have hstrict : ∀ i : Fin 3, ⟪nFun v₀ hv₀ i, x⟫ < cFun v₀ hv₀ i := fun i =>
        lt_of_le_of_ne ((htri_iff v₀ hv₀ x).mp hxv₀ i) (hall i)
      obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3))
        (fun i => cFun v₀ hv₀ i - ⟪nFun v₀ hv₀ i, x⟫) Finset.univ_nonempty
      have hpos : 0 < cFun v₀ hv₀ i_min - ⟪nFun v₀ hv₀ i_min, x⟫ := by linarith [hstrict i_min]
      apply hxnotInt
      refine mem_interior.mpr ⟨Metric.ball x ((cFun v₀ hv₀ i_min - ⟪nFun v₀ hv₀ i_min, x⟫) / 2),
        fun y hy => ?_, Metric.isOpen_ball, Metric.mem_ball_self (by linarith)⟩
      rw [hD_eq]
      refine mem_iUnion₂.mpr ⟨v₀, hv₀, (htri_iff v₀ hv₀ y).mpr fun i => ?_⟩
      have h1 : ⟪nFun v₀ hv₀ i, y - x⟫ ≤ ‖y - x‖ := by
        calc ⟪nFun v₀ hv₀ i, y - x⟫ ≤ |⟪nFun v₀ hv₀ i, y - x⟫| := le_abs_self _
          _ ≤ ‖nFun v₀ hv₀ i‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
          _ = ‖y - x‖ := by rw [hn_norm v₀ hv₀ i, one_mul]
      have hd : ‖y - x‖ < (cFun v₀ hv₀ i_min - ⟪nFun v₀ hv₀ i_min, x⟫) / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      rw [inner_sub_right] at h1
      linarith [hi_min i (Finset.mem_univ i)]
    obtain ⟨i₀, hi₀⟩ := hex_act0
    let n₀ : Paper := nFun v₀ hv₀ i₀
    let c₀ : ℝ := cFun v₀ hv₀ i₀
    have hn₀1 : ‖n₀‖ = 1 := hn_norm v₀ hv₀ i₀
    have he0_mem : (n₀, c₀) ∈ allEdges := Finset.mem_biUnion.mpr ⟨v₀, hv₀, by
      dsimp [edgeList]; rw [dif_pos hv₀]; exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
    -- For every triangle v ∈ cells, find δ_v > 0 so ball x δ_v ∩ triangle v is ∅, H⁺, or H⁻!
    have hcell_local : ∀ v (hv : v ∈ cells), ∃ δ > 0,
        (∀ y ∈ Metric.ball x δ, y ∉ triangle v) ∨
        (∀ y ∈ Metric.ball x δ, y ∈ triangle v ↔ ⟪n₀, y⟫ ≤ c₀) ∨
        (∀ y ∈ Metric.ball x δ, y ∈ triangle v ↔ c₀ ≤ ⟪n₀, y⟫) := by
      intro v hv
      by_cases hxv : x ∈ triangle v
      · -- Check each edge i of v: if active at x, its normal must be ± n₀ (since x ∉ Vcross).
        have hcollin : ∀ i : Fin 3, ⟪nFun v hv i, x⟫ = cFun v hv i →
            nFun v hv i = n₀ ∨ nFun v hv i = -n₀ := by
          intro i hi
          have he_mem : (nFun v hv i, cFun v hv i) ∈ allEdges :=
            Finset.mem_biUnion.mpr ⟨v, hv, by
              dsimp [edgeList]; rw [dif_pos hv]
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          have hdet0 : det2 n₀ (nFun v hv i) = 0 := by
            by_contra hdet
            apply hxnotV
            refine mem_iUnion₂.mpr ⟨(n₀, c₀), he0_mem, mem_iUnion₂.mpr ⟨(nFun v hv i, cFun v hv i),
              he_mem, ?_⟩⟩
            rw [if_pos hdet]
            exact ⟨hi₀, hi⟩
          have hn1 : ‖nFun v hv i‖ = 1 := hn_norm v hv i
          have hsq : ⟪n₀, nFun v hv i⟫ ^ 2 = 1 := by
            have hid : (n₀ 0 * nFun v hv i 0 + n₀ 1 * nFun v hv i 1) ^ 2 +
                (n₀ 0 * nFun v hv i 1 - n₀ 1 * nFun v hv i 0) ^ 2 =
                (n₀ 0 ^ 2 + n₀ 1 ^ 2) * (nFun v hv i 0 ^ 2 + nFun v hv i 1 ^ 2) := by ring
            have h1sq : n₀ 0 ^ 2 + n₀ 1 ^ 2 = 1 := by have := paper_norm_sq n₀; rw [hn₀1] at this; linarith
            have h2sq : nFun v hv i 0 ^ 2 + nFun v hv i 1 ^ 2 = 1 := by
              have := paper_norm_sq (nFun v hv i); rw [hn1] at this; linarith
            rw [paper_inner_eq]
            dsimp [det2] at hdet0
            rw [h1sq, h2sq, hdet0] at hid
            linarith
          have hfac : (⟪n₀, nFun v hv i⟫ - 1) * (⟪n₀, nFun v hv i⟫ + 1) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with hp | hm
          · left
            have hd : ‖nFun v hv i - n₀‖ ^ 2 = 0 := by
              rw [norm_sub_sq_real, hn1, hn₀1, real_inner_comm]; linarith
            exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
          · right
            have hd : ‖nFun v hv i + n₀‖ ^ 2 = 0 := by
              rw [norm_add_sq_real, hn1, hn₀1, real_inner_comm]; linarith
            exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
        -- Active edges at x exist (otherwise x ∈ interior (triangle v) ⊆ interior D).
        have hex_act : ∃ i : Fin 3, ⟪nFun v hv i, x⟫ = cFun v hv i := by
          by_contra hall
          push Not at hall
          have hstrict : ∀ i : Fin 3, ⟪nFun v hv i, x⟫ < cFun v hv i := fun i =>
            lt_of_le_of_ne ((htri_iff v hv x).mp hxv i) (hall i)
          obtain ⟨i_m, _, hi_m⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3))
            (fun i => cFun v hv i - ⟪nFun v hv i, x⟫) Finset.univ_nonempty
          have hpos : 0 < cFun v hv i_m - ⟪nFun v hv i_m, x⟫ := by linarith [hstrict i_m]
          apply hxnotInt
          refine mem_interior.mpr ⟨Metric.ball x ((cFun v hv i_m - ⟪nFun v hv i_m, x⟫) / 2),
            fun y hy => ?_, Metric.isOpen_ball, Metric.mem_ball_self (by linarith)⟩
          rw [hD_eq]
          refine mem_iUnion₂.mpr ⟨v, hv, (htri_iff v hv y).mpr fun i => ?_⟩
          have h1 : ⟪nFun v hv i, y - x⟫ ≤ ‖y - x‖ := by
            calc ⟪nFun v hv i, y - x⟫ ≤ |⟪nFun v hv i, y - x⟫| := le_abs_self _
              _ ≤ ‖nFun v hv i‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
              _ = ‖y - x‖ := by rw [hn_norm v hv i, one_mul]
          have hd : ‖y - x‖ < (cFun v hv i_m - ⟪nFun v hv i_m, x⟫) / 2 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hy
          rw [inner_sub_right] at h1
          linarith [hi_m i (Finset.mem_univ i)]
        obtain ⟨ia, hia⟩ := hex_act
        -- Inactive edges at x stay strictly satisfied on a small ball around x.
        let inact : Finset (Fin 3) := Finset.univ.filter fun i => ⟪nFun v hv i, x⟫ < cFun v hv i
        have hex_δ : ∃ δ > 0, ∀ i ∈ inact, ∀ y ∈ Metric.ball x δ, ⟪nFun v hv i, y⟫ ≤ cFun v hv i := by
          by_cases hin : inact.Nonempty
          · obtain ⟨im, him, hmin⟩ := Finset.exists_min_image inact
              (fun i => cFun v hv i - ⟪nFun v hv i, x⟫) hin
            have hpos : 0 < cFun v hv im - ⟪nFun v hv im, x⟫ := by
              linarith [(Finset.mem_filter.mp him).2]
            refine ⟨(cFun v hv im - ⟪nFun v hv im, x⟫) / 2, by linarith, fun i hi y hy => ?_⟩
            have h1 : ⟪nFun v hv i, y - x⟫ ≤ ‖y - x‖ := by
              calc ⟪nFun v hv i, y - x⟫ ≤ |⟪nFun v hv i, y - x⟫| := le_abs_self _
                _ ≤ ‖nFun v hv i‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
                _ = ‖y - x‖ := by rw [hn_norm v hv i, one_mul]
            have hd : ‖y - x‖ < (cFun v hv im - ⟪nFun v hv im, x⟫) / 2 := by
              simpa [Metric.mem_ball, dist_eq_norm] using hy
            rw [inner_sub_right] at h1
            linarith [hmin i hi]
          · rw [Finset.not_nonempty_iff_eq_empty] at hin
            exact ⟨1, zero_lt_one, fun i hi => by simp [hin] at hi⟩
        obtain ⟨δ, hδ, hδ_inact⟩ := hex_δ
        -- Cannot have BOTH +n₀ and -n₀ active on the same triangle v (since interior (triangle v) is nonempty).
        have hsame_sign : ∀ i : Fin 3, ⟪nFun v hv i, x⟫ = cFun v hv i →
            nFun v hv i = nFun v hv ia := by
          intro i hi
          rcases hcollin i hi with h1 | h1 <;> rcases hcollin ia hia with h2 | h2
          · rw [h1, h2]
          · exfalso
            obtain ⟨q, hq⟩ := (hcells v hv).1
            obtain ⟨r, hr, hqball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
            have hle1 : ⟪n₀, q + (r / 2) • n₀⟫ ≤ c₀ := by
              have hq1 := (htri_iff v hv (q + (r / 2) • n₀)).mp (interior_subset (hqball (by
                rw [Metric.mem_ball, dist_eq_norm, show q + (r / 2) • n₀ - q = (r / 2) • n₀ by abel,
                  norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn₀1]; linarith))) i
              rw [h1] at hq1 hi
              linarith [hi₀]
            have hle2 : ⟪-n₀, q - (r / 2) • n₀⟫ ≤ -c₀ := by
              have hq2 := (htri_iff v hv (q - (r / 2) • n₀)).mp (interior_subset (hqball (by
                rw [Metric.mem_ball, dist_eq_norm, show q - (r / 2) • n₀ - q = -((r / 2) • n₀) by abel,
                  norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn₀1]; linarith))) ia
              rw [h2] at hq2 hia
              rw [inner_neg_left] at hia
              linarith [hi₀]
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀1] at hle1
            rw [inner_neg_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀1] at hle2
            linarith
          · exfalso
            obtain ⟨q, hq⟩ := (hcells v hv).1
            obtain ⟨r, hr, hqball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
            have hle1 : ⟪n₀, q + (r / 2) • n₀⟫ ≤ c₀ := by
              have hq1 := (htri_iff v hv (q + (r / 2) • n₀)).mp (interior_subset (hqball (by
                rw [Metric.mem_ball, dist_eq_norm, show q + (r / 2) • n₀ - q = (r / 2) • n₀ by abel,
                  norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn₀1]; linarith))) ia
              rw [h2] at hq1 hia
              linarith [hi₀]
            have hle2 : ⟪-n₀, q - (r / 2) • n₀⟫ ≤ -c₀ := by
              have hq2 := (htri_iff v hv (q - (r / 2) • n₀)).mp (interior_subset (hqball (by
                rw [Metric.mem_ball, dist_eq_norm, show q - (r / 2) • n₀ - q = -((r / 2) • n₀) by abel,
                  norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn₀1]; linarith))) i
              rw [h1] at hq2 hi
              rw [inner_neg_left] at hi
              linarith [hi₀]
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀1] at hle1
            rw [inner_neg_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀1] at hle2
            linarith
          · rw [h1, h2]
        refine ⟨δ, hδ, ?_⟩
        rcases hcollin ia hia with hpos | hneg
        · right; left; intro y hy
          rw [htri_iff v hv y]
          constructor
          · intro hall
            have := hall ia
            rw [hpos] at this hia
            linarith [hi₀]
          · intro hle i
            by_cases hact : ⟪nFun v hv i, x⟫ = cFun v hv i
            · have heq := (hsame_sign i hact).trans hpos
              rw [heq] at hact ⊢
              linarith [hi₀]
            · exact hδ_inact i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne ((htri_iff v hv x).mp hxv i) hact⟩) y hy
        · right; right; intro y hy
          rw [htri_iff v hv y]
          constructor
          · intro hall
            have := hall ia
            rw [hneg, inner_neg_left] at this hia
            linarith [hi₀]
          · intro hle i
            by_cases hact : ⟪nFun v hv i, x⟫ = cFun v hv i
            · have heq := (hsame_sign i hact).trans hneg
              rw [heq, inner_neg_left] at hact ⊢
              linarith [hi₀]
            · exact hδ_inact i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_ne ((htri_iff v hv x).mp hxv i) hact⟩) y hy
      · -- x ∉ triangle v; since triangle v is closed, a small ball avoids it.
        have hcl : IsClosed (triangle v) :=
          ((Set.finite_range v).isCompact_convexHull ℝ).isClosed
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hxv
        exact ⟨δ, hδ, Or.inl fun y hy => hball hy⟩
    -- Take a common radius δ > 0 across all v ∈ cells and avoiding S.
    have hex_S_δ : ∃ δS > 0, Disjoint (Metric.ball x δS) S := by
      obtain ⟨δS, hδS, hball⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl x hxnotS
      exact ⟨δS, hδS, Set.disjoint_left.mpr fun y hy => hball hy⟩
    obtain ⟨δS, hδS, hSdisj⟩ := hex_S_δ
    have hex_all_δ : ∃ δ > 0, Disjoint (Metric.ball x δ) S ∧
        ∀ v (hv : v ∈ cells),
          (∀ y ∈ Metric.ball x δ, y ∉ triangle v) ∨
          (∀ y ∈ Metric.ball x δ, y ∈ triangle v ↔ ⟪n₀, y⟫ ≤ c₀) ∨
          (∀ y ∈ Metric.ball x δ, y ∈ triangle v ↔ c₀ ≤ ⟪n₀, y⟫) := by
      let δFun (v : Fin 3 → Paper) : ℝ :=
        if hv : v ∈ cells then Classical.choose (hcell_local v hv) else δS
      have hδFun_pos : ∀ v ∈ cells, 0 < δFun v := fun v hv => by
        dsimp [δFun]; rw [dif_pos hv]; exact (Classical.choose_spec (hcell_local v hv)).1
      have hcells_ne : cells.Nonempty := ⟨v₀, hv₀⟩
      obtain ⟨vm, hvm, hmin⟩ := Finset.exists_min_image cells δFun hcells_ne
      let δ : ℝ := min δS (δFun vm)
      refine ⟨δ, lt_min hδS (hδFun_pos vm hvm),
        hSdisj.mono_left (Metric.ball_subset_ball (min_le_left _ _)), fun v hv => ?_⟩
      have hle : δ ≤ Classical.choose (hcell_local v hv) := by
        have h1 : δ ≤ δFun vm := min_le_right _ _
        have h2 : δFun vm ≤ δFun v := hmin v hv
        dsimp [δFun] at h2; rw [dif_pos hv] at h2
        linarith
      rcases (Classical.choose_spec (hcell_local v hv)).2 with h1 | h2 | h3
      · exact Or.inl fun y hy => h1 y (Metric.ball_subset_ball hle hy)
      · exact Or.inr (Or.inl fun y hy => h2 y (Metric.ball_subset_ball hle hy))
      · exact Or.inr (Or.inr fun y hy => h3 y (Metric.ball_subset_ball hle hy))
    obtain ⟨δ, hδ, hSdisj', hcells_loc⟩ := hex_all_δ
    -- Now on ball x δ, D cannot contain BOTH H⁺ and H⁻ (otherwise x ∈ interior D).
    have hnot_both : ¬ ((∃ v₁ ∈ cells, ∀ y ∈ Metric.ball x δ, y ∈ triangle v₁ ↔ ⟪n₀, y⟫ ≤ c₀) ∧
        (∃ v₂ ∈ cells, ∀ y ∈ Metric.ball x δ, y ∈ triangle v₂ ↔ c₀ ≤ ⟪n₀, y⟫)) := by
      rintro ⟨⟨v₁, hv₁, h1⟩, ⟨v₂, hv₂, h2⟩⟩
      apply hxnotInt
      refine mem_interior.mpr ⟨Metric.ball x δ, fun y hy => ?_,
        Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
      rw [hD_eq]
      rcases le_total ⟪n₀, y⟫ c₀ with hle | hge
      · exact mem_iUnion₂.mpr ⟨v₁, hv₁, (h1 y hy).mpr hle⟩
      · exact mem_iUnion₂.mpr ⟨v₂, hv₂, (h2 y hy).mpr hge⟩
    -- Therefore interior D ∩ ball x δ is a single convex open half-ball (hence connected!).
    have hex_halfball : ∃ H : Set Paper, IsPreconnected H ∧ H = interior D ∩ Metric.ball x δ := by
      by_cases hex1 : ∃ v₁ ∈ cells, ∀ y ∈ Metric.ball x δ, y ∈ triangle v₁ ↔ ⟪n₀, y⟫ ≤ c₀
      · have hno2 : ¬ ∃ v₂ ∈ cells, ∀ y ∈ Metric.ball x δ, y ∈ triangle v₂ ↔ c₀ ≤ ⟪n₀, y⟫ :=
          fun h2 => hnot_both ⟨hex1, h2⟩
        obtain ⟨v₁, hv₁, h1⟩ := hex1
        refine ⟨{y ∈ Metric.ball x δ | ⟪n₀, y⟫ < c₀}, ?_, ?_⟩
        · refine Convex.isPreconnected ?_
          intro a ha b hb s t hs ht hst
          refine ⟨(convex_ball x δ) ha.1 hb.1 hs ht hst, ?_⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          by_cases hs0 : s = 0
          · have ht1 : t = 1 := by linarith
            rw [hs0, ht1]; linarith [hb.2]
          · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            have hlt1 : s * ⟪n₀, a⟫ < s * c₀ := mul_lt_mul_of_pos_left ha.2 hspos
            have hle2 : t * ⟪n₀, b⟫ ≤ t * c₀ := mul_le_mul_of_nonneg_left (le_of_lt hb.2) ht
            have hst_c : s * c₀ + t * c₀ = c₀ := by linear_combination c₀ * hst
            linarith
        · ext y
          constructor
          · rintro ⟨hyb, hylt⟩
            refine ⟨mem_interior.mpr ⟨{w ∈ Metric.ball x δ | ⟪n₀, w⟫ < c₀}, fun w hw => ?_,
              Metric.isOpen_ball.inter
                (isOpen_lt (f := fun w : Paper => ⟪n₀, w⟫) (g := fun _ => c₀)
                  (continuous_const.inner continuous_id) continuous_const),
              ⟨hyb, hylt⟩⟩, hyb⟩
            rw [hD_eq]
            exact mem_iUnion₂.mpr ⟨v₁, hv₁, (h1 w hw.1).mpr (le_of_lt hw.2)⟩
          · rintro ⟨hyInt, hyb⟩
            refine ⟨hyb, ?_⟩
            have hD_le : ∀ w ∈ Metric.ball x δ, w ∈ D → ⟪n₀, w⟫ ≤ c₀ := by
              intro w hw hwD
              rw [hD_eq] at hwD
              rcases mem_iUnion₂.mp hwD with ⟨v, hv, hwv⟩
              rcases hcells_loc v hv with ha | hb | hc
              · exact absurd hwv (ha w hw)
              · exact (hb w hw).mp hwv
              · exact absurd ⟨v, hv, hc⟩ hno2
            obtain ⟨r, hr, hball_y⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter Metric.isOpen_ball) y ⟨hyInt, hyb⟩
            have hw_mem : y + (r / 2) • n₀ ∈ interior D ∩ Metric.ball x δ :=
              hball_y (by
                rw [Metric.mem_ball, dist_eq_norm, show y + (r / 2) • n₀ - y = (r / 2) • n₀ by abel,
                  norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn₀1]; linarith)
            have hle := hD_le _ hw_mem.2 (interior_subset hw_mem.1)
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀1] at hle
            linarith
      · -- Otherwise, since v₀ ∈ cells has x ∈ triangle v₀, v₀ must be case 3 (c₀ ≤ ⟪n₀, y⟫).
        have hex2 : ∃ v₂ ∈ cells, ∀ y ∈ Metric.ball x δ, y ∈ triangle v₂ ↔ c₀ ≤ ⟪n₀, y⟫ := by
          rcases hcells_loc v₀ hv₀ with ha | hb | hc
          · exact absurd hxv₀ (ha x (Metric.mem_ball_self hδ))
          · exact absurd ⟨v₀, hv₀, hb⟩ hex1
          · exact ⟨v₀, hv₀, hc⟩
        obtain ⟨v₂, hv₂, h2⟩ := hex2
        refine ⟨{y ∈ Metric.ball x δ | c₀ < ⟪n₀, y⟫}, ?_, ?_⟩
        · refine Convex.isPreconnected ?_
          intro a ha b hb s t hs ht hst
          refine ⟨(convex_ball x δ) ha.1 hb.1 hs ht hst, ?_⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          by_cases hs0 : s = 0
          · have ht1 : t = 1 := by linarith
            rw [hs0, ht1]; linarith [hb.2]
          · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            have hlt1 : s * c₀ < s * ⟪n₀, a⟫ := mul_lt_mul_of_pos_left ha.2 hspos
            have hle2 : t * c₀ ≤ t * ⟪n₀, b⟫ := mul_le_mul_of_nonneg_left (le_of_lt hb.2) ht
            have hst_c : s * c₀ + t * c₀ = c₀ := by linear_combination c₀ * hst
            linarith
        · ext y
          constructor
          · rintro ⟨hyb, hygt⟩
            refine ⟨mem_interior.mpr ⟨{w ∈ Metric.ball x δ | c₀ < ⟪n₀, w⟫}, fun w hw => ?_,
              Metric.isOpen_ball.inter
                (isOpen_lt (f := fun _ : Paper => c₀) (g := fun w => ⟪n₀, w⟫)
                  continuous_const (continuous_const.inner continuous_id)),
              ⟨hyb, hygt⟩⟩, hyb⟩
            rw [hD_eq]
            exact mem_iUnion₂.mpr ⟨v₂, hv₂, (h2 w hw.1).mpr (le_of_lt hw.2)⟩
          · rintro ⟨hyInt, hyb⟩
            refine ⟨hyb, ?_⟩
            have hD_ge : ∀ w ∈ Metric.ball x δ, w ∈ D → c₀ ≤ ⟪n₀, w⟫ := by
              intro w hw hwD
              rw [hD_eq] at hwD
              rcases mem_iUnion₂.mp hwD with ⟨v, hv, hwv⟩
              rcases hcells_loc v hv with ha | hb | hc
              · exact absurd hwv (ha w hw)
              · exact absurd ⟨v, hv, hb⟩ hex1
              · exact (hc w hw).mp hwv
            obtain ⟨r, hr, hball_y⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter Metric.isOpen_ball) y ⟨hyInt, hyb⟩
            have hw_mem : y - (r / 2) • n₀ ∈ interior D ∩ Metric.ball x δ :=
              hball_y (by
                rw [Metric.mem_ball, dist_eq_norm, show y - (r / 2) • n₀ - y = -((r / 2) • n₀) by abel,
                  norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn₀1]; linarith)
            have hge := hD_ge _ hw_mem.2 (interior_subset hw_mem.1)
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₀1] at hge
            linarith
    obtain ⟨H, hHconn, hHeq⟩ := hex_halfball
    have hH_sub_Ω : H ⊆ interior D \ S := by
      intro y hy
      rw [hHeq] at hy
      exact ⟨hy.1, Set.disjoint_left.mp hSdisj' hy.2⟩
    obtain ⟨yu, hyu_b, hyu_U'⟩ := mem_closure_iff_nhds.mp hxUcl (Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
    obtain ⟨yv, hyv_b, hyv_V'⟩ := mem_closure_iff_nhds.mp hxVcl (Metric.ball x δ) (Metric.ball_mem_nhds x hδ)
    have hyu_H : yu ∈ H := by rw [hHeq]; exact ⟨hyu_U'.1.1, hyu_b⟩
    have hyv_H : yv ∈ H := by rw [hHeq]; exact ⟨hyv_V'.1.1, hyv_b⟩
    obtain ⟨w, hwH, hwU, hwV⟩ := hHconn U V hU hV (hH_sub_Ω.trans hcov) ⟨yu, hyu_H, hyu_U'.2⟩
      ⟨yv, hyv_H, hyv_V'.2⟩
    exact hUV_disj w (hH_sub_Ω hwH) ⟨hwU, hwV⟩
  -- K is finite; transport D \ K via eD : D ≃ₜ closedBall 0 1 to get a contradiction!
  have hK_fin : K.Finite := (hS.union hVcross_fin).subset hK_sub
  let Fcb : Set Paper := (Subtype.val ∘ eD) '' ((Subtype.val : D → Paper) ⁻¹' K)
  have hFcb_fin : Fcb.Finite := (hK_fin.preimage Subtype.val_injective.injOn).image _
  have hcb_conn : IsPreconnected (Metric.closedBall (0 : Paper) 1 \ Fcb) :=
    (isConnected_closedBall_sdiff_finite hFcb_fin).2
  -- Transport open sets (closure V')ᶜ and (closure U')ᶜ to closedBall 0 1 via eD!
  have hopen_pull : ∀ O : Set Paper, IsOpen O →
      ∃ W : Set Paper, IsOpen W ∧
        ∀ p : Metric.closedBall (0 : Paper) 1, p.1 ∈ W ↔ (eD.symm p).1 ∈ O := by
    intro O hO
    have h1 : IsOpen ((fun p : Metric.closedBall (0 : Paper) 1 => (eD.symm p).1) ⁻¹' O) :=
      hO.preimage (continuous_subtype_val.comp eD.symm.continuous)
    rw [isOpen_induced_iff] at h1
    rcases h1 with ⟨W, hW, hWeq⟩
    refine ⟨W, hW, fun p => ?_⟩
    have : p ∈ (Subtype.val : Metric.closedBall (0 : Paper) 1 → Paper) ⁻¹' W ↔
        p ∈ (fun p : Metric.closedBall (0 : Paper) 1 => (eD.symm p).1) ⁻¹' O := by
      rw [hWeq]
    exact this
  obtain ⟨W₁, hW₁, hW₁_iff⟩ := hopen_pull (closure V')ᶜ isClosed_closure.isOpen_compl
  obtain ⟨W₂, hW₂, hW₂_iff⟩ := hopen_pull (closure U')ᶜ isClosed_closure.isOpen_compl
  have hcov_cb : Metric.closedBall (0 : Paper) 1 \ Fcb ⊆ W₁ ∪ W₂ := by
    rintro p ⟨hpcb, hpnotF⟩
    let d : D := eD.symm ⟨p, hpcb⟩
    have hd_notK : d.1 ∉ K := by
      intro hdK
      apply hpnotF
      refine ⟨d, hdK, ?_⟩
      change (eD d).1 = p
      simp [d]
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : d.1 ∈ closure V' := by
      have : ¬ d.1 ∉ closure V' := fun h => hnot.1 ((hW₁_iff ⟨p, hpcb⟩).mpr h)
      exact not_not.mp this
    have h2 : d.1 ∈ closure U' := by
      have : ¬ d.1 ∉ closure U' := fun h => hnot.2 ((hW₂_iff ⟨p, hpcb⟩).mpr h)
      exact not_not.mp this
    exact hd_notK ⟨d.2, h2, h1⟩
  have hW1_ne : ((Metric.closedBall (0 : Paper) 1 \ Fcb) ∩ W₁).Nonempty := by
    obtain ⟨x, hxΩ, hxU⟩ := hUne
    have hxD : x ∈ D := interior_subset hxΩ.1
    have hxnotVcl : x ∉ closure V' := by
      intro hcl
      obtain ⟨y, hyU', hyV'⟩ := mem_closure_iff_nhds.mp hcl U' (hU'_open.mem_nhds ⟨hxΩ, hxU⟩)
      exact hUV_disj y hyU'.1 ⟨hyU'.2, hyV'.2⟩
    let p : Metric.closedBall (0 : Paper) 1 := eD ⟨x, hxD⟩
    refine ⟨p.1, ⟨p.2, ?_⟩, (hW₁_iff p).mpr ?_⟩
    · rintro ⟨z, hzK, hzeq⟩
      have hz_eq : z = ⟨x, hxD⟩ := eD.injective (Subtype.ext hzeq)
      exact hxnotVcl (hz_eq ▸ hzK).2.2
    · simpa [p] using hxnotVcl
  have hW2_ne : ((Metric.closedBall (0 : Paper) 1 \ Fcb) ∩ W₂).Nonempty := by
    obtain ⟨x, hxΩ, hxV⟩ := hVne
    have hxD : x ∈ D := interior_subset hxΩ.1
    have hxnotUcl : x ∉ closure U' := by
      intro hcl
      obtain ⟨y, hyV', hyU'⟩ := mem_closure_iff_nhds.mp hcl V' (hV'_open.mem_nhds ⟨hxΩ, hxV⟩)
      exact hUV_disj y hyU'.1 ⟨hyU'.2, hyV'.2⟩
    let p : Metric.closedBall (0 : Paper) 1 := eD ⟨x, hxD⟩
    refine ⟨p.1, ⟨p.2, ?_⟩, (hW₂_iff p).mpr ?_⟩
    · rintro ⟨z, hzK, hzeq⟩
      have hz_eq : z = ⟨x, hxD⟩ := eD.injective (Subtype.ext hzeq)
      exact hxnotUcl (hz_eq ▸ hzK).2.1
    · simpa [p] using hxnotUcl
  obtain ⟨p, ⟨hpcb, _⟩, hpW1, hpW2⟩ := hcb_conn W₁ W₂ hW₁ hW₂ hcov_cb hW1_ne hW2_ne
  let d : D := eD.symm ⟨p, hpcb⟩
  have hnotV : d.1 ∉ closure V' := (hW₁_iff ⟨p, hpcb⟩).mp hpW1
  have hnotU : d.1 ∉ closure U' := (hW₂_iff ⟨p, hpcb⟩).mp hpW2
  rcases hD_cov d.2 with hwU | hwV
  · exact hnotU hwU
  · exact hnotV hwV

/- ============================================================================
   Section 4: Local homeomorphism of `folded` and local rigidity on Ω
   ============================================================================ -/

private lemma folded_local_inv {D : Set Paper} {P : Set Space} {folded : Paper → Space}
    (hDcomp : IsCompact D) (hcont : ContinuousOn folded D)
    (himg : folded '' D = frontier P) (hno : WithoutOverlap D folded)
    {U : Set Paper} (hUopen : IsOpen U) (hUsub : U ⊆ interior D)
    {x₀ : Paper} (hx₀ : x₀ ∈ U) :
    ∃ (η : ℝ) (inv : Space → Paper), 0 < η ∧
      let W : Set Paper := U ∩ folded ⁻¹' Metric.ball (folded x₀) η
      let Y : Set Space := frontier P ∩ Metric.ball (folded x₀) η
      ContinuousOn inv Y ∧
      (∀ z ∈ Y, inv z ∈ W ∧ folded (inv z) = z) ∧
      (∀ x ∈ W, inv (folded x) = x) := by
  let K : Set Paper := D \ U
  have hKcomp : IsCompact K := hDcomp.diff hUopen
  have hKf_closed : IsClosed (folded '' K) :=
    (hKcomp.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have hx0_notK : folded x₀ ∉ folded '' K := by
    rintro ⟨y, ⟨hyD, hy_notU⟩, hy_eq⟩
    exact hy_notU ((hno x₀ (hUsub hx₀) y hyD hy_eq.symm) ▸ hx₀)
  obtain ⟨η, hη, hball_disj⟩ := Metric.isOpen_iff.mp hKf_closed.isOpen_compl (folded x₀) hx0_notK
  let W : Set Paper := U ∩ folded ⁻¹' Metric.ball (folded x₀) η
  let Y : Set Space := frontier P ∩ Metric.ball (folded x₀) η
  have hW_open : IsOpen W :=
    (hcont.mono (hUsub.trans interior_subset)).isOpen_inter_preimage hUopen Metric.isOpen_ball
  have hex_pre : ∀ z : Space, z ∈ Y → ∃ x ∈ W, folded x = z := by
    intro z ⟨hzfr, hzb⟩
    have hzimg : z ∈ folded '' D := himg.symm ▸ hzfr
    rcases hzimg with ⟨x, hxD, hxf⟩
    have hxU : x ∈ U := by
      by_contra hnotU
      exact hball_disj hzb ⟨x, ⟨hxD, hnotU⟩, hxf⟩
    exact ⟨x, ⟨hxU, by change folded x ∈ Metric.ball (folded x₀) η; rwa [hxf]⟩, hxf⟩
  let inv : Space → Paper := fun z => if hz : z ∈ Y then Classical.choose (hex_pre z hz) else x₀
  have hinv_spec : ∀ z ∈ Y, inv z ∈ W ∧ folded (inv z) = z := fun z hz => by
    dsimp [inv]; rw [dif_pos hz]; exact Classical.choose_spec (hex_pre z hz)
  have hinv_left : ∀ x ∈ W, inv (folded x) = x := by
    intro x hx
    have hfxY : folded x ∈ Y := ⟨himg ▸ ⟨x, interior_subset (hUsub hx.1), rfl⟩, hx.2⟩
    have h1 := hinv_spec (folded x) hfxY
    exact hno (inv (folded x)) (hUsub h1.1.1) x (interior_subset (hUsub hx.1)) h1.2
  have hinv_cont : ContinuousOn inv Y := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    let x : Paper := inv z
    have hxW : x ∈ W := (hinv_spec z hz).1
    have hfx : folded x = z := (hinv_spec z hz).2
    let O : Set Paper := W ∩ Metric.ball x ε
    have hO_open : IsOpen O := hW_open.inter Metric.isOpen_ball
    have hxO : x ∈ O := ⟨hxW, Metric.mem_ball_self hε⟩
    have hK'_closed : IsClosed (folded '' (D \ O)) :=
      ((hDcomp.diff hO_open).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
    have hz_notK' : z ∉ folded '' (D \ O) := by
      rintro ⟨y, ⟨hyD, hy_notO⟩, hyf⟩
      have heq : x = y := hno x (hUsub hxW.1) y hyD (hfx.trans hyf.symm)
      exact hy_notO (heq ▸ hxO)
    obtain ⟨δ, hδ, hδ_disj⟩ := Metric.isOpen_iff.mp hK'_closed.isOpen_compl z hz_notK'
    refine ⟨δ, hδ, fun z' hz' hdist => ?_⟩
    have hx'W : inv z' ∈ W := (hinv_spec z' hz').1
    have hx'D : inv z' ∈ D := interior_subset (hUsub hx'W.1)
    have hx'O : inv z' ∈ O := by
      by_contra hnotO
      exact hδ_disj hdist ⟨inv z', ⟨hx'D, hnotO⟩, (hinv_spec z' hz').2⟩
    exact Metric.mem_ball.mp hx'O.2
  exact ⟨η, inv, hη, hinv_cont, hinv_spec, hinv_left⟩

private lemma exists_orthonormal_pair_ortho_unit (n : Space) (hn : ‖n‖ = 1) :
    ∃ e₁ e₂ : Space, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪n, e₁⟫ = 0 ∧ ⟪n, e₂⟫ = 0 ∧ ⟪e₁, e₂⟫ = 0 := by
  -- Pick a standard basis vector not parallel to n (so cross3 n b ≠ 0).
  have hex_b : ∃ b : Space, cross3 n b ≠ 0 := by
    by_cases h0 : cross3 n (!₂[1, 0, 0] : Space) ≠ 0
    · exact ⟨!₂[1, 0, 0], h0⟩
    · push Not at h0
      refine ⟨!₂[0, 1, 0], fun h1 => ?_⟩
      have hn1 : n 1 = 0 := by
        have := congrFun (congrArg (fun v : Space => (v : Fin 3 → ℝ)) h0) 2
        simp [cross3] at this; linarith
      have hn2 : n 2 = 0 := by
        have := congrFun (congrArg (fun v : Space => (v : Fin 3 → ℝ)) h0) 1
        simp [cross3] at this; linarith
      have hn0 : n 0 = 0 := by
        have := congrFun (congrArg (fun v : Space => (v : Fin 3 → ℝ)) h1) 2
        simp [cross3] at this; linarith
      have hsq := space_norm_sq n
      rw [hn, hn0, hn1, hn2] at hsq
      norm_num at hsq
  obtain ⟨b, hb⟩ := hex_b
  let w₁ : Space := cross3 n b
  have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hb
  let e₁ : Space := ‖w₁‖⁻¹ • w₁
  have he₁1 : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₁_pos),
      inv_mul_cancel₀ (ne_of_gt hw₁_pos)]
  have hne₁ : ⟪n, e₁⟫ = 0 := by
    rw [real_inner_comm]
    simp [e₁, w₁, inner_smul_left, inner_cross3_left]
  let e₂ : Space := cross3 n e₁
  have he₂1 : ‖e₂‖ = 1 := by
    have hsq := cross3_norm_sq n e₁
    rw [hn, he₁1, hne₁] at hsq
    nlinarith [norm_nonneg e₂]
  have hne₂ : ⟪n, e₂⟫ = 0 := by
    rw [real_inner_comm]; exact inner_cross3_left n e₁
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [real_inner_comm]; exact inner_cross3_right n e₁
  exact ⟨e₁, e₂, he₁1, he₂1, hne₁, hne₂, he₁₂⟩

private lemma eq_on_closure_of_continuousOn {D A : Set Paper} {α : Type*} [TopologicalSpace α]
    [T2Space α] {F₁ F₂ : Paper → α}
    (h1 : ContinuousOn F₁ D) (h2 : ContinuousOn F₂ D) (hAD : A ⊆ D)
    (heq : ∀ x ∈ A, F₁ x = F₂ x) {x : Paper} (hxD : x ∈ D) (hxcl : x ∈ closure A) :
    F₁ x = F₂ x := by
  have hcl : IsClosed {y : D | F₁ y.1 = F₂ y.1} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp h1)
      (continuousOn_iff_continuous_domRestrict.mp h2)
  have hsub : (Subtype.val : D → Paper) ⁻¹' A ⊆ {y : D | F₁ y.1 = F₂ y.1} :=
    fun y hy => heq y.1 hy
  have hx_clD : (⟨x, hxD⟩ : D) ∈ closure ((Subtype.val : D → Paper) ⁻¹' A) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have himg : (Subtype.val : D → Paper) '' ((Subtype.val : D → Paper) ⁻¹' A) = A := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe]; exact hAD
    rw [himg]; exact hxcl
  exact closure_minimal hsub hcl hx_clD

private lemma not_mem_frontier_of_all_strict {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    (hFne : (facetNormals S hS).Nonempty)
    {z : Space} (hall : ∀ n ∈ facetNormals S hS, ⟪n, z⟫ < supportVal S hS n) :
    z ∉ frontier (convexHull ℝ (S : Set Space)) := by
  intro hzfr
  obtain ⟨nm, hnm, hmin⟩ := Finset.exists_min_image (facetNormals S hS)
    (fun n' => supportVal S hS n' - ⟪n', z⟫) hFne
  have hpos : 0 < supportVal S hS nm - ⟪nm, z⟫ := by linarith [hall nm hnm]
  apply hzfr.2
  refine mem_interior.mpr ⟨Metric.ball z ((supportVal S hS nm - ⟪nm, z⟫) / 2), fun w hw => ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by linarith)⟩
  rw [mem_convexHull_iff_facetNormals hS hp₀]
  intro n' hn'
  have hn'1 : ‖n'‖ = 1 := facetNormals_norm_eq_one hS hn'
  have hdiff : ⟪n', w - z⟫ ≤ ‖w - z‖ := by
    calc ⟪n', w - z⟫ ≤ |⟪n', w - z⟫| := le_abs_self _
      _ ≤ ‖n'‖ * ‖w - z‖ := abs_real_inner_le_norm _ _
      _ = ‖w - z‖ := by rw [hn'1, one_mul]
  have hd : ‖w - z‖ < (supportVal S hS nm - ⟪nm, z⟫) / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  rw [inner_sub_right] at hdiff
  linarith [hmin n' hn']

private lemma mem_frontier_of_active {S : Finset Space} (hS : S.Nonempty)
    {n : Space} (hn : n ∈ facetNormals S hS)
    {z : Space} (hzP : z ∈ convexHull ℝ (S : Set Space)) (hzeq : ⟪n, z⟫ = supportVal S hS n) :
    z ∈ frontier (convexHull ℝ (S : Set Space)) := by
  have hn1 : ‖n‖ = 1 := facetNormals_norm_eq_one hS hn
  refine ⟨subset_closure hzP, fun hzint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzint
  have hmem : z + (r / 2) • n ∈ convexHull ℝ (S : Set Space) := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, show z + (r / 2) • n - z = (r / 2) • n by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn1]; linarith))
  have hle := inner_le_supportVal_convexHull hS n hmem
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn1, hzeq] at hle
  linarith

private lemma single_facet_Y_eq {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {z₀ : Space} {η : ℝ}
    (hinact_ball : ∀ n' ∈ facetNormals S hS \ activeFacets S hS z₀,
      ∀ z ∈ Metric.ball z₀ η, ⟪n', z⟫ < supportVal S hS n')
    {n : Space} (hnF : n ∈ facetNormals S hS) (hact1 : activeFacets S hS z₀ = {n}) :
    frontier (convexHull ℝ (S : Set Space)) ∩ Metric.ball z₀ η =
      {z ∈ Metric.ball z₀ η | ⟪n, z⟫ = supportVal S hS n} := by
  have hPclosed : IsClosed (convexHull ℝ (S : Set Space)) :=
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  ext z
  constructor
  · rintro ⟨hzfr, hzb⟩
    have hzP : z ∈ convexHull ℝ (S : Set Space) := by have := hzfr.1; rwa [hPclosed.closure_eq] at this
    refine ⟨hzb, le_antisymm (inner_le_supportVal_convexHull hS n hzP) ?_⟩
    by_contra hlt
    push Not at hlt
    exact not_mem_frontier_of_all_strict hS hp₀ ⟨n, hnF⟩ (fun n' hn' => by
      by_cases heq : n' = n
      · rwa [heq]
      · exact hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact1]; simp [heq]⟩) z hzb) hzfr
  · rintro ⟨hzb, hzeq⟩
    have hzP : z ∈ convexHull ℝ (S : Set Space) :=
      (mem_convexHull_iff_facetNormals hS hp₀ z).mpr fun n' hn' => by
        by_cases heq : n' = n
        · rw [heq, hzeq]
        · exact le_of_lt (hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact1]; simp [heq]⟩) z hzb)
    exact ⟨mem_frontier_of_active hS hnF hzP hzeq, hzb⟩

private lemma isPreconnected_ball_plane (z₀ n : Space) (η c : ℝ) :
    IsPreconnected {z ∈ Metric.ball z₀ η | ⟪n, z⟫ = c} := by
  refine Convex.isPreconnected ?_
  intro a ha b hb s t hs ht hst
  refine ⟨(convex_ball z₀ η) ha.1 hb.1 hs ht hst, ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right, ha.2, hb.2]
  calc s * c + t * c = (s + t) * c := by ring
    _ = c := by rw [hst, one_mul]

private lemma local_rigidity_single_facet {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {D : Set Paper} {folded g f : Paper → Space}
    (hg : IsNet (convexHull ℝ (S : Set Space)) D folded g)
    (hf : IsNet (convexHull ℝ (S : Set Space)) D folded f)
    {U0 : Set Paper} (hU0_open : IsOpen U0)
    (hU0_sub : U0 ⊆ interior D \ (folded ⁻¹' polyVerts S hS))
    {x₀ : Paper} (hx₀ : x₀ ∈ U0)
    {η₀ : ℝ} {inv : Space → Paper}
    (hinv_cont : ContinuousOn inv (frontier (convexHull ℝ (S : Set Space)) ∩ Metric.ball (folded x₀) η₀))
    (hinv_spec : ∀ z ∈ frontier (convexHull ℝ (S : Set Space)) ∩ Metric.ball (folded x₀) η₀,
      inv z ∈ U0 ∩ folded ⁻¹' Metric.ball (folded x₀) η₀ ∧ folded (inv z) = z)
    (hinv_left : ∀ x ∈ U0 ∩ folded ⁻¹' Metric.ball (folded x₀) η₀, inv (folded x) = x)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ η₀)
    (hinact_ball : ∀ n' ∈ facetNormals S hS \ activeFacets S hS (folded x₀),
      ∀ z ∈ Metric.ball (folded x₀) η, ⟪n', z⟫ < supportVal S hS n')
    {n : Space} (hnF : n ∈ facetNormals S hS) (hact1 : activeFacets S hS (folded x₀) = {n}) :
    ∃ (W : Set Paper) (T : PlaneIso),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U0 ∧
      (∀ x ∈ W, proj2 (f x) = T.apply (proj2 (g x))) ∧
      (∃ (q₀ q₁ q₂ : Paper) (d : ℝ), q₀ ∈ W ∧ q₁ ∈ W ∧ q₂ ∈ W ∧ 0 < d ∧
        ‖proj2 (g q₁) - proj2 (g q₀)‖ = d ∧ ‖proj2 (g q₂) - proj2 (g q₀)‖ = d ∧
        ‖proj2 (g q₁) - proj2 (g q₂)‖ ^ 2 = 2 * d ^ 2) := by
  let P : Set Space := convexHull ℝ (S : Set Space)
  let z₀ : Space := folded x₀
  have hPclosed : IsClosed P := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hz₀_fr : z₀ ∈ frontier P := hg.2.1 ▸ ⟨x₀, interior_subset (hU0_sub hx₀).1, rfl⟩
  let W : Set Paper := U0 ∩ folded ⁻¹' Metric.ball z₀ η
  let Y : Set Space := frontier P ∩ Metric.ball z₀ η
  have hW_open : IsOpen W :=
    (hg.1.2.1.mono ((hU0_sub.trans sdiff_subset).trans interior_subset)).isOpen_inter_preimage
      hU0_open Metric.isOpen_ball
  have hW_sub_int : W ⊆ interior D := inter_subset_left.trans (hU0_sub.trans sdiff_subset)
  have hW_sub_D : W ⊆ D := hW_sub_int.trans interior_subset
  have hY_sub_Y₀ : Y ⊆ frontier P ∩ Metric.ball z₀ η₀ :=
    Set.inter_subset_inter_right _ (Metric.ball_subset_ball hη_le)
  have hinv_memW : ∀ z ∈ Y, inv z ∈ W := fun z hz =>
    ⟨(hinv_spec z (hY_sub_Y₀ hz)).1.1, by
      change folded (inv z) ∈ Metric.ball z₀ η
      rw [(hinv_spec z (hY_sub_Y₀ hz)).2]; exact hz.2⟩
  have hinv_fold : ∀ z ∈ Y, folded (inv z) = z := fun z hz => (hinv_spec z (hY_sub_Y₀ hz)).2
  have hn1 : ‖n‖ = 1 := facetNormals_norm_eq_one hS hnF
  have hn_act : ⟪n, z₀⟫ = supportVal S hS n := by
    have hmem : n ∈ activeFacets S hS z₀ := by
      dsimp [z₀]; rw [hact1]; exact Finset.mem_singleton_self n
    exact (Finset.mem_filter.mp hmem).2
  have hY_eq : Y = {z ∈ Metric.ball z₀ η | ⟪n, z⟫ = supportVal S hS n} :=
    single_facet_Y_eq hS hp₀ hinact_ball hnF hact1
  have hW_eq_img : W = inv '' Y := by
    ext x
    constructor
    · intro hxW
      have hyY : folded x ∈ Y := ⟨hg.2.1 ▸ ⟨x, hW_sub_D hxW, rfl⟩, hxW.2⟩
      exact ⟨folded x, hyY, hinv_left x ⟨hxW.1,
        Set.mem_preimage.mpr (Metric.ball_subset_ball hη_le (Set.mem_preimage.mp hxW.2))⟩⟩
    · rintro ⟨z, hzY, rfl⟩
      exact hinv_memW z hzY
  have hW_conn : IsPreconnected W := by
    rw [hW_eq_img]
    exact (hY_eq ▸ isPreconnected_ball_plane z₀ n η (supportVal S hS n)).image inv
      (hinv_cont.mono hY_sub_Y₀)
  have hW_maps : MapsTo folded W (intrinsicInterior ℝ (facetSet S hS n)) := by
    intro x hx
    have hfxY : folded x ∈ Y := ⟨hg.2.1 ▸ ⟨x, hW_sub_D hx, rfl⟩, hx.2⟩
    have hfx_eq : ⟪n, folded x⟫ = supportVal S hS n := (hY_eq ▸ hfxY).2
    have hfx_P : folded x ∈ P := by have := hfxY.1.1; rwa [hPclosed.closure_eq] at this
    exact mem_intrinsicInterior_facetSet hS hp₀ hfx_P hfx_eq fun n' hn' hne =>
      hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact1]; simp [hne]⟩) (folded x) hx.2
  have hrig_gW : ∀ x ∈ W, ∀ y ∈ W, dist (proj2 (g x)) (proj2 (g y)) = dist (folded x) (folded y) :=
    fun x hx y hy => by
      rw [dist_proj2_eq (hg.2.2.2.2.2.2 x (hW_sub_D hx)) (hg.2.2.2.2.2.2 y (hW_sub_D hy))]
      exact hg.2.2.2.2.1 (facetSet S hS n) (facetSet_isExposed hS n) (facetSet_finrank_eq_two hS hnF)
        W hW_conn hW_sub_int hW_maps x hx y hy
  have hdist_W : ∀ x ∈ W, ∀ y ∈ W, dist (proj2 (f x)) (proj2 (f y)) = dist (proj2 (g x)) (proj2 (g y)) :=
    fun x hx y hy => by
      rw [dist_proj2_eq (hf.2.2.2.2.2.2 x (hW_sub_D hx)) (hf.2.2.2.2.2.2 y (hW_sub_D hy)),
        hrig_gW x hx y hy]
      exact hf.2.2.2.2.1 (facetSet S hS n) (facetSet_isExposed hS n) (facetSet_finrank_eq_two hS hnF)
        W hW_conn hW_sub_int hW_maps x hx y hy
  obtain ⟨e₁, e₂, he1, he2, hne1, hne2, he12⟩ := exists_orthonormal_pair_ortho_unit n hn1
  let d : ℝ := η / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hz0Y : z₀ ∈ Y := ⟨hz₀_fr, Metric.mem_ball_self hη⟩
  have hz1Y : z₀ + d • e₁ ∈ Y := by
    rw [hY_eq]
    refine ⟨?_, by rw [inner_add_right, inner_smul_right, hn_act, hne1]; ring⟩
    rw [Metric.mem_ball, dist_eq_norm, show z₀ + d • e₁ - z₀ = d • e₁ by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, he1]; dsimp [d]; linarith
  have hz2Y : z₀ + d • e₂ ∈ Y := by
    rw [hY_eq]
    refine ⟨?_, by rw [inner_add_right, inner_smul_right, hn_act, hne2]; ring⟩
    rw [Metric.mem_ball, dist_eq_norm, show z₀ + d • e₂ - z₀ = d • e₂ by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, he2]; dsimp [d]; linarith
  have hq₀W : inv z₀ ∈ W := hinv_memW _ hz0Y
  have hq₁W : inv (z₀ + d • e₁) ∈ W := hinv_memW _ hz1Y
  have hq₂W : inv (z₀ + d • e₂) ∈ W := hinv_memW _ hz2Y
  have h01 : ‖proj2 (g (inv (z₀ + d • e₁))) - proj2 (g (inv z₀))‖ = d := by
    rw [← dist_eq_norm, hrig_gW _ hq₁W _ hq₀W, hinv_fold _ hz1Y, hinv_fold _ hz0Y, dist_eq_norm,
      show z₀ + d • e₁ - z₀ = d • e₁ by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hd_pos, he1, mul_one]
  have h02 : ‖proj2 (g (inv (z₀ + d • e₂))) - proj2 (g (inv z₀))‖ = d := by
    rw [← dist_eq_norm, hrig_gW _ hq₂W _ hq₀W, hinv_fold _ hz2Y, hinv_fold _ hz0Y, dist_eq_norm,
      show z₀ + d • e₂ - z₀ = d • e₂ by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hd_pos, he2, mul_one]
  have h12 : ‖proj2 (g (inv (z₀ + d • e₁))) - proj2 (g (inv (z₀ + d • e₂)))‖ ^ 2 = 2 * d ^ 2 := by
    rw [← dist_eq_norm, hrig_gW _ hq₁W _ hq₂W, hinv_fold _ hz1Y, hinv_fold _ hz2Y, dist_eq_norm,
      show (z₀ + d • e₁) - (z₀ + d • e₂) = d • (e₁ - e₂) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos hd_pos, mul_pow, norm_sub_sq_real, he1, he2, he12]
    ring
  obtain ⟨T, hT⟩ := exists_planeIso_of_right_isosceles hdist_W hq₀W hq₁W hq₂W hd_pos h01 h02 h12
  exact ⟨W, T, hW_open, ⟨hx₀, Set.mem_preimage.mpr (Metric.mem_ball_self hη)⟩, inter_subset_left, hT,
    ⟨inv z₀, inv (z₀ + d • e₁), inv (z₀ + d • e₂), d, hq₀W, hq₁W, hq₂W, hd_pos, h01, h02, h12⟩⟩

private lemma local_rigidity_edge_halfball {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {D : Set Paper} {folded g f : Paper → Space}
    (hg : IsNet (convexHull ℝ (S : Set Space)) D folded g)
    (hf : IsNet (convexHull ℝ (S : Set Space)) D folded f)
    {W : Set Paper} (hW_sub_int : W ⊆ interior D)
    {z₀ : Space} {η : ℝ} (hη : 0 < η)
    {Y : Set Space} (hY : Y = frontier (convexHull ℝ (S : Set Space)) ∩ Metric.ball z₀ η)
    {inv : Space → Paper} (hinv_cont : ContinuousOn inv Y)
    (hinv_memW : ∀ z ∈ Y, inv z ∈ W) (hinv_fold : ∀ z ∈ Y, folded (inv z) = z)
    (hinv_left : ∀ x ∈ W, inv (folded x) = x)
    {n₁ n₂ : Space} (hn₁F : n₁ ∈ facetNormals S hS) (_hn₂F : n₂ ∈ facetNormals S hS)
    (hact2 : activeFacets S hS z₀ = {n₁, n₂})
    (hinact_ball : ∀ n' ∈ facetNormals S hS \ activeFacets S hS z₀,
      ∀ z ∈ Metric.ball z₀ η, ⟪n', z⟫ < supportVal S hS n')
    {e_dir v₁ : Space} (hed1 : ‖e_dir‖ = 1) (hv1 : ‖v₁‖ = 1)
    (hn1_ed : ⟪n₁, e_dir⟫ = 0) (hn2_ed : ⟪n₂, e_dir⟫ = 0)
    (hn1_v1 : ⟪n₁, v₁⟫ = 0) (hed_v1 : ⟪e_dir, v₁⟫ = 0) (hn2_v1 : ⟪n₂, v₁⟫ < 0)
    (hn1_act : ⟪n₁, z₀⟫ = supportVal S hS n₁) (hn2_act : ⟪n₂, z₀⟫ = supportVal S hS n₂) :
    let H₁ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₁, z⟫ = supportVal S hS n₁ ∧ ⟪n₂, z⟫ < supportVal S hS n₂}
    let E₀ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₁, z⟫ = supportVal S hS n₁ ∧ ⟪n₂, z⟫ = supportVal S hS n₂}
    let W₁ : Set Paper := W ∩ folded ⁻¹' H₁
    let W_E : Set Paper := W ∩ folded ⁻¹' E₀
    H₁ ⊆ Y ∧
    ∃ (T₁ : PlaneIso),
      (∀ x ∈ W₁ ∪ W_E, proj2 (f x) = T₁.apply (proj2 (g x))) ∧
      (∀ x ∈ W₁ ∪ W_E, ∀ y ∈ W₁ ∪ W_E, dist (proj2 (g x)) (proj2 (g y)) = dist (folded x) (folded y)) ∧
      (∃ (p₀' p₁' p₂' : Paper) (s : ℝ), p₀' ∈ W₁ ∧ p₁' ∈ W₁ ∧ p₂' ∈ W₁ ∧ 0 < s ∧
        folded p₂' = z₀ + (2 * s) • v₁ ∧ 2 * s = η / 2 ∧
        ‖proj2 (g p₁') - proj2 (g p₀')‖ = s ∧ ‖proj2 (g p₂') - proj2 (g p₀')‖ = s ∧
        ‖proj2 (g p₁') - proj2 (g p₂')‖ ^ 2 = 2 * s ^ 2) := by
  let P : Set Space := convexHull ℝ (S : Set Space)
  have hPclosed : IsClosed P := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hW_sub_D : W ⊆ D := hW_sub_int.trans interior_subset
  have hn1_1 : ‖n₁‖ = 1 := facetNormals_norm_eq_one hS hn₁F
  let H₁ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₁, z⟫ = supportVal S hS n₁ ∧ ⟪n₂, z⟫ < supportVal S hS n₂}
  let E₀ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₁, z⟫ = supportVal S hS n₁ ∧ ⟪n₂, z⟫ = supportVal S hS n₂}
  let W₁ : Set Paper := W ∩ folded ⁻¹' H₁
  let W_E : Set Paper := W ∩ folded ⁻¹' E₀
  have hH1_sub_Y : H₁ ⊆ Y := by
    rw [hY]
    rintro z ⟨hzb, h1, h2⟩
    have hzP : z ∈ P := (mem_convexHull_iff_facetNormals hS hp₀ z).mpr fun n' hn' => by
      by_cases e1 : n' = n₁
      · rw [e1, h1]
      · by_cases e2 : n' = n₂
        · rw [e2]; exact le_of_lt h2
        · exact le_of_lt (hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact2]; simp [e1, e2]⟩) z hzb)
    exact ⟨mem_frontier_of_active hS hn₁F hzP h1, hzb⟩
  have hE0_sub_Y : E₀ ⊆ Y := by
    rw [hY]
    rintro z ⟨hzb, h1, h2⟩
    have hzP : z ∈ P := (mem_convexHull_iff_facetNormals hS hp₀ z).mpr fun n' hn' => by
      by_cases e1 : n' = n₁
      · rw [e1, h1]
      · by_cases e2 : n' = n₂
        · rw [e2, h2]
        · exact le_of_lt (hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact2]; simp [e1, e2]⟩) z hzb)
    exact ⟨mem_frontier_of_active hS hn₁F hzP h1, hzb⟩
  have hH1_conn : IsPreconnected H₁ := by
    refine Convex.isPreconnected ?_
    intro a ha b hb s t hs ht hst
    refine ⟨(convex_ball z₀ η) ha.1 hb.1 hs ht hst, ?_, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, ha.2.1, hb.2.1]
      calc s * supportVal S hS n₁ + t * supportVal S hS n₁ = (s + t) * supportVal S hS n₁ := by ring
        _ = supportVal S hS n₁ := by rw [hst, one_mul]
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        rw [hs0, ht1]; linarith [hb.2.2]
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        have h1 := mul_lt_mul_of_pos_left ha.2.2 hspos
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hb.2.2) ht
        have hst_c : s * supportVal S hS n₂ + t * supportVal S hS n₂ = supportVal S hS n₂ := by
          linear_combination supportVal S hS n₂ * hst
        linarith
  have hW1_eq_img : W₁ = inv '' H₁ := by
    ext x
    constructor
    · rintro ⟨hxW, hxH⟩
      exact ⟨folded x, hxH, hinv_left x hxW⟩
    · rintro ⟨z, hzH, rfl⟩
      exact ⟨hinv_memW z (hH1_sub_Y hzH), by change folded (inv z) ∈ H₁; rw [hinv_fold z (hH1_sub_Y hzH)]; exact hzH⟩
  have hW1_conn : IsPreconnected W₁ := by
    rw [hW1_eq_img]
    exact hH1_conn.image inv (hinv_cont.mono hH1_sub_Y)
  have hW1_maps : MapsTo folded W₁ (intrinsicInterior ℝ (facetSet S hS n₁)) := by
    intro x hx
    have hfxY : folded x ∈ Y := hH1_sub_Y hx.2
    have hfxP : folded x ∈ P := by
      rw [hY] at hfxY
      have := hfxY.1.1; rwa [hPclosed.closure_eq] at this
    exact mem_intrinsicInterior_facetSet hS hp₀ hfxP hx.2.2.1 fun n' hn' hne => by
      by_cases e2 : n' = n₂
      · rw [e2]; exact hx.2.2.2
      · exact hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact2]; simp [hne, e2]⟩) (folded x) hx.2.1
  have hdist_W1 : ∀ x ∈ W₁, ∀ y ∈ W₁, dist (proj2 (f x)) (proj2 (f y)) = dist (proj2 (g x)) (proj2 (g y)) := by
    intro x hx y hy
    rw [dist_proj2_eq (hf.2.2.2.2.2.2 x (hW_sub_D hx.1)) (hf.2.2.2.2.2.2 y (hW_sub_D hy.1)),
      dist_proj2_eq (hg.2.2.2.2.2.2 x (hW_sub_D hx.1)) (hg.2.2.2.2.2.2 y (hW_sub_D hy.1)),
      hf.2.2.2.2.1 (facetSet S hS n₁) (facetSet_isExposed hS n₁) (facetSet_finrank_eq_two hS hn₁F)
        W₁ hW1_conn (inter_subset_left.trans hW_sub_int) hW1_maps x hx y hy,
      hg.2.2.2.2.1 (facetSet S hS n₁) (facetSet_isExposed hS n₁) (facetSet_finrank_eq_two hS hn₁F)
        W₁ hW1_conn (inter_subset_left.trans hW_sub_int) hW1_maps x hx y hy]
  have hdist_gW1 : ∀ x ∈ W₁, ∀ y ∈ W₁, dist (proj2 (g x)) (proj2 (g y)) = dist (folded x) (folded y) := by
    intro x hx y hy
    rw [dist_proj2_eq (hg.2.2.2.2.2.2 x (hW_sub_D hx.1)) (hg.2.2.2.2.2.2 y (hW_sub_D hy.1)),
      hg.2.2.2.2.1 (facetSet S hS n₁) (facetSet_isExposed hS n₁) (facetSet_finrank_eq_two hS hn₁F)
        W₁ hW1_conn (inter_subset_left.trans hW_sub_int) hW1_maps x hx y hy]
  let s : ℝ := η / 4
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have ha0 : z₀ + s • v₁ ∈ H₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show z₀ + s • v₁ - z₀ = s • v₁ by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hv1]; dsimp [s]; linarith
    · rw [inner_add_right, inner_smul_right, hn1_act, hn1_v1]; ring
    · rw [inner_add_right, inner_smul_right, hn2_act]; nlinarith [hs_pos, hn2_v1]
  have ha1 : z₀ + s • v₁ + s • e_dir ∈ H₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖z₀ + s • v₁ + s • e_dir - z₀‖ ^ 2 = 2 * s ^ 2 := by
        rw [show z₀ + s • v₁ + s • e_dir - z₀ = s • v₁ + s • e_dir by abel,
          norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
          hv1, hed1, inner_smul_left, inner_smul_right, real_inner_comm e_dir v₁, hed_v1]
        simp only [conj_trivial]
        ring
      dsimp [s] at hsq ⊢
      nlinarith [norm_nonneg (z₀ + (η / 4) • v₁ + (η / 4) • e_dir - z₀)]
    · rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        hn1_act, hn1_v1, hn1_ed]; ring
    · rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        hn2_act, hn2_ed]; nlinarith [hs_pos, hn2_v1]
  have ha2 : z₀ + (2 * s) • v₁ ∈ H₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show z₀ + (2 * s) • v₁ - z₀ = (2 * s) • v₁ by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hv1]; dsimp [s]; linarith
    · rw [inner_add_right, inner_smul_right, hn1_act, hn1_v1]; ring
    · rw [inner_add_right, inner_smul_right, hn2_act]; nlinarith [hs_pos, hn2_v1]
  let p₁₀ : Paper := inv (z₀ + s • v₁)
  let p₁₁ : Paper := inv (z₀ + s • v₁ + s • e_dir)
  let p₁₂ : Paper := inv (z₀ + (2 * s) • v₁)
  have hp₁₀W : p₁₀ ∈ W₁ := ⟨hinv_memW _ (hH1_sub_Y ha0), by
    change folded (inv _) ∈ H₁; rw [hinv_fold _ (hH1_sub_Y ha0)]; exact ha0⟩
  have hp₁₁W : p₁₁ ∈ W₁ := ⟨hinv_memW _ (hH1_sub_Y ha1), by
    change folded (inv _) ∈ H₁; rw [hinv_fold _ (hH1_sub_Y ha1)]; exact ha1⟩
  have hp₁₂W : p₁₂ ∈ W₁ := ⟨hinv_memW _ (hH1_sub_Y ha2), by
    change folded (inv _) ∈ H₁; rw [hinv_fold _ (hH1_sub_Y ha2)]; exact ha2⟩
  have h1_01 : ‖proj2 (g p₁₁) - proj2 (g p₁₀)‖ = s := by
    rw [← dist_eq_norm, hdist_gW1 p₁₁ hp₁₁W p₁₀ hp₁₀W, hinv_fold _ (hH1_sub_Y ha1),
      hinv_fold _ (hH1_sub_Y ha0), dist_eq_norm,
      show z₀ + s • v₁ + s • e_dir - (z₀ + s • v₁) = s • e_dir by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hed1, mul_one]
  have h1_02 : ‖proj2 (g p₁₂) - proj2 (g p₁₀)‖ = s := by
    rw [← dist_eq_norm, hdist_gW1 p₁₂ hp₁₂W p₁₀ hp₁₀W, hinv_fold _ (hH1_sub_Y ha2),
      hinv_fold _ (hH1_sub_Y ha0), dist_eq_norm,
      show z₀ + (2 * s) • v₁ - (z₀ + s • v₁) = s • v₁ by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hv1, mul_one]
  have h1_12 : ‖proj2 (g p₁₁) - proj2 (g p₁₂)‖ ^ 2 = 2 * s ^ 2 := by
    rw [← dist_eq_norm, hdist_gW1 p₁₁ hp₁₁W p₁₂ hp₁₂W, hinv_fold _ (hH1_sub_Y ha1),
      hinv_fold _ (hH1_sub_Y ha2), dist_eq_norm,
      show z₀ + s • v₁ + s • e_dir - (z₀ + (2 * s) • v₁) = s • (e_dir - v₁) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, norm_sub_sq_real,
      hed1, hv1, hed_v1]
    ring
  obtain ⟨T₁, hT₁⟩ := exists_planeIso_of_right_isosceles hdist_W1 hp₁₀W hp₁₁W hp₁₂W hs_pos
    h1_01 h1_02 h1_12
  have hWE_cl1 : W_E ⊆ closure W₁ := by
    intro x hx
    have hyE : folded x ∈ E₀ := hx.2
    rw [← hinv_left x hx.1, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ', hδ', hcont_inv⟩ := Metric.continuousOn_iff.mp hinv_cont (folded x) (hE0_sub_Y hyE) ε hε
    have hgap : 0 < η - dist (folded x) z₀ := by have := Metric.mem_ball.mp hyE.1; linarith
    let t : ℝ := min (δ' / 2) ((η - dist (folded x) z₀) / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
    have hz_H1 : folded x + t • v₁ ∈ H₁ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball]
        calc dist (folded x + t • v₁) z₀
            ≤ dist (folded x + t • v₁) (folded x) + dist (folded x) z₀ := dist_triangle _ _ _
          _ = t + dist (folded x) z₀ := by
              rw [dist_eq_norm, show folded x + t • v₁ - folded x = t • v₁ by abel,
                norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv1, mul_one]
          _ < η := by linarith [min_le_right (δ' / 2) ((η - dist (folded x) z₀) / 2)]
      · rw [inner_add_right, inner_smul_right, hyE.2.1, hn1_v1]; ring
      · rw [inner_add_right, inner_smul_right, hyE.2.2]; nlinarith [ht_pos, hn2_v1]
    refine ⟨inv (folded x + t • v₁),
      ⟨hinv_memW _ (hH1_sub_Y hz_H1), by
        change folded (inv _) ∈ H₁; rw [hinv_fold _ (hH1_sub_Y hz_H1)]; exact hz_H1⟩, ?_⟩
    rw [dist_comm]
    apply hcont_inv (folded x + t • v₁) (hH1_sub_Y hz_H1)
    rw [dist_eq_norm, show folded x + t • v₁ - folded x = t • v₁ by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv1, mul_one]
    linarith [min_le_left (δ' / 2) ((η - dist (folded x) z₀) / 2)]
  have hW1_sub_D : W₁ ⊆ D := inter_subset_left.trans hW_sub_D
  have hT1_all : ∀ x ∈ W₁ ∪ W_E, proj2 (f x) = T₁.apply (proj2 (g x)) := fun x hx =>
    eq_on_closure_of_continuousOn
      (continuous_proj2.comp_continuousOn hf.2.2.2.1)
      (T₁.continuous_apply.comp_continuousOn (continuous_proj2.comp_continuousOn hg.2.2.2.1))
      hW1_sub_D hT₁ (hW_sub_D (hx.elim (fun h => h.1) (fun h => h.1)))
      (hx.elim (fun h => subset_closure h) (fun h => hWE_cl1 h))
  have hdist_cl1 : ∀ x ∈ W₁ ∪ W_E, ∀ y ∈ W₁ ∪ W_E,
      dist (proj2 (g x)) (proj2 (g y)) = dist (folded x) (folded y) := by
    have h1 : ∀ x ∈ W₁, ∀ y ∈ W₁ ∪ W_E,
        dist (proj2 (g x)) (proj2 (g y)) = dist (folded x) (folded y) := fun x hx y hy =>
      eq_on_closure_of_continuousOn
        ((continuous_const.dist continuous_id).comp_continuousOn
          (continuous_proj2.comp_continuousOn hg.2.2.2.1))
        ((continuous_const.dist continuous_id).comp_continuousOn hg.1.2.1)
        hW1_sub_D (fun z hz => hdist_gW1 x hx z hz)
        (hW_sub_D (hy.elim (fun h => h.1) (fun h => h.1)))
        (hy.elim (fun h => subset_closure h) (fun h => hWE_cl1 h))
    intro x hx y hy
    exact eq_on_closure_of_continuousOn
      ((continuous_id.dist continuous_const).comp_continuousOn
        (continuous_proj2.comp_continuousOn hg.2.2.2.1))
      ((continuous_id.dist continuous_const).comp_continuousOn hg.1.2.1)
      hW1_sub_D (fun z hz => h1 z hz y hy)
      (hW_sub_D (hx.elim (fun h => h.1) (fun h => h.1)))
      (hx.elim (fun h => subset_closure h) (fun h => hWE_cl1 h))
  exact ⟨hH1_sub_Y, T₁, hT1_all, hdist_cl1,
    ⟨p₁₀, p₁₁, p₁₂, s, hp₁₀W, hp₁₁W, hp₁₂W, hs_pos, hinv_fold _ (hH1_sub_Y ha2), by dsimp [s]; ring,
      h1_01, h1_02, h1_12⟩⟩

private lemma edge_frame_vectors {n₁ n₂ : Space}
    (hn1 : ‖n₁‖ = 1) (hn2 : ‖n₂‖ = 1) (hcross : cross3 n₁ n₂ ≠ 0) :
    ∃ e_dir v₁ v₂ : Space,
      ‖e_dir‖ = 1 ∧ ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧
      ⟪n₁, e_dir⟫ = 0 ∧ ⟪n₂, e_dir⟫ = 0 ∧
      ⟪n₁, v₁⟫ = 0 ∧ ⟪e_dir, v₁⟫ = 0 ∧ ⟪n₂, v₁⟫ < 0 ∧
      ⟪n₂, v₂⟫ = 0 ∧ ⟪e_dir, v₂⟫ = 0 ∧ ⟪n₁, v₂⟫ < 0 := by
  have hcn_pos : 0 < ‖cross3 n₁ n₂‖ := norm_pos_iff.mpr hcross
  let e_dir : Space := ‖cross3 n₁ n₂‖⁻¹ • cross3 n₁ n₂
  have hedir1 : ‖e_dir‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcn_pos),
      inv_mul_cancel₀ (ne_of_gt hcn_pos)]
  have hn1_ed : ⟪n₁, e_dir⟫ = 0 := by
    rw [real_inner_comm]; simp [e_dir, inner_smul_left, inner_cross3_left]
  have hn2_ed : ⟪n₂, e_dir⟫ = 0 := by
    rw [real_inner_comm]; simp [e_dir, inner_smul_left, inner_cross3_right]
  let w₁ : Space := n₂ - ⟪n₁, n₂⟫ • n₁
  have hw1_sq : ‖w₁‖ ^ 2 = 1 - ⟪n₁, n₂⟫ ^ 2 := by
    dsimp [w₁]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm,
      hn1, hn2, mul_pow, sq_abs]; ring
  have hw1_pos : 0 < ‖w₁‖ := by
    have hc2 := cross3_norm_sq n₁ n₂
    rw [hn1, hn2] at hc2
    have hpos2 : 0 < ‖cross3 n₁ n₂‖ ^ 2 := by positivity
    nlinarith [norm_nonneg w₁, hw1_sq, hc2]
  let v₁ : Space := -(‖w₁‖⁻¹ • w₁)
  have hv1_1 : ‖v₁‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw1_pos),
      inv_mul_cancel₀ (ne_of_gt hw1_pos)]
  have hn1_v1 : ⟪n₁, v₁⟫ = 0 := by
    dsimp [v₁, w₁]
    rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn1]; ring
  have hed_v1 : ⟪e_dir, v₁⟫ = 0 := by
    dsimp [v₁, w₁]
    rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_comm n₂ e_dir, hn2_ed, real_inner_comm n₁ e_dir, hn1_ed]; ring
  have hn2_v1 : ⟪n₂, v₁⟫ < 0 := by
    dsimp [v₁, w₁]
    rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn2, real_inner_comm n₁ n₂]
    rw [show (1 : ℝ) ^ 2 - ⟪n₁, n₂⟫ * ⟪n₁, n₂⟫ = ‖w₁‖ ^ 2 by linarith [hw1_sq]]
    have hpos : 0 < ‖w₁‖⁻¹ * ‖w₁‖ ^ 2 := by positivity
    linarith
  let w₂ : Space := n₁ - ⟪n₁, n₂⟫ • n₂
  have hw2_sq : ‖w₂‖ ^ 2 = 1 - ⟪n₁, n₂⟫ ^ 2 := by
    dsimp [w₂]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
      hn1, hn2, mul_pow, sq_abs]; ring
  have hw2_pos : 0 < ‖w₂‖ := by nlinarith [norm_nonneg w₂, hw1_pos, hw1_sq, hw2_sq]
  let v₂ : Space := -(‖w₂‖⁻¹ • w₂)
  have hv2_1 : ‖v₂‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw2_pos),
      inv_mul_cancel₀ (ne_of_gt hw2_pos)]
  have hn2_v2 : ⟪n₂, v₂⟫ = 0 := by
    dsimp [v₂, w₂]
    rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn2, real_inner_comm n₁ n₂]; ring
  have hed_v2 : ⟪e_dir, v₂⟫ = 0 := by
    dsimp [v₂, w₂]
    rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_comm n₁ e_dir, hn1_ed, real_inner_comm n₂ e_dir, hn2_ed]; ring
  have hn1_v2 : ⟪n₁, v₂⟫ < 0 := by
    dsimp [v₂, w₂]
    rw [inner_neg_right, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn1]
    rw [show (1 : ℝ) ^ 2 - ⟪n₁, n₂⟫ * ⟪n₁, n₂⟫ = ‖w₂‖ ^ 2 by linarith [hw2_sq]]
    have hpos : 0 < ‖w₂‖⁻¹ * ‖w₂‖ ^ 2 := by positivity
    linarith
  exact ⟨e_dir, v₁, v₂, hedir1, hv1_1, hv2_1, hn1_ed, hn2_ed, hn1_v1, hed_v1, hn2_v1,
    hn2_v2, hed_v2, hn1_v2⟩

private lemma edge_Y_decomposition {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {z₀ : Space} {η : ℝ} {n₁ n₂ : Space}
    (hn₁F : n₁ ∈ facetNormals S hS)
    (hact2 : activeFacets S hS z₀ = {n₁, n₂})
    (hinact_ball : ∀ n' ∈ facetNormals S hS \ activeFacets S hS z₀,
      ∀ z ∈ Metric.ball z₀ η, ⟪n', z⟫ < supportVal S hS n') :
    let Y : Set Space := frontier (convexHull ℝ (S : Set Space)) ∩ Metric.ball z₀ η
    let H₁ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₁, z⟫ = supportVal S hS n₁ ∧ ⟪n₂, z⟫ < supportVal S hS n₂}
    let H₂ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₂, z⟫ = supportVal S hS n₂ ∧ ⟪n₁, z⟫ < supportVal S hS n₁}
    let E₀ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₁, z⟫ = supportVal S hS n₁ ∧ ⟪n₂, z⟫ = supportVal S hS n₂}
    E₀ ⊆ Y ∧ Y ⊆ H₁ ∪ E₀ ∪ H₂ := by
  have hPclosed : IsClosed (convexHull ℝ (S : Set Space)) :=
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  constructor
  · rintro z ⟨hzb, h1, h2⟩
    have hzP : z ∈ convexHull ℝ (S : Set Space) :=
      (mem_convexHull_iff_facetNormals hS hp₀ z).mpr fun n' hn' => by
        by_cases e1 : n' = n₁
        · rw [e1, h1]
        · by_cases e2 : n' = n₂
          · rw [e2, h2]
          · exact le_of_lt (hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact2]; simp [e1, e2]⟩) z hzb)
    exact ⟨mem_frontier_of_active hS hn₁F hzP h1, hzb⟩
  · rintro z ⟨hzfr, hzb⟩
    have hzP : z ∈ convexHull ℝ (S : Set Space) := by
      have := hzfr.1; rwa [hPclosed.closure_eq] at this
    have hle1 := inner_le_supportVal_convexHull hS n₁ hzP
    have hle2 := inner_le_supportVal_convexHull hS n₂ hzP
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1 <;> rcases lt_or_eq_of_le hle2 with hlt2 | heq2
    · exfalso
      exact not_mem_frontier_of_all_strict hS hp₀ ⟨n₁, hn₁F⟩ (fun n' hn' => by
        by_cases e1 : n' = n₁
        · rwa [e1]
        · by_cases e2 : n' = n₂
          · rwa [e2]
          · exact hinact_ball n' (Finset.mem_sdiff.mpr ⟨hn', by rw [hact2]; simp [e1, e2]⟩) z hzb) hzfr
    · exact Or.inr ⟨hzb, heq2, hlt1⟩
    · exact Or.inl (Or.inl ⟨hzb, heq1, hlt2⟩)
    · exact Or.inl (Or.inr ⟨hzb, heq1, heq2⟩)

private lemma edge_hinge_isometries_eq
    {D : Set Paper} {folded g f : Paper → Space}
    {P : Set Space} (hg : IsNet P D folded g) (hf : IsNet P D folded f)
    {W : Set Paper} (hW_sub_int : W ⊆ interior D)
    {z₀ e_dir v₁ v₂ : Space} {d : ℝ} (hd_pos : 0 < d)
    (hedir1 : ‖e_dir‖ = 1) (hv1_1 : ‖v₁‖ = 1) (hv2_1 : ‖v₂‖ = 1)
    (hed_v1 : ⟪e_dir, v₁⟫ = 0) (hed_v2 : ⟪e_dir, v₂⟫ = 0)
    {q₀ q₁ p₁₂ p₂₂ : Paper} (hp₁₂W : p₁₂ ∈ W) (hp₂₂W : p₂₂ ∈ W)
    (hx1_ne_x2 : p₁₂ ≠ p₂₂)
    (hq0_fold : folded q₀ = z₀) (hq1_fold : folded q₁ = z₀ + d • e_dir)
    (hp12_fold : folded p₁₂ = z₀ + d • v₁) (hp22_fold : folded p₂₂ = z₀ + d • v₂)
    (hd_q1q0 : dist (proj2 (g q₁)) (proj2 (g q₀)) = dist (folded q₁) (folded q₀))
    (hd_p1q0 : dist (proj2 (g p₁₂)) (proj2 (g q₀)) = dist (folded p₁₂) (folded q₀))
    (hd_p1q1 : dist (proj2 (g p₁₂)) (proj2 (g q₁)) = dist (folded p₁₂) (folded q₁))
    (hd_p2q0 : dist (proj2 (g p₂₂)) (proj2 (g q₀)) = dist (folded p₂₂) (folded q₀))
    (hd_p2q1 : dist (proj2 (g p₂₂)) (proj2 (g q₁)) = dist (folded p₂₂) (folded q₁))
    {T₁ T₂ : PlaneIso}
    (hT1_q0 : proj2 (f q₀) = T₁.apply (proj2 (g q₀)))
    (hT2_q0 : proj2 (f q₀) = T₂.apply (proj2 (g q₀)))
    (hT1_q1 : proj2 (f q₁) = T₁.apply (proj2 (g q₁)))
    (hT2_q1 : proj2 (f q₁) = T₂.apply (proj2 (g q₁)))
    (hT1_p1 : proj2 (f p₁₂) = T₁.apply (proj2 (g p₁₂)))
    (hT2_p2 : proj2 (f p₂₂) = T₂.apply (proj2 (g p₂₂))) :
    T₁ = T₂ := by
  have hW_sub_D : W ⊆ D := hW_sub_int.trans interior_subset
  have hg_ne : proj2 (g p₁₂) ≠ proj2 (g p₂₂) := fun heq =>
    hx1_ne_x2 (hg.2.2.2.2.2.1 p₁₂ (hW_sub_int hp₁₂W) p₂₂ (hW_sub_D hp₂₂W)
      (space_eq_of_proj2_eq (hg.2.2.2.2.2.2 p₁₂ (hW_sub_D hp₁₂W))
        (hg.2.2.2.2.2.2 p₂₂ (hW_sub_D hp₂₂W)) heq))
  have hf_ne : T₁.apply (proj2 (g p₁₂)) ≠ T₂.apply (proj2 (g p₂₂)) := by
    rw [← hT1_p1, ← hT2_p2]
    intro heq
    exact hx1_ne_x2 (hf.2.2.2.2.2.1 p₁₂ (hW_sub_int hp₁₂W) p₂₂ (hW_sub_D hp₂₂W)
      (space_eq_of_proj2_eq (hf.2.2.2.2.2.2 p₁₂ (hW_sub_D hp₁₂W))
        (hf.2.2.2.2.2.2 p₂₂ (hW_sub_D hp₂₂W)) heq))
  have hq01 : ‖proj2 (g q₁) - proj2 (g q₀)‖ = d := by
    rw [← dist_eq_norm, hd_q1q0, hq1_fold, hq0_fold, dist_eq_norm,
      show z₀ + d • e_dir - z₀ = d • e_dir by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, hedir1, mul_one]
  have hx1q0 : ‖proj2 (g p₁₂) - proj2 (g q₀)‖ = d := by
    rw [← dist_eq_norm, hd_p1q0, hp12_fold, hq0_fold, dist_eq_norm,
      show z₀ + d • v₁ - z₀ = d • v₁ by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, hv1_1, mul_one]
  have hx1q1 : ‖proj2 (g p₁₂) - proj2 (g q₁)‖ ^ 2 = 2 * d ^ 2 := by
    rw [← dist_eq_norm, hd_p1q1, hp12_fold, hq1_fold, dist_eq_norm,
      show z₀ + d • v₁ - (z₀ + d • e_dir) = d • (v₁ - e_dir) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, mul_pow, norm_sub_sq_real,
      hv1_1, hedir1, real_inner_comm e_dir v₁, hed_v1]
    ring
  have hx2q0 : ‖proj2 (g p₂₂) - proj2 (g q₀)‖ = d := by
    rw [← dist_eq_norm, hd_p2q0, hp22_fold, hq0_fold, dist_eq_norm,
      show z₀ + d • v₂ - z₀ = d • v₂ by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, hv2_1, mul_one]
  have hx2q1 : ‖proj2 (g p₂₂) - proj2 (g q₁)‖ ^ 2 = 2 * d ^ 2 := by
    rw [← dist_eq_norm, hd_p2q1, hp22_fold, hq1_fold, dist_eq_norm,
      show z₀ + d • v₂ - (z₀ + d • e_dir) = d • (v₂ - e_dir) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, mul_pow, norm_sub_sq_real,
      hv2_1, hedir1, real_inner_comm e_dir v₂, hed_v2]
    ring
  exact planeIso_hinge_flip hd_pos hq01 hx1q0 hx1q1 hx2q0 hx2q1 hg_ne
    (hT1_q0.symm.trans hT2_q0) (hT1_q1.symm.trans hT2_q1) hf_ne

private lemma local_rigidity_edge_hinge {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {D : Set Paper} {folded g f : Paper → Space}
    (hg : IsNet (convexHull ℝ (S : Set Space)) D folded g)
    (hf : IsNet (convexHull ℝ (S : Set Space)) D folded f)
    {U0 : Set Paper} (hU0_open : IsOpen U0)
    (hU0_sub : U0 ⊆ interior D \ (folded ⁻¹' polyVerts S hS))
    {x₀ : Paper} (hx₀ : x₀ ∈ U0)
    {η₀ : ℝ} {inv : Space → Paper}
    (hinv_cont : ContinuousOn inv (frontier (convexHull ℝ (S : Set Space)) ∩ Metric.ball (folded x₀) η₀))
    (hinv_spec : ∀ z ∈ frontier (convexHull ℝ (S : Set Space)) ∩ Metric.ball (folded x₀) η₀,
      inv z ∈ U0 ∩ folded ⁻¹' Metric.ball (folded x₀) η₀ ∧ folded (inv z) = z)
    (hinv_left : ∀ x ∈ U0 ∩ folded ⁻¹' Metric.ball (folded x₀) η₀, inv (folded x) = x)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ η₀)
    (hinact_ball : ∀ n' ∈ facetNormals S hS \ activeFacets S hS (folded x₀),
      ∀ z ∈ Metric.ball (folded x₀) η, ⟪n', z⟫ < supportVal S hS n')
    {n₁ n₂ : Space} (hn₁F : n₁ ∈ facetNormals S hS) (hn₂F : n₂ ∈ facetNormals S hS)
    (hcross12 : cross3 n₁ n₂ ≠ 0) (hact2 : activeFacets S hS (folded x₀) = {n₁, n₂}) :
    ∃ (W : Set Paper) (T : PlaneIso),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U0 ∧
      (∀ x ∈ W, proj2 (f x) = T.apply (proj2 (g x))) ∧
      (∃ (q₀ q₁ q₂ : Paper) (d : ℝ), q₀ ∈ W ∧ q₁ ∈ W ∧ q₂ ∈ W ∧ 0 < d ∧
        ‖proj2 (g q₁) - proj2 (g q₀)‖ = d ∧ ‖proj2 (g q₂) - proj2 (g q₀)‖ = d ∧
        ‖proj2 (g q₁) - proj2 (g q₂)‖ ^ 2 = 2 * d ^ 2) := by
  let P : Set Space := convexHull ℝ (S : Set Space)
  let z₀ : Space := folded x₀
  let W : Set Paper := U0 ∩ folded ⁻¹' Metric.ball z₀ η
  let Y : Set Space := frontier P ∩ Metric.ball z₀ η
  have hW_open : IsOpen W :=
    (hg.1.2.1.mono ((hU0_sub.trans sdiff_subset).trans interior_subset)).isOpen_inter_preimage
      hU0_open Metric.isOpen_ball
  have hx₀W : x₀ ∈ W := ⟨hx₀, Set.mem_preimage.mpr (Metric.mem_ball_self hη)⟩
  have hW_sub_int : W ⊆ interior D := inter_subset_left.trans (hU0_sub.trans sdiff_subset)
  have hW_sub_D : W ⊆ D := hW_sub_int.trans interior_subset
  have hY_sub_Y₀ : Y ⊆ frontier P ∩ Metric.ball z₀ η₀ :=
    Set.inter_subset_inter_right _ (Metric.ball_subset_ball hη_le)
  have hinv_contY : ContinuousOn inv Y := hinv_cont.mono hY_sub_Y₀
  have hinv_memW : ∀ z ∈ Y, inv z ∈ W := fun z hz =>
    ⟨(hinv_spec z (hY_sub_Y₀ hz)).1.1, by
      change folded (inv z) ∈ Metric.ball z₀ η
      rw [(hinv_spec z (hY_sub_Y₀ hz)).2]; exact hz.2⟩
  have hinv_fold : ∀ z ∈ Y, folded (inv z) = z := fun z hz => (hinv_spec z (hY_sub_Y₀ hz)).2
  have hinv_leftW : ∀ x ∈ W, inv (folded x) = x := fun x hx =>
    hinv_left x ⟨hx.1, Set.mem_preimage.mpr (Metric.ball_subset_ball hη_le (Set.mem_preimage.mp hx.2))⟩
  have hn1_act : ⟪n₁, z₀⟫ = supportVal S hS n₁ := by
    have hmem : n₁ ∈ activeFacets S hS z₀ := by dsimp [z₀]; rw [hact2]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_filter.mp hmem).2
  have hn2_act : ⟪n₂, z₀⟫ = supportVal S hS n₂ := by
    have hmem : n₂ ∈ activeFacets S hS z₀ := by
      dsimp [z₀]; rw [hact2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨e_dir, v₁, v₂, hedir1, hv1_1, hv2_1, hn1_ed, hn2_ed, hn1_v1, hed_v1, hn2_v1,
      hn2_v2, hed_v2, hn1_v2⟩ :=
    edge_frame_vectors (facetNormals_norm_eq_one hS hn₁F) (facetNormals_norm_eq_one hS hn₂F) hcross12
  have hact2_sym : activeFacets S hS z₀ = {n₂, n₁} := by
    dsimp [z₀]; rw [hact2]; exact Finset.pair_comm n₁ n₂
  obtain ⟨_, T₁, hT1_all, hdist1, p₁₀, p₁₁, p₁₂, s, hp₁₀W, hp₁₁W, hp₁₂W, hs_pos,
      hp12_fold, h2s, h1_01, h1_02, h1_12⟩ :=
    local_rigidity_edge_halfball hS hp₀ hg hf hW_sub_int hη rfl hinv_contY hinv_memW hinv_fold
      hinv_leftW hn₁F hn₂F hact2 hinact_ball hedir1 hv1_1 hn1_ed hn2_ed
      hn1_v1 hed_v1 hn2_v1 hn1_act hn2_act
  obtain ⟨_, T₂, hT2_all, hdist2, _, _, p₂₂, _, _, _, hp₂₂W, _,
      hp22_fold, h2s', _, _, _⟩ :=
    local_rigidity_edge_halfball hS hp₀ hg hf hW_sub_int hη rfl hinv_contY hinv_memW hinv_fold
      hinv_leftW hn₂F hn₁F hact2_sym hinact_ball hedir1 hv2_1 hn2_ed hn1_ed
      hn2_v2 hed_v2 hn1_v2 hn2_act hn1_act
  obtain ⟨hE0_sub_Y, hY_cov⟩ := edge_Y_decomposition hS hp₀ hn₁F hact2 hinact_ball
  let E₀ : Set Space := {z ∈ Metric.ball z₀ η | ⟪n₁, z⟫ = supportVal S hS n₁ ∧ ⟪n₂, z⟫ = supportVal S hS n₂}
  let d : ℝ := η / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hz0_E0 : z₀ ∈ E₀ := ⟨Metric.mem_ball_self hη, hn1_act, hn2_act⟩
  have hz1_E0 : z₀ + d • e_dir ∈ E₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show z₀ + d • e_dir - z₀ = d • e_dir by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos, hedir1]; dsimp [d]; linarith
    · rw [inner_add_right, inner_smul_right, hn1_act, hn1_ed]; ring
    · rw [inner_add_right, inner_smul_right, hn2_act, hn2_ed]; ring
  let q₀ : Paper := inv z₀
  let q₁ : Paper := inv (z₀ + d • e_dir)
  have hq₀E : q₀ ∈ W ∩ folded ⁻¹' E₀ := ⟨hinv_memW _ (hE0_sub_Y hz0_E0), by
    change folded (inv z₀) ∈ E₀; rw [hinv_fold _ (hE0_sub_Y hz0_E0)]; exact hz0_E0⟩
  have hq₁E : q₁ ∈ W ∩ folded ⁻¹' E₀ := ⟨hinv_memW _ (hE0_sub_Y hz1_E0), by
    change folded (inv _) ∈ E₀; rw [hinv_fold _ (hE0_sub_Y hz1_E0)]; exact hz1_E0⟩
  have hq₀E2 : q₀ ∈ W ∩ folded ⁻¹' {z ∈ Metric.ball z₀ η | ⟪n₂, z⟫ = supportVal S hS n₂ ∧ ⟪n₁, z⟫ = supportVal S hS n₁} :=
    ⟨hq₀E.1, ⟨hq₀E.2.1, hq₀E.2.2.2, hq₀E.2.2.1⟩⟩
  have hq₁E2 : q₁ ∈ W ∩ folded ⁻¹' {z ∈ Metric.ball z₀ η | ⟪n₂, z⟫ = supportVal S hS n₂ ∧ ⟪n₁, z⟫ = supportVal S hS n₁} :=
    ⟨hq₁E.1, ⟨hq₁E.2.1, hq₁E.2.2.2, hq₁E.2.2.1⟩⟩
  have hx1_ne_x2 : p₁₂ ≠ p₂₂ := fun heq => by
    have h1 : ⟪n₁, folded p₁₂⟫ = supportVal S hS n₁ := hp₁₂W.2.2.1
    have h2 : ⟪n₁, folded p₂₂⟫ < supportVal S hS n₁ := hp₂₂W.2.2.2
    rw [heq] at h1; linarith
  have hT_eq : T₁ = T₂ := edge_hinge_isometries_eq hg hf hW_sub_int hd_pos hedir1 hv1_1 hv2_1
    hed_v1 hed_v2 hp₁₂W.1 hp₂₂W.1 hx1_ne_x2
    (hinv_fold _ (hE0_sub_Y hz0_E0)) (hinv_fold _ (hE0_sub_Y hz1_E0))
    (by rw [hp12_fold, h2s]) (by rw [hp22_fold, h2s'])
    (hdist1 q₁ (Or.inr hq₁E) q₀ (Or.inr hq₀E))
    (hdist1 p₁₂ (Or.inl hp₁₂W) q₀ (Or.inr hq₀E))
    (hdist1 p₁₂ (Or.inl hp₁₂W) q₁ (Or.inr hq₁E))
    (hdist2 p₂₂ (Or.inl hp₂₂W) q₀ (Or.inr hq₀E2))
    (hdist2 p₂₂ (Or.inl hp₂₂W) q₁ (Or.inr hq₁E2))
    (hT1_all q₀ (Or.inr hq₀E)) (hT2_all q₀ (Or.inr hq₀E2))
    (hT1_all q₁ (Or.inr hq₁E)) (hT2_all q₁ (Or.inr hq₁E2))
    (hT1_all p₁₂ (Or.inl hp₁₂W)) (hT2_all p₂₂ (Or.inl hp₂₂W))
  have hT1_W : ∀ x ∈ W, proj2 (f x) = T₁.apply (proj2 (g x)) := by
    intro x hx
    have hfxY : folded x ∈ Y := ⟨hg.2.1 ▸ ⟨x, hW_sub_D hx, rfl⟩, hx.2⟩
    rcases hY_cov hfxY with (h1 | hE) | h2
    · exact hT1_all x (Or.inl ⟨hx, h1⟩)
    · exact hT1_all x (Or.inr ⟨hx, hE⟩)
    · rw [hT_eq]; exact hT2_all x (Or.inl ⟨hx, h2⟩)
  exact ⟨W, T₁, hW_open, hx₀W, inter_subset_left, hT1_W,
    ⟨p₁₀, p₁₁, p₁₂, s, hp₁₀W.1, hp₁₁W.1, hp₁₂W.1, hs_pos, h1_01, h1_02, h1_12⟩⟩

private lemma local_rigidity_on_omega {S : Finset Space} (hS : S.Nonempty)
    {p₀ : Space} (hp₀ : p₀ ∈ interior (convexHull ℝ (S : Set Space)))
    {D : Set Paper} {folded g f : Paper → Space}
    (hg : IsNet (convexHull ℝ (S : Set Space)) D folded g)
    (hf : IsNet (convexHull ℝ (S : Set Space)) D folded f)
    {U0 : Set Paper} (hU0_open : IsOpen U0)
    (hU0_sub : U0 ⊆ interior D \ (folded ⁻¹' polyVerts S hS))
    {x₀ : Paper} (hx₀ : x₀ ∈ U0) :
    ∃ (W : Set Paper) (T : PlaneIso),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U0 ∧
      (∀ x ∈ W, proj2 (f x) = T.apply (proj2 (g x))) ∧
      (∃ (q₀ q₁ q₂ : Paper) (d : ℝ), q₀ ∈ W ∧ q₁ ∈ W ∧ q₂ ∈ W ∧ 0 < d ∧
        ‖proj2 (g q₁) - proj2 (g q₀)‖ = d ∧ ‖proj2 (g q₂) - proj2 (g q₀)‖ = d ∧
        ‖proj2 (g q₁) - proj2 (g q₂)‖ ^ 2 = 2 * d ^ 2) := by
  let P : Set Space := convexHull ℝ (S : Set Space)
  have hDcomp : IsCompact D := isCompact_of_isCutDisk hg.1
  have hx₀Ω : x₀ ∈ interior D \ (folded ⁻¹' polyVerts S hS) := hU0_sub hx₀
  obtain ⟨η₀, inv, hη₀, hinv_cont, hinv_spec, hinv_left⟩ :=
    folded_local_inv hDcomp hg.1.2.1 hg.2.1 hg.2.2.1 hU0_open
      (hU0_sub.trans sdiff_subset) hx₀
  let z₀ : Space := folded x₀
  have hz₀_fr : z₀ ∈ frontier P := hg.2.1 ▸ ⟨x₀, interior_subset hx₀Ω.1, rfl⟩
  have hPclosed : IsClosed P := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hz₀_P : z₀ ∈ P := by have := hz₀_fr.1; rwa [hPclosed.closure_eq] at this
  have hz₀_notv : z₀ ∉ polyVerts S hS := hx₀Ω.2
  let inact : Finset Space := facetNormals S hS \ activeFacets S hS z₀
  have hex_η : ∃ η > 0, η ≤ η₀ ∧
      ∀ n' ∈ inact, ∀ z ∈ Metric.ball z₀ η, ⟪n', z⟫ < supportVal S hS n' := by
    by_cases hin : inact.Nonempty
    · obtain ⟨n_m, hnm, hmin⟩ := Finset.exists_min_image inact
        (fun n' => supportVal S hS n' - ⟪n', z₀⟫) hin
      have hnm_F : n_m ∈ facetNormals S hS := (Finset.mem_sdiff.mp hnm).1
      have hnm_notA : n_m ∉ activeFacets S hS z₀ := (Finset.mem_sdiff.mp hnm).2
      have hnm_lt : ⟪n_m, z₀⟫ < supportVal S hS n_m := lt_of_le_of_ne
        (inner_le_supportVal_convexHull hS n_m hz₀_P)
        (fun heq => hnm_notA (Finset.mem_filter.mpr ⟨hnm_F, heq⟩))
      let η : ℝ := min η₀ ((supportVal S hS n_m - ⟪n_m, z₀⟫) / 2)
      refine ⟨η, lt_min hη₀ (by linarith), min_le_left _ _, fun n' hn' z hz => ?_⟩
      have hn'F : n' ∈ facetNormals S hS := (Finset.mem_sdiff.mp hn').1
      have hn'1 : ‖n'‖ = 1 := facetNormals_norm_eq_one hS hn'F
      have hdiff : ⟪n', z - z₀⟫ ≤ ‖z - z₀‖ := by
        calc ⟪n', z - z₀⟫ ≤ |⟪n', z - z₀⟫| := le_abs_self _
          _ ≤ ‖n'‖ * ‖z - z₀‖ := abs_real_inner_le_norm _ _
          _ = ‖z - z₀‖ := by rw [hn'1, one_mul]
      have hd : ‖z - z₀‖ < (supportVal S hS n_m - ⟪n_m, z₀⟫) / 2 := by
        have hz1 : ‖z - z₀‖ < η := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
        exact lt_of_lt_of_le hz1 (min_le_right _ _)
      rw [inner_sub_right] at hdiff
      linarith [hmin n' hn']
    · rw [Finset.not_nonempty_iff_eq_empty] at hin
      exact ⟨η₀, hη₀, le_rfl, fun n' hn' => by simp [hin] at hn'⟩
  obtain ⟨η, hη, hη_le, hinact_ball⟩ := hex_η
  rcases activeFacets_card_one_or_two hS hp₀ hz₀_fr hz₀_notv with
    ⟨n, hnF, hact1⟩ | ⟨n₁, hn₁F, n₂, hn₂F, _, hcross12, hact2⟩
  · exact local_rigidity_single_facet hS hp₀ hg hf hU0_open hU0_sub hx₀ hinv_cont hinv_spec hinv_left
      hη hη_le hinact_ball hnF hact1
  · exact local_rigidity_edge_hinge hS hp₀ hg hf hU0_open hU0_sub hx₀ hinv_cont hinv_spec hinv_left
      hη hη_le hinact_ball hn₁F hn₂F hcross12 hact2

/- ============================================================================
   Section 5: Global constancy on Ω, density extension to D, and OMA.solution
   ============================================================================ -/

private theorem main_proof :
    OMA.R_wp_connellys_blooming_conjecture_R2_H1_R1.H2 := by
  dsimp only [OMA.R_wp_connellys_blooming_conjecture_R2_H1_R1.H2]
  intro vertices hv hi D folded g f hg hf
  obtain ⟨p₀, hp₀⟩ := hi
  let S_D : Set Paper := interior D ∩ folded ⁻¹' polyVerts vertices hv
  have hS_D_fin : S_D.Finite :=
    Set.Finite.of_finite_image
      ((polyVerts_finite hv).subset (fun _ hz => by rcases hz with ⟨x, hx, rfl⟩; exact hx.2))
      (fun a ha b hb heq => hg.2.2.1 a ha.1 b (interior_subset hb.1) heq)
  let Ω : Set Paper := interior D \ (folded ⁻¹' polyVerts vertices hv)
  have hΩ_eq : Ω = interior D \ S_D := by ext x; simp [Ω, S_D]
  have hΩ_open : IsOpen Ω := by rw [hΩ_eq]; exact isOpen_interior.sdiff hS_D_fin.isClosed
  have hΩ_conn : IsConnected Ω := by
    rw [hΩ_eq]
    exact isConnected_interior_sdiff_finite_of_isCutDisk hg.1 hS_D_fin
  obtain ⟨x_base, hx_base⟩ := hΩ_conn.1
  obtain ⟨W_base, T₀, hW_base_open, hx_base_W, hW_base_sub, hT₀_base, _⟩ :=
    local_rigidity_on_omega hv hp₀ hg hf hΩ_open subset_rfl hx_base
  let U : Set Paper :=
    ⋃ (W : Set Paper) (_ : IsOpen W ∧ W ⊆ Ω ∧ ∀ x ∈ W, proj2 (f x) = T₀.apply (proj2 (g x))), W
  let V : Set Paper :=
    ⋃ (W : Set Paper) (_ : IsOpen W ∧ W ⊆ Ω ∧ ∃ T : PlaneIso, T ≠ T₀ ∧
      ∀ x ∈ W, proj2 (f x) = T.apply (proj2 (g x))), W
  have hU_open : IsOpen U := isOpen_biUnion fun _ h => h.1
  have hV_open : IsOpen V := isOpen_biUnion fun _ h => h.1
  have hcov : Ω ⊆ U ∪ V := by
    intro x hx
    obtain ⟨W, T, hWopen, hxW, hWsub, hT, _⟩ :=
      local_rigidity_on_omega hv hp₀ hg hf hΩ_open subset_rfl hx
    by_cases hTeq : T = T₀
    · rw [hTeq] at hT
      exact Or.inl (mem_iUnion₂.mpr ⟨W, ⟨hWopen, hWsub, hT⟩, hxW⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨W, ⟨hWopen, hWsub, T, hTeq, hT⟩, hxW⟩)
  have hU_ne : (Ω ∩ U).Nonempty :=
    ⟨x_base, hx_base, mem_iUnion₂.mpr ⟨W_base, ⟨hW_base_open, hW_base_sub, hT₀_base⟩, hx_base_W⟩⟩
  have hUV_empty : Ω ∩ (U ∩ V) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hxU, hxV⟩
    obtain ⟨Wu, ⟨hWu_open, hWu_sub, hWu_eq⟩, hxWu⟩ := mem_iUnion₂.mp hxU
    obtain ⟨Wv, ⟨hWv_open, _, T, hTne, hWv_eq⟩, hxWv⟩ := mem_iUnion₂.mp hxV
    obtain ⟨W, _, _, _, hW_sub, _, q₀, q₁, q₂, d, hq₀, hq₁, hq₂, hd, h01, h02, h12⟩ :=
      local_rigidity_on_omega hv hp₀ hg hf (hWu_open.inter hWv_open)
        (inter_subset_left.trans hWu_sub) ⟨hxWu, hxWv⟩
    have heq : T = T₀ := planeIso_eq_of_eq_on_right_isosceles hd h01 h02 h12
      ((hWv_eq q₀ (hW_sub hq₀).2).symm.trans (hWu_eq q₀ (hW_sub hq₀).1))
      ((hWv_eq q₁ (hW_sub hq₁).2).symm.trans (hWu_eq q₁ (hW_sub hq₁).1))
      ((hWv_eq q₂ (hW_sub hq₂).2).symm.trans (hWu_eq q₂ (hW_sub hq₂).1))
    exact hTne heq
  have hV_empty : Ω ∩ V = ∅ := by
    by_contra hVne
    have hVne' : (Ω ∩ V).Nonempty := Set.nonempty_iff_ne_empty.mpr hVne
    obtain ⟨w, hw⟩ := hΩ_conn.2 U V hU_open hV_open hcov hU_ne hVne'
    have : w ∈ Ω ∩ (U ∩ V) := hw
    rw [hUV_empty] at this
    exact this
  have hΩ_eq_T₀ : ∀ x ∈ Ω, proj2 (f x) = T₀.apply (proj2 (g x)) := by
    intro x hx
    rcases hcov hx with hxU | hxV
    · obtain ⟨W, ⟨_, _, hWeq⟩, hxW⟩ := mem_iUnion₂.mp hxU
      exact hWeq x hxW
    · exfalso
      have : x ∈ Ω ∩ V := ⟨hx, hxV⟩
      rw [hV_empty] at this
      exact this
  have hΩ_dense : D ⊆ closure Ω := by
    rw [hΩ_eq]
    calc D ⊆ closure (interior D) := subset_closure_interior_of_isCutDisk hg.1
      _ ⊆ closure (interior D \ S_D) :=
          closure_minimal (subset_closure_sdiff_finite_of_open isOpen_interior hS_D_fin)
            isClosed_closure
  have hD_eq_T₀ : ∀ x ∈ D, proj2 (f x) = T₀.apply (proj2 (g x)) := fun x hx =>
    eq_on_closure_of_continuousOn
      (continuous_proj2.comp_continuousOn hf.2.2.2.1)
      (T₀.continuous_apply.comp_continuousOn (continuous_proj2.comp_continuousOn hg.2.2.2.1))
      (sdiff_subset.trans interior_subset) hΩ_eq_T₀ hx (hΩ_dense hx)
  obtain ⟨θ, hcos, hsin⟩ := T₀.exists_angle
  refine ⟨θ, T₀.σ, T₀.a, T₀.b, T₀.hσ, fun x hx => ?_⟩
  have hpx := hD_eq_T₀ x hx
  have h0 := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) hpx) 0
  have h1 := congrFun (congrArg (fun v : Paper => (v : Fin 2 → ℝ)) hpx) 1
  simp only [proj2, PlaneIso.apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [hcos, hsin]
  exact ⟨h0, h1⟩

end ConnellyBloomingUniquenessH2

theorem OMA.solution : OMA.R_wp_connellys_blooming_conjecture_R2_H1_R1.H2 :=
  ConnellyBloomingUniquenessH2.main_proof
