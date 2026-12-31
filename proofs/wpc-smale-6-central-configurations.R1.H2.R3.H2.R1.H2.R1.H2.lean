import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset OMA.S_wpc_smale_6_central_configurations

namespace OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H2

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private lemma sum_fin3 (f : Fin 3 → ℝ) : (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

private lemma sum_erase_0 (f : Fin 3 → ℝ) : (∑ j ∈ univ.erase (0 : Fin 3), f j) = f 1 + f 2 := by
  have : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [this, Finset.sum_pair (by decide)]

private lemma sum_erase_1 (f : Fin 3 → ℝ) : (∑ j ∈ univ.erase (1 : Fin 3), f j) = f 0 + f 2 := by
  have : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  rw [this, Finset.sum_pair (by decide)]

private lemma sum_erase_2 (f : Fin 3 → ℝ) : (∑ j ∈ univ.erase (2 : Fin 3), f j) = f 0 + f 1 := by
  have : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [this, Finset.sum_pair (by decide)]

private lemma eq_of_inv_cube_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a ^ 3)⁻¹ = (b ^ 3)⁻¹) : a = b := by
  have hcube : a ^ 3 = b ^ 3 := inv_inj.mp h
  have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination hcube
  have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by nlinarith
  have hsub : a - b = 0 := (mul_eq_zero.mp hfac).resolve_right hpos.ne'
  linarith

private lemma cramer_three {m0 m1 m2 x0 x1 x2 y0 y1 y2 c01 c02 c12 lam : ℝ}
    (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0)
    (hΔ : (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) ≠ 0)
    (hcmx : m0 * x0 + m1 * x1 + m2 * x2 = 0)
    (hcmy : m0 * y0 + m1 * y1 + m2 * y2 = 0)
    (fx0 : m1 * c01 * (x1 - x0) + m2 * c02 * (x2 - x0) = lam * x0)
    (fy0 : m1 * c01 * (y1 - y0) + m2 * c02 * (y2 - y0) = lam * y0)
    (fx1 : m0 * c01 * (x0 - x1) + m2 * c12 * (x2 - x1) = lam * x1)
    (fy1 : m0 * c01 * (y0 - y1) + m2 * c12 * (y2 - y1) = lam * y1) :
    ((m0 + m1 + m2) * c01 + lam = 0) ∧
    ((m0 + m1 + m2) * c02 + lam = 0) ∧
    ((m0 + m1 + m2) * c12 + lam = 0) := by
  let M := m0 + m1 + m2
  let Δ := (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)
  have e01 : m1 * (M * c01 + lam) * Δ = 0 := by
    dsimp [M, Δ]
    linear_combination M * ((y2 - y0) * fx0 - (x2 - x0) * fy0) +
      lam * ((y2 - y0) * hcmx - (x2 - x0) * hcmy)
  have e02 : m2 * (M * c02 + lam) * Δ = 0 := by
    dsimp [M, Δ]
    linear_combination -M * ((y1 - y0) * fx0 - (x1 - x0) * fy0) -
      lam * ((y1 - y0) * hcmx - (x1 - x0) * hcmy)
  have e12 : m2 * (M * c12 + lam) * Δ = 0 := by
    dsimp [M, Δ]
    linear_combination M * ((y0 - y1) * fx1 - (x0 - x1) * fy1) +
      lam * ((y0 - y1) * hcmx - (x0 - x1) * hcmy)
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp e01).resolve_right hΔ)).resolve_left hm1,
    (mul_eq_zero.mp ((mul_eq_zero.mp e02).resolve_right hΔ)).resolve_left hm2,
    (mul_eq_zero.mp ((mul_eq_zero.mp e12).resolve_right hΔ)).resolve_left hm2⟩

private lemma iso_edge {R M b dij x0 x1 y0 y1 u0 u1 v0 v1 : ℝ}
    (hR : R ≠ 0) (hM : M ≠ 0) (hd_eq : M * dij + b = 0)
    (hsq : (x1 - x0) ^ 2 + (y1 - y0) ^ 2 = R ^ 2)
    (he : R ^ 2 * dij + 3 * (R ^ 3)⁻¹ * ((x1 - x0) * (u1 - u0) + (y1 - y0) * (v1 - v0)) = 0) :
    let s := (R ^ 3 * b) / (3 * M)
    (x1 - x0) * ((u1 - s * x1) - (u0 - s * x0)) +
    (y1 - y0) * ((v1 - s * y1) - (v0 - s * y0)) = 0 := by
  intro s
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR
  have hd_val : dij = -b / M := by field_simp [hM]; linarith
  rw [hd_val] at he
  apply mul_left_cancel₀ (mul_ne_zero three_ne_zero (inv_ne_zero hR3))
  have hkey : 3 * (R ^ 3)⁻¹ * ((x1 - x0) * (u1 - u0) + (y1 - y0) * (v1 - v0)) =
      R ^ 2 * (b / M) := by linear_combination he
  calc
    3 * (R ^ 3)⁻¹ * ((x1 - x0) * ((u1 - s * x1) - (u0 - s * x0)) +
      (y1 - y0) * ((v1 - s * y1) - (v0 - s * y0)))
      = 3 * (R ^ 3)⁻¹ * ((x1 - x0) * (u1 - u0) + (y1 - y0) * (v1 - v0)) -
        3 * (R ^ 3)⁻¹ * s * ((x1 - x0) ^ 2 + (y1 - y0) ^ 2) := by ring
    _ = R ^ 2 * (b / M) - 3 * (R ^ 3)⁻¹ * ((R ^ 3 * b) / (3 * M)) * R ^ 2 := by
      rw [hkey, hsq]
    _ = 3 * (R ^ 3)⁻¹ * 0 := by field_simp [hR, hM]; ring

private lemma triangle_rigidity {m x y u' v' : Fin 3 → ℝ} {R : ℝ}
    (hM_ne : m 0 + m 1 + m 2 ≠ 0) (hR_ne : R ≠ 0)
    (hΔ_ne : (x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0) ≠ 0)
    (hcmx : m 0 * x 0 + m 1 * x 1 + m 2 * x 2 = 0)
    (hcmy : m 0 * y 0 + m 1 * y 1 + m 2 * y 2 = 0)
    (hR01_sq : (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 = R ^ 2)
    (hiso01 : (x 1 - x 0) * (u' 1 - u' 0) + (y 1 - y 0) * (v' 1 - v' 0) = 0)
    (hiso02 : (x 2 - x 0) * (u' 2 - u' 0) + (y 2 - y 0) * (v' 2 - v' 0) = 0)
    (hiso12 : (x 2 - x 1) * (u' 2 - u' 1) + (y 2 - y 1) * (v' 2 - v' 1) = 0)
    (hsum_u' : m 0 * u' 0 + m 1 * u' 1 + m 2 * u' 2 = 0)
    (hsum_v' : m 0 * v' 0 + m 1 * v' 1 + m 2 * v' 2 = 0) :
    ∃ ω : ℝ, ∀ i : Fin 3, u' i = -ω * y i ∧ v' i = ω * x i := by
  let ω : ℝ := ((x 1 - x 0) * (v' 1 - v' 0) - (y 1 - y 0) * (u' 1 - u' 0)) / R ^ 2
  have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_ne
  have hωR : R ^ 2 * ω = (x 1 - x 0) * (v' 1 - v' 0) - (y 1 - y 0) * (u' 1 - u' 0) := by
    dsimp [ω]; field_simp [hR2_ne]
  have hu'01 : u' 1 - u' 0 = -ω * (y 1 - y 0) := by
    apply mul_left_cancel₀ hR2_ne
    linear_combination (x 1 - x 0) * hiso01 - (u' 1 - u' 0) * hR01_sq + (y 1 - y 0) * hωR
  have hv'01 : v' 1 - v' 0 = ω * (x 1 - x 0) := by
    apply mul_left_cancel₀ hR2_ne
    linear_combination (y 1 - y 0) * hiso01 - (v' 1 - v' 0) * hR01_sq - (x 1 - x 0) * hωR
  have hu'02 : u' 2 - u' 0 = -ω * (y 2 - y 0) := by
    have hc : (u' 2 - u' 0 + ω * (y 2 - y 0)) *
        ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)) = 0 := by
      linear_combination (y 2 - y 1) * hiso02 - (y 2 - y 0) * hiso12 -
        (y 2 - y 0) * ((x 2 - x 1) * hu'01 + (y 2 - y 1) * hv'01)
    have hz := (mul_eq_zero.mp hc).resolve_right hΔ_ne
    linarith
  have hv'02 : v' 2 - v' 0 = ω * (x 2 - x 0) := by
    have hc : (v' 2 - v' 0 - ω * (x 2 - x 0)) *
        ((x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0)) = 0 := by
      linear_combination -(x 2 - x 1) * hiso02 + (x 2 - x 0) * hiso12 +
        (x 2 - x 0) * ((x 2 - x 1) * hu'01 + (y 2 - y 1) * hv'01)
    have hz := (mul_eq_zero.mp hc).resolve_right hΔ_ne
    linarith
  have hu'0 : u' 0 = -ω * y 0 := by
    have hc : (m 0 + m 1 + m 2) * (u' 0 + ω * y 0) = 0 := by
      linear_combination hsum_u' - m 1 * hu'01 - m 2 * hu'02 + ω * hcmy
    have hz := (mul_eq_zero.mp hc).resolve_left hM_ne
    linarith
  have hv'0 : v' 0 = ω * x 0 := by
    have hc : (m 0 + m 1 + m 2) * (v' 0 - ω * x 0) = 0 := by
      linear_combination hsum_v' - m 1 * hv'01 - m 2 * hv'02 - ω * hcmx
    have hz := (mul_eq_zero.mp hc).resolve_left hM_ne
    linarith
  refine ⟨ω, ?_⟩
  refine fin3_cases ⟨hu'0, hv'0⟩ ?_ ?_
  · exact ⟨by linarith [hu'0, hu'01], by linarith [hv'0, hv'01]⟩
  · exact ⟨by linarith [hu'0, hu'02], by linarith [hv'0, hv'02]⟩

end OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H2

open OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro m hm a p hp hcm ha him l b u v d hl hua hva hd hfu hfv
  let x := fun i : Fin 3 => (p i).re
  let y := fun i : Fin 3 => (p i).im
  let w := fun i j : Fin 3 => (‖p j - p i‖ ^ 3)⁻¹
  let M : ℝ := m 0 + m 1 + m 2
  have h1 : 0 < m 1 := hm 1
  have h2 : 0 < m 2 := hm 2
  have hM_pos : 0 < M := by dsimp [M]; linarith [hm 0, h1, h2]
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hcm_sum : ∑ k : Fin 3, m k • p k = 0 := by
    unfold centreOfMass at hcm
    have hMsum : (∑ k : Fin 3, m k) ≠ 0 := by rw [sum_fin3]; exact hM_ne
    have := congrArg ((∑ k : Fin 3, m k) • ·) hcm
    rw [smul_smul, mul_inv_cancel₀ hMsum, one_smul, smul_zero] at this
    exact this
  have hcmx : m 0 * x 0 + m 1 * x 1 + m 2 * x 2 = 0 := by
    have h := congrArg Complex.re hcm_sum
    simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h
    rw [sum_fin3] at h; exact h
  have hcmy : m 0 * y 0 + m 1 * y 1 + m 2 * y 2 = 0 := by
    have h := congrArg Complex.im hcm_sum
    simp only [Complex.im_sum, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h
    rw [sum_fin3] at h; exact h
  have hxa : x a = 1 := by dsimp [x]; rw [ha, Complex.one_re]
  have hya : y a = 0 := by dsimp [y]; rw [ha, Complex.one_im]
  have hΔ_ne : (x 1 - x 0) * (y 2 - y 0) - (y 1 - y 0) * (x 2 - x 0) ≠ 0 := by
    intro hΔ
    have hc01 : M * (x 0 * y 1 - y 0 * x 1) = 0 := by
      dsimp [M]
      linear_combination (y 1 - y 0) * hcmx - (x 1 - x 0) * hcmy + m 2 * hΔ
    have hc02 : M * (x 0 * y 2 - y 0 * x 2) = 0 := by
      dsimp [M]
      linear_combination (y 2 - y 0) * hcmx - (x 2 - x 0) * hcmy - m 1 * hΔ
    have hc12 : M * (x 1 * y 2 - y 1 * x 2) = 0 := by
      dsimp [M]
      linear_combination (y 2 - y 1) * hcmx - (x 2 - x 1) * hcmy + m 0 * hΔ
    have e01 : x 0 * y 1 - y 0 * x 1 = 0 := (mul_eq_zero.mp hc01).resolve_left hM_ne
    have e02 : x 0 * y 2 - y 0 * x 2 = 0 := (mul_eq_zero.mp hc02).resolve_left hM_ne
    have e12 : x 1 * y 2 - y 1 * x 2 = 0 := (mul_eq_zero.mp hc12).resolve_left hM_ne
    have hy_all : ∀ j : Fin 3, y j = 0 := by
      refine fin3_cases (P := fun a0 => x a0 = 1 → y a0 = 0 → ∀ j : Fin 3, y j = 0) ?_ ?_ ?_ a hxa hya
      · intro hx0 hy0
        refine fin3_cases hy0 ?_ ?_
        · linarith [show x 0 * y 1 = 1 * y 1 by rw [hx0], show y 0 * x 1 = 0 by rw [hy0, zero_mul]]
        · linarith [show x 0 * y 2 = 1 * y 2 by rw [hx0], show y 0 * x 2 = 0 by rw [hy0, zero_mul]]
      · intro hx1 hy1
        refine fin3_cases ?_ hy1 ?_
        · linarith [show y 0 * x 1 = y 0 * 1 by rw [hx1], show x 0 * y 1 = 0 by rw [hy1, mul_zero]]
        · linarith [show x 1 * y 2 = 1 * y 2 by rw [hx1], show y 1 * x 2 = 0 by rw [hy1, zero_mul]]
      · intro hx2 hy2
        refine fin3_cases ?_ ?_ hy2
        · linarith [show y 0 * x 2 = y 0 * 1 by rw [hx2], show x 0 * y 2 = 0 by rw [hy2, mul_zero]]
        · linarith [show y 1 * x 2 = y 1 * 1 by rw [hx2], show x 1 * y 2 = 0 by rw [hy2, mul_zero]]
    obtain ⟨i0, hi0⟩ := him
    exact hi0 (hy_all i0)
  have hw_symm (i j : Fin 3) : w j i = w i j := by dsimp [w]; rw [norm_sub_rev]
  have hfx (i : Fin 3) : ∑ j ∈ univ.erase i, m j * w i j * (x j - x i) = l * x i := by
    have h := congrArg Complex.re (hl i)
    simpa only [Complex.re_sum, Complex.smul_re, smul_eq_mul, Complex.sub_re,
      div_eq_mul_inv, x, w] using h
  have hfy (i : Fin 3) : ∑ j ∈ univ.erase i, m j * w i j * (y j - y i) = l * y i := by
    have h := congrArg Complex.im (hl i)
    simpa only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.sub_im,
      div_eq_mul_inv, y, w] using h
  have fx0 := hfx 0; rw [sum_erase_0] at fx0
  have fy0 := hfy 0; rw [sum_erase_0] at fy0
  have fx1 := hfx 1; rw [sum_erase_1, hw_symm 0 1] at fx1
  have fy1 := hfy 1; rw [sum_erase_1, hw_symm 0 1] at fy1
  obtain ⟨hw01_eq, hw02_eq, hw12_eq⟩ :=
    cramer_three h1.ne' h2.ne' hΔ_ne hcmx hcmy fx0 fy0 fx1 fy1
  let R : ℝ := ‖p 1 - p 0‖
  have hR01_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.1.ne (by decide)))
  have hR02_pos : 0 < ‖p 2 - p 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.1.ne (by decide)))
  have hR12_pos : 0 < ‖p 2 - p 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hp.1.ne (by decide)))
  have hw01_pos : 0 < w 0 1 := inv_pos.mpr (pow_pos hR01_pos 3)
  have hl_eq : l = -M * w 0 1 := by dsimp [M]; linarith
  have hl_ne : l ≠ 0 := by nlinarith
  have hw02 : w 0 2 = w 0 1 := by apply mul_left_cancel₀ hM_ne; dsimp [M]; linarith
  have hw12 : w 1 2 = w 0 1 := by apply mul_left_cancel₀ hM_ne; dsimp [M]; linarith
  have hR02 : ‖p 2 - p 0‖ = R := eq_of_inv_cube_eq hR02_pos hR01_pos hw02
  have hR12 : ‖p 2 - p 1‖ = R := eq_of_inv_cube_eq hR12_pos hR01_pos hw12
  have hd_symm (i j : Fin 3) (hij : j ≠ i) : d j i = d i j := by
    have h_ij := hd i j hij
    have h_ji := hd j i hij.symm
    rw [norm_sub_rev (p i) (p j)] at h_ji
    have hnz : ‖p j - p i‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.1.ne hij)))
    apply mul_left_cancel₀ hnz
    linear_combination h_ji - h_ij
  have fu0 := hfu 0; rw [sum_erase_0] at fu0
  have fu1 := hfu 1; rw [sum_erase_1] at fu1
  have fu2 := hfu 2; rw [sum_erase_2] at fu2
  have fv0 := hfv 0; rw [sum_erase_0] at fv0
  have fv1 := hfv 1; rw [sum_erase_1] at fv1
  have fv2 := hfv 2; rw [sum_erase_2] at fv2
  change m 1 * (w 0 1 * (u 1 - u 0) + (x 1 - x 0) * d 0 1) +
    m 2 * (w 0 2 * (u 2 - u 0) + (x 2 - x 0) * d 0 2) = l * u 0 + x 0 * b at fu0
  change m 0 * (w 1 0 * (u 0 - u 1) + (x 0 - x 1) * d 1 0) +
    m 2 * (w 1 2 * (u 2 - u 1) + (x 2 - x 1) * d 1 2) = l * u 1 + x 1 * b at fu1
  change m 0 * (w 2 0 * (u 0 - u 2) + (x 0 - x 2) * d 2 0) +
    m 1 * (w 2 1 * (u 1 - u 2) + (x 1 - x 2) * d 2 1) = l * u 2 + x 2 * b at fu2
  change m 1 * (w 0 1 * (v 1 - v 0) + (y 1 - y 0) * d 0 1) +
    m 2 * (w 0 2 * (v 2 - v 0) + (y 2 - y 0) * d 0 2) = l * v 0 + y 0 * b at fv0
  change m 0 * (w 1 0 * (v 0 - v 1) + (y 0 - y 1) * d 1 0) +
    m 2 * (w 1 2 * (v 2 - v 1) + (y 2 - y 1) * d 1 2) = l * v 1 + y 1 * b at fv1
  change m 0 * (w 2 0 * (v 0 - v 2) + (y 0 - y 2) * d 2 0) +
    m 1 * (w 2 1 * (v 1 - v 2) + (y 1 - y 2) * d 2 1) = l * v 2 + y 2 * b at fv2
  rw [hw_symm 0 1, hd_symm 0 1 (by decide)] at fu1 fv1
  rw [hw_symm 0 2, hw_symm 1 2, hd_symm 0 2 (by decide), hd_symm 1 2 (by decide)] at fu2 fv2
  have hsum_u : m 0 * u 0 + m 1 * u 1 + m 2 * u 2 = 0 := by
    have hc : l * (m 0 * u 0 + m 1 * u 1 + m 2 * u 2) = 0 := by
      linear_combination -m 0 * fu0 - m 1 * fu1 - m 2 * fu2 - b * hcmx
    exact (mul_eq_zero.mp hc).resolve_left hl_ne
  have hsum_v : m 0 * v 0 + m 1 * v 1 + m 2 * v 2 = 0 := by
    have hc : l * (m 0 * v 0 + m 1 * v 1 + m 2 * v 2) = 0 := by
      linear_combination -m 0 * fv0 - m 1 * fv1 - m 2 * fv2 - b * hcmy
    exact (mul_eq_zero.mp hc).resolve_left hl_ne
  rw [hw02, hl_eq] at fu0 fv0
  rw [hw12, hl_eq] at fu1 fv1
  have du0 : m 1 * d 0 1 * (x 1 - x 0) + m 2 * d 0 2 * (x 2 - x 0) = b * x 0 := by
    dsimp [M] at fu0; linear_combination fu0 - w 0 1 * hsum_u
  have dv0 : m 1 * d 0 1 * (y 1 - y 0) + m 2 * d 0 2 * (y 2 - y 0) = b * y 0 := by
    dsimp [M] at fv0; linear_combination fv0 - w 0 1 * hsum_v
  have du1 : m 0 * d 0 1 * (x 0 - x 1) + m 2 * d 1 2 * (x 2 - x 1) = b * x 1 := by
    dsimp [M] at fu1; linear_combination fu1 - w 0 1 * hsum_u
  have dv1 : m 0 * d 0 1 * (y 0 - y 1) + m 2 * d 1 2 * (y 2 - y 1) = b * y 1 := by
    dsimp [M] at fv1; linear_combination fv1 - w 0 1 * hsum_v
  obtain ⟨hd01_eq, hd02_eq, hd12_eq⟩ :=
    cramer_three h1.ne' h2.ne' hΔ_ne hcmx hcmy du0 dv0 du1 dv1
  have hsq_coords (i j : Fin 3) :
      ‖p j - p i‖ ^ 2 = (x j - x i) ^ 2 + (y j - y i) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    dsimp [x, y]; ring
  have hR01_sq : (x 1 - x 0) ^ 2 + (y 1 - y 0) ^ 2 = R ^ 2 := (hsq_coords 0 1).symm
  have hR02_sq : (x 2 - x 0) ^ 2 + (y 2 - y 0) ^ 2 = R ^ 2 := by
    rw [← hsq_coords 0 2, hR02]
  have hR12_sq : (x 2 - x 1) ^ 2 + (y 2 - y 1) ^ 2 = R ^ 2 := by
    rw [← hsq_coords 1 2, hR12]
  let s : ℝ := (R ^ 3 * b) / (3 * M)
  let u' := fun i : Fin 3 => u i - s * x i
  let v' := fun i : Fin 3 => v i - s * y i
  have hiso01 : (x 1 - x 0) * (u' 1 - u' 0) + (y 1 - y 0) * (v' 1 - v' 0) = 0 :=
    iso_edge hR01_pos.ne' hM_ne hd01_eq hR01_sq (hd 0 1 (by decide))
  have he02 := hd 0 2 (by decide)
  change ‖p 2 - p 0‖ ^ 2 * d 0 2 + 3 * (‖p 2 - p 0‖ ^ 3)⁻¹ *
    ((x 2 - x 0) * (u 2 - u 0) + (y 2 - y 0) * (v 2 - v 0)) = 0 at he02
  rw [hR02] at he02
  have hiso02 : (x 2 - x 0) * (u' 2 - u' 0) + (y 2 - y 0) * (v' 2 - v' 0) = 0 :=
    iso_edge hR01_pos.ne' hM_ne hd02_eq hR02_sq he02
  have he12 := hd 1 2 (by decide)
  change ‖p 2 - p 1‖ ^ 2 * d 1 2 + 3 * (‖p 2 - p 1‖ ^ 3)⁻¹ *
    ((x 2 - x 1) * (u 2 - u 1) + (y 2 - y 1) * (v 2 - v 1)) = 0 at he12
  rw [hR12] at he12
  have hiso12 : (x 2 - x 1) * (u' 2 - u' 1) + (y 2 - y 1) * (v' 2 - v' 1) = 0 :=
    iso_edge hR01_pos.ne' hM_ne hd12_eq hR12_sq he12
  have hsum_u' : m 0 * u' 0 + m 1 * u' 1 + m 2 * u' 2 = 0 := by
    dsimp [u']; linear_combination hsum_u - s * hcmx
  have hsum_v' : m 0 * v' 0 + m 1 * v' 1 + m 2 * v' 2 = 0 := by
    dsimp [v']; linear_combination hsum_v - s * hcmy
  obtain ⟨ω, hω⟩ := triangle_rigidity hM_ne hR01_pos.ne' hΔ_ne hcmx hcmy hR01_sq
    hiso01 hiso02 hiso12 hsum_u' hsum_v'
  have hs_zero : s = 0 := by
    have h := (hω a).1
    dsimp [u'] at h
    rw [hua, hxa, hya] at h
    linarith
  have hω_zero : ω = 0 := by
    have h := (hω a).2
    dsimp [v'] at h
    rw [hva, hxa, hya] at h
    linarith
  intro i
  have hi_u := (hω i).1
  have hi_v := (hω i).2
  dsimp [u', v'] at hi_u hi_v
  rw [hs_zero, hω_zero] at hi_u hi_v
  exact ⟨by linarith, by linarith⟩
