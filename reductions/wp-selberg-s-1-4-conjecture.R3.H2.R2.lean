import OMAReductions.R_wp_selberg_s_1_4_conjecture_R3
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Transfer an L² cusp form to the bounded Maass form version of Selberg.
-- H1 is supplied externally by Maass.selberg and MaassForm.sanLap in
-- https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank
-- H2 uses hyperbolic measure. H3 uses the Fourier ODE and sparse heights.
-- The Mathlib-only reduction does not assume an import from that project.

namespace OMA.R_wp_selberg_s_1_4_conjecture_R3_H2_R2

open MeasureTheory Filter CongruenceSubgroup UpperHalfPlane Set
open scoped MatrixGroups ContDiff Topology

/-- The bounded version. Vanishing is required at every base point for
every admissible cusp width. No hypothesis on an integral over a domain. -/
def H1 : Prop :=
  ∀ (N : ℕ), N ≠ 0 → ∀ (f : ℍ → ℂ) (a : ℝ), 0 < a → a < 1/4 →
    ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im} →
    (∀ γ ∈ Gamma N, ∀ z : ℍ, f (γ • z) = f z) →
    (∀ z : ℍ, -(z.im : ℂ)^2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = a * f z) →
    (∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C) →
    (∀ (g : SL(2, ℤ)) (h : ℕ), 0 < h → g * ModularGroup.T^h * g⁻¹ ∈ Gamma N →
      ∀ z : ℍ, ∫ x in (0 : ℝ)..h, f (g • (x +ᵥ z)) = 0) →
    f ≠ 0 → False

/-- For each translated cusp there are arbitrarily high horocycles with
controlled horizontal L² mass. There is no differential equation here. -/
def H2 : Prop :=
  ∀ (N : ℕ) (f : ℂ → ℂ), ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∀ g : SL(2, ℤ), IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖^2) ModularGroup.fd) →
    ∀ g : SL(2, ℤ), ∃ᶠ y : ℝ in atTop,
      (∫ x in (0 : ℝ)..N, ‖f ((g • ofComplex (x + y * Complex.I) : ℍ) : ℂ)‖^2) ≤ y^2

/-- A sparse sequence of such bounds suffices for global boundedness.
The spectral parameter is arbitrary and may even be complex. -/
def H3 : Prop :=
  ∀ (N : ℕ), N ≠ 0 → ∀ (f : ℍ → ℂ) (a : ℂ),
    ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im} →
    (∀ γ ∈ Gamma N, ∀ z : ℍ, f (γ • z) = f z) →
    (∀ z : ℍ, -(z.im : ℂ)^2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = a * f z) →
    (∀ g : SL(2, ℤ), ∀ y : ℝ, 0 < y →
      ∫ x in (0 : ℝ)..N, f (g • ofComplex (x + y * Complex.I)) = 0) →
    (∀ g : SL(2, ℤ), ∃ᶠ y : ℝ in atTop,
      (∫ x in (0 : ℝ)..N, ‖f (g • ofComplex (x + y * Complex.I))‖^2) ≤ y^2) →
    ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C

theorem all_widths {N : ℕ} (hN : N ≠ 0) {f : ℍ → ℂ} (hc : Continuous f)
    (hinv : ∀ γ ∈ Gamma N, ∀ z : ℍ, f (γ • z) = f z)
    (hcusp : ∀ g : SL(2, ℤ), ∀ y : ℝ, 0 < y →
      ∫ x in (0 : ℝ)..N, f (g • ofComplex (x + y * Complex.I)) = 0)
    (g : SL(2, ℤ)) (h : ℕ) (_ : 0 < h) (hg : g * ModularGroup.T^h * g⁻¹ ∈ Gamma N)
    (z : ℍ) : ∫ x in (0 : ℝ)..h, f (g • (x +ᵥ z)) = 0 := by
  let v (x : ℝ) := ofComplex (x + z.im * Complex.I)
  let P (x : ℝ) := f (g • v x)
  have hv (x : ℝ) : (v x : ℂ) = x + z.im * Complex.I := by
    unfold v
    rw [ofComplex_apply_of_im_pos (by simpa using z.im_pos)]
  have hvc : Continuous v := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def,hv]
    fun_prop
  have hp : Continuous P := hc.comp (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) |>.comp hvc)
  have per (k : ℕ) (hk : g * ModularGroup.T^k * g⁻¹ ∈ Gamma N) :
      Function.Periodic P (k:ℝ) := by
    intro x
    have he : v (x+k) = ModularGroup.T^k • v x := by
      have ht : ModularGroup.T^k • v x = (k:ℝ) +ᵥ v x := by
        simpa using modular_T_zpow_smul (v x) k
      rw [ht]
      ext1
      rw [coe_vadd,hv,hv]
      push_cast
      ring
    unfold P
    rw [he,← hinv _ hk (g • v x),smul_smul,smul_smul,inv_mul_cancel_right]
  have pN := per N ((Gamma_normal N).conj_mem _ (by
    simpa using ModularGroup_T_pow_mem_Gamma N N dvd_rfl) g)
  have ph := per h hg
  have hn := pN.intervalIntegral_add_zsmul_eq (h:ℤ) 0 hp.intervalIntegrable
  have hvh := ph.intervalIntegral_add_zsmul_eq (N:ℤ) 0 hp.intervalIntegrable
  have hn0 : (∫ x in (0:ℝ)..N, P x) = 0 := hcusp _ _ z.im_pos
  simp only [zero_add,hn0,smul_zero,zsmul_eq_mul,Int.cast_natCast] at hn hvh
  rw [mul_comm,hn] at hvh
  have hh := (mul_eq_zero.mp hvh.symm).resolve_left (Nat.cast_ne_zero.mpr hN)
  have ht (x : ℝ) : x +ᵥ z = v (x + z.re) := by
    ext1
    rw [coe_vadd,hv]
    push_cast
    rw [add_assoc,← coe_re,← coe_im,Complex.re_add_im]
  simp_rw [ht]
  change (∫ x in (0 : ℝ)..h, P (x + z.re)) = 0
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (h:ℝ),
    ph.intervalIntegral_add_eq _ 0,zero_add,hh]

theorem main : H1 → H2 → H3 → OMA.R_wp_selberg_s_1_4_conjecture_R3.H2 := by
  intro h1 h2 h3 N hN f a hp hs hn hi hL he hz
  by_contra! ha
  let F (z : ℍ) := f z
  have hr (w : ℂ) (hw : 0 < w.im) : (F ∘ ofComplex) w = f w := by
    simp only [Function.comp,F,ofComplex_apply_of_im_pos hw]
  have hF : ContDiffOn ℝ ∞ (F ∘ ofComplex) {z : ℂ | 0 < z.im} := hs.congr hr
  have hFc : Continuous F := hs.continuousOn.comp_continuous continuous_coe fun z => z.im_pos
  have hI : ∀ γ ∈ Gamma N, ∀ z : ℍ, F (γ • z) = F z := fun γ hγ => hi ⟨γ,hγ⟩
  have hE (z : ℍ) : -(z.im : ℂ)^2 * Laplacian.laplacian (F ∘ ofComplex) (z:ℂ) = a * F z := by
    have hv : (F ∘ ofComplex) =ᶠ[𝓝 (z:ℂ)] f :=
      ((isOpen_lt continuous_const Complex.continuous_im).eventually_mem z.im_pos).mono hr
    have he' := he z
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      (hv.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at he'
    simpa only [F,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_pow] using he'
  have hZ (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y) :
      (∫ x in (0 : ℝ)..N, F (g • ofComplex (x + y * Complex.I))) = 0 := by
    refine (intervalIntegral.integral_congr fun x _ => ?_).trans (hz g y hy)
    unfold F
    rw [ofComplex_apply_of_im_pos (by simpa using hy)]
    simp [UpperHalfPlane.specialLinearGroup_apply]
  have hb := h3 N hN F a hF hI hE hZ (h2 N f hs hL)
  apply h1 N hN F a hp ha hF hI hE hb (all_widths hN hFc hI hZ)
  obtain ⟨z,hz'⟩ := hn
  exact fun h => hz' (congrFun h z)

end OMA.R_wp_selberg_s_1_4_conjecture_R3_H2_R2
