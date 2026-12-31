import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H2

open Finset OMA.S_wpc_smale_6_central_configurations

private lemma cm_sum_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 1 ≤ n) (hcm : centreOfMass m p = 0) :
    ∑ k, m k • p k = 0 := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM : (∑ k, m k) ≠ 0 := (Finset.sum_pos (fun k _ => hm k) hne).ne'
  unfold centreOfMass at hcm
  have := congrArg ((∑ k, m k) • ·) hcm
  rw [smul_smul, mul_inv_cancel₀ hM, one_smul, smul_zero] at this
  exact this

private lemma cm_coords_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 1 ≤ n) (hcm : centreOfMass m p = 0) :
    (∑ i, m i * (p i).re = 0) ∧ (∑ i, m i * (p i).im = 0) := by
  have hsum := cm_sum_zero hm hn hcm
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.re_sum, Complex.im_sum, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_re,
    Complex.zero_im] at hre him
  exact ⟨hre, him⟩

private lemma norm_sq_eq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma rotated_line_dichotomy :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n → ∀ a : Fin n, ∀ p : Fin n → ℂ,
      IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 →
      (∃ i, 0 < (p i).im) →
      ∀ z : ℂ, z ≠ 0 →
        (∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
          (p i₁ * z).re ≠ 0 ∧ (p i₂ * z).re ≠ 0 ∧ (p i₃ * z).re ≠ 0) ∨
        (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ m i₁ = m i₂ ∧
          (p i₂ * z).re = -(p i₁ * z).re ∧ (p i₂ * z).im = (p i₁ * z).im ∧
          ∀ k, k ≠ i₁ → k ≠ i₂ → (p k * z).re = 0) := by
  classical
  rintro n m hm hn a p ⟨hinj, l, hl⟩ hcm ha ⟨ib, hib⟩ z hz
  let f : Fin n → ℝ := fun k => (p k * z).re
  have hsum_p := cm_sum_zero hm (by omega) hcm
  have hsum_f : ∑ k, m k * f k = 0 := by
    have hz_sum : (∑ k, m k • p k) * z = 0 := by rw [hsum_p, zero_mul]
    rw [Finset.sum_mul] at hz_sum
    have hre := congrArg Complex.re hz_sum
    simp only [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul, mul_assoc]
    simp [f, Complex.mul_re]
  have hnot_all_zero : ∃ k : Fin n, f k ≠ 0 := by
    by_contra! hall
    have ha0 : z.re = 0 := by
      have := hall a
      dsimp [f] at this
      rw [ha, one_mul] at this
      exact this
    have him_ne : z.im ≠ 0 := fun hzi => hz (Complex.ext ha0 hzi)
    have hb0 := hall ib
    dsimp [f] at hb0
    rw [Complex.mul_re, ha0, mul_zero, zero_sub, neg_eq_zero] at hb0
    exact (mul_ne_zero hib.ne' him_ne) hb0
  have hex_pos : ∃ i₁ : Fin n, 0 < f i₁ := by
    by_contra! hle
    have hall0 : ∀ k ∈ (univ : Finset (Fin n)), m k * f k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (hm k).le (hle k))).mp hsum_f
    obtain ⟨k, hk⟩ := hnot_all_zero
    exact hk ((mul_eq_zero.mp (hall0 k (mem_univ k))).resolve_left (hm k).ne')
  have hex_neg : ∃ i₂ : Fin n, f i₂ < 0 := by
    by_contra! hge
    have hall0 : ∀ k ∈ (univ : Finset (Fin n)), m k * f k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hm k).le (hge k))).mp hsum_f
    obtain ⟨k, hk⟩ := hnot_all_zero
    exact hk ((mul_eq_zero.mp (hall0 k (mem_univ k))).resolve_left (hm k).ne')
  obtain ⟨i₁, hi₁⟩ := hex_pos
  obtain ⟨i₂, hi₂⟩ := hex_neg
  have h12 : i₁ ≠ i₂ := fun h => by rw [h] at hi₁; linarith
  by_cases h3 : ∃ i₃ : Fin n, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ f i₃ ≠ 0
  · obtain ⟨i₃, h31, h32, hf3⟩ := h3
    exact Or.inl ⟨i₁, i₂, i₃, h12, h31.symm, h32.symm, hi₁.ne', hi₂.ne, hf3⟩
  · push Not at h3
    right
    have hm_f : m i₁ * f i₁ + m i₂ * f i₂ = 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i₁)] at hsum_f
      have h2mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨h12.symm, mem_univ i₂⟩
      rw [← Finset.add_sum_erase _ _ h2mem] at hsum_f
      have hrest0 : ∑ k ∈ (univ.erase i₁).erase i₂, m k * f k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk2 : k ≠ i₂ := (mem_erase.mp hk).1
        have hk1 : k ≠ i₁ := (mem_erase.mp (mem_erase.mp hk).2).1
        rw [h3 k hk1 hk2, mul_zero]
      linarith
    have hbisect : ∀ k : Fin n, k ≠ i₁ → k ≠ i₂ →
        (f i₁) ^ 2 + ((p i₁ * z).im - (p k * z).im) ^ 2 =
        (f i₂) ^ 2 + ((p i₂ * z).im - (p k * z).im) ^ 2 := by
      intro k hk1 hk2
      have hfk : f k = 0 := h3 k hk1 hk2
      have hlz := congrArg (fun w => (w * z).re) (hl k)
      rw [hcm, sub_zero, Finset.sum_mul, Complex.re_sum] at hlz
      have hrhs : (l • p k * z).re = 0 := by
        rw [Complex.real_smul, mul_assoc]
        have : ((l : ℂ) * (p k * z)).re = l * f k := by simp [f, Complex.mul_re]
        rw [this, hfk, mul_zero]
      rw [hrhs] at hlz
      have hterm_re (j : Fin n) :
          (((m j / ‖p j - p k‖ ^ 3) • (p j - p k)) * z).re =
          (m j / ‖p j - p k‖ ^ 3) * (f j - f k) := by
        rw [Complex.real_smul, mul_assoc, sub_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
      simp_rw [hterm_re, hfk, sub_zero] at hlz
      have h1mem : i₁ ∈ univ.erase k := mem_erase.mpr ⟨hk1.symm, mem_univ i₁⟩
      rw [← Finset.add_sum_erase _ _ h1mem] at hlz
      have h2mem : i₂ ∈ (univ.erase k).erase i₁ :=
        mem_erase.mpr ⟨h12.symm, mem_erase.mpr ⟨hk2.symm, mem_univ i₂⟩⟩
      rw [← Finset.add_sum_erase _ _ h2mem] at hlz
      have hrest0 : ∑ j ∈ ((univ.erase k).erase i₁).erase i₂,
          (m j / ‖p j - p k‖ ^ 3) * f j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj2 : j ≠ i₂ := (mem_erase.mp hj).1
        have hj1 : j ≠ i₁ := (mem_erase.mp (mem_erase.mp hj).2).1
        rw [h3 j hj1 hj2, mul_zero]
      rw [hrest0, add_zero] at hlz
      have hprod_pos : 0 < m i₁ * f i₁ := mul_pos (hm i₁) hi₁
      have hdiff0 : m i₁ * f i₁ * ((‖p i₁ - p k‖ ^ 3)⁻¹ - (‖p i₂ - p k‖ ^ 3)⁻¹) = 0 := by
        have : m i₂ * f i₂ = -(m i₁ * f i₁) := by linarith
        calc m i₁ * f i₁ * ((‖p i₁ - p k‖ ^ 3)⁻¹ - (‖p i₂ - p k‖ ^ 3)⁻¹)
            = m i₁ / ‖p i₁ - p k‖ ^ 3 * f i₁ + (m i₂ * f i₂) * (‖p i₂ - p k‖ ^ 3)⁻¹ := by
                rw [this]; ring
          _ = m i₁ / ‖p i₁ - p k‖ ^ 3 * f i₁ + m i₂ / ‖p i₂ - p k‖ ^ 3 * f i₂ := by ring
          _ = 0 := hlz
      have hinv_eq : (‖p i₁ - p k‖ ^ 3)⁻¹ = (‖p i₂ - p k‖ ^ 3)⁻¹ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left hprod_pos.ne')
      have hpow_eq : ‖p i₁ - p k‖ ^ 3 = ‖p i₂ - p k‖ ^ 3 := inv_injective hinv_eq
      have hnorm_eq : ‖p i₁ - p k‖ = ‖p i₂ - p k‖ := by
        rcases lt_trichotomy ‖p i₁ - p k‖ ‖p i₂ - p k‖ with hlt | hn_eq | hgt
        · exact absurd hpow_eq (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)).ne
        · exact hn_eq
        · exact absurd hpow_eq.symm (pow_lt_pow_left₀ hgt (norm_nonneg _) (by decide)).ne
      have hmul_eq : ‖(p i₁ - p k) * z‖ ^ 2 = ‖(p i₂ - p k) * z‖ ^ 2 := by
        rw [norm_mul, norm_mul, hnorm_eq]
      rw [norm_sq_eq_coords, norm_sq_eq_coords, sub_mul, sub_mul,
        Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im] at hmul_eq
      change (f i₁ - f k) ^ 2 + ((p i₁ * z).im - (p k * z).im) ^ 2 =
        (f i₂ - f k) ^ 2 + ((p i₂ * z).im - (p k * z).im) ^ 2 at hmul_eq
      rw [hfk, sub_zero, sub_zero] at hmul_eq
      exact hmul_eq
    let S : Finset (Fin n) := (univ.erase i₁).erase i₂
    have hcard : 3 ≤ S.card := by
      have h1 : (univ.erase i₁).card = n - 1 := by simp
      have h2mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨h12.symm, mem_univ i₂⟩
      have h2 : S.card = (univ.erase i₁).card - 1 := Finset.card_erase_of_mem h2mem
      omega
    obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hk1_1 : k₁ ≠ i₁ := (mem_erase.mp (mem_erase.mp hk₁).2).1
    have hk1_2 : k₁ ≠ i₂ := (mem_erase.mp hk₁).1
    have hk2_1 : k₂ ≠ i₁ := (mem_erase.mp (mem_erase.mp hk₂).2).1
    have hk2_2 : k₂ ≠ i₂ := (mem_erase.mp hk₂).1
    have hb1 := hbisect k₁ hk1_1 hk1_2
    have hb2 := hbisect k₂ hk2_1 hk2_2
    have hkim_ne : (p k₁ * z).im ≠ (p k₂ * z).im := fun him_eq => by
      have hre_eq : (p k₁ * z).re = (p k₂ * z).re :=
        (h3 k₁ hk1_1 hk1_2).trans (h3 k₂ hk2_1 hk2_2).symm
      exact hk12 (hinj (mul_right_cancel₀ hz (Complex.ext hre_eq him_eq)))
    have hprod_im : ((p i₁ * z).im - (p i₂ * z).im) * ((p k₁ * z).im - (p k₂ * z).im) = 0 := by
      linarith
    have him12 : (p i₂ * z).im = (p i₁ * z).im := by
      have := (mul_eq_zero.mp hprod_im).resolve_right (sub_ne_zero.mpr hkim_ne)
      linarith
    have hf_sq : (f i₁) ^ 2 = (f i₂) ^ 2 := by
      rw [him12] at hb1; linarith
    have hre12 : f i₂ = -f i₁ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf_sq with heq | hneg
      · linarith
      · linarith
    have hm12 : m i₁ = m i₂ := by
      rw [hre12] at hm_f
      have : (m i₁ - m i₂) * f i₁ = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hi₁.ne'
      linarith
    exact ⟨i₁, i₂, h12, hm12, hre12, him12, h3⟩

lemma noncollinear_isometric_rigidity :
    ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n → ∀ (a : Fin n) (p : Fin n → ℂ),
      centreOfMass m p = 0 → p a = 1 → (∃ i, 0 < (p i).im) →
      ∀ u v : Fin n → ℝ,
        ∑ i, m i * u i = 0 → ∑ i, m i * v i = 0 →
        ∑ i, m i * (-(p i).im * u i + (p i).re * v i) = 0 →
        (∀ i j, ((p j).re - (p i).re) * (u j - u i) + ((p j).im - (p i).im) * (v j - v i) = 0) →
        ∀ i, u i = 0 ∧ v i = 0 := by
  intro n m hm hn a p hcm ha ⟨b, hyb⟩ u v hsu hsv hrot hiso
  let x : Fin n → ℝ := fun i => (p i).re
  let y : Fin n → ℝ := fun i => (p i).im
  obtain ⟨hcmx, hcmy⟩ := cm_coords_zero hm (by omega) hcm
  have hxa : x a = 1 := by dsimp [x]; rw [ha, Complex.one_re]
  have hya : y a = 0 := by dsimp [y]; rw [ha, Complex.one_im]
  have hne_univ : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM_pos : 0 < ∑ k, m k := Finset.sum_pos (fun k _ => hm k) hne_univ
  have hM_ne : (∑ k, m k) ≠ 0 := hM_pos.ne'
  have hex_c : ∃ c : Fin n, (x b - 1) * y c - y b * (x c - 1) ≠ 0 := by
    by_contra! hcol
    have hsum_col : ∑ i, m i * ((x b - 1) * y i - y b * (x i - 1)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hcol i, mul_zero]
    have hexp : (∑ i, m i * ((x b - 1) * y i - y b * (x i - 1))) =
        (x b - 1) * (∑ i, m i * y i) - y b * (∑ i, m i * x i) + y b * (∑ i, m i) := by
      have : ∀ i : Fin n, m i * ((x b - 1) * y i - y b * (x i - 1)) =
          (x b - 1) * (m i * y i) - y b * (m i * x i) + y b * m i := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hcmx, hcmy] at hsum_col
    have hpos : 0 < y b * (∑ i, m i) := mul_pos hyb hM_pos
    linarith
  obtain ⟨c, hΔ⟩ := hex_c
  let D : ℝ := (x b - 1) ^ 2 + y b ^ 2
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hyb)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let ω : ℝ := (-y b * (u b - u a) + (x b - 1) * (v b - v a)) / D
  let U : Fin n → ℝ := fun i => (u i - u a) + ω * y i
  let V : Fin n → ℝ := fun i => (v i - v a) - ω * (x i - 1)
  have hUa : U a = 0 := by dsimp [U]; rw [hya]; ring
  have hVa : V a = 0 := by dsimp [V]; rw [hxa]; ring
  have hiso_UV (i j : Fin n) :
      (x j - x i) * (U j - U i) + (y j - y i) * (V j - V i) = 0 := by
    have h0 : (x j - x i) * (u j - u i) + (y j - y i) * (v j - v i) = 0 := hiso i j
    dsimp [U, V]
    linear_combination h0
  have hUb_dot : (x b - 1) * U b + y b * V b = 0 := by
    have h := hiso_UV a b
    rw [hxa, hya, hUa, hVa] at h
    linarith
  have hUb_orth : -y b * U b + (x b - 1) * V b = 0 := by
    have hωD : ω * D = -y b * (u b - u a) + (x b - 1) * (v b - v a) :=
      div_mul_cancel₀ _ hD_ne
    have hmul0 : D * (-y b * U b + (x b - 1) * V b) = 0 := by
      dsimp only [U, V, D]
      linear_combination (-(y b ^ 2) - (x b - 1) ^ 2) * hωD
    exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
  have hUb : U b = 0 := by
    have : D * U b = (x b - 1) * ((x b - 1) * U b + y b * V b) - y b * (-y b * U b + (x b - 1) * V b) := by
      dsimp [D]; ring
    rw [hUb_dot, hUb_orth] at this
    have h0 : D * U b = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hD_ne
  have hVb : V b = 0 := by
    have : D * V b = y b * ((x b - 1) * U b + y b * V b) + (x b - 1) * (-y b * U b + (x b - 1) * V b) := by
      dsimp [D]; ring
    rw [hUb_dot, hUb_orth] at this
    have h0 : D * V b = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hD_ne
  have hUc_a : (x c - 1) * U c + y c * V c = 0 := by
    have h := hiso_UV a c
    rw [hxa, hya, hUa, hVa] at h
    linarith
  have hUc_b : (x b - 1) * U c + y b * V c = 0 := by
    have h := hiso_UV b c
    rw [hUb, hVb] at h
    linarith
  have hUc : U c = 0 := by
    have : ((x b - 1) * y c - y b * (x c - 1)) * U c =
        y c * ((x b - 1) * U c + y b * V c) - y b * ((x c - 1) * U c + y c * V c) := by ring
    rw [hUc_b, hUc_a] at this
    have h0 : ((x b - 1) * y c - y b * (x c - 1)) * U c = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hΔ
  have hVc : V c = 0 := by
    have : ((x b - 1) * y c - y b * (x c - 1)) * V c =
        (x b - 1) * ((x c - 1) * U c + y c * V c) - (x c - 1) * ((x b - 1) * U c + y b * V c) := by ring
    rw [hUc_b, hUc_a] at this
    have h0 : ((x b - 1) * y c - y b * (x c - 1)) * V c = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hΔ
  have hUV_zero (i : Fin n) : U i = 0 ∧ V i = 0 := by
    have hia : (x i - 1) * U i + y i * V i = 0 := by
      have h := hiso_UV a i
      rw [hxa, hya, hUa, hVa] at h
      linarith
    have hib : (x b - 1) * U i + y b * V i = 0 := by
      have h := hiso_UV b i
      rw [hUb, hVb] at h
      linarith
    have hic : (x c - 1) * U i + y c * V i = 0 := by
      have h := hiso_UV c i
      rw [hUc, hVc] at h
      linarith
    have hUi : ((x b - 1) * y c - y b * (x c - 1)) * U i = 0 := by
      have : ((x b - 1) * y c - y b * (x c - 1)) * U i =
          y c * ((x b - 1) * U i + y b * V i) - y b * ((x c - 1) * U i + y c * V i) := by ring
      rw [hib, hic] at this; linarith
    have hVi : ((x b - 1) * y c - y b * (x c - 1)) * V i = 0 := by
      have : ((x b - 1) * y c - y b * (x c - 1)) * V i =
          (x b - 1) * ((x c - 1) * U i + y c * V i) - (x c - 1) * ((x b - 1) * U i + y b * V i) := by ring
      rw [hib, hic] at this; linarith
    exact ⟨(mul_eq_zero.mp hUi).resolve_left hΔ, (mul_eq_zero.mp hVi).resolve_left hΔ⟩
  have hu_eq (i : Fin n) : u i = u a - ω * y i := by
    have := (hUV_zero i).1; dsimp [U] at this; linarith
  have hv_eq (i : Fin n) : v i = (v a - ω) + ω * x i := by
    have := (hUV_zero i).2; dsimp [V] at this; linarith
  have hua0 : u a = 0 := by
    have hrew : ∑ i, m i * u i = ∑ i, m i * (u a - ω * y i) :=
      Finset.sum_congr rfl fun i _ => by rw [hu_eq i]
    have : ∑ i, m i * u i = u a * (∑ i, m i) - ω * (∑ i, m i * y i) := by
      rw [hrew]
      have h1 : ∀ i, m i * (u a - ω * y i) = u a * m i - ω * (m i * y i) := fun i => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsu, hcmy, mul_zero, sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hM_ne
  have hva_ω : v a - ω = 0 := by
    have hrew : ∑ i, m i * v i = ∑ i, m i * ((v a - ω) + ω * x i) :=
      Finset.sum_congr rfl fun i _ => by rw [hv_eq i]
    have : ∑ i, m i * v i = (v a - ω) * (∑ i, m i) + ω * (∑ i, m i * x i) := by
      rw [hrew]
      have h1 : ∀ i, m i * ((v a - ω) + ω * x i) = (v a - ω) * m i + ω * (m i * x i) := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsv, hcmx, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hM_ne
  have hI_pos : 0 < ∑ i, m i * (x i ^ 2 + y i ^ 2) := by
    have ha_pos : 0 < m a * (x a ^ 2 + y a ^ 2) := by rw [hxa, hya]; linarith [hm a]
    exact lt_of_lt_of_le ha_pos (Finset.single_le_sum
      (fun i _ => mul_nonneg (hm i).le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_univ a))
  have hω0 : ω = 0 := by
    have hrot' : ∑ i, m i * (-y i * u i + x i * v i) = 0 := hrot
    have : (∑ i, m i * (-y i * u i + x i * v i)) = ω * (∑ i, m i * (x i ^ 2 + y i ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu_eq i, hv_eq i, hua0, hva_ω]
      ring
    rw [hrot'] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hI_pos.ne'
  intro i
  refine ⟨?_, ?_⟩
  · rw [hu_eq i, hua0, hω0]; ring
  · rw [hv_eq i, hva_ω, hω0]; ring

end OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  ⟨OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H2.rotated_line_dichotomy,
   OMA.P_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1_H3_R1_H3_R1_H2.noncollinear_isometric_rigidity⟩
