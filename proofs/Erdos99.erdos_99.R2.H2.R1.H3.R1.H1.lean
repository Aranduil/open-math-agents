import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1_H3_R1
import Mathlib

namespace OMA.Proof_Erdos99_R2_H2_R1_H3_R1_H1

open EuclideanGeometry Metric Finset
open scoped InnerProductSpace Classical

private abbrev det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private noncomputable def rot90 (u : ℝ²) : ℝ² := WithLp.toLp 2 ![-u 1, u 0]

private def toC (u : ℝ²) : ℂ := ⟨u 0, u 1⟩

private noncomputable def angDiff (z w : ℝ²) : ℝ := (toC w / toC z).arg

private lemma inner_eq_coords (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_coords (u : ℝ²) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

private lemma inner_rot90_right (u v : ℝ²) :
    inner ℝ v (rot90 u) = det2 u v := by
  rw [inner_eq_coords]
  change v 0 * (-u 1) + v 1 * u 0 = u 0 * v 1 - u 1 * v 0
  ring

private lemma inner_rot90_left (u v : ℝ²) :
    inner ℝ (rot90 u) v = det2 u v := by
  rw [real_inner_comm, inner_rot90_right]

private lemma toC_ne_zero {u : ℝ²} (hu : u ≠ 0) : toC u ≠ 0 := by
  intro h
  apply hu
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma toC_normSq (u : ℝ²) : Complex.normSq (toC u) = ‖u‖ ^ 2 := by
  simp only [toC, Complex.normSq_mk, norm_sq_eq_coords]
  ring

private lemma toC_div_re (z u : ℝ²) :
    (toC z / toC u).re = inner ℝ z u / ‖u‖ ^ 2 := by
  rw [Complex.div_re, toC_normSq, inner_eq_coords]
  simp only [toC]
  ring

private lemma toC_div_im (z w : ℝ²) :
    (toC w / toC z).im = det2 z w / ‖z‖ ^ 2 := by
  rw [Complex.div_im, toC_normSq, det2]
  simp only [toC]
  ring

private lemma det2_neg_implies_angDiff_neg {z w : ℝ²} (h : det2 z w < 0) :
    angDiff z w < 0 := by
  have hz0 : z ≠ 0 := by
    intro hz
    subst hz
    simp [det2] at h
  have hnorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have him : (toC w / toC z).im < 0 := by
    rw [toC_div_im]
    exact div_neg_of_neg_of_pos h hnorm
  exact Complex.arg_neg_iff.mpr him

private lemma angDiff_eq_sub_of_halfplane {u z₁ z₂ : ℝ²}
    (h₁ : 0 < inner ℝ z₁ u) (h₂ : 0 < inner ℝ z₂ u) :
    angDiff z₁ z₂ = (toC z₂ / toC u).arg - (toC z₁ / toC u).arg := by
  have hu0 : u ≠ 0 := by
    intro hu
    subst hu
    simp at h₁
  have hcu : toC u ≠ 0 := toC_ne_zero hu0
  have hun : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  let ζ₁ : ℂ := toC z₁ / toC u
  let ζ₂ : ℂ := toC z₂ / toC u
  have hre₁ : 0 < ζ₁.re := by
    dsimp only [ζ₁]
    rw [toC_div_re]
    exact div_pos h₁ hun
  have hre₂ : 0 < ζ₂.re := by
    dsimp only [ζ₂]
    rw [toC_div_re]
    exact div_pos h₂ hun
  have hζ₁0 : ζ₁ ≠ 0 := fun h => by rw [h] at hre₁; simp at hre₁
  have hζ₂0 : ζ₂ ≠ 0 := fun h => by rw [h] at hre₂; simp at hre₂
  have ha₁ : |ζ₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre₁)
  have ha₂ : |ζ₂.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre₂)
  rw [abs_lt] at ha₁ ha₂
  have hdiv_eq : toC z₂ / toC z₁ = ζ₂ / ζ₁ := by
    dsimp only [ζ₁, ζ₂]
    rw [div_div_div_cancel_right₀ hcu]
  have hpolar : ζ₂ / ζ₁ = ((‖ζ₂‖ / ‖ζ₁‖ : ℝ) : ℂ) * Complex.exp ((ζ₂.arg - ζ₁.arg : ℝ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ₁
    have h2 := Complex.norm_mul_exp_arg_mul_I ζ₂
    have hn1 : (‖ζ₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ₁0)
    conv_lhs => rw [← h1, ← h2]
    push_cast
    rw [mul_div_mul_comm, ← Complex.exp_sub]
    congr 1
    ring
  have hrpos : 0 < ‖ζ₂‖ / ‖ζ₁‖ :=
    div_pos (norm_pos_iff.mpr hζ₂0) (norm_pos_iff.mpr hζ₁0)
  dsimp only [angDiff]
  rw [hdiv_eq, hpolar, Complex.arg_real_mul _ hrpos, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]

private lemma angDiff_antisymm_of_halfplane {u z₁ z₂ : ℝ²}
    (h₁ : 0 < inner ℝ z₁ u) (h₂ : 0 < inner ℝ z₂ u) :
    angDiff z₂ z₁ = -angDiff z₁ z₂ := by
  rw [angDiff_eq_sub_of_halfplane h₂ h₁, angDiff_eq_sub_of_halfplane h₁ h₂]
  ring

private lemma cell_angDiff_sum_zero {u z₀₀ z₁₀ z₁₁ z₀₁ : ℝ²}
    (h00 : 0 < inner ℝ z₀₀ u) (h10 : 0 < inner ℝ z₁₀ u)
    (h11 : 0 < inner ℝ z₁₁ u) (h01 : 0 < inner ℝ z₀₁ u) :
    (angDiff z₀₀ z₁₀ - angDiff z₀₁ z₁₁) + (angDiff z₁₀ z₁₁ - angDiff z₀₀ z₀₁) = 0 := by
  rw [angDiff_eq_sub_of_halfplane h00 h10, angDiff_eq_sub_of_halfplane h01 h11,
    angDiff_eq_sub_of_halfplane h10 h11, angDiff_eq_sub_of_halfplane h00 h01]
  ring

/-- Two disjoint line segments in `ℝ²` have Minkowski difference contained in an open half-plane. -/
private lemma disjoint_segments_halfplane {p₀ p₁ q₀ q₁ : ℝ²}
    (hdisj : Disjoint (segment ℝ p₀ p₁) (segment ℝ q₀ q₁)) :
    ∃ u : ℝ², 0 < inner ℝ (p₀ - q₀) u ∧ 0 < inner ℝ (p₁ - q₀) u ∧
      0 < inner ℝ (p₁ - q₁) u ∧ 0 < inner ℝ (p₀ - q₁) u := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let φ : ℝ × ℝ → ℝ² := fun t =>
    ((1 - t.1) • p₀ + t.1 • p₁) - ((1 - t.2) • q₀ + t.2 • q₁)
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    fun_prop
  obtain ⟨t₀, ht₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne
    (continuous_norm.pow 2 |>.comp hφ_cont).continuousOn
  let u : ℝ² := φ t₀
  have hφ_ne : ∀ t ∈ S, φ t ≠ 0 := by
    intro t ht hzero
    have hmem1 : (1 - t.1) • p₀ + t.1 • p₁ ∈ segment ℝ p₀ p₁ :=
      ⟨1 - t.1, t.1, by linarith [ht.1.2], ht.1.1, by ring, rfl⟩
    have hmem2 : (1 - t.2) • q₀ + t.2 • q₁ ∈ segment ℝ q₀ q₁ :=
      ⟨1 - t.2, t.2, by linarith [ht.2.2], ht.2.1, by ring, rfl⟩
    have heq : (1 - t.1) • p₀ + t.1 • p₁ = (1 - t.2) • q₀ + t.2 • q₁ := sub_eq_zero.mp hzero
    exact Set.disjoint_left.mp hdisj hmem1 (heq ▸ hmem2)
  have hu0 : u ≠ 0 := hφ_ne t₀ ht₀S
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hinner_pos : ∀ t ∈ S, 0 < inner ℝ (φ t) u := by
    intro t ht
    have hge : ‖u‖ ^ 2 ≤ inner ℝ (φ t) u := by
      by_contra hlt
      push Not at hlt
      set d : ℝ² := φ t - u
      have hdu : inner ℝ d u < 0 := by
        dsimp only [d]
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
        linarith
      let s : ℝ := min 1 (-inner ℝ d u / (‖d‖ ^ 2 + 1))
      have hs_pos : 0 < s := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
      have hs_le : s ≤ 1 := min_le_left _ _
      have hs_le2 : s ≤ -inner ℝ d u / (‖d‖ ^ 2 + 1) := min_le_right _ _
      let t' : ℝ × ℝ := ((1 - s) * t₀.1 + s * t.1, (1 - s) * t₀.2 + s * t.2)
      have ht'S : t' ∈ S := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · nlinarith [ht₀S.1.1, ht.1.1]
        · nlinarith [ht₀S.1.2, ht.1.2]
        · nlinarith [ht₀S.2.1, ht.2.1]
        · nlinarith [ht₀S.2.2, ht.2.2]
      have hφt' : φ t' = u + s • d := by
        ext i
        dsimp only [φ, u, d, t']
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hle_min : ‖u‖ ^ 2 ≤ ‖φ t'‖ ^ 2 := hmin ht'S
      rw [hφt', norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le,
        inner_smul_right, real_inner_comm d u] at hle_min
      have hsq : s * (‖d‖ ^ 2 + 1) ≤ -inner ℝ d u := (le_div_iff₀ (by positivity)).mp hs_le2
      have hstrict : 2 * s * inner ℝ d u + s ^ 2 * ‖d‖ ^ 2 < 0 := by
        nlinarith [sq_nonneg ‖d‖]
      nlinarith
    linarith
  have h00 : (0, 0) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h10 : (1, 0) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h11 : (1, 1) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have h01 : (0, 1) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · simpa [φ] using hinner_pos (0, 0) h00
  · simpa [φ] using hinner_pos (1, 0) h10
  · simpa [φ] using hinner_pos (1, 1) h11
  · simpa [φ] using hinner_pos (0, 1) h01

/-- Every endpoint of a diameter segment has a strict outward normal separating it from `X`. -/
private lemma strict_support_diam {X : Finset ℝ²} {p q x : ℝ²}
    (hq : q ∈ X) (hx : x ∈ X) (hD : dist p q = diam (X : Set ℝ²)) (hxp : x ≠ p) :
    inner ℝ (x - p) (p - q) < 0 := by
  have hle : dist x q ≤ dist p q := hD ▸ dist_le_diam_of_mem X.finite_toSet.isBounded hx hq
  have hsq : ‖x - q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hle 2
  have hexp : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * inner ℝ (x - p) (p - q) + ‖p - q‖ ^ 2 := by
    have : x - q = (x - p) + (p - q) := by abel
    rw [this, norm_add_sq_real]
  have hpos : 0 < ‖x - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxp))
  linarith

/-- Any three distinct diameter endpoints in `X` are non-collinear (`det2 ≠ 0`). -/
private lemma det2_ne_zero_of_three_diam {X : Finset ℝ²} {a b c : ℝ²}
    (haX : a ∈ X) (hbX : b ∈ X) (hcX : c ∈ X)
    (haD : ∃ q ∈ X, dist a q = diam (X : Set ℝ²))
    (hbD : ∃ q ∈ X, dist b q = diam (X : Set ℝ²))
    (hcD : ∃ q ∈ X, dist c q = diam (X : Set ℝ²))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det2 (b - a) (c - a) ≠ 0 := by
  intro hdet
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hex_t : ∃ t : ℝ, c - a = t • (b - a) := by
    by_cases h0 : (b - a) 0 ≠ 0
    · refine ⟨(c - a) 0 / (b - a) 0, ?_⟩
      ext i
      fin_cases i
      · change (c - a) 0 = (c - a) 0 / (b - a) 0 * (b - a) 0
        exact (div_mul_cancel₀ _ h0).symm
      · change (c - a) 1 = (c - a) 0 / (b - a) 0 * (b - a) 1
        dsimp only [det2] at hdet
        field_simp [h0]
        linarith
    · push Not at h0
      have h1 : (b - a) 1 ≠ 0 := by
        intro h1
        apply hba_ne
        ext i; fin_cases i <;> assumption
      refine ⟨(c - a) 1 / (b - a) 1, ?_⟩
      ext i
      fin_cases i
      · change (c - a) 0 = (c - a) 1 / (b - a) 1 * (b - a) 0
        dsimp only [det2] at hdet
        rw [h0] at hdet ⊢
        have hc0 : (c - a) 0 = 0 := by
          have : (b - a) 1 * (c - a) 0 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left h1
        simp [hc0]
      · change (c - a) 1 = (c - a) 1 / (b - a) 1 * (b - a) 1
        exact (div_mul_cancel₀ _ h1).symm
  obtain ⟨t, ht⟩ := hex_t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · obtain ⟨qa, hqaX, hqaD⟩ := haD
    have h1 := strict_support_diam hqaX hbX hqaD hab.symm
    have h2 := strict_support_diam hqaX hcX hqaD hac.symm
    rw [ht, inner_smul_left] at h2
    simp only [conj_trivial] at h2
    nlinarith
  · simp at ht
    exact hac (sub_eq_zero.mp ht).symm
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · obtain ⟨qc, hqcX, hqcD⟩ := hcD
      have h1 := strict_support_diam hqcX haX hqcD hac
      have h2 := strict_support_diam hqcX hbX hqcD hbc
      have hcomb : (1 - t) • (a - c) + t • (b - c) = 0 := by
        ext i
        have hi := congrArg (fun z : ℝ² => z i) ht
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] at hi ⊢
        linarith
      have h0 : inner ℝ ((1 - t) • (a - c) + t • (b - c)) (c - qc) = 0 := by
        rw [hcomb, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left] at h0
      simp only [conj_trivial] at h0
      nlinarith
    · simp only [one_smul] at ht
      exact hbc (sub_left_inj.mp ht).symm
    · obtain ⟨qb, hqbX, hqbD⟩ := hbD
      have h1 := strict_support_diam hqbX haX hqbD hab
      have h2 := strict_support_diam hqbX hcX hqbD hbc.symm
      have hcomb : (t - 1) • (a - b) + (c - b) = 0 := by
        ext i
        have hi := congrArg (fun z : ℝ² => z i) ht
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] at hi ⊢
        linarith
      have h0 : inner ℝ ((t - 1) • (a - b) + (c - b)) (b - qb) = 0 := by
        rw [hcomb, inner_zero_left]
      rw [inner_add_left, inner_smul_left] at h0
      simp only [conj_trivial] at h0
      nlinarith

/-- Strict triangle inequality in `ℝ²` for non-collinear vectors (`det2 ≠ 0`). -/
private lemma norm_add_lt_of_det2_ne_zero {u v : ℝ²} (h : det2 u v ≠ 0) :
    ‖u + v‖ < ‖u‖ + ‖v‖ := by
  have hlag : inner ℝ u v ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]
    ring
  have hd_pos : 0 < det2 u v ^ 2 := sq_pos_of_ne_zero h
  have hlt_sq : inner ℝ u v ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by nlinarith
  have hlt_in : inner ℝ u v < ‖u‖ * ‖v‖ := by
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
    nlinarith
  have hsq : ‖u + v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by
    rw [norm_add_sq_real]
    nlinarith
  nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

/-- Hopf-Pannwitz non-crossing for diameters on a convexly ordered quadruple:
opposite sides of a strictly convex quadrilateral cannot both have length `D`. -/
private lemma diam_cannot_be_opposite_sides {X : Finset ℝ²} {a b c d : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h1 : 0 < det2 (b - a) (c - a)) (h2 : 0 < det2 (b - a) (d - a))
    (h3 : 0 < det2 (c - a) (d - a)) (h4 : 0 < det2 (c - b) (d - b))
    (hab : dist a b = diam (X : Set ℝ²)) (hcd : dist c d = diam (X : Set ℝ²)) : False := by
  let D := diam (X : Set ℝ²)
  let Δ := det2 (c - a) (d - a) + det2 (b - a) (c - a)
  have hΔ_pos : 0 < Δ := by linarith
  let t : ℝ := det2 (b - a) (d - a) / Δ
  let s : ℝ := det2 (b - a) (c - a) / Δ
  have ht_pos : 0 < t := div_pos h2 hΔ_pos
  have hs_pos : 0 < s := div_pos h1 hΔ_pos
  have hident_Δ : det2 (c - a) (d - a) + det2 (b - a) (c - a) - det2 (b - a) (d - a) =
      det2 (c - b) (d - b) := by
    dsimp only [det2]
    simp only [PiLp.sub_apply]
    ring
  have ht_lt : t < 1 := (div_lt_one hΔ_pos).mpr (by linarith)
  have hs_lt : s < 1 := (div_lt_one hΔ_pos).mpr (by linarith)
  let x : ℝ² := a + t • (c - a)
  have hx_eq : x = b + s • (d - b) := by
    have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
    ext i
    apply mul_right_cancel₀ hΔ_ne
    fin_cases i
    · change x 0 * Δ = (b + s • (d - b)) 0 * Δ
      simp only [x, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
        mul_right_comm _ _ Δ]
      dsimp only [t, s]
      rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
      dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
    · change x 1 * Δ = (b + s • (d - b)) 1 * Δ
      simp only [x, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
        mul_right_comm _ _ Δ]
      dsimp only [t, s]
      rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
      dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
  have hax : x - a = t • (c - a) := by dsimp only [x]; abel
  have hxc : c - x = (1 - t) • (c - a) := by
    ext i; dsimp only [x]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hbx : x - b = s • (d - b) := by rw [hx_eq]; abel
  have hxd : d - x = (1 - s) • (d - b) := by
    ext i; rw [hx_eq]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet_ab : det2 (a - x) (x - b) ≠ 0 := by
    have hcalc : det2 (a - x) (x - b) = -t * s * det2 (c - a) (d - b) := by
      have ha' : a - x = (-t) • (c - a) := by rw [← neg_sub, hax, neg_smul]
      rw [ha', hbx]
      dsimp only [det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    have hdet_cd : det2 (c - a) (d - b) = Δ := by
      dsimp only [Δ, det2]
      simp only [PiLp.sub_apply]
      ring
    rw [hcalc, hdet_cd]
    nlinarith [mul_pos ht_pos hs_pos]
  have hdet_cd' : det2 (c - x) (x - d) ≠ 0 := by
    have hcalc : det2 (c - x) (x - d) = -(1 - t) * (1 - s) * det2 (c - a) (d - b) := by
      have hd' : x - d = (-(1 - s)) • (d - b) := by rw [← neg_sub, hxd, neg_smul]
      rw [hxc, hd']
      dsimp only [det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    have hdet_cd : det2 (c - a) (d - b) = Δ := by
      dsimp only [Δ, det2]
      simp only [PiLp.sub_apply]
      ring
    rw [hcalc, hdet_cd]
    have hpos : 0 < (1 - t) * (1 - s) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hlt1 : ‖a - b‖ < ‖a - x‖ + ‖x - b‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_lt_of_det2_ne_zero hdet_ab
  have hlt2 : ‖c - d‖ < ‖c - x‖ + ‖x - d‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_lt_of_det2_ne_zero hdet_cd'
  have hsum_ac : ‖a - x‖ + ‖c - x‖ = ‖c - a‖ := by
    rw [norm_sub_rev a x, hax, hxc, norm_smul, norm_smul,
      Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t)]
    ring
  have hsum_bd : ‖x - b‖ + ‖x - d‖ = ‖d - b‖ := by
    rw [norm_sub_rev x d, hbx, hxd, norm_smul, norm_smul,
      Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s)]
    ring
  have hac_le : ‖c - a‖ ≤ D := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem X.finite_toSet.isBounded hc ha
  have hbd_le : ‖d - b‖ ≤ D := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem X.finite_toSet.isBounded hd hb
  rw [dist_eq_norm] at hab hcd
  linarith

/-- Discrete 2D winding-number crossing lemma: two vertex-disjoint unit-segment walks connecting
alternating pairs `(a, b)` and `(c, d)` of strictly convex diameter endpoints must intersect. -/
private lemma no_crossing_walks {X : Finset ℝ²}
    (hdisj : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s))
    {a c b d : ℝ²}
    (haD : ∃ q ∈ X, dist a q = diam (X : Set ℝ²))
    (hcD : ∃ q ∈ X, dist c q = diam (X : Set ℝ²))
    (hbD : ∃ q ∈ X, dist b q = diam (X : Set ℝ²))
    (hdD : ∃ q ∈ X, dist d q = diam (X : Set ℝ²))
    (h1 : 0 < det2 (c - a) (b - a)) (h2 : 0 < det2 (b - c) (d - c))
    (h3 : 0 < det2 (b - a) (d - a)) (h4 : 0 < det2 (c - a) (d - a))
    {M N : ℕ} (p : ℕ → ℝ²) (q : ℕ → ℝ²)
    (hp0 : p 0 = a) (hpM : p M = b) (hq0 : q 0 = c) (hqN : q N = d)
    (hpX : ∀ r ≤ M, p r ∈ X) (hqX : ∀ s ≤ N, q s ∈ X)
    (hp_step : ∀ r < M, dist (p r) (p (r + 1)) = 1)
    (hq_step : ∀ s < N, dist (q s) (q (s + 1)) = 1)
    (hsep : ∀ r ≤ M, ∀ s ≤ N, p r ≠ q s) : False := by
  let F : ℕ → ℕ → ℝ² := fun r s => p r - q s
  have hcell : ∀ r < M, ∀ s < N,
      (angDiff (F r s) (F (r + 1) s) - angDiff (F r (s + 1)) (F (r + 1) (s + 1))) +
      (angDiff (F (r + 1) s) (F (r + 1) (s + 1)) - angDiff (F r s) (F r (s + 1))) = 0 := by
    intro r hr s hs
    have hseg : Disjoint (segment ℝ (p r) (p (r + 1))) (segment ℝ (q s) (q (s + 1))) :=
      hdisj (p r) (hpX r (by omega)) (p (r + 1)) (hpX (r + 1) (by omega))
        (q s) (hqX s (by omega)) (q (s + 1)) (hqX (s + 1) (by omega))
        (hp_step r hr) (hq_step s hs)
        (hsep r (by omega) s (by omega)) (hsep r (by omega) (s + 1) (by omega))
        (hsep (r + 1) (by omega) s (by omega)) (hsep (r + 1) (by omega) (s + 1) (by omega))
    obtain ⟨u, h00, h10, h11, h01⟩ := disjoint_segments_halfplane hseg
    exact cell_angDiff_sum_zero h00 h10 h11 h01
  have hgrid : (∑ r ∈ range M, angDiff (F r 0) (F (r + 1) 0)) -
      (∑ r ∈ range M, angDiff (F r N) (F (r + 1) N)) +
      ((∑ s ∈ range N, angDiff (F M s) (F M (s + 1))) -
      (∑ s ∈ range N, angDiff (F 0 s) (F 0 (s + 1)))) = 0 := by
    have hzero : ∑ r ∈ range M, ∑ s ∈ range N,
        ((angDiff (F r s) (F (r + 1) s) - angDiff (F r (s + 1)) (F (r + 1) (s + 1))) +
         (angDiff (F (r + 1) s) (F (r + 1) (s + 1)) - angDiff (F r s) (F r (s + 1)))) = 0 :=
      Finset.sum_eq_zero fun r hr =>
        Finset.sum_eq_zero fun s hs => hcell r (mem_range.mp hr) s (mem_range.mp hs)
    have hsplit : ∑ r ∈ range M, ∑ s ∈ range N,
        ((angDiff (F r s) (F (r + 1) s) - angDiff (F r (s + 1)) (F (r + 1) (s + 1))) +
         (angDiff (F (r + 1) s) (F (r + 1) (s + 1)) - angDiff (F r s) (F r (s + 1)))) =
        (∑ r ∈ range M, ∑ s ∈ range N,
          (angDiff (F r s) (F (r + 1) s) - angDiff (F r (s + 1)) (F (r + 1) (s + 1)))) +
        (∑ s ∈ range N, ∑ r ∈ range M,
          (angDiff (F (r + 1) s) (F (r + 1) (s + 1)) - angDiff (F r s) (F r (s + 1)))) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have htele1 : ∑ r ∈ range M, ∑ s ∈ range N,
        (angDiff (F r s) (F (r + 1) s) - angDiff (F r (s + 1)) (F (r + 1) (s + 1))) =
        (∑ r ∈ range M, angDiff (F r 0) (F (r + 1) 0)) -
        (∑ r ∈ range M, angDiff (F r N) (F (r + 1) N)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.sum_range_sub' (fun s => angDiff (F r s) (F (r + 1) s)) N
    have htele2 : ∑ s ∈ range N, ∑ r ∈ range M,
        (angDiff (F (r + 1) s) (F (r + 1) (s + 1)) - angDiff (F r s) (F r (s + 1))) =
        (∑ s ∈ range N, angDiff (F M s) (F M (s + 1))) -
        (∑ s ∈ range N, angDiff (F 0 s) (F 0 (s + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact Finset.sum_range_sub (fun r => angDiff (F r s) (F r (s + 1))) M
    rw [hsplit, htele1, htele2] at hzero
    exact hzero
  -- Collapse each of the 4 boundary sums using strict outward normals at c, d, b, a
  obtain ⟨qc, hqcX, hqcD⟩ := hcD
  obtain ⟨qd, hqdX, hqdD⟩ := hdD
  obtain ⟨qb, hqbX, hqbD⟩ := hbD
  obtain ⟨qa, hqaX, hqaD⟩ := haD
  have hbot_hp : ∀ r ≤ M, 0 < inner ℝ (F r 0) (qc - c) := by
    intro r hr
    have hne : p r ≠ c := hq0 ▸ hsep r hr 0 (Nat.zero_le N)
    have hlt := strict_support_diam hqcX (hpX r hr) hqcD hne
    have : inner ℝ (p r - c) (qc - c) = -inner ℝ (p r - c) (c - qc) := by
      rw [← inner_neg_right, neg_sub]
    dsimp only [F]
    rw [hq0, this]
    linarith
  have htop_hp : ∀ r ≤ M, 0 < inner ℝ (F r N) (qd - d) := by
    intro r hr
    have hne : p r ≠ d := hqN ▸ hsep r hr N le_rfl
    have hlt := strict_support_diam hqdX (hpX r hr) hqdD hne
    have : inner ℝ (p r - d) (qd - d) = -inner ℝ (p r - d) (d - qd) := by
      rw [← inner_neg_right, neg_sub]
    dsimp only [F]
    rw [hqN, this]
    linarith
  have hrgt_hp : ∀ s ≤ N, 0 < inner ℝ (F M s) (b - qb) := by
    intro s hs
    have hne : q s ≠ b := hpM ▸ (hsep M le_rfl s hs).symm
    have hlt := strict_support_diam hqbX (hqX s hs) hqbD hne
    have : inner ℝ (b - q s) (b - qb) = -inner ℝ (q s - b) (b - qb) := by
      rw [← inner_neg_left, neg_sub]
    dsimp only [F]
    rw [hpM, this]
    linarith
  have hlft_hp : ∀ s ≤ N, 0 < inner ℝ (F 0 s) (a - qa) := by
    intro s hs
    have hne : q s ≠ a := hp0 ▸ (hsep 0 (Nat.zero_le M) s hs).symm
    have hlt := strict_support_diam hqaX (hqX s hs) hqaD hne
    have : inner ℝ (a - q s) (a - qa) = -inner ℝ (q s - a) (a - qa) := by
      rw [← inner_neg_left, neg_sub]
    dsimp only [F]
    rw [hp0, this]
    linarith
  have hsum_bot : ∑ r ∈ range M, angDiff (F r 0) (F (r + 1) 0) = angDiff (a - c) (b - c) := by
    have hrew : ∑ r ∈ range M, angDiff (F r 0) (F (r + 1) 0) =
        ∑ r ∈ range M, ((toC (F (r + 1) 0) / toC (qc - c)).arg -
          (toC (F r 0) / toC (qc - c)).arg) :=
      Finset.sum_congr rfl fun r hr =>
        angDiff_eq_sub_of_halfplane (hbot_hp r (by have := mem_range.mp hr; omega))
          (hbot_hp (r + 1) (by have := mem_range.mp hr; omega))
    rw [hrew, Finset.sum_range_sub (fun r => (toC (F r 0) / toC (qc - c)).arg) M,
      ← angDiff_eq_sub_of_halfplane (hbot_hp 0 (Nat.zero_le M)) (hbot_hp M le_rfl)]
    simp only [F, hp0, hpM, hq0]
  have hsum_top : ∑ r ∈ range M, angDiff (F r N) (F (r + 1) N) = -angDiff (b - d) (a - d) := by
    have hrew : ∑ r ∈ range M, angDiff (F r N) (F (r + 1) N) =
        ∑ r ∈ range M, ((toC (F (r + 1) N) / toC (qd - d)).arg -
          (toC (F r N) / toC (qd - d)).arg) :=
      Finset.sum_congr rfl fun r hr =>
        angDiff_eq_sub_of_halfplane (htop_hp r (by have := mem_range.mp hr; omega))
          (htop_hp (r + 1) (by have := mem_range.mp hr; omega))
    rw [hrew, Finset.sum_range_sub (fun r => (toC (F r N) / toC (qd - d)).arg) M,
      ← angDiff_eq_sub_of_halfplane (htop_hp 0 (Nat.zero_le M)) (htop_hp M le_rfl),
      angDiff_antisymm_of_halfplane (htop_hp M le_rfl) (htop_hp 0 (Nat.zero_le M))]
    simp only [F, hp0, hpM, hqN]
  have hsum_rgt : ∑ s ∈ range N, angDiff (F M s) (F M (s + 1)) = angDiff (b - c) (b - d) := by
    have hrew : ∑ s ∈ range N, angDiff (F M s) (F M (s + 1)) =
        ∑ s ∈ range N, ((toC (F M (s + 1)) / toC (b - qb)).arg -
          (toC (F M s) / toC (b - qb)).arg) :=
      Finset.sum_congr rfl fun s hs =>
        angDiff_eq_sub_of_halfplane (hrgt_hp s (by have := mem_range.mp hs; omega))
          (hrgt_hp (s + 1) (by have := mem_range.mp hs; omega))
    rw [hrew, Finset.sum_range_sub (fun s => (toC (F M s) / toC (b - qb)).arg) N,
      ← angDiff_eq_sub_of_halfplane (hrgt_hp 0 (Nat.zero_le N)) (hrgt_hp N le_rfl)]
    simp only [F, hpM, hq0, hqN]
  have hsum_lft : ∑ s ∈ range N, angDiff (F 0 s) (F 0 (s + 1)) = -angDiff (a - d) (a - c) := by
    have hrew : ∑ s ∈ range N, angDiff (F 0 s) (F 0 (s + 1)) =
        ∑ s ∈ range N, ((toC (F 0 (s + 1)) / toC (a - qa)).arg -
          (toC (F 0 s) / toC (a - qa)).arg) :=
      Finset.sum_congr rfl fun s hs =>
        angDiff_eq_sub_of_halfplane (hlft_hp s (by have := mem_range.mp hs; omega))
          (hlft_hp (s + 1) (by have := mem_range.mp hs; omega))
    rw [hrew, Finset.sum_range_sub (fun s => (toC (F 0 s) / toC (a - qa)).arg) N,
      ← angDiff_eq_sub_of_halfplane (hlft_hp 0 (Nat.zero_le N)) (hlft_hp N le_rfl),
      angDiff_antisymm_of_halfplane (hlft_hp N le_rfl) (hlft_hp 0 (Nat.zero_le N))]
    simp only [F, hp0, hq0, hqN]
  rw [hsum_bot, hsum_top, hsum_rgt, hsum_lft] at hgrid
  have hneg1 : angDiff (a - c) (b - c) < 0 := by
    apply det2_neg_implies_angDiff_neg
    have : det2 (a - c) (b - c) = -det2 (c - a) (b - a) := by
      dsimp only [det2]; simp only [PiLp.sub_apply]; ring
    linarith
  have hneg2 : angDiff (b - c) (b - d) < 0 := by
    apply det2_neg_implies_angDiff_neg
    have : det2 (b - c) (b - d) = -det2 (b - c) (d - c) := by
      dsimp only [det2]; simp only [PiLp.sub_apply]; ring
    linarith
  have hneg3 : angDiff (b - d) (a - d) < 0 := by
    apply det2_neg_implies_angDiff_neg
    have : det2 (b - d) (a - d) = -det2 (b - a) (d - a) := by
      dsimp only [det2]; simp only [PiLp.sub_apply]; ring
    linarith
  have hneg4 : angDiff (a - d) (a - c) < 0 := by
    apply det2_neg_implies_angDiff_neg
    have : det2 (a - d) (a - c) = -det2 (c - a) (d - a) := by
      dsimp only [det2]; simp only [PiLp.sub_apply]; ring
    linarith
  linarith

/-- Strict counterclockwise convex ordering of the diameter endpoints `VD` starting at a chosen
base point `p₀ ∈ VD`. -/
private lemma convex_ccw_ordering {X : Finset ℝ²} (VD : Finset ℝ²)
    (hVD_sub : VD ⊆ X) (hVD_diam : ∀ p ∈ VD, ∃ q ∈ X, dist p q = diam (X : Set ℝ²))
    (hD_pos : 0 < diam (X : Set ℝ²))
    (p₀ : ℝ²) (hp₀ : p₀ ∈ VD) (hk3 : 3 ≤ VD.card) :
    ∃ v : Fin VD.card ≃ ↥VD, (v ⟨0, by omega⟩).1 = p₀ ∧
      ∀ i j l : Fin VD.card, i < j → j < l →
        0 < det2 ((v j).1 - (v i).1) ((v l).1 - (v i).1) := by
  obtain ⟨q₀, hq₀X, hq₀D⟩ := hVD_diam p₀ hp₀
  let u₀ : ℝ² := p₀ - q₀
  have hu₀_norm : ‖u₀‖ = diam (X : Set ℝ²) := by
    dsimp only [u₀]; rw [← dist_eq_norm]; exact hq₀D
  have hu₀_sq : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (hu₀_norm ▸ hD_pos)
  let R := VD.erase p₀
  have hR_card : R.card = VD.card - 1 := Finset.card_erase_of_mem hp₀
  let yC : ℝ² → ℝ := fun z => -inner ℝ (z - p₀) u₀
  let xC : ℝ² → ℝ := fun z => det2 u₀ (z - p₀)
  let slope : ℝ² → ℝ := fun z => -xC z / yC z
  have hyC_pos : ∀ z ∈ R, 0 < yC z := by
    intro z hz
    have hne : z ≠ p₀ := (Finset.mem_erase.mp hz).1
    have hzX : z ∈ X := hVD_sub (Finset.mem_erase.mp hz).2
    have := strict_support_diam hq₀X hzX hq₀D hne
    dsimp only [yC, u₀]
    linarith
  have hdet_slope : ∀ a ∈ R, ∀ b ∈ R,
      det2 (a - p₀) (b - p₀) * ‖u₀‖ ^ 2 = xC a * yC b - yC a * xC b := by
    intro a _ b _
    dsimp only [xC, yC, det2]
    rw [inner_eq_coords, inner_eq_coords, norm_sq_eq_coords]
    simp only [PiLp.sub_apply]
    ring
  let eR : Fin R.card ≃ ↥R := R.equivFin.symm
  let key : Fin R.card → ℝ := fun i => slope (eR i).1
  let τ : Equiv.Perm (Fin R.card) := Tuple.sort key
  let σ : Fin R.card ≃ ↥R := τ.trans eR
  have hσ_mono : Monotone (fun i : Fin R.card => slope (σ i).1) := Tuple.monotone_sort key
  have hσ_strict : ∀ i j : Fin R.card, i < j → 0 < det2 ((σ i).1 - p₀) ((σ j).1 - p₀) := by
    intro i j hij
    have hne : (σ i).1 ≠ (σ j).1 := fun h => hij.ne (σ.injective (Subtype.ext h))
    have hne0i : (σ i).1 ≠ p₀ := (Finset.mem_erase.mp (σ i).2).1
    have hne0j : (σ j).1 ≠ p₀ := (Finset.mem_erase.mp (σ j).2).1
    have hdet_ne : det2 ((σ i).1 - p₀) ((σ j).1 - p₀) ≠ 0 :=
      det2_ne_zero_of_three_diam (hVD_sub hp₀) (hVD_sub (Finset.mem_erase.mp (σ i).2).2)
        (hVD_sub (Finset.mem_erase.mp (σ j).2).2)
        ⟨q₀, hq₀X, hq₀D⟩ (hVD_diam _ (Finset.mem_erase.mp (σ i).2).2)
        (hVD_diam _ (Finset.mem_erase.mp (σ j).2).2) hne0i.symm hne0j.symm hne
    have hle : slope (σ i).1 ≤ slope (σ j).1 := hσ_mono hij.le
    have hyi : 0 < yC (σ i).1 := hyC_pos _ (σ i).2
    have hyj : 0 < yC (σ j).1 := hyC_pos _ (σ j).2
    have hcross_ge : 0 ≤ xC (σ i).1 * yC (σ j).1 - yC (σ i).1 * xC (σ j).1 := by
      dsimp only [slope] at hle
      rw [div_le_div_iff₀ hyi hyj] at hle
      linarith
    have heq := hdet_slope _ (σ i).2 _ (σ j).2
    have hge : 0 ≤ det2 ((σ i).1 - p₀) ((σ j).1 - p₀) := by nlinarith
    exact lt_of_le_of_ne hge hdet_ne.symm
  -- Assemble bijection v : Fin VD.card ≃ ↥VD
  let vFun : Fin VD.card → ↥VD := fun i =>
    if h0 : i.val = 0 then ⟨p₀, hp₀⟩
    else ⟨(σ ⟨i.val - 1, by omega⟩).1, (Finset.mem_erase.mp (σ ⟨i.val - 1, by omega⟩).2).2⟩
  have hv_inj : Function.Injective vFun := by
    intro i j heq
    dsimp only [vFun] at heq
    split_ifs at heq with hi hj hj
    · exact Fin.ext (by omega)
    · exfalso
      have h1 : p₀ = (σ ⟨j.val - 1, by omega⟩).1 := congrArg Subtype.val heq
      exact (Finset.mem_erase.mp (σ ⟨j.val - 1, by omega⟩).2).1 h1.symm
    · exfalso
      have h1 : (σ ⟨i.val - 1, by omega⟩).1 = p₀ := congrArg Subtype.val heq
      exact (Finset.mem_erase.mp (σ ⟨i.val - 1, by omega⟩).2).1 h1
    · have h1 : σ ⟨i.val - 1, by omega⟩ = σ ⟨j.val - 1, by omega⟩ :=
        Subtype.ext (congrArg (Subtype.val : ↥VD → ℝ²) heq)
      have h2 := congrArg Fin.val (σ.injective h1)
      dsimp at h2
      exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (Fin VD.card) = Fintype.card ↥VD := by
    rw [Fintype.card_fin, Fintype.card_coe]
  let v : Fin VD.card ≃ ↥VD :=
    Equiv.ofBijective vFun ((Fintype.bijective_iff_injective_and_card vFun).mpr ⟨hv_inj, hcard_eq⟩)
  have hv0 : (v ⟨0, by omega⟩).1 = p₀ := by simp [v, vFun]
  have hv_succ : ∀ (i : Fin VD.card) (hi : i.val ≠ 0),
      (v i).1 = (σ ⟨i.val - 1, by omega⟩).1 := by
    intro i hi
    change (vFun i).1 = _
    simp only [vFun, dif_neg hi]
  refine ⟨v, hv0, ?_⟩
  intro i j l hij hjl
  by_cases hi0 : i.val = 0
  · have hi_eq : (v i).1 = p₀ := by
      have : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [this, hv0]
    rw [hi_eq, hv_succ j (by omega), hv_succ l (by omega)]
    exact hσ_strict ⟨j.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega))
  · have hj0 : j.val ≠ 0 := by omega
    have hl0 : l.val ≠ 0 := by omega
    have h0i : 0 < det2 ((v i).1 - p₀) ((v j).1 - p₀) := by
      rw [hv_succ i hi0, hv_succ j hj0]
      exact hσ_strict ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have h0j : 0 < det2 ((v j).1 - p₀) ((v l).1 - p₀) := by
      rw [hv_succ j hj0, hv_succ l hl0]
      exact hσ_strict ⟨j.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have h0il : 0 < det2 ((v i).1 - p₀) ((v l).1 - p₀) := by
      rw [hv_succ i hi0, hv_succ l hl0]
      exact hσ_strict ⟨i.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    let Δ := det2 ((v i).1 - p₀) ((v l).1 - p₀)
    let α := det2 ((v j).1 - p₀) ((v l).1 - p₀) / Δ
    let β := det2 ((v i).1 - p₀) ((v j).1 - p₀) / Δ
    have hα : 0 < α := div_pos h0j h0il
    have hβ : 0 < β := div_pos h0i h0il
    have hcramer : (v j).1 - p₀ = α • ((v i).1 - p₀) + β • ((v l).1 - p₀) := by
      have hΔ_ne : Δ ≠ 0 := h0il.ne'
      ext m
      apply mul_right_cancel₀ hΔ_ne
      fin_cases m
      · change ((v j).1 - p₀) 0 * Δ = (α • ((v i).1 - p₀) + β • ((v l).1 - p₀)) 0 * Δ
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
          mul_right_comm _ _ Δ]
        dsimp only [α, β]
        rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
        dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
      · change ((v j).1 - p₀) 1 * Δ = (α • ((v i).1 - p₀) + β • ((v l).1 - p₀)) 1 * Δ
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
          mul_right_comm _ _ Δ]
        dsimp only [α, β]
        rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
        dsimp only [Δ, det2]; simp only [PiLp.sub_apply]; ring
    have hsum_gt : 1 < α + β := by
      by_contra hle
      push Not at hle
      obtain ⟨qj, hqjX, hqjD⟩ := hVD_diam (v j).1 (v j).2
      have hne0 : p₀ ≠ (v j).1 := fun h => by
        have h' := congrArg Fin.val (v.injective (Subtype.ext (hv0.trans h)))
        dsimp at h'; omega
      have hnei : (v i).1 ≠ (v j).1 := fun h => hij.ne (v.injective (Subtype.ext h))
      have hnel : (v l).1 ≠ (v j).1 := fun h => hjl.ne' (v.injective (Subtype.ext h))
      have hs0 := strict_support_diam hqjX (hVD_sub hp₀) hqjD hne0
      have hsi := strict_support_diam hqjX (hVD_sub (v i).2) hqjD hnei
      have hsl := strict_support_diam hqjX (hVD_sub (v l).2) hqjD hnel
      have hcomb : (1 - α - β) • (p₀ - (v j).1) + α • ((v i).1 - (v j).1) +
          β • ((v l).1 - (v j).1) = 0 := by
        ext m
        have hm := congrArg (fun z : ℝ² => z m) hcramer
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] at hm ⊢
        linarith
      have h0 : inner ℝ ((1 - α - β) • (p₀ - (v j).1) + α • ((v i).1 - (v j).1) +
          β • ((v l).1 - (v j).1)) ((v j).1 - qj) = 0 := by
        rw [hcomb, inner_zero_left]
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left] at h0
      simp only [conj_trivial] at h0
      nlinarith
    have hdet_eq : det2 ((v j).1 - (v i).1) ((v l).1 - (v i).1) = (α + β - 1) * Δ := by
      have h0 := congrArg (fun z : ℝ² => z 0) hcramer
      have h1 := congrArg (fun z : ℝ² => z 1) hcramer
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      dsimp only [Δ, det2]
      simp only [PiLp.sub_apply]
      have hj0' : (v j).1 0 - (v i).1 0 =
          (α - 1) * ((v i).1 0 - p₀ 0) + β * ((v l).1 0 - p₀ 0) := by linarith
      have hj1' : (v j).1 1 - (v i).1 1 =
          (α - 1) * ((v i).1 1 - p₀ 1) + β * ((v l).1 1 - p₀ 1) := by linarith
      have hl0' : (v l).1 0 - (v i).1 0 = ((v l).1 0 - p₀ 0) - ((v i).1 0 - p₀ 0) := by ring
      have hl1' : (v l).1 1 - (v i).1 1 = ((v l).1 1 - p₀ 1) - ((v i).1 1 - p₀ 1) := by ring
      rw [hj0', hj1', hl0', hl1']
      ring
    rw [hdet_eq]
    exact mul_pos (by linarith) h0il

end OMA.Proof_Erdos99_R2_H2_R1_H3_R1_H1

open EuclideanGeometry Metric Finset
open scoped InnerProductSpace Classical
open OMA.Proof_Erdos99_R2_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R2_H2_R1_H3_R1.H1 := by
  intro X D closed hD _ _ hdisj hmeet hdisc
  have hD_pos : 0 < D := lt_trans zero_lt_one hD
  have hX_ne : X.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    dsimp only [D] at hD
    simp at hD
    linarith
  let G : SimpleGraph ↥X := SimpleGraph.fromRel (fun x y : ↥X => dist (x : ℝ²) y = 1)
  have hG_adj : ∀ x y : ↥X, G.Adj x y ↔ dist (x : ℝ²) y = 1 := by
    intro x y
    dsimp only [G]
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rwa [dist_comm] at h
    · intro h
      refine ⟨?_, Or.inl h⟩
      rintro rfl
      simp at h
  let compSet : G.ConnectedComponent → Finset ℝ² := fun c =>
    X.filter (fun p => ∃ hp : p ∈ X, G.connectedComponentMk ⟨p, hp⟩ = c)
  have hcomp_sub : ∀ c, compSet c ⊆ X := fun c => Finset.filter_subset _ _
  have hcomp_closed : ∀ c, closed (compSet c) := by
    intro c p hp q hq hdist
    obtain ⟨hpX, _, hpc⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hq, hq, ?_⟩
    have hadj : G.Adj ⟨p, hpX⟩ ⟨q, hq⟩ := (hG_adj _ _).mpr hdist
    rw [← hpc]
    exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
  have hcomp_ne : ∀ c, (compSet c).Nonempty := by
    intro c
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, rfl⟩⟩
  let VD : Finset ℝ² := X.filter (fun p => ∃ q ∈ X, dist p q = D)
  have hVD_sub : VD ⊆ X := Finset.filter_subset _ _
  have hVD_diam : ∀ p ∈ VD, ∃ q ∈ X, dist p q = D := fun p hp => (Finset.mem_filter.mp hp).2
  have hcomp_meets_VD : ∀ c, ∃ p ∈ VD, p ∈ compSet c := by
    intro c
    obtain ⟨p, hpC, q, hqX, hpq⟩ := hmeet (compSet c) (hcomp_sub c) (hcomp_ne c) (hcomp_closed c)
    exact ⟨p, Finset.mem_filter.mpr ⟨hcomp_sub c hpC, q, hqX, hpq⟩, hpC⟩
  have htwo_comp : ∃ c₁ c₂ : G.ConnectedComponent, c₁ ≠ c₂ := by
    have : Nonempty ↥X := ⟨⟨hX_ne.choose, hX_ne.choose_spec⟩⟩
    have hnot_pre : ¬ G.Preconnected := fun hp => hdisc ⟨hp⟩
    dsimp only [SimpleGraph.Preconnected] at hnot_pre
    push Not at hnot_pre
    obtain ⟨x, y, hnr⟩ := hnot_pre
    exact ⟨G.connectedComponentMk x, G.connectedComponentMk y,
      fun heq => hnr (SimpleGraph.ConnectedComponent.exact heq)⟩
  obtain ⟨c₁, c₂, hc12⟩ := htwo_comp
  obtain ⟨p₁, hp1VD, hp1C⟩ := hcomp_meets_VD c₁
  obtain ⟨p₂, hp2VD, hp2C⟩ := hcomp_meets_VD c₂
  have hp12_ne : p₁ ≠ p₂ := by
    intro heq
    subst heq
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1C
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2C
    exact hc12 (h1.symm.trans h2)
  have hVD_ge2 : 2 ≤ VD.card :=
    Finset.one_lt_card.mpr ⟨p₁, hp1VD, p₂, hp2VD, hp12_ne⟩
  by_cases hk2 : VD.card = 2
  · have hVD_eq : VD = {p₁, p₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hp12_ne, hk2]
    refine ⟨compSet c₁, hcomp_sub c₁, hcomp_ne c₁, hcomp_closed c₁, p₂ - p₁, ?_⟩
    intro p hpC q hqX hpq
    have hpX : p ∈ X := hcomp_sub c₁ hpC
    have hpVD : p ∈ VD := Finset.mem_filter.mpr ⟨hpX, q, hqX, hpq⟩
    have hqVD : q ∈ VD := Finset.mem_filter.mpr ⟨hqX, p, hpX, by rwa [dist_comm]⟩
    have hp_ne_q : p ≠ q := by
      rintro rfl; simp at hpq; linarith
    have hp_eq : p = p₁ := by
      rw [hVD_eq, Finset.mem_insert, Finset.mem_singleton] at hpVD
      rcases hpVD with rfl | rfl
      · rfl
      · exfalso
        obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hpC
        obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2C
        exact hc12 (h1.symm.trans h2)
    have hq_eq : q = p₂ := by
      rw [hVD_eq, Finset.mem_insert, Finset.mem_singleton] at hqVD
      rcases hqVD with rfl | rfl
      · exact (hp_ne_q hp_eq).elim
      · rfl
    rw [hp_eq, hq_eq]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hmem
      obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2C
      exact hc12 (h1.symm.trans h2)
    · have : inner ℝ (p₁ - p₂) (p₂ - p₁) = -‖p₁ - p₂‖ ^ 2 := by
        rw [← neg_sub p₁ p₂, inner_neg_right, real_inner_self_eq_norm_sq]
      rw [this]
      have hpos : 0 < ‖p₁ - p₂‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp12_ne))
      linarith
  · have hk3 : 3 ≤ VD.card := by omega
    -- Choose base vertex p₀ ∈ VD from a component with an internal diameter if one exists
    let hasInt : Prop := ∃ p : ↥VD, ∃ q : ↥VD, dist p.1 q.1 = D ∧
      G.connectedComponentMk ⟨p.1, hVD_sub p.2⟩ = G.connectedComponentMk ⟨q.1, hVD_sub q.2⟩
    let p₀ : ℝ² := if h : hasInt then h.choose.1 else p₁
    have hp₀VD : p₀ ∈ VD := by
      dsimp only [p₀]
      split_ifs with h
      · exact h.choose.2
      · exact hp1VD
    obtain ⟨v, hv0, hccw⟩ := convex_ccw_ordering VD hVD_sub hVD_diam hD_pos p₀ hp₀VD hk3
    let cid : Fin VD.card → G.ConnectedComponent := fun i =>
      G.connectedComponentMk ⟨(v i).1, hVD_sub (v i).2⟩
    -- Non-crossing of components along the cyclic order v
    have hnc : ∀ i j l m : Fin VD.card, i < j → j < l → l < m →
        cid i = cid l → cid j = cid m → cid i = cid j := by
      intro i j l m hij hjl hlm hil hjm
      by_contra hne
      have hreach1 : G.Reachable ⟨(v i).1, hVD_sub (v i).2⟩ ⟨(v l).1, hVD_sub (v l).2⟩ :=
        SimpleGraph.ConnectedComponent.exact hil
      have hreach2 : G.Reachable ⟨(v j).1, hVD_sub (v j).2⟩ ⟨(v m).1, hVD_sub (v m).2⟩ :=
        SimpleGraph.ConnectedComponent.exact hjm
      obtain ⟨w1⟩ := hreach1
      obtain ⟨w2⟩ := hreach2
      let pFun : ℕ → ℝ² := fun r => (w1.getVert r).1
      let qFun : ℕ → ℝ² := fun s => (w2.getVert s).1
      have hp_comp : ∀ r ≤ w1.length,
          G.connectedComponentMk (w1.getVert r) = cid i := by
        intro r _
        exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Walk.reachable (w1.takeUntil (w1.getVert r) (SimpleGraph.Walk.getVert_mem_support w1 r))).symm
      have hq_comp : ∀ s ≤ w2.length,
          G.connectedComponentMk (w2.getVert s) = cid j := by
        intro s _
        exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Walk.reachable (w2.takeUntil (w2.getVert s) (SimpleGraph.Walk.getVert_mem_support w2 s))).symm
      have hsep : ∀ r ≤ w1.length, ∀ s ≤ w2.length, pFun r ≠ qFun s := by
        intro r hr s hs heq
        have hsub : w1.getVert r = w2.getVert s := Subtype.ext heq
        have hc := (hp_comp r hr).symm.trans ((congrArg G.connectedComponentMk hsub).trans (hq_comp s hs))
        exact hne hc
      exact no_crossing_walks hdisj
        (hVD_diam _ (v i).2) (hVD_diam _ (v j).2) (hVD_diam _ (v l).2) (hVD_diam _ (v m).2)
        (hccw i j l hij hjl) (hccw j l m hjl hlm) (hccw i l m (lt_trans hij hjl) hlm)
        (hccw i j m hij (lt_trans hjl hlm))
        pFun qFun
        (by dsimp only [pFun]; rw [SimpleGraph.Walk.getVert_zero])
        (by dsimp only [pFun]; rw [SimpleGraph.Walk.getVert_length])
        (by dsimp only [qFun]; rw [SimpleGraph.Walk.getVert_zero])
        (by dsimp only [qFun]; rw [SimpleGraph.Walk.getVert_length])
        (fun r _ => (w1.getVert r).2)
        (fun s _ => (w2.getVert s).2)
        (fun r hr => (hG_adj _ _).mp (w1.adj_getVert_succ hr))
        (fun s hs => (hG_adj _ _).mp (w2.adj_getVert_succ hs))
        hsep
    -- At most one component can contain an internal diameter edge
    have huniq_diam : ∀ i j l m : Fin VD.card,
        dist (v i).1 (v j).1 = D → dist (v l).1 (v m).1 = D →
        cid i = cid j → cid l = cid m → cid i = cid l := by
      intro i j l m hijD hlmD hcij hclm
      by_contra hne
      have h_ne_il : i ≠ l := fun h => hne (h ▸ rfl)
      have h_ne_im : i ≠ m := fun h => hne (by rw [h, hclm])
      have h_ne_jl : j ≠ l := fun h => hne (by rw [hcij, h])
      have h_ne_jm : j ≠ m := fun h => hne (by rw [hcij, h, hclm])
      have h_ne_ij : i ≠ j := fun h => by
        rw [h, dist_self] at hijD; linarith
      have h_ne_lm : l ≠ m := fun h => by
        rw [h, dist_self] at hlmD; linarith
      -- Sort both pairs so i1 < i2 and l1 < l2
      have hord : ∀ (a b c d : Fin VD.card), a < b → c < d →
          dist (v a).1 (v b).1 = D → dist (v c).1 (v d).1 = D →
          cid a = cid b → cid c = cid d → cid a ≠ cid c → False := by
        intro a b c d hab hcd hD1 hD2 hcab hccd hne'
        have h_ac : a ≠ c := fun h => hne' (h ▸ rfl)
        have h_ad : a ≠ d := fun h => hne' (by rw [h, hccd])
        have h_bc : b ≠ c := fun h => hne' (by rw [hcab, h])
        have h_bd : b ≠ d := fun h => hne' (by rw [hcab, h, hccd])
        have hsym : ∀ (x y z w : Fin VD.card), x < y → z < w → x < z →
            dist (v x).1 (v y).1 = D → dist (v z).1 (v w).1 = D →
            cid x = cid y → cid z = cid w → cid x ≠ cid z → False := by
          intro x y z w hxy hzw hxz hDx hDz hcxy hczw hne''
          have h_yz : y ≠ z := fun h => hne'' (by rw [hcxy, h])
          have h_yw : y ≠ w := fun h => hne'' (by rw [hcxy, h, hczw])
          rcases lt_or_gt_of_ne h_yz with hyz | hzy
          · exact diam_cannot_be_opposite_sides
              (hVD_sub (v x).2) (hVD_sub (v y).2) (hVD_sub (v z).2) (hVD_sub (v w).2)
              (hccw x y z hxy hyz) (hccw x y w hxy (lt_trans hyz hzw))
              (hccw x z w (lt_trans hxy hyz) hzw) (hccw y z w hyz hzw) hDx hDz
          · rcases lt_or_gt_of_ne h_yw with hyw | hwy
            · exact hne'' (hnc x z y w hxz hzy hyw hcxy hczw)
            · -- x < z < w < y: opposite sides (x, y) and (z, w) of convex quad x, z, w, y
              exact diam_cannot_be_opposite_sides
                (hVD_sub (v z).2) (hVD_sub (v w).2) (hVD_sub (v y).2) (hVD_sub (v x).2)
                (hccw z w y hzw hwy)
                (by
                  have h1 := hccw x z w hxz hzw
                  have : det2 ((v w).1 - (v z).1) ((v x).1 - (v z).1) =
                      det2 ((v z).1 - (v x).1) ((v w).1 - (v x).1) := by
                    dsimp only [det2]; simp only [PiLp.sub_apply]; ring
                  linarith)
                (by
                  have h1 := hccw x z y hxz (lt_trans hzw hwy)
                  have : det2 ((v y).1 - (v z).1) ((v x).1 - (v z).1) =
                      det2 ((v z).1 - (v x).1) ((v y).1 - (v x).1) := by
                    dsimp only [det2]; simp only [PiLp.sub_apply]; ring
                  linarith)
                (by
                  have h1 := hccw x w y (lt_trans hxz hzw) hwy
                  have : det2 ((v y).1 - (v w).1) ((v x).1 - (v w).1) =
                      det2 ((v w).1 - (v x).1) ((v y).1 - (v x).1) := by
                    dsimp only [det2]; simp only [PiLp.sub_apply]; ring
                  linarith)
                hDz (by rwa [dist_comm])
        rcases lt_or_gt_of_ne h_ac with hac | hca
        · exact hsym a b c d hab hcd hac hD1 hD2 hcab hccd hne'
        · exact hsym c d a b hcd hab hca hD2 hD1 hccd hcab hne'.symm
      rcases lt_or_gt_of_ne h_ne_ij with hij | hji <;> rcases lt_or_gt_of_ne h_ne_lm with hlm | hml
      · exact hord i j l m hij hlm hijD hlmD hcij hclm hne
      · exact hord i j m l hij hml hijD (by rwa [dist_comm]) hcij hclm.symm (by rwa [← hclm])
      · exact hord j i l m hji hlm (by rwa [dist_comm]) hlmD hcij.symm hclm (by rwa [← hcij])
      · exact hord j i m l hji hml (by rwa [dist_comm]) (by rwa [dist_comm])
          hcij.symm hclm.symm (by rwa [← hcij, ← hclm])
    -- Every component c ≠ cid 0 has NO internal diameter edge
    let c0 : G.ConnectedComponent := cid ⟨0, by omega⟩
    have hno_int : ∀ i j : Fin VD.card, cid i ≠ c0 → cid i = cid j → dist (v i).1 (v j).1 ≠ D := by
      intro i j hne0 hcij hD_eq
      have hhas : hasInt := ⟨v i, v j, hD_eq, hcij⟩
      have hp0_eq : p₀ = hhas.choose.1 := by dsimp only [p₀]; rw [dif_pos hhas]
      obtain ⟨q_int, hD_int, hc_int⟩ := hhas.choose_spec
      let i0 : Fin VD.card := ⟨0, by omega⟩
      let j0 : Fin VD.card := v.symm q_int
      have hvi0 : (v i0).1 = hhas.choose.1 := hv0.trans hp0_eq
      have hvj0 : (v j0).1 = q_int.1 := congrArg Subtype.val (v.apply_symm_apply q_int)
      have hc_eq0 : cid i0 = cid j0 := by
        dsimp only [cid]
        have h1 : (⟨(v i0).1, hVD_sub (v i0).2⟩ : ↥X) = ⟨hhas.choose.1, hVD_sub hhas.choose.2⟩ :=
          Subtype.ext hvi0
        have h2 : (⟨(v j0).1, hVD_sub (v j0).2⟩ : ↥X) = ⟨q_int.1, hVD_sub q_int.2⟩ :=
          Subtype.ext hvj0
        rw [h1, h2]
        exact hc_int
      have hD0 : dist (v i0).1 (v j0).1 = D := by rw [hvi0, hvj0]; exact hD_int
      exact hne0 (huniq_diam i j i0 j0 hD_eq hD0 hcij hc_eq0)
    -- Find a component c* ≠ c0 minimizing the linear span of its fiber in Fin VD.card
    let others : Finset G.ConnectedComponent :=
      (Finset.univ.image cid).filter (fun c => c ≠ c0)
    have hothers_ne : others.Nonempty := by
      by_cases h1 : c₁ ≠ c0
      · refine ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v.symm ⟨p₁, hp1VD⟩,
          Finset.mem_univ _, ?_⟩, h1⟩⟩
        obtain ⟨_, _, hp1c⟩ := Finset.mem_filter.mp hp1C
        dsimp only [cid]
        have heq : (v (v.symm ⟨p₁, hp1VD⟩)).1 = p₁ :=
          congrArg Subtype.val (v.apply_symm_apply ⟨p₁, hp1VD⟩)
        simpa only [heq] using hp1c
      · push Not at h1
        have h2 : c₂ ≠ c0 := fun h => hc12 (h1.trans h.symm)
        refine ⟨c₂, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v.symm ⟨p₂, hp2VD⟩,
          Finset.mem_univ _, ?_⟩, h2⟩⟩
        obtain ⟨_, _, hp2c⟩ := Finset.mem_filter.mp hp2C
        dsimp only [cid]
        have heq : (v (v.symm ⟨p₂, hp2VD⟩)).1 = p₂ :=
          congrArg Subtype.val (v.apply_symm_apply ⟨p₂, hp2VD⟩)
        simpa only [heq] using hp2c
    let fib : G.ConnectedComponent → Finset (Fin VD.card) := fun c =>
      Finset.univ.filter (fun i => cid i = c)
    have hfib_ne : ∀ c ∈ others, (fib c).Nonempty := by
      intro c hc
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let span : G.ConnectedComponent → ℕ := fun c =>
      if h : (fib c).Nonempty then
        ((fib c).max' h).val - ((fib c).min' h).val
      else 0
    obtain ⟨cStar, hcStar_mem, hcStar_min⟩ := Finset.exists_min_image others span hothers_ne
    have hcStar_ne0 : cStar ≠ c0 := (Finset.mem_filter.mp hcStar_mem).2
    have hneStar : (fib cStar).Nonempty := hfib_ne cStar hcStar_mem
    let lo : Fin VD.card := (fib cStar).min' hneStar
    let hi : Fin VD.card := (fib cStar).max' hneStar
    have hlo_cid : cid lo = cStar := (Finset.mem_filter.mp (Finset.min'_mem (fib cStar) hneStar)).2
    have hhi_cid : cid hi = cStar := (Finset.mem_filter.mp (Finset.max'_mem (fib cStar) hneStar)).2
    have hlo_pos : (⟨0, by omega⟩ : Fin VD.card) < lo := by
      refine Fin.mk_lt_mk.mpr ?_
      by_contra h0
      change ¬ (0 < lo.val) at h0
      have hlo0 : lo = ⟨0, by omega⟩ := Fin.ext (by change lo.val = 0; omega)
      exact hcStar_ne0 (hlo_cid.symm.trans (by rw [hlo0]))
    have hlo_le_hi : lo ≤ hi := Finset.min'_le _ _ (Finset.max'_mem (fib cStar) hneStar)
    -- Prove fib cStar is the contiguous interval [lo, hi]
    have hfib_eq_Icc : ∀ i : Fin VD.card, cid i = cStar ↔ lo ≤ i ∧ i ≤ hi := by
      intro i
      constructor
      · intro hci
        have him : i ∈ fib cStar := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        exact ⟨Finset.min'_le _ _ him, Finset.le_max' _ _ him⟩
      · rintro ⟨h1, h2⟩
        by_contra hne
        have hlt1 : lo < i := lt_of_le_of_ne h1 (fun h => hne (h ▸ hlo_cid))
        have hlt2 : i < hi := lt_of_le_of_ne h2 (fun h => hne (h.symm ▸ hhi_cid))
        have hci_ne0 : cid i ≠ c0 := fun h0 =>
          hcStar_ne0 (hlo_cid.symm.trans (hnc ⟨0, by omega⟩ lo i hi hlo_pos hlt1 hlt2
            h0.symm (hlo_cid.trans hhi_cid.symm)).symm)
        have hci_mem : cid i ∈ others :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hci_ne0⟩
        have hne_i : (fib (cid i)).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        have hmin_gt : lo < (fib (cid i)).min' hne_i := by
          let y := (fib (cid i)).min' hne_i
          have hyc : cid y = cid i := (Finset.mem_filter.mp (Finset.min'_mem _ hne_i)).2
          by_contra hle
          push Not at hle
          have hylt : y < lo := lt_of_le_of_ne hle (fun h => hne (hyc.symm.trans (h ▸ hlo_cid)))
          have heq := hnc y lo i hi hylt hlt1 hlt2 hyc (hlo_cid.trans hhi_cid.symm)
          exact hne (hyc.symm.trans (heq.trans hlo_cid))
        have hmax_lt : (fib (cid i)).max' hne_i < hi := by
          let y := (fib (cid i)).max' hne_i
          have hyc : cid y = cid i := (Finset.mem_filter.mp (Finset.max'_mem _ hne_i)).2
          by_contra hge
          push Not at hge
          have hlt : hi < y := lt_of_le_of_ne hge (fun h => hne (hyc.symm.trans (h.symm ▸ hhi_cid)))
          have heq := hnc lo i hi y hlt1 hlt2 hlt (hlo_cid.trans hhi_cid.symm) hyc.symm
          exact hne (heq.symm.trans hlo_cid)
        have hspan_lt : span (cid i) < span cStar := by
          dsimp only [span]
          rw [dif_pos hne_i, dif_pos hneStar]
          change ((fib (cid i)).max' hne_i).val - ((fib (cid i)).min' hne_i).val < hi.val - lo.val
          have h1' : lo.val < ((fib (cid i)).min' hne_i).val := hmin_gt
          have h2' : ((fib (cid i)).max' hne_i).val < hi.val := hmax_lt
          have h3' : ((fib (cid i)).min' hne_i).val ≤ ((fib (cid i)).max' hne_i).val :=
            Finset.min'_le _ _ (Finset.max'_mem _ hne_i)
          omega
        exact (not_lt_of_ge (hcStar_min (cid i) hci_mem)) hspan_lt
    -- Construct the separating direction ν for C = compSet cStar
    by_cases hlohi : lo = hi
    · obtain ⟨qStar, hqStarX, hqStarD⟩ := hVD_diam (v lo).1 (v lo).2
      refine ⟨compSet cStar, hcomp_sub cStar, hcomp_ne cStar, hcomp_closed cStar, qStar - (v lo).1, ?_⟩
      intro p hpC q hqX hpq
      have hpX : p ∈ X := hcomp_sub cStar hpC
      have hpVD : p ∈ VD := Finset.mem_filter.mpr ⟨hpX, q, hqX, hpq⟩
      have hqVD : q ∈ VD := Finset.mem_filter.mpr ⟨hqX, p, hpX, by rwa [dist_comm]⟩
      let i : Fin VD.card := v.symm ⟨p, hpVD⟩
      let j : Fin VD.card := v.symm ⟨q, hqVD⟩
      have hvi : (v i).1 = p := congrArg Subtype.val (v.apply_symm_apply ⟨p, hpVD⟩)
      have hvj : (v j).1 = q := congrArg Subtype.val (v.apply_symm_apply ⟨q, hqVD⟩)
      have hci : cid i = cStar := by
        obtain ⟨_, _, hpc⟩ := Finset.mem_filter.mp hpC
        dsimp only [cid]
        simpa only [hvi] using hpc
      have hi_eq : i = lo := by
        obtain ⟨h1, h2⟩ := (hfib_eq_Icc i).mp hci
        rw [← hlohi] at h2
        exact le_antisymm h2 h1
      have hp_eq : p = (v lo).1 := by rw [← hvi, hi_eq]
      have hcj_ne : cid j ≠ cStar := by
        intro hcj
        have hD' : dist (v i).1 (v j).1 = D := by rw [hvi, hvj]; exact hpq
        exact hno_int i j (hci ▸ hcStar_ne0) (hci.trans hcj.symm) hD'
      refine ⟨?_, ?_⟩
      · intro hqC
        obtain ⟨_, _, hqc⟩ := Finset.mem_filter.mp hqC
        apply hcj_ne
        dsimp only [cid]
        simpa only [hvj] using hqc
      · have hne : q ≠ (v lo).1 := by
          intro h; rw [hp_eq, h, dist_self] at hpq; linarith
        have hlt := strict_support_diam hqStarX hqX hqStarD hne
        have heq : inner ℝ ((v lo).1 - q) (qStar - (v lo).1) =
            inner ℝ (q - (v lo).1) ((v lo).1 - qStar) := by
          rw [← neg_sub q (v lo).1, ← neg_sub (v lo).1 qStar, inner_neg_left, inner_neg_right, neg_neg]
        rw [hp_eq, heq]
        exact hlt
    · have hlo_lt_hi : lo < hi := lt_of_le_of_ne hlo_le_hi hlohi
      refine ⟨compSet cStar, hcomp_sub cStar, hcomp_ne cStar, hcomp_closed cStar,
        rot90 ((v hi).1 - (v lo).1), ?_⟩
      intro p hpC q hqX hpq
      have hpX : p ∈ X := hcomp_sub cStar hpC
      have hpVD : p ∈ VD := Finset.mem_filter.mpr ⟨hpX, q, hqX, hpq⟩
      have hqVD : q ∈ VD := Finset.mem_filter.mpr ⟨hqX, p, hpX, by rwa [dist_comm]⟩
      let i : Fin VD.card := v.symm ⟨p, hpVD⟩
      let j : Fin VD.card := v.symm ⟨q, hqVD⟩
      have hvi : (v i).1 = p := congrArg Subtype.val (v.apply_symm_apply ⟨p, hpVD⟩)
      have hvj : (v j).1 = q := congrArg Subtype.val (v.apply_symm_apply ⟨q, hqVD⟩)
      have hci : cid i = cStar := by
        obtain ⟨_, _, hpc⟩ := Finset.mem_filter.mp hpC
        dsimp only [cid]
        simpa only [hvi] using hpc
      have hcj_ne : cid j ≠ cStar := by
        intro hcj
        have hD' : dist (v i).1 (v j).1 = D := by rw [hvi, hvj]; exact hpq
        exact hno_int i j (hci ▸ hcStar_ne0) (hci.trans hcj.symm) hD'
      refine ⟨?_, ?_⟩
      · intro hqC
        obtain ⟨_, _, hqc⟩ := Finset.mem_filter.mp hqC
        apply hcj_ne
        dsimp only [cid]
        simpa only [hvj] using hqc
      · obtain ⟨hlo_i, hi_hi⟩ := (hfib_eq_Icc i).mp hci
        have hj_out : j < lo ∨ hi < j := by
          by_contra h
          push Not at h
          exact hcj_ne ((hfib_eq_Icc j).mpr h)
        have hp_le : det2 ((v hi).1 - (v lo).1) ((v i).1 - (v lo).1) ≤ 0 := by
          by_cases h1 : i = lo
          · rw [h1]; dsimp only [det2]; simp
          · by_cases h2 : i = hi
            · rw [h2]; dsimp only [det2]; ring_nf; exact le_rfl
            · have hlt1 : lo < i := lt_of_le_of_ne hlo_i (Ne.symm h1)
              have hlt2 : i < hi := lt_of_le_of_ne hi_hi h2
              have hc := hccw lo i hi hlt1 hlt2
              have : det2 ((v hi).1 - (v lo).1) ((v i).1 - (v lo).1) =
                  -det2 ((v i).1 - (v lo).1) ((v hi).1 - (v lo).1) := by
                dsimp only [det2]; ring
              linarith
        have hq_pos : 0 < det2 ((v hi).1 - (v lo).1) ((v j).1 - (v lo).1) := by
          rcases hj_out with hjlo | hhij
          · have hc := hccw j lo hi hjlo hlo_lt_hi
            have : det2 ((v hi).1 - (v lo).1) ((v j).1 - (v lo).1) =
                det2 ((v lo).1 - (v j).1) ((v hi).1 - (v j).1) := by
              dsimp only [det2]; simp only [PiLp.sub_apply]; ring
            linarith
          · exact hccw lo hi j hlo_lt_hi hhij
        rw [← hvi, ← hvj, inner_rot90_right]
        have hlin : det2 ((v hi).1 - (v lo).1) ((v i).1 - (v j).1) =
            det2 ((v hi).1 - (v lo).1) ((v i).1 - (v lo).1) -
            det2 ((v hi).1 - (v lo).1) ((v j).1 - (v lo).1) := by
          dsimp only [det2]; simp only [PiLp.sub_apply]; ring
        linarith
