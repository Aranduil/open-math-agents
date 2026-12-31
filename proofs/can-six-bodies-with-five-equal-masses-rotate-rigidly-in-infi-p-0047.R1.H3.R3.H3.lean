import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace SixBodyH3

open Filter Finset BigOperators
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047

abbrev K := Germ (hyperfilter ℕ : Filter ℕ) ℂ

/-! ### Section 1: Pure Real / Complex / Field Algebraic Contradictions -/

def ValidMasses (μ m₁ m₂ mₚ : ℝ) : Prop :=
  (m₁ = 1 ∧ m₂ = 1 ∧ mₚ = 1) ∨
  (m₁ = μ ∧ m₂ = 1 ∧ mₚ = 1) ∨
  (m₁ = 1 ∧ m₂ = μ ∧ mₚ = 1) ∨
  (m₁ = 1 ∧ m₂ = 1 ∧ mₚ = μ)

lemma csq_re (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  rw [sq, Complex.mul_re]; ring

lemma csq_im (z : ℂ) : (z ^ 2).im = 2 * z.re * z.im := by
  rw [sq, Complex.mul_im]; ring

lemma cnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma add_cube_le_four {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith only [ha, hb, sq_nonneg (a - b)]

lemma add3_cube_le_nine {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (a + b + d) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + d ^ 3) := by
  nlinarith only [ha, hb, hd, sq_nonneg (a - b), sq_nonneg (b - d), sq_nonneg (a - d)]

/-- Single-body energy contradiction (covers `|U| = 5`, `r₂` small, and Case 2 of `|U| = 4`). -/
lemma single_body_c_contra {μ c m₁ m₂ Mrem Mden : ℝ}
    (hμ : 1 < μ) (_hc : 0 < c)
    (hstrict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (hm : (m₁ = 1 ∧ m₂ = 1) ∨ (m₁ = μ ∧ m₂ = 1) ∨ (m₁ = 1 ∧ m₂ = μ))
    (hrem : Mrem ≤ 5 + μ - m₁) (hden : 5 ≤ Mden)
    (hMden_big : m₁ = μ ∨ m₂ = μ → 4 + μ ≤ Mden)
    (heq : Mden * c ^ 3 = m₁ ^ 3 * m₂ ^ 2 * Mrem) : False := by
  have h1 : (5 + μ) * (Mden * c ^ 3) = Mden * ((5 + μ) * c ^ 3) := by ring
  have h2 : Mden * (5 * (2 + μ)) ^ 3 < (5 + μ) * (m₁ ^ 3 * m₂ ^ 2 * Mrem) := by
    rw [← heq, h1]
    exact mul_lt_mul_of_pos_left hstrict (by linarith)
  rcases hm with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
  · rw [hm1, hm2] at h2; rw [hm1] at hrem
    have hL : 5 * (5 * (2 + μ)) ^ 3 ≤ Mden * (5 * (2 + μ)) ^ 3 :=
      mul_le_mul_of_nonneg_right hden (by positivity)
    have hR : (5 + μ) * (1 ^ 3 * 1 ^ 2 * Mrem) ≤ (5 + μ) * (4 + μ) := by
      nlinarith only [hrem, hμ]
    nlinarith only [h2, hL, hR, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · have hd := hMden_big (Or.inl hm1)
    rw [hm1, hm2] at h2; rw [hm1] at hrem
    have hL : (4 + μ) * (5 * (2 + μ)) ^ 3 ≤ Mden * (5 * (2 + μ)) ^ 3 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    have hR : (5 + μ) * (μ ^ 3 * 1 ^ 2 * Mrem) ≤ 5 * (5 + μ) * μ ^ 3 := by
      have : 0 ≤ (5 + μ) * μ ^ 3 := by positivity
      nlinarith only [hrem, this]
    have hpoly : 5 * (5 + μ) * μ ^ 3 ≤ (4 + μ) * (5 * (2 + μ)) ^ 3 := by
      have h1' : 5 * (5 + μ) ≤ 5 * (4 + μ) + 5 := by linarith
      have h2' : μ ^ 3 ≤ (2 + μ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h3' := mul_le_mul h1' h2' (by positivity) (by linarith)
      nlinarith only [h3', hμ, pow_nonneg (show 0 ≤ 2 + μ by linarith) 3]
    linarith
  · have hd := hMden_big (Or.inr hm2)
    rw [hm1, hm2] at h2; rw [hm1] at hrem
    have hL : (4 + μ) * (5 * (2 + μ)) ^ 3 ≤ Mden * (5 * (2 + μ)) ^ 3 :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    have hR : (5 + μ) * (1 ^ 3 * μ ^ 2 * Mrem) ≤ (5 + μ) * (4 + μ) * μ ^ 2 := by
      have : 0 ≤ (5 + μ) * μ ^ 2 := by positivity
      nlinarith only [hrem, this]
    have hpoly : (5 + μ) * (4 + μ) * μ ^ 2 ≤ (4 + μ) * (5 * (2 + μ)) ^ 3 := by
      have h1' : (5 + μ) * μ ^ 2 ≤ 3 * (2 + μ) ^ 3 := by nlinarith only [hμ, sq_nonneg μ]
      nlinarith only [h1', hμ, pow_nonneg (show 0 ≤ 2 + μ by linarith) 3]
    linarith

/-- Three-cube energy contradiction: `c = m₁*m₂*u₃ + m₁*mₚ*u₁ + m₂*mₚ*u₂` with explicit cubes. -/
lemma three_cube_c_contra {μ c m₁ m₂ mₚ : ℝ} {u₁ u₂ u₃ : ℂ}
    (hμ : 1 < μ) (hc : 0 < c)
    (hstrict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (hm : ValidMasses μ m₁ m₂ mₚ)
    (hu1 : ‖u₁‖ ^ 3 ≤ (5 + μ - m₁ - m₂) / (mₚ * (5 + μ)))
    (hu2 : ‖u₂‖ ^ 3 ≤ (5 + μ - m₁ - m₂) / (mₚ * (5 + μ)))
    (hu3 : ‖u₃‖ ^ 3 ≤ 1 / (m₁ + m₂))
    (hec : (c : ℂ) = (m₁ * m₂ : ℂ) * u₃ + (m₁ * mₚ : ℂ) * u₁ + (m₂ * mₚ : ℂ) * u₂) :
    False := by
  have hm1 : 0 < m₁ := by rcases hm with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> linarith
  have hm2 : 0 < m₂ := by rcases hm with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> linarith
  have hmp : 0 < mₚ := by rcases hm with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> linarith
  have hnorm : c ≤ m₁ * m₂ * ‖u₃‖ + m₁ * mₚ * ‖u₁‖ + m₂ * mₚ * ‖u₂‖ := by
    have h1 : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [← h1, hec]
    have htri := norm_add_le ((m₁ * m₂ : ℂ) * u₃ + (m₁ * mₚ : ℂ) * u₁) ((m₂ * mₚ : ℂ) * u₂)
    have htri2 := norm_add_le ((m₁ * m₂ : ℂ) * u₃) ((m₁ * mₚ : ℂ) * u₁)
    have h12 : ‖(m₁ * m₂ : ℂ) * u₃‖ = m₁ * m₂ * ‖u₃‖ := by
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hm1.le hm2.le)]
    have h1p : ‖(m₁ * mₚ : ℂ) * u₁‖ = m₁ * mₚ * ‖u₁‖ := by
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hm1.le hmp.le)]
    have h2p : ‖(m₂ * mₚ : ℂ) * u₂‖ = m₂ * mₚ * ‖u₂‖ := by
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hm2.le hmp.le)]
    linarith
  have hcube : c ^ 3 ≤ 9 * ((m₁ * m₂ * ‖u₃‖) ^ 3 + (m₁ * mₚ * ‖u₁‖) ^ 3 + (m₂ * mₚ * ‖u₂‖) ^ 3) :=
    (pow_le_pow_left₀ hc.le hnorm 3).trans (add3_cube_le_nine (by positivity) (by positivity) (by positivity))
  have hbound : (5 + μ) * c ^ 3 ≤
      9 * ((5 + μ) * (m₁ * m₂) ^ 3 / (m₁ + m₂) +
           (m₁ ^ 3 + m₂ ^ 3) * mₚ ^ 2 * (5 + μ - m₁ - m₂)) := by
    have h5 : 0 < 5 + μ := by linarith
    have h1 : (m₁ * m₂ * ‖u₃‖) ^ 3 ≤ (m₁ * m₂) ^ 3 / (m₁ + m₂) := by
      rw [mul_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hu3) (by positivity)
    have h2 : (m₁ * mₚ * ‖u₁‖) ^ 3 ≤ m₁ ^ 3 * mₚ ^ 2 * (5 + μ - m₁ - m₂) / (5 + μ) := by
      have ha : (m₁ * mₚ * ‖u₁‖) ^ 3 = (m₁ * mₚ) ^ 3 * ‖u₁‖ ^ 3 := by ring
      rw [ha]
      calc (m₁ * mₚ) ^ 3 * ‖u₁‖ ^ 3
          ≤ (m₁ * mₚ) ^ 3 * ((5 + μ - m₁ - m₂) / (mₚ * (5 + μ))) :=
            mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = m₁ ^ 3 * mₚ ^ 2 * (5 + μ - m₁ - m₂) / (5 + μ) := by field_simp
    have h3 : (m₂ * mₚ * ‖u₂‖) ^ 3 ≤ m₂ ^ 3 * mₚ ^ 2 * (5 + μ - m₁ - m₂) / (5 + μ) := by
      have ha : (m₂ * mₚ * ‖u₂‖) ^ 3 = (m₂ * mₚ) ^ 3 * ‖u₂‖ ^ 3 := by ring
      rw [ha]
      calc (m₂ * mₚ) ^ 3 * ‖u₂‖ ^ 3
          ≤ (m₂ * mₚ) ^ 3 * ((5 + μ - m₁ - m₂) / (mₚ * (5 + μ))) :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = m₂ ^ 3 * mₚ ^ 2 * (5 + μ - m₁ - m₂) / (5 + μ) := by field_simp
    have hsum : (5 + μ) * ((m₁ * m₂ * ‖u₃‖) ^ 3 + (m₁ * mₚ * ‖u₁‖) ^ 3 + (m₂ * mₚ * ‖u₂‖) ^ 3) ≤
        (5 + μ) * ((m₁ * m₂) ^ 3 / (m₁ + m₂)) +
        (m₁ ^ 3 + m₂ ^ 3) * mₚ ^ 2 * (5 + μ - m₁ - m₂) := by
      have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) h5.le
      have h5ne : (5 + μ) ≠ 0 := h5.ne'
      have heq : (5 + μ) * ((m₁ * m₂) ^ 3 / (m₁ + m₂) +
          m₁ ^ 3 * mₚ ^ 2 * (5 + μ - m₁ - m₂) / (5 + μ) +
          m₂ ^ 3 * mₚ ^ 2 * (5 + μ - m₁ - m₂) / (5 + μ)) =
          (5 + μ) * ((m₁ * m₂) ^ 3 / (m₁ + m₂)) +
          (m₁ ^ 3 + m₂ ^ 3) * mₚ ^ 2 * (5 + μ - m₁ - m₂) := by
        field_simp; ring
      linarith
    have hmul : (5 + μ) * c ^ 3 ≤ 9 * ((5 + μ) * ((m₁ * m₂ * ‖u₃‖) ^ 3 +
        (m₁ * mₚ * ‖u₁‖) ^ 3 + (m₂ * mₚ * ‖u₂‖) ^ 3)) := by nlinarith only [hcube, h5]
    linarith [mul_div_assoc (5 + μ) ((m₁ * m₂) ^ 3) (m₁ + m₂)]
  have h12pos : 0 < m₁ + m₂ := by linarith
  have hfin : (5 * (2 + μ)) ^ 3 * (m₁ + m₂) <
      9 * ((5 + μ) * (m₁ * m₂) ^ 3 +
           (m₁ + m₂) * ((m₁ ^ 3 + m₂ ^ 3) * mₚ ^ 2 * (5 + μ - m₁ - m₂))) := by
    have hlt := hstrict.trans_le hbound
    have hm12 := mul_lt_mul_of_pos_right hlt h12pos
    have hrew : 9 * ((5 + μ) * (m₁ * m₂) ^ 3 / (m₁ + m₂) +
        (m₁ ^ 3 + m₂ ^ 3) * mₚ ^ 2 * (5 + μ - m₁ - m₂)) * (m₁ + m₂) =
        9 * ((5 + μ) * (m₁ * m₂) ^ 3 +
             (m₁ + m₂) * ((m₁ ^ 3 + m₂ ^ 3) * mₚ ^ 2 * (5 + μ - m₁ - m₂))) := by
      field_simp [h12pos.ne']
    linarith
  rcases hm with ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩
  · rw [hm1', hm2', hmp'] at hfin
    nlinarith only [hfin, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · rw [hm1', hm2', hmp'] at hfin
    have hmu0 : 0 ≤ μ := by linarith
    have hident : (5 * (2 + μ)) ^ 3 * (μ + 1) -
        9 * ((5 + μ) * (μ * 1) ^ 3 + (μ + 1) * ((μ ^ 3 + 1 ^ 3) * 1 ^ 2 * (5 + μ - μ - 1))) =
        964 + 2464 * μ + 2250 * μ ^ 2 + 794 * μ ^ 3 + 80 * μ ^ 4 := by ring
    have hnn : 0 ≤ (5 * (2 + μ)) ^ 3 * (μ + 1) -
        9 * ((5 + μ) * (μ * 1) ^ 3 + (μ + 1) * ((μ ^ 3 + 1 ^ 3) * 1 ^ 2 * (5 + μ - μ - 1))) := by
      rw [hident]; positivity
    linarith
  · rw [hm1', hm2', hmp'] at hfin
    have hmu0 : 0 ≤ μ := by linarith
    have hident : (5 * (2 + μ)) ^ 3 * (1 + μ) -
        9 * ((5 + μ) * (1 * μ) ^ 3 + (1 + μ) * ((1 ^ 3 + μ ^ 3) * 1 ^ 2 * (5 + μ - 1 - μ))) =
        964 + 2464 * μ + 2250 * μ ^ 2 + 794 * μ ^ 3 + 80 * μ ^ 4 := by ring
    have hnn : 0 ≤ (5 * (2 + μ)) ^ 3 * (1 + μ) -
        9 * ((5 + μ) * (1 * μ) ^ 3 + (1 + μ) * ((1 ^ 3 + μ ^ 3) * 1 ^ 2 * (5 + μ - 1 - μ))) := by
      rw [hident]; positivity
    linarith
  · rw [hm1', hm2', hmp'] at hfin
    have hmu0 : 0 ≤ μ := by linarith
    have hident : (5 * (2 + μ)) ^ 3 * (1 + 1) -
        9 * ((5 + μ) * (1 * 1) ^ 3 + (1 + 1) * ((1 ^ 3 + 1 ^ 3) * μ ^ 2 * (5 + μ - 1 - 1))) =
        1955 + 2991 * μ + 1392 * μ ^ 2 + 214 * μ ^ 3 := by ring
    have hnn : 0 ≤ (5 * (2 + μ)) ^ 3 * (1 + 1) -
        9 * ((5 + μ) * (1 * 1) ^ 3 + (1 + 1) * ((1 ^ 3 + 1 ^ 3) * μ ^ 2 * (5 + μ - 1 - 1))) := by
      rw [hident]; positivity
    linarith

/-- Pure field contradiction for Subcase 3B-i (zero-potential triple: `F₁ = -F₃, F₂ = F₃, G₁ = -G₃, G₂ = G₃`).
Works directly in any field `F` containing `ℝ` (such as `ResidueField V`)! -/
lemma triple_zero_pot_contra {F : Type*} [Field F] (ι : ℝ →+* F)
    {μ m₁ m₂ mₚ : ℝ} {Z₁ Z₂ Z₃ W₁ W₂ W₃ u₁ u₂ u₃ : F}
    (hμ : 1 < μ) (hm : ValidMasses μ m₁ m₂ mₚ)
    (_hZ1 : Z₁ ≠ 0) (_hZ2 : Z₂ ≠ 0) (hZ3 : Z₃ ≠ 0)
    (hW1 : W₁ ≠ 0) (hW2 : W₂ ≠ 0) (hW3 : W₃ ≠ 0)
    (hu1 : u₁ ≠ 0) (hu2 : u₂ ≠ 0) (hu3 : u₃ ≠ 0)
    (hZsub : Z₁ - Z₂ = Z₃)
    (hd1 : u₁ ^ 2 * (Z₁ * W₁) = 1) (hd2 : u₂ ^ 2 * (Z₂ * W₂) = 1) (hd3 : u₃ ^ 2 * (Z₃ * W₃) = 1)
    (hF1 : ι mₚ * u₁ ^ 3 * Z₁ = -(ι m₂ * u₃ ^ 3 * Z₃))
    (hF2 : ι mₚ * u₂ ^ 3 * Z₂ = ι m₁ * u₃ ^ 3 * Z₃)
    (hG1 : ι mₚ * u₁ ^ 3 * W₁ = -(ι m₂ * u₃ ^ 3 * W₃))
    (hG2 : ι mₚ * u₂ ^ 3 * W₂ = ι m₁ * u₃ ^ 3 * W₃) : False := by
  have hm1p : 0 < m₁ := by rcases hm with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> linarith
  have hm2p : 0 < m₂ := by rcases hm with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> linarith
  have hmpp : 0 < mₚ := by rcases hm with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> linarith
  have hi1 : ι m₁ ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne hm1p.ne'
  have hi2 : ι m₂ ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne hm2p.ne'
  have hip : ι mₚ ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne hmpp.ne'
  have hZW1 : Z₁ * W₃ = Z₃ * W₁ := by
    have h1 : (ι mₚ * u₁ ^ 3) * (-(ι m₂ * u₃ ^ 3)) * (Z₁ * W₃ - Z₃ * W₁) = 0 := by
      have hc := congrArg₂ (· * ·) hF1 hG1.symm
      linear_combination hc
    have hne : (ι mₚ * u₁ ^ 3) * (-(ι m₂ * u₃ ^ 3)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero hip (pow_ne_zero 3 hu1)) (neg_ne_zero.mpr (mul_ne_zero hi2 (pow_ne_zero 3 hu3)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)
  have hZW2 : Z₂ * W₃ = Z₃ * W₂ := by
    have h1 : (ι mₚ * u₂ ^ 3) * (ι m₁ * u₃ ^ 3) * (Z₂ * W₃ - Z₃ * W₂) = 0 := by
      have hc := congrArg₂ (· * ·) hF2 hG2.symm
      linear_combination hc
    have hne : (ι mₚ * u₂ ^ 3) * (ι m₁ * u₃ ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hip (pow_ne_zero 3 hu2)) (mul_ne_zero hi1 (pow_ne_zero 3 hu3))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)
  -- From u₁² Z₁ W₁ = u₃² Z₃ W₃ and Z₁ W₃ = Z₃ W₁: (u₁ Z₁)² = (u₃ Z₃)²!
  have huZ1 : (u₁ * Z₁) ^ 2 = (u₃ * Z₃) ^ 2 := by
    have h4 : W₁ * (u₁ * Z₁) ^ 2 = Z₁ := by linear_combination Z₁ * hd1
    have h5 : W₃ * (u₃ * Z₃) ^ 2 = Z₃ := by linear_combination Z₃ * hd3
    have h7 : W₁ * W₃ * ((u₁ * Z₁) ^ 2 - (u₃ * Z₃) ^ 2) = 0 := by
      linear_combination W₃ * h4 - W₁ * h5 + hZW1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left (mul_ne_zero hW1 hW3))
  have huZ2 : (u₂ * Z₂) ^ 2 = (u₃ * Z₃) ^ 2 := by
    have h4 : W₂ * (u₂ * Z₂) ^ 2 = Z₂ := by linear_combination Z₂ * hd2
    have h5 : W₃ * (u₃ * Z₃) ^ 2 = Z₃ := by linear_combination Z₃ * hd3
    have h7 : W₂ * W₃ * ((u₂ * Z₂) ^ 2 - (u₃ * Z₃) ^ 2) = 0 := by
      linear_combination W₃ * h4 - W₂ * h5 + hZW2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left (mul_ne_zero hW2 hW3))
  -- Now set s₁ = Z₁/Z₃, s₂ = Z₂/Z₃, so s₁ - s₂ = 1!
  set s₁ : F := Z₁ / Z₃
  set s₂ : F := Z₂ / Z₃
  have hs_sub : s₁ - s₂ = 1 := by
    dsimp [s₁, s₂]; rw [← sub_div, hZsub, div_self hZ3]
  -- From hF1: ι mₚ * (u₁ Z₁)³ / Z₁² = -ι m₂ * (u₃ Z₃)³ / Z₃², with u₁ Z₁ = ± u₃ Z₃!
  have hs1_sq : s₁ ^ 2 = ι (mₚ / m₂) ∨ s₁ ^ 2 = ι (-(mₚ / m₂)) := by
    have he1 : u₁ * Z₁ = u₃ * Z₃ ∨ u₁ * Z₁ = -(u₃ * Z₃) := sq_eq_sq_iff_eq_or_eq_neg.mp huZ1
    have hcube1 : ι mₚ * (u₁ * Z₁) ^ 3 * Z₃ ^ 2 = -(ι m₂ * (u₃ * Z₃) ^ 3 * Z₁ ^ 2) := by
      linear_combination Z₁ ^ 2 * Z₃ ^ 2 * hF1
    have hu3Z3 : (u₃ * Z₃) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hu3 hZ3)
    rcases he1 with h | h
    · right
      rw [h] at hcube1
      have h0 : (u₃ * Z₃) ^ 3 * (ι m₂ * Z₁ ^ 2 + ι mₚ * Z₃ ^ 2) = 0 := by linear_combination hcube1
      have hsum := (mul_eq_zero.mp h0).resolve_left hu3Z3
      dsimp [s₁]; rw [map_neg, map_div₀]; field_simp [hZ3, hi2]; linear_combination hsum
    · left
      rw [h] at hcube1
      have h0 : (u₃ * Z₃) ^ 3 * (ι m₂ * Z₁ ^ 2 - ι mₚ * Z₃ ^ 2) = 0 := by linear_combination hcube1
      have hsum := (mul_eq_zero.mp h0).resolve_left hu3Z3
      dsimp [s₁]; rw [map_div₀]; field_simp [hZ3, hi2]; linear_combination hsum
  have hs2_sq : s₂ ^ 2 = ι (mₚ / m₁) ∨ s₂ ^ 2 = ι (-(mₚ / m₁)) := by
    have he2 : u₂ * Z₂ = u₃ * Z₃ ∨ u₂ * Z₂ = -(u₃ * Z₃) := sq_eq_sq_iff_eq_or_eq_neg.mp huZ2
    have hcube2 : ι mₚ * (u₂ * Z₂) ^ 3 * Z₃ ^ 2 = ι m₁ * (u₃ * Z₃) ^ 3 * Z₂ ^ 2 := by
      linear_combination Z₂ ^ 2 * Z₃ ^ 2 * hF2
    have hu3Z3 : (u₃ * Z₃) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hu3 hZ3)
    rcases he2 with h | h
    · left
      rw [h] at hcube2
      have h0 : (u₃ * Z₃) ^ 3 * (ι m₁ * Z₂ ^ 2 - ι mₚ * Z₃ ^ 2) = 0 := by linear_combination -hcube2
      have hsum := (mul_eq_zero.mp h0).resolve_left hu3Z3
      dsimp [s₂]; rw [map_div₀]; field_simp [hZ3, hi1]; linear_combination hsum
    · right
      rw [h] at hcube2
      have h0 : (u₃ * Z₃) ^ 3 * (ι m₁ * Z₂ ^ 2 + ι mₚ * Z₃ ^ 2) = 0 := by linear_combination -hcube2
      have hsum := (mul_eq_zero.mp h0).resolve_left hu3Z3
      dsimp [s₂]; rw [map_neg, map_div₀]; field_simp [hZ3, hi1]; linear_combination hsum
  -- Eliminate s₁, s₂: since s₁ = s₂ + 1, (s₁² - s₂² - 1)² = 4 * s₂²!
  have helim : (s₁ ^ 2 - s₂ ^ 2 - 1) ^ 2 = 4 * s₂ ^ 2 := by
    have h1 : s₁ = s₂ + 1 := by linear_combination hs_sub
    rw [h1]; ring
  -- Push back to ℝ via injectivity of ι!
  obtain ⟨eA, heA, hs1_eq⟩ : ∃ eA : ℝ, (eA = 1 ∨ eA = -1) ∧ s₁ ^ 2 = ι (eA * (mₚ / m₂)) := by
    rcases hs1_sq with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  obtain ⟨eB, heB, hs2_eq⟩ : ∃ eB : ℝ, (eB = 1 ∨ eB = -1) ∧ s₂ ^ 2 = ι (eB * (mₚ / m₁)) := by
    rcases hs2_sq with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  rw [hs1_eq, hs2_eq] at helim
  have hreal : (eA * (mₚ / m₂) - eB * (mₚ / m₁) - 1) ^ 2 = 4 * (eB * (mₚ / m₁)) := by
    apply ι.injective
    simpa only [map_pow, map_sub, map_one, map_mul, map_ofNat] using helim
  rcases hm with ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩
  · rw [hm1', hm2', hmp'] at hreal
    rcases heA with rfl | rfl <;> rcases heB with rfl | rfl <;> norm_num at hreal
  · rw [hm1', hm2', hmp'] at hreal
    rcases heA with rfl | rfl <;> rcases heB with rfl | rfl
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ]
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ]
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ, sq_nonneg μ]
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ, sq_nonneg μ]
  · rw [hm1', hm2', hmp'] at hreal
    rcases heA with rfl | rfl <;> rcases heB with rfl | rfl
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ]
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ, sq_nonneg μ]
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ]
    · field_simp [(show μ ≠ 0 by linarith)] at hreal; nlinarith only [hreal, hμ, sq_nonneg μ]
  · rw [hm1', hm2', hmp'] at hreal
    rcases heA with rfl | rfl <;> rcases heB with rfl | rfl <;>
      nlinarith only [hreal, hμ, sq_nonneg μ]

/-- Pure field contradiction for Subcase 3B-i borderline (`max(v(w₁), v(w₂)) = B`). -/
lemma triple_borderline_contra {F : Type*} [Field F] (ι : ℝ →+* F)
    {μ m₁ m₂ mₚ : ℝ} {u₁ u₂ u₃ : F}
    (hμ : 1 < μ) (hm : ValidMasses μ m₁ m₂ mₚ)
    (hu3 : u₃ ≠ 0)
    (h1 : ι mₚ * u₁ ^ 3 = -(ι (m₁ + m₂) * u₃ ^ 3))
    (h2 : ι mₚ * u₂ ^ 3 = -(ι (m₁ + m₂) * u₃ ^ 3))
    (hlin : ι mₚ * (ι m₁ * u₁ + ι m₂ * u₂) = -(ι m₁ * ι m₂ * u₃)) : False := by
  have hm1p : 0 < m₁ := by rcases hm with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> linarith
  have hm2p : 0 < m₂ := by rcases hm with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> linarith
  have hmpp : 0 < mₚ := by rcases hm with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> linarith
  have hip : ι mₚ ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne hmpp.ne'
  have hi12 : ι (m₁ + m₂) ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne (by linarith)
  have hu1 : u₁ ≠ 0 := by
    intro h0; rw [h0] at h1; simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] at h1
    exact mul_ne_zero hi12 (pow_ne_zero 3 hu3) (neg_eq_zero.mp h1.symm)
  set x : F := u₁ / u₃
  set ω : F := u₂ / u₁
  have hx3 : x ^ 3 = -(ι (m₁ + m₂) / ι mₚ) := by
    dsimp [x]; field_simp [hu3, hip]; linear_combination h1
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]; field_simp [hu1]
    have hsub : ι mₚ * (u₂ ^ 3 - u₁ ^ 3) = 0 := by linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hip)
  have hlin_x : (ι m₁ + ι m₂ * ω) * x = -(ι m₁ * ι m₂ / ι mₚ) := by
    dsimp [x, ω]; field_simp [hu3, hu1, hip]; linear_combination hlin
  have hcube : (ι m₁ + ι m₂ * ω) ^ 3 * ι (m₁ + m₂) * ι mₚ ^ 2 = (ι m₁ * ι m₂) ^ 3 := by
    have hc := congrArg (· ^ 3) hlin_x
    rw [mul_pow, hx3] at hc
    field_simp [hip] at hc
    linear_combination -hc
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
  rcases mul_eq_zero.mp hfac with hω1 | hω2
  · have hω : ω = 1 := sub_eq_zero.mp hω1
    rw [hω, mul_one] at hcube
    have hreal : (m₁ + m₂) ^ 4 * mₚ ^ 2 = (m₁ * m₂) ^ 3 := by
      apply ι.injective
      have : (ι m₁ + ι m₂) ^ 3 * ι (m₁ + m₂) * ι mₚ ^ 2 = ι ((m₁ + m₂) ^ 4 * mₚ ^ 2) := by
        simp only [map_add, map_mul, map_pow]; ring
      rw [this] at hcube
      simpa only [map_mul, map_pow] using hcube
    rcases hm with ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ <;>
      rw [hm1', hm2', hmp'] at hreal <;>
      nlinarith only [hreal, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · -- ω² + ω + 1 = 0: simplify (ι m₁ + ι m₂ * ω)³ using ω² = -ω - 1, ω³ = 1!
    have hexp : (ι m₁ + ι m₂ * ω) ^ 3 =
        ι (m₁ ^ 3 + m₂ ^ 3 - 3 * m₁ * m₂ ^ 2) + ι (3 * m₁ * m₂ * (m₁ - m₂)) * ω := by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      linear_combination (3 * ι m₁ * ι m₂ ^ 2) * hω2 + (ι m₂ ^ 3) * hω3
    rw [hexp] at hcube
    by_cases h12 : m₁ = m₂
    · have hm11 : m₁ = 1 ∧ m₂ = 1 := by
        rcases hm with ⟨h1',h2',_⟩|⟨h1',h2',_⟩|⟨h1',h2',_⟩|⟨h1',h2',_⟩ <;>
          first | exact ⟨h1', h2'⟩ | linarith
      rw [hm11.1, hm11.2] at hcube
      have hreal : -2 * mₚ ^ 2 = 1 := by
        apply ι.injective
        simp only [map_neg, map_mul, map_pow, map_ofNat, map_one]
        have h0 : (1 ^ 3 + 1 ^ 3 - 3 * 1 * 1 ^ 2 : ℝ) = -1 := by norm_num
        have h0' : (3 * 1 * 1 * (1 - 1) : ℝ) = 0 := by norm_num
        have h0'' : (1 + 1 : ℝ) = 2 := by norm_num
        rw [h0, h0', h0''] at hcube
        simp only [map_neg, map_one, map_zero, zero_mul, add_zero, map_ofNat, mul_one, one_pow] at hcube
        linear_combination hcube
      nlinarith only [hreal, sq_nonneg mₚ]
    · -- m₁ ≠ m₂: ω lies in ι(ℝ), contradicting ω² + ω + 1 = 0!
      set d : ℝ := 3 * m₁ * m₂ * (m₁ - m₂) * (m₁ + m₂) * mₚ ^ 2
      have hd : d ≠ 0 := by
        dsimp [d]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) hm1p.ne') hm2p.ne') (sub_ne_zero.mpr h12)) (by linarith))
          (pow_ne_zero 2 hmpp.ne')
      set r : ℝ := ((m₁ * m₂) ^ 3 - (m₁ ^ 3 + m₂ ^ 3 - 3 * m₁ * m₂ ^ 2) * (m₁ + m₂) * mₚ ^ 2) / d
      have hωr : ω = ι r := by
        have hdi : ι d ≠ 0 := by rw [← map_zero ι]; exact ι.injective.ne hd
        dsimp [r]; rw [map_div₀]; field_simp [hdi]
        simp only [d, map_sub, map_add, map_mul, map_pow, map_ofNat] at hcube ⊢
        linear_combination hcube
      rw [hωr] at hω2
      have hreal : r ^ 2 + r + 1 = 0 := by
        apply ι.injective
        simpa only [map_add, map_pow, map_one, map_zero] using hω2
      nlinarith only [hreal, sq_nonneg (r + 1 / 2)]

/-! ### Section 2: Complex Norm Helpers & Euler Branch I Contradiction -/

lemma close_t_sq_trichotomy {a e₂ : ℝ} {t : ℂ}
    (ha : 1 ≤ a) (he₂ : e₂ = 1 ∨ e₂ = -1)
    (ht_le : ‖t‖ ≤ 1) (hs_ge : 1 / 2 ≤ ‖1 - t‖)
    (hclose : ‖t ^ 2 + (a * e₂ : ℂ)‖ < 1 / 2) :
    (e₂ = -1 ∧ 5 / 2 ≤ ‖1 - t‖ ^ 2) ∨
    (e₂ = 1 ∧ 7 / 8 ≤ |((1 - t) ^ 2).im| ∧ 3 / 4 ≤ ‖1 - t‖ ^ 2 ∧
      ‖1 - t‖ ^ 2 ≤ 11 / 4 ∧ 1 / 2 ≤ ‖t‖ ^ 2) := by
  set x : ℝ := t.re
  set y : ℝ := t.im
  have hr2 : x ^ 2 + y ^ 2 ≤ 1 := by
    have h1 := cnorm_sq t
    have h2 : ‖t‖ ^ 2 ≤ 1 := by nlinarith only [ht_le, norm_nonneg t]
    linarith
  have hs2_eq : ‖1 - t‖ ^ 2 = (1 - x) ^ 2 + y ^ 2 := by
    have h := cnorm_sq (1 - t); simp at h; linarith
  have hs2_ge : 1 / 4 ≤ (1 - x) ^ 2 + y ^ 2 := by
    have h1 : (1 / 4 : ℝ) ≤ ‖1 - t‖ ^ 2 := by nlinarith only [hs_ge]
    linarith
  have hc2 : (x ^ 2 - y ^ 2 + a * e₂) ^ 2 + (2 * x * y) ^ 2 < 1 / 4 := by
    have h1 := cnorm_sq (t ^ 2 + (a * e₂ : ℂ))
    have hre : (t ^ 2 + (a * e₂ : ℂ)).re = x ^ 2 - y ^ 2 + a * e₂ := by
      simp [csq_re, x, y, ← Complex.ofReal_mul]
    have him : (t ^ 2 + (a * e₂ : ℂ)).im = 2 * x * y := by
      simp [csq_im, x, y, ← Complex.ofReal_mul]
    rw [hre, him] at h1
    have h2 : ‖t ^ 2 + (a * e₂ : ℂ)‖ ^ 2 < 1 / 4 := by nlinarith only [hclose, norm_nonneg (t ^ 2 + (a * e₂ : ℂ))]
    linarith
  rcases he₂ with rfl | rfl
  · right
    have hre_le : x ^ 2 - y ^ 2 + a < 1 / 2 := by
      nlinarith only [hc2, sq_nonneg (2 * x * y)]
    have hy2_gt : 1 / 2 < y ^ 2 + (1 - a) := by
      nlinarith only [hre_le, sq_nonneg x]
    have hy2 : 1 / 2 < y ^ 2 := by linarith
    have hxy_sq : 4 * x ^ 2 * y ^ 2 < 1 / 4 := by
      nlinarith only [hc2, sq_nonneg (x ^ 2 - y ^ 2 + a * 1)]
    have hx2_small : x ^ 2 < 1 / 8 := by nlinarith only [hxy_sq, hy2]
    have habsx : |x| < 3 / 8 := by
      have h1 : x ^ 2 < (3 / 8 : ℝ) ^ 2 := by linarith
      have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith only [h1, h2, abs_nonneg x]
    have hx_lt : x < 3 / 8 := (abs_lt.mp habsx).2
    have hx_gt : -(3 / 8 : ℝ) < x := (abs_lt.mp habsx).1
    have h1mx : 5 / 8 < 1 - x := by linarith
    have habsy : 7 / 10 < |y| := by
      have h1 : (7 / 10 : ℝ) ^ 2 < y ^ 2 := by linarith
      have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith only [h1, h2, abs_nonneg y]
    have him_eq : |((1 - t) ^ 2).im| = 2 * (1 - x) * |y| := by
      have h1 : ((1 - t) ^ 2).im = -2 * (1 - x) * y := by
        rw [csq_im]; simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        dsimp only [x, y]; ring
      rw [h1, show -2 * (1 - x) * y = -(2 * (1 - x)) * y by ring, abs_mul, abs_neg,
        abs_of_pos (by linarith)]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [him_eq]; nlinarith only [h1mx, habsy]
    · rw [hs2_eq]; nlinarith only [h1mx, hy2]
    · rw [hs2_eq]; nlinarith only [hx_gt, hr2]
    · rw [cnorm_sq]; nlinarith only [hy2, sq_nonneg x]
  · left
    have hre_gt : -1 / 2 < x ^ 2 - y ^ 2 - a := by
      nlinarith only [hc2, sq_nonneg (2 * x * y)]
    have hx2_gt : 1 / 2 < x ^ 2 := by nlinarith only [hre_gt, ha, sq_nonneg y]
    have hxy_sq : 4 * x ^ 2 * y ^ 2 < 1 / 4 := by
      nlinarith only [hc2, sq_nonneg (x ^ 2 - y ^ 2 + a * (-1))]
    have hy2_small : y ^ 2 < 1 / 8 := by nlinarith only [hxy_sq, hx2_gt]
    have hx_neg : x < -7 / 10 := by
      by_contra h
      push Not at h
      by_cases hx0 : x ≤ 0
      · have : x ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := by nlinarith only [h, hx0]
        linarith
      · push Not at hx0
        have hx_gt : 7 / 10 < x := by
          have : (7 / 10 : ℝ) ^ 2 < x ^ 2 := by linarith
          nlinarith only [this, hx0]
        have : (1 - x) ^ 2 + y ^ 2 < (3 / 10 : ℝ) ^ 2 + 1 / 8 := by
          have : x ≤ 1 := by nlinarith only [hr2, sq_nonneg y]
          nlinarith only [hx_gt, this, hy2_small]
        linarith
    refine ⟨rfl, ?_⟩
    rw [hs2_eq]
    nlinarith only [hx_neg, sq_nonneg y]

lemma norm_one_add_inv_sq_near_one {t : ℂ}
    (ht_le : ‖t‖ ≤ 1) (hs_le : ‖1 - t‖ ≤ 1 / 2) (ht0 : t ≠ 0) :
    5 / 4 ≤ ‖(1 : ℂ) + 1 / t ^ 2‖ := by
  have hr2 : ‖t‖ ^ 2 ≤ 1 := by nlinarith only [ht_le, norm_nonneg t]
  have hs2 : (1 - t.re) ^ 2 + t.im ^ 2 ≤ 1 / 4 := by
    have h1 := cnorm_sq (1 - t)
    have h2 : ‖1 - t‖ ^ 2 ≤ 1 / 4 := by nlinarith only [hs_le, norm_nonneg (1 - t)]
    simp at h1; linarith
  have hnum_re : 5 / 4 ≤ (t ^ 2 + 1).re := by
    have h1 : (t ^ 2 + 1).re = t.re ^ 2 - t.im ^ 2 + 1 := by simp [csq_re]
    nlinarith only [h1, hs2, sq_nonneg (t.re - 1 / 2)]
  have hnum : 5 / 4 ≤ ‖t ^ 2 + 1‖ :=
    hnum_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have heq : (1 : ℂ) + 1 / t ^ 2 = (t ^ 2 + 1) / t ^ 2 := by field_simp [ht0]
  rw [heq, norm_div, norm_pow, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ht0))]
  nlinarith only [hnum, hr2]

lemma norm_one_add_inv_sub_sq_small_t {t : ℂ}
    (hr : ‖t‖ ≤ 1 / 3) (ht1 : t ≠ 1) :
    73 / 64 ≤ ‖(1 : ℂ) + 1 / (1 - t) ^ 2‖ := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hx : |t.re| ≤ 1 / 3 := (Complex.abs_re_le_norm t).trans hr
  have hy : |t.im| ≤ 1 / 3 := (Complex.abs_im_le_norm t).trans hr
  have hx_le : t.re ≤ 1 / 3 := (abs_le.mp hx).2
  have hx_ge : -(1 / 3 : ℝ) ≤ t.re := (abs_le.mp hx).1
  have hy2 : t.im ^ 2 ≤ 1 / 9 := by nlinarith only [hy, sq_abs t.im, abs_nonneg t.im]
  set u : ℂ := 1 - t
  have hu_re_ge : 2 / 3 ≤ u.re := by simp [u]; linarith
  have hu_re_le : u.re ≤ 4 / 3 := by simp [u]; linarith
  have hu_im2 : u.im ^ 2 ≤ 1 / 9 := by simp [u]; linarith
  have hre : ‖u ^ 2 + 1‖ ≥ (u ^ 2 + 1).re := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hre_eq : (u ^ 2 + 1).re = u.re ^ 2 - u.im ^ 2 + 1 := by simp [csq_re]
  have hnum : (73 / 64 : ℝ) * ‖u‖ ^ 2 ≤ ‖u ^ 2 + 1‖ := by
    have hu_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := cnorm_sq u
    have h1 : (73 / 64 : ℝ) * (u.re ^ 2 + u.im ^ 2) ≤ u.re ^ 2 - u.im ^ 2 + 1 := by
      have : u.re ^ 2 ≤ 16 / 9 := by nlinarith only [hu_re_ge, hu_re_le]
      nlinarith only [this, hu_im2]
    linarith
  have heq : (1 : ℂ) + 1 / u ^ 2 = (u ^ 2 + 1) / u ^ 2 := by field_simp [h1t]
  change 73 / 64 ≤ ‖(1 : ℂ) + 1 / u ^ 2‖
  rw [heq, norm_div, norm_pow, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1t))]
  exact hnum

lemma norm_one_add_inv_sub_sq_ge_one {t : ℂ}
    (ht_le : ‖t‖ ≤ 1) (ht1 : t ≠ 1) :
    1 ≤ ‖(1 : ℂ) + 1 / (1 - t) ^ 2‖ := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  set u : ℂ := 1 - t
  have hu_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := cnorm_sq u
  have hdisk : u.re ^ 2 + u.im ^ 2 ≤ 2 * u.re := by
    have h1 : t.re ^ 2 + t.im ^ 2 ≤ 1 := by
      have := cnorm_sq t
      have : ‖t‖ ^ 2 ≤ 1 := by nlinarith only [ht_le, norm_nonneg t]
      linarith
    have hre : u.re = 1 - t.re := by simp [u]
    have him : u.im = -t.im := by simp [u]
    rw [hre, him]; nlinarith only [h1]
  -- ‖u² + 1‖² - ‖u‖⁴ = 1 + 2*(u.re² - u.im²) = 1 + 4*u.re² - 2*(u.re² + u.im²) ≥ 1 + 4*u.re² - 4*u.re = (2*u.re - 1)² ≥ 0!
  have hsq : ‖u‖ ^ 4 ≤ ‖u ^ 2 + 1‖ ^ 2 := by
    have h1 : ‖u ^ 2 + 1‖ ^ 2 = (u.re ^ 2 - u.im ^ 2 + 1) ^ 2 + (2 * u.re * u.im) ^ 2 := by
      have := cnorm_sq (u ^ 2 + 1)
      have hre : (u ^ 2 + 1).re = u.re ^ 2 - u.im ^ 2 + 1 := by simp [csq_re]
      have him : (u ^ 2 + 1).im = 2 * u.re * u.im := by simp [csq_im]
      rw [hre, him] at this; exact this
    have h2 : ‖u ^ 2 + 1‖ ^ 2 - ‖u‖ ^ 4 = 1 + 2 * (u.re ^ 2 - u.im ^ 2) := by
      rw [h1, show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, hu_sq]; ring
    nlinarith only [h2, hdisk, sq_nonneg (2 * u.re - 1)]
  have hle : ‖u‖ ^ 2 ≤ ‖u ^ 2 + 1‖ := by
    have h1 : (‖u‖ ^ 2) ^ 2 ≤ ‖u ^ 2 + 1‖ ^ 2 := by linarith
    nlinarith only [h1, sq_nonneg ‖u‖, norm_nonneg (u ^ 2 + 1)]
  have heq : (1 : ℂ) + 1 / u ^ 2 = (u ^ 2 + 1) / u ^ 2 := by field_simp [h1t]
  change 1 ≤ ‖(1 : ℂ) + 1 / u ^ 2‖
  rw [heq, norm_div, norm_pow, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1t))]
  linarith

lemma norm_one_add_inv_sub_sq_ge_five_fourths {t : ℂ}
    (ht_le : ‖t‖ ≤ 1) (hs_le : ‖1 - t‖ ≤ 3 / 4) (ht1 : t ≠ 1) :
    5 / 4 ≤ ‖(1 : ℂ) + 1 / (1 - t) ^ 2‖ := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  set u : ℂ := 1 - t
  have hu_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := cnorm_sq u
  have hdisk : u.re ^ 2 + u.im ^ 2 ≤ 2 * u.re := by
    have h1 : t.re ^ 2 + t.im ^ 2 ≤ 1 := by
      have := cnorm_sq t
      have : ‖t‖ ^ 2 ≤ 1 := by nlinarith only [ht_le, norm_nonneg t]
      linarith
    have hre : u.re = 1 - t.re := by simp [u]
    have him : u.im = -t.im := by simp [u]
    rw [hre, him]; nlinarith only [h1]
  have hu2_le : ‖u‖ ^ 2 ≤ 9 / 16 := by nlinarith only [hs_le, norm_nonneg u]
  have hsq : ((5 / 4 : ℝ) * ‖u‖ ^ 2) ^ 2 ≤ ‖u ^ 2 + 1‖ ^ 2 := by
    have h1 : ‖u ^ 2 + 1‖ ^ 2 = (u.re ^ 2 - u.im ^ 2 + 1) ^ 2 + (2 * u.re * u.im) ^ 2 := by
      have := cnorm_sq (u ^ 2 + 1)
      have hre : (u ^ 2 + 1).re = u.re ^ 2 - u.im ^ 2 + 1 := by simp [csq_re]
      have him : (u ^ 2 + 1).im = 2 * u.re * u.im := by simp [csq_im]
      rw [hre, him] at this; exact this
    have h2 : ‖u ^ 2 + 1‖ ^ 2 - ((5 / 4 : ℝ) * ‖u‖ ^ 2) ^ 2 =
        1 + 2 * (u.re ^ 2 - u.im ^ 2) - (9 / 16 : ℝ) * (‖u‖ ^ 2) ^ 2 := by
      rw [h1, hu_sq]; ring
    have h4u : ‖u‖ ^ 4 ≤ 4 * u.re ^ 2 := by
      have hnn : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
      rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, hu_sq]
      nlinarith only [hdisk, sq_nonneg u.re, sq_nonneg u.im]
    have hfinal : 0 ≤ 1 - 2 * ‖u‖ ^ 2 + (7 / 16 : ℝ) * (‖u‖ ^ 2) ^ 2 := by
      have hR : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
      have hident : 1 - 2 * ‖u‖ ^ 2 + (7 / 16 : ℝ) * (‖u‖ ^ 2) ^ 2 =
          (7 / 16 : ℝ) * (9 / 16 - ‖u‖ ^ 2) ^ 2 + (193 / 128 : ℝ) * (9 / 16 - ‖u‖ ^ 2) + 55 / 4096 := by ring
      have hdiff : 0 ≤ 9 / 16 - ‖u‖ ^ 2 := by linarith
      rw [hident]; positivity
    have hlink : 1 + 2 * (u.re ^ 2 - u.im ^ 2) - (9 / 16 : ℝ) * (‖u‖ ^ 2) ^ 2 ≥
        1 - 2 * ‖u‖ ^ 2 + (7 / 16 : ℝ) * (‖u‖ ^ 2) ^ 2 := by
      have heq' : 1 + 2 * (u.re ^ 2 - u.im ^ 2) = 1 + 4 * u.re ^ 2 - 2 * ‖u‖ ^ 2 := by rw [hu_sq]; ring
      have hpow : (‖u‖ ^ 2) ^ 2 = ‖u‖ ^ 4 := by ring
      linarith
    linarith
  have hle : (5 / 4 : ℝ) * ‖u‖ ^ 2 ≤ ‖u ^ 2 + 1‖ := by
    nlinarith only [hsq, sq_nonneg ‖u‖, norm_nonneg (u ^ 2 + 1)]
  have heq : (1 : ℂ) + 1 / u ^ 2 = (u ^ 2 + 1) / u ^ 2 := by field_simp [h1t]
  change 5 / 4 ≤ ‖(1 : ℂ) + 1 / u ^ 2‖
  rw [heq, norm_div, norm_pow, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1t))]
  exact hle

/-- Helper: for `mₚ = 1` and `‖1 - t‖ ≤ 1/2`, equation (D) directly bounds `M * ‖cfac‖^3`. -/
lemma euler_s_half_mp1 {μ m₁ m₂ e₂ e₃ M : ℝ} {t cfac : ℂ}
    (hμ : 1 < μ) (hm1 : 0 < m₁) (hm2 : 0 < m₂)
    (hm : ValidMasses μ m₁ m₂ 1)
    (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (_ht_le : ‖t‖ ≤ 1)
    (hMnn : 0 ≤ M)
    (hD : M * ‖(1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ =
      (5 + μ) * ‖1 - t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖cfac‖ ^ 3)
    (hcfac_le : ‖cfac‖ ≤ m₁ * 1 + m₂ * 1 / ‖t‖ + m₁ * m₂ / ‖1 - t‖)
    (hs_half : ‖1 - t‖ ≤ 1 / 2) : False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr ht1.symm)
  have hrs_ge : 1 ≤ r + s := by
    have h1 : (1 : ℝ) = ‖t + (1 - t)‖ := by simp
    rw [h1]; exact norm_add_le t (1 - t)
  have hr_half : 1 / 2 ≤ r := by linarith
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  have hDD : (3 / 8 : ℝ) * (m₁ + m₂) / s ^ 2 ≤
      ‖(1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ := by
    have htri := norm_sub_norm_le
      (((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2)
      (-((1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2)))
    rw [sub_neg_eq_add, norm_neg] at htri
    have hcomm : ((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2 + (1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) =
        (1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2 := by ring
    rw [hcomm] at htri
    have h1 : ‖((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ = (m₁ + m₂) / s ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), he3_norm, mul_one, hs]
    have h2 : ‖(1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2)‖ ≤ 5 := by
      rw [one_mul]
      calc ‖(1 : ℂ) - (e₂ : ℂ) / t ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(e₂ : ℂ) / t ^ 2‖ := norm_sub_le _ _
        _ = 1 + 1 / r ^ 2 := by rw [norm_one, norm_div, norm_pow, he2_norm, hr]
        _ ≤ 1 + 4 := by
          have : 1 / r ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hrpos)]; nlinarith only [hr_half]
          linarith
        _ = 5 := by norm_num
    have h3 : 5 ≤ (5 / 8 : ℝ) * (m₁ + m₂) / s ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hspos)]
      have hm12 : 2 ≤ m₁ + m₂ := by
        rcases hm with ⟨h1',h2',_⟩|⟨h1',h2',_⟩|⟨h1',h2',_⟩|⟨_,_,h3'⟩ <;> linarith
      nlinarith only [hs_half, hspos, hm12]
    have hsub : (m₁ + m₂) / s ^ 2 - (5 / 8 : ℝ) * (m₁ + m₂) / s ^ 2 = (3 / 8 : ℝ) * (m₁ + m₂) / s ^ 2 := by ring
    linarith
  have hM_le : M ≤ (8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) * s ^ 3 := by
    have h1 : M * ((3 / 8 : ℝ) * (m₁ + m₂) / s ^ 2) ≤ (5 + μ) * s := by
      calc M * ((3 / 8 : ℝ) * (m₁ + m₂) / s ^ 2)
          ≤ M * ‖(1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) +
              ((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ :=
            mul_le_mul_of_nonneg_left hDD hMnn
        _ = (5 + μ) * s := hD
    have hpos : 0 < (3 / 8 : ℝ) * (m₁ + m₂) / s ^ 2 := by positivity
    have h2 := (le_div_iff₀ hpos).mpr h1
    have hrew : (5 + μ) * s / ((3 / 8 : ℝ) * (m₁ + m₂) / s ^ 2) =
        (8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) * s ^ 3 := by
      field_simp [hspos.ne', (add_pos hm1 hm2).ne']
    linarith
  have hsc : s * ‖cfac‖ ≤ (m₁ + 2 * m₂) / 2 + m₁ * m₂ := by
    have h1 : s * ‖cfac‖ ≤ s * (m₁ * 1 + m₂ * 1 / r + m₁ * m₂ / s) :=
      mul_le_mul_of_nonneg_left hcfac_le hspos.le
    have h2 : s * (m₁ * 1 + m₂ * 1 / r + m₁ * m₂ / s) =
        s * (m₁ + m₂ / r) + m₁ * m₂ := by field_simp [hspos.ne']
    have h3 : m₂ / r ≤ 2 * m₂ := by rw [div_le_iff₀ hrpos]; nlinarith only [hr_half, hm2]
    nlinarith only [h1, h2, h3, hs_half, hspos, hm1, hm2]
  have hprod : M * ‖cfac‖ ^ 3 ≤
      (8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) * ((m₁ + 2 * m₂) / 2 + m₁ * m₂) ^ 3 := by
    have h1 : M * ‖cfac‖ ^ 3 ≤
        ((8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) * s ^ 3) * ‖cfac‖ ^ 3 :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)
    have h2 : ((8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) * s ^ 3) * ‖cfac‖ ^ 3 =
        (8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) * (s * ‖cfac‖) ^ 3 := by ring
    have h3 : (s * ‖cfac‖) ^ 3 ≤ ((m₁ + 2 * m₂) / 2 + m₁ * m₂) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsc 3
    have h4 : 0 ≤ (8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) := by positivity
    nlinarith only [h1, h2, h3, h4]
  have hfin : (5 * (2 + μ)) ^ 3 * (m₁ + m₂) <
      (8 / 3 : ℝ) * (5 + μ) * ((m₁ + 2 * m₂) / 2 + m₁ * m₂) ^ 3 := by
    have hlt := hgoal.trans_le hprod
    have hm12 := mul_lt_mul_of_pos_right hlt (add_pos hm1 hm2)
    have hrew : (8 / 3 : ℝ) * ((5 + μ) / (m₁ + m₂)) * ((m₁ + 2 * m₂) / 2 + m₁ * m₂) ^ 3 *
        (m₁ + m₂) = (8 / 3 : ℝ) * (5 + μ) * ((m₁ + 2 * m₂) / 2 + m₁ * m₂) ^ 3 := by
      field_simp [(add_pos hm1 hm2).ne']
    linarith
  rcases hm with ⟨hm1', hm2', _⟩ | ⟨hm1', hm2', _⟩ | ⟨hm1', hm2', _⟩ | ⟨_, _, hmp'⟩
  · rw [hm1', hm2'] at hfin
    nlinarith only [hμ, hfin, sq_nonneg μ]
  · rw [hm1', hm2'] at hfin
    nlinarith only [hμ, hfin, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · rw [hm1', hm2'] at hfin
    nlinarith only [hμ, hfin, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · linarith

lemma euler_case_all1 {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 1 < μ) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_le : ‖t‖ ≤ 1) (hMnn : 0 ≤ M)
    (hA : M * ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ = (3 + μ) * ‖(1 : ℂ) + t‖)
    (hB : M * ‖(1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖((4 + μ : ℝ) : ℂ) - t‖)
    (hD : M * ‖(1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((1 + 1 : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ =
      (5 + μ) * ‖1 - t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(1 : ℂ) + (e₂ : ℂ) / t + (e₃ : ℂ) / (1 - t)‖ ^ 3) :
    False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (1 : ℂ) + (e₂ : ℂ) / t + (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr h1t
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  have hcfac_le : ‖cfac‖ ≤ 1 + 1 / r + 1 / s := by
    dsimp only [cfac]
    have h1 := norm_add_le ((1 : ℂ) + (e₂ : ℂ) / t) ((e₃ : ℂ) / (1 - t))
    have h2 := norm_add_le (1 : ℂ) ((e₂ : ℂ) / t)
    have h3 : ‖(e₂ : ℂ) / t‖ = 1 / r := by rw [norm_div, he2_norm, hr]
    have h4 : ‖(e₃ : ℂ) / (1 - t)‖ = 1 / s := by rw [norm_div, he3_norm, hs]
    rw [norm_one] at h2
    linarith
  by_cases hs_half : s ≤ 1 / 2
  · exact euler_s_half_mp1 hμ zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl, rfl⟩)
      he₂ he₃ ht0 ht1 ht_le hMnn hD hgoal (by simpa only [mul_one, one_mul] using hcfac_le) hs_half
  push Not at hs_half
  by_cases hr_half : r ≤ 1 / 2
  · have hDA : 1 / r ^ 2 - 1 ≤ ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by
      have h1 := norm_sub_norm_le ((e₂ : ℂ) / t ^ 2) (-1 : ℂ)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, norm_div, norm_pow, he2_norm, hr] at h1
      exact h1
    have h4r2 : 4 ≤ 1 / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hrpos)]; nlinarith only [hr_half, hrpos]
    have hDA3 : 3 ≤ ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by linarith
    have hDB_le : ‖(1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ ≤ 5 := by
      have h1 := norm_add_le (1 : ℂ) ((e₃ : ℂ) / (1 - t) ^ 2)
      rw [norm_one, norm_div, norm_pow, he3_norm, hs] at h1
      have h2 : 1 / s ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hspos)]; nlinarith only [hs_half]
      linarith
    have hNA_le : (3 + μ) * ‖(1 : ℂ) + t‖ ≤ (3 + μ) * (3 / 2) := by
      have h1 : ‖(1 : ℂ) + t‖ ≤ 3 / 2 := by
        have := norm_add_le (1 : ℂ) t; rw [norm_one, hr] at this; linarith
      nlinarith only [h1, hμ]
    have hNB_ge : 7 / 2 + μ ≤ ‖((4 + μ : ℝ) : ℂ) - t‖ := by
      have h1 := norm_sub_norm_le (((4 + μ : ℝ) : ℂ)) t
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1
      linarith
    have hM_le : M ≤ (3 + μ) / 2 := by
      have : 3 * M ≤ (3 + μ) * (3 / 2) := by nlinarith only [hA, hDA3, hNA_le, hMnn]
      linarith
    have hr_lb : 1 / 3 ≤ r := by
      have h1 : 7 / 2 + μ ≤ M * 5 := by nlinarith only [hB, hDB_le, hNB_ge, hMnn]
      have h2 : M * (1 / r ^ 2 - 1) ≤ (3 + μ) * (3 / 2) := by nlinarith only [hA, hDA, hNA_le, hMnn]
      have hMpos : 0 < M := by linarith
      have hm : (7 / 2 + μ) * (M * (1 / r ^ 2 - 1)) ≤ M * 5 * ((3 + μ) * (3 / 2)) :=
        mul_le_mul h1 h2 (mul_nonneg hMnn (by linarith)) (by positivity)
      have h3 : (7 / 2 + μ) * (1 / r ^ 2 - 1) ≤ 5 * ((3 + μ) * (3 / 2)) := by
        have hrew1 : (7 / 2 + μ) * (M * (1 / r ^ 2 - 1)) = M * ((7 / 2 + μ) * (1 / r ^ 2 - 1)) := by ring
        have hrew2 : M * 5 * ((3 + μ) * (3 / 2)) = M * (5 * ((3 + μ) * (3 / 2))) := by ring
        nlinarith only [hm, hrew1, hrew2, hMpos]
      have h4 : 1 / r ^ 2 ≤ 9 := by nlinarith only [h3, hμ]
      have h5' : 1 ≤ 9 * r ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos hrpos)).mp h4; linarith
      nlinarith only [h5', hrpos]
    have hcf6 : ‖cfac‖ ≤ 6 := by
      have h1 : 1 / r ≤ 3 := by rw [div_le_iff₀ hrpos]; linarith
      have h2 : 1 / s ≤ 2 := by rw [div_le_iff₀ hspos]; linarith
      linarith
    have hc3 : M * ‖cfac‖ ^ 3 ≤ ((3 + μ) / 2) * 6 ^ 3 :=
      mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf6 3) (by positivity) (by linarith)
    nlinarith only [hgoal, hc3, hμ, sq_nonneg μ]
  · push Not at hr_half
    have hcf5 : ‖cfac‖ ≤ 5 := by
      have h1 : 1 / r ≤ 2 := by rw [div_le_iff₀ hrpos]; linarith
      have h2 : 1 / s ≤ 2 := by rw [div_le_iff₀ hspos]; linarith
      linarith
    have hNA_le : (3 + μ) * ‖(1 : ℂ) + t‖ ≤ 2 * (3 + μ) := by
      have h1 : ‖(1 : ℂ) + t‖ ≤ 2 := by
        have := norm_add_le (1 : ℂ) t; rw [norm_one, hr] at this; linarith
      nlinarith only [h1, hμ]
    have hNB_le : ‖((4 + μ : ℝ) : ℂ) - t‖ ≤ 5 + μ := by
      have h1 := norm_sub_le (((4 + μ : ℝ) : ℂ)) t
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1
      linarith
    have hM_le : M ≤ 4 * (5 + μ) := by
      by_cases hclose : ‖t ^ 2 + ((1 : ℝ) * e₂ : ℂ)‖ < 1 / 2
      · rcases close_t_sq_trichotomy (le_refl 1) he₂ ht_le hs_half.le hclose with
          ⟨_, hs52⟩ | ⟨_, him78, _, hs114, _⟩
        · have hDB : 3 / 5 ≤ ‖(1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-((e₃ : ℂ) / (1 - t) ^ 2))
            rw [sub_neg_eq_add, norm_neg, norm_one, norm_div, norm_pow, he3_norm, hs] at h1
            have h2 : 1 / s ^ 2 ≤ 2 / 5 := by
              rw [div_le_iff₀ (sq_pos_of_pos hspos)]; linarith [hs52]
            linarith
          nlinarith only [hB, hDB, hNB_le, hMnn]
        · have hDB : 7 / 22 ≤ ‖(1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ := by
            have heq : (1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2 =
                ((1 - t) ^ 2 + (e₃ : ℂ)) / (1 - t) ^ 2 := by field_simp [h1t]
            rw [heq, norm_div, norm_pow, hs]
            have hnum : 7 / 8 ≤ ‖(1 - t) ^ 2 + (e₃ : ℂ)‖ := by
              calc (7 / 8 : ℝ) ≤ |((1 - t) ^ 2).im| := him78
                _ = |((1 - t) ^ 2 + (e₃ : ℂ)).im| := by simp
                _ ≤ ‖(1 - t) ^ 2 + (e₃ : ℂ)‖ := Complex.abs_im_le_norm _
            rw [le_div_iff₀ (sq_pos_of_pos hspos)]
            nlinarith only [hnum, hs114]
          nlinarith only [hB, hDB, hNB_le, hMnn]
      · push Not at hclose
        have hDA : 1 / 2 ≤ ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by
          have heq : (1 : ℂ) + (e₂ : ℂ) / t ^ 2 =
              (t ^ 2 + ((1 : ℝ) * e₂ : ℂ)) / t ^ 2 := by
            field_simp [ht0]; push_cast; ring
          rw [heq, norm_div, norm_pow, hr, le_div_iff₀ (sq_pos_of_pos hrpos)]
          have hr2 : r ^ 2 ≤ 1 := by nlinarith only [ht_le, hrpos]
          nlinarith only [hclose, hr2]
        nlinarith only [hA, hDA, hNA_le, hMnn, hμ]
    have hc3 : M * ‖cfac‖ ^ 3 ≤ 4 * (5 + μ) * 5 ^ 3 :=
      mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf5 3) (by positivity) (by linarith)
    nlinarith only [hgoal, hc3, hμ, sq_nonneg μ]


lemma euler_case_m1_small_r {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 1 < μ) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hMnn : 0 ≤ M)
    (hA : M * ‖(μ : ℂ) + (e₂ : ℂ) / t ^ 2‖ = 4 * ‖(μ : ℂ) + t‖)
    (hB : M * ‖(1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖(5 : ℂ) - t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(μ : ℂ) + (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ ^ 3)
    (hr_third : ‖t‖ ≤ 1 / 3) : False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (μ : ℂ) + (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr h1t
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  have hs_ge23 : 2 / 3 ≤ s := by
    have h1 := norm_sub_norm_le (1 : ℂ) t; rw [norm_one, hr] at h1; linarith
  have hs_le43 : s ≤ 4 / 3 := by
    have h1 := norm_sub_le (1 : ℂ) t; rw [norm_one, hr] at h1; linarith
  have hcfac_le : ‖cfac‖ ≤ μ + 1 / r + μ / s := by
    dsimp only [cfac]
    have h1 := norm_add_le ((μ : ℂ) + (e₂ : ℂ) / t) ((μ : ℂ) * (e₃ : ℂ) / (1 - t))
    have h2 := norm_add_le (μ : ℂ) ((e₂ : ℂ) / t)
    have h3 : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h4 : ‖(e₂ : ℂ) / t‖ = 1 / r := by rw [norm_div, he2_norm, hr]
    have h5' : ‖(μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ = μ / s := by
      rw [norm_div, norm_mul, h3, he3_norm, mul_one, hs]
    linarith
  have hNB_le : ‖(5 : ℂ) - t‖ ≤ 16 / 3 := by
    have h1 := norm_sub_le (5 : ℂ) t; rw [show ‖(5 : ℂ)‖ = 5 by norm_num, hr] at h1; linarith
  have hNB_ge : 14 / 3 ≤ ‖(5 : ℂ) - t‖ := by
    have h1 := norm_sub_norm_le (5 : ℂ) t; rw [show ‖(5 : ℂ)‖ = 5 by norm_num, hr] at h1; linarith
  have hNA_le : 4 * ‖(μ : ℂ) + t‖ ≤ 4 * (μ + 1 / 3) := by
    have h1 := norm_add_le (μ : ℂ) t
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1; linarith
  have hDA_lb : 1 / r ^ 2 - μ ≤ ‖(μ : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by
    have h1 := norm_sub_norm_le ((e₂ : ℂ) / t ^ 2) (-(μ : ℂ))
    rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), norm_div, norm_pow, he2_norm, hr] at h1
    exact h1
  have hDB_ub : ‖(1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ ≤ 13 / 4 := by
    have h1 := norm_add_le (1 : ℂ) ((e₃ : ℂ) / (1 - t) ^ 2)
    rw [norm_one, norm_div, norm_pow, he3_norm, hs] at h1
    have h2 : 1 / s ^ 2 ≤ 9 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hspos)]; nlinarith only [hs_ge23]
    linarith
  have hinv_r2 : 1 / r ^ 2 ≤ 4 * μ + 1 := by
    have h1 : M * (1 / r ^ 2 - μ) ≤ 4 * (μ + 1 / 3) := by nlinarith only [hA, hDA_lb, hNA_le, hMnn]
    have h2 : 14 / 3 ≤ M * (13 / 4) := by nlinarith only [hB, hDB_ub, hNB_ge, hMnn]
    have hMpos : 0 < M := by linarith
    have hm : (14 / 3 : ℝ) * (M * (1 / r ^ 2 - μ)) ≤ M * (13 / 4) * (4 * (μ + 1 / 3)) := by
      nlinarith only [h1, h2, hMpos, hμ]
    nlinarith only [hm, hMpos, hμ]
  rcases he₃ with rfl | rfl
  · have hDB_lb : 73 / 64 ≤ ‖(1 : ℂ) + ((1 : ℝ) : ℂ) / (1 - t) ^ 2‖ := by
      simpa using norm_one_add_inv_sub_sq_small_t hr_third ht1
    have hM_le : M ≤ 1024 / 219 := by nlinarith only [hB, hDB_lb, hNB_le, hMnn]
    have hcf_le : ‖cfac‖ ≤ (5 / 2 : ℝ) * μ + 1 / r := by
      have h1 : μ / s ≤ (3 / 2 : ℝ) * μ := by
        rw [div_le_iff₀ hspos]; nlinarith only [hs_ge23, hμ]
      linarith
    have hinv_r_le : 1 / r ≤ (1 / 4 : ℝ) * μ + 9 / 2 := by
      have h1 : (1 / r) ^ 2 ≤ 4 * μ + 1 := by
        have : (1 / r) ^ 2 = 1 / r ^ 2 := by ring
        linarith
      have h2 : 4 * μ + 1 ≤ ((1 / 4 : ℝ) * μ + 9 / 2) ^ 2 := by
        nlinarith only [sq_nonneg (μ - 14)]
      have hpos : 0 ≤ 1 / r := by positivity
      nlinarith only [h1, h2, hpos, hμ]
    have hcf_le2 : ‖cfac‖ ≤ (11 / 4 : ℝ) * μ + 9 / 2 := by linarith
    have hc3 : M * ‖cfac‖ ^ 3 ≤ (1024 / 219 : ℝ) * ((11 / 4 : ℝ) * μ + 9 / 2) ^ 3 :=
      mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le2 3) (by positivity) (by norm_num)
    have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 - (1024 / 219 : ℝ) * ((11 / 4 : ℝ) * μ + 9 / 2) ^ 3 := by
      have hu : 0 ≤ μ - 1 := by linarith
      have hident : (5 * (2 + μ)) ^ 3 - (1024 / 219 : ℝ) * ((11 / 4 : ℝ) * μ + 9 / 2) ^ 3 =
          348901 / 219 + (98359 / 73 : ℝ) * (μ - 1) + (25981 / 73 : ℝ) * (μ - 1) ^ 2 +
          (6079 / 219 : ℝ) * (μ - 1) ^ 3 := by ring
      rw [hident]; positivity
    linarith
  · have hDB_eq : (1 : ℂ) + ((-1 : ℝ) : ℂ) / (1 - t) ^ 2 = -(t * (2 - t)) / (1 - t) ^ 2 := by
      field_simp [h1t]; push_cast; ring
    have hDB_lb : (15 / 16 : ℝ) * r ≤ ‖(1 : ℂ) + ((-1 : ℝ) : ℂ) / (1 - t) ^ 2‖ := by
      rw [hDB_eq, norm_div, norm_neg, norm_mul, norm_pow, hr, hs]
      have h2t : 5 / 3 ≤ ‖(2 : ℂ) - t‖ := by
        have h1 := norm_sub_norm_le (2 : ℂ) t; rw [show ‖(2 : ℂ)‖ = 2 by norm_num, hr] at h1; linarith
      rw [le_div_iff₀ (sq_pos_of_pos hspos)]
      have hs2 : s ^ 2 ≤ 16 / 9 := by nlinarith only [hs_le43, hspos]
      nlinarith only [h2t, hs2, hrpos]
    have hM_le : M * r ≤ 256 / 45 := by nlinarith only [hB, hDB_lb, hNB_le, hMnn]
    have hcf_eq : cfac = -(μ : ℂ) * (t / (1 - t)) + (e₂ : ℂ) / t := by
      dsimp only [cfac]; field_simp [ht0, h1t]; push_cast; ring
    have hcf_le : ‖cfac‖ ≤ (3 / 2 : ℝ) * μ * r + 1 / r := by
      rw [hcf_eq]
      have h1 := norm_add_le (-(μ : ℂ) * (t / (1 - t))) ((e₂ : ℂ) / t)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_div, norm_div, he2_norm, hr, hs] at h1
      have h2 : r / s ≤ (3 / 2 : ℝ) * r := by
        rw [div_le_iff₀ hspos]; nlinarith only [hs_ge23, hrpos]
      nlinarith only [h1, h2, hμ]
    have hcube : ‖cfac‖ ^ 3 ≤ 4 * (((3 / 2 : ℝ) * μ * r) ^ 3 + (1 / r) ^ 3) :=
      (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3).trans
        (add_cube_le_four (by positivity) (by positivity))
    have hprod : M * ‖cfac‖ ^ 3 ≤
        (256 / 45 : ℝ) * 4 * ((27 / 8 : ℝ) * μ ^ 3 * r ^ 2 + (1 / r ^ 2) ^ 2) := by
      have h1 : M * ‖cfac‖ ^ 3 ≤ M * (4 * (((3 / 2 : ℝ) * μ * r) ^ 3 + (1 / r) ^ 3)) :=
        mul_le_mul_of_nonneg_left hcube hMnn
      have h2 : M * (4 * (((3 / 2 : ℝ) * μ * r) ^ 3 + (1 / r) ^ 3)) =
          (M * r) * 4 * ((27 / 8 : ℝ) * μ ^ 3 * r ^ 2 + (1 / r ^ 2) ^ 2) := by
        field_simp [hrpos.ne']; ring
      have h3 : 0 ≤ (27 / 8 : ℝ) * μ ^ 3 * r ^ 2 + (1 / r ^ 2) ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (by norm_num : (0:ℝ) ≤ 4)) h3
      linarith
    have hr2_le : r ^ 2 ≤ 1 / 9 := by nlinarith only [hr_third, hrpos]
    have hinv4 : (1 / r ^ 2) ^ 2 ≤ (4 * μ + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_r2 2
    have hmu3_nn : 0 ≤ μ ^ 3 := by positivity
    have hterm1 : (27 / 8 : ℝ) * μ ^ 3 * r ^ 2 ≤ (3 / 8 : ℝ) * μ ^ 3 := by
      nlinarith only [hr2_le, hmu3_nn]
    nlinarith only [hgoal, hprod, hterm1, hinv4, hμ, sq_nonneg μ, hmu3_nn]


lemma euler_case_m1 {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 1 < μ) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_le : ‖t‖ ≤ 1) (hMnn : 0 ≤ M)
    (hA : M * ‖(μ : ℂ) + (e₂ : ℂ) / t ^ 2‖ = 4 * ‖(μ : ℂ) + t‖)
    (hB : M * ‖(1 : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖(5 : ℂ) - t‖)
    (hD : M * ‖(1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((μ + 1 : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ =
      (5 + μ) * ‖1 - t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(μ : ℂ) + (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ ^ 3) :
    False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (μ : ℂ) + (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr h1t
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  have hcfac_le : ‖cfac‖ ≤ μ + 1 / r + μ / s := by
    dsimp only [cfac]
    have h1 := norm_add_le ((μ : ℂ) + (e₂ : ℂ) / t) ((μ : ℂ) * (e₃ : ℂ) / (1 - t))
    have h2 := norm_add_le (μ : ℂ) ((e₂ : ℂ) / t)
    have h3 : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h4 : ‖(e₂ : ℂ) / t‖ = 1 / r := by rw [norm_div, he2_norm, hr]
    have h5' : ‖(μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ = μ / s := by
      rw [norm_div, norm_mul, h3, he3_norm, mul_one, hs]
    linarith
  by_cases hs_half : s ≤ 1 / 2
  · exact euler_s_half_mp1 hμ (by linarith) zero_lt_one (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      he₂ he₃ ht0 ht1 ht_le hMnn hD hgoal (by simpa only [mul_one, one_mul] using hcfac_le) hs_half
  push Not at hs_half
  by_cases hr_third : r ≤ 1 / 3
  · exact euler_case_m1_small_r hμ he₂ he₃ ht0 ht1 hMnn hA hB hgoal hr_third
  push Not at hr_third
  rcases he₃ with rfl | rfl
  · by_cases hs34 : s ≤ 3 / 4
    · have hDB_lb : 5 / 4 ≤ ‖(1 : ℂ) + ((1 : ℝ) : ℂ) / (1 - t) ^ 2‖ := by
        simpa using norm_one_add_inv_sub_sq_ge_five_fourths ht_le hs34 ht1
      have hNB_le : ‖(5 : ℂ) - t‖ ≤ 19 / 4 := by
        have heq : (5 : ℂ) - t = 4 + (1 - t) := by ring
        rw [heq]
        have h1 := norm_add_le (4 : ℂ) (1 - t); rw [show ‖(4 : ℂ)‖ = 4 by norm_num, hs] at h1; linarith
      have hM_le : M ≤ 19 / 5 := by nlinarith only [hB, hDB_lb, hNB_le, hMnn]
      have hcf_le : ‖cfac‖ ≤ 3 * μ + 3 := by
        have h1 : 1 / r ≤ 3 := by rw [div_le_iff₀ hrpos]; linarith
        have h2 : μ / s ≤ 2 * μ := by rw [div_le_iff₀ hspos]; nlinarith only [hs_half, hμ]
        linarith
      have hc3 : M * ‖cfac‖ ^ 3 ≤ (19 / 5 : ℝ) * (3 * μ + 3) ^ 3 :=
        mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by norm_num)
      nlinarith only [hgoal, hc3, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
    · push Not at hs34
      have hDB_lb : 1 ≤ ‖(1 : ℂ) + ((1 : ℝ) : ℂ) / (1 - t) ^ 2‖ := by
        simpa using norm_one_add_inv_sub_sq_ge_one ht_le ht1
      have hNB_le : ‖(5 : ℂ) - t‖ ≤ 6 := by
        have h1 := norm_sub_le (5 : ℂ) t; rw [show ‖(5 : ℂ)‖ = 5 by norm_num, hr] at h1; linarith
      have hM_le : M ≤ 6 := by nlinarith only [hB, hDB_lb, hNB_le, hMnn]
      have hcf_le : ‖cfac‖ ≤ (7 / 3 : ℝ) * μ + 3 := by
        have h1 : 1 / r ≤ 3 := by rw [div_le_iff₀ hrpos]; linarith
        have h2 : μ / s ≤ (4 / 3 : ℝ) * μ := by rw [div_le_iff₀ hspos]; nlinarith only [hs34, hμ]
        linarith
      have hc3 : M * ‖cfac‖ ^ 3 ≤ 6 * ((7 / 3 : ℝ) * μ + 3) ^ 3 :=
        mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by norm_num)
      nlinarith only [hgoal, hc3, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · have hDB_eq : (1 : ℂ) + ((-1 : ℝ) : ℂ) / (1 - t) ^ 2 = -(t * (2 - t)) / (1 - t) ^ 2 := by
      field_simp [h1t]; push_cast; ring
    have hNB_le : ‖(5 : ℂ) - t‖ ≤ 6 := by
      have h1 := norm_sub_le (5 : ℂ) t; rw [show ‖(5 : ℂ)‖ = 5 by norm_num, hr] at h1; linarith
    have h2mr : 1 ≤ 2 - r := by linarith
    have hDB_lb : r * (2 - r) / s ^ 2 ≤ ‖(1 : ℂ) + ((-1 : ℝ) : ℂ) / (1 - t) ^ 2‖ := by
      rw [hDB_eq, norm_div, norm_neg, norm_mul, norm_pow, hr, hs]
      have h2t : 2 - r ≤ ‖(2 : ℂ) - t‖ := by
        have h1 := norm_sub_norm_le (2 : ℂ) t; rw [show ‖(2 : ℂ)‖ = 2 by norm_num, hr] at h1; exact h1
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2t hrpos.le) (sq_nonneg s)
    have hM_le : M ≤ 6 * s ^ 2 / (r * (2 - r)) := by
      have hpos : 0 < r * (2 - r) / s ^ 2 := by positivity
      have h1 : M * (r * (2 - r) / s ^ 2) ≤ 6 := by nlinarith only [hB, hDB_lb, hNB_le, hMnn]
      have h2 := (le_div_iff₀ hpos).mpr h1
      have hrew : 6 / (r * (2 - r) / s ^ 2) = 6 * s ^ 2 / (r * (2 - r)) := by
        field_simp [hspos.ne', hrpos.ne', (show 2 - r ≠ 0 by linarith)]
      linarith
    have hcf_eq : cfac = -(μ : ℂ) * (t / (1 - t)) + (e₂ : ℂ) / t := by
      dsimp only [cfac]; field_simp [ht0, h1t]; push_cast; ring
    have hcf_le : ‖cfac‖ ≤ μ * (r / s) + 1 / r := by
      rw [hcf_eq]
      have h1 := norm_add_le (-(μ : ℂ) * (t / (1 - t))) ((e₂ : ℂ) / t)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_div, norm_div, he2_norm, hr, hs] at h1
      exact h1
    have hcube : ‖cfac‖ ^ 3 ≤ 4 * ((μ * (r / s)) ^ 3 + (1 / r) ^ 3) :=
      (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3).trans
        (add_cube_le_four (by positivity) (by positivity))
    have hprod : M * ‖cfac‖ ^ 3 ≤
        24 * (μ ^ 3 * (r ^ 2 / (s * (2 - r))) + s ^ 2 / (r ^ 4 * (2 - r))) := by
      have h1 : M * ‖cfac‖ ^ 3 ≤
          (6 * s ^ 2 / (r * (2 - r))) * (4 * ((μ * (r / s)) ^ 3 + (1 / r) ^ 3)) :=
        mul_le_mul hM_le hcube (by positivity) (by positivity)
      have h2 : (6 * s ^ 2 / (r * (2 - r))) * (4 * ((μ * (r / s)) ^ 3 + (1 / r) ^ 3)) =
          24 * (μ ^ 3 * (r ^ 2 / (s * (2 - r))) + s ^ 2 / (r ^ 4 * (2 - r))) := by
        field_simp [hrpos.ne', hspos.ne', (show 2 - r ≠ 0 by linarith)]; ring
      linarith
    have ht1' : r ^ 2 / (s * (2 - r)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith only [ht_le, hrpos]
      nlinarith only [hr2, hs_half, h2mr]
    have hs1r : s ≤ 1 + r := by
      have h1 := norm_sub_le (1 : ℂ) t; rw [norm_one, hr] at h1; exact h1
    have ht2' : s ^ 2 / (r ^ 4 * (2 - r)) ≤ 87 := by
      rw [div_le_iff₀ (by positivity)]
      have hs2' : s ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ hspos.le hs1r 2
      have hpoly : 0 ≤ 87 * (r ^ 4 * (2 - r)) - (1 + r) ^ 2 := by
        set u : ℝ := (3 / 2 : ℝ) * (1 - r)
        set v : ℝ := (3 / 2 : ℝ) * (r - 1 / 3)
        have hu : 0 ≤ u := by dsimp [u]; linarith
        have hv : 0 ≤ v := by dsimp [v]; linarith
        have hident : 87 * (r ^ 4 * (2 - r)) - (1 + r) ^ 2 =
            (1 / 81 : ℝ) * u ^ 5 + (107 / 9 : ℝ) * u ^ 4 * v + (758 / 9 : ℝ) * u ^ 3 * v ^ 2 +
            (1994 / 9 : ℝ) * u ^ 2 * v ^ 3 + (731 / 3 : ℝ) * u * v ^ 4 + 83 * v ^ 5 := by
          dsimp [u, v]; ring
        rw [hident]; positivity
      linarith
    have hmu3_nn : 0 ≤ μ ^ 3 := by positivity
    have hterm1 : μ ^ 3 * (r ^ 2 / (s * (2 - r))) ≤ 2 * μ ^ 3 := by nlinarith only [ht1', hmu3_nn]
    nlinarith only [hgoal, hprod, hterm1, ht2', hμ, sq_nonneg μ, hmu3_nn]


lemma euler_case_m2_ge32 {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 3 / 2 ≤ μ) (he₂ : e₂ = 1 ∨ e₂ = -1)
    (ht0 : t ≠ 0) (ht_le : ‖t‖ ≤ 1) (hMnn : 0 ≤ M)
    (hA : M * ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t ^ 2‖ = 4 * ‖(1 : ℂ) + (μ : ℂ) * t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ ^ 3)
    (hcfac_le : ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ ≤ 1 + μ / ‖t‖ + μ / ‖1 - t‖)
    (hs_half : 1 / 2 < ‖1 - t‖) (hr_half : 1 / 2 < ‖t‖) : False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := by linarith
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [ht_le, hrpos]
  have hDA_lb : μ / r ^ 2 - 1 ≤ ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t ^ 2‖ := by
    have h1 := norm_sub_norm_le ((μ : ℂ) * (e₂ : ℂ) / t ^ 2) (-1 : ℂ)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), he2_norm, mul_one, hr] at h1
    exact h1
  have hpos_da : 0 < μ / r ^ 2 - 1 := by
    have : μ ≤ μ / r ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hrpos)]; nlinarith only [hr2_le, hμ]
    linarith
  have hNA_le : 4 * ‖(1 : ℂ) + (μ : ℂ) * t‖ ≤ 4 * (1 + μ * r) := by
    have h1 := norm_add_le (1 : ℂ) ((μ : ℂ) * t)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1
    linarith
  have hM_le : M ≤ 4 * (1 + μ * r) * r ^ 2 / (μ - r ^ 2) := by
    have h1 : M * (μ / r ^ 2 - 1) ≤ 4 * (1 + μ * r) := by nlinarith only [hA, hDA_lb, hNA_le, hMnn]
    have h2 := (le_div_iff₀ hpos_da).mpr h1
    have hrew : 4 * (1 + μ * r) / (μ / r ^ 2 - 1) =
        4 * (1 + μ * r) * r ^ 2 / (μ - r ^ 2) := by
      field_simp [hrpos.ne', (show μ - r ^ 2 ≠ 0 by linarith)]
    linarith
  have hrc : r * ‖cfac‖ ≤ r + μ + 2 * μ * r := by
    have h1 : r * ‖cfac‖ ≤ r * (1 + μ / r + μ / s) := mul_le_mul_of_nonneg_left hcfac_le hrpos.le
    have h2 : μ / s ≤ 2 * μ := by rw [div_le_iff₀ hspos]; nlinarith only [hs_half, hμ]
    have h3 : r * (1 + μ / r + μ / s) = r + μ + r * (μ / s) := by field_simp [hrpos.ne']
    have h4 : r * (μ / s) ≤ r * (2 * μ) := mul_le_mul_of_nonneg_left h2 hrpos.le
    linarith
  have hprod : M * ‖cfac‖ ^ 3 ≤
      4 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 / (r * (μ - r ^ 2)) := by
    have h1 : M * ‖cfac‖ ^ 3 ≤
        (4 * (1 + μ * r) * r ^ 2 / (μ - r ^ 2)) * ‖cfac‖ ^ 3 :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)
    have h2 : (4 * (1 + μ * r) * r ^ 2 / (μ - r ^ 2)) * ‖cfac‖ ^ 3 =
        4 * (1 + μ * r) * (r * ‖cfac‖) ^ 3 / (r * (μ - r ^ 2)) := by
      field_simp [hrpos.ne', (show μ - r ^ 2 ≠ 0 by linarith)]
    have h3 : (r * ‖cfac‖) ^ 3 ≤ (r + μ + 2 * μ * r) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hrc 3
    have h4 : 0 < r * (μ - r ^ 2) := mul_pos hrpos (by linarith)
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) h4.le)
  have hfin : (5 * (2 + μ)) ^ 3 * (r * (μ - r ^ 2)) <
      4 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 := by
    have hpos : 0 < r * (μ - r ^ 2) := mul_pos hrpos (by linarith)
    have hlt := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) hpos
    rwa [div_mul_cancel₀ _ hpos.ne'] at hlt
  have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 * (r * (μ - r ^ 2)) -
      4 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 := by
    set u : ℝ := μ - 3 / 2
    set p : ℝ := 2 * (r - 1 / 2)
    set q : ℝ := 2 * (1 - r)
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hp : 0 ≤ p := by dsimp [p]; linarith
    have hq : 0 ≤ q := by dsimp [q]; linarith
    have hident : (5 * (2 + μ)) ^ 3 * (r * (μ - r ^ 2)) -
        4 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 =
        ((195167 / 64 : ℝ) * q ^ 4 + (868133 / 64 : ℝ) * p * q ^ 3 + (317961 / 16 : ℝ) * p ^ 2 * q ^ 2 +
          (332717 / 32 : ℝ) * p ^ 3 * q + (16255 / 16 : ℝ) * p ^ 4) +
        ((158417 / 32 : ℝ) * q ^ 4 + (732991 / 32 : ℝ) * p * q ^ 3 + (579789 / 16 : ℝ) * p ^ 2 * q ^ 2 +
          (180813 / 8 : ℝ) * p ^ 3 * q + (17073 / 4 : ℝ) * p ^ 4) * u +
        ((42819 / 16 : ℝ) * q ^ 4 + (200277 / 16 : ℝ) * p * q ^ 3 + (161517 / 8 : ℝ) * p ^ 2 * q ^ 2 +
          (26133 / 2 : ℝ) * p ^ 3 * q + 2676 * p ^ 4) * u ^ 2 +
        ((4755 / 8 : ℝ) * q ^ 4 + (22053 / 8 : ℝ) * p * q ^ 3 + (17511 / 4 : ℝ) * p ^ 2 * q ^ 2 +
          (5483 / 2 : ℝ) * p ^ 3 * q + 511 * p ^ 4) * u ^ 3 +
        ((93 / 2 : ℝ) * q ^ 4 + (417 / 2 : ℝ) * p * q ^ 3 + (621 / 2 : ℝ) * p ^ 2 * q ^ 2 +
          (335 / 2 : ℝ) * p ^ 3 * q + 17 * p ^ 4) * u ^ 4 := by
      dsimp [u, p, q]; ring
    rw [hident]; positivity
  linarith

lemma euler_case_m2_lt32 {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 1 < μ) (hmu32 : μ < 3 / 2) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_le : ‖t‖ ≤ 1) (hMnn : 0 ≤ M)
    (hA : M * ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t ^ 2‖ = 4 * ‖(1 : ℂ) + (μ : ℂ) * t‖)
    (hB : M * ‖(1 : ℂ) + (μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖((4 + μ : ℝ) : ℂ) - (μ : ℂ) * t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ ^ 3)
    (hcfac_le : ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ ≤ 1 + μ / ‖t‖ + μ / ‖1 - t‖)
    (hs_half : 1 / 2 < ‖1 - t‖) (hr_half : 1 / 2 < ‖t‖) : False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr h1t
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  have hNA_le : 4 * ‖(1 : ℂ) + (μ : ℂ) * t‖ ≤ 4 * (1 + μ * r) := by
    have h1 := norm_add_le (1 : ℂ) ((μ : ℂ) * t)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1
    linarith
  have hNB_le : ‖((4 + μ : ℝ) : ℂ) - (μ : ℂ) * t‖ ≤ 4 + 2 * μ := by
    have h1 := norm_sub_le (((4 + μ : ℝ) : ℂ)) ((μ : ℂ) * t)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), hr] at h1
    nlinarith only [h1, ht_le, hμ]
  by_cases hclose : ‖t ^ 2 + ((μ : ℝ) * e₂ : ℂ)‖ < 1 / 2
  · rcases close_t_sq_trichotomy hμ.le he₂ ht_le hs_half.le hclose with
      ⟨_, hs52⟩ | ⟨_, him78, hs34, hs114, hr12⟩
    · have hDB : 2 / 5 ≤ ‖(1 : ℂ) + (μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (-((μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2))
        rw [sub_neg_eq_add, norm_neg, norm_one, norm_div, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (by linarith), he3_norm, mul_one, hs] at h1
        have h2 : μ / s ^ 2 ≤ 3 / 5 := by
          rw [div_le_iff₀ (sq_pos_of_pos hspos)]; nlinarith only [hs52, hmu32]
        linarith
      have hM_le : M ≤ (5 / 2 : ℝ) * (4 + 2 * μ) := by nlinarith only [hB, hDB, hNB_le, hMnn]
      have hcf_le : ‖cfac‖ ≤ 1 + 3 * μ := by
        have h1 : μ / r ≤ 2 * μ := by rw [div_le_iff₀ hrpos]; nlinarith only [hr_half, hμ]
        have h2 : μ / s ≤ μ := by
          rw [div_le_iff₀ hspos]
          have hs1 : 1 ≤ s := by nlinarith only [hs52, hspos]
          nlinarith only [hs1, hμ]
        linarith
      have hc3 : M * ‖cfac‖ ^ 3 ≤ (5 / 2 : ℝ) * (4 + 2 * μ) * (1 + 3 * μ) ^ 3 :=
        mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by linarith)
      have hub : (5 / 2 : ℝ) * (4 + 2 * μ) * (1 + 3 * μ) ^ 3 ≤ (5 / 2 : ℝ) * 7 * (11 / 2 : ℝ) ^ 3 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity) (by norm_num)
      have hlb : (5 * (3 : ℝ)) ^ 3 ≤ (5 * (2 + μ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    · have hDB : 7 / 22 ≤ ‖(1 : ℂ) + (μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ := by
        have heq : (1 : ℂ) + (μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2 =
            ((1 - t) ^ 2 + (μ : ℂ) * (e₃ : ℂ)) / (1 - t) ^ 2 := by field_simp [h1t]
        rw [heq, norm_div, norm_pow, hs]
        have hnum : 7 / 8 ≤ ‖(1 - t) ^ 2 + (μ : ℂ) * (e₃ : ℂ)‖ := by
          calc (7 / 8 : ℝ) ≤ |((1 - t) ^ 2).im| := him78
            _ = |((1 - t) ^ 2 + (μ : ℂ) * (e₃ : ℂ)).im| := by simp [← Complex.ofReal_mul]
            _ ≤ ‖(1 - t) ^ 2 + (μ : ℂ) * (e₃ : ℂ)‖ := Complex.abs_im_le_norm _
        rw [le_div_iff₀ (sq_pos_of_pos hspos)]; nlinarith only [hnum, hs114]
      have hM_le : M ≤ (22 / 7 : ℝ) * (4 + 2 * μ) := by nlinarith only [hB, hDB, hNB_le, hMnn]
      have hcf_le : ‖cfac‖ ≤ 1 + (27 / 10 : ℝ) * μ := by
        have hr23 : 2 / 3 ≤ r := by nlinarith only [hr12, hrpos]
        have hs56 : 5 / 6 ≤ s := by nlinarith only [hs34, hspos]
        have h1 : μ / r ≤ (3 / 2 : ℝ) * μ := by rw [div_le_iff₀ hrpos]; nlinarith only [hr23, hμ]
        have h2 : μ / s ≤ (6 / 5 : ℝ) * μ := by rw [div_le_iff₀ hspos]; nlinarith only [hs56, hμ]
        linarith
      have hc3 : M * ‖cfac‖ ^ 3 ≤ (22 / 7 : ℝ) * (4 + 2 * μ) * (1 + (27 / 10 : ℝ) * μ) ^ 3 :=
        mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by linarith)
      have hub : (22 / 7 : ℝ) * (4 + 2 * μ) * (1 + (27 / 10 : ℝ) * μ) ^ 3 ≤
          (22 / 7 : ℝ) * 7 * (101 / 20 : ℝ) ^ 3 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity) (by norm_num)
      have hlb : (5 * (3 : ℝ)) ^ 3 ≤ (5 * (2 + μ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
  · push Not at hclose
    have hDA : 1 / (2 * r ^ 2) ≤ ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t ^ 2‖ := by
      have heq : (1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t ^ 2 =
          (t ^ 2 + ((μ : ℝ) * e₂ : ℂ)) / t ^ 2 := by field_simp [ht0]
      rw [heq, norm_div, norm_pow, hr, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hrpos)]
      nlinarith only [hclose, hrpos]
    have hM_le : M ≤ 8 * (1 + μ * r) * r ^ 2 := by
      have h1 : M * (1 / (2 * r ^ 2)) ≤ 4 * (1 + μ * r) := by nlinarith only [hA, hDA, hNA_le, hMnn]
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * r ^ 2 by positivity)
      have h3 : M * (1 / (2 * r ^ 2)) * (2 * r ^ 2) = M := by field_simp [hrpos.ne']
      linarith
    have hrc : r * ‖cfac‖ ≤ r + μ + 2 * μ * r := by
      have h1 : r * ‖cfac‖ ≤ r * (1 + μ / r + μ / s) := mul_le_mul_of_nonneg_left hcfac_le hrpos.le
      have h2 : μ / s ≤ 2 * μ := by rw [div_le_iff₀ hspos]; nlinarith only [hs_half, hμ]
      have h3 : r * (1 + μ / r + μ / s) = r + μ + r * (μ / s) := by field_simp [hrpos.ne']
      have h4 : r * (μ / s) ≤ r * (2 * μ) := mul_le_mul_of_nonneg_left h2 hrpos.le
      linarith
    have hprod : M * ‖cfac‖ ^ 3 * r ≤ 8 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le (pow_nonneg (norm_nonneg cfac) 3)) hrpos.le
      have h2 : (8 * (1 + μ * r) * r ^ 2) * ‖cfac‖ ^ 3 * r = 8 * (1 + μ * r) * (r * ‖cfac‖) ^ 3 := by ring
      have h3 : (r * ‖cfac‖) ^ 3 ≤ (r + μ + 2 * μ * r) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrc 3
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (1 + μ * r) by positivity)
      linarith
    have hlt : (5 * (2 + μ)) ^ 3 * r < 8 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 := by
      have := mul_lt_mul_of_pos_right hgoal hrpos; linarith
    by_cases hr34 : r ≤ 3 / 4
    · have h1mr : 1 + μ * r ≤ 17 / 8 := by nlinarith only [hr34, hmu32, hrpos]
      have hb1 : r + μ + 2 * μ * r ≤ 9 / 2 := by nlinarith only [hr34, hmu32, hrpos]
      have hb2 : (r + μ + 2 * μ * r) ^ 3 ≤ (9 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hb1 3
      have hb3 : 8 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 ≤ 8 * (17 / 8 : ℝ) * (9 / 2 : ℝ) ^ 3 :=
        mul_le_mul (by linarith) hb2 (by positivity) (by norm_num)
      have hlb : 125 * 27 * (1 / 2 : ℝ) ≤ (5 * (2 + μ)) ^ 3 * r := by
        have h1 : (3 : ℝ) ^ 3 ≤ (2 + μ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        nlinarith only [h1, hr_half]
      linarith
    · push Not at hr34
      by_cases hmu54 : μ ≤ 5 / 4
      · have h1mr : 1 + μ * r ≤ 9 / 4 := by nlinarith only [ht_le, hmu54, hrpos]
        have hb1 : r + μ + 2 * μ * r ≤ 19 / 4 := by nlinarith only [ht_le, hmu54, hrpos]
        have hb2 : (r + μ + 2 * μ * r) ^ 3 ≤ (19 / 4 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hb1 3
        have hb3 : 8 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 ≤ 8 * (9 / 4 : ℝ) * (19 / 4 : ℝ) ^ 3 :=
          mul_le_mul (by linarith) hb2 (by positivity) (by norm_num)
        have hlb : 125 * 27 * (3 / 4 : ℝ) ≤ (5 * (2 + μ)) ^ 3 * r := by
          have h1 : (3 : ℝ) ^ 3 ≤ (2 + μ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
          nlinarith only [h1, hr34]
        linarith
      · push Not at hmu54
        have h1mr : 1 + μ * r ≤ 5 / 2 := by nlinarith only [ht_le, hmu32, hrpos]
        by_cases hr78 : r ≤ 7 / 8
        · have hb1 : r + μ + 2 * μ * r ≤ 5 := by nlinarith only [hr78, hmu32, hrpos]
          have hb2 : (r + μ + 2 * μ * r) ^ 3 ≤ (5 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hb1 3
          have hb3 : 8 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 ≤ 8 * (5 / 2 : ℝ) * 5 ^ 3 :=
            mul_le_mul (by linarith) hb2 (by positivity) (by norm_num)
          have hlb : 125 * (13 / 4 : ℝ) ^ 3 * (3 / 4 : ℝ) ≤ (5 * (2 + μ)) ^ 3 * r := by
            have h1 : (13 / 4 : ℝ) ^ 3 ≤ (2 + μ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
            nlinarith only [h1, hr34]
          linarith
        · push Not at hr78
          have hb1 : r + μ + 2 * μ * r ≤ 11 / 2 := by nlinarith only [ht_le, hmu32, hrpos]
          have hb2 : (r + μ + 2 * μ * r) ^ 3 ≤ (11 / 2 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hb1 3
          have hb3 : 8 * (1 + μ * r) * (r + μ + 2 * μ * r) ^ 3 ≤ 8 * (5 / 2 : ℝ) * (11 / 2 : ℝ) ^ 3 :=
            mul_le_mul (by linarith) hb2 (by positivity) (by norm_num)
          have hlb : 125 * (13 / 4 : ℝ) ^ 3 * (7 / 8 : ℝ) ≤ (5 * (2 + μ)) ^ 3 * r := by
            have h1 : (13 / 4 : ℝ) ^ 3 ≤ (2 + μ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
            nlinarith only [h1, hr78]
          linarith


lemma euler_case_m2 {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 1 < μ) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_le : ‖t‖ ≤ 1) (hMnn : 0 ≤ M)
    (hA : M * ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t ^ 2‖ = 4 * ‖(1 : ℂ) + (μ : ℂ) * t‖)
    (hB : M * ‖(1 : ℂ) + (μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖((4 + μ : ℝ) : ℂ) - (μ : ℂ) * t‖)
    (hD : M * ‖(1 : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((1 + μ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ =
      (5 + μ) * ‖1 - t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ ^ 3) :
    False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (μ : ℂ) * (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr h1t
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  have hcfac_le : ‖cfac‖ ≤ 1 + μ / r + μ / s := by
    dsimp only [cfac]
    have h1 := norm_add_le ((1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t) ((μ : ℂ) * (e₃ : ℂ) / (1 - t))
    have h2 := norm_add_le (1 : ℂ) ((μ : ℂ) * (e₂ : ℂ) / t)
    have hmu : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h4 : ‖(μ : ℂ) * (e₂ : ℂ) / t‖ = μ / r := by
      rw [norm_div, norm_mul, hmu, he2_norm, mul_one, hr]
    have h5' : ‖(μ : ℂ) * (e₃ : ℂ) / (1 - t)‖ = μ / s := by
      rw [norm_div, norm_mul, hmu, he3_norm, mul_one, hs]
    rw [norm_one] at h2
    linarith
  by_cases hs_half : s ≤ 1 / 2
  · exact euler_s_half_mp1 hμ zero_lt_one (by linarith) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      he₂ he₃ ht0 ht1 ht_le hMnn hD hgoal (by simpa only [mul_one, one_mul] using hcfac_le) hs_half
  push Not at hs_half
  by_cases hr_half : r ≤ 1 / 2
  · have hDA_lb : (3 / 4 : ℝ) * μ / r ^ 2 ≤ ‖(1 : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t ^ 2‖ := by
      have h1 := norm_sub_norm_le ((μ : ℂ) * (e₂ : ℂ) / t ^ 2) (-1 : ℂ)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, norm_div, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), he2_norm, mul_one, hr] at h1
      have h2 : 1 ≤ (1 / 4 : ℝ) * μ / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hrpos)]; nlinarith only [hr_half, hμ, hrpos]
      have hsub : μ / r ^ 2 - (1 / 4 : ℝ) * μ / r ^ 2 = (3 / 4 : ℝ) * μ / r ^ 2 := by ring
      linarith
    have hDB_ub : ‖(1 : ℂ) + (μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ ≤ 1 + 4 * μ := by
      have h1 := norm_add_le (1 : ℂ) ((μ : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2)
      rw [norm_one, norm_div, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), he3_norm, mul_one, hs] at h1
      have h2 : μ / s ^ 2 ≤ 4 * μ := by
        rw [div_le_iff₀ (sq_pos_of_pos hspos)]
        have hs2 : 1 / 4 ≤ s ^ 2 := by nlinarith only [hs_half]
        nlinarith only [hs2, hμ]
      linarith
    have hNA_le : 4 * ‖(1 : ℂ) + (μ : ℂ) * t‖ ≤ 4 * (1 + μ * r) := by
      have h1 := norm_add_le (1 : ℂ) ((μ : ℂ) * t)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1
      linarith
    have hNB_ge : 4 + μ - μ * r ≤ ‖((4 + μ : ℝ) : ℂ) - (μ : ℂ) * t‖ := by
      have h1 := norm_sub_norm_le (((4 + μ : ℝ) : ℂ)) ((μ : ℂ) * t)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), hr] at h1
      linarith
    have h1 : M * ((3 / 4 : ℝ) * μ / r ^ 2) ≤ 4 * (1 + μ * r) := by nlinarith only [hA, hDA_lb, hNA_le, hMnn]
    have h2 : 4 + μ - μ * r ≤ M * (1 + 4 * μ) := by nlinarith only [hB, hDB_ub, hNB_ge, hMnn]
    have h4 : 1 + μ * r ≤ 4 + μ - μ * r := by nlinarith only [hr_half, hμ]
    have hpos_lhs : 0 < 4 + μ - μ * r := by nlinarith only [hr_half, hμ]
    have hMpos : 0 < M := by nlinarith only [h2, hpos_lhs, hμ]
    have h3 : (4 + μ - μ * r) * ((3 / 4 : ℝ) * μ / r ^ 2) ≤ 4 * (1 + μ * r) * (1 + 4 * μ) := by
      have hm := mul_le_mul h2 h1 (by positivity) (by positivity)
      have hrew1 : (4 + μ - μ * r) * (M * ((3 / 4 : ℝ) * μ / r ^ 2)) =
          M * ((4 + μ - μ * r) * ((3 / 4 : ℝ) * μ / r ^ 2)) := by ring
      have hrew2 : M * (1 + 4 * μ) * (4 * (1 + μ * r)) =
          M * (4 * (1 + μ * r) * (1 + 4 * μ)) := by ring
      nlinarith only [hm, hrew1, hrew2, hMpos]
    have h5' : (3 / 4 : ℝ) * μ / r ^ 2 ≤ 4 * (1 + 4 * μ) := by
      have hpos1 : 0 < 1 + μ * r := by positivity
      have hm := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (3 / 4 : ℝ) * μ / r ^ 2 by positivity)
      nlinarith only [hm, h3, hpos1]
    have h6 : 1 / r ^ 2 ≤ (16 / 3 : ℝ) * (1 / μ + 4) := by
      rw [div_le_iff₀ (sq_pos_of_pos hrpos)]
      have h7 := (div_le_iff₀ (sq_pos_of_pos hrpos)).mp h5'
      have h8 : (3 / 4 : ℝ) * μ * ((16 / 3 : ℝ) * (1 / μ + 4)) = 4 * (1 + 4 * μ) := by
        field_simp [(show μ ≠ 0 by linarith)]; ring
      have hmu_pos : 0 < (3 / 4 : ℝ) * μ := by linarith
      nlinarith only [h7, h8, hmu_pos]
    have h6' : (1 / r) ^ 2 ≤ 80 / 3 := by
      have h7 : 1 / μ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have heq : (1 / r) ^ 2 = 1 / r ^ 2 := by ring
      linarith
    have hr_lb2 : 1 / r ≤ 26 / 5 := by
      have hpos : 0 ≤ 1 / r := by positivity
      nlinarith only [h6', hpos]
    have hM_le : M ≤ (16 / 3 : ℝ) * r ^ 2 * (1 + μ * r) / μ := by
      have hpos : 0 < (3 / 4 : ℝ) * μ / r ^ 2 := by positivity
      have h7 := (le_div_iff₀ hpos).mpr h1
      have hrew : 4 * (1 + μ * r) / ((3 / 4 : ℝ) * μ / r ^ 2) =
          (16 / 3 : ℝ) * r ^ 2 * (1 + μ * r) / μ := by
        field_simp [hrpos.ne', (show μ ≠ 0 by linarith)]; ring
      linarith
    have hrc : r * ‖cfac‖ ≤ 1 / 2 + 2 * μ := by
      have h1' : r * ‖cfac‖ ≤ r * (1 + μ / r + μ / s) := mul_le_mul_of_nonneg_left hcfac_le hrpos.le
      have h2' : μ / s ≤ 2 * μ := by rw [div_le_iff₀ hspos]; nlinarith only [hs_half, hμ]
      have h3' : r * (1 + μ / r + μ / s) = r + μ + r * (μ / s) := by field_simp [hrpos.ne']
      have h4' : r * (μ / s) ≤ (1 / 2 : ℝ) * (2 * μ) :=
        mul_le_mul hr_half h2' (by positivity) (by norm_num)
      linarith
    have hprod : M * ‖cfac‖ ^ 3 ≤
        (16 / 3 : ℝ) * (1 + μ / 2) / μ * (26 / 5 : ℝ) * (1 / 2 + 2 * μ) ^ 3 := by
      have h1' : M * ‖cfac‖ ^ 3 ≤ ((16 / 3 : ℝ) * r ^ 2 * (1 + μ * r) / μ) * ‖cfac‖ ^ 3 :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
      have h2' : ((16 / 3 : ℝ) * r ^ 2 * (1 + μ * r) / μ) * ‖cfac‖ ^ 3 =
          (16 / 3 : ℝ) * (1 + μ * r) / μ * (1 / r) * (r * ‖cfac‖) ^ 3 := by
        field_simp [hrpos.ne', (show μ ≠ 0 by linarith)]
      have h3' : (1 + μ * r) / μ ≤ (1 + μ / 2) / μ :=
        div_le_div_of_nonneg_right (by nlinarith only [hr_half, hμ]) (by linarith)
      have h4' : (r * ‖cfac‖) ^ 3 ≤ (1 / 2 + 2 * μ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrc 3
      have h6'' : (16 / 3 : ℝ) * (1 + μ * r) / μ * (1 / r) ≤
          (16 / 3 : ℝ) * (1 + μ / 2) / μ * (26 / 5 : ℝ) := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left h3' (by norm_num : (0:ℝ) ≤ 16/3))
          hr_lb2 (by positivity) (by positivity)
        simpa only [mul_div_assoc] using this
      have h7'' := mul_le_mul h6'' h4' (by positivity) (by positivity)
      linarith
    have hmul_mu : (5 * (2 + μ)) ^ 3 * μ <
        (16 / 3 : ℝ) * (1 + μ / 2) * (26 / 5 : ℝ) * (1 / 2 + 2 * μ) ^ 3 := by
      have hlt := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) (show 0 < μ by linarith)
      have hrew : (16 / 3 : ℝ) * (1 + μ / 2) / μ * (26 / 5 : ℝ) * (1 / 2 + 2 * μ) ^ 3 * μ =
          (16 / 3 : ℝ) * (1 + μ / 2) * (26 / 5 : ℝ) * (1 / 2 + 2 * μ) ^ 3 := by
        field_simp [(show μ ≠ 0 by linarith)]
      linarith
    nlinarith only [hmul_mu, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · push Not at hr_half
    by_cases hmu32 : 3 / 2 ≤ μ
    · exact euler_case_m2_ge32 hmu32 he₂ ht0 ht_le hMnn hA hgoal hcfac_le hs_half hr_half
    · push Not at hmu32
      exact euler_case_m2_lt32 hμ hmu32 he₂ he₃ ht0 ht1 ht_le hMnn hA hB hgoal hcfac_le hs_half hr_half


lemma euler_case_mp_small_s {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 1 < μ) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_le : ‖t‖ ≤ 1) (hMnn : 0 ≤ M)
    (hA : M * (μ * ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖) = (3 + μ) * ‖(1 : ℂ) + t‖)
    (hB : M * ‖(μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖((4 + μ : ℝ) : ℂ) - t‖)
    (hC : M * ‖(μ : ℂ) * (e₂ : ℂ) / t ^ 2 - (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖((4 + μ : ℝ) : ℂ) * t - 1‖)
    (hD : M * ‖(μ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + (2 : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ = (5 + μ) * ‖1 - t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(μ : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (e₃ : ℂ) / (1 - t)‖ ^ 3)
    (hcfac_le : ‖(μ : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (e₃ : ℂ) / (1 - t)‖ ≤ μ + μ / ‖t‖ + 1 / ‖1 - t‖)
    (hs_half : ‖1 - t‖ ≤ 1 / 2) : False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (μ : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr h1t
  have hr_half : 1 / 2 ≤ r := by
    have h1 : (1 : ℝ) = ‖t + (1 - t)‖ := by simp
    have h2 := norm_add_le t (1 - t); rw [← h1, hr, hs] at h2; linarith
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  by_cases hs_tiny : 5 * μ * s ^ 2 ≤ 1
  · have hDD : 1 / s ^ 2 ≤
        ‖(μ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + (2 : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ := by
      have htri := norm_sub_norm_le
        ((2 : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2) (-((μ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2)))
      rw [sub_neg_eq_add, norm_neg] at htri
      have hcomm : (2 : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2 + (μ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) =
          (μ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + (2 : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2 := by ring
      rw [hcomm] at htri
      have h1 : ‖(2 : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ = 2 / s ^ 2 := by
        rw [norm_div, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, he3_norm, mul_one, hs]
      have h2 : ‖(μ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2)‖ ≤ 5 * μ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have h3 := norm_sub_le (1 : ℂ) ((e₂ : ℂ) / t ^ 2)
        rw [norm_one, norm_div, norm_pow, he2_norm, hr] at h3
        have h4 : 1 / r ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hrpos)]; nlinarith only [hr_half]
        nlinarith only [h3, h4, hμ]
      have h3 : 5 * μ ≤ 1 / s ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hspos)]; linarith
      have hsub : 2 / s ^ 2 - 1 / s ^ 2 = 1 / s ^ 2 := by ring
      linarith
    have hM_le : M ≤ (5 + μ) * s ^ 3 := by
      have h1 : M * (1 / s ^ 2) ≤ (5 + μ) * s := by nlinarith only [hD, hDD, hMnn]
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
      have h3 : M * (1 / s ^ 2) * s ^ 2 = M := by field_simp [hspos.ne']
      nlinarith only [h2, h3]
    have hsc : s * ‖cfac‖ ≤ 3 * μ * s + 1 := by
      have h1 := mul_le_mul_of_nonneg_left hcfac_le hspos.le
      have h2 : μ / r ≤ 2 * μ := by rw [div_le_iff₀ hrpos]; nlinarith only [hr_half, hμ]
      have h3 : s * (μ + μ / r + 1 / s) = s * (μ + μ / r) + 1 := by field_simp [hspos.ne']
      nlinarith only [h1, h2, h3, hspos]
    have hsc3 : (s * ‖cfac‖) ^ 3 ≤ 4 * ((27 / 10 : ℝ) * μ ^ 2 + 1) := by
      have h1 : (s * ‖cfac‖) ^ 3 ≤ 4 * ((3 * μ * s) ^ 3 + 1 ^ 3) :=
        (pow_le_pow_left₀ (by positivity) hsc 3).trans (add_cube_le_four (by positivity) zero_le_one)
      have h2 : (3 * μ * s) ^ 3 = (27 / 5 : ℝ) * μ ^ 2 * s * (5 * μ * s ^ 2) := by ring
      have h3 : (27 / 5 : ℝ) * μ ^ 2 * s * (5 * μ * s ^ 2) ≤ (27 / 5 : ℝ) * μ ^ 2 * s * 1 :=
        mul_le_mul_of_nonneg_left hs_tiny (by positivity)
      have h4 : (27 / 5 : ℝ) * μ ^ 2 * s ≤ (27 / 10 : ℝ) * μ ^ 2 := by
        have : 0 ≤ (27 / 5 : ℝ) * μ ^ 2 := by positivity
        nlinarith only [hs_half, this]
      linarith
    have hprod2 : M * ‖cfac‖ ^ 3 ≤ (5 + μ) * (4 * ((27 / 10 : ℝ) * μ ^ 2 + 1)) := by
      have h1 : M * ‖cfac‖ ^ 3 ≤ ((5 + μ) * s ^ 3) * ‖cfac‖ ^ 3 :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
      have h2 : ((5 + μ) * s ^ 3) * ‖cfac‖ ^ 3 = (5 + μ) * (s * ‖cfac‖) ^ 3 := by ring
      have h3 := mul_le_mul_of_nonneg_left hsc3 (show 0 ≤ 5 + μ by linarith)
      linarith
    nlinarith only [hgoal, hprod2, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]
  · push Not at hs_tiny
    rcases he₂ with rfl | rfl
    · have hDA_lb : (5 / 4 : ℝ) * μ ≤ μ * ‖(1 : ℂ) + ((1 : ℝ) : ℂ) / t ^ 2‖ := by
        have h1 := norm_one_add_inv_sq_near_one ht_le hs_half ht0
        simp only [Complex.ofReal_one]
        nlinarith only [h1, hμ]
      have hNA_le : (3 + μ) * ‖(1 : ℂ) + t‖ ≤ 2 * (3 + μ) := by
        have h1 := norm_add_le (1 : ℂ) t; rw [norm_one, hr] at h1; nlinarith only [h1, ht_le, hμ]
      have hM_le : M ≤ (8 / 5 : ℝ) * (3 + μ) / μ := by
        have h1 : M * ((5 / 4 : ℝ) * μ) ≤ 2 * (3 + μ) := by nlinarith only [hA, hDA_lb, hNA_le, hMnn]
        have h2 := (le_div_iff₀ (show 0 < (5 / 4 : ℝ) * μ by linarith)).mpr h1
        have hrew : 2 * (3 + μ) / ((5 / 4 : ℝ) * μ) = (8 / 5 : ℝ) * (3 + μ) / μ := by
          field_simp [(show μ ≠ 0 by linarith)]; ring
        linarith
      have hinv_s : 1 / s ≤ (1 / 2 : ℝ) * μ + 5 / 2 := by
        have h1 : (1 / s) ^ 2 < 5 * μ := by
          have : 1 / s ^ 2 < 5 * μ := by rw [div_lt_iff₀ (sq_pos_of_pos hspos)]; linarith
          have heq : (1 / s) ^ 2 = 1 / s ^ 2 := by ring
          linarith
        have h2 : 5 * μ ≤ ((1 / 2 : ℝ) * μ + 5 / 2) ^ 2 := by nlinarith only [sq_nonneg (μ - 5)]
        have hpos : 0 ≤ 1 / s := by positivity
        nlinarith only [h1, h2, hpos, hμ]
      have hcf_le : ‖cfac‖ ≤ (7 / 2 : ℝ) * μ + 5 / 2 := by
        have h3 : μ / r ≤ 2 * μ := by rw [div_le_iff₀ hrpos]; nlinarith only [hr_half, hμ]
        linarith
      have hprod : M * ‖cfac‖ ^ 3 ≤ ((8 / 5 : ℝ) * (3 + μ) / μ) * ((7 / 2 : ℝ) * μ + 5 / 2) ^ 3 :=
        mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by positivity)
      have hmul := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) (show 0 < μ by linarith)
      have hrew : ((8 / 5 : ℝ) * (3 + μ) / μ) * ((7 / 2 : ℝ) * μ + 5 / 2) ^ 3 * μ =
          (8 / 5 : ℝ) * (3 + μ) * ((7 / 2 : ℝ) * μ + 5 / 2) ^ 3 := by
        field_simp [(show μ ≠ 0 by linarith)]
      rw [hrew] at hmul
      have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 * μ - (8 / 5 : ℝ) * (3 + μ) * ((7 / 2 : ℝ) * μ + 5 / 2) ^ 3 := by
        have hu : 0 ≤ μ - 1 := by linarith
        have hident : (5 * (2 + μ)) ^ 3 * μ - (8 / 5 : ℝ) * (3 + μ) * ((7 / 2 : ℝ) * μ + 5 / 2) ^ 3 =
            9963 / 5 + (19926 / 5 : ℝ) * (μ - 1) + 2484 * (μ - 1) ^ 2 +
            (3114 / 5 : ℝ) * (μ - 1) ^ 3 + (282 / 5 : ℝ) * (μ - 1) ^ 4 := by ring
        rw [hident]; positivity
      linarith
    · have hBC : (3 / 2 : ℝ) * μ * s ≤
          ‖(μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ +
          ‖(μ : ℂ) * ((-1 : ℝ) : ℂ) / t ^ 2 - (e₃ : ℂ) / (1 - t) ^ 2‖ := by
        have hsum : ((μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2) +
            ((μ : ℂ) * ((-1 : ℝ) : ℂ) / t ^ 2 - (e₃ : ℂ) / (1 - t) ^ 2) =
            -(μ : ℂ) * ((1 - t) * (1 + t)) / t ^ 2 := by
          field_simp [ht0, h1t]; push_cast; ring
        have htri := norm_add_le ((μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2)
          ((μ : ℂ) * ((-1 : ℝ) : ℂ) / t ^ 2 - (e₃ : ℂ) / (1 - t) ^ 2)
        rw [hsum, norm_div, norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), hr, hs] at htri
        have h1pt : 3 / 2 ≤ ‖(1 : ℂ) + t‖ := by
          have h2 : (1 : ℂ) + t = 2 - (1 - t) := by ring
          rw [h2]
          have h3 := norm_sub_norm_le (2 : ℂ) (1 - t)
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num, hs] at h3; linarith
        have hr2 : r ^ 2 ≤ 1 := by nlinarith only [ht_le, hrpos]
        have hlb : (3 / 2 : ℝ) * μ * s ≤ μ * (s * ‖(1 : ℂ) + t‖) / r ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hrpos)]
          have h1 : (3 / 2 : ℝ) * μ * s * r ^ 2 ≤ (3 / 2 : ℝ) * μ * s * 1 :=
            mul_le_mul_of_nonneg_left hr2 (by positivity)
          have h2 : (3 / 2 : ℝ) * (μ * s) ≤ ‖(1 : ℂ) + t‖ * (μ * s) :=
            mul_le_mul_of_nonneg_right h1pt (by positivity)
          linarith
        linarith
      have hNB_le : ‖((4 + μ : ℝ) : ℂ) - t‖ ≤ 5 + μ := by
        have h1 := norm_sub_le (((4 + μ : ℝ) : ℂ)) t
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1; linarith
      have hNC_le : ‖((4 + μ : ℝ) : ℂ) * t - 1‖ ≤ 5 + μ := by
        have h1 := norm_sub_le (((4 + μ : ℝ) : ℂ) * t) (1 : ℂ)
        rw [norm_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1
        nlinarith only [h1, ht_le, hμ]
      have hM_le : M * (μ * s) ≤ (4 / 3 : ℝ) * (5 + μ) := by
        nlinarith only [hB, hC, hBC, hNB_le, hNC_le, hMnn]
      have hcf_eq : cfac = -(μ : ℂ) * ((1 - t) / t) + (e₃ : ℂ) / (1 - t) := by
        dsimp only [cfac]; field_simp [ht0, h1t]; push_cast; ring
      have hcf_le : ‖cfac‖ ≤ 2 * μ * s + 1 / s := by
        rw [hcf_eq]
        have h1 := norm_add_le (-(μ : ℂ) * ((1 - t) / t)) ((e₃ : ℂ) / (1 - t))
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_div, norm_div, he3_norm, hr, hs] at h1
        have h2 : s / r ≤ 2 * s := by rw [div_le_iff₀ hrpos]; nlinarith only [hr_half, hspos]
        nlinarith only [h1, h2, hμ]
      have hcube : ‖cfac‖ ^ 3 ≤ 4 * ((2 * μ * s) ^ 3 + (1 / s) ^ 3) :=
        (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3).trans
          (add_cube_le_four (by positivity) (by positivity))
      have hprod : M * ‖cfac‖ ^ 3 ≤ (16 / 3 : ℝ) * (5 + μ) * (2 * μ ^ 2 + 25 * μ) := by
        have h1 := mul_le_mul_of_nonneg_left hcube hMnn
        have h2 : M * (4 * ((2 * μ * s) ^ 3 + (1 / s) ^ 3)) =
            (M * (μ * s)) * 4 * (8 * μ ^ 2 * s ^ 2 + 1 / (μ * s ^ 4)) := by
          field_simp [hspos.ne', (show μ ≠ 0 by linarith)]; ring
        have h3 : 8 * μ ^ 2 * s ^ 2 ≤ 2 * μ ^ 2 := by
          have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs_half, hspos]
          nlinarith only [hs2, sq_nonneg μ]
        have h4 : 1 / (μ * s ^ 4) ≤ 25 * μ := by
          rw [div_le_iff₀ (by positivity)]
          have hsq : 1 ≤ (5 * μ * s ^ 2) ^ 2 := by nlinarith only [hs_tiny]
          nlinarith only [hsq]
        have h5' := mul_le_mul (mul_le_mul_of_nonneg_right hM_le (by norm_num : (0:ℝ) ≤ 4))
          (show 8 * μ ^ 2 * s ^ 2 + 1 / (μ * s ^ 4) ≤ 2 * μ ^ 2 + 25 * μ by linarith)
          (by positivity) (by positivity)
        linarith
      nlinarith only [hgoal, hprod, hμ, sq_nonneg μ, pow_nonneg (show 0 ≤ μ by linarith) 3]


lemma euler_case_mp {μ e₂ e₃ M : ℝ} {t : ℂ}
    (hμ : 1 < μ) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_le : ‖t‖ ≤ 1) (hMnn : 0 ≤ M)
    (hA : M * (μ * ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖) = (3 + μ) * ‖(1 : ℂ) + t‖)
    (hB : M * ‖(μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖((4 + μ : ℝ) : ℂ) - t‖)
    (hC : M * ‖(μ : ℂ) * (e₂ : ℂ) / t ^ 2 - (e₃ : ℂ) / (1 - t) ^ 2‖ = ‖((4 + μ : ℝ) : ℂ) * t - 1‖)
    (hD : M * ‖(μ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + (2 : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ = (5 + μ) * ‖1 - t‖)
    (hgoal : (5 * (2 + μ)) ^ 3 < M * ‖(μ : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (e₃ : ℂ) / (1 - t)‖ ^ 3) :
    False := by
  set r : ℝ := ‖t‖
  set s : ℝ := ‖1 - t‖
  set cfac : ℂ := (μ : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t + (e₃ : ℂ) / (1 - t)
  have hr : ‖t‖ = r := rfl
  have hs : ‖1 - t‖ = s := rfl
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hrpos : 0 < r := norm_pos_iff.mpr ht0
  have hspos : 0 < s := norm_pos_iff.mpr h1t
  have he2_norm : ‖(e₂ : ℂ)‖ = 1 := by rcases he₂ with rfl | rfl <;> simp
  have he3_norm : ‖(e₃ : ℂ)‖ = 1 := by rcases he₃ with rfl | rfl <;> simp
  have hcfac_le : ‖cfac‖ ≤ μ + μ / r + 1 / s := by
    dsimp only [cfac]
    have h1 := norm_add_le ((μ : ℂ) + (μ : ℂ) * (e₂ : ℂ) / t) ((e₃ : ℂ) / (1 - t))
    have h2 := norm_add_le (μ : ℂ) ((μ : ℂ) * (e₂ : ℂ) / t)
    have hmu : ‖(μ : ℂ)‖ = μ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h4 : ‖(μ : ℂ) * (e₂ : ℂ) / t‖ = μ / r := by
      rw [norm_div, norm_mul, hmu, he2_norm, mul_one, hr]
    have h5' : ‖(e₃ : ℂ) / (1 - t)‖ = 1 / s := by rw [norm_div, he3_norm, hs]
    linarith
  by_cases hs_half : s ≤ 1 / 2
  · exact euler_case_mp_small_s hμ he₂ he₃ ht0 ht1 ht_le hMnn hA hB hC hD hgoal hcfac_le hs_half
  push Not at hs_half
  by_cases hr_half : r ≤ 1 / 2
  · have hDA_lb : μ * (1 / r ^ 2 - 1) ≤ μ * ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by
      have h1 := norm_sub_norm_le ((e₂ : ℂ) / t ^ 2) (-1 : ℂ)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, norm_div, norm_pow, he2_norm, hr] at h1
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4r2 : 4 ≤ 1 / r ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hrpos)]; nlinarith only [hr_half, hrpos]
    have hDA3 : 3 * μ ≤ μ * ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by nlinarith only [hDA_lb, h4r2, hμ]
    have hDB_ub : ‖(μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ ≤ μ + 4 := by
      have h1 := norm_add_le (μ : ℂ) ((e₃ : ℂ) / (1 - t) ^ 2)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_div, norm_pow, he3_norm, hs] at h1
      have h2 : 1 / s ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hspos)]; nlinarith only [hs_half]
      linarith
    have hNA_le : (3 + μ) * ‖(1 : ℂ) + t‖ ≤ (3 / 2 : ℝ) * (3 + μ) := by
      have h1 := norm_add_le (1 : ℂ) t; rw [norm_one, hr] at h1; nlinarith only [h1, hr_half, hμ]
    have hNB_ge : 7 / 2 + μ ≤ ‖((4 + μ : ℝ) : ℂ) - t‖ := by
      have h1 := norm_sub_norm_le (((4 + μ : ℝ) : ℂ)) t
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1; linarith
    have hM_le : M ≤ (3 + μ) / (2 * μ) := by
      have h1 : M * (3 * μ) ≤ (3 / 2 : ℝ) * (3 + μ) := by nlinarith only [hA, hDA3, hNA_le, hMnn]
      have h2 := (le_div_iff₀ (show 0 < 3 * μ by linarith)).mpr h1
      have hrew : (3 / 2 : ℝ) * (3 + μ) / (3 * μ) = (3 + μ) / (2 * μ) := by
        field_simp [(show μ ≠ 0 by linarith)]
      linarith
    have hr_lb : 1 / 3 ≤ r := by
      have h1 : 7 / 2 + μ ≤ M * (μ + 4) := by nlinarith only [hB, hDB_ub, hNB_ge, hMnn]
      have h2 : M * (μ * (1 / r ^ 2 - 1)) ≤ (3 / 2 : ℝ) * (3 + μ) := by
        nlinarith only [hA, hDA_lb, hNA_le, hMnn]
      have hMpos : 0 < M := by nlinarith only [h1, hμ]
      have hm := mul_le_mul h1 h2 (mul_nonneg hMnn (by nlinarith only [h4r2, hμ])) (by positivity)
      have h3 : (7 / 2 + μ) * (μ * (1 / r ^ 2 - 1)) ≤ (μ + 4) * ((3 / 2 : ℝ) * (3 + μ)) := by
        have hrew1 : (7 / 2 + μ) * (M * (μ * (1 / r ^ 2 - 1))) =
            M * ((7 / 2 + μ) * (μ * (1 / r ^ 2 - 1))) := by ring
        have hrew2 : M * (μ + 4) * ((3 / 2 : ℝ) * (3 + μ)) =
            M * ((μ + 4) * ((3 / 2 : ℝ) * (3 + μ))) := by ring
        nlinarith only [hm, hrew1, hrew2, hMpos]
      have h4 : 1 / r ^ 2 ≤ 9 := by nlinarith only [h3, hμ, sq_nonneg μ]
      have h5' : 1 ≤ 9 * r ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos hrpos)).mp h4; linarith
      nlinarith only [h5', hrpos]
    have hcf_le : ‖cfac‖ ≤ 4 * μ + 2 := by
      have h1 : μ / r ≤ 3 * μ := by rw [div_le_iff₀ hrpos]; nlinarith only [hr_lb, hμ]
      have h2 : 1 / s ≤ 2 := by rw [div_le_iff₀ hspos]; linarith
      linarith
    have hprod : M * ‖cfac‖ ^ 3 ≤ ((3 + μ) / (2 * μ)) * (4 * μ + 2) ^ 3 :=
      mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by positivity)
    have hmul := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) (show 0 < 2 * μ by linarith)
    have hrew : ((3 + μ) / (2 * μ)) * (4 * μ + 2) ^ 3 * (2 * μ) = (3 + μ) * (4 * μ + 2) ^ 3 := by
      field_simp [(show μ ≠ 0 by linarith)]
    rw [hrew] at hmul
    have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 * (2 * μ) - (3 + μ) * (4 * μ + 2) ^ 3 := by
      have hu : 0 ≤ μ - 1 := by linarith
      have hident : (5 * (2 + μ)) ^ 3 * (2 * μ) - (3 + μ) * (4 * μ + 2) ^ 3 =
          5886 + 11556 * (μ - 1) + 7416 * (μ - 1) ^ 2 + 1956 * (μ - 1) ^ 3 + 186 * (μ - 1) ^ 4 := by ring
      rw [hident]; positivity
    linarith
  · push Not at hr_half
    have hcf_le : ‖cfac‖ ≤ 3 * μ + 2 := by
      have h1 : μ / r ≤ 2 * μ := by rw [div_le_iff₀ hrpos]; nlinarith only [hr_half, hμ]
      have h2 : 1 / s ≤ 2 := by rw [div_le_iff₀ hspos]; linarith
      linarith
    have hNA_le : (3 + μ) * ‖(1 : ℂ) + t‖ ≤ 2 * (3 + μ) := by
      have h1 := norm_add_le (1 : ℂ) t; rw [norm_one, hr] at h1; nlinarith only [h1, ht_le, hμ]
    have hNB_le : ‖((4 + μ : ℝ) : ℂ) - t‖ ≤ 5 + μ := by
      have h1 := norm_sub_le (((4 + μ : ℝ) : ℂ)) t
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), hr] at h1; linarith
    by_cases hmu6 : 6 ≤ μ
    · have hDB : μ / 3 ≤ ‖(μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ := by
        have h1 := norm_sub_norm_le (μ : ℂ) (-((e₃ : ℂ) / (1 - t) ^ 2))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_div, norm_pow, he3_norm, hs] at h1
        have h2 : 1 / s ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_pos hspos)]; nlinarith only [hs_half]
        linarith
      have hM_le : M ≤ 3 * (5 + μ) / μ := by
        have h1 : M * (μ / 3) ≤ 5 + μ := by nlinarith only [hB, hDB, hNB_le, hMnn]
        have h2 := (le_div_iff₀ (show 0 < μ / 3 by linarith)).mpr h1
        have hrew : (5 + μ) / (μ / 3) = 3 * (5 + μ) / μ := by field_simp [(show μ ≠ 0 by linarith)]
        linarith
      have hprod : M * ‖cfac‖ ^ 3 ≤ (3 * (5 + μ) / μ) * (3 * μ + 2) ^ 3 :=
        mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by positivity)
      have hmul := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) (show 0 < μ by linarith)
      have hrew : (3 * (5 + μ) / μ) * (3 * μ + 2) ^ 3 * μ = 3 * (5 + μ) * (3 * μ + 2) ^ 3 := by
        field_simp [(show μ ≠ 0 by linarith)]
      rw [hrew] at hmul
      have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 * μ - 3 * (5 + μ) * (3 * μ + 2) ^ 3 := by
        have hu : 0 ≤ μ - 6 := by linarith
        have hident : (5 * (2 + μ)) ^ 3 * μ - 3 * (5 + μ) * (3 * μ + 2) ^ 3 =
            120000 + 65200 * (μ - 6) + 13380 * (μ - 6) ^ 2 + 1239 * (μ - 6) ^ 3 + 44 * (μ - 6) ^ 4 := by ring
        rw [hident]; positivity
      linarith
    · push Not at hmu6
      by_cases hclose : ‖t ^ 2 + ((1 : ℝ) * e₂ : ℂ)‖ < 1 / 2
      · rcases close_t_sq_trichotomy (le_refl 1) he₂ ht_le hs_half.le hclose with
          ⟨_, hs52⟩ | ⟨_, him78, _, hs114, _⟩
        · have hDB : (3 / 5 : ℝ) * μ ≤ ‖(μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ := by
            have h1 := norm_sub_norm_le (μ : ℂ) (-((e₃ : ℂ) / (1 - t) ^ 2))
            rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              norm_div, norm_pow, he3_norm, hs] at h1
            have h2 : 1 / s ^ 2 ≤ 2 / 5 := by rw [div_le_iff₀ (sq_pos_of_pos hspos)]; linarith [hs52]
            linarith
          have hM_le : M ≤ (5 / 3 : ℝ) * (5 + μ) / μ := by
            have h1 : M * ((3 / 5 : ℝ) * μ) ≤ 5 + μ := by nlinarith only [hB, hDB, hNB_le, hMnn]
            have h2 := (le_div_iff₀ (show 0 < (3 / 5 : ℝ) * μ by linarith)).mpr h1
            have hrew : (5 + μ) / ((3 / 5 : ℝ) * μ) = (5 / 3 : ℝ) * (5 + μ) / μ := by
              field_simp [(show μ ≠ 0 by linarith)]
            linarith
          have hprod : M * ‖cfac‖ ^ 3 ≤ ((5 / 3 : ℝ) * (5 + μ) / μ) * (3 * μ + 2) ^ 3 :=
            mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by positivity)
          have hmul := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) (show 0 < μ by linarith)
          have hrew : ((5 / 3 : ℝ) * (5 + μ) / μ) * (3 * μ + 2) ^ 3 * μ =
              (5 / 3 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 := by field_simp [(show μ ≠ 0 by linarith)]
          rw [hrew] at hmul
          have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 * μ - (22 / 7 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 := by
            have hu : 0 ≤ μ - 1 := by linarith
            have hident : (5 * (2 + μ)) ^ 3 * μ - (22 / 7 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 =
                7125 / 7 + (14800 / 7 : ℝ) * (μ - 1) + (8730 / 7 : ℝ) * (μ - 1) ^ 2 +
                (2216 / 7 : ℝ) * (μ - 1) ^ 3 + (281 / 7 : ℝ) * (μ - 1) ^ 4 := by ring
            rw [hident]; positivity
          have hmono : (5 / 3 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 ≤ (22 / 7 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 := by
            have : 0 ≤ (5 + μ) * (3 * μ + 2) ^ 3 := by positivity
            nlinarith only [this]
          linarith
        · have hDB : (7 / 22 : ℝ) * μ ≤ ‖(μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2‖ := by
            have heq : (μ : ℂ) + (e₃ : ℂ) / (1 - t) ^ 2 =
                ((μ : ℂ) * (1 - t) ^ 2 + (e₃ : ℂ)) / (1 - t) ^ 2 := by field_simp [h1t]
            rw [heq, norm_div, norm_pow, hs]
            have hnum : (7 / 8 : ℝ) * μ ≤ ‖(μ : ℂ) * (1 - t) ^ 2 + (e₃ : ℂ)‖ := by
              have him : ((μ : ℂ) * (1 - t) ^ 2 + (e₃ : ℂ)).im = μ * ((1 - t) ^ 2).im := by simp
              calc (7 / 8 : ℝ) * μ ≤ μ * |((1 - t) ^ 2).im| := by nlinarith only [him78, hμ]
                _ = |((μ : ℂ) * (1 - t) ^ 2 + (e₃ : ℂ)).im| := by
                  rw [him, abs_mul, abs_of_pos (show 0 < μ by linarith)]
                _ ≤ ‖(μ : ℂ) * (1 - t) ^ 2 + (e₃ : ℂ)‖ := Complex.abs_im_le_norm _
            rw [le_div_iff₀ (sq_pos_of_pos hspos)]; nlinarith only [hnum, hs114, hμ]
          have hM_le : M ≤ (22 / 7 : ℝ) * (5 + μ) / μ := by
            have h1 : M * ((7 / 22 : ℝ) * μ) ≤ 5 + μ := by nlinarith only [hB, hDB, hNB_le, hMnn]
            have h2 := (le_div_iff₀ (show 0 < (7 / 22 : ℝ) * μ by linarith)).mpr h1
            have hrew : (5 + μ) / ((7 / 22 : ℝ) * μ) = (22 / 7 : ℝ) * (5 + μ) / μ := by
              field_simp [(show μ ≠ 0 by linarith)]
            linarith
          have hprod : M * ‖cfac‖ ^ 3 ≤ ((22 / 7 : ℝ) * (5 + μ) / μ) * (3 * μ + 2) ^ 3 :=
            mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by positivity)
          have hmul := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) (show 0 < μ by linarith)
          have hrew : ((22 / 7 : ℝ) * (5 + μ) / μ) * (3 * μ + 2) ^ 3 * μ =
              (22 / 7 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 := by field_simp [(show μ ≠ 0 by linarith)]
          rw [hrew] at hmul
          have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 * μ - (22 / 7 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 := by
            have hu : 0 ≤ μ - 1 := by linarith
            have hident : (5 * (2 + μ)) ^ 3 * μ - (22 / 7 : ℝ) * (5 + μ) * (3 * μ + 2) ^ 3 =
                7125 / 7 + (14800 / 7 : ℝ) * (μ - 1) + (8730 / 7 : ℝ) * (μ - 1) ^ 2 +
                (2216 / 7 : ℝ) * (μ - 1) ^ 3 + (281 / 7 : ℝ) * (μ - 1) ^ 4 := by ring
            rw [hident]; positivity
          linarith
      · push Not at hclose
        have hDA : (1 / 2 : ℝ) * μ ≤ μ * ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by
          have heq : (1 : ℂ) + (e₂ : ℂ) / t ^ 2 =
              (t ^ 2 + ((1 : ℝ) * e₂ : ℂ)) / t ^ 2 := by field_simp [ht0]; push_cast; ring
          have h1 : 1 / 2 ≤ ‖(1 : ℂ) + (e₂ : ℂ) / t ^ 2‖ := by
            rw [heq, norm_div, norm_pow, hr, le_div_iff₀ (sq_pos_of_pos hrpos)]
            have hr2 : r ^ 2 ≤ 1 := by nlinarith only [ht_le, hrpos]
            nlinarith only [hclose, hr2]
          nlinarith only [h1, hμ]
        have hM_le : M ≤ 4 * (3 + μ) / μ := by
          have h1 : M * ((1 / 2 : ℝ) * μ) ≤ 2 * (3 + μ) := by nlinarith only [hA, hDA, hNA_le, hMnn]
          have h2 := (le_div_iff₀ (show 0 < (1 / 2 : ℝ) * μ by linarith)).mpr h1
          have hrew : 2 * (3 + μ) / ((1 / 2 : ℝ) * μ) = 4 * (3 + μ) / μ := by
            field_simp [(show μ ≠ 0 by linarith)]; ring
          linarith
        have hprod : M * ‖cfac‖ ^ 3 ≤ (4 * (3 + μ) / μ) * (3 * μ + 2) ^ 3 :=
          mul_le_mul hM_le (pow_le_pow_left₀ (norm_nonneg _) hcf_le 3) (by positivity) (by positivity)
        have hmul := mul_lt_mul_of_pos_right (hgoal.trans_le hprod) (show 0 < μ by linarith)
        have hrew : (4 * (3 + μ) / μ) * (3 * μ + 2) ^ 3 * μ = 4 * (3 + μ) * (3 * μ + 2) ^ 3 := by
          field_simp [(show μ ≠ 0 by linarith)]
        rw [hrew] at hmul
        have hpoly : 0 ≤ (5 * (2 + μ)) ^ 3 * μ - 4 * (3 + μ) * (3 * μ + 2) ^ 3 := by
          have hu : 0 ≤ μ - 1 := by linarith
          have hident : (5 * (2 + μ)) ^ 3 * μ - 4 * (3 + μ) * (3 * μ + 2) ^ 3 =
              1375 + 2650 * (μ - 1) + 1440 * (μ - 1) ^ 2 + 278 * (μ - 1) ^ 3 + 17 * (μ - 1) ^ 4 := by ring
          rw [hident]; positivity
        linarith


/-- Master Euler Branch I contradiction (`‖t‖ ≤ 1`). -/
lemma euler_c_contra {μ c m₁ m₂ mₚ e₂ e₃ : ℝ} {t u₁ : ℂ}
    (hμ : 1 < μ) (hc : 0 < c)
    (hstrict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3)
    (hm : ValidMasses μ m₁ m₂ mₚ)
    (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_le : ‖t‖ ≤ 1)
    (hE1 : ((5 + μ : ℝ) : ℂ) * u₁ ^ 3 * ((mₚ : ℂ) + (m₂ * e₃ : ℂ) / (1 - t) ^ 2) =
      ((5 + μ - m₁ : ℝ) : ℂ) - (m₂ : ℂ) * t)
    (hE2 : ((5 + μ : ℝ) : ℂ) * u₁ ^ 3 * ((mₚ * e₂ : ℂ) / t ^ 2 - (m₁ * e₃ : ℂ) / (1 - t) ^ 2) =
      ((5 + μ - m₂ : ℝ) : ℂ) * t - (m₁ : ℂ))
    (hec : (c : ℂ) = u₁ * ((m₁ * mₚ : ℂ) + (m₂ * mₚ * e₂ : ℂ) / t +
      (m₁ * m₂ * e₃ : ℂ) / (1 - t))) : False := by
  have hmp : 0 < mₚ := by rcases hm with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> linarith
  have h5 : 0 < 5 + μ := by linarith
  set M : ℝ := (5 + μ) * ‖u₁‖ ^ 3
  have hMnn : 0 ≤ M := by positivity
  have hgoal : (5 * (2 + μ)) ^ 3 <
      M * ‖(m₁ * mₚ : ℂ) + (m₂ * mₚ * e₂ : ℂ) / t + (m₁ * m₂ * e₃ : ℂ) / (1 - t)‖ ^ 3 := by
    have h1 : c = ‖u₁‖ * ‖(m₁ * mₚ : ℂ) + (m₂ * mₚ * e₂ : ℂ) / t +
        (m₁ * m₂ * e₃ : ℂ) / (1 - t)‖ := by
      have := congrArg norm hec
      rw [Complex.norm_real, Real.norm_of_nonneg hc.le, norm_mul] at this
      exact this
    have h2 : (5 + μ) * c ^ 3 =
        M * ‖(m₁ * mₚ : ℂ) + (m₂ * mₚ * e₂ : ℂ) / t + (m₁ * m₂ * e₃ : ℂ) / (1 - t)‖ ^ 3 := by
      rw [h1]; dsimp only [M]; ring
    linarith
  have hA : M * (mₚ * ‖(m₁ : ℂ) + (m₂ * e₂ : ℂ) / t ^ 2‖) =
      (5 + μ - m₁ - m₂) * ‖(m₁ : ℂ) + (m₂ : ℂ) * t‖ := by
    have hcomb : ((5 + μ : ℝ) : ℂ) * u₁ ^ 3 * ((mₚ : ℂ) * ((m₁ : ℂ) + (m₂ * e₂ : ℂ) / t ^ 2)) =
        ((5 + μ - m₁ - m₂ : ℝ) : ℂ) * ((m₁ : ℂ) + (m₂ : ℂ) * t) := by
      have := congrArg₂ (· + ·) (congrArg ((m₁ : ℂ) * ·) hE1) (congrArg ((m₂ : ℂ) * ·) hE2)
      push_cast at this ⊢
      linear_combination this
    have hn := congrArg norm hcomb
    have hMU : 0 ≤ 5 + μ - m₁ - m₂ := by
      rcases hm with ⟨h1',h2',_⟩|⟨h1',h2',_⟩|⟨h1',h2',_⟩|⟨h1',h2',_⟩ <;> linarith
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h5.le,
      Real.norm_of_nonneg hmp.le, Real.norm_of_nonneg hMU] at hn
    simpa only [M, mul_assoc] using hn
  have hB : M * ‖(mₚ : ℂ) + (m₂ * e₃ : ℂ) / (1 - t) ^ 2‖ =
      ‖((5 + μ - m₁ : ℝ) : ℂ) - (m₂ : ℂ) * t‖ := by
    have hn := congrArg norm hE1
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h5.le] at hn
    simpa only [M] using hn
  have hC : M * ‖(mₚ * e₂ : ℂ) / t ^ 2 - (m₁ * e₃ : ℂ) / (1 - t) ^ 2‖ =
      ‖((5 + μ - m₂ : ℝ) : ℂ) * t - (m₁ : ℂ)‖ := by
    have hn := congrArg norm hE2
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h5.le] at hn
    simpa only [M] using hn
  have hD : M * ‖(mₚ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2‖ =
      (5 + μ) * ‖1 - t‖ := by
    have hcomb : ((5 + μ : ℝ) : ℂ) * u₁ ^ 3 *
        ((mₚ : ℂ) * (1 - (e₂ : ℂ) / t ^ 2) + ((m₁ + m₂ : ℝ) : ℂ) * (e₃ : ℂ) / (1 - t) ^ 2) =
        ((5 + μ : ℝ) : ℂ) * (1 - t) := by
      have := congrArg₂ (· - ·) hE1 hE2
      push_cast at this ⊢
      linear_combination this
    have hn := congrArg norm hcomb
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h5.le] at hn
    simpa only [M] using hn
  rcases hm with ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩ | ⟨hm1', hm2', hmp'⟩
  · rw [hm1', hm2', hmp'] at hA hB hD hgoal
    simp only [Complex.ofReal_one, one_mul, mul_one,
      show (5 + μ - 1 : ℝ) = 4 + μ by ring,
      show (4 + μ - 1 : ℝ) = 3 + μ by ring] at hA hB hD hgoal
    exact euler_case_all1 hμ he₂ he₃ ht0 ht1 ht_le hMnn hA hB (by simpa only [one_mul] using hD) hgoal
  · rw [hm1', hm2', hmp'] at hA hB hD hgoal
    simp only [Complex.ofReal_one, one_mul, mul_one,
      show (5 + μ - μ : ℝ) = 5 by ring,
      show (5 - 1 : ℝ) = 4 by norm_num, Complex.ofReal_ofNat] at hA hB hD hgoal
    exact euler_case_m1 hμ he₂ he₃ ht0 ht1 ht_le hMnn hA hB (by simpa only [one_mul] using hD) hgoal
  · rw [hm1', hm2', hmp'] at hA hB hD hgoal
    simp only [Complex.ofReal_one, one_mul, mul_one,
      show (5 + μ - 1 : ℝ) = 4 + μ by ring,
      show (4 + μ - μ : ℝ) = 4 by ring] at hA hB hD hgoal
    exact euler_case_m2 hμ he₂ he₃ ht0 ht1 ht_le hMnn hA hB (by simpa only [one_mul] using hD) hgoal
  · rw [hm1', hm2', hmp'] at hA hB hC hD hgoal
    simp only [Complex.ofReal_one, one_mul, mul_one,
      show (5 + μ - 1 : ℝ) = 4 + μ by ring,
      show (4 + μ - 1 : ℝ) = 3 + μ by ring,
      show ((1 + 1 : ℝ) : ℂ) = 2 by push_cast; ring] at hA hB hC hD hgoal
    exact euler_case_mp hμ he₂ he₃ ht0 ht1 ht_le hMnn hA hB hC hD hgoal

/-! ### Section 3: Valuation & Residue-Field Algebra Helpers -/

section ValHelpers

variable (V : ValuationSubring K)

noncomputable def ιC (hv : ∀ x : ℂ, Germ.const x ∈ V) : ℂ →+* V where
  toFun x := ⟨Germ.const x, hv x⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

noncomputable def κ (hv : ∀ x : ℂ, Germ.const x ∈ V) : ℂ →+* IsLocalRing.ResidueField V :=
  (IsLocalRing.residue V).comp (ιC V hv)

lemma val_const (hv : ∀ x : ℂ, Germ.const x ∈ V) {x : ℂ} (hx : x ≠ 0) :
    V.valuation (Germ.const x) = 1 := by
  have h1 : V.valuation (Germ.const x) ≤ 1 := (V.valuation_le_one_iff _).mpr (hv x)
  have h2 : V.valuation (Germ.const x⁻¹) ≤ 1 := (V.valuation_le_one_iff _).mpr (hv x⁻¹)
  have hmul : (Germ.const x : K) * Germ.const x⁻¹ = 1 := by
    change Germ.const (x * x⁻¹) = Germ.const 1
    rw [mul_inv_cancel₀ hx]
  have hv1 : V.valuation (Germ.const x) * V.valuation (Germ.const x⁻¹) = 1 := by
    rw [← map_mul, hmul, map_one]
  have hge : 1 ≤ V.valuation (Germ.const x) := by
    calc (1 : V.ValueGroup) = V.valuation (Germ.const x) * V.valuation (Germ.const x⁻¹) := hv1.symm
      _ ≤ V.valuation (Germ.const x) * 1 := mul_le_mul_of_nonneg_left h2 zero_le
      _ = V.valuation (Germ.const x) := mul_one _
  exact le_antisymm h1 hge

noncomputable def toRes {x : K} (hx : V.valuation x ≤ 1) : IsLocalRing.ResidueField V :=
  IsLocalRing.residue V ⟨x, (V.valuation_le_one_iff x).mp hx⟩

lemma toRes_eq_zero_iff {x : K} (hx : V.valuation x ≤ 1) :
    toRes V hx = 0 ↔ V.valuation x < 1 := by
  dsimp only [toRes]
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    V.valuation_eq_one_iff]
  exact ⟨fun h => lt_of_le_of_ne hx h, fun h => ne_of_lt h⟩

lemma toRes_const (hv : ∀ x : ℂ, Germ.const x ∈ V) (x : ℂ) :
    toRes V ((V.valuation_le_one_iff _).mpr (hv x)) = κ V hv x := rfl

lemma toRes_add {x y : K} (hx : V.valuation x ≤ 1) (hy : V.valuation y ≤ 1) :
    toRes V ((V.valuation.map_add x y).trans (max_le hx hy)) = toRes V hx + toRes V hy :=
  map_add (IsLocalRing.residue V) ⟨x, (V.valuation_le_one_iff x).mp hx⟩
    ⟨y, (V.valuation_le_one_iff y).mp hy⟩

lemma toRes_sub {x y : K} (hx : V.valuation x ≤ 1) (hy : V.valuation y ≤ 1) :
    toRes V ((V.valuation.map_sub x y).trans (max_le hx hy)) = toRes V hx - toRes V hy :=
  map_sub (IsLocalRing.residue V) ⟨x, (V.valuation_le_one_iff x).mp hx⟩
    ⟨y, (V.valuation_le_one_iff y).mp hy⟩

lemma toRes_mul {x y : K} (hx : V.valuation x ≤ 1) (hy : V.valuation y ≤ 1) :
    toRes V (by rw [map_mul]; exact mul_le_one' hx hy) = toRes V hx * toRes V hy :=
  map_mul (IsLocalRing.residue V) ⟨x, (V.valuation_le_one_iff x).mp hx⟩
    ⟨y, (V.valuation_le_one_iff y).mp hy⟩

lemma toRes_pow {x : K} (hx : V.valuation x ≤ 1) (n : ℕ) :
    toRes V (by rw [map_pow]; exact pow_le_one' hx n) = (toRes V hx) ^ n :=
  map_pow (IsLocalRing.residue V) ⟨x, (V.valuation_le_one_iff x).mp hx⟩ n

/-- Any element of `ResidueField V` annihilated by a nonzero polynomial over `ℂ`
lies in the image of `κ : ℂ →+* ResidueField V`. -/
lemma residue_algebraic_to_complex (hv : ∀ x : ℂ, Germ.const x ∈ V)
    {y : IsLocalRing.ResidueField V} {P : Polynomial ℂ} (hP : P ≠ 0)
    (hroot : Polynomial.eval₂ (κ V hv) y P = 0) :
    ∃ α : ℂ, κ V hv α = y := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hfac := hsp.eq_prod_roots
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hev : Polynomial.eval₂ (κ V hv) y
      (Polynomial.C P.leadingCoeff *
        (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod) = 0 := by
    rw [← hfac]; exact hroot
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C] at hev
  have hlc_ne : κ V hv P.leadingCoeff ≠ 0 := (κ V hv).injective.ne hlc
  have hprod0 : Polynomial.eval₂ (κ V hv) y
      (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod = 0 :=
    (mul_eq_zero.mp hev).resolve_left hlc_ne
  rw [Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
  rw [Multiset.mem_map] at hprod0
  obtain ⟨q, hq, hq0⟩ := hprod0
  rw [Multiset.mem_map] at hq
  obtain ⟨α, _, rfl⟩ := hq
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hq0
  exact ⟨α, (sub_eq_zero.mp hq0).symm⟩

/-- In particular, any element of `ResidueField V` whose `n`-th power (`n > 0`) lies in `κ(ℂ)`
itself lies in `κ(ℂ)`. -/
lemma residue_pow_mem_complex (hv : ∀ x : ℂ, Germ.const x ∈ V)
    {y : IsLocalRing.ResidueField V} {n : ℕ} (hn : 0 < n) {α : ℂ}
    (h : y ^ n = κ V hv α) : ∃ β : ℂ, κ V hv β = y := by
  let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C α
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_true,
      Polynomial.coeff_C, hn.ne', if_false, sub_zero, Polynomial.coeff_zero, one_ne_zero] at hcoeff
  refine residue_algebraic_to_complex V hv hP ?_
  simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, h, sub_self]

end ValHelpers

/-! ### Section 4: Context `Ctx` and Core Valuation / Virial Lemmas -/

structure Ctx where
  μ : ℝ
  hμ : 1 < μ
  c : ℝ
  hc : 0 < c
  hstrict : (5 * (2 + μ)) ^ 3 < (5 + μ) * c ^ 3
  z : Fin 6 → K
  w : Fin 6 → K
  u : Fin 6 → Fin 6 → K
  V : ValuationSubring K
  a : V.ValueGroup
  b : V.ValueGroup
  hsym : ∀ i j, u i j = u j i
  hdiag : ∀ i, u i i = 0
  hdist : ∀ i j, i ≠ j → u i j ^ 2 * ((z i - z j) * (w i - w j)) = 1
  hcz : ∑ i, Germ.const (mass μ i : ℂ) * z i = 0
  hrz : ∀ i, ∑ j, Germ.const (mass μ j : ℂ) * u i j ^ 3 * (z i - z j) = z i
  hcw : ∑ i, Germ.const (mass μ i : ℂ) * w i = 0
  hrw : ∀ i, ∑ j, Germ.const (mass μ j : ℂ) * u i j ^ 3 * (w i - w j) = w i
  hen : ∑ i, ∑ j, Germ.const (mass μ i : ℂ) * Germ.const (mass μ j : ℂ) * u i j =
    2 * Germ.const (c : ℂ)
  hv : ∀ x : ℂ, Germ.const x ∈ V
  ha : 0 < a
  hb : 0 < b
  hab : 1 < a * b
  gz : ∀ i, V.valuation (z i) ≤ a
  gw : ∀ i, V.valuation (w i) ≤ b
  hatt : ∃ i, V.valuation (z i) = a ∧ V.valuation (w i) = b
  D : V.ValueGroup
  U : Finset (Fin 6)
  hD : a * b ≤ D
  hU4 : 4 ≤ U.card
  hcl : ∀ p ∈ U, ∀ q ∈ U, V.valuation (z p - z q) ≤ (D ^ 2 * b)⁻¹
  hsep : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → V.valuation (w p - w q) = b
  hout : ∀ p ∈ U, ∀ q ∉ U, (D ^ 2 * b)⁻¹ < V.valuation (z p - z q)

namespace Ctx

variable (C : Ctx)

noncomputable abbrev v : Valuation K C.V.ValueGroup := C.V.valuation
noncomputable abbrev m (i : Fin 6) : K := Germ.const (mass C.μ i : ℂ)
noncomputable abbrev fz (i j : Fin 6) : K := C.m j * C.u i j ^ 3 * (C.z i - C.z j)
noncomputable abbrev fw (i j : Fin 6) : K := C.m j * C.u i j ^ 3 * (C.w i - C.w j)

noncomputable def ιR : ℝ →+* IsLocalRing.ResidueField C.V :=
  (κ C.V C.hv).comp Complex.ofRealHom

lemma ιR_injective : Function.Injective C.ιR :=
  (κ C.V C.hv).injective.comp Complex.ofReal_injective

noncomputable def res (x : K) (hx : C.v x ≤ 1) : IsLocalRing.ResidueField C.V :=
  toRes C.V hx

lemma res_constR (r : ℝ) :
    C.res (Germ.const (r : ℂ)) ((C.V.valuation_le_one_iff _).mpr (C.hv r)) = C.ιR r := rfl

lemma res_one (h : C.v (1 : K) ≤ 1) : C.res 1 h = 1 := map_one _

lemma res_eq_of_sub_lt {x y : K} (hx : C.v x ≤ 1) (hy : C.v y ≤ 1) (h : C.v (x - y) < 1) :
    C.res x hx = C.res y hy := by
  have h0 : C.res x hx - C.res y hy = 0 := by
    unfold res
    rw [← toRes_sub C.V hx hy]
    exact (toRes_eq_zero_iff C.V _).mpr h
  exact sub_eq_zero.mp h0

lemma res_eq_zero_of_lt {x : K} (hx : C.v x ≤ 1) (h : C.v x < 1) : C.res x hx = 0 :=
  (toRes_eq_zero_iff C.V hx).mpr h

lemma res_ne_zero_of_eq {x : K} (hx : C.v x ≤ 1) (h : C.v x = 1) : C.res x hx ≠ 0 :=
  fun h0 => ne_of_lt ((toRes_eq_zero_iff C.V hx).mp h0) h

lemma res_mul {x y : K} (hx : C.v x ≤ 1) (hy : C.v y ≤ 1)
    (hxy : C.v (x * y) ≤ 1) : C.res (x * y) hxy = C.res x hx * C.res y hy :=
  toRes_mul C.V hx hy

lemma res_add {x y : K} (hx : C.v x ≤ 1) (hy : C.v y ≤ 1)
    (hxy : C.v (x + y) ≤ 1) : C.res (x + y) hxy = C.res x hx + C.res y hy :=
  toRes_add C.V hx hy

lemma res_sub {x y : K} (hx : C.v x ≤ 1) (hy : C.v y ≤ 1)
    (hxy : C.v (x - y) ≤ 1) : C.res (x - y) hxy = C.res x hx - C.res y hy :=
  toRes_sub C.V hx hy

lemma res_pow {x : K} (hx : C.v x ≤ 1) (n : ℕ)
    (hxn : C.v (x ^ n) ≤ 1) : C.res (x ^ n) hxn = (C.res x hx) ^ n :=
  toRes_pow C.V hx n

lemma res_div {x y : K} (hx : C.v x ≤ 1) (hy : C.v y = 1)
    (hxy : C.v (x / y) ≤ 1) : C.res (x / y) hxy = C.res x hx / C.res y hy.le := by
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, map_zero] at hy; exact zero_ne_one hy
  have hyr : C.res y hy.le ≠ 0 := C.res_ne_zero_of_eq hy.le hy
  apply eq_div_of_mul_eq hyr
  rw [← C.res_mul hxy hy.le (by rw [div_mul_cancel₀ _ hy0]; exact hx)]
  congr 1; exact div_mul_cancel₀ x hy0

lemma res_congr {x y : K} (h : x = y) (hx : C.v x ≤ 1) (hy : C.v y ≤ 1) :
    C.res x hx = C.res y hy := by subst h; rfl

lemma mass_pos (i : Fin 6) : 0 < mass C.μ i := by
  unfold mass; split_ifs <;> linarith [C.hμ]

lemma mass_eq_one_or (i : Fin 6) : mass C.μ i = 1 ∨ (i = 5 ∧ mass C.μ i = C.μ) := by
  fin_cases i <;> simp [mass]

lemma validMasses {i₁ i₂ i₃ : Fin 6} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    ValidMasses C.μ (mass C.μ i₁) (mass C.μ i₂) (mass C.μ i₃) := by
  rcases C.mass_eq_one_or i₁ with h1 | ⟨rfl, h1⟩
  · rcases C.mass_eq_one_or i₂ with h2 | ⟨rfl, h2⟩
    · rcases C.mass_eq_one_or i₃ with h3 | ⟨rfl, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    · rcases C.mass_eq_one_or i₃ with h3 | ⟨h5, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact absurd h5.symm h23
  · rcases C.mass_eq_one_or i₂ with h2 | ⟨h5, _⟩
    · rcases C.mass_eq_one_or i₃ with h3 | ⟨h5, _⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact absurd h5.symm h13
    · exact absurd h5.symm h12

lemma validMassPair {i₁ i₂ : Fin 6} (h12 : i₁ ≠ i₂) :
    (mass C.μ i₁ = 1 ∧ mass C.μ i₂ = 1) ∨
    (mass C.μ i₁ = C.μ ∧ mass C.μ i₂ = 1) ∨
    (mass C.μ i₁ = 1 ∧ mass C.μ i₂ = C.μ) := by
  rcases C.mass_eq_one_or i₁ with h1 | ⟨rfl, h1⟩
  · rcases C.mass_eq_one_or i₂ with h2 | ⟨rfl, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rcases C.mass_eq_one_or i₂ with h2 | ⟨h5, _⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact absurd h5.symm h12

lemma sum_mass_univ : ∑ i : Fin 6, mass C.μ i = 5 + C.μ := by
  norm_num [Fin.sum_univ_succ, mass]; ring

lemma sum_m_eq (S : Finset (Fin 6)) :
    ∑ i ∈ S, C.m i = Germ.const ((∑ i ∈ S, mass C.μ i : ℝ) : ℂ) := by
  induction S using Finset.cons_induction with
  | empty => simp; rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih]
    push_cast; rfl

lemma sum_m_univ : ∑ i : Fin 6, C.m i = Germ.const ((5 + C.μ : ℝ) : ℂ) := by
  rw [C.sum_m_eq, C.sum_mass_univ]

lemma val_constR {r : ℝ} (hr : r ≠ 0) : C.v (Germ.const (r : ℂ)) = 1 :=
  val_const C.V C.hv (Complex.ofReal_ne_zero.mpr hr)

lemma val_m (i : Fin 6) : C.v (C.m i) = 1 :=
  C.val_constR (C.mass_pos i).ne'

lemma val_c : C.v (Germ.const (C.c : ℂ)) = 1 :=
  C.val_constR C.hc.ne'

lemma val_sum_m {S : Finset (Fin 6)} (hS : S.Nonempty) : C.v (∑ i ∈ S, C.m i) = 1 := by
  rw [C.sum_m_eq]
  exact C.val_constR (Finset.sum_pos (fun i _ => C.mass_pos i) hS).ne'

-- ValueGroup order helpers
lemma pow_lt_pow_iff {x y : C.V.ValueGroup} {n : ℕ} (hn : n ≠ 0) :
    x ^ n < y ^ n ↔ x < y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (pow_lt_pow_left₀ hgt zero_le hn) (not_lt.mpr h.le)
  · intro h; exact pow_lt_pow_left₀ h zero_le hn

lemma pow_le_pow_iff {x y : C.V.ValueGroup} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ≤ y ^ n ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, C.pow_lt_pow_iff hn]

lemma pow_eq_pow_iff {x y : C.V.ValueGroup} {n : ℕ} (hn : n ≠ 0) :
    x ^ n = y ^ n ↔ x = y := by
  simp only [le_antisymm_iff, C.pow_le_pow_iff hn]

lemma vg_mul_le_left' {y z : C.V.ValueGroup} (hyz : y ≤ z) (x : C.V.ValueGroup) :
    x * y ≤ x * z := mul_le_mul' le_rfl hyz

lemma vg_mul_le_right' {x y : C.V.ValueGroup} (hxy : x ≤ y) (z : C.V.ValueGroup) :
    x * z ≤ y * z := mul_le_mul' hxy le_rfl

lemma vg_mul_lt_left {x y z : C.V.ValueGroup} (hx : 0 < x) (hyz : y < z) :
    x * y < x * z :=
  lt_of_le_of_ne (mul_le_mul' le_rfl hyz.le) (fun h => hyz.ne (mul_left_cancel₀ hx.ne' h))

lemma vg_mul_lt_left' {x y z : C.V.ValueGroup} (hyz : y < z) (hx : 0 < x) :
    x * y < x * z := C.vg_mul_lt_left hx hyz

lemma vg_mul_lt_right {x y z : C.V.ValueGroup} (hxy : x < y) (hz : 0 < z) :
    x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]; exact C.vg_mul_lt_left hz hxy

lemma vg_mul_lt_mul_left_iff {x y z : C.V.ValueGroup} (hx : 0 < x) :
    x * y < x * z ↔ y < z :=
  ⟨fun h => lt_of_not_ge fun hyz => h.not_ge (mul_le_mul' le_rfl hyz), C.vg_mul_lt_left hx⟩

lemma vg_mul_lt_mul_right_iff {x y z : C.V.ValueGroup} (hz : 0 < z) :
    x * z < y * z ↔ x < y := by
  rw [mul_comm x z, mul_comm y z]; exact C.vg_mul_lt_mul_left_iff hz

lemma vg_mul_le_mul_left_iff {x y z : C.V.ValueGroup} (hx : 0 < x) :
    x * y ≤ x * z ↔ y ≤ z :=
  ⟨fun h => le_of_not_gt fun hzy => h.not_gt (C.vg_mul_lt_left hx hzy), fun h => mul_le_mul' le_rfl h⟩

lemma vg_mul_le_mul_right_iff {x y z : C.V.ValueGroup} (hz : 0 < z) :
    x * z ≤ y * z ↔ x ≤ y := by
  rw [mul_comm x z, mul_comm y z]; exact C.vg_mul_le_mul_left_iff hz

lemma vg_lt_of_mul_right {x y z : C.V.ValueGroup} (h : x * z < y * z) : x < y :=
  lt_of_not_ge fun hyx => h.not_ge (mul_le_mul' hyx le_rfl)

lemma vg_le_of_mul_right {x y z : C.V.ValueGroup} (h : x * z ≤ y * z) (hz : 0 < z) : x ≤ y :=
  (C.vg_mul_le_mul_right_iff hz).mp h

lemma vg_lt_inv_iff {x y : C.V.ValueGroup} (hy : 0 < y) : x < y⁻¹ ↔ x * y < 1 := by
  rw [← C.vg_mul_lt_mul_right_iff hy, inv_mul_cancel₀ hy.ne']

lemma vg_le_inv_iff {x y : C.V.ValueGroup} (hy : 0 < y) : x ≤ y⁻¹ ↔ x * y ≤ 1 := by
  rw [← C.vg_mul_le_mul_right_iff hy, inv_mul_cancel₀ hy.ne']

lemma vg_inv_lt_iff {x y : C.V.ValueGroup} (hx : 0 < x) : x⁻¹ < y ↔ 1 < x * y := by
  rw [← C.vg_mul_lt_mul_left_iff hx, mul_inv_cancel₀ hx.ne']

lemma vg_inv_le_iff {x y : C.V.ValueGroup} (hx : 0 < x) : x⁻¹ ≤ y ↔ 1 ≤ x * y := by
  rw [← C.vg_mul_le_mul_left_iff hx, mul_inv_cancel₀ hx.ne']

lemma vg_div_lt_one {x y : C.V.ValueGroup} (hy : 0 < y) : x / y < 1 ↔ x < y := by
  rw [div_eq_mul_inv, ← C.vg_mul_lt_mul_right_iff hy, mul_assoc, inv_mul_cancel₀ hy.ne', mul_one, one_mul]

lemma vg_div_le_one {x y : C.V.ValueGroup} (hy : 0 < y) : x / y ≤ 1 ↔ x ≤ y := by
  rw [div_eq_mul_inv, ← C.vg_mul_le_mul_right_iff hy, mul_assoc, inv_mul_cancel₀ hy.ne', mul_one, one_mul]

lemma vg_mul_lt_mul_of_lt_of_le {a b c d : C.V.ValueGroup} (hab : a < b) (hcd : c ≤ d) (hd : 0 < d) :
    a * c < b * d :=
  (mul_le_mul' le_rfl hcd).trans_lt (C.vg_mul_lt_right hab hd)

lemma one_lt_D : 1 < C.D := C.hab.trans_le C.hD
lemma D_pos : 0 < C.D := zero_lt_one.trans C.one_lt_D
lemma a_ne : C.a ≠ 0 := C.ha.ne'
lemma b_ne : C.b ≠ 0 := C.hb.ne'
lemma D_ne : C.D ≠ 0 := C.D_pos.ne'
lemma inv_a_lt_b : C.a⁻¹ < C.b := by
  rw [C.vg_inv_lt_iff C.ha]; exact C.hab
lemma inv_b_lt_a : C.b⁻¹ < C.a := by
  rw [C.vg_inv_lt_iff C.hb, mul_comm]; exact C.hab

lemma eps_pos : 0 < (C.D ^ 2 * C.b)⁻¹ :=
  inv_pos.mpr (mul_pos (pow_pos C.D_pos 2) C.hb)

lemma eps_mul_b_lt_one : (C.D ^ 2 * C.b)⁻¹ * C.b < 1 := by
  have h1 : (C.D ^ 2 * C.b)⁻¹ * C.b = (C.D ^ 2)⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ C.b_ne, mul_one]
  rw [h1, inv_lt_one₀ (pow_pos C.D_pos 2)]
  exact one_lt_pow₀ C.one_lt_D (by norm_num)

lemma eps_lt_a : (C.D ^ 2 * C.b)⁻¹ < C.a := by
  have h1 : (C.D ^ 2 * C.b)⁻¹ * C.b < C.a * C.b := C.eps_mul_b_lt_one.trans C.hab
  exact (C.vg_mul_lt_mul_right_iff C.hb).mp h1

lemma val_z_sub_le (i j : Fin 6) : C.v (C.z i - C.z j) ≤ C.a :=
  (C.V.valuation.map_sub (C.z i) (C.z j)).trans (max_le (C.gz i) (C.gz j))

lemma val_w_sub_le (i j : Fin 6) : C.v (C.w i - C.w j) ≤ C.b :=
  (C.V.valuation.map_sub (C.w i) (C.w j)).trans (max_le (C.gw i) (C.gw j))

lemma val_u_sq {i j : Fin 6} (hij : i ≠ j) :
    C.v (C.u i j) ^ 2 * (C.v (C.z i - C.z j) * C.v (C.w i - C.w j)) = 1 := by
  have h := congrArg C.v (C.hdist i j hij)
  simpa only [map_mul, map_pow, map_one] using h

lemma val_z_sub_pos {i j : Fin 6} (hij : i ≠ j) : 0 < C.v (C.z i - C.z j) := by
  by_contra h
  have h0 : C.v (C.z i - C.z j) = 0 := le_antisymm (not_lt.mp h) zero_le
  have h1 := C.val_u_sq hij; rw [h0, zero_mul, mul_zero] at h1; exact zero_ne_one h1

lemma val_w_sub_pos {i j : Fin 6} (hij : i ≠ j) : 0 < C.v (C.w i - C.w j) := by
  by_contra h
  have h0 : C.v (C.w i - C.w j) = 0 := le_antisymm (not_lt.mp h) zero_le
  have h1 := C.val_u_sq hij; rw [h0, mul_zero, mul_zero] at h1; exact zero_ne_one h1

lemma val_u_pos {i j : Fin 6} (hij : i ≠ j) : 0 < C.v (C.u i j) := by
  by_contra h
  have h0 : C.v (C.u i j) = 0 := le_antisymm (not_lt.mp h) zero_le
  have h1 := C.val_u_sq hij; rw [h0, zero_pow (by norm_num), zero_mul] at h1; exact zero_ne_one h1

lemma val_fz_sq {i j : Fin 6} (hij : i ≠ j) :
    C.v (C.fz i j) ^ 2 * (C.v (C.z i - C.z j) * C.v (C.w i - C.w j) ^ 3) = 1 := by
  have h1 : C.v (C.fz i j) = C.v (C.u i j) ^ 3 * C.v (C.z i - C.z j) := by
    simp only [fz, map_mul, map_pow, C.val_m, one_mul]
  rw [h1]
  have hu := C.val_u_sq hij
  have hcube := congrArg (· ^ 3) hu
  simp only [mul_pow, one_pow] at hcube
  have hrew : (C.v (C.u i j) ^ 3 * C.v (C.z i - C.z j)) ^ 2 *
      (C.v (C.z i - C.z j) * C.v (C.w i - C.w j) ^ 3) =
      ((C.v (C.u i j) ^ 2) ^ 3 * (C.v (C.z i - C.z j) ^ 3 * C.v (C.w i - C.w j) ^ 3)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show (3 : ℕ) * 2 = 2 * 3 by norm_num,
      show C.v (C.z i - C.z j) ^ 3 = C.v (C.z i - C.z j) ^ 2 * C.v (C.z i - C.z j) by rw [pow_succ]]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hrew]; exact hcube

lemma val_fw_sq {i j : Fin 6} (hij : i ≠ j) :
    C.v (C.fw i j) ^ 2 * (C.v (C.z i - C.z j) ^ 3 * C.v (C.w i - C.w j)) = 1 := by
  have h1 : C.v (C.fw i j) = C.v (C.u i j) ^ 3 * C.v (C.w i - C.w j) := by
    simp only [fw, map_mul, map_pow, C.val_m, one_mul]
  rw [h1]
  have hu := C.val_u_sq hij
  have hcube := congrArg (· ^ 3) hu
  simp only [mul_pow, one_pow] at hcube
  have hrew : (C.v (C.u i j) ^ 3 * C.v (C.w i - C.w j)) ^ 2 *
      (C.v (C.z i - C.z j) ^ 3 * C.v (C.w i - C.w j)) =
      ((C.v (C.u i j) ^ 2) ^ 3 * (C.v (C.z i - C.z j) ^ 3 * C.v (C.w i - C.w j) ^ 3)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show (3 : ℕ) * 2 = 2 * 3 by norm_num,
      show C.v (C.w i - C.w j) ^ 3 = C.v (C.w i - C.w j) ^ 2 * C.v (C.w i - C.w j) by rw [pow_succ]]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hrew]; exact hcube

lemma val_fz_fw_rel {i j : Fin 6} (hij : i ≠ j) :
    C.v (C.fw i j) ^ 6 * C.v (C.z i - C.z j) ^ 8 = C.v (C.fz i j) ^ 2 := by
  have hfz := C.val_fz_sq hij
  have hfw := congrArg (· ^ 3) (C.val_fw_sq hij)
  simp only [mul_pow, ← pow_mul, one_pow, show (2 : ℕ) * 3 = 6 by norm_num,
    show (3 : ℕ) * 3 = 9 by norm_num] at hfw
  have hpos : C.v (C.z i - C.z j) * C.v (C.w i - C.w j) ^ 3 ≠ 0 :=
    (mul_pos (C.val_z_sub_pos hij) (pow_pos (C.val_w_sub_pos hij) 3)).ne'
  apply mul_right_cancel₀ hpos
  calc C.v (C.fw i j) ^ 6 * C.v (C.z i - C.z j) ^ 8 *
        (C.v (C.z i - C.z j) * C.v (C.w i - C.w j) ^ 3)
      = C.v (C.fw i j) ^ 6 * (C.v (C.z i - C.z j) ^ 9 * C.v (C.w i - C.w j) ^ 3) := by
        rw [show C.v (C.z i - C.z j) ^ 9 = C.v (C.z i - C.z j) ^ 8 * C.v (C.z i - C.z j) by rw [pow_succ]]
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 1 := hfw
    _ = C.v (C.fz i j) ^ 2 * (C.v (C.z i - C.z j) * C.v (C.w i - C.w j) ^ 3) := hfz.symm

lemma fz_self (i : Fin 6) : C.fz i i = 0 := by simp [fz, C.hdiag]
lemma fw_self (i : Fin 6) : C.fw i i = 0 := by simp [fw, C.hdiag]

lemma val_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) (g : C.V.ValueGroup)
    (h : ∀ i ∈ s, C.v (f i) ≤ g) : C.v (∑ i ∈ s, f i) ≤ g := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, map_zero]; exact zero_le
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (C.V.valuation.map_add _ _).trans (max_le (h a (Finset.mem_cons_self _ _))
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi))))

lemma val_sum_lt {ι : Type*} (s : Finset ι) (f : ι → K) (g : C.V.ValueGroup) (hg : 0 < g)
    (h : ∀ i ∈ s, C.v (f i) < g) : C.v (∑ i ∈ s, f i) < g := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty, map_zero] using hg
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (C.V.valuation.map_add _ _).trans_lt (max_lt (h a (Finset.mem_cons_self _ _))
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi))))

lemma val_add_eq_left {x y : K} (h : C.v y < C.v x) : C.v (x + y) = C.v x :=
  C.V.valuation.map_add_eq_of_lt_left h

lemma val_sub_eq_left {x y : K} (h : C.v y < C.v x) : C.v (x - y) = C.v x := by
  rw [sub_eq_add_neg]; exact C.val_add_eq_left (by rwa [C.v.map_neg])

lemma val_z_diff_U {p₁ p₂ q : Fin 6} (hp₁ : p₁ ∈ C.U) (hp₂ : p₂ ∈ C.U) (hq : q ∉ C.U) :
    C.v (C.z q - C.z p₁) = C.v (C.z q - C.z p₂) := by
  have hdiff : C.z q - C.z p₁ = (C.z q - C.z p₂) + (C.z p₂ - C.z p₁) := by ring
  rw [hdiff]
  have hlt : C.v (C.z p₂ - C.z p₁) < C.v (C.z q - C.z p₂) := by
    have h1 := C.hcl p₂ hp₂ p₁ hp₁
    have h2 := C.hout p₂ hp₂ q hq
    rw [show C.z q - C.z p₂ = -(C.z p₂ - C.z q) by ring, C.v.map_neg]
    exact h1.trans_lt h2
  exact C.val_add_eq_left hlt

lemma unique_w_close {q p₁ p₂ : Fin 6} (hp₁ : p₁ ∈ C.U) (hp₂ : p₂ ∈ C.U)
    (h1 : C.v (C.w q - C.w p₁) < C.b) (h2 : C.v (C.w q - C.w p₂) < C.b) : p₁ = p₂ := by
  by_contra hne
  have hsep := C.hsep p₂ hp₂ p₁ hp₁ (Ne.symm hne)
  have hsub : C.w p₂ - C.w p₁ = (C.w q - C.w p₁) - (C.w q - C.w p₂) := by ring
  have hlt : C.v (C.w p₂ - C.w p₁) < C.b := by
    rw [hsub]; exact (C.V.valuation.map_sub _ _).trans_lt (max_lt h1 h2)
  exact hlt.ne hsep

lemma val_clean_fz_lt {i j : Fin 6} (hij : i ≠ j)
    (hw : C.v (C.w i - C.w j) = C.b)
    (hr : 1 < C.v (C.z i - C.z j) * C.a ^ 2 * C.b ^ 3) :
    C.v (C.fz i j) < C.a := by
  rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
  have hsq := C.val_fz_sq hij
  rw [hw] at hsq
  have hpos : 0 < C.v (C.z i - C.z j) * C.b ^ 3 :=
    mul_pos (C.val_z_sub_pos hij) (pow_pos C.hb 3)
  rw [← C.vg_mul_lt_mul_right_iff hpos, hsq]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hr

lemma val_clean_fz_lt_of_eq_a {i j : Fin 6} (hij : i ≠ j)
    (hw : C.v (C.w i - C.w j) = C.b) (hr : C.v (C.z i - C.z j) = C.a) :
    C.v (C.fz i j) < C.a := by
  apply C.val_clean_fz_lt hij hw
  rw [hr, show C.a * C.a ^ 2 * C.b ^ 3 = (C.a * C.b) ^ 3 by
    rw [mul_pow, show C.a ^ 3 = C.a ^ 2 * C.a by rw [pow_succ]]; simp only [mul_assoc, mul_comm]]
  exact one_lt_pow₀ C.hab (by norm_num)

lemma val_clean_fw_lt_of_eq_a {i j : Fin 6} (hij : i ≠ j)
    (hw : C.v (C.w i - C.w j) = C.b) (hr : C.v (C.z i - C.z j) = C.a) :
    C.v (C.fw i j) < C.a⁻¹ := by
  rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
  have hsq := C.val_fw_sq hij
  rw [hr, hw] at hsq
  have hpos : 0 < C.a ^ 3 * C.b := mul_pos (pow_pos C.ha 3) C.hb
  rw [← C.vg_mul_lt_mul_right_iff hpos, hsq]
  have heq : (C.a⁻¹) ^ 2 * (C.a ^ 3 * C.b) = C.a * C.b := by
    rw [inv_pow, show C.a ^ 3 = C.a ^ 2 * C.a by rw [pow_succ], ← mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero 2 C.a_ne)]
  rw [heq]; exact C.hab

lemma val_clean_u_lt_of_eq_a {i j : Fin 6} (hij : i ≠ j)
    (hw : C.v (C.w i - C.w j) = C.b) (hr : C.v (C.z i - C.z j) = C.a) :
    C.v (C.u i j) < 1 := by
  rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num), one_pow]
  have hsq := C.val_u_sq hij
  rw [hr, hw] at hsq
  have hpos : 0 < C.a * C.b := mul_pos C.ha C.hb
  rw [← C.vg_mul_lt_mul_right_iff hpos, hsq, one_mul]
  exact C.hab

lemma val_u_le_one_of_fz_le_a {i j : Fin 6} (_hij : i ≠ j)
    (hr : C.v (C.z i - C.z j) = C.a) (hfz : C.v (C.fz i j) ≤ C.a) :
    C.v (C.u i j) ≤ 1 := by
  have h1 : C.v (C.fz i j) = C.v (C.u i j) ^ 3 * C.a := by
    simp only [fz, map_mul, map_pow, C.val_m, one_mul, hr]
  rw [h1] at hfz
  rw [← C.pow_le_pow_iff (show (3 : ℕ) ≠ 0 by norm_num), one_pow]
  exact (C.vg_mul_le_mul_right_iff C.ha).mp (by rwa [one_mul])

lemma val_fw_le_inv_a_of_u_le_one {i j : Fin 6} (hij : i ≠ j)
    (hr : C.v (C.z i - C.z j) = C.a) (hu : C.v (C.u i j) ≤ 1) :
    C.v (C.fw i j) ≤ C.a⁻¹ := by
  have hrew : C.fw i j * (C.z i - C.z j) = C.m j * C.u i j := by
    have hd := C.hdist i j hij
    dsimp only [fw]
    linear_combination C.m j * C.u i j * hd
  have hv : C.v (C.fw i j) * C.a = C.v (C.u i j) := by
    calc C.v (C.fw i j) * C.a
        = C.v (C.fw i j * (C.z i - C.z j)) := by rw [C.V.valuation.map_mul (C.fw i j), hr]
      _ = C.v (C.m j * C.u i j) := congrArg C.v hrew
      _ = C.v (C.u i j) := by rw [map_mul, C.val_m, one_mul]
  rw [C.vg_le_inv_iff C.ha, hv]
  exact hu

/-- Exact shifted virial identity: `∑ i, m_i (z_i - z_{p₀}) w_i = c`. -/
lemma virial_shifted (p₀ : Fin 6) :
    ∑ i : Fin 6, C.m i * (C.z i - C.z p₀) * C.w i = Germ.const (C.c : ℂ) := by
  have hshift : ∑ i : Fin 6, C.m i * (C.z i - C.z p₀) * C.w i =
      ∑ i : Fin 6, C.m i * C.z i * C.w i := by
    have h1 : ∀ i, C.m i * (C.z i - C.z p₀) * C.w i =
        C.m i * C.z i * C.w i - C.z p₀ * (C.m i * C.w i) := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, C.hcw, mul_zero, sub_zero]
  rw [hshift]
  have h2 : 2 * ∑ i : Fin 6, C.m i * C.z i * C.w i = 2 * Germ.const (C.c : ℂ) := by
    have hstep1 : ∑ i : Fin 6, C.m i * C.z i * C.w i =
        ∑ i : Fin 6, ∑ j : Fin 6, C.m i * C.m j * C.u i j ^ 3 * C.z i * (C.w i - C.w j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw := C.hrw i
      calc C.m i * C.z i * C.w i = C.m i * C.z i * ∑ j, C.m j * C.u i j ^ 3 * (C.w i - C.w j) := by rw [hw]
        _ = ∑ j, C.m i * C.z i * (C.m j * C.u i j ^ 3 * (C.w i - C.w j)) := Finset.mul_sum _ _ _
        _ = ∑ j, C.m i * C.m j * C.u i j ^ 3 * C.z i * (C.w i - C.w j) :=
          Finset.sum_congr rfl fun j _ => by ring
    have hswap : ∑ i : Fin 6, ∑ j : Fin 6, C.m i * C.m j * C.u i j ^ 3 * C.z i * (C.w i - C.w j) =
        ∑ i : Fin 6, ∑ j : Fin 6, C.m i * C.m j * C.u i j ^ 3 * (-C.z j) * (C.w i - C.w j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [C.hsym j i]; ring
    calc 2 * ∑ i, C.m i * C.z i * C.w i
        = (∑ i, ∑ j, C.m i * C.m j * C.u i j ^ 3 * C.z i * (C.w i - C.w j)) +
          (∑ i, ∑ j, C.m i * C.m j * C.u i j ^ 3 * (-C.z j) * (C.w i - C.w j)) := by
            rw [two_mul, hstep1, ← hswap]
      _ = ∑ i, ∑ j, C.m i * C.m j * C.u i j ^ 3 * ((C.z i - C.z j) * (C.w i - C.w j)) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, C.m i * C.m j * C.u i j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · subst hij; simp [C.hdiag]
            · have hd := C.hdist i j hij
              linear_combination C.m i * C.m j * C.u i j * hd
      _ = 2 * Germ.const (C.c : ℂ) := C.hen
  have h2ne : (2 : K) ≠ 0 := by
    intro h0
    have h1 := C.val_constR (show (2 : ℝ) ≠ 0 by norm_num)
    have h2' : (Germ.const ((2 : ℝ) : ℂ) : K) = (2 : K) := rfl
    rw [h2', h0, map_zero] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ h2ne h2

lemma virial_U_lt {p₀ : Fin 6} (hp₀ : p₀ ∈ C.U) :
    C.v (∑ p ∈ C.U, C.m p * (C.z p - C.z p₀) * C.w p) < 1 := by
  apply C.val_sum_lt C.U _ 1 zero_lt_one
  intro p hp
  simp only [map_mul, C.val_m, one_mul]
  calc C.v (C.z p - C.z p₀) * C.v (C.w p)
      ≤ (C.D ^ 2 * C.b)⁻¹ * C.b := mul_le_mul' (C.hcl p hp p₀ hp₀) (C.gw p)
    _ < 1 := C.eps_mul_b_lt_one

/-- Exact universal shifted virial decomposition separating `U` and `Uᶜ`. -/
lemma virial_decomp (p₀ : Fin 6) :
    2 * Germ.const (C.c : ℂ) =
      2 * (∑ p ∈ C.U, C.m p * (C.z p - C.z p₀) * C.w p) +
      (∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ, C.m q * C.m q' * C.u q q') +
      2 * (∑ q ∈ C.Uᶜ, ∑ p ∈ C.U, C.m q * C.m p * C.u q p) +
      2 * (∑ q ∈ C.Uᶜ, ∑ p ∈ C.U, C.m q * C.m p * C.u q p ^ 3 * (C.z p - C.z p₀) * (C.w q - C.w p)) := by
  have hsplit : Germ.const (C.c : ℂ) =
      (∑ p ∈ C.U, C.m p * (C.z p - C.z p₀) * C.w p) +
      (∑ q ∈ C.Uᶜ, C.m q * (C.z q - C.z p₀) * C.w q) := by
    rw [← C.virial_shifted p₀, Finset.sum_add_sum_compl]
  have hQc : ∑ q ∈ C.Uᶜ, C.m q * (C.z q - C.z p₀) * C.w q =
      (∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ, C.m q * C.m q' * C.u q q' ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w q')) +
      (∑ q ∈ C.Uᶜ, ∑ p ∈ C.U, C.m q * C.m p * C.u q p ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hw := C.hrw q
    have h1 : C.m q * (C.z q - C.z p₀) * C.w q =
        ∑ j : Fin 6, C.m q * C.m j * C.u q j ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w j) := by
      calc C.m q * (C.z q - C.z p₀) * C.w q
          = C.m q * (C.z q - C.z p₀) * ∑ j, C.m j * C.u q j ^ 3 * (C.w q - C.w j) := by rw [hw]
        _ = ∑ j, C.m q * (C.z q - C.z p₀) * (C.m j * C.u q j ^ 3 * (C.w q - C.w j)) := Finset.mul_sum _ _ _
        _ = ∑ j, C.m q * C.m j * C.u q j ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w j) :=
          Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← Finset.sum_add_sum_compl C.U, add_comm]
  have hQQ : 2 * (∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ,
      C.m q * C.m q' * C.u q q' ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w q')) =
      ∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ, C.m q * C.m q' * C.u q q' := by
    have hswap : ∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ,
        C.m q * C.m q' * C.u q q' ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w q') =
        ∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ,
        C.m q * C.m q' * C.u q q' ^ 3 * (-(C.z q' - C.z p₀)) * (C.w q - C.w q') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
      rw [C.hsym q' q]; ring
    calc 2 * (∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ,
          C.m q * C.m q' * C.u q q' ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w q'))
        = (∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ,
            C.m q * C.m q' * C.u q q' ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w q')) +
          (∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ,
            C.m q * C.m q' * C.u q q' ^ 3 * (-(C.z q' - C.z p₀)) * (C.w q - C.w q')) := by
          rw [two_mul, ← hswap]
      _ = ∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ,
            C.m q * C.m q' * C.u q q' ^ 3 * ((C.z q - C.z q') * (C.w q - C.w q')) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
      _ = ∑ q ∈ C.Uᶜ, ∑ q' ∈ C.Uᶜ, C.m q * C.m q' * C.u q q' := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
          by_cases hqq' : q = q'
          · subst hqq'; simp [C.hdiag]
          · have hd := C.hdist q q' hqq'
            linear_combination C.m q * C.m q' * C.u q q' * hd
  have hQU : ∑ q ∈ C.Uᶜ, ∑ p ∈ C.U,
      C.m q * C.m p * C.u q p ^ 3 * (C.z q - C.z p₀) * (C.w q - C.w p) =
      (∑ q ∈ C.Uᶜ, ∑ p ∈ C.U, C.m q * C.m p * C.u q p) +
      (∑ q ∈ C.Uᶜ, ∑ p ∈ C.U, C.m q * C.m p * C.u q p ^ 3 * (C.z p - C.z p₀) * (C.w q - C.w p)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p hp => ?_
    have hqp : q ≠ p := fun h => (Finset.mem_compl.mp hq) (h ▸ hp)
    have hd := C.hdist q p hqp
    linear_combination C.m q * C.m p * C.u q p * hd
  rw [hsplit, hQc, hQU]
  linear_combination hQQ

/-! ### Section 5: Reusable Single-Body & Three-Cube Contradictions + `|U| = 6`, `|U| = 5` -/

lemma single_body_contradiction {q j : Fin 6} (hqj : q ≠ j) {Mrem Mden : ℝ}
    (hrem : Mrem ≤ 5 + C.μ - mass C.μ q) (hden : 5 ≤ Mden)
    (hMden_big : mass C.μ q = C.μ ∨ mass C.μ j = C.μ → 4 + C.μ ≤ Mden)
    (hu : C.v (C.u q j) ≤ 1)
    (hcube : C.v (C.m j * C.u q j ^ 3 * Germ.const (Mden : ℂ) - Germ.const (Mrem : ℂ)) < 1)
    (hc_eq : C.v (C.m q * C.m j * C.u q j - Germ.const (C.c : ℂ)) < 1) : False := by
  have hm_le : ∀ r : ℝ, C.v (Germ.const (r : ℂ)) ≤ 1 := fun r =>
    (C.V.valuation_le_one_iff _).mpr (C.hv r)
  have h1 : C.ιR (mass C.μ j) * (C.res (C.u q j) hu) ^ 3 * C.ιR Mden = C.ιR Mrem := by
    have hval1 : C.v (C.m j * C.u q j ^ 3 * Germ.const (Mden : ℂ)) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, C.val_m, one_mul]
      exact mul_le_one' (pow_le_one' hu 3) (hm_le Mden)
    have heq := C.res_eq_of_sub_lt hval1 (hm_le Mrem) hcube
    rw [C.res_mul (by rw [map_mul, map_pow, C.val_m, one_mul]; exact pow_le_one' hu 3) (hm_le Mden) hval1,
      C.res_mul (hm_le _) (by rw [map_pow]; exact pow_le_one' hu 3) _,
      C.res_pow hu 3 _] at heq
    exact heq
  have h2 : C.ιR (mass C.μ q) * C.ιR (mass C.μ j) * C.res (C.u q j) hu = C.ιR C.c := by
    have hval1 : C.v (C.m q * C.m j * C.u q j) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu
    have heq := C.res_eq_of_sub_lt hval1 (hm_le C.c) hc_eq
    rw [C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu hval1,
      C.res_mul (hm_le _) (hm_le _) _] at heq
    exact heq
  have hreal : Mden * C.c ^ 3 = mass C.μ q ^ 3 * mass C.μ j ^ 2 * Mrem := by
    apply C.ιR_injective
    simp only [map_mul, map_pow]
    have hc3 := congrArg (· ^ 3) h2.symm
    have hmul := congrArg (C.ιR Mden * ·) hc3
    have h1' : C.ιR Mden * (C.ιR (mass C.μ j) * C.res (C.u q j) hu ^ 3) = C.ιR Mrem := by
      linear_combination h1
    linear_combination hmul + (C.ιR (mass C.μ q) ^ 3 * C.ιR (mass C.μ j) ^ 2) * h1'
  exact single_body_c_contra C.hμ C.hc C.hstrict (C.validMassPair hqj) hrem hden hMden_big hreal

lemma three_cube_contradiction {q₁ q₂ p₁ p₂ : Fin 6}
    (hq12 : q₁ ≠ q₂) (hp1 : p₁ ∈ C.U) (hp2 : p₂ ∈ C.U) (hq1 : q₁ ∉ C.U) (hq2 : q₂ ∉ C.U)
    {A₁ A₂ A₃ : ℝ}
    (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) (hA3 : 0 ≤ A₃)
    (hA1_le : A₁ ≤ (5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₁ * (5 + C.μ)))
    (hA2_le : A₂ ≤ (5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₂ * (5 + C.μ)))
    (hA3_le : A₃ ≤ 1 / (mass C.μ q₁ + mass C.μ q₂))
    {x₁ x₂ x₃ : K}
    (hx1 : C.v x₁ ≤ 1) (hx2 : C.v x₂ ≤ 1) (hx3 : C.v x₃ ≤ 1)
    (h1 : C.res x₁ hx1 ^ 3 = C.ιR A₁)
    (h2 : C.res x₂ hx2 ^ 3 = C.ιR A₂)
    (h3 : C.res x₃ hx3 ^ 3 = C.ιR A₃)
    (hc_eq : C.ιR C.c = C.ιR (mass C.μ q₁ * mass C.μ q₂) * C.res x₃ hx3 +
      C.ιR (mass C.μ q₁ * mass C.μ p₁) * C.res x₁ hx1 +
      C.ιR (mass C.μ q₂ * mass C.μ p₂) * C.res x₂ hx2) : False := by
  obtain ⟨u₁, hu₁⟩ := residue_pow_mem_complex C.V C.hv (show 0 < 3 by norm_num) (α := (A₁ : ℂ)) h1
  obtain ⟨u₂, hu₂⟩ := residue_pow_mem_complex C.V C.hv (show 0 < 3 by norm_num) (α := (A₂ : ℂ)) h2
  obtain ⟨u₃, hu₃⟩ := residue_pow_mem_complex C.V C.hv (show 0 < 3 by norm_num) (α := (A₃ : ℂ)) h3
  have hu1_cube : u₁ ^ 3 = (A₁ : ℂ) := (κ C.V C.hv).injective (by rw [map_pow, hu₁]; exact h1)
  have hu2_cube : u₂ ^ 3 = (A₂ : ℂ) := (κ C.V C.hv).injective (by rw [map_pow, hu₂]; exact h2)
  have hu3_cube : u₃ ^ 3 = (A₃ : ℂ) := (κ C.V C.hv).injective (by rw [map_pow, hu₃]; exact h3)
  have hn1 : ‖u₁‖ ^ 3 = A₁ := by
    have := congrArg norm hu1_cube; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hA1] at this; exact this
  have hn2 : ‖u₂‖ ^ 3 = A₂ := by
    have := congrArg norm hu2_cube; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hA2] at this; exact this
  have hn3 : ‖u₃‖ ^ 3 = A₃ := by
    have := congrArg norm hu3_cube; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hA3] at this; exact this
  have hecC : (C.c : ℂ) = ((mass C.μ q₁ * mass C.μ q₂ : ℝ) : ℂ) * u₃ +
      ((mass C.μ q₁ * mass C.μ p₁ : ℝ) : ℂ) * u₁ + ((mass C.μ q₂ * mass C.μ p₂ : ℝ) : ℂ) * u₂ := by
    apply (κ C.V C.hv).injective
    simp only [map_add, map_mul, hu₁, hu₂, hu₃]
    exact hc_eq
  -- Choose p* ∈ {p₁, p₂} with maximal mass so ValidMasses holds even if p₁ ≠ p₂!
  have hq1p1 : q₁ ≠ p₁ := fun h => hq1 (h ▸ hp1)
  have hq2p1 : q₂ ≠ p₁ := fun h => hq2 (h ▸ hp1)
  have hq1p2 : q₁ ≠ p₂ := fun h => hq1 (h ▸ hp2)
  have hq2p2 : q₂ ≠ p₂ := fun h => hq2 (h ▸ hp2)
  by_cases hmp : mass C.μ p₂ ≤ mass C.μ p₁
  · -- Use mₚ = mass C.μ p₁, rescale u₂' = (mass p₂ / mass p₁) * u₂!
    set u₂' : ℂ := ((mass C.μ p₂ / mass C.μ p₁ : ℝ) : ℂ) * u₂
    have hrat_pos : 0 < mass C.μ p₂ / mass C.μ p₁ := div_pos (C.mass_pos p₂) (C.mass_pos p₁)
    have hrat_le : mass C.μ p₂ / mass C.μ p₁ ≤ 1 := (div_le_one (C.mass_pos p₁)).mpr hmp
    have hnu2' : ‖u₂'‖ ^ 3 ≤ (5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₁ * (5 + C.μ)) := by
      have h1' : ‖u₂'‖ ^ 3 = (mass C.μ p₂ / mass C.μ p₁) ^ 3 * ‖u₂‖ ^ 3 := by
        dsimp [u₂']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrat_pos.le, mul_pow]
      rw [h1', hn2]
      calc (mass C.μ p₂ / mass C.μ p₁) ^ 3 * A₂
          ≤ (mass C.μ p₂ / mass C.μ p₁) ^ 3 *
            ((5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₂ * (5 + C.μ))) :=
            mul_le_mul_of_nonneg_left hA2_le (by positivity)
        _ = (mass C.μ p₂ / mass C.μ p₁) ^ 2 *
            ((5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₁ * (5 + C.μ))) := by
            field_simp [(C.mass_pos p₁).ne', (C.mass_pos p₂).ne', (show 5 + C.μ ≠ 0 by linarith [C.hμ])]
        _ ≤ 1 * ((5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₁ * (5 + C.μ))) := by
            have hsq : (mass C.μ p₂ / mass C.μ p₁) ^ 2 ≤ 1 := by nlinarith only [hrat_pos, hrat_le]
            have hnn : 0 ≤ (5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₁ * (5 + C.μ)) := by
              have hMU : 0 ≤ 5 + C.μ - mass C.μ q₁ - mass C.μ q₂ := by
                rcases C.validMassPair hq12 with ⟨h1',h2'⟩|⟨h1',h2'⟩|⟨h1',h2'⟩ <;> linarith [C.hμ]
              exact div_nonneg hMU (mul_nonneg (C.mass_pos p₁).le (by linarith [C.hμ]))
            exact mul_le_mul_of_nonneg_right hsq hnn
        _ = _ := one_mul _
    have hec' : (C.c : ℂ) = (mass C.μ q₁ * mass C.μ q₂ : ℂ) * u₃ +
        (mass C.μ q₁ * mass C.μ p₁ : ℂ) * u₁ + (mass C.μ q₂ * mass C.μ p₁ : ℂ) * u₂' := by
      dsimp [u₂']; rw [hecC]; push_cast
      have hp1ne : (mass C.μ p₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.mass_pos p₁).ne'
      field_simp [hp1ne]
    exact three_cube_c_contra C.hμ C.hc C.hstrict (C.validMasses hq12 hq1p1 hq2p1)
      (hn1.symm ▸ hA1_le) hnu2' (hn3.symm ▸ hA3_le) hec'
  · -- mass p₁ < mass p₂: use mₚ = mass C.μ p₂, rescale u₁' = (mass p₁ / mass p₂) * u₁!
    push Not at hmp
    set u₁' : ℂ := ((mass C.μ p₁ / mass C.μ p₂ : ℝ) : ℂ) * u₁
    have hrat_pos : 0 < mass C.μ p₁ / mass C.μ p₂ := div_pos (C.mass_pos p₁) (C.mass_pos p₂)
    have hrat_le : mass C.μ p₁ / mass C.μ p₂ ≤ 1 := (div_le_one (C.mass_pos p₂)).mpr hmp.le
    have hnu1' : ‖u₁'‖ ^ 3 ≤ (5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₂ * (5 + C.μ)) := by
      have h1' : ‖u₁'‖ ^ 3 = (mass C.μ p₁ / mass C.μ p₂) ^ 3 * ‖u₁‖ ^ 3 := by
        dsimp [u₁']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrat_pos.le, mul_pow]
      rw [h1', hn1]
      calc (mass C.μ p₁ / mass C.μ p₂) ^ 3 * A₁
          ≤ (mass C.μ p₁ / mass C.μ p₂) ^ 3 *
            ((5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₁ * (5 + C.μ))) :=
            mul_le_mul_of_nonneg_left hA1_le (by positivity)
        _ = (mass C.μ p₁ / mass C.μ p₂) ^ 2 *
            ((5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₂ * (5 + C.μ))) := by
            field_simp [(C.mass_pos p₁).ne', (C.mass_pos p₂).ne', (show 5 + C.μ ≠ 0 by linarith [C.hμ])]
        _ ≤ 1 * ((5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₂ * (5 + C.μ))) := by
            have hsq : (mass C.μ p₁ / mass C.μ p₂) ^ 2 ≤ 1 := by nlinarith only [hrat_pos, hrat_le]
            have hnn : 0 ≤ (5 + C.μ - mass C.μ q₁ - mass C.μ q₂) / (mass C.μ p₂ * (5 + C.μ)) := by
              have hMU : 0 ≤ 5 + C.μ - mass C.μ q₁ - mass C.μ q₂ := by
                rcases C.validMassPair hq12 with ⟨h1',h2'⟩|⟨h1',h2'⟩|⟨h1',h2'⟩ <;> linarith [C.hμ]
              exact div_nonneg hMU (mul_nonneg (C.mass_pos p₂).le (by linarith [C.hμ]))
            exact mul_le_mul_of_nonneg_right hsq hnn
        _ = _ := one_mul _
    have hec' : (C.c : ℂ) = (mass C.μ q₁ * mass C.μ q₂ : ℂ) * u₃ +
        (mass C.μ q₁ * mass C.μ p₂ : ℂ) * u₁' + (mass C.μ q₂ * mass C.μ p₂ : ℂ) * u₂ := by
      dsimp [u₁']; rw [hecC]; push_cast
      have hp2ne : (mass C.μ p₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.mass_pos p₂).ne'
      field_simp [hp2ne]
    exact three_cube_c_contra C.hμ C.hc C.hstrict (C.validMasses hq12 hq1p2 hq2p2)
      hnu1' (hn2.symm ▸ hA2_le) (hn3.symm ▸ hA3_le) hec'

/-- Case `|U| = 6`: `U = univ` contradicts COM + `∃ i₀, v(z i₀) = a`. -/
lemma case_card_6 (h6 : C.U.card = 6) : False := by
  have hU : C.U = Finset.univ := Finset.eq_univ_of_card C.U (by simpa using h6)
  obtain ⟨i₀, hi₀z, _⟩ := C.hatt
  have heq : Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z i₀ =
      ∑ j : Fin 6, C.m j * (C.z i₀ - C.z j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, C.hcz, sub_zero, C.sum_m_univ]
  have hLHS : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z i₀) = C.a := by
    rw [map_mul, C.val_constR (by linarith [C.hμ]), one_mul, hi₀z]
  have hRHS : C.v (∑ j : Fin 6, C.m j * (C.z i₀ - C.z j)) ≤ (C.D ^ 2 * C.b)⁻¹ := by
    apply C.val_sum_le
    intro j _
    rw [map_mul, C.val_m, one_mul]
    exact C.hcl i₀ (hU ▸ Finset.mem_univ i₀) j (hU ▸ Finset.mem_univ j)
  rw [heq] at hLHS
  exact (hRHS.trans_lt C.eps_lt_a).ne hLHS

/-- Case `|U| = 5`: unique outside body `q` and unique `w`-close `p* ∈ U` contradict `single_body_c_contra`. -/
lemma case_card_5 (h5 : C.U.card = 5) : False := by
  have hUc : C.Uᶜ.card = 1 := by
    have := Finset.card_compl C.U; simp only [Fintype.card_fin] at this; omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hUc
  have hq_notU : q ∉ C.U := by
    have : q ∈ C.Uᶜ := by rw [hq_eq]; exact Finset.mem_singleton_self q
    exact Finset.mem_compl.mp this
  have hmemU : ∀ i : Fin 6, i ∈ C.U ↔ i ≠ q := by
    intro i; simp only [← not_iff_not, ← Finset.mem_compl, hq_eq, Finset.mem_singleton, not_not]
  obtain ⟨p₀, hp₀U⟩ : C.U.Nonempty := Finset.card_pos.mp (by omega)
  have hM_U_eq : ∑ p ∈ C.U, mass C.μ p = 5 + C.μ - mass C.μ q := by
    have h1 := C.sum_mass_univ
    rw [← Finset.sum_add_sum_compl C.U, hq_eq, Finset.sum_singleton] at h1
    linarith
  -- COM: m_q (z_q - z_{p₀}) + (5 + μ) z_{p₀} = O((D² b)⁻¹)
  have hcom_diff : C.m q * (C.z q - C.z p₀) + Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z p₀ =
      -(∑ p ∈ C.U, C.m p * (C.z p - C.z p₀)) := by
    have h1 := C.hcz
    rw [← Finset.sum_add_sum_compl C.U, hq_eq, Finset.sum_singleton] at h1
    have h2 : ∑ p ∈ C.U, C.m p * (C.z p - C.z p₀) =
        (∑ p ∈ C.U, C.m p * C.z p) - (∑ p ∈ C.U, C.m p) * C.z p₀ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h3 : (∑ p ∈ C.U, C.m p) + C.m q = Germ.const ((5 + C.μ : ℝ) : ℂ) := by
      rw [← C.sum_m_univ, ← Finset.sum_add_sum_compl C.U, hq_eq, Finset.sum_singleton]
    linear_combination h1 + h2 - C.z p₀ * h3
  have hU_zerr : C.v (∑ p ∈ C.U, C.m p * (C.z p - C.z p₀)) < C.a := by
    calc C.v (∑ p ∈ C.U, C.m p * (C.z p - C.z p₀))
        ≤ (C.D ^ 2 * C.b)⁻¹ := C.val_sum_le _ _ _ fun p hp => by
          rw [map_mul, C.val_m, one_mul]; exact C.hcl p hp p₀ hp₀U
      _ < C.a := C.eps_lt_a
  -- Show v(z_q - z_{p₀}) = a, v(z_q) = a, v(z_{p₀}) = a!
  have hv_zq : C.v (C.z q) = C.a := by
    by_contra hne
    have hlt : C.v (C.z q) < C.a := lt_of_le_of_ne (C.gz q) hne
    obtain ⟨i₀, hi₀z, _⟩ := C.hatt
    have hi₀U : i₀ ∈ C.U := (hmemU i₀).mpr (fun h => hne (h ▸ hi₀z))
    have hzp0 : C.v (C.z p₀) = C.a := by
      have heq : C.z p₀ = C.z i₀ + (C.z p₀ - C.z i₀) := by ring
      rw [heq]; exact (C.val_add_eq_left ((C.hcl p₀ hp₀U i₀ hi₀U).trans_lt (hi₀z.symm ▸ C.eps_lt_a))).trans hi₀z
    -- Then m_q z_q + (M_U) z_{p₀} = -∑_{p∈U} m_p (z_p - z_{p₀}) has LHS val a, RHS val < a!
    have heq2 : (∑ p ∈ C.U, C.m p) * C.z p₀ =
        -(C.m q * C.z q) - (∑ p ∈ C.U, C.m p * (C.z p - C.z p₀)) := by
      have h1 := C.hcz
      rw [← Finset.sum_add_sum_compl C.U, hq_eq, Finset.sum_singleton] at h1
      have h2 : ∑ p ∈ C.U, C.m p * (C.z p - C.z p₀) =
          (∑ p ∈ C.U, C.m p * C.z p) - (∑ p ∈ C.U, C.m p) * C.z p₀ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linear_combination h1 + h2
    have hL : C.v ((∑ p ∈ C.U, C.m p) * C.z p₀) = C.a := by
      rw [map_mul, C.val_sum_m ⟨p₀, hp₀U⟩, one_mul, hzp0]
    have hR : C.v (-(C.m q * C.z q) - (∑ p ∈ C.U, C.m p * (C.z p - C.z p₀))) < C.a := by
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ hU_zerr)
      rw [C.v.map_neg, map_mul, C.val_m, one_mul]; exact hlt
    rw [heq2] at hL; exact hR.ne hL
  -- Now M_U * (z_q - z_{p₀}) - (5 + μ) z_q = ∑_{p∈U} m_p (z_p - z_{p₀}) has val < a!
  have hrel_z : Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ) * (C.z q - C.z p₀) -
      Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z q = ∑ p ∈ C.U, C.m p * (C.z p - C.z p₀) := by
    have h1 : ∑ p ∈ C.U, C.m p = Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ) := by
      rw [C.sum_m_eq, hM_U_eq]
    have h2 : Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ) + C.m q =
        Germ.const ((5 + C.μ : ℝ) : ℂ) := by
      rw [← h1, ← C.sum_m_univ, ← Finset.sum_add_sum_compl C.U, hq_eq, Finset.sum_singleton]
    linear_combination -hcom_diff + (C.z q - C.z p₀) * h2
  have hdiff_a : ∀ p ∈ C.U, C.v (C.z q - C.z p) = C.a := by
    have hp0a : C.v (C.z q - C.z p₀) = C.a := by
      have h1 : Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ) * (C.z q - C.z p₀) =
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z q + ∑ p ∈ C.U, C.m p * (C.z p - C.z p₀) := by
        linear_combination hrel_z
      have hv1 := congrArg C.v h1
      have hMpos : 0 < 5 + C.μ - mass C.μ q := by rw [← hM_U_eq]; exact Finset.sum_pos (fun i _ => C.mass_pos i) ⟨p₀, hp₀U⟩
      rw [map_mul, C.val_constR hMpos.ne', one_mul] at hv1
      have hL : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z q) = C.a := by
        rw [map_mul, C.val_constR (by linarith [C.hμ]), one_mul, hv_zq]
      rw [hv1]; exact (C.val_add_eq_left (hL.symm ▸ hU_zerr)).trans hL
    intro p hp
    rw [C.val_z_diff_U hp hp₀U hq_notU, hp0a]
  -- Find unique p* ∈ U with v(w_q - w_{p*}) < b (otherwise all terms in q's z-eq have val < a!)
  have hex_close : ∃ pstar ∈ C.U, C.v (C.w q - C.w pstar) < C.b := by
    by_contra hno
    push Not at hno
    have hlt : C.v (C.z q) < C.a := by
      rw [← C.hrz q]
      apply C.val_sum_lt _ _ C.a C.ha
      intro j _
      by_cases hjq : j = q
      · subst hjq; simp only [C.hdiag, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, map_zero]; exact C.ha
      · have hjU : j ∈ C.U := (hmemU j).mpr hjq
        have hw : C.v (C.w q - C.w j) = C.b := le_antisymm (C.val_w_sub_le q j) (hno j hjU)
        exact C.val_clean_fz_lt_of_eq_a (Ne.symm hjq) hw (hdiff_a j hjU)
    exact hlt.ne hv_zq
  obtain ⟨pstar, hpstarU, hclose_w⟩ := hex_close
  have hclean : ∀ p ∈ C.U, p ≠ pstar → C.v (C.w q - C.w p) = C.b := by
    intro p hp hne
    refine le_antisymm (C.val_w_sub_le q p) ?_
    by_contra hlt; push Not at hlt
    exact hne (C.unique_w_close hp hpstarU hlt hclose_w)
  -- In q's z-eq: fz q pstar - z q = -(∑_{p ∈ U.erase pstar} fz q p) has val < a!
  have hfz_eq : C.fz q pstar - C.z q = -(∑ p ∈ C.U.erase pstar, C.fz q p) := by
    have h1 := C.hrz q
    rw [← Finset.sum_add_sum_compl C.U, hq_eq, Finset.sum_singleton] at h1
    have h2 : ∑ p ∈ C.U, C.fz q p = C.fz q pstar + ∑ p ∈ C.U.erase pstar, C.fz q p :=
      (Finset.add_sum_erase C.U (C.fz q) hpstarU).symm
    have h3 : C.fz q q = 0 := C.fz_self q
    linear_combination h1 - h2 - h3
  have hfz_rem_lt : C.v (∑ p ∈ C.U.erase pstar, C.fz q p) < C.a := by
    apply C.val_sum_lt _ _ C.a C.ha
    intro p hp
    have hpU : p ∈ C.U := Finset.mem_of_mem_erase hp
    have hpne : p ≠ pstar := Finset.ne_of_mem_erase hp
    have hqp : q ≠ p := fun h => hq_notU (h ▸ hpU)
    exact C.val_clean_fz_lt_of_eq_a hqp (hclean p hpU hpne) (hdiff_a p hpU)
  have hfz_a : C.v (C.fz q pstar) = C.a := by
    have h1 : C.fz q pstar = C.z q - ∑ p ∈ C.U.erase pstar, C.fz q p := by linear_combination hfz_eq
    rw [h1]; exact (C.val_sub_eq_left (hv_zq.symm ▸ hfz_rem_lt)).trans hv_zq
  have hqpstar : q ≠ pstar := fun h => hq_notU (h ▸ hpstarU)
  have hu_le : C.v (C.u q pstar) ≤ 1 :=
    C.val_u_le_one_of_fz_le_a hqpstar (hdiff_a pstar hpstarU) hfz_a.le
  -- Cube congruence: m_{p*} u^3 * (5 + μ) - (5 + μ - m_q) has val < 1!
  have hcube_lt : C.v (C.m pstar * C.u q pstar ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
      Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ)) < 1 := by
    have hmul_eq : (C.m pstar * C.u q pstar ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
        Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ)) * (C.z q - C.z pstar) =
        Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz q pstar - C.z q) +
        Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ) * (C.z pstar - C.z p₀) -
        (Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ) * (C.z q - C.z p₀) -
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z q) := by
      dsimp only [fz]; ring
    have hv_prod : C.v ((C.m pstar * C.u q pstar ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
        Germ.const ((5 + C.μ - mass C.μ q : ℝ) : ℂ)) * (C.z q - C.z pstar)) < C.a := by
      rw [hmul_eq]
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, C.val_constR (by linarith [C.hμ]), one_mul, hfz_eq, C.v.map_neg]; exact hfz_rem_lt
        · have hMpos : 0 < 5 + C.μ - mass C.μ q := by rw [← hM_U_eq]; exact Finset.sum_pos (fun i _ => C.mass_pos i) ⟨p₀, hp₀U⟩
          rw [map_mul, C.val_constR hMpos.ne', one_mul]
          exact (C.hcl pstar hpstarU p₀ hp₀U).trans_lt C.eps_lt_a
      · rw [hrel_z]; exact hU_zerr
    rw [map_mul, hdiff_a pstar hpstarU] at hv_prod
    exact (C.vg_mul_lt_mul_right_iff C.ha).mp (by rwa [one_mul])
  -- Virial congruence via virial_decomp with p₀ := pstar!
  have hc_lt : C.v (C.m q * C.m pstar * C.u q pstar - Germ.const (C.c : ℂ)) < 1 := by
    have hvd := C.virial_decomp pstar
    rw [hq_eq, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at hvd
    simp only [C.hdiag, mul_zero, add_zero] at hvd
    have hsplit1 : ∑ p ∈ C.U, C.m q * C.m p * C.u q p =
        C.m q * C.m pstar * C.u q pstar + ∑ p ∈ C.U.erase pstar, C.m q * C.m p * C.u q p :=
      (Finset.add_sum_erase C.U _ hpstarU).symm
    have hsplit2 : ∑ p ∈ C.U, C.m q * C.m p * C.u q p ^ 3 * (C.z p - C.z pstar) * (C.w q - C.w p) =
        ∑ p ∈ C.U.erase pstar, C.m q * C.m p * C.u q p ^ 3 * (C.z p - C.z pstar) * (C.w q - C.w p) := by
      rw [← Finset.add_sum_erase C.U _ hpstarU]; simp
    have h2eq : 2 * (C.m q * C.m pstar * C.u q pstar - Germ.const (C.c : ℂ)) =
        -(2 * (∑ p ∈ C.U, C.m p * (C.z p - C.z pstar) * C.w p)) -
        2 * (∑ p ∈ C.U.erase pstar, C.m q * C.m p * C.u q p) -
        2 * (∑ p ∈ C.U.erase pstar, C.m q * C.m p * C.u q p ^ 3 * (C.z p - C.z pstar) * (C.w q - C.w p)) := by
      linear_combination -hvd - 2 * hsplit1 - 2 * hsplit2
    have h2val : C.v (2 : K) = 1 := C.val_constR (show (2 : ℝ) ≠ 0 by norm_num)
    have h2lt : C.v (2 * (C.m q * C.m pstar * C.u q pstar - Germ.const (C.c : ℂ))) < 1 := by
      rw [h2eq]
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · rw [C.v.map_neg, map_mul, h2val, one_mul]; exact C.virial_U_lt hpstarU
        · rw [map_mul, h2val, one_mul]
          apply C.val_sum_lt _ _ 1 zero_lt_one
          intro p hp
          have hpU := Finset.mem_of_mem_erase hp
          have hqp : q ≠ p := fun h => hq_notU (h ▸ hpU)
          rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]
          exact C.val_clean_u_lt_of_eq_a hqp (hclean p hpU (Finset.ne_of_mem_erase hp)) (hdiff_a p hpU)
      · rw [map_mul, h2val, one_mul]
        apply C.val_sum_lt _ _ 1 zero_lt_one
        intro p hp
        have hpU := Finset.mem_of_mem_erase hp
        have hqp : q ≠ p := fun h => hq_notU (h ▸ hpU)
        have hrew : C.m q * C.m p * C.u q p ^ 3 * (C.z p - C.z pstar) * (C.w q - C.w p) =
            C.m q * (C.z p - C.z pstar) * C.fw q p := by dsimp only [fw]; ring
        rw [hrew, map_mul, map_mul, C.val_m, one_mul]
        have hfw_lt := C.val_clean_fw_lt_of_eq_a hqp (hclean p hpU (Finset.ne_of_mem_erase hp)) (hdiff_a p hpU)
        calc C.v (C.z p - C.z pstar) * C.v (C.fw q p)
            ≤ (C.D ^ 2 * C.b)⁻¹ * C.b := mul_le_mul' (C.hcl p hpU pstar hpstarU) (hfw_lt.le.trans C.inv_a_lt_b.le)
          _ < 1 := C.eps_mul_b_lt_one
    rwa [map_mul, h2val, one_mul] at h2lt
  exact C.single_body_contradiction hqpstar le_rfl (by linarith [C.hμ]) (fun _ => by linarith [C.hμ])
    hu_le hcube_lt hc_lt

end Ctx

namespace Ctx

/-! ### Section 6: Case `|U| = 4` Infrastructure & Subcases 4.0, 1, 2, 3A -/

structure Card4 (C : Ctx) where
  q₁ : Fin 6
  q₂ : Fin 6
  hq12 : q₁ ≠ q₂
  hUc : C.Uᶜ = {q₁, q₂}
  p₀ : Fin 6
  hp₀ : p₀ ∈ C.U
  hr1 : C.v (C.z q₁ - C.z p₀) = C.a
  hr2 : C.v (C.z q₂ - C.z p₀) ≤ C.a

namespace Card4

variable {C : Ctx} (F : Card4 C)

lemma q1_notU : F.q₁ ∉ C.U := by
  have : F.q₁ ∈ C.Uᶜ := by rw [F.hUc]; simp
  exact Finset.mem_compl.mp this

lemma q2_notU : F.q₂ ∉ C.U := by
  have : F.q₂ ∈ C.Uᶜ := by rw [F.hUc]; simp
  exact Finset.mem_compl.mp this

lemma q1_ne_p {p : Fin 6} (hp : p ∈ C.U) : F.q₁ ≠ p := fun h => F.q1_notU (h ▸ hp)
lemma q2_ne_p {p : Fin 6} (hp : p ∈ C.U) : F.q₂ ≠ p := fun h => F.q2_notU (h ▸ hp)

lemma memU_iff (i : Fin 6) : i ∈ C.U ↔ i ≠ F.q₁ ∧ i ≠ F.q₂ := by
  rw [← not_not (a := i ∈ C.U), ← Finset.mem_compl, F.hUc, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma r1_eq {p : Fin 6} (hp : p ∈ C.U) : C.v (C.z F.q₁ - C.z p) = C.a := by
  rw [C.val_z_diff_U hp F.hp₀ F.q1_notU, F.hr1]

lemma r2_eq {p : Fin 6} (hp : p ∈ C.U) :
    C.v (C.z F.q₂ - C.z p) = C.v (C.z F.q₂ - C.z F.p₀) :=
  C.val_z_diff_U hp F.hp₀ F.q2_notU

lemma sum_compl {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ i ∈ C.Uᶜ, f i = f F.q₁ + f F.q₂ := by
  rw [F.hUc, Finset.sum_pair F.hq12]

lemma sum_univ {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ i : Fin 6, f i = f F.q₁ + f F.q₂ + ∑ p ∈ C.U, f p := by
  rw [← Finset.sum_add_sum_compl C.U, F.sum_compl, add_comm]

lemma MU_eq : ∑ p ∈ C.U, mass C.μ p = 5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ := by
  have h1 := C.sum_mass_univ
  rw [F.sum_univ] at h1; linarith

lemma MU_pos : 0 < 5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ := by
  rw [← F.MU_eq]; exact Finset.sum_pos (fun i _ => C.mass_pos i) ⟨F.p₀, F.hp₀⟩

lemma sum_m_U : ∑ p ∈ C.U, C.m p = Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) := by
  rw [C.sum_m_eq, F.MU_eq]

lemma com_eq :
    C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) +
      Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.p₀ =
    -(∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀)) := by
  have h1 := C.hcz
  rw [F.sum_univ] at h1
  have h2 : ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) =
      (∑ p ∈ C.U, C.m p * C.z p) - (∑ p ∈ C.U, C.m p) * C.z F.p₀ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h3 : C.m F.q₁ + C.m F.q₂ + ∑ p ∈ C.U, C.m p = Germ.const ((5 + C.μ : ℝ) : ℂ) := by
    rw [← F.sum_univ, C.sum_m_univ]
  linear_combination h1 + h2 - C.z F.p₀ * h3

lemma U_zerr_lt : C.v (∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀)) < C.a := by
  calc C.v (∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀))
      ≤ (C.D ^ 2 * C.b)⁻¹ := C.val_sum_le _ _ _ fun p hp => by
        rw [map_mul, C.val_m, one_mul]; exact C.hcl p hp F.p₀ F.hp₀
    _ < C.a := C.eps_lt_a

lemma virial_eq :
    C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ -
      Germ.const (C.c : ℂ) =
    -(∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) := by
  have h1 := C.virial_shifted F.p₀
  rw [F.sum_univ] at h1
  linear_combination h1

lemma fz_q1_eq : C.fz F.q₁ F.q₂ + ∑ p ∈ C.U, C.fz F.q₁ p = C.z F.q₁ := by
  have h1 : ∑ j, C.fz F.q₁ j = C.z F.q₁ := C.hrz F.q₁; rw [F.sum_univ, C.fz_self, zero_add] at h1; exact h1

lemma fz_q2_eq : C.fz F.q₂ F.q₁ + ∑ p ∈ C.U, C.fz F.q₂ p = C.z F.q₂ := by
  have h1 : ∑ j, C.fz F.q₂ j = C.z F.q₂ := C.hrz F.q₂; rw [F.sum_univ, C.fz_self, add_zero] at h1; exact h1

lemma fw_q1_eq : C.fw F.q₁ F.q₂ + ∑ p ∈ C.U, C.fw F.q₁ p = C.w F.q₁ := by
  have h1 : ∑ j, C.fw F.q₁ j = C.w F.q₁ := C.hrw F.q₁; rw [F.sum_univ, C.fw_self, zero_add] at h1; exact h1

lemma fw_q2_eq : C.fw F.q₂ F.q₁ + ∑ p ∈ C.U, C.fw F.q₂ p = C.w F.q₂ := by
  have h1 : ∑ j, C.fw F.q₂ j = C.w F.q₂ := C.hrw F.q₂; rw [F.sum_univ, C.fw_self, add_zero] at h1; exact h1

lemma val_fz_q1_q2_eq : C.v (C.fz F.q₂ F.q₁) = C.v (C.fz F.q₁ F.q₂) := by
  have h1 : C.m F.q₂ * C.fz F.q₂ F.q₁ = -(C.m F.q₁ * C.fz F.q₁ F.q₂) := by
    dsimp only [fz]; rw [C.hsym F.q₂ F.q₁]; ring
  have hv := congrArg C.v h1
  simpa only [C.v.map_neg, map_mul, C.val_m, one_mul] using hv

lemma val_fw_q1_q2_eq : C.v (C.fw F.q₂ F.q₁) = C.v (C.fw F.q₁ F.q₂) := by
  have h1 : C.m F.q₂ * C.fw F.q₂ F.q₁ = -(C.m F.q₁ * C.fw F.q₁ F.q₂) := by
    dsimp only [fw]; rw [C.hsym F.q₂ F.q₁]; ring
  have hv := congrArg C.v h1
  simpa only [C.v.map_neg, map_mul, C.val_m, one_mul] using hv

/-- Helper for `r₂ < a`: forces `v(z_{p₀}) = a`, `v(z_{q₂}) = a`, `v(z_{q₁} - z_{q₂}) = a`, `v(z_{q₁}) = a`. -/
lemma r2_lt_a_vals (hr2_lt : C.v (C.z F.q₂ - C.z F.p₀) < C.a) :
    C.v (C.z F.p₀) = C.a ∧ C.v (C.z F.q₂) = C.a ∧
    C.v (C.z F.q₁ - C.z F.q₂) = C.a ∧ C.v (C.z F.q₁) = C.a := by
  have hzp0 : C.v (C.z F.p₀) = C.a := by
    by_contra hne
    have hlt : C.v (C.z F.p₀) < C.a := lt_of_le_of_ne (C.gz F.p₀) hne
    have h1 : C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) =
        -(C.m F.q₂ * (C.z F.q₂ - C.z F.p₀)) - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.p₀ -
        ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) := by linear_combination F.com_eq
    have hL : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀)) = C.a := by
      rw [map_mul, C.val_m, one_mul, F.hr1]
    have hR : C.v (-(C.m F.q₂ * (C.z F.q₂ - C.z F.p₀)) - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.p₀ -
        ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀)) < C.a := by
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ F.U_zerr_lt)
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · rw [C.v.map_neg, map_mul, C.val_m, one_mul]; exact hr2_lt
      · rw [map_mul, C.val_constR (by linarith [C.hμ]), one_mul]; exact hlt
    rw [h1] at hL; exact hR.ne hL
  have hzq2 : C.v (C.z F.q₂) = C.a := by
    have heq : C.z F.q₂ = C.z F.p₀ + (C.z F.q₂ - C.z F.p₀) := by ring
    rw [heq]; exact (C.val_add_eq_left (hzp0.symm ▸ hr2_lt)).trans hzp0
  have hrho : C.v (C.z F.q₁ - C.z F.q₂) = C.a := by
    have heq : C.z F.q₁ - C.z F.q₂ = (C.z F.q₁ - C.z F.p₀) - (C.z F.q₂ - C.z F.p₀) := by ring
    rw [heq]; exact (C.val_sub_eq_left (F.hr1.symm ▸ hr2_lt)).trans F.hr1
  have hzq1 : C.v (C.z F.q₁) = C.a := by
    have hrem : C.m F.q₁ * C.z F.q₁ + Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) * C.z F.p₀ =
        -(C.m F.q₂ * (C.z F.q₂ - C.z F.p₀)) - ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) := by
      have hsum : C.m F.q₁ + Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) =
          Germ.const ((5 + C.μ : ℝ) : ℂ) := by
        have : (mass C.μ F.q₁ : ℂ) + ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) = ((5 + C.μ : ℝ) : ℂ) := by
          push_cast; ring
        change Germ.const ((mass C.μ F.q₁ : ℂ) + ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ)) = _
        rw [this]
      linear_combination F.com_eq + C.z F.p₀ * hsum
    have hMpos : 0 < 5 + C.μ - mass C.μ F.q₁ := by
      rcases C.mass_eq_one_or F.q₁ with h | ⟨_, h⟩ <;> linarith [C.hμ]
    have h1 : C.m F.q₁ * C.z F.q₁ = -(Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) * C.z F.p₀) -
        C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) - ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) := by
      linear_combination hrem
    have hL : C.v (-(Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) * C.z F.p₀)) = C.a := by
      rw [C.v.map_neg, map_mul, C.val_constR hMpos.ne', one_mul, hzp0]
    have herr : C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) + ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀)) < C.a := by
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ F.U_zerr_lt)
      rw [map_mul, C.val_m, one_mul]; exact hr2_lt
    have hv : C.v (C.m F.q₁ * C.z F.q₁) = C.a := by
      have h1' : C.m F.q₁ * C.z F.q₁ = -(Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) * C.z F.p₀) -
          (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) + ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀)) := by
        linear_combination h1
      rw [h1']; exact (C.val_sub_eq_left (hL.symm ▸ herr)).trans hL
    rwa [map_mul, C.val_m, one_mul] at hv
  exact ⟨hzp0, hzq2, hrho, hzq1⟩

/-- Subcase 4.0: `r₂ * a² * b³ ≤ 1`. -/
lemma case_r2_small (hr2_sm : C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3 ≤ 1) : False := by
  set r₂ := C.v (C.z F.q₂ - C.z F.p₀)
  have hr2_pos : 0 < r₂ := C.val_z_sub_pos (F.q2_ne_p F.hp₀)
  have hr2_lt_a : r₂ < C.a := by
    have h1 : r₂ * (C.a ^ 2 * C.b ^ 3) < C.a * (C.a ^ 2 * C.b ^ 3) := by
      have h3 : 1 < (C.a * C.b) ^ 3 := one_lt_pow₀ C.hab (by norm_num)
      have heq : C.a * (C.a ^ 2 * C.b ^ 3) = (C.a * C.b) ^ 3 := by rw [mul_pow, ← mul_assoc, ← pow_succ']
      rw [heq]; exact (by simpa only [mul_assoc] using hr2_sm : r₂ * (C.a ^ 2 * C.b ^ 3) ≤ 1).trans_lt h3
    exact (C.vg_mul_lt_mul_right_iff (mul_pos (pow_pos C.ha 2) (pow_pos C.hb 3))).mp h1
  have hr2_mul_b_lt : r₂ * C.b < 1 := by
    have h1 : (r₂ * C.b) * (C.a * C.b) ^ 2 ≤ 1 := by
      have heq : (r₂ * C.b) * (C.a * C.b) ^ 2 = r₂ * C.a ^ 2 * C.b ^ 3 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, mul_assoc, mul_left_comm, mul_comm]
      rw [heq]; exact hr2_sm
    have h2 : 1 < (C.a * C.b) ^ 2 := one_lt_pow₀ C.hab (by norm_num)
    have hpos : 0 < (C.a * C.b) ^ 2 := zero_lt_one.trans h2
    exact (C.vg_mul_lt_mul_right_iff hpos).mp (h1.trans_lt (by rwa [one_mul]))
  obtain ⟨hzp0, hzq2, hrho, hzq1⟩ := F.r2_lt_a_vals hr2_lt_a
  -- In q₁'s z-eq, any j ≠ q₁ with v(fz q₁ j) ≥ a has v(w q₁ - w j) ≤ a⁻¹!
  have hfz_imp_w : ∀ j : Fin 6, j ≠ F.q₁ → C.a ≤ C.v (C.fz F.q₁ j) →
      C.v (C.w F.q₁ - C.w j) ≤ C.a⁻¹ := by
    intro j hj hfz
    have hzj : C.v (C.z F.q₁ - C.z j) = C.a := by
      by_cases hj2 : j = F.q₂
      · subst hj2; exact hrho
      · exact F.r1_eq ((F.memU_iff j).mpr ⟨hj, hj2⟩)
    have hsq := C.val_fz_sq (Ne.symm hj)
    rw [hzj] at hsq
    have hle : C.a ^ 2 * (C.a * C.v (C.w F.q₁ - C.w j) ^ 3) ≤ 1 := by
      calc C.a ^ 2 * (C.a * C.v (C.w F.q₁ - C.w j) ^ 3)
          ≤ C.v (C.fz F.q₁ j) ^ 2 * (C.a * C.v (C.w F.q₁ - C.w j) ^ 3) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hfz 2) zero_le
        _ = 1 := hsq
    rw [← C.pow_le_pow_iff (show (3 : ℕ) ≠ 0 by norm_num), inv_pow]
    have ha3 : 0 < C.a ^ 3 := pow_pos C.ha 3
    rw [C.vg_le_inv_iff ha3]
    have hrew : C.v (C.w F.q₁ - C.w j) ^ 3 * C.a ^ 3 = C.a ^ 2 * (C.a * C.v (C.w F.q₁ - C.w j) ^ 3) := by
      simp only [pow_succ, pow_zero, mul_one, mul_assoc, mul_left_comm, mul_comm]
    rw [hrew]; exact hle
  -- Check whether any p ∈ U has v(fz q₁ p) ≥ a, and whether v(fz q₁ q₂) ≥ a!
  -- First rule out BOTH p₁* ∈ U and q₂ having v(fz q₁ ·) ≥ a!
  have hnot_both : ¬ (∃ p₁ ∈ C.U, C.a ≤ C.v (C.fz F.q₁ p₁) ∧ C.a ≤ C.v (C.fz F.q₁ F.q₂)) := by
    rintro ⟨p₁, hp₁U, hfz1, hfz2⟩
    have hsA : C.v (C.w F.q₁ - C.w p₁) ≤ C.a⁻¹ := hfz_imp_w p₁ (F.q1_ne_p hp₁U).symm hfz1
    have hsB : C.v (C.w F.q₁ - C.w F.q₂) ≤ C.a⁻¹ := hfz_imp_w F.q₂ F.hq12.symm hfz2
    -- Every other p ∈ U \ {p₁} has v(w q₁ - w p) = b, hence v(fz q₁ p) < a!
    have hclean1 : ∀ p ∈ C.U.erase p₁, C.v (C.fz F.q₁ p) < C.a := by
      intro p hp
      have hpU := Finset.mem_of_mem_erase hp
      have hpne := Finset.ne_of_mem_erase hp
      have hw : C.v (C.w F.q₁ - C.w p) = C.b := by
        refine le_antisymm (C.val_w_sub_le _ _) ?_
        by_contra hlt; push Not at hlt
        exact hpne (C.unique_w_close hpU hp₁U hlt (hsA.trans_lt C.inv_a_lt_b))
      exact C.val_clean_fz_lt_of_eq_a (F.q1_ne_p hpU) hw (F.r1_eq hpU)
    -- Therefore sA ≤ sB (else sB < sA => fz q₁ q₂ strictly dominates q₁'s z-eq)!
    have hsA_le_sB : C.v (C.w F.q₁ - C.w p₁) ≤ C.v (C.w F.q₁ - C.w F.q₂) := by
      by_contra hgt; push Not at hgt
      have hdom : C.v (C.fz F.q₁ p₁) < C.v (C.fz F.q₁ F.q₂) := by
        rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
        have hsq1 := C.val_fz_sq (F.q1_ne_p hp₁U); rw [F.r1_eq hp₁U] at hsq1
        have hsq2 := C.val_fz_sq F.hq12; rw [hrho] at hsq2
        have h1 : C.a * C.v (C.w F.q₁ - C.w F.q₂) ^ 3 < C.a * C.v (C.w F.q₁ - C.w p₁) ^ 3 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgt zero_le (by norm_num)) C.ha
        have hpos1 : 0 < C.a * C.v (C.w F.q₁ - C.w F.q₂) ^ 3 :=
          mul_pos C.ha (pow_pos (C.val_w_sub_pos F.hq12) 3)
        have hpos2 : 0 < C.a * C.v (C.w F.q₁ - C.w p₁) ^ 3 :=
          mul_pos C.ha (pow_pos (C.val_w_sub_pos (F.q1_ne_p hp₁U)) 3)
        have hmul := mul_lt_mul_of_pos_left h1 (pow_pos (C.val_u_pos F.hq12) 0) -- simpler via inv!
        have heq1 : C.v (C.fz F.q₁ p₁) ^ 2 = (C.a * C.v (C.w F.q₁ - C.w p₁) ^ 3)⁻¹ :=
          eq_inv_of_mul_eq_one_left hsq1
        have heq2 : C.v (C.fz F.q₁ F.q₂) ^ 2 = (C.a * C.v (C.w F.q₁ - C.w F.q₂) ^ 3)⁻¹ :=
          eq_inv_of_mul_eq_one_left hsq2
        rw [heq1, heq2]; exact inv_lt_inv₀ hpos2 hpos1 |>.mpr h1
      have hgt_a : C.a < C.v (C.fz F.q₁ F.q₂) := hfz1.trans_lt hdom
      have hrest : C.v (∑ p ∈ C.U, C.fz F.q₁ p) < C.v (C.fz F.q₁ F.q₂) := by
        rw [← Finset.add_sum_erase C.U (C.fz F.q₁) hp₁U]
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt hdom ?_)
        exact (C.val_sum_lt _ _ C.a C.ha hclean1).trans hgt_a
      have hv := F.fz_q1_eq
      have hval : C.v (C.z F.q₁) = C.v (C.fz F.q₁ F.q₂) := by
        rw [← hv]; exact C.val_add_eq_left hrest
      exact hgt_a.ne (hzq1.symm.trans hval)
    -- Now sC := v(w q₂ - w p₁) ≤ max(sA, sB) = sB ≤ a⁻¹, so fz q₂ p₁ strictly dominates q₂'s z-eq!
    have hsC_le_sB : C.v (C.w F.q₂ - C.w p₁) ≤ C.v (C.w F.q₁ - C.w F.q₂) := by
      have heq : C.w F.q₂ - C.w p₁ = (C.w F.q₁ - C.w p₁) - (C.w F.q₁ - C.w F.q₂) := by ring
      rw [heq]; exact (C.V.valuation.map_sub _ _).trans (max_le hsA_le_sB le_rfl)
    have hsC_le_inva : C.v (C.w F.q₂ - C.w p₁) ≤ C.a⁻¹ := hsC_le_sB.trans hsB
    have hfz_q2_p1_gt_q1 : C.v (C.fz F.q₂ F.q₁) < C.v (C.fz F.q₂ p₁) := by
      rw [F.val_fz_q1_q2_eq, ← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsq1 := C.val_fz_sq F.hq12; rw [hrho] at hsq1
      have hsq2 := C.val_fz_sq (F.q2_ne_p hp₁U); rw [F.r2_eq hp₁U] at hsq2
      have hpos1 : 0 < C.a * C.v (C.w F.q₁ - C.w F.q₂) ^ 3 :=
        mul_pos C.ha (pow_pos (C.val_w_sub_pos F.hq12) 3)
      have hpos2 : 0 < r₂ * C.v (C.w F.q₂ - C.w p₁) ^ 3 :=
        mul_pos hr2_pos (pow_pos (C.val_w_sub_pos (F.q2_ne_p hp₁U)) 3)
      have hlt : r₂ * C.v (C.w F.q₂ - C.w p₁) ^ 3 < C.a * C.v (C.w F.q₁ - C.w F.q₂) ^ 3 :=
        C.vg_mul_lt_mul_of_lt_of_le hr2_lt_a (pow_le_pow_left₀ zero_le hsC_le_sB 3)
          (pow_pos (C.val_w_sub_pos F.hq12) 3)
      rw [eq_inv_of_mul_eq_one_left hsq1, eq_inv_of_mul_eq_one_left hsq2]
      exact (inv_lt_inv₀ hpos1 hpos2).mpr hlt
    have hfz_q2_p1_gt_a : C.a < C.v (C.fz F.q₂ p₁) :=
      (hfz2.trans_eq F.val_fz_q1_q2_eq.symm).trans_lt hfz_q2_p1_gt_q1
    have hfz_q2_p1_gt_clean : ∀ p ∈ C.U.erase p₁, C.v (C.fz F.q₂ p) < C.v (C.fz F.q₂ p₁) := by
      intro p hp
      have hpU := Finset.mem_of_mem_erase hp
      have hpne := Finset.ne_of_mem_erase hp
      have hw : C.v (C.w F.q₂ - C.w p) = C.b := by
        refine le_antisymm (C.val_w_sub_le _ _) ?_
        by_contra hlt; push Not at hlt
        exact hpne (C.unique_w_close hpU hp₁U hlt (hsC_le_inva.trans_lt C.inv_a_lt_b))
      rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsqp := C.val_fz_sq (F.q2_ne_p hpU); rw [F.r2_eq hpU, hw] at hsqp
      have hsq1 := C.val_fz_sq (F.q2_ne_p hp₁U); rw [F.r2_eq hp₁U] at hsq1
      have hposp : 0 < r₂ * C.b ^ 3 := mul_pos hr2_pos (pow_pos C.hb 3)
      have hpos1 : 0 < r₂ * C.v (C.w F.q₂ - C.w p₁) ^ 3 :=
        mul_pos hr2_pos (pow_pos (C.val_w_sub_pos (F.q2_ne_p hp₁U)) 3)
      have hlt : r₂ * C.v (C.w F.q₂ - C.w p₁) ^ 3 < r₂ * C.b ^ 3 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hsC_le_inva.trans_lt C.inv_a_lt_b) zero_le (by norm_num)) hr2_pos
      rw [eq_inv_of_mul_eq_one_left hsqp, eq_inv_of_mul_eq_one_left hsq1]
      exact (inv_lt_inv₀ hposp hpos1).mpr hlt
    have hsplit : C.z F.q₂ = C.fz F.q₂ p₁ + (C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₁, C.fz F.q₂ p) := by
      have h1 := F.fz_q2_eq
      rw [← Finset.add_sum_erase C.U (C.fz F.q₂) hp₁U] at h1
      linear_combination -h1
    have hrest_lt : C.v (C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₁, C.fz F.q₂ p) < C.v (C.fz F.q₂ p₁) :=
      (C.V.valuation.map_add _ _).trans_lt (max_lt hfz_q2_p1_gt_q1
        (C.val_sum_lt _ _ _ (C.ha.trans hfz_q2_p1_gt_a) hfz_q2_p1_gt_clean))
    have hv := C.val_add_eq_left hrest_lt
    rw [← hsplit, hzq2] at hv
    exact hfz_q2_p1_gt_a.ne hv
  -- Therefore a UNIQUE j ≠ q₁ has v(fz q₁ j) ≥ a (and all other k ≠ q₁, j have v(fz q₁ k) < a)!
  have hex_j : ∃ j : Fin 6, j ≠ F.q₁ ∧ C.a ≤ C.v (C.fz F.q₁ j) := by
    by_contra hno; push Not at hno
    have hlt : C.v (C.z F.q₁) < C.a := by
      rw [← C.hrz F.q₁]
      apply C.val_sum_lt _ _ C.a C.ha
      intro k _
      by_cases hk : k = F.q₁
      · subst hk; simp only [sub_self, mul_zero, map_zero]; exact C.ha
      · exact hno k hk
    exact hlt.ne hzq1
  obtain ⟨j, hjq1, hfz_j_ge⟩ := hex_j
  have hother_lt : ∀ k : Fin 6, k ≠ F.q₁ → k ≠ j → C.v (C.fz F.q₁ k) < C.a := by
    intro k hkq1 hkj
    by_contra hge; push Not at hge
    by_cases hj2 : j = F.q₂
    · subst hj2
      have hkU : k ∈ C.U := (F.memU_iff k).mpr ⟨hkq1, hkj⟩
      exact hnot_both ⟨k, hkU, hge, hfz_j_ge⟩
    · have hjU : j ∈ C.U := (F.memU_iff j).mpr ⟨hjq1, hj2⟩
      by_cases hk2 : k = F.q₂
      · subst hk2; exact hnot_both ⟨j, hjU, hfz_j_ge, hge⟩
      · have hkU : k ∈ C.U := (F.memU_iff k).mpr ⟨hkq1, hk2⟩
        have hw1 := (hfz_imp_w j hjq1 hfz_j_ge).trans_lt C.inv_a_lt_b
        have hw2 := (hfz_imp_w k hkq1 hge).trans_lt C.inv_a_lt_b
        exact hkj (C.unique_w_close hkU hjU hw2 hw1)
  have hzj : C.v (C.z F.q₁ - C.z j) = C.a := by
    by_cases hj2 : j = F.q₂
    · subst hj2; exact hrho
    · exact F.r1_eq ((F.memU_iff j).mpr ⟨hjq1, hj2⟩)
  have hfz_eq : C.fz F.q₁ j - C.z F.q₁ = -(∑ k ∈ Finset.univ.erase j, C.fz F.q₁ k) := by
    have h1 := C.hrz F.q₁
    rw [← Finset.add_sum_erase Finset.univ (C.fz F.q₁) (Finset.mem_univ j)] at h1
    linear_combination h1
  have hfz_rem_lt : C.v (∑ k ∈ Finset.univ.erase j, C.fz F.q₁ k) < C.a := by
    apply C.val_sum_lt _ _ C.a C.ha
    intro k hk
    by_cases hkq1 : k = F.q₁
    · subst hkq1; rw [C.fz_self, map_zero]; exact C.ha
    · exact hother_lt k hkq1 (Finset.ne_of_mem_erase hk)
  have hfz_j_eq : C.v (C.fz F.q₁ j) = C.a := by
    have h1 : C.fz F.q₁ j = C.z F.q₁ - ∑ k ∈ Finset.univ.erase j, C.fz F.q₁ k := by
      linear_combination hfz_eq
    rw [h1]; exact (C.val_sub_eq_left (hzq1.symm ▸ hfz_rem_lt)).trans hzq1
  have hu_le : C.v (C.u F.q₁ j) ≤ 1 := C.val_u_le_one_of_fz_le_a hjq1.symm hzj hfz_j_eq.le
  -- Cube congruence: m_j u^3 * (5 + μ) - (5 + μ - m_{q₁}) has val < 1!
  have hrel_z : Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀) -
      Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ =
      C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) + ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) := by
    have hsum : C.m F.q₁ + Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) =
        Germ.const ((5 + C.μ : ℝ) : ℂ) := by
      have : (mass C.μ F.q₁ : ℂ) + ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) = ((5 + C.μ : ℝ) : ℂ) := by
        push_cast; ring
      change Germ.const ((mass C.μ F.q₁ : ℂ) + ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ)) = _
      rw [this]
    linear_combination -F.com_eq + (C.z F.q₁ - C.z F.p₀) * hsum
  have hzj_p0 : C.v (C.z j - C.z F.p₀) < C.a := by
    by_cases hj2 : j = F.q₂
    · subst hj2; exact hr2_lt_a
    · exact (C.hcl j ((F.memU_iff j).mpr ⟨hjq1, hj2⟩) F.p₀ F.hp₀).trans_lt C.eps_lt_a
  have hcube_lt : C.v (C.m j * C.u F.q₁ j ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
      Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ)) < 1 := by
    have hmul_eq : (C.m j * C.u F.q₁ j ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
        Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ)) * (C.z F.q₁ - C.z j) =
        Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₁ j - C.z F.q₁) +
        Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) * (C.z j - C.z F.p₀) -
        (Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀) -
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁) := by
      dsimp only [fz]; ring
    have hv_prod : C.v ((C.m j * C.u F.q₁ j ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
        Germ.const ((5 + C.μ - mass C.μ F.q₁ : ℝ) : ℂ)) * (C.z F.q₁ - C.z j)) < C.a := by
      rw [hmul_eq]
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, C.val_constR (by linarith [C.hμ]), one_mul, hfz_eq, C.v.map_neg]; exact hfz_rem_lt
        · have hMpos : 0 < 5 + C.μ - mass C.μ F.q₁ := by
            rcases C.mass_eq_one_or F.q₁ with h | ⟨_, h⟩ <;> linarith [C.hμ]
          rw [map_mul, C.val_constR hMpos.ne', one_mul]; exact hzj_p0
      · rw [hrel_z]
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ F.U_zerr_lt)
        rw [map_mul, C.val_m, one_mul]; exact hr2_lt_a
    rw [map_mul, hzj] at hv_prod
    exact (C.vg_mul_lt_mul_right_iff C.ha).mp (by rwa [one_mul])
  -- Energy congruence: from virial_eq, q₂ drops out (r₂*b < 1), and w_{q₁} = fw q₁ j + ∑_{k≠j} fw q₁ k!
  have hfw_other_lt : ∀ k ∈ Finset.univ.erase j, C.v (C.fw F.q₁ k) < C.a⁻¹ := by
    intro k hk
    by_cases hkq1 : k = F.q₁
    · subst hkq1; rw [C.fw_self, map_zero]; exact inv_pos.mpr C.ha
    · have hzk : C.v (C.z F.q₁ - C.z k) = C.a := by
        by_cases hk2 : k = F.q₂
        · subst hk2; exact hrho
        · exact F.r1_eq ((F.memU_iff k).mpr ⟨hkq1, hk2⟩)
      have hfz_k : C.v (C.fz F.q₁ k) < C.a := hother_lt k hkq1 (Finset.ne_of_mem_erase hk)
      have hu_lt : C.v (C.u F.q₁ k) < 1 := by
        have h1 : C.v (C.fz F.q₁ k) = C.v (C.u F.q₁ k) ^ 3 * C.a := by
          simp only [fz, map_mul, map_pow, C.val_m, one_mul, hzk]
        rw [h1] at hfz_k
        rw [← C.pow_lt_pow_iff (show (3 : ℕ) ≠ 0 by norm_num), one_pow]
        exact (C.vg_mul_lt_mul_right_iff C.ha).mp (by rwa [one_mul])
      have hrew : C.fw F.q₁ k * (C.z F.q₁ - C.z k) = C.m k * C.u F.q₁ k := by
        have hd := C.hdist F.q₁ k (Ne.symm hkq1)
        dsimp only [fw]; linear_combination C.m k * C.u F.q₁ k * hd
      rw [C.vg_lt_inv_iff C.ha]
      calc C.v (C.fw F.q₁ k) * C.a
          = C.v (C.fw F.q₁ k * (C.z F.q₁ - C.z k)) := by rw [C.V.valuation.map_mul (C.fw F.q₁ k), hzk]
        _ = C.v (C.m k * C.u F.q₁ k) := by rw [hrew]
        _ < 1 := by rw [map_mul, C.val_m, one_mul]; exact hu_lt
  have hc_lt : C.v (C.m F.q₁ * C.m j * C.u F.q₁ j - Germ.const (C.c : ℂ)) < 1 := by
    have hw_split : C.w F.q₁ = C.fw F.q₁ j + ∑ k ∈ Finset.univ.erase j, C.fw F.q₁ k := by
      have h1 : ∑ k, C.fw F.q₁ k = C.w F.q₁ := C.hrw F.q₁
      rw [← Finset.add_sum_erase Finset.univ (C.fw F.q₁) (Finset.mem_univ j)] at h1
      exact h1.symm
    have hq1_term : C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ =
        C.m F.q₁ * C.m j * C.u F.q₁ j +
        C.m F.q₁ * (C.z j - C.z F.p₀) * C.fw F.q₁ j +
        C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * (∑ k ∈ Finset.univ.erase j, C.fw F.q₁ k) := by
      rw [hw_split]
      have hd := C.hdist F.q₁ j hjq1.symm
      dsimp only [fw]
      linear_combination C.m F.q₁ * C.m j * C.u F.q₁ j * hd
    have heq : C.m F.q₁ * C.m j * C.u F.q₁ j - Germ.const (C.c : ℂ) =
        -(∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) -
        C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ -
        C.m F.q₁ * (C.z j - C.z F.p₀) * C.fw F.q₁ j -
        C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * (∑ k ∈ Finset.univ.erase j, C.fw F.q₁ k) := by
      linear_combination F.virial_eq - hq1_term
    rw [heq]
    refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · rw [C.v.map_neg]; exact C.virial_U_lt F.hp₀
        · rw [map_mul, map_mul, C.val_m, one_mul]
          exact (mul_le_mul_of_nonneg_left (C.gw F.q₂) zero_le).trans_lt hr2_mul_b_lt
      · rw [map_mul, map_mul, C.val_m, one_mul]
        have hfwj := C.val_fw_le_inv_a_of_u_le_one hjq1.symm hzj hu_le
        calc C.v (C.z j - C.z F.p₀) * C.v (C.fw F.q₁ j)
            ≤ C.v (C.z j - C.z F.p₀) * C.a⁻¹ := mul_le_mul_of_nonneg_left hfwj zero_le
          _ < C.a * C.a⁻¹ := mul_lt_mul_of_pos_right hzj_p0 (inv_pos.mpr C.ha)
          _ = 1 := mul_inv_cancel₀ C.a_ne
    · rw [map_mul, map_mul, C.val_m, one_mul, F.hr1]
      have hsum_lt := C.val_sum_lt _ _ C.a⁻¹ (inv_pos.mpr C.ha) hfw_other_lt
      calc C.a * C.v (∑ k ∈ Finset.univ.erase j, C.fw F.q₁ k)
          < C.a * C.a⁻¹ := mul_lt_mul_of_pos_left hsum_lt C.ha
        _ = 1 := mul_inv_cancel₀ C.a_ne
  exact C.single_body_contradiction hjq1.symm le_rfl (by linarith [C.hμ]) (fun _ => by linarith [C.hμ])
    hu_le hcube_lt hc_lt

/-- Case 1 (`|U| = 4`, `1 < r₂ a² b³`): neither `q₁` nor `q₂` is `w`-close to any `p ∈ U`. -/
lemma case_1 (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    (hno1 : ∀ p ∈ C.U, C.v (C.w F.q₁ - C.w p) = C.b)
    (hno2 : ∀ p ∈ C.U, C.v (C.w F.q₂ - C.w p) = C.b) : False := by
  have hU1_lt : C.v (∑ p ∈ C.U, C.fz F.q₁ p) < C.a :=
    C.val_sum_lt C.U _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt_of_eq_a (F.q1_ne_p hp) (hno1 p hp) (F.r1_eq hp)
  have hU2_lt : C.v (∑ p ∈ C.U, C.fz F.q₂ p) < C.a :=
    C.val_sum_lt C.U _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt (F.q2_ne_p hp) (hno2 p hp) (by rw [F.r2_eq hp]; exact hr2_big)
  -- m₁ z_{q₁} + m₂ z_{q₂} = m₁ ∑_U fz q₁ p + m₂ ∑_U fz q₂ p has val < a!
  have h12_sum : C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂ =
      C.m F.q₁ * (∑ p ∈ C.U, C.fz F.q₁ p) + C.m F.q₂ * (∑ p ∈ C.U, C.fz F.q₂ p) := by
    have hcancel : C.m F.q₁ * C.fz F.q₁ F.q₂ + C.m F.q₂ * C.fz F.q₂ F.q₁ = 0 := by
      dsimp only [fz]; rw [C.hsym F.q₂ F.q₁]; ring
    linear_combination -C.m F.q₁ * F.fz_q1_eq - C.m F.q₂ * F.fz_q2_eq + hcancel
  have h12_lt : C.v (C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) < C.a := by
    rw [h12_sum]
    refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, C.val_m, one_mul]; exact hU1_lt
    · rw [map_mul, C.val_m, one_mul]; exact hU2_lt
  -- From COM: (∑_{p∈U} m_p) z_{p₀} = -(m₁ z_{q₁} + m₂ z_{q₂}) - ∑_U m_p (z_p - z_{p₀}) has val < a!
  have hzp0_lt : C.v (C.z F.p₀) < C.a := by
    have heq : (∑ p ∈ C.U, C.m p) * C.z F.p₀ =
        -(C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) - ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) := by
      have h1 := C.hcz; rw [F.sum_univ] at h1
      have h2 : ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) =
          (∑ p ∈ C.U, C.m p * C.z p) - (∑ p ∈ C.U, C.m p) * C.z F.p₀ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linear_combination h1 + h2
    have hlt : C.v ((∑ p ∈ C.U, C.m p) * C.z F.p₀) < C.a := by
      rw [heq]; exact (C.V.valuation.map_sub _ _).trans_lt (max_lt (by rwa [C.v.map_neg]) F.U_zerr_lt)
    rwa [map_mul, C.val_sum_m ⟨F.p₀, F.hp₀⟩, one_mul] at hlt
  have hzp_lt : ∀ p ∈ C.U, C.v (C.z p) < C.a := by
    intro p hp
    have heq : C.z p = C.z F.p₀ + (C.z p - C.z F.p₀) := by ring
    rw [heq]
    exact (C.V.valuation.map_add _ _).trans_lt (max_lt hzp0_lt ((C.hcl p hp F.p₀ F.hp₀).trans_lt C.eps_lt_a))
  have hzq1 : C.v (C.z F.q₁) = C.a := by
    have heq : C.z F.q₁ = (C.z F.q₁ - C.z F.p₀) + C.z F.p₀ := by ring
    rw [heq]; exact (C.val_add_eq_left (F.hr1.symm ▸ hzp0_lt)).trans F.hr1
  have hzq2 : C.v (C.z F.q₂) = C.a := by
    have heq : C.m F.q₂ * C.z F.q₂ = (C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) - C.m F.q₁ * C.z F.q₁ := by ring
    have hv : C.v (C.m F.q₂ * C.z F.q₂) = C.a := by
      rw [heq, show (C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) - C.m F.q₁ * C.z F.q₁ =
        -(C.m F.q₁ * C.z F.q₁) + (C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) by ring]
      have hL : C.v (-(C.m F.q₁ * C.z F.q₁)) = C.a := by rw [C.v.map_neg, map_mul, C.val_m, one_mul, hzq1]
      exact (C.val_add_eq_left (hL.symm ▸ h12_lt)).trans hL
    rwa [map_mul, C.val_m, one_mul] at hv
  have hr2_a : C.v (C.z F.q₂ - C.z F.p₀) = C.a := (C.val_sub_eq_left (hzq2.symm ▸ hzp0_lt)).trans hzq2
  have hrho : C.v (C.z F.q₁ - C.z F.q₂) = C.a := by
    have heq : C.m F.q₂ * (C.z F.q₁ - C.z F.q₂) =
        Germ.const ((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ) * C.z F.q₁ -
        (C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) := by
      have hsum : Germ.const ((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ) = C.m F.q₁ + C.m F.q₂ := by
        push_cast; rfl
      rw [hsum]; ring
    have hL : C.v (Germ.const ((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ) * C.z F.q₁) = C.a := by
      rw [map_mul, C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne', one_mul, hzq1]
    have hv : C.v (C.m F.q₂ * (C.z F.q₁ - C.z F.q₂)) = C.a := by
      rw [heq]; exact (C.val_sub_eq_left (hL.symm ▸ h12_lt)).trans hL
    rwa [map_mul, C.val_m, one_mul] at hv
  have hfz12 : C.v (C.fz F.q₁ F.q₂) = C.a := by
    have heq : C.fz F.q₁ F.q₂ = C.z F.q₁ - ∑ p ∈ C.U, C.fz F.q₁ p := by linear_combination F.fz_q1_eq
    rw [heq]; exact (C.val_sub_eq_left (hzq1.symm ▸ hU1_lt)).trans hzq1
  have hu12_le : C.v (C.u F.q₁ F.q₂) ≤ 1 := C.val_u_le_one_of_fz_le_a F.hq12 hrho hfz12.le
  -- Now v(w_{q₁}) ≤ a⁻¹ < b and v(w_{q₂}) ≤ a⁻¹ < b!
  have hwq1_lt : C.v (C.w F.q₁) < C.b := by
    rw [← F.fw_q1_eq]
    refine ((C.V.valuation.map_add _ _).trans (max_le ?_ ?_)).trans_lt C.inv_a_lt_b
    · exact C.val_fw_le_inv_a_of_u_le_one F.hq12 hrho hu12_le
    · exact C.val_sum_le C.U _ C.a⁻¹ fun p hp =>
        (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p hp) (hno1 p hp) (F.r1_eq hp)).le
  have hwq2_lt : C.v (C.w F.q₂) < C.b := by
    rw [← F.fw_q2_eq]
    refine ((C.V.valuation.map_add _ _).trans (max_le ?_ ?_)).trans_lt C.inv_a_lt_b
    · rw [F.val_fw_q1_q2_eq]; exact C.val_fw_le_inv_a_of_u_le_one F.hq12 hrho hu12_le
    · exact C.val_sum_le C.U _ C.a⁻¹ fun p hp =>
        (C.val_clean_fw_lt_of_eq_a (F.q2_ne_p hp) (hno2 p hp) (by rw [F.r2_eq hp, hr2_a])).le
  -- Contradicts hatt!
  obtain ⟨i₀, hi₀z, hi₀w⟩ := C.hatt
  by_cases hi1 : i₀ = F.q₁
  · subst hi1; exact hwq1_lt.ne hi₀w
  · by_cases hi2 : i₀ = F.q₂
    · subst hi2; exact hwq2_lt.ne hi₀w
    · exact (hzp_lt i₀ ((F.memU_iff i₀).mpr ⟨hi1, hi2⟩)).ne hi₀z

/-- Case 2 (`|U| = 4`, `1 < r₂ a² b³`): exactly one of `{q₁, q₂}` (called `qA`) is `w`-close to `pstar ∈ U`,
and the other (`qB`) is not `w`-close to any `p ∈ U`. -/
lemma case_2 (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    {qA qB pstar : Fin 6}
    (hpair : (qA = F.q₁ ∧ qB = F.q₂) ∨ (qA = F.q₂ ∧ qB = F.q₁))
    (hpstarU : pstar ∈ C.U)
    (hcloseA : C.v (C.w qA - C.w pstar) < C.b)
    (hnoB : ∀ p ∈ C.U, C.v (C.w qB - C.w p) = C.b) : False := by
  have hqAB : qA ≠ qB := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact F.hq12; exact F.hq12.symm
  have hqA_notU : qA ∉ C.U := by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact F.q1_notU; exact F.q2_notU
  have hqB_notU : qB ∉ C.U := by rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact F.q2_notU; exact F.q1_notU
  have hqAp : ∀ p ∈ C.U, qA ≠ p := fun p hp h => hqA_notU (h ▸ hp)
  have hqBp : ∀ p ∈ C.U, qB ≠ p := fun p hp h => hqB_notU (h ▸ hp)
  have hsum_AB : ∀ (f : Fin 6 → K),
      ∑ i : Fin 6, f i = f qA + f qB + ∑ p ∈ C.U, f p := by
    intro f; rw [F.sum_univ]; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; rw [add_comm (f F.q₁)]
  have hr_big : ∀ q ∈ ({qA, qB} : Finset (Fin 6)), 1 < C.v (C.z q - C.z F.p₀) * C.a ^ 2 * C.b ^ 3 := by
    intro q hq
    have hq' : q = F.q₁ ∨ q = F.q₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    rcases hq' with rfl | rfl
    · rw [F.hr1, show C.a * C.a ^ 2 * C.b ^ 3 = (C.a * C.b) ^ 3 by rw [mul_pow, ← pow_succ']]
      exact one_lt_pow₀ C.hab (by norm_num)
    · exact hr2_big
  have hrA_big : 1 < C.v (C.z qA - C.z F.p₀) * C.a ^ 2 * C.b ^ 3 := hr_big qA (by simp)
  have hrB_big : 1 < C.v (C.z qB - C.z F.p₀) * C.a ^ 2 * C.b ^ 3 := hr_big qB (by simp)
  have hwAB : C.v (C.w qB - C.w qA) = C.b := by
    have heq : C.w qB - C.w qA = (C.w qB - C.w pstar) - (C.w qA - C.w pstar) := by ring
    rw [heq]; exact (C.val_sub_eq_left ((hnoB pstar hpstarU).symm ▸ hcloseA)).trans (hnoB pstar hpstarU)
  -- Step 1: ρ := v(z qB - z qA) must satisfy 1 < ρ * a² * b³ (else qA dominates qB's w-eq!)
  have hrho_big : 1 < C.v (C.z qB - C.z qA) * C.a ^ 2 * C.b ^ 3 := by
    by_contra hle; push Not at hle
    set ρ := C.v (C.z qB - C.z qA)
    have hρ_pos : 0 < ρ := C.val_z_sub_pos hqAB.symm
    have hρ_lt_rB : ρ < C.v (C.z qB - C.z F.p₀) := by
      have hpos : 0 < C.a ^ 2 * C.b ^ 3 := mul_pos (pow_pos C.ha 2) (pow_pos C.hb 3)
      exact (C.vg_mul_lt_mul_right_iff hpos).mp (by simpa only [mul_assoc] using hle.trans_lt hrB_big)
    -- v(fw qB qA) > b!
    have hfw_gt_b : C.b < C.v (C.fw qB qA) := by
      rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsq := C.val_fw_sq hqAB.symm; rw [hwAB] at hsq
      have hpos : 0 < ρ ^ 3 * C.b := mul_pos (pow_pos hρ_pos 3) C.hb
      rw [← C.vg_mul_lt_mul_right_iff hpos, hsq]
      have hle3 : (ρ * C.a ^ 2 * C.b ^ 3) ^ 3 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le hle 3
      have hrew : C.b ^ 2 * (ρ ^ 3 * C.b) * (C.a * C.b) ^ 6 = (ρ * C.a ^ 2 * C.b ^ 3) ^ 3 := by
        simp only [mul_pow, ← pow_mul]
        have hb9 : C.b ^ 2 * C.b * C.b ^ 6 = C.b ^ 9 := by rw [← pow_succ, ← pow_add]
        rw [← hb9]; simp only [mul_assoc, mul_left_comm, mul_comm]
      have h6 : 1 < (C.a * C.b) ^ 6 := one_lt_pow₀ C.hab (by norm_num)
      exact (C.vg_mul_lt_mul_right_iff (zero_lt_one.trans h6)).mp (by rw [hrew, one_mul]; exact hle3.trans_lt h6)
    -- Every p ∈ U has v(fw qB p) < v(fw qB qA) (since ρ < r_B and both have w-diff = b)!
    have hfw_p_lt : ∀ p ∈ C.U, C.v (C.fw qB p) < C.v (C.fw qB qA) := by
      intro p hp
      rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsqp := C.val_fw_sq (hqBp p hp); rw [C.val_z_diff_U hp F.hp₀ hqB_notU, hnoB p hp] at hsqp
      have hsqA := C.val_fw_sq hqAB.symm; rw [hwAB] at hsqA
      have hposp : 0 < C.v (C.z qB - C.z F.p₀) ^ 3 * C.b :=
        mul_pos (pow_pos (C.val_z_sub_pos (hqBp F.p₀ F.hp₀)) 3) C.hb
      have hposA : 0 < ρ ^ 3 * C.b := mul_pos (pow_pos hρ_pos 3) C.hb
      have hlt : ρ ^ 3 * C.b < C.v (C.z qB - C.z F.p₀) ^ 3 * C.b :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hρ_lt_rB zero_le (by norm_num)) C.hb
      rw [eq_inv_of_mul_eq_one_left hsqp, eq_inv_of_mul_eq_one_left hsqA]
      exact (inv_lt_inv₀ hposp hposA).mpr hlt
    have hfw_eq : C.w qB = C.fw qB qA + ∑ p ∈ C.U, C.fw qB p := by
      have h1 : ∑ j, C.fw qB j = C.w qB := C.hrw qB; rw [hsum_AB, C.fw_self, add_zero] at h1; exact h1.symm
    have hv := C.val_add_eq_left (C.val_sum_lt C.U _ _ (C.hb.trans hfw_gt_b) hfw_p_lt)
    rw [← hfw_eq] at hv
    exact (hfw_gt_b.trans_le (hv.symm ▸ C.gw qB)).false
  -- Step 2: In qB's z-eq, ALL terms (qA and p ∈ U) have val < a => v(z qB) < a!
  have hzqB_lt : C.v (C.z qB) < C.a := by
    have h1 : ∑ j, C.fz qB j = C.z qB := C.hrz qB; rw [hsum_AB, C.fz_self, add_zero] at h1
    rw [← h1]
    refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
    · exact C.val_clean_fz_lt hqAB.symm hwAB hrho_big
    · exact C.val_sum_lt C.U _ C.a C.ha fun p hp =>
        C.val_clean_fz_lt (hqBp p hp) (hnoB p hp) (by rw [C.val_z_diff_U hp F.hp₀ hqB_notU]; exact hrB_big)
  -- Step 3: Show v(z p₀) = a, r_B = a, v(z qA) = a, r_A = a, ρ = a!
  have hzp0 : C.v (C.z F.p₀) = C.a := by
    by_contra hne
    have hlt : C.v (C.z F.p₀) < C.a := lt_of_le_of_ne (C.gz F.p₀) hne
    have hrB_lt : C.v (C.z qB - C.z F.p₀) < C.a :=
      (C.V.valuation.map_sub _ _).trans_lt (max_lt hzqB_lt hlt)
    have hrA_a : C.v (C.z qA - C.z F.p₀) = C.a := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact F.hr1
      · exact absurd F.hr1 hrB_lt.ne
    have hzqA_a : C.v (C.z qA) = C.a := by
      have heq : C.z qA = (C.z qA - C.z F.p₀) + C.z F.p₀ := by ring
      rw [heq]; exact (C.val_add_eq_left (hrA_a.symm ▸ hlt)).trans hrA_a
    have h1 : ∑ i, C.m i * C.z i = 0 := C.hcz; rw [hsum_AB] at h1
    have hU_lt : C.v (∑ p ∈ C.U, C.m p * C.z p) < C.a := by
      apply C.val_sum_lt C.U _ C.a C.ha
      intro p hp; rw [map_mul, C.val_m, one_mul]
      have heq : C.z p = C.z F.p₀ + (C.z p - C.z F.p₀) := by ring
      rw [heq]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt hlt ((C.hcl p hp F.p₀ F.hp₀).trans_lt C.eps_lt_a))
    have hqA_eq : C.m qA * C.z qA = -(C.m qB * C.z qB) - ∑ p ∈ C.U, C.m p * C.z p := by
      linear_combination h1
    have hL : C.v (C.m qA * C.z qA) = C.a := by rw [map_mul, C.val_m, one_mul, hzqA_a]
    have hR : C.v (-(C.m qB * C.z qB) - ∑ p ∈ C.U, C.m p * C.z p) < C.a := by
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ hU_lt)
      rw [C.v.map_neg, map_mul, C.val_m, one_mul]; exact hzqB_lt
    rw [hqA_eq] at hL; exact hR.ne hL
  have hrB_a : C.v (C.z qB - C.z F.p₀) = C.a := by
    rw [show C.z qB - C.z F.p₀ = -(C.z F.p₀) + C.z qB by ring]
    exact (C.val_add_eq_left (by rw [C.v.map_neg, hzp0]; exact hzqB_lt)).trans (by rw [C.v.map_neg, hzp0])
  -- COM gives m_A z_qA + M_U z_p₀ = o(a), hence v(z qA) = a, r_A = a, ρ = a!
  have hMU_pos : 0 < 5 + C.μ - mass C.μ qA - mass C.μ qB := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact F.MU_pos
    · simpa [sub_sub, add_comm] using F.MU_pos
  have hMU_eq : ∑ p ∈ C.U, C.m p = Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) := by
    rw [F.sum_m_U]; congr 1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; (push_cast; ring)]
  have hcom_A : C.m qA * C.z qA + Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * C.z F.p₀ =
      -(C.m qB * C.z qB) - ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) := by
    have h1 : ∑ i, C.m i * C.z i = 0 := C.hcz; rw [hsum_AB] at h1
    have h2 : ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) =
        (∑ p ∈ C.U, C.m p * C.z p) - (∑ p ∈ C.U, C.m p) * C.z F.p₀ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hMU_eq] at h2
    linear_combination h1 + h2
  have hcom_A_lt : C.v (C.m qA * C.z qA + Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * C.z F.p₀) < C.a := by
    rw [hcom_A]
    refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ F.U_zerr_lt)
    rw [C.v.map_neg, map_mul, C.val_m, one_mul]; exact hzqB_lt
  have hzqA_a : C.v (C.z qA) = C.a := by
    have heq : C.m qA * C.z qA = -(Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * C.z F.p₀) +
        (C.m qA * C.z qA + Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * C.z F.p₀) := by ring
    have hL : C.v (-(Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * C.z F.p₀)) = C.a := by
      rw [C.v.map_neg, map_mul, C.val_constR hMU_pos.ne', one_mul, hzp0]
    have hv : C.v (C.m qA * C.z qA) = C.a := by rw [heq]; exact (C.val_add_eq_left (hL.symm ▸ hcom_A_lt)).trans hL
    rwa [map_mul, C.val_m, one_mul] at hv
  have hrel_z : Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * (C.z qA - C.z F.p₀) -
      Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) * C.z qA =
      -(C.m qA * C.z qA + Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * C.z F.p₀) := by
    have hsum : Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) + C.m qA =
        Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) := by
      have : ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) + (mass C.μ qA : ℂ) =
          ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) := by push_cast; ring
      change Germ.const (((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) + (mass C.μ qA : ℂ)) = _
      rw [this]
    linear_combination C.z qA * hsum
  have hMden_pos : 0 < 5 + C.μ - mass C.μ qB := by
    rcases C.mass_eq_one_or qB with h | ⟨_, h⟩ <;> linarith [C.hμ]
  have hrA_a : C.v (C.z qA - C.z F.p₀) = C.a := by
    have heq : Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * (C.z qA - C.z F.p₀) =
        Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) * C.z qA -
        (C.m qA * C.z qA + Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * C.z F.p₀) := by
      linear_combination hrel_z
    have hL : C.v (Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) * C.z qA) = C.a := by
      rw [map_mul, C.val_constR hMden_pos.ne', one_mul, hzqA_a]
    have hv : C.v (Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * (C.z qA - C.z F.p₀)) = C.a := by
      rw [heq]; exact (C.val_sub_eq_left (hL.symm ▸ hcom_A_lt)).trans hL
    rwa [map_mul, C.val_constR hMU_pos.ne', one_mul] at hv
  have hrho_a : C.v (C.z qA - C.z qB) = C.a := (C.val_sub_eq_left (hzqA_a.symm ▸ hzqB_lt)).trans hzqA_a
  have hrho_a' : C.v (C.z qB - C.z qA) = C.a := by
    rw [show C.z qB - C.z qA = -(C.z qA - C.z qB) by ring, C.v.map_neg]; exact hrho_a
  -- Step 4: qB drops out of virial (v(w qB) < a⁻¹ => v(m_B (z qB - z p₀) w qB) < 1)!
  have hwqB_lt : C.v (C.w qB) < C.a⁻¹ := by
    have h1 : ∑ j, C.fw qB j = C.w qB := C.hrw qB; rw [hsum_AB, C.fw_self, add_zero] at h1
    rw [← h1]
    refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
    · exact C.val_clean_fw_lt_of_eq_a hqAB.symm hwAB hrho_a'
    · exact C.val_sum_lt C.U _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
        C.val_clean_fw_lt_of_eq_a (hqBp p hp) (hnoB p hp) (by rw [C.val_z_diff_U hp F.hp₀ hqB_notU, hrB_a])
  -- Step 5: qA + pstar alone determine cube & virial -> single_body_contradiction!
  have hcleanA : ∀ p ∈ C.U.erase pstar, C.v (C.w qA - C.w p) = C.b := by
    intro p hp
    have hpU := Finset.mem_of_mem_erase hp
    refine le_antisymm (C.val_w_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    exact Finset.ne_of_mem_erase hp (C.unique_w_close hpU hpstarU hlt hcloseA)
  have hwAB' : C.v (C.w qA - C.w qB) = C.b := by
    rw [show C.w qA - C.w qB = -(C.w qB - C.w qA) by ring, C.v.map_neg]; exact hwAB
  have hfzA_eq : C.fz qA pstar - C.z qA = -(C.fz qA qB + ∑ p ∈ C.U.erase pstar, C.fz qA p) := by
    have h1 : ∑ j, C.fz qA j = C.z qA := C.hrz qA; rw [hsum_AB, C.fz_self, zero_add, ← Finset.add_sum_erase C.U (C.fz qA) hpstarU] at h1
    linear_combination h1
  have hfzA_rem_lt : C.v (C.fz qA qB + ∑ p ∈ C.U.erase pstar, C.fz qA p) < C.a := by
    refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
    · exact C.val_clean_fz_lt_of_eq_a hqAB hwAB' hrho_a
    · exact C.val_sum_lt _ _ C.a C.ha fun p hp =>
        C.val_clean_fz_lt_of_eq_a (hqAp p (Finset.mem_of_mem_erase hp)) (hcleanA p hp)
          (by rw [C.val_z_diff_U (Finset.mem_of_mem_erase hp) F.hp₀ hqA_notU, hrA_a])
  have hfzA_a : C.v (C.fz qA pstar) = C.a := by
    have heq : C.fz qA pstar = C.z qA - (C.fz qA qB + ∑ p ∈ C.U.erase pstar, C.fz qA p) := by
      linear_combination hfzA_eq
    rw [heq]; exact (C.val_sub_eq_left (hzqA_a.symm ▸ hfzA_rem_lt)).trans hzqA_a
  have hrApstar : C.v (C.z qA - C.z pstar) = C.a := by
    rw [C.val_z_diff_U hpstarU F.hp₀ hqA_notU, hrA_a]
  have hu_le : C.v (C.u qA pstar) ≤ 1 := C.val_u_le_one_of_fz_le_a (hqAp pstar hpstarU) hrApstar hfzA_a.le
  have hcube_lt : C.v (C.m pstar * C.u qA pstar ^ 3 * Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) -
      Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ)) < 1 := by
    have hmul_eq : (C.m pstar * C.u qA pstar ^ 3 * Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) -
        Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ)) * (C.z qA - C.z pstar) =
        Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) * (C.fz qA pstar - C.z qA) +
        Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * (C.z pstar - C.z F.p₀) -
        (Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ) * (C.z qA - C.z F.p₀) -
          Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) * C.z qA) := by
      dsimp only [fz]; ring
    have hv_prod : C.v ((C.m pstar * C.u qA pstar ^ 3 * Germ.const ((5 + C.μ - mass C.μ qB : ℝ) : ℂ) -
        Germ.const ((5 + C.μ - mass C.μ qA - mass C.μ qB : ℝ) : ℂ)) * (C.z qA - C.z pstar)) < C.a := by
      rw [hmul_eq]
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, C.val_constR hMden_pos.ne', one_mul, hfzA_eq, C.v.map_neg]; exact hfzA_rem_lt
        · rw [map_mul, C.val_constR hMU_pos.ne', one_mul]
          exact (C.hcl pstar hpstarU F.p₀ F.hp₀).trans_lt C.eps_lt_a
      · rw [hrel_z, C.v.map_neg]; exact hcom_A_lt
    rw [map_mul, hrApstar] at hv_prod
    exact (C.vg_mul_lt_mul_right_iff C.ha).mp (by rwa [one_mul])
  have hc_lt : C.v (C.m qA * C.m pstar * C.u qA pstar - Germ.const (C.c : ℂ)) < 1 := by
    have hwA_split : C.w qA = C.fw qA pstar + (C.fw qA qB + ∑ p ∈ C.U.erase pstar, C.fw qA p) := by
      have h1 : ∑ j, C.fw qA j = C.w qA := C.hrw qA; rw [hsum_AB, C.fw_self, zero_add, ← Finset.add_sum_erase C.U (C.fw qA) hpstarU] at h1
      linear_combination -h1
    have hqA_term : C.m qA * (C.z qA - C.z F.p₀) * C.w qA =
        C.m qA * C.m pstar * C.u qA pstar +
        C.m qA * (C.z pstar - C.z F.p₀) * C.fw qA pstar +
        C.m qA * (C.z qA - C.z F.p₀) * (C.fw qA qB + ∑ p ∈ C.U.erase pstar, C.fw qA p) := by
      rw [hwA_split]
      have hd := C.hdist qA pstar (hqAp pstar hpstarU)
      dsimp only [fw]; linear_combination C.m qA * C.m pstar * C.u qA pstar * hd
    have hvir : C.m qA * (C.z qA - C.z F.p₀) * C.w qA + C.m qB * (C.z qB - C.z F.p₀) * C.w qB -
        Germ.const (C.c : ℂ) = -(∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) := by
      have h1 := C.virial_shifted F.p₀; rw [hsum_AB] at h1; linear_combination h1
    have heq : C.m qA * C.m pstar * C.u qA pstar - Germ.const (C.c : ℂ) =
        -(∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) -
        C.m qB * (C.z qB - C.z F.p₀) * C.w qB -
        C.m qA * (C.z pstar - C.z F.p₀) * C.fw qA pstar -
        C.m qA * (C.z qA - C.z F.p₀) * (C.fw qA qB + ∑ p ∈ C.U.erase pstar, C.fw qA p) := by
      linear_combination hvir - hqA_term
    rw [heq]
    refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · rw [C.v.map_neg]; exact C.virial_U_lt F.hp₀
        · rw [map_mul, map_mul, C.val_m, one_mul, hrB_a]
          calc C.a * C.v (C.w qB) < C.a * C.a⁻¹ := mul_lt_mul_of_pos_left hwqB_lt C.ha
            _ = 1 := mul_inv_cancel₀ C.a_ne
      · rw [map_mul, map_mul, C.val_m, one_mul]
        have hfw := C.val_fw_le_inv_a_of_u_le_one (hqAp pstar hpstarU) hrApstar hu_le
        calc C.v (C.z pstar - C.z F.p₀) * C.v (C.fw qA pstar)
            ≤ (C.D ^ 2 * C.b)⁻¹ * C.b := mul_le_mul' (C.hcl pstar hpstarU F.p₀ F.hp₀) (hfw.trans C.inv_a_lt_b.le)
          _ < 1 := C.eps_mul_b_lt_one
    · rw [map_mul, map_mul, C.val_m, one_mul, hrA_a]
      have hrem_lt : C.v (C.fw qA qB + ∑ p ∈ C.U.erase pstar, C.fw qA p) < C.a⁻¹ := by
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · exact C.val_clean_fw_lt_of_eq_a hqAB hwAB' hrho_a
        · exact C.val_sum_lt _ _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
            C.val_clean_fw_lt_of_eq_a (hqAp p (Finset.mem_of_mem_erase hp)) (hcleanA p hp)
              (by rw [C.val_z_diff_U (Finset.mem_of_mem_erase hp) F.hp₀ hqA_notU, hrA_a])
      calc C.a * C.v (C.fw qA qB + ∑ p ∈ C.U.erase pstar, C.fw qA p)
          < C.a * C.a⁻¹ := mul_lt_mul_of_pos_left hrem_lt C.ha
        _ = 1 := mul_inv_cancel₀ C.a_ne
  have hden : 5 ≤ 5 + C.μ - mass C.μ qB := by
    rcases C.mass_eq_one_or qB with h | ⟨_, h⟩ <;> linarith [C.hμ]
  have hMden_big : mass C.μ qA = C.μ ∨ mass C.μ pstar = C.μ → 4 + C.μ ≤ 5 + C.μ - mass C.μ qB := by
    intro h
    have hqB1 : mass C.μ qB = 1 := by
      rcases C.mass_eq_one_or qB with h1 | ⟨rfl, _⟩
      · exact h1
      · rcases h with hA | hP
        · rcases C.mass_eq_one_or qA with h1 | ⟨h5, _⟩
          · linarith [C.hμ]
          · exact absurd h5 hqAB
        · rcases C.mass_eq_one_or pstar with h1 | ⟨h5, _⟩
          · linarith [C.hμ]
          · exact absurd h5.symm (hqBp pstar hpstarU)
    linarith
  exact C.single_body_contradiction (hqAp pstar hpstarU) (by linarith [C.mass_pos qB]) hden hMden_big
    hu_le hcube_lt hc_lt

/-- Case 3A (`|U| = 4`, `1 < r₂ a² b³`): `q₁` is `w`-close to `p₁* ∈ U`, `q₂` is `w`-close to `p₂* ∈ U`,
with `p₁* ≠ p₂*`. -/
lemma case_3A (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    {p₁ p₂ : Fin 6} (hp1U : p₁ ∈ C.U) (hp2U : p₂ ∈ C.U) (hp12 : p₁ ≠ p₂)
    (hcl1 : C.v (C.w F.q₁ - C.w p₁) < C.b) (hcl2 : C.v (C.w F.q₂ - C.w p₂) < C.b) : False := by
  have hw12 : C.v (C.w F.q₁ - C.w F.q₂) = C.b := by
    have heq : C.w F.q₁ - C.w F.q₂ = (C.w p₁ - C.w p₂) + ((C.w F.q₁ - C.w p₁) - (C.w F.q₂ - C.w p₂)) := by ring
    rw [heq]
    have hlt : C.v ((C.w F.q₁ - C.w p₁) - (C.w F.q₂ - C.w p₂)) < C.b :=
      (C.V.valuation.map_sub _ _).trans_lt (max_lt hcl1 hcl2)
    exact (C.val_add_eq_left ((C.hsep p₁ hp1U p₂ hp2U hp12).symm ▸ hlt)).trans (C.hsep p₁ hp1U p₂ hp2U hp12)
  have hw21 : C.v (C.w F.q₂ - C.w F.q₁) = C.b := by
    rw [show C.w F.q₂ - C.w F.q₁ = -(C.w F.q₁ - C.w F.q₂) by ring, C.v.map_neg]; exact hw12
  have hclean1 : ∀ p ∈ C.U.erase p₁, C.v (C.w F.q₁ - C.w p) = C.b := by
    intro p hp; refine le_antisymm (C.val_w_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    exact Finset.ne_of_mem_erase hp (C.unique_w_close (Finset.mem_of_mem_erase hp) hp1U hlt hcl1)
  have hclean2 : ∀ p ∈ C.U.erase p₂, C.v (C.w F.q₂ - C.w p) = C.b := by
    intro p hp; refine le_antisymm (C.val_w_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    exact Finset.ne_of_mem_erase hp (C.unique_w_close (Finset.mem_of_mem_erase hp) hp2U hlt hcl2)
  set ρ := C.v (C.z F.q₁ - C.z F.q₂)
  have hρ_pos : 0 < ρ := C.val_z_sub_pos F.hq12
  -- Step 1: Rule out ρ * a² * b³ ≤ 1!
  have hrho_big : 1 < ρ * C.a ^ 2 * C.b ^ 3 := by
    by_contra hle; push Not at hle
    have hρ_lt_a : ρ < C.a := by
      have hpos : 0 < C.a ^ 2 * C.b ^ 3 := mul_pos (pow_pos C.ha 2) (pow_pos C.hb 3)
      have h3 : 1 < (C.a * C.b) ^ 3 := one_lt_pow₀ C.hab (by norm_num)
      have heq : C.a * (C.a ^ 2 * C.b ^ 3) = (C.a * C.b) ^ 3 := by rw [mul_pow, ← mul_assoc, ← pow_succ']
      exact (C.vg_mul_lt_mul_right_iff hpos).mp (by rw [heq]; exact (by simpa [mul_assoc] using hle : ρ * (C.a ^ 2 * C.b ^ 3) ≤ 1).trans_lt h3)
    -- v(fw q₁ q₂) > b!
    have hfw12_gt_b : C.b < C.v (C.fw F.q₁ F.q₂) := by
      rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsq := C.val_fw_sq F.hq12; rw [hw12] at hsq
      have hpos : 0 < ρ ^ 3 * C.b := mul_pos (pow_pos hρ_pos 3) C.hb
      rw [← C.vg_mul_lt_mul_right_iff hpos, hsq]
      have hle3 : (ρ * C.a ^ 2 * C.b ^ 3) ^ 3 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le hle 3
      have hrew : C.b ^ 2 * (ρ ^ 3 * C.b) * (C.a * C.b) ^ 6 = (ρ * C.a ^ 2 * C.b ^ 3) ^ 3 := by
        simp only [mul_pow, ← pow_mul]
        have hb9 : C.b ^ 2 * C.b * C.b ^ 6 = C.b ^ 9 := by rw [← pow_succ, ← pow_add]
        rw [← hb9]; simp only [mul_assoc, mul_left_comm, mul_comm]
      have h6 : 1 < (C.a * C.b) ^ 6 := one_lt_pow₀ C.hab (by norm_num)
      exact (C.vg_mul_lt_mul_right_iff (zero_lt_one.trans h6)).mp (by rw [hrew, one_mul]; exact hle3.trans_lt h6)
    -- In q₁'s w-eq, clean p ∈ U.erase p₁ have val < a⁻¹ < b < v(fw q₁ q₂), so v(fw q₁ p₁) = v(fw q₁ q₂)!
    have hfw1_eq : C.v (C.fw F.q₁ p₁) = C.v (C.fw F.q₁ F.q₂) := by
      have hsplit : C.fw F.q₁ p₁ + C.fw F.q₁ F.q₂ = C.w F.q₁ - ∑ p ∈ C.U.erase p₁, C.fw F.q₁ p := by
        have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U (C.fw F.q₁) hp1U] at h1
        linear_combination h1
      have hrem_lt : C.v (C.w F.q₁ - ∑ p ∈ C.U.erase p₁, C.fw F.q₁ p) < C.v (C.fw F.q₁ F.q₂) := by
        refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ((C.gw F.q₁).trans_lt hfw12_gt_b) ?_)
        refine (C.val_sum_lt _ _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
          C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
            (F.r1_eq (Finset.mem_of_mem_erase hp))).trans (C.inv_a_lt_b.trans hfw12_gt_b)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := C.val_add_eq_left hlt; rw [add_comm, hsplit] at h1; exact hrem_lt.ne h1
      · have h1 := C.val_add_eq_left hgt; rw [hsplit] at h1; exact (hrem_lt.trans hgt).ne h1
    -- From v(fw q₁ p₁) = v(fw q₁ q₂): v(fz q₁ p₁) > v(fz q₁ q₂) ≥ a!
    have hfz1_gt_12 : C.v (C.fz F.q₁ F.q₂) < C.v (C.fz F.q₁ p₁) := by
      rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hrel1 := C.val_fz_fw_rel (F.q1_ne_p hp1U); rw [F.r1_eq hp1U] at hrel1
      have hrel2 := C.val_fz_fw_rel F.hq12
      rw [← hrel1, ← hrel2, hfw1_eq]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hρ_lt_a zero_le (by norm_num))
        (pow_pos (C.hb.trans hfw12_gt_b) 6)
    have hfz12_ge_a : C.a ≤ C.v (C.fz F.q₁ F.q₂) := by
      rw [← C.pow_le_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsq := C.val_fz_sq F.hq12; rw [hw12] at hsq
      have hpos : 0 < ρ * C.b ^ 3 := mul_pos hρ_pos (pow_pos C.hb 3)
      rw [← C.vg_mul_le_mul_right_iff hpos, hsq]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hle
    have hfz1_gt_a : C.a < C.v (C.fz F.q₁ p₁) := hfz12_ge_a.trans_lt hfz1_gt_12
    -- Then p₁ strictly dominates q₁'s z-eq!
    have hsplit : C.z F.q₁ = C.fz F.q₁ p₁ + (C.fz F.q₁ F.q₂ + ∑ p ∈ C.U.erase p₁, C.fz F.q₁ p) := by
      have h1 := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U (C.fz F.q₁) hp1U] at h1
      linear_combination -h1
    have hrest_lt : C.v (C.fz F.q₁ F.q₂ + ∑ p ∈ C.U.erase p₁, C.fz F.q₁ p) < C.v (C.fz F.q₁ p₁) := by
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt hfz1_gt_12 ?_)
      exact (C.val_sum_lt _ _ C.a C.ha fun p hp =>
        C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
          (F.r1_eq (Finset.mem_of_mem_erase hp))).trans hfz1_gt_a
    have hv := C.val_add_eq_left hrest_lt; rw [← hsplit] at hv
    exact (hfz1_gt_a.trans_le (hv.symm ▸ C.gz F.q₁)).false
  -- Step 2: Rule out r₂ < a!
  have hr2_a : C.v (C.z F.q₂ - C.z F.p₀) = C.a := by
    by_contra hne
    have hr2_lt : C.v (C.z F.q₂ - C.z F.p₀) < C.a := lt_of_le_of_ne F.hr2 hne
    obtain ⟨_, hzq2, hrho_a, _⟩ := F.r2_lt_a_vals hr2_lt
    -- In q₂'s z-eq: q₁ and clean p ∈ U.erase p₂ give < a, while v(z q₂) = a => v(fz q₂ p₂) = a!
    have hfz2_a : C.v (C.fz F.q₂ p₂) = C.a := by
      have hsplit : C.fz F.q₂ p₂ = C.z F.q₂ - (C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₂, C.fz F.q₂ p) := by
        have h1 := F.fz_q2_eq; rw [← Finset.add_sum_erase C.U (C.fz F.q₂) hp2U] at h1
        linear_combination h1
      have hrem_lt : C.v (C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₂, C.fz F.q₂ p) < C.a := by
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [F.val_fz_q1_q2_eq]; exact C.val_clean_fz_lt_of_eq_a F.hq12 hw12 hrho_a
        · exact C.val_sum_lt _ _ C.a C.ha fun p hp =>
            C.val_clean_fz_lt (F.q2_ne_p (Finset.mem_of_mem_erase hp)) (hclean2 p hp)
              (by rw [F.r2_eq (Finset.mem_of_mem_erase hp)]; exact hr2_big)
      rw [hsplit]; exact (C.val_sub_eq_left (hzq2.symm ▸ hrem_lt)).trans hzq2
    -- Then v(fw q₂ p₂)⁶ = a² / r₂⁸ strictly beats q₁ and all clean p ∈ U.erase p₂ in q₂'s w-eq!
    set r₂ := C.v (C.z F.q₂ - C.z F.p₀)
    have hr2_pos : 0 < r₂ := C.val_z_sub_pos (F.q2_ne_p F.hp₀)
    have hrel2 := C.val_fz_fw_rel (F.q2_ne_p hp2U); rw [F.r2_eq hp2U, hfz2_a] at hrel2
    have hfw2_gt_inva : C.a⁻¹ < C.v (C.fw F.q₂ p₂) := by
      rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num), ← C.vg_mul_lt_mul_right_iff (pow_pos hr2_pos 8), hrel2]
      have h1 : (C.a⁻¹) ^ 6 * r₂ ^ 8 < (C.a⁻¹) ^ 6 * C.a ^ 8 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr2_lt zero_le (by norm_num)) (pow_pos (inv_pos.mpr C.ha) 6)
      have heq : (C.a⁻¹) ^ 6 * C.a ^ 8 = C.a ^ 2 := by
        rw [inv_pow, show C.a ^ 8 = C.a ^ 6 * C.a ^ 2 by rw [← pow_add], ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 6 C.a_ne), one_mul]
      rwa [heq] at h1
    have hfw2_gt_clean : ∀ p ∈ C.U.erase p₂, C.v (C.fw F.q₂ p) < C.v (C.fw F.q₂ p₂) := by
      intro p hp
      rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
      have hsqp := congrArg (· ^ 3) (C.val_fw_sq (F.q2_ne_p (Finset.mem_of_mem_erase hp)))
      simp only [mul_pow, ← pow_mul, one_pow] at hsqp
      rw [F.r2_eq (Finset.mem_of_mem_erase hp), hclean2 p hp] at hsqp
      have hpos : 0 < r₂ ^ 9 * C.b ^ 3 := mul_pos (pow_pos hr2_pos 9) (pow_pos C.hb 3)
      rw [← C.vg_mul_lt_mul_right_iff hpos, hsqp]
      have hrew : C.v (C.fw F.q₂ p₂) ^ 6 * (r₂ ^ 9 * C.b ^ 3) =
          (C.v (C.fw F.q₂ p₂) ^ 6 * r₂ ^ 8) * (r₂ * C.b ^ 3) := by
        rw [pow_succ r₂ 8, ← mul_assoc, ← mul_assoc _ (r₂ ^ 8) r₂, mul_assoc]
      rw [hrew, hrel2]; simpa only [mul_assoc, mul_left_comm, mul_comm] using hr2_big
    have hwq2_eq : C.v (C.w F.q₂) = C.v (C.fw F.q₂ p₂) := by
      have hsplit : C.w F.q₂ = C.fw F.q₂ p₂ + (C.fw F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₂, C.fw F.q₂ p) := by
        have h1 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U (C.fw F.q₂) hp2U] at h1
        linear_combination -h1
      have hrem_lt : C.v (C.fw F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₂, C.fw F.q₂ p) < C.v (C.fw F.q₂ p₂) := by
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [F.val_fw_q1_q2_eq]; exact (C.val_clean_fw_lt_of_eq_a F.hq12 hw12 hrho_a).trans hfw2_gt_inva
        · exact C.val_sum_lt _ _ _ ((inv_pos.mpr C.ha).trans hfw2_gt_inva) hfw2_gt_clean
      rw [hsplit]; exact C.val_add_eq_left hrem_lt
    -- So v(m₂ (z q₂ - z p₀) w q₂) > 1, while v(m₁ (z q₁ - z p₀) w q₁) ≤ 1!
    have hq2_gt_1 : 1 < C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
      rw [map_mul, map_mul, C.val_m, one_mul, hwq2_eq, ← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num),
        one_pow, mul_pow, ← C.vg_mul_lt_mul_right_iff (pow_pos hr2_pos 2)]
      have hrew : r₂ ^ 6 * C.v (C.fw F.q₂ p₂) ^ 6 * r₂ ^ 2 = C.v (C.fw F.q₂ p₂) ^ 6 * r₂ ^ 8 := by
        rw [pow_add r₂ 6 2, mul_comm (r₂ ^ 6), mul_assoc]
      rw [one_mul, hrew, hrel2]
      exact pow_lt_pow_left₀ hr2_lt zero_le (by norm_num)
    have hfz1_le : C.v (C.fz F.q₁ p₁) ≤ C.a := by
      have hsplit : C.fz F.q₁ p₁ = C.z F.q₁ - (C.fz F.q₁ F.q₂ + ∑ p ∈ C.U.erase p₁, C.fz F.q₁ p) := by
        have h1 := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U (C.fz F.q₁) hp1U] at h1
        linear_combination h1
      rw [hsplit]
      refine (C.V.valuation.map_sub _ _).trans (max_le (C.gz F.q₁) ?_)
      refine (C.V.valuation.map_add _ _).trans (max_le (C.val_clean_fz_lt_of_eq_a F.hq12 hw12 hrho_a).le ?_)
      exact C.val_sum_le _ _ C.a fun p hp =>
        (C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
          (F.r1_eq (Finset.mem_of_mem_erase hp))).le
    have hwq1_le : C.v (C.w F.q₁) ≤ C.a⁻¹ := by
      have hsplit : C.w F.q₁ = C.fw F.q₁ p₁ + (C.fw F.q₁ F.q₂ + ∑ p ∈ C.U.erase p₁, C.fw F.q₁ p) := by
        have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U (C.fw F.q₁) hp1U] at h1
        linear_combination -h1
      rw [hsplit]
      refine (C.V.valuation.map_add _ _).trans (max_le ?_ ?_)
      · exact C.val_fw_le_inv_a_of_u_le_one (F.q1_ne_p hp1U) (F.r1_eq hp1U)
          (C.val_u_le_one_of_fz_le_a (F.q1_ne_p hp1U) (F.r1_eq hp1U) hfz1_le)
      · refine (C.V.valuation.map_add _ _).trans (max_le (C.val_clean_fw_lt_of_eq_a F.hq12 hw12 hrho_a).le ?_)
        exact C.val_sum_le _ _ C.a⁻¹ fun p hp =>
          (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
            (F.r1_eq (Finset.mem_of_mem_erase hp))).le
    have hq1_le_1 : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, one_mul, F.hr1]
      exact (mul_le_mul_of_nonneg_left hwq1_le zero_le).trans_eq (mul_inv_cancel₀ C.a_ne)
    have hvir_eq : C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ =
        Germ.const (C.c : ℂ) - C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ -
        ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p := by linear_combination F.virial_eq
    have hRHS_le : C.v (Germ.const (C.c : ℂ) - C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ -
        ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) ≤ 1 := by
      refine (C.V.valuation.map_sub _ _).trans (max_le ?_ (C.virial_U_lt F.hp₀).le)
      exact (C.V.valuation.map_sub _ _).trans (max_le C.val_c.le hq1_le_1)
    rw [← hvir_eq] at hRHS_le
    exact (hq2_gt_1.trans_le hRHS_le).false
  -- Step 3: Now r₁ = r₂ = a and ρ > (a² b³)⁻¹! Bound fz q₁ p₁, fz q₂ p₂ ≤ a => u₁, u₂ ≤ 1, fw₁, fw₂ ≤ a⁻¹ < b!
  have hfz1_le : C.v (C.fz F.q₁ p₁) ≤ C.a := by
    have hsplit : C.fz F.q₁ p₁ = C.z F.q₁ - (C.fz F.q₁ F.q₂ + ∑ p ∈ C.U.erase p₁, C.fz F.q₁ p) := by
      have h1 := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U (C.fz F.q₁) hp1U] at h1; linear_combination h1
    rw [hsplit]
    refine (C.V.valuation.map_sub _ _).trans (max_le (C.gz F.q₁) ?_)
    refine (C.V.valuation.map_add _ _).trans (max_le (C.val_clean_fz_lt F.hq12 hw12 hrho_big).le ?_)
    exact C.val_sum_le _ _ C.a fun p hp =>
      (C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
        (F.r1_eq (Finset.mem_of_mem_erase hp))).le
  have hfz2_le : C.v (C.fz F.q₂ p₂) ≤ C.a := by
    have hsplit : C.fz F.q₂ p₂ = C.z F.q₂ - (C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₂, C.fz F.q₂ p) := by
      have h1 := F.fz_q2_eq; rw [← Finset.add_sum_erase C.U (C.fz F.q₂) hp2U] at h1; linear_combination h1
    rw [hsplit]
    refine (C.V.valuation.map_sub _ _).trans (max_le (C.gz F.q₂) ?_)
    refine (C.V.valuation.map_add _ _).trans (max_le (F.val_fz_q1_q2_eq.symm ▸ (C.val_clean_fz_lt F.hq12 hw12 hrho_big).le) ?_)
    exact C.val_sum_le _ _ C.a fun p hp =>
      (C.val_clean_fz_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp)) (hclean2 p hp)
        (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])).le
  have hu1_le : C.v (C.u F.q₁ p₁) ≤ 1 := C.val_u_le_one_of_fz_le_a (F.q1_ne_p hp1U) (F.r1_eq hp1U) hfz1_le
  have hu2_le : C.v (C.u F.q₂ p₂) ≤ 1 := C.val_u_le_one_of_fz_le_a (F.q2_ne_p hp2U) (by rw [F.r2_eq hp2U, hr2_a]) hfz2_le
  have hfw1_U_le : C.v (∑ p ∈ C.U, C.fw F.q₁ p) ≤ C.a⁻¹ := by
    rw [← Finset.add_sum_erase C.U (C.fw F.q₁) hp1U]
    refine (C.V.valuation.map_add _ _).trans (max_le ?_ ?_)
    · exact C.val_fw_le_inv_a_of_u_le_one (F.q1_ne_p hp1U) (F.r1_eq hp1U) hu1_le
    · exact C.val_sum_le _ _ C.a⁻¹ fun p hp =>
        (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
          (F.r1_eq (Finset.mem_of_mem_erase hp))).le
  have hfw2_U_le : C.v (∑ p ∈ C.U, C.fw F.q₂ p) ≤ C.a⁻¹ := by
    rw [← Finset.add_sum_erase C.U (C.fw F.q₂) hp2U]
    refine (C.V.valuation.map_add _ _).trans (max_le ?_ ?_)
    · exact C.val_fw_le_inv_a_of_u_le_one (F.q2_ne_p hp2U) (by rw [F.r2_eq hp2U, hr2_a]) hu2_le
    · exact C.val_sum_le _ _ C.a⁻¹ fun p hp =>
        (C.val_clean_fw_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp)) (hclean2 p hp)
          (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])).le
  -- Compare ρ against b⁻¹!
  rcases lt_trichotomy ρ C.b⁻¹ with hρ_lt | hρ_eq | hρ_gt
  · -- ρ < b⁻¹ => v(fw q₁ q₂) > b, contradicting v(w q₁) ≤ b!
    have hfw12_gt : C.b < C.v (C.fw F.q₁ F.q₂) := by
      rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsq := C.val_fw_sq F.hq12; rw [hw12] at hsq
      have hpos : 0 < ρ ^ 3 * C.b := mul_pos (pow_pos hρ_pos 3) C.hb
      rw [← C.vg_mul_lt_mul_right_iff hpos, hsq]
      have h1 : C.b ^ 2 * (ρ ^ 3 * C.b) = (ρ * C.b) ^ 3 := by rw [mul_pow]; simp only [pow_succ, pow_zero, mul_one, mul_assoc, mul_left_comm, mul_comm]
      rw [h1]; exact pow_lt_one₀ zero_le (by rw [← C.vg_lt_inv_iff C.hb]; exact hρ_lt) (by norm_num)
    have hv := C.val_add_eq_left ((hfw1_U_le.trans_lt C.inv_a_lt_b).trans hfw12_gt)
    rw [F.fw_q1_eq] at hv
    exact (hfw12_gt.trans_le (hv.symm ▸ C.gw F.q₁)).false
  · -- ρ = b⁻¹: exact three_cube_contradiction!
    have hρ_lt_a : ρ < C.a := hρ_eq.symm ▸ C.inv_b_lt_a
    have hu3_eq : C.v (C.u F.q₁ F.q₂) = 1 := by
      rw [← C.pow_eq_pow_iff (show (2 : ℕ) ≠ 0 by norm_num), one_pow]
      have hsq := C.val_u_sq F.hq12; change C.v (C.u F.q₁ F.q₂) ^ 2 * (ρ * C.v (C.w F.q₁ - C.w F.q₂)) = 1 at hsq
      rw [hρ_eq, hw12, inv_mul_cancel₀ C.b_ne, mul_one] at hsq; exact hsq
    -- From w-eqs: (1 - (m₁ + m₂) u₃³) (w q₁ - w q₂) = ∑_U fw q₁ p - ∑_U fw q₂ p has val ≤ a⁻¹ < b!
    have hu3_cube : C.res (C.u F.q₁ F.q₂) hu3_eq.le ^ 3 = C.ιR (1 / (mass C.μ F.q₁ + mass C.μ F.q₂)) := by
      have hsub : (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) * (C.w F.q₁ - C.w F.q₂) =
          (∑ p ∈ C.U, C.fw F.q₁ p) - (∑ p ∈ C.U, C.fw F.q₂ p) := by
        have h1 := F.fw_q1_eq; have h2 := F.fw_q2_eq
        have h3 : C.fw F.q₁ F.q₂ - C.fw F.q₂ F.q₁ = (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3 * (C.w F.q₁ - C.w F.q₂) := by
          dsimp only [fw]; rw [C.hsym F.q₂ F.q₁]; ring
        linear_combination -h1 + h2 + h3
      have hv_lt : C.v ((1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) * (C.w F.q₁ - C.w F.q₂)) < C.b := by
        rw [hsub]; exact ((C.V.valuation.map_sub _ _).trans (max_le hfw1_U_le hfw2_U_le)).trans_lt C.inv_a_lt_b
      rw [map_mul, hw12] at hv_lt
      have h1_lt : C.v (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) < 1 :=
        (C.vg_mul_lt_mul_right_iff C.hb).mp (by rwa [one_mul])
      have hval_r : C.v ((C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) ≤ 1 := by
        have hsum : C.m F.q₁ + C.m F.q₂ = Germ.const ((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsum, map_mul, C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne', one_mul,
          map_pow, hu3_eq, one_pow]
      have hres := C.res_eq_of_sub_lt (by rw [map_one]) hval_r h1_lt
      have hsum : C.m F.q₁ + C.m F.q₂ = Germ.const ((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ) := by
        push_cast; rfl
      have hres' : (1 : IsLocalRing.ResidueField C.V) =
          C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) * C.res (C.u F.q₁ F.q₂) hu3_eq.le ^ 3 := by
        rw [C.res_mul (by rw [hsum, C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'])
          (by rw [map_pow, hu3_eq, one_pow]) hval_r, C.res_pow hu3_eq.le 3 _] at hres
        simpa only [hsum, C.res_constR, show C.res (1 : K) (by rw [map_one]) = 1 from map_one _] using hres
      have hne : C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) ≠ 0 :=
        C.ιR_injective.ne (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
      rw [map_div₀, map_one]; exact (eq_div_iff_mul_eq hne).mpr (by linear_combination -hres')
    -- From z-eqs (since z q₁ ≡ z q₂ mod < a): M_U * (z q₁ - z p₀) ≡ (5 + μ) z q₁, so m_{p_k} u_k³ ≡ M_U / (5 + μ)!
    have hrel_z1 : Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀) -
        Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ =
        C.m F.q₂ * (C.z F.q₂ - C.z F.q₁) + ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) := by
      have hsum : C.m F.q₁ + C.m F.q₂ + Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) =
          Germ.const ((5 + C.μ : ℝ) : ℂ) := by
        rw [← F.sum_m_U, ← F.sum_univ, C.sum_m_univ]
      linear_combination -F.com_eq + (C.z F.q₁ - C.z F.p₀) * hsum
    have hrel_z1_lt : C.v (Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀) -
        Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁) < C.a := by
      rw [hrel_z1]
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ F.U_zerr_lt)
      rw [map_mul, C.val_m, one_mul, show C.z F.q₂ - C.z F.q₁ = -(C.z F.q₁ - C.z F.q₂) by ring, C.v.map_neg]; exact hρ_lt_a
    have hcube1 : C.res (C.u F.q₁ p₁) hu1_le ^ 3 =
        C.ιR ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂) / (mass C.μ p₁ * (5 + C.μ))) := by
      have hmul : (C.m p₁ * C.u F.q₁ p₁ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₁ - C.z p₁) =
          Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₁ p₁ - C.z F.q₁) +
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z p₁ - C.z F.p₀) -
          (Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀) -
            Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁) := by dsimp only [fz]; ring
      have hfz1_rem : C.v (C.fz F.q₁ p₁ - C.z F.q₁) < C.a := by
        have h1 : C.fz F.q₁ p₁ - C.z F.q₁ = -(C.fz F.q₁ F.q₂ + ∑ p ∈ C.U.erase p₁, C.fz F.q₁ p) := by
          have h := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U (C.fz F.q₁) hp1U] at h; linear_combination h
        rw [h1, C.v.map_neg]
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt (C.val_clean_fz_lt F.hq12 hw12 hrho_big) ?_)
        exact C.val_sum_lt _ _ C.a C.ha fun p hp =>
          C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
            (F.r1_eq (Finset.mem_of_mem_erase hp))
      have hv_prod : C.v ((C.m p₁ * C.u F.q₁ p₁ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₁ - C.z p₁)) < C.a := by
        rw [hmul]
        refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ hrel_z1_lt)
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, C.val_constR (by linarith [C.hμ]), one_mul]; exact hfz1_rem
        · rw [map_mul, C.val_constR F.MU_pos.ne', one_mul]; exact (C.hcl p₁ hp1U F.p₀ F.hp₀).trans_lt C.eps_lt_a
      rw [map_mul, F.r1_eq hp1U] at hv_prod
      have h1_lt : C.v (C.m p₁ * C.u F.q₁ p₁ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) < 1 :=
        (C.vg_mul_lt_mul_right_iff C.ha).mp (by rwa [one_mul])
      have hval1 : C.v (C.m p₁ * C.u F.q₁ p₁ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ)) ≤ 1 := by
        rw [map_mul, map_mul, map_pow, C.val_m, C.val_constR (by linarith [C.hμ]), one_mul, mul_one]
        exact pow_le_one' hu1_le 3
      have hres := C.res_eq_of_sub_lt hval1 ((C.V.valuation_le_one_iff _).mpr (C.hv _)) h1_lt
      rw [C.res_mul (by rw [map_mul, map_pow, C.val_m, one_mul]; exact pow_le_one' hu1_le 3)
        ((C.V.valuation_le_one_iff _).mpr (C.hv _)) hval1,
        C.res_mul ((C.V.valuation_le_one_iff _).mpr (C.hv _)) (by rw [map_pow]; exact pow_le_one' hu1_le 3) _,
        C.res_pow hu1_le 3 _, C.res_constR, C.res_constR, C.res_constR] at hres
      have hne : C.ιR (mass C.μ p₁ * (5 + C.μ)) ≠ 0 :=
        C.ιR_injective.ne (mul_pos (C.mass_pos p₁) (by linarith [C.hμ])).ne'
      rw [map_div₀]; exact (eq_div_iff_mul_eq hne).mpr (by rw [map_mul]; linear_combination hres)
    have hcube2 : C.res (C.u F.q₂ p₂) hu2_le ^ 3 =
        C.ιR ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂) / (mass C.μ p₂ * (5 + C.μ))) := by
      have hrel_z2 : Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₂ - C.z F.p₀) -
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₂ =
          (Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀) -
            Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁) +
          (C.m F.q₁ + C.m F.q₂) * (C.z F.q₁ - C.z F.q₂) := by
        have hsum : C.m F.q₁ + C.m F.q₂ + Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) =
            Germ.const ((5 + C.μ : ℝ) : ℂ) := by rw [← F.sum_m_U, ← F.sum_univ, C.sum_m_univ]
        linear_combination -(C.z F.q₁ - C.z F.q₂) * hsum
      have hrel_z2_lt : C.v (Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₂ - C.z F.p₀) -
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₂) < C.a := by
        rw [hrel_z2]
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt hrel_z1_lt ?_)
        have hsum : C.m F.q₁ + C.m F.q₂ = Germ.const ((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsum, map_mul, C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne', one_mul]; exact hρ_lt_a
      have hmul : (C.m p₂ * C.u F.q₂ p₂ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₂ - C.z p₂) =
          Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₂ p₂ - C.z F.q₂) +
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z p₂ - C.z F.p₀) -
          (Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₂ - C.z F.p₀) -
            Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₂) := by dsimp only [fz]; ring
      have hfz2_rem : C.v (C.fz F.q₂ p₂ - C.z F.q₂) < C.a := by
        have h1 : C.fz F.q₂ p₂ - C.z F.q₂ = -(C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase p₂, C.fz F.q₂ p) := by
          have h := F.fz_q2_eq; rw [← Finset.add_sum_erase C.U (C.fz F.q₂) hp2U] at h; linear_combination h
        rw [h1, C.v.map_neg]
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt (F.val_fz_q1_q2_eq.symm ▸ C.val_clean_fz_lt F.hq12 hw12 hrho_big) ?_)
        exact C.val_sum_lt _ _ C.a C.ha fun p hp =>
          C.val_clean_fz_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp)) (hclean2 p hp)
            (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
      have hv_prod : C.v ((C.m p₂ * C.u F.q₂ p₂ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₂ - C.z p₂)) < C.a := by
        rw [hmul]
        refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ hrel_z2_lt)
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, C.val_constR (by linarith [C.hμ]), one_mul]; exact hfz2_rem
        · rw [map_mul, C.val_constR F.MU_pos.ne', one_mul]; exact (C.hcl p₂ hp2U F.p₀ F.hp₀).trans_lt C.eps_lt_a
      rw [map_mul, F.r2_eq hp2U, hr2_a] at hv_prod
      have h1_lt : C.v (C.m p₂ * C.u F.q₂ p₂ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ) -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) < 1 :=
        (C.vg_mul_lt_mul_right_iff C.ha).mp (by rwa [one_mul])
      have hval2 : C.v (C.m p₂ * C.u F.q₂ p₂ ^ 3 * Germ.const ((5 + C.μ : ℝ) : ℂ)) ≤ 1 := by
        rw [map_mul, map_mul, map_pow, C.val_m, C.val_constR (by linarith [C.hμ]), one_mul, mul_one]
        exact pow_le_one' hu2_le 3
      have hres := C.res_eq_of_sub_lt hval2 ((C.V.valuation_le_one_iff _).mpr (C.hv _)) h1_lt
      rw [C.res_mul (by rw [map_mul, map_pow, C.val_m, one_mul]; exact pow_le_one' hu2_le 3)
        ((C.V.valuation_le_one_iff _).mpr (C.hv _)) hval2,
        C.res_mul ((C.V.valuation_le_one_iff _).mpr (C.hv _)) (by rw [map_pow]; exact pow_le_one' hu2_le 3) _,
        C.res_pow hu2_le 3 _, C.res_constR, C.res_constR, C.res_constR] at hres
      have hne : C.ιR (mass C.μ p₂ * (5 + C.μ)) ≠ 0 :=
        C.ιR_injective.ne (mul_pos (C.mass_pos p₂) (by linarith [C.hμ])).ne'
      rw [map_div₀]; exact (eq_div_iff_mul_eq hne).mpr (by rw [map_mul]; linear_combination hres)
    -- Virial via virial_decomp: 2c ≡ 2 m₁ m₂ u₃ + 2 m₁ m_{p₁} u₁ + 2 m₂ m_{p₂} u₂ (mod < 1)!
    have hc_res : C.ιR C.c = C.ιR (mass C.μ F.q₁ * mass C.μ F.q₂) * C.res (C.u F.q₁ F.q₂) hu3_eq.le +
        C.ιR (mass C.μ F.q₁ * mass C.μ p₁) * C.res (C.u F.q₁ p₁) hu1_le +
        C.ιR (mass C.μ F.q₂ * mass C.μ p₂) * C.res (C.u F.q₂ p₂) hu2_le := by
      have hvd := C.virial_decomp F.p₀
      simp only [F.sum_compl] at hvd
      have hQQ : (C.m F.q₁ * C.m F.q₁ * C.u F.q₁ F.q₁ + C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂) +
          (C.m F.q₂ * C.m F.q₁ * C.u F.q₂ F.q₁ + C.m F.q₂ * C.m F.q₂ * C.u F.q₂ F.q₂) =
          2 * (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂) := by
        simp only [C.hdiag, mul_zero, zero_add, add_zero, C.hsym F.q₂ F.q₁]; ring
      rw [hQQ, ← Finset.add_sum_erase C.U (fun p => C.m F.q₁ * C.m p * C.u F.q₁ p) hp1U,
        ← Finset.add_sum_erase C.U (fun p => C.m F.q₂ * C.m p * C.u F.q₂ p) hp2U] at hvd
      have h2val : C.v (2 : K) = 1 := C.val_constR (show (2 : ℝ) ≠ 0 by norm_num)
      have hdiff_eq : 2 * (Germ.const (C.c : ℂ) -
          (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ + C.m F.q₁ * C.m p₁ * C.u F.q₁ p₁ + C.m F.q₂ * C.m p₂ * C.u F.q₂ p₂)) =
          2 * (∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) +
          2 * (∑ p ∈ C.U.erase p₁, C.m F.q₁ * C.m p * C.u F.q₁ p) +
          2 * (∑ p ∈ C.U.erase p₂, C.m F.q₂ * C.m p * C.u F.q₂ p) +
          2 * (∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p)) +
          2 * (∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p)) := by
        linear_combination hvd
      have herr_lt : C.v (Germ.const (C.c : ℂ) -
          (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ + C.m F.q₁ * C.m p₁ * C.u F.q₁ p₁ + C.m F.q₂ * C.m p₂ * C.u F.q₂ p₂)) < 1 := by
        rw [← one_mul (C.v _), ← h2val, ← map_mul, hdiff_eq]
        have hlt_u1 : C.v (∑ p ∈ C.U.erase p₁, C.m F.q₁ * C.m p * C.u F.q₁ p) < 1 :=
          C.val_sum_lt _ _ 1 zero_lt_one fun p hp => by
            rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]
            exact C.val_clean_u_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp)) (hclean1 p hp)
              (F.r1_eq (Finset.mem_of_mem_erase hp))
        have hlt_u2 : C.v (∑ p ∈ C.U.erase p₂, C.m F.q₂ * C.m p * C.u F.q₂ p) < 1 :=
          C.val_sum_lt _ _ 1 zero_lt_one fun p hp => by
            rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]
            exact C.val_clean_u_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp)) (hclean2 p hp)
              (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
        have hlt_e1 : C.v (∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p)) < 1 :=
          C.val_sum_lt C.U _ 1 zero_lt_one fun p hp => by
            have hrew : C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p) =
                C.m F.q₁ * (C.z p - C.z F.p₀) * C.fw F.q₁ p := by dsimp only [fw]; ring
            rw [hrew, map_mul, map_mul, C.val_m, one_mul]
            have hfw_le : C.v (C.fw F.q₁ p) ≤ C.a⁻¹ := by
              by_cases hpp : p = p₁
              · subst hpp; exact C.val_fw_le_inv_a_of_u_le_one (F.q1_ne_p hp1U) (F.r1_eq hp1U) hu1_le
              · exact (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p hp) (hclean1 p (Finset.mem_erase.mpr ⟨hpp, hp⟩))
                  (F.r1_eq hp)).le
            exact (mul_le_mul' (C.hcl p hp F.p₀ F.hp₀) (hfw_le.trans C.inv_a_lt_b.le)).trans_lt C.eps_mul_b_lt_one
        have hlt_e2 : C.v (∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p)) < 1 :=
          C.val_sum_lt C.U _ 1 zero_lt_one fun p hp => by
            have hrew : C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p) =
                C.m F.q₂ * (C.z p - C.z F.p₀) * C.fw F.q₂ p := by dsimp only [fw]; ring
            rw [hrew, map_mul, map_mul, C.val_m, one_mul]
            have hfw_le : C.v (C.fw F.q₂ p) ≤ C.a⁻¹ := by
              by_cases hpp : p = p₂
              · subst hpp; exact C.val_fw_le_inv_a_of_u_le_one (F.q2_ne_p hp2U) (by rw [F.r2_eq hp2U, hr2_a]) hu2_le
              · exact (C.val_clean_fw_lt_of_eq_a (F.q2_ne_p hp) (hclean2 p (Finset.mem_erase.mpr ⟨hpp, hp⟩))
                  (by rw [F.r2_eq hp, hr2_a])).le
            exact (mul_le_mul' (C.hcl p hp F.p₀ F.hp₀) (hfw_le.trans C.inv_a_lt_b.le)).trans_lt C.eps_mul_b_lt_one
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_e2))
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_e1))
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_u2))
        exact (C.V.valuation.map_add _ _).trans_lt (max_lt
          (by rw [map_mul, h2val, one_mul]; exact C.virial_U_lt F.hp₀)
          (by rw [map_mul, h2val, one_mul]; exact hlt_u1))
      have ht3 : C.v (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu3_eq.le
      have ht1 : C.v (C.m F.q₁ * C.m p₁ * C.u F.q₁ p₁) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu1_le
      have ht2 : C.v (C.m F.q₂ * C.m p₂ * C.u F.q₂ p₂) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu2_le
      have htot : C.v (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ + C.m F.q₁ * C.m p₁ * C.u F.q₁ p₁ +
          C.m F.q₂ * C.m p₂ * C.u F.q₂ p₂) ≤ 1 :=
        (C.V.valuation.map_add _ _).trans (max_le ((C.V.valuation.map_add _ _).trans (max_le ht3 ht1)) ht2)
      have hres := C.res_eq_of_sub_lt ((C.V.valuation_le_one_iff _).mpr (C.hv _)) htot herr_lt
      rw [C.res_add ((C.V.valuation.map_add _ _).trans (max_le ht3 ht1)) ht2 htot,
        C.res_add ht3 ht1 _,
        C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu3_eq.le ht3,
        C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu1_le ht1,
        C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu2_le ht2,
        C.res_mul (C.val_m _).le (C.val_m _).le _,
        C.res_mul (C.val_m _).le (C.val_m _).le _,
        C.res_mul (C.val_m _).le (C.val_m _).le _] at hres
      simpa only [C.res_constR, map_mul] using hres
    exact C.three_cube_contradiction F.hq12 hp1U hp2U F.q1_notU F.q2_notU
      (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos p₁).le (by linarith [C.hμ])))
      (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos p₂).le (by linarith [C.hμ])))
      (div_nonneg zero_le_one (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).le)
      le_rfl le_rfl le_rfl hu1_le hu2_le hu3_eq.le hcube1 hcube2 hu3_cube hc_res
  · -- b⁻¹ < ρ => v(fw q₁ q₂) < b, so v(w q₁) < b and v(w q₂) < b, contradicting v(w p₁ - w p₂) = b!
    have hfw12_lt : C.v (C.fw F.q₁ F.q₂) < C.b := by
      rw [← C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
      have hsq := C.val_fw_sq F.hq12; rw [hw12] at hsq
      have hpos : 0 < ρ ^ 3 * C.b := mul_pos (pow_pos hρ_pos 3) C.hb
      rw [← C.vg_mul_lt_mul_right_iff hpos, hsq]
      have h1 : C.b ^ 2 * (ρ ^ 3 * C.b) = (ρ * C.b) ^ 3 := by rw [mul_pow]; simp only [pow_succ, pow_zero, mul_one, mul_assoc, mul_left_comm, mul_comm]
      rw [h1]; exact one_lt_pow₀ (by rw [mul_comm, ← C.vg_inv_lt_iff C.hb]; exact hρ_gt) (by norm_num)
    have hw1_lt : C.v (C.w F.q₁) < C.b := by
      rw [← F.fw_q1_eq]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfw12_lt (hfw1_U_le.trans_lt C.inv_a_lt_b))
    have hw2_lt : C.v (C.w F.q₂) < C.b := by
      rw [← F.fw_q2_eq]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt (F.val_fw_q1_q2_eq.symm ▸ hfw12_lt) (hfw2_U_le.trans_lt C.inv_a_lt_b))
    have hwp1_lt : C.v (C.w p₁) < C.b := by
      have heq : C.w p₁ = C.w F.q₁ - (C.w F.q₁ - C.w p₁) := by ring
      rw [heq]; exact (C.V.valuation.map_sub _ _).trans_lt (max_lt hw1_lt hcl1)
    have hwp2_lt : C.v (C.w p₂) < C.b := by
      have heq : C.w p₂ = C.w F.q₂ - (C.w F.q₂ - C.w p₂) := by ring
      rw [heq]; exact (C.V.valuation.map_sub _ _).trans_lt (max_lt hw2_lt hcl2)
    have hlt : C.v (C.w p₁ - C.w p₂) < C.b := (C.V.valuation.map_sub _ _).trans_lt (max_lt hwp1_lt hwp2_lt)
    exact hlt.ne (C.hsep p₁ hp1U p₂ hp2U hp12)

end Card4
end Ctx

namespace Ctx
namespace Card4

variable {C : Ctx} (F : Card4 C)

/-! ### Section 7: Case `|U| = 4` Subcase 3B (`q₁, q₂` both `w`-close to the same `pstar ∈ U`) -/

/-- Helper: in Case 3B with `a < A`, all three internal `fz` forces have valuation `A`. -/
lemma case_3B_large_vals (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b)
    (hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b)
    (hA_gt : C.a < max (C.v (C.fz F.q₁ pstar)) (max (C.v (C.fz F.q₂ pstar)) (C.v (C.fz F.q₁ F.q₂)))) :
    let A := max (C.v (C.fz F.q₁ pstar)) (max (C.v (C.fz F.q₂ pstar)) (C.v (C.fz F.q₁ F.q₂)))
    C.v (C.fz F.q₁ pstar) = A ∧ C.v (C.fz F.q₂ pstar) = A ∧ C.v (C.fz F.q₁ F.q₂) = A ∧
    C.v (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) ≤ C.a ∧
    C.v (C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) ≤ C.a := by
  set A := max (C.v (C.fz F.q₁ pstar)) (max (C.v (C.fz F.q₂ pstar)) (C.v (C.fz F.q₁ F.q₂)))
  have hcl_fz1 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) < C.a :=
    C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
  have hcl_fz2 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) < C.a :=
    C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt (F.q2_ne_p (Finset.mem_of_mem_erase hp))
        (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp)]; exact hr2_big)
  have hsum1 : C.v (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) ≤ C.a := by
    have h1 := F.fz_q1_eq
    rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    have heq : C.fz F.q₁ pstar + C.fz F.q₁ F.q₂ = C.z F.q₁ - ∑ p ∈ C.U.erase pstar, C.fz F.q₁ p := by
      linear_combination h1
    rw [heq]; exact (C.V.valuation.map_sub _ _).trans (max_le (C.gz F.q₁) hcl_fz1.le)
  have hsum2 : C.v (C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) ≤ C.a := by
    have h2 := F.fz_q2_eq
    rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    have heq : C.fz F.q₂ pstar + C.fz F.q₂ F.q₁ = C.z F.q₂ - ∑ p ∈ C.U.erase pstar, C.fz F.q₂ p := by
      linear_combination h2
    rw [heq]; exact (C.V.valuation.map_sub _ _).trans (max_le (C.gz F.q₂) hcl_fz2.le)
  have h12_eq : C.v (C.fz F.q₁ F.q₂) = A := by
    refine le_antisymm ((le_max_right _ _).trans (le_max_right _ _)) ?_
    by_contra hlt; push Not at hlt
    have h1_lt : C.v (C.fz F.q₁ pstar) < A := by
      by_contra hge; push Not at hge
      have heq := C.val_add_eq_left (hlt.trans_le hge)
      exact (hsum1.trans_lt hA_gt).not_ge (heq ▸ hge)
    have h2_lt : C.v (C.fz F.q₂ pstar) < A := by
      by_contra hge; push Not at hge
      have h21_lt : C.v (C.fz F.q₂ F.q₁) < C.v (C.fz F.q₂ pstar) :=
        F.val_fz_q1_q2_eq.symm ▸ (hlt.trans_le hge)
      have heq := C.val_add_eq_left h21_lt
      exact (hsum2.trans_lt hA_gt).not_ge (heq ▸ hge)
    exact (max_lt h1_lt (max_lt h2_lt hlt)).ne rfl
  have h1_eq : C.v (C.fz F.q₁ pstar) = A := by
    refine le_antisymm (le_max_left _ _) ?_
    by_contra hlt; push Not at hlt
    have heq : C.v (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) = A := by
      rw [add_comm]; exact (C.val_add_eq_left (h12_eq.symm ▸ hlt)).trans h12_eq
    exact (hsum1.trans_lt hA_gt).ne heq
  have h2_eq : C.v (C.fz F.q₂ pstar) = A := by
    refine le_antisymm ((le_max_left _ _).trans (le_max_right _ _)) ?_
    by_contra hlt; push Not at hlt
    have h21_eq : C.v (C.fz F.q₂ F.q₁) = A := F.val_fz_q1_q2_eq.trans h12_eq
    have heq : C.v (C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) = A := by
      rw [add_comm]; exact (C.val_add_eq_left (h21_eq.symm ▸ hlt)).trans h21_eq
    exact (hsum2.trans_lt hA_gt).ne heq
  exact ⟨h1_eq, h2_eq, h12_eq, hsum1, hsum2⟩

/-- Subcase 3B-large with `r₂ < a`: `fw q₂ pstar` dominates `w q₂`, then `m₂ (z q₂ - z p₀) w q₂` dominates virial. -/
lemma case_3B_large_r2_lt (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b)
    (hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b)
    {A : C.V.ValueGroup} (hA_gt : C.a < A)
    (hfz1 : C.v (C.fz F.q₁ pstar) = A) (hfz2 : C.v (C.fz F.q₂ pstar) = A)
    (hfz12 : C.v (C.fz F.q₁ F.q₂) = A)
    (hr2_lt : C.v (C.z F.q₂ - C.z F.p₀) < C.a) : False := by
  set r₂ := C.v (C.z F.q₂ - C.z F.p₀)
  have hr2_pos : 0 < r₂ := C.val_z_sub_pos (F.q2_ne_p F.hp₀)
  have hA_pos : 0 < A := C.ha.trans hA_gt
  obtain ⟨_, _, hz12_a, _⟩ := F.r2_lt_a_vals hr2_lt
  have hz21_a : C.v (C.z F.q₂ - C.z F.q₁) = C.a := by
    rw [show C.z F.q₂ - C.z F.q₁ = -(C.z F.q₁ - C.z F.q₂) by ring, C.v.map_neg]; exact hz12_a
  have hrel2p : C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 8 = A ^ 2 := by
    have h := C.val_fz_fw_rel (F.q2_ne_p hpstarU)
    rw [F.r2_eq hpstarU, hfz2] at h; exact h
  have hrel21 : C.v (C.fw F.q₂ F.q₁) ^ 6 * C.a ^ 8 = A ^ 2 := by
    have h := C.val_fz_fw_rel F.hq12.symm
    rw [hz21_a, F.val_fz_q1_q2_eq, hfz12] at h; exact h
  have hrel1p : C.v (C.fw F.q₁ pstar) ^ 6 * C.a ^ 8 = A ^ 2 := by
    have h := C.val_fz_fw_rel (F.q1_ne_p hpstarU)
    rw [F.r1_eq hpstarU, hfz1] at h; exact h
  have hfw21_lt : C.v (C.fw F.q₂ F.q₁) < C.v (C.fw F.q₂ pstar) := by
    rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
    have h1 : C.v (C.fw F.q₂ F.q₁) ^ 6 * r₂ ^ 8 < C.v (C.fw F.q₂ F.q₁) ^ 6 * C.a ^ 8 := by
      have hpos : 0 < C.v (C.fw F.q₂ F.q₁) ^ 6 := by
        by_contra h0; push Not at h0
        have he0 : C.v (C.fw F.q₂ F.q₁) ^ 6 = 0 := le_antisymm h0 zero_le
        rw [he0, zero_mul] at hrel21
        exact (pow_pos hA_pos 2).ne hrel21
      exact C.vg_mul_lt_left' ((C.pow_lt_pow_iff (show (8 : ℕ) ≠ 0 by norm_num)).mpr hr2_lt) hpos
    rw [hrel21, ← hrel2p] at h1
    exact C.vg_lt_of_mul_right h1
  have hfw2_clean_lt : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) < C.v (C.fw F.q₂ pstar) := by
    have hfw2p_pos : 0 < C.v (C.fw F.q₂ pstar) := by
      by_contra h0; push Not at h0
      have he0 : C.v (C.fw F.q₂ pstar) = 0 := le_antisymm h0 zero_le
      rw [he0, zero_pow (by norm_num), zero_mul] at hrel2p
      exact (pow_pos hA_pos 2).ne hrel2p
    refine C.val_sum_lt (C.U.erase pstar) _ _ hfw2p_pos fun p hp => ?_
    have hpU := Finset.mem_of_mem_erase hp
    rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
    have hsq := C.val_fw_sq (F.q2_ne_p hpU)
    rw [F.r2_eq hpU, hclean2 p hp] at hsq
    have h6 : C.v (C.fw F.q₂ p) ^ 6 * (r₂ ^ 9 * C.b ^ 3) = 1 := by
      have h3 := congrArg (· ^ 3) hsq
      rw [mul_pow, mul_pow, one_pow, ← pow_mul, ← pow_mul] at h3; exact h3
    have hpos : 0 < r₂ ^ 9 * C.b ^ 3 := mul_pos (pow_pos hr2_pos 9) (pow_pos C.hb 3)
    rw [← C.vg_mul_lt_mul_right_iff hpos, h6]
    have hrew : C.v (C.fw F.q₂ pstar) ^ 6 * (r₂ ^ 9 * C.b ^ 3) =
        (C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 8) * (r₂ * C.b ^ 3) := by
      rw [pow_succ r₂ 8, ← mul_assoc, ← mul_assoc _ (r₂ ^ 8) r₂, mul_assoc]
    rw [hrew, hrel2p]
    have hA2 : C.a ^ 2 < A ^ 2 := (C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)).mpr hA_gt
    calc (1 : C.V.ValueGroup) < r₂ * C.a ^ 2 * C.b ^ 3 := hr2_big
      _ = C.a ^ 2 * (r₂ * C.b ^ 3) := by simp only [mul_left_comm, mul_comm]
      _ < A ^ 2 * (r₂ * C.b ^ 3) := C.vg_mul_lt_right hA2 (mul_pos hr2_pos (pow_pos C.hb 3))
  have hw2_eq : C.v (C.w F.q₂) = C.v (C.fw F.q₂ pstar) := by
    have h2 := F.fw_q2_eq
    rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    rw [← h2, show C.fw F.q₂ F.q₁ + (C.fw F.q₂ pstar + ∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) =
      C.fw F.q₂ pstar + (C.fw F.q₂ F.q₁ + ∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) by ring]
    exact C.val_add_eq_left ((C.V.valuation.map_add _ _).trans_lt (max_lt hfw21_lt hfw2_clean_lt))
  have hfw1_clean_le : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) ≤ C.v (C.fw F.q₁ pstar) := by
    refine C.val_sum_le (C.U.erase pstar) _ _ fun p hp => ?_
    have hpU := Finset.mem_of_mem_erase hp
    rw [← C.pow_le_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
    have hsq := C.val_fw_sq (F.q1_ne_p hpU)
    rw [F.r1_eq hpU, hclean1 p hp] at hsq
    have h6 : C.v (C.fw F.q₁ p) ^ 6 * (C.a ^ 9 * C.b ^ 3) = 1 := by
      have h3 := congrArg (· ^ 3) hsq
      rw [mul_pow, mul_pow, one_pow, ← pow_mul, ← pow_mul] at h3; exact h3
    have hpos : 0 < C.a ^ 9 * C.b ^ 3 := mul_pos (pow_pos C.ha 9) (pow_pos C.hb 3)
    rw [← C.vg_mul_le_mul_right_iff hpos, h6]
    have hrew : C.v (C.fw F.q₁ pstar) ^ 6 * (C.a ^ 9 * C.b ^ 3) =
        (C.v (C.fw F.q₁ pstar) ^ 6 * C.a ^ 8) * (C.a * C.b ^ 3) := by
      rw [pow_succ C.a 8, ← mul_assoc, ← mul_assoc _ (C.a ^ 8) C.a, mul_assoc]
    rw [hrew, hrel1p]
    have hA2 : C.a ^ 2 < A ^ 2 := (C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)).mpr hA_gt
    exact le_of_lt <| calc (1 : C.V.ValueGroup) < r₂ * C.a ^ 2 * C.b ^ 3 := hr2_big
      _ ≤ C.a * C.a ^ 2 * C.b ^ 3 := C.vg_mul_le_right' (C.vg_mul_le_right' hr2_lt.le _) _
      _ = C.a ^ 2 * (C.a * C.b ^ 3) := by simp only [mul_assoc, mul_left_comm]
      _ ≤ A ^ 2 * (C.a * C.b ^ 3) := C.vg_mul_le_right' hA2.le _
  have hfw12_eq_1p : C.v (C.fw F.q₁ F.q₂) = C.v (C.fw F.q₁ pstar) := by
    rw [← C.pow_eq_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
    have h1 := C.val_fz_fw_rel F.hq12; rw [hz12_a, hfz12] at h1
    exact mul_right_cancel₀ (pow_pos C.ha 8).ne' (h1.trans hrel1p.symm)
  have hw1_le : C.v (C.w F.q₁) ≤ C.v (C.fw F.q₁ pstar) := by
    have h1 := F.fw_q1_eq
    rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    rw [← h1]
    exact (C.V.valuation.map_add _ _).trans (max_le hfw12_eq_1p.le
      ((C.V.valuation.map_add _ _).trans (max_le le_rfl hfw1_clean_le)))
  -- Virial contradiction: term 2 strictly beats term 1, c, and U-sum!
  have ht2_pow : C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) ^ 6 * r₂ ^ 2 = A ^ 2 := by
    rw [map_mul, map_mul, C.val_m, one_mul, hw2_eq, mul_pow]
    calc r₂ ^ 6 * C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 2
        = C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 8 := by rw [pow_add r₂ 6 2, mul_comm (r₂ ^ 6), mul_assoc]
      _ = A ^ 2 := hrel2p
  have ht1_lt : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁) <
      C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
    rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num), ← C.vg_mul_lt_mul_right_iff (pow_pos hr2_pos 2), ht2_pow]
    rw [map_mul, map_mul, C.val_m, one_mul, F.hr1, mul_pow]
    have hfw1p_pos : 0 < C.v (C.fw F.q₁ pstar) ^ 6 := by
      by_contra h0; push Not at h0
      rw [le_antisymm h0 zero_le, zero_mul] at hrel1p
      exact (pow_pos hA_pos 2).ne hrel1p
    calc C.a ^ 6 * C.v (C.w F.q₁) ^ 6 * r₂ ^ 2
        ≤ C.a ^ 6 * C.v (C.fw F.q₁ pstar) ^ 6 * r₂ ^ 2 :=
          C.vg_mul_le_right' (C.vg_mul_le_left' ((C.pow_le_pow_iff (by norm_num)).mpr hw1_le) _) _
      _ < C.a ^ 6 * C.v (C.fw F.q₁ pstar) ^ 6 * C.a ^ 2 :=
          C.vg_mul_lt_left' ((C.pow_lt_pow_iff (by norm_num)).mpr hr2_lt) (mul_pos (pow_pos C.ha 6) hfw1p_pos)
      _ = C.v (C.fw F.q₁ pstar) ^ 6 * C.a ^ 8 := by rw [pow_add C.a 6 2, mul_comm (C.a ^ 6), mul_assoc]
      _ = A ^ 2 := hrel1p
  have hc_lt : 1 < C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
    rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num), one_pow,
      ← C.vg_mul_lt_mul_right_iff (pow_pos hr2_pos 2), one_mul, ht2_pow]
    exact (C.pow_lt_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)).mpr (hr2_lt.trans hA_gt)
  have hv := F.virial_eq
  have hdom : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ +
      C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ - Germ.const (C.c : ℂ)) =
      C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
    rw [show C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ +
        C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ - Germ.const (C.c : ℂ) =
      C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ +
        (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ - Germ.const (C.c : ℂ)) by ring]
    exact C.val_add_eq_left ((C.V.valuation.map_sub _ _).trans_lt
      (max_lt ht1_lt (C.val_c.symm ▸ hc_lt)))
  have hrhs_lt : C.v (-(∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p)) <
      C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
    rw [C.v.map_neg]; exact (C.virial_U_lt F.hp₀).trans hc_lt
  exact hrhs_lt.ne (hv ▸ hdom)

/-- Subcase 3B-large with `r₂ = a, ρ < a`: `fw q₁ q₂` dominates both `w`-eqs, forcing `v(u q₁ q₂) = 1`, contradicting `v(fz q₁ q₂) = A > a`. -/
lemma case_3B_large_rho_lt
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b)
    (hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b)
    {A : C.V.ValueGroup} (hA_gt : C.a < A)
    (hfz1 : C.v (C.fz F.q₁ pstar) = A) (hfz2 : C.v (C.fz F.q₂ pstar) = A)
    (hfz12 : C.v (C.fz F.q₁ F.q₂) = A)
    (hr2_a : C.v (C.z F.q₂ - C.z F.p₀) = C.a)
    (hρ_lt : C.v (C.z F.q₁ - C.z F.q₂) < C.a) : False := by
  set ρ := C.v (C.z F.q₁ - C.z F.q₂)
  have hρ_pos : 0 < ρ := C.val_z_sub_pos F.hq12
  have hA_pos : 0 < A := C.ha.trans hA_gt
  set B := C.v (C.fw F.q₁ F.q₂)
  have hrel12 : B ^ 6 * ρ ^ 8 = A ^ 2 := by
    have h := C.val_fz_fw_rel F.hq12; rw [hfz12] at h; exact h
  have hrel1p : C.v (C.fw F.q₁ pstar) ^ 6 * C.a ^ 8 = A ^ 2 := by
    have h := C.val_fz_fw_rel (F.q1_ne_p hpstarU); rw [F.r1_eq hpstarU, hfz1] at h; exact h
  have hrel2p : C.v (C.fw F.q₂ pstar) ^ 6 * C.a ^ 8 = A ^ 2 := by
    have h := C.val_fz_fw_rel (F.q2_ne_p hpstarU); rw [F.r2_eq hpstarU, hr2_a, hfz2] at h; exact h
  have hinv_a_lt_B : C.a⁻¹ < B := by
    rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num),
      ← C.vg_mul_lt_mul_right_iff (pow_pos hρ_pos 8), hrel12,
      ← C.vg_mul_lt_mul_right_iff (pow_pos C.ha 6)]
    rw [inv_pow, show (C.a ^ 6)⁻¹ * ρ ^ 8 * C.a ^ 6 = ((C.a ^ 6)⁻¹ * C.a ^ 6) * ρ ^ 8 by rw [mul_right_comm],
      inv_mul_cancel₀ (pow_pos C.ha 6).ne', one_mul]
    have hρ8 : ρ ^ 8 < C.a ^ 8 := (C.pow_lt_pow_iff (by norm_num)).mpr hρ_lt
    have hA2 : C.a ^ 2 < A ^ 2 := (C.pow_lt_pow_iff (by norm_num)).mpr hA_gt
    calc ρ ^ 8 < C.a ^ 8 := hρ8
      _ = C.a ^ 2 * C.a ^ 6 := pow_add C.a 2 6
      _ < A ^ 2 * C.a ^ 6 := C.vg_mul_lt_right hA2 (pow_pos C.ha 6)
  have hB_pos : 0 < B := (inv_pos.mpr C.ha).trans hinv_a_lt_B
  have hfw1p_lt : C.v (C.fw F.q₁ pstar) < B := by
    rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
    have hpos : 0 < C.v (C.fw F.q₁ pstar) ^ 6 := by
      by_contra h0; push Not at h0
      rw [le_antisymm h0 zero_le, zero_mul] at hrel1p
      exact (pow_pos hA_pos 2).ne hrel1p
    have h1 : C.v (C.fw F.q₁ pstar) ^ 6 * ρ ^ 8 < C.v (C.fw F.q₁ pstar) ^ 6 * C.a ^ 8 :=
      C.vg_mul_lt_left' ((C.pow_lt_pow_iff (by norm_num)).mpr hρ_lt) hpos
    rw [hrel1p, ← hrel12] at h1
    exact C.vg_lt_of_mul_right h1
  have hfw2p_lt : C.v (C.fw F.q₂ pstar) < B := by
    rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
    have hpos : 0 < C.v (C.fw F.q₂ pstar) ^ 6 := by
      by_contra h0; push Not at h0
      rw [le_antisymm h0 zero_le, zero_mul] at hrel2p
      exact (pow_pos hA_pos 2).ne hrel2p
    have h1 : C.v (C.fw F.q₂ pstar) ^ 6 * ρ ^ 8 < C.v (C.fw F.q₂ pstar) ^ 6 * C.a ^ 8 :=
      C.vg_mul_lt_left' ((C.pow_lt_pow_iff (by norm_num)).mpr hρ_lt) hpos
    rw [hrel2p, ← hrel12] at h1
    exact C.vg_lt_of_mul_right h1
  have hcl_fw1 : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) < B :=
    C.val_sum_lt (C.U.erase pstar) _ B hB_pos fun p hp =>
      (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))).trans hinv_a_lt_B
  have hcl_fw2 : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) < B :=
    C.val_sum_lt (C.U.erase pstar) _ B hB_pos fun p hp =>
      (C.val_clean_fw_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
        (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])).trans hinv_a_lt_B
  have herr1 : C.v (C.w F.q₁ - C.fw F.q₁ F.q₂) < B := by
    have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    rw [show C.w F.q₁ - C.fw F.q₁ F.q₂ = C.fw F.q₁ pstar + ∑ p ∈ C.U.erase pstar, C.fw F.q₁ p by
      linear_combination -h1]
    exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfw1p_lt hcl_fw1)
  have herr2 : C.v (C.w F.q₂ - C.fw F.q₂ F.q₁) < B := by
    have h2 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    rw [show C.w F.q₂ - C.fw F.q₂ F.q₁ = C.fw F.q₂ pstar + ∑ p ∈ C.U.erase pstar, C.fw F.q₂ p by
      linear_combination -h2]
    exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfw2p_lt hcl_fw2)
  have hw1_eq : C.v (C.w F.q₁) = B := by
    rw [show C.w F.q₁ = C.fw F.q₁ F.q₂ + (C.w F.q₁ - C.fw F.q₁ F.q₂) by ring]
    exact C.val_add_eq_left herr1
  have hsum_w : C.v (C.m F.q₁ * C.w F.q₁ + C.m F.q₂ * C.w F.q₂) < B := by
    have heq : C.m F.q₁ * C.w F.q₁ + C.m F.q₂ * C.w F.q₂ =
        C.m F.q₁ * (C.w F.q₁ - C.fw F.q₁ F.q₂) + C.m F.q₂ * (C.w F.q₂ - C.fw F.q₂ F.q₁) := by
      dsimp only [fw]; rw [C.hsym F.q₂ F.q₁]; ring
    rw [heq]
    exact (C.V.valuation.map_add _ _).trans_lt (max_lt
      (by rw [map_mul, C.val_m, one_mul]; exact herr1)
      (by rw [map_mul, C.val_m, one_mul]; exact herr2))
  have hw12_eq : C.v (C.w F.q₁ - C.w F.q₂) = B := by
    have h12val : C.v (C.m F.q₁ + C.m F.q₂) = 1 := by
      have heq : C.m F.q₁ + C.m F.q₂ = Germ.const (((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ)) := by
        dsimp only [m]; push_cast; rfl
      rw [heq]; exact C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
    have heq : C.m F.q₂ * (C.w F.q₁ - C.w F.q₂) =
        (C.m F.q₁ + C.m F.q₂) * C.w F.q₁ - (C.m F.q₁ * C.w F.q₁ + C.m F.q₂ * C.w F.q₂) := by ring
    have hv := congrArg C.v heq
    rw [map_mul, C.val_m, one_mul] at hv
    have hdom : C.v ((C.m F.q₁ + C.m F.q₂) * C.w F.q₁ -
        (C.m F.q₁ * C.w F.q₁ + C.m F.q₂ * C.w F.q₂)) = B := by
      have hl : C.v ((C.m F.q₁ + C.m F.q₂) * C.w F.q₁) = B := by
        rw [map_mul, h12val, one_mul, hw1_eq]
      exact (C.val_sub_eq_left (hl.symm ▸ hsum_w)).trans hl
    exact hv.trans hdom
  have hdiff_lt : C.v ((1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) * (C.w F.q₁ - C.w F.q₂)) < B := by
    have heq : (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) * (C.w F.q₁ - C.w F.q₂) =
        (C.w F.q₁ - C.fw F.q₁ F.q₂) - (C.w F.q₂ - C.fw F.q₂ F.q₁) := by
      dsimp only [fw]; rw [C.hsym F.q₂ F.q₁]; ring
    rw [heq]; exact (C.V.valuation.map_sub _ _).trans_lt (max_lt herr1 herr2)
  rw [map_mul, hw12_eq] at hdiff_lt
  have hfac_lt : C.v (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) < 1 :=
    C.vg_lt_of_mul_right (by simpa only [one_mul] using hdiff_lt)
  have hu3_eq : C.v (C.u F.q₁ F.q₂) = 1 := by
    have h12val : C.v (C.m F.q₁ + C.m F.q₂) = 1 := by
      have heq : C.m F.q₁ + C.m F.q₂ = Germ.const (((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ)) := by
        dsimp only [m]; push_cast; rfl
      rw [heq]; exact C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
    have heq : (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3 =
        1 - (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) := by ring
    have hv : C.v ((C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) = 1 := by
      rw [heq]; exact (C.val_sub_eq_left (by rw [map_one]; exact hfac_lt)).trans (map_one _)
    rw [map_mul, h12val, one_mul, map_pow] at hv
    exact (C.pow_eq_pow_iff (show (3 : ℕ) ≠ 0 by norm_num)).mp (hv.trans (one_pow 3).symm)
  have hfz12_eq_ρ : C.v (C.fz F.q₁ F.q₂) = ρ := by
    dsimp only [fz]; rw [map_mul, map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul, one_mul]
  exact (hρ_lt.trans hA_gt).ne (hfz12_eq_ρ.symm.trans hfz12)

/-- Subcase 3B-large with `r₂ = a, ρ = a`: reduces to `triple_zero_pot_contra` or `triple_borderline_contra`. -/
lemma case_3B_large_eq
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b)
    (hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b)
    {A : C.V.ValueGroup} (hA_gt : C.a < A)
    (hfz1 : C.v (C.fz F.q₁ pstar) = A) (hfz2 : C.v (C.fz F.q₂ pstar) = A)
    (hfz12 : C.v (C.fz F.q₁ F.q₂) = A)
    (hsum1 : C.v (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) ≤ C.a)
    (hsum2 : C.v (C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) ≤ C.a)
    (hr2_a : C.v (C.z F.q₂ - C.z F.p₀) = C.a)
    (hρ_a : C.v (C.z F.q₁ - C.z F.q₂) = C.a) : False := by
  have hq1p : F.q₁ ≠ pstar := F.q1_ne_p hpstarU
  have hq2p : F.q₂ ≠ pstar := F.q2_ne_p hpstarU
  have hz1p : C.v (C.z F.q₁ - C.z pstar) = C.a := F.r1_eq hpstarU
  have hz2p : C.v (C.z F.q₂ - C.z pstar) = C.a := by rw [F.r2_eq hpstarU, hr2_a]
  have hA_pos : 0 < A := C.ha.trans hA_gt
  set s := C.v (C.w F.q₁ - C.w F.q₂)
  have hs_pos : 0 < s := C.val_w_sub_pos F.hq12
  have hw1p_eq : C.v (C.w F.q₁ - C.w pstar) = s := by
    rw [← C.pow_eq_pow_iff (show (3 : ℕ) ≠ 0 by norm_num)]
    have h1 := C.val_fz_sq hq1p; rw [hfz1, hz1p] at h1
    have h3 := C.val_fz_sq F.hq12; rw [hfz12, hρ_a] at h3
    exact mul_left_cancel₀ (mul_pos (pow_pos hA_pos 2) C.ha).ne' (by simpa only [mul_assoc] using h1.trans h3.symm)
  have hw2p_eq : C.v (C.w F.q₂ - C.w pstar) = s := by
    rw [← C.pow_eq_pow_iff (show (3 : ℕ) ≠ 0 by norm_num)]
    have h2 := C.val_fz_sq hq2p; rw [hfz2, hz2p] at h2
    have h3 := C.val_fz_sq F.hq12; rw [hfz12, hρ_a] at h3
    exact mul_left_cancel₀ (mul_pos (pow_pos hA_pos 2) C.ha).ne' (by simpa only [mul_assoc] using h2.trans h3.symm)
  set Uv := C.v (C.u F.q₁ F.q₂)
  have hUv_pos : 0 < Uv := C.val_u_pos F.hq12
  have hu1_eq : C.v (C.u F.q₁ pstar) = Uv := by
    rw [← C.pow_eq_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
    have h1 := C.val_u_sq hq1p; rw [hz1p, hw1p_eq] at h1
    have h3 := C.val_u_sq F.hq12; rw [hρ_a] at h3
    exact mul_right_cancel₀ (mul_pos C.ha hs_pos).ne' (h1.trans h3.symm)
  have hu2_eq : C.v (C.u F.q₂ pstar) = Uv := by
    rw [← C.pow_eq_pow_iff (show (2 : ℕ) ≠ 0 by norm_num)]
    have h2 := C.val_u_sq hq2p; rw [hz2p, hw2p_eq] at h2
    have h3 := C.val_u_sq F.hq12; rw [hρ_a] at h3
    exact mul_right_cancel₀ (mul_pos C.ha hs_pos).ne' (h2.trans h3.symm)
  have hA_eq : A = Uv ^ 3 * C.a := by
    rw [← hfz12]; dsimp only [fz]
    rw [map_mul, map_mul, C.val_m, one_mul, map_pow, hρ_a]
  have hone_lt_Uv : 1 < Uv := by
    rw [← C.pow_lt_pow_iff (show (3 : ℕ) ≠ 0 by norm_num), one_pow,
      ← C.vg_mul_lt_mul_right_iff C.ha, one_mul, ← hA_eq]; exact hA_gt
  have has_lt_one : C.a * s < 1 := by
    have h3 := C.val_u_sq F.hq12; rw [hρ_a] at h3
    have h1 : 1 < Uv ^ 2 := one_lt_pow₀ hone_lt_Uv (by norm_num)
    calc C.a * s = 1 * (C.a * s) := (one_mul _).symm
      _ < Uv ^ 2 * (C.a * s) := C.vg_mul_lt_right h1 (mul_pos C.ha hs_pos)
      _ = 1 := h3
  set B := Uv ^ 3 * s
  have hB_pos : 0 < B := mul_pos (pow_pos hUv_pos 3) hs_pos
  have hfw1p_eq : C.v (C.fw F.q₁ pstar) = B := by
    dsimp only [fw]; rw [map_mul, map_mul, C.val_m, one_mul, map_pow, hu1_eq, hw1p_eq]
  have hfw2p_eq : C.v (C.fw F.q₂ pstar) = B := by
    dsimp only [fw]; rw [map_mul, map_mul, C.val_m, one_mul, map_pow, hu2_eq, hw2p_eq]
  have hfw12_eq : C.v (C.fw F.q₁ F.q₂) = B := by
    dsimp only [fw]; rw [map_mul, map_mul, C.val_m, one_mul, map_pow]
  have hs_lt_B : s < B := by
    calc s = 1 * s := (one_mul _).symm
      _ < Uv ^ 3 * s := C.vg_mul_lt_right (one_lt_pow₀ hone_lt_Uv (by norm_num)) hs_pos
  have hB_eq_Uv_div_a : B * C.a = Uv := by
    have h3 := C.val_u_sq F.hq12; rw [hρ_a] at h3
    calc B * C.a = Uv * (Uv ^ 2 * (C.a * s)) := by dsimp only [B]; rw [pow_succ' Uv 2, mul_assoc, mul_assoc, mul_comm s C.a]
      _ = Uv * 1 := by rw [h3]
      _ = Uv := mul_one _
  have hinv_a_lt_B : C.a⁻¹ < B := by
    rw [← C.vg_mul_lt_mul_right_iff C.ha, inv_mul_cancel₀ C.a_ne, hB_eq_Uv_div_a]; exact hone_lt_Uv
  have hcl_fw1 : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) < B :=
    C.val_sum_lt (C.U.erase pstar) _ B hB_pos fun p hp =>
      (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))).trans hinv_a_lt_B
  have hcl_fw2 : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) < B :=
    C.val_sum_lt (C.U.erase pstar) _ B hB_pos fun p hp =>
      (C.val_clean_fw_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
        (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])).trans hinv_a_lt_B
  have hw1_le_B : C.v (C.w F.q₁) ≤ B := by
    have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    rw [← h1]
    exact (C.V.valuation.map_add _ _).trans (max_le hfw12_eq.le
      ((C.V.valuation.map_add _ _).trans (max_le hfw1p_eq.le hcl_fw1.le)))
  have hw2_le_B : C.v (C.w F.q₂) ≤ B := by
    have h2 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    rw [← h2]
    exact (C.V.valuation.map_add _ _).trans (max_le (F.val_fw_q1_q2_eq.trans hfw12_eq).le
      ((C.V.valuation.map_add _ _).trans (max_le hfw2p_eq.le hcl_fw2.le)))
  have hγ_ne : C.u F.q₁ F.q₂ ≠ 0 := by
    intro h0; dsimp only [Uv] at hUv_pos; rw [h0, map_zero] at hUv_pos; exact lt_irrefl 0 hUv_pos
  have hvm := C.validMasses F.hq12 hq1p hq2p
  by_cases hmax_lt : max (C.v (C.w F.q₁)) (C.v (C.w F.q₂)) < B
  · -- Zero-potential triple! Rescale by α = z q₁ - z q₂, β = w q₁ - w q₂, γ = u q₁ q₂.
    have hw1_lt : C.v (C.w F.q₁) < B := (le_max_left _ _).trans_lt hmax_lt
    have hw2_lt : C.v (C.w F.q₂) < B := (le_max_right _ _).trans_lt hmax_lt
    set α : K := C.z F.q₁ - C.z F.q₂
    set β : K := C.w F.q₁ - C.w F.q₂
    set γ : K := C.u F.q₁ F.q₂
    have hα_ne : α ≠ 0 := by intro h0; rw [h0, map_zero] at hρ_a; exact C.a_ne hρ_a.symm
    have hβ_ne : β ≠ 0 := by intro h0; dsimp only [s] at hs_pos; change 0 < C.v β at hs_pos; rw [h0, map_zero] at hs_pos; exact lt_irrefl 0 hs_pos
    have hZ1v : C.v ((C.z F.q₁ - C.z pstar) / α) = 1 := by rw [map_div₀, hz1p, hρ_a, div_self C.a_ne]
    have hZ2v : C.v ((C.z F.q₂ - C.z pstar) / α) = 1 := by rw [map_div₀, hz2p, hρ_a, div_self C.a_ne]
    have hW1v : C.v ((C.w F.q₁ - C.w pstar) / β) = 1 := by rw [map_div₀, hw1p_eq, div_self hs_pos.ne']
    have hW2v : C.v ((C.w F.q₂ - C.w pstar) / β) = 1 := by rw [map_div₀, hw2p_eq, div_self hs_pos.ne']
    have hU1v : C.v (C.u F.q₁ pstar / γ) = 1 := by rw [map_div₀, hu1_eq, div_self hUv_pos.ne']
    have hU2v : C.v (C.u F.q₂ pstar / γ) = 1 := by rw [map_div₀, hu2_eq, div_self hUv_pos.ne']
    set Z₁ := C.res ((C.z F.q₁ - C.z pstar) / α) hZ1v.le
    set Z₂ := C.res ((C.z F.q₂ - C.z pstar) / α) hZ2v.le
    set W₁ := C.res ((C.w F.q₁ - C.w pstar) / β) hW1v.le
    set W₂ := C.res ((C.w F.q₂ - C.w pstar) / β) hW2v.le
    set U₁ := C.res (C.u F.q₁ pstar / γ) hU1v.le
    set U₂ := C.res (C.u F.q₂ pstar / γ) hU2v.le
    have hZsub : Z₁ - Z₂ = 1 := by
      have heq : (C.z F.q₁ - C.z pstar) / α - (C.z F.q₂ - C.z pstar) / α = 1 := by
        field_simp [hα_ne]; dsimp only [α]; ring
      rw [← C.res_sub hZ1v.le hZ2v.le (by rw [heq, map_one])]
      exact (C.res_congr heq _ (by rw [map_one])).trans (map_one _)
    have hd1 : U₁ ^ 2 * (Z₁ * W₁) = 1 := by
      have heq : (C.u F.q₁ pstar / γ) ^ 2 * (((C.z F.q₁ - C.z pstar) / α) * ((C.w F.q₁ - C.w pstar) / β)) = 1 := by
        have h1 := C.hdist F.q₁ pstar hq1p
        have h3 := C.hdist F.q₁ F.q₂ F.hq12
        field_simp [hα_ne, hβ_ne, hγ_ne]; dsimp only [α, β, γ]; linear_combination h1 - h3
      have h1 : C.v ((C.u F.q₁ pstar / γ) ^ 2 * (((C.z F.q₁ - C.z pstar) / α) * ((C.w F.q₁ - C.w pstar) / β))) ≤ 1 := by
        rw [heq, map_one]
      rw [← C.res_mul hZ1v.le hW1v.le (by rw [map_mul, hZ1v, hW1v, one_mul]),
        ← C.res_pow hU1v.le 2 (by rw [map_pow, hU1v, one_pow]),
        ← C.res_mul _ _ h1]
      exact (C.res_congr heq _ (by rw [map_one])).trans (map_one _)
    have hd2 : U₂ ^ 2 * (Z₂ * W₂) = 1 := by
      have heq : (C.u F.q₂ pstar / γ) ^ 2 * (((C.z F.q₂ - C.z pstar) / α) * ((C.w F.q₂ - C.w pstar) / β)) = 1 := by
        have h2 := C.hdist F.q₂ pstar hq2p
        have h3 := C.hdist F.q₁ F.q₂ F.hq12
        field_simp [hα_ne, hβ_ne, hγ_ne]; dsimp only [α, β, γ]; linear_combination h2 - h3
      have h1 : C.v ((C.u F.q₂ pstar / γ) ^ 2 * (((C.z F.q₂ - C.z pstar) / α) * ((C.w F.q₂ - C.w pstar) / β))) ≤ 1 := by
        rw [heq, map_one]
      rw [← C.res_mul hZ2v.le hW2v.le (by rw [map_mul, hZ2v, hW2v, one_mul]),
        ← C.res_pow hU2v.le 2 (by rw [map_pow, hU2v, one_pow]),
        ← C.res_mul _ _ h1]
      exact (C.res_congr heq _ (by rw [map_one])).trans (map_one _)
    have hF1 : C.ιR (mass C.μ pstar) * U₁ ^ 3 * Z₁ = -(C.ιR (mass C.μ F.q₂) * (1 : _) ^ 3 * 1) := by
      have hlt : C.v ((C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) / (γ ^ 3 * α)) < 1 := by
        rw [map_div₀, map_mul, map_pow, hρ_a, ← hA_eq, C.vg_div_lt_one hA_pos]
        exact hsum1.trans_lt hA_gt
      have heq : (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) / (γ ^ 3 * α) =
          C.m pstar * (C.u F.q₁ pstar / γ) ^ 3 * ((C.z F.q₁ - C.z pstar) / α) + C.m F.q₂ := by
        dsimp only [fz]; field_simp [hα_ne, hγ_ne]; dsimp only [α, γ]
      rw [heq] at hlt
      have ht1 : C.v (C.m pstar * (C.u F.q₁ pstar / γ) ^ 3 * ((C.z F.q₁ - C.z pstar) / α)) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, map_pow, hU1v, hZ1v, one_pow, one_mul, one_mul]
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_add _ _).trans (max_le ht1 (C.val_m _).le)) hlt
      rw [C.res_add ht1 (C.val_m _).le _, C.res_mul (by rw [map_mul, C.val_m, map_pow, hU1v, one_pow, one_mul]) hZ1v.le ht1,
        C.res_mul (C.val_m _).le (by rw [map_pow, hU1v, one_pow]) _,
        C.res_pow hU1v.le 3 _, C.res_constR, C.res_constR] at h0
      linear_combination h0
    have hF2 : C.ιR (mass C.μ pstar) * U₂ ^ 3 * Z₂ = C.ιR (mass C.μ F.q₁) * (1 : _) ^ 3 * 1 := by
      have hlt : C.v ((C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) / (γ ^ 3 * α)) < 1 := by
        rw [map_div₀, map_mul, map_pow, hρ_a, ← hA_eq, C.vg_div_lt_one hA_pos]
        exact hsum2.trans_lt hA_gt
      have heq : (C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) / (γ ^ 3 * α) =
          C.m pstar * (C.u F.q₂ pstar / γ) ^ 3 * ((C.z F.q₂ - C.z pstar) / α) - C.m F.q₁ := by
        dsimp only [fz]; rw [C.hsym F.q₂ F.q₁]; field_simp [hα_ne, hγ_ne]; dsimp only [α, γ]; ring
      rw [heq] at hlt
      have ht2 : C.v (C.m pstar * (C.u F.q₂ pstar / γ) ^ 3 * ((C.z F.q₂ - C.z pstar) / α)) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, map_pow, hU2v, hZ2v, one_pow, one_mul, one_mul]
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_sub _ _).trans (max_le ht2 (C.val_m _).le)) hlt
      rw [C.res_sub ht2 (C.val_m _).le _, C.res_mul (by rw [map_mul, C.val_m, map_pow, hU2v, one_pow, one_mul]) hZ2v.le ht2,
        C.res_mul (C.val_m _).le (by rw [map_pow, hU2v, one_pow]) _,
        C.res_pow hU2v.le 3 _, C.res_constR, C.res_constR] at h0
      linear_combination h0
    have hG1 : C.ιR (mass C.μ pstar) * U₁ ^ 3 * W₁ = -(C.ιR (mass C.μ F.q₂) * (1 : _) ^ 3 * 1) := by
      have hwsum1 : C.v (C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) < B := by
        have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
        rw [show C.fw F.q₁ pstar + C.fw F.q₁ F.q₂ = C.w F.q₁ - ∑ p ∈ C.U.erase pstar, C.fw F.q₁ p by
          linear_combination h1]
        exact (C.V.valuation.map_sub _ _).trans_lt (max_lt hw1_lt hcl_fw1)
      have hlt : C.v ((C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) / (γ ^ 3 * β)) < 1 := by
        rw [map_div₀, map_mul, map_pow, C.vg_div_lt_one hB_pos]; exact hwsum1
      have heq : (C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) / (γ ^ 3 * β) =
          C.m pstar * (C.u F.q₁ pstar / γ) ^ 3 * ((C.w F.q₁ - C.w pstar) / β) + C.m F.q₂ := by
        dsimp only [fw]; field_simp [hβ_ne, hγ_ne]; dsimp only [β, γ]
      rw [heq] at hlt
      have ht1 : C.v (C.m pstar * (C.u F.q₁ pstar / γ) ^ 3 * ((C.w F.q₁ - C.w pstar) / β)) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, map_pow, hU1v, hW1v, one_pow, one_mul, one_mul]
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_add _ _).trans (max_le ht1 (C.val_m _).le)) hlt
      rw [C.res_add ht1 (C.val_m _).le _, C.res_mul (by rw [map_mul, C.val_m, map_pow, hU1v, one_pow, one_mul]) hW1v.le ht1,
        C.res_mul (C.val_m _).le (by rw [map_pow, hU1v, one_pow]) _,
        C.res_pow hU1v.le 3 _, C.res_constR, C.res_constR] at h0
      linear_combination h0
    have hG2 : C.ιR (mass C.μ pstar) * U₂ ^ 3 * W₂ = C.ιR (mass C.μ F.q₁) * (1 : _) ^ 3 * 1 := by
      have hwsum2 : C.v (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁) < B := by
        have h2 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
        rw [show C.fw F.q₂ pstar + C.fw F.q₂ F.q₁ = C.w F.q₂ - ∑ p ∈ C.U.erase pstar, C.fw F.q₂ p by
          linear_combination h2]
        exact (C.V.valuation.map_sub _ _).trans_lt (max_lt hw2_lt hcl_fw2)
      have hlt : C.v ((C.fw F.q₂ pstar + C.fw F.q₂ F.q₁) / (γ ^ 3 * β)) < 1 := by
        rw [map_div₀, map_mul, map_pow, C.vg_div_lt_one hB_pos]; exact hwsum2
      have heq : (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁) / (γ ^ 3 * β) =
          C.m pstar * (C.u F.q₂ pstar / γ) ^ 3 * ((C.w F.q₂ - C.w pstar) / β) - C.m F.q₁ := by
        dsimp only [fw]; rw [C.hsym F.q₂ F.q₁]; field_simp [hβ_ne, hγ_ne]; dsimp only [β, γ]; ring
      rw [heq] at hlt
      have ht2 : C.v (C.m pstar * (C.u F.q₂ pstar / γ) ^ 3 * ((C.w F.q₂ - C.w pstar) / β)) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, map_pow, hU2v, hW2v, one_pow, one_mul, one_mul]
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_sub _ _).trans (max_le ht2 (C.val_m _).le)) hlt
      rw [C.res_sub ht2 (C.val_m _).le _, C.res_mul (by rw [map_mul, C.val_m, map_pow, hU2v, one_pow, one_mul]) hW2v.le ht2,
        C.res_mul (C.val_m _).le (by rw [map_pow, hU2v, one_pow]) _,
        C.res_pow hU2v.le 3 _, C.res_constR, C.res_constR] at h0
      linear_combination h0
    exact triple_zero_pot_contra C.ιR C.hμ hvm
      (C.res_ne_zero_of_eq hZ1v.le hZ1v) (C.res_ne_zero_of_eq hZ2v.le hZ2v) one_ne_zero
      (C.res_ne_zero_of_eq hW1v.le hW1v) (C.res_ne_zero_of_eq hW2v.le hW2v) one_ne_zero
      (C.res_ne_zero_of_eq hU1v.le hU1v) (C.res_ne_zero_of_eq hU2v.le hU2v) one_ne_zero
      hZsub hd1 hd2 (by ring) hF1 hF2 hG1 hG2
  · -- Borderline: `max (v(w q₁), v(w q₂)) = B`!
    push Not at hmax_lt
    have hmax_eq : max (C.v (C.w F.q₁)) (C.v (C.w F.q₂)) = B := le_antisymm (max_le hw1_le_B hw2_le_B) hmax_lt
    have hwp_eq : C.v (C.w pstar) = B := by
      rcases max_choice (C.v (C.w F.q₁)) (C.v (C.w F.q₂)) with h | h
      · have hw1B : C.v (C.w F.q₁) = B := h.symm.trans hmax_eq
        rw [show C.w pstar = C.w F.q₁ - (C.w F.q₁ - C.w pstar) by ring]
        exact (C.val_sub_eq_left (hw1B.symm ▸ (hw1p_eq.symm ▸ hs_lt_B))).trans hw1B
      · have hw2B : C.v (C.w F.q₂) = B := h.symm.trans hmax_eq
        rw [show C.w pstar = C.w F.q₂ - (C.w F.q₂ - C.w pstar) by ring]
        exact (C.val_sub_eq_left (hw2B.symm ▸ (hw2p_eq.symm ▸ hs_lt_B))).trans hw2B
    -- From virial_eq: a * B = Uv > 1, a * s < 1, forcing v(m₁(z q₁ - z p₀) + m₂(z q₂ - z p₀)) < a!
    have hlin_z_lt : C.v (C.m F.q₁ * (C.z F.q₁ - C.z pstar) + C.m F.q₂ * (C.z F.q₂ - C.z pstar)) < C.a := by
      have hv := F.virial_eq
      have heq : (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀)) * C.w pstar =
          Germ.const (C.c : ℂ) - ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p -
          C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * (C.w F.q₁ - C.w pstar) -
          C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * (C.w F.q₂ - C.w pstar) := by linear_combination hv
      have hprod_lt : C.v ((C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀)) * C.w pstar) < C.a * B := by
        rw [heq]
        have haB : 1 < C.a * B := by rw [mul_comm, hB_eq_Uv_div_a]; exact hone_lt_Uv
        have h1 : C.v (Germ.const (C.c : ℂ) - ∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) < C.a * B :=
          ((C.V.valuation.map_sub _ _).trans (max_le C.val_c.le (C.virial_U_lt F.hp₀).le)).trans_lt haB
        have h2 : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * (C.w F.q₁ - C.w pstar)) < C.a * B := by
          rw [map_mul, map_mul, C.val_m, one_mul, F.hr1, hw1p_eq]; exact has_lt_one.trans haB
        have h3 : C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * (C.w F.q₂ - C.w pstar)) < C.a * B := by
          rw [map_mul, map_mul, C.val_m, one_mul, hr2_a, hw2p_eq]; exact has_lt_one.trans haB
        exact (C.V.valuation.map_sub _ _).trans_lt (max_lt
          ((C.V.valuation.map_sub _ _).trans_lt (max_lt h1 h2)) h3)
      rw [map_mul, hwp_eq] at hprod_lt
      have h0_lt : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀)) < C.a :=
        C.vg_lt_of_mul_right hprod_lt
      have hshift : C.m F.q₁ * (C.z F.q₁ - C.z pstar) + C.m F.q₂ * (C.z F.q₂ - C.z pstar) =
          (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀)) -
          (C.m F.q₁ + C.m F.q₂) * (C.z pstar - C.z F.p₀) := by ring
      rw [hshift]
      have hdiff_lt : C.v ((C.m F.q₁ + C.m F.q₂) * (C.z pstar - C.z F.p₀)) < C.a := by
        have h12val : C.v (C.m F.q₁ + C.m F.q₂) = 1 := by
          have heq' : C.m F.q₁ + C.m F.q₂ = Germ.const (((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ)) := by
            dsimp only [m]; push_cast; rfl
          rw [heq']; exact C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
        rw [map_mul, h12val, one_mul]; exact (C.hcl pstar hpstarU F.p₀ F.hp₀).trans_lt C.eps_lt_a
      exact (C.V.valuation.map_sub _ _).trans_lt (max_lt h0_lt hdiff_lt)
    -- Anchor α := z q₁ - z pstar (val a), γ := u q₁ q₂ (val Uv).
    set α : K := C.z F.q₁ - C.z pstar
    set γ : K := C.u F.q₁ F.q₂
    have hα_ne : α ≠ 0 := by intro h0; rw [h0, map_zero] at hz1p; exact C.a_ne hz1p.symm
    have hZ2v : C.v ((C.z F.q₂ - C.z pstar) / α) = 1 := by rw [map_div₀, hz2p, hz1p, div_self C.a_ne]
    have hZ3v : C.v ((C.z F.q₁ - C.z F.q₂) / α) = 1 := by rw [map_div₀, hρ_a, hz1p, div_self C.a_ne]
    have hU1v : C.v (C.u F.q₁ pstar / γ) = 1 := by rw [map_div₀, hu1_eq, div_self hUv_pos.ne']
    have hU2v : C.v (C.u F.q₂ pstar / γ) = 1 := by rw [map_div₀, hu2_eq, div_self hUv_pos.ne']
    set Z₂ := C.res ((C.z F.q₂ - C.z pstar) / α) hZ2v.le
    set Z₃ := C.res ((C.z F.q₁ - C.z F.q₂) / α) hZ3v.le
    set U₁ := C.res (C.u F.q₁ pstar / γ) hU1v.le
    set U₂ := C.res (C.u F.q₂ pstar / γ) hU2v.le
    have hi1 : C.ιR (mass C.μ F.q₁) ≠ 0 := by rw [← map_zero C.ιR]; exact C.ιR_injective.ne (C.mass_pos F.q₁).ne'
    have hi2 : C.ιR (mass C.μ F.q₂) ≠ 0 := by rw [← map_zero C.ιR]; exact C.ιR_injective.ne (C.mass_pos F.q₂).ne'
    have hZ2_eq : C.ιR (mass C.μ F.q₂) * Z₂ = -(C.ιR (mass C.μ F.q₁)) := by
      have hlt : C.v ((C.m F.q₁ * α + C.m F.q₂ * (C.z F.q₂ - C.z pstar)) / α) < 1 := by
        rw [map_div₀, hz1p, C.vg_div_lt_one C.ha]; exact hlin_z_lt
      have heq : (C.m F.q₁ * α + C.m F.q₂ * (C.z F.q₂ - C.z pstar)) / α =
          C.m F.q₁ + C.m F.q₂ * ((C.z F.q₂ - C.z pstar) / α) := by field_simp [hα_ne]
      rw [heq] at hlt
      have ht2 : C.v (C.m F.q₂ * ((C.z F.q₂ - C.z pstar) / α)) ≤ 1 := by rw [map_mul, C.val_m, hZ2v, one_mul]
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_add _ _).trans (max_le (C.val_m _).le ht2)) hlt
      rw [C.res_add (C.val_m _).le ht2 _, C.res_mul (C.val_m _).le hZ2v.le ht2,
        C.res_constR, C.res_constR] at h0
      linear_combination h0
    have hZ3_eq : Z₃ = 1 - Z₂ := by
      have heq : (C.z F.q₁ - C.z F.q₂) / α = 1 - (C.z F.q₂ - C.z pstar) / α := by
        field_simp [hα_ne]; dsimp only [α]; ring
      dsimp only [Z₃, Z₂]
      rw [C.res_congr heq hZ3v.le (by rw [← heq]; exact hZ3v.le),
        C.res_sub (by rw [map_one]) hZ2v.le (by rw [← heq]; exact hZ3v.le), C.res_one]
    have hm2Z3 : C.ιR (mass C.μ F.q₂) * Z₃ = C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) := by
      rw [hZ3_eq, map_add]; linear_combination -hZ2_eq
    have hcube1 : C.ιR (mass C.μ pstar) * U₁ ^ 3 = -(C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) * (1 : _) ^ 3) := by
      have hlt : C.v ((C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) / (γ ^ 3 * α)) < 1 := by
        rw [map_div₀, map_mul, map_pow, hz1p, ← hA_eq, C.vg_div_lt_one hA_pos]
        exact hsum1.trans_lt hA_gt
      have heq : (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂) / (γ ^ 3 * α) =
          C.m pstar * (C.u F.q₁ pstar / γ) ^ 3 + C.m F.q₂ * ((C.z F.q₁ - C.z F.q₂) / α) := by
        dsimp only [fz]; field_simp [hα_ne, hγ_ne]; dsimp only [α, γ]; ring
      rw [heq] at hlt
      have ht1 : C.v (C.m pstar * (C.u F.q₁ pstar / γ) ^ 3) ≤ 1 := by rw [map_mul, C.val_m, map_pow, hU1v, one_pow, one_mul]
      have ht2 : C.v (C.m F.q₂ * ((C.z F.q₁ - C.z F.q₂) / α)) ≤ 1 := by rw [map_mul, C.val_m, hZ3v, one_mul]
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_add _ _).trans (max_le ht1 ht2)) hlt
      rw [C.res_add ht1 ht2 _, C.res_mul (C.val_m _).le (by rw [map_pow, hU1v, one_pow]) ht1,
        C.res_pow hU1v.le 3 _, C.res_mul (C.val_m _).le hZ3v.le ht2, C.res_constR, C.res_constR] at h0
      linear_combination h0 - hm2Z3
    have hcube2 : C.ιR (mass C.μ pstar) * U₂ ^ 3 = -(C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) * (1 : _) ^ 3) := by
      have hlt : C.v ((C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) / (γ ^ 3 * α)) < 1 := by
        rw [map_div₀, map_mul, map_pow, hz1p, ← hA_eq, C.vg_div_lt_one hA_pos]
        exact hsum2.trans_lt hA_gt
      have heq : (C.fz F.q₂ pstar + C.fz F.q₂ F.q₁) / (γ ^ 3 * α) =
          C.m pstar * (C.u F.q₂ pstar / γ) ^ 3 * ((C.z F.q₂ - C.z pstar) / α) -
          C.m F.q₁ * ((C.z F.q₁ - C.z F.q₂) / α) := by
        dsimp only [fz]; rw [C.hsym F.q₂ F.q₁]; field_simp [hα_ne, hγ_ne]; dsimp only [α, γ]; ring
      rw [heq] at hlt
      have ht1 : C.v (C.m pstar * (C.u F.q₂ pstar / γ) ^ 3 * ((C.z F.q₂ - C.z pstar) / α)) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, map_pow, hU2v, hZ2v, one_pow, one_mul, one_mul]
      have ht2 : C.v (C.m F.q₁ * ((C.z F.q₁ - C.z F.q₂) / α)) ≤ 1 := by rw [map_mul, C.val_m, hZ3v, one_mul]
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_sub _ _).trans (max_le ht1 ht2)) hlt
      rw [C.res_sub ht1 ht2 _, C.res_mul (by rw [map_mul, C.val_m, map_pow, hU2v, one_pow, one_mul]) hZ2v.le ht1,
        C.res_mul (C.val_m _).le (by rw [map_pow, hU2v, one_pow]) _,
        C.res_pow hU2v.le 3 _, C.res_mul (C.val_m _).le hZ3v.le ht2, C.res_constR, C.res_constR] at h0
      have hm1 : C.ιR (mass C.μ F.q₁) * (C.ιR (mass C.μ pstar) * U₂ ^ 3 + C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂)) = 0 := by
        linear_combination -C.ιR (mass C.μ F.q₂) * h0 + C.ιR (mass C.μ pstar) * U₂ ^ 3 * hZ2_eq -
          C.ιR (mass C.μ F.q₁) * hm2Z3
      have hsum0 := (mul_eq_zero.mp hm1).resolve_left hi1
      linear_combination hsum0
    -- Linear equation from `w q₁ - w q₂ = o(B)` using `fw i j = m_j * u i j / (z i - z j)`!
    have hlin : C.ιR (mass C.μ pstar) * (C.ιR (mass C.μ F.q₁) * U₁ + C.ιR (mass C.μ F.q₂) * U₂) =
        -(C.ιR (mass C.μ F.q₁) * C.ιR (mass C.μ F.q₂) * 1) := by
      have hdiff_lt : C.v ((C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) - (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁)) < B := by
        have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
        have h2 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
        have heq : (C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) - (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁) =
            (C.w F.q₁ - C.w F.q₂) - ∑ p ∈ C.U.erase pstar, C.fw F.q₁ p +
            ∑ p ∈ C.U.erase pstar, C.fw F.q₂ p := by linear_combination h1 - h2
        rw [heq]
        exact (C.V.valuation.map_add _ _).trans_lt (max_lt
          ((C.V.valuation.map_sub _ _).trans_lt (max_lt hs_lt_B hcl_fw1)) hcl_fw2)
      have hlt : C.v (((C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) - (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁)) * (α / γ)) < 1 := by
        rw [map_mul, map_div₀, hz1p, show C.v ((C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) -
            (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁)) * (C.a / Uv) =
            C.v ((C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) - (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁)) * C.a / Uv by
          rw [mul_div_assoc], C.vg_div_lt_one hUv_pos, ← hB_eq_Uv_div_a]
        exact C.vg_mul_lt_right hdiff_lt C.ha
      have hfw_id : ∀ i j, i ≠ j → C.fw i j = C.m j * C.u i j / (C.z i - C.z j) := by
        intro i j hij
        have hdz : C.z i - C.z j ≠ 0 := by
          intro h0; have := C.val_z_sub_pos hij; rw [h0, map_zero] at this; exact lt_irrefl 0 this
        dsimp only [fw]; field_simp [hdz]
        have hd := C.hdist i j hij
        linear_combination C.m j * C.u i j * hd
      have hz2p_ne : C.z F.q₂ - C.z pstar ≠ 0 := by intro h0; rw [h0, map_zero] at hz2p; exact C.a_ne hz2p.symm
      have hz12_ne : C.z F.q₁ - C.z F.q₂ ≠ 0 := by intro h0; rw [h0, map_zero] at hρ_a; exact C.a_ne hρ_a.symm
      have heq : ((C.fw F.q₁ pstar + C.fw F.q₁ F.q₂) - (C.fw F.q₂ pstar + C.fw F.q₂ F.q₁)) * (α / γ) =
          C.m pstar * (C.u F.q₁ pstar / γ) -
          C.m pstar * (C.u F.q₂ pstar / γ) / ((C.z F.q₂ - C.z pstar) / α) +
          (C.m F.q₁ + C.m F.q₂) / ((C.z F.q₁ - C.z F.q₂) / α) := by
        rw [hfw_id F.q₁ pstar hq1p, hfw_id F.q₁ F.q₂ F.hq12, hfw_id F.q₂ pstar hq2p,
          hfw_id F.q₂ F.q₁ F.hq12.symm, C.hsym F.q₂ F.q₁]
        have hz21_ne : C.z F.q₂ - C.z F.q₁ ≠ 0 := by
          intro h0; exact hz12_ne (by linear_combination -h0)
        have hz1p_ne : C.z F.q₁ - C.z pstar ≠ 0 := hα_ne
        field_simp [hα_ne, hz1p_ne, hz2p_ne, hz12_ne, hz21_ne, hγ_ne]; dsimp only [α, γ]; ring
      rw [heq] at hlt
      have ht1 : C.v (C.m pstar * (C.u F.q₁ pstar / γ)) ≤ 1 := by rw [map_mul, C.val_m, hU1v, one_mul]
      have ht2 : C.v (C.m pstar * (C.u F.q₂ pstar / γ) / ((C.z F.q₂ - C.z pstar) / α)) ≤ 1 := by
        rw [map_div₀, map_mul, C.val_m, hU2v, hZ2v, one_mul, div_one]
      have h12val : C.v (C.m F.q₁ + C.m F.q₂) = 1 := by
        have heq' : C.m F.q₁ + C.m F.q₂ = Germ.const (((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ)) := by
          dsimp only [m]; push_cast; rfl
        rw [heq']; exact C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
      have ht3 : C.v ((C.m F.q₁ + C.m F.q₂) / ((C.z F.q₁ - C.z F.q₂) / α)) ≤ 1 := by
        rw [map_div₀, h12val, hZ3v, div_one]
      have h12 : C.v (C.m pstar * (C.u F.q₁ pstar / γ) -
          C.m pstar * (C.u F.q₂ pstar / γ) / ((C.z F.q₂ - C.z pstar) / α)) ≤ 1 :=
        (C.V.valuation.map_sub _ _).trans (max_le ht1 ht2)
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_add _ _).trans (max_le h12 ht3)) hlt
      rw [C.res_add h12 ht3 _, C.res_sub ht1 ht2 h12,
        C.res_mul (C.val_m _).le hU1v.le ht1,
        C.res_div (by rw [map_mul, C.val_m, hU2v, one_mul]) hZ2v ht2,
        C.res_mul (C.val_m _).le hU2v.le _,
        C.res_div h12val.le hZ3v ht3,
        C.res_add (C.val_m _).le (C.val_m _).le h12val.le,
        C.res_constR, C.res_constR, C.res_constR] at h0
      have hZ2_ne : Z₂ ≠ 0 := C.res_ne_zero_of_eq hZ2v.le hZ2v
      have hZ3_ne : Z₃ ≠ 0 := C.res_ne_zero_of_eq hZ3v.le hZ3v
      have hclr : C.ιR (mass C.μ pstar) * U₁ * Z₂ * Z₃ -
          C.ιR (mass C.μ pstar) * U₂ * Z₃ +
          (C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂)) * Z₂ = 0 := by
        have hmul0 := congrArg (· * (Z₂ * Z₃)) h0
        rw [zero_mul] at hmul0
        dsimp only [Z₂, Z₃] at hZ2_ne hZ3_ne hmul0 ⊢
        field_simp [hZ2_ne, hZ3_ne] at hmul0
        linear_combination hmul0
      have hm12_ne : C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) ≠ 0 := by
        rw [← map_zero C.ιR]; exact C.ιR_injective.ne (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
      have hmul : C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) *
          (C.ιR (mass C.μ pstar) * (C.ιR (mass C.μ F.q₁) * U₁ + C.ιR (mass C.μ F.q₂) * U₂) +
            C.ιR (mass C.μ F.q₁) * C.ιR (mass C.μ F.q₂)) = 0 := by
        have hZ2' : C.ιR (mass C.μ F.q₂) * Z₂ = -(C.ιR (mass C.μ F.q₁)) := hZ2_eq
        have hZ3' : C.ιR (mass C.μ F.q₂) * Z₃ = C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂) := by
          simpa only [map_add] using hm2Z3
        rw [map_add]
        linear_combination -(C.ιR (mass C.μ F.q₂) ^ 2 * hclr) +
          C.ιR (mass C.μ pstar) * U₁ * (C.ιR (mass C.μ F.q₂) * Z₃) * hZ2' -
          C.ιR (mass C.μ pstar) * U₁ * C.ιR (mass C.μ F.q₁) * hZ3' -
          C.ιR (mass C.μ pstar) * U₂ * C.ιR (mass C.μ F.q₂) * hZ3' +
          (C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂)) * C.ιR (mass C.μ F.q₂) * hZ2'
      have hfin := (mul_eq_zero.mp hmul).resolve_left hm12_ne
      linear_combination hfin
    exact triple_borderline_contra C.ιR C.hμ hvm one_ne_zero hcube1 hcube2 hlin

/-- Subcase 3B-large master dispatcher (`a < A`). -/
lemma case_3B_large (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hcl1 : C.v (C.w F.q₁ - C.w pstar) < C.b) (hcl2 : C.v (C.w F.q₂ - C.w pstar) < C.b)
    (hA_gt : C.a < max (C.v (C.fz F.q₁ pstar)) (max (C.v (C.fz F.q₂ pstar)) (C.v (C.fz F.q₁ F.q₂)))) : False := by
  have hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b := by
    intro p hp; refine le_antisymm (C.val_w_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    exact Finset.ne_of_mem_erase hp (C.unique_w_close (Finset.mem_of_mem_erase hp) hpstarU hlt hcl1)
  have hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b := by
    intro p hp; refine le_antisymm (C.val_w_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    exact Finset.ne_of_mem_erase hp (C.unique_w_close (Finset.mem_of_mem_erase hp) hpstarU hlt hcl2)
  obtain ⟨hfz1, hfz2, hfz12, hsum1, hsum2⟩ :=
    F.case_3B_large_vals hr2_big hpstarU hclean1 hclean2 hA_gt
  rcases lt_or_eq_of_le F.hr2 with hr2_lt | hr2_a
  · exact F.case_3B_large_r2_lt hr2_big hpstarU hclean1 hclean2 hA_gt hfz1 hfz2 hfz12 hr2_lt
  · rcases lt_or_eq_of_le (C.val_z_sub_le F.q₁ F.q₂) with hρ_lt | hρ_a
    · exact F.case_3B_large_rho_lt hpstarU hclean1 hclean2 hA_gt hfz1 hfz2 hfz12 hr2_a hρ_lt
    · exact F.case_3B_large_eq hpstarU hclean1 hclean2 hA_gt hfz1 hfz2 hfz12 hsum1 hsum2 hr2_a hρ_a

/-- Subcase 3B-small with `r₂ < a`: either `fw q₂ pstar` dominates virial, or `u₃³ = 1/(5+μ)` and `three_cube_contradiction` closes with `x₂ = 0`. -/
lemma case_3B_small_r2_lt (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b)
    (hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b)
    (hfz1_le : C.v (C.fz F.q₁ pstar) ≤ C.a) (hfz2_le : C.v (C.fz F.q₂ pstar) ≤ C.a)
    (hfz12_le : C.v (C.fz F.q₁ F.q₂) ≤ C.a)
    (hr2_lt : C.v (C.z F.q₂ - C.z F.p₀) < C.a) : False := by
  set r₂ := C.v (C.z F.q₂ - C.z F.p₀)
  have hr2_pos : 0 < r₂ := C.val_z_sub_pos (F.q2_ne_p F.hp₀)
  have hq1p : F.q₁ ≠ pstar := F.q1_ne_p hpstarU
  have hq2p : F.q₂ ≠ pstar := F.q2_ne_p hpstarU
  obtain ⟨hzp0_a, hzq2_a, hz12_a, hzq1_a⟩ := F.r2_lt_a_vals hr2_lt
  have hz21_a : C.v (C.z F.q₂ - C.z F.q₁) = C.a := by
    rw [show C.z F.q₂ - C.z F.q₁ = -(C.z F.q₁ - C.z F.q₂) by ring, C.v.map_neg]; exact hz12_a
  have hu1_le : C.v (C.u F.q₁ pstar) ≤ 1 := C.val_u_le_one_of_fz_le_a hq1p (F.r1_eq hpstarU) hfz1_le
  have hu3_le : C.v (C.u F.q₁ F.q₂) ≤ 1 := C.val_u_le_one_of_fz_le_a F.hq12 hz12_a hfz12_le
  have hfw1p_le : C.v (C.fw F.q₁ pstar) ≤ C.a⁻¹ := C.val_fw_le_inv_a_of_u_le_one hq1p (F.r1_eq hpstarU) hu1_le
  have hfw12_le : C.v (C.fw F.q₁ F.q₂) ≤ C.a⁻¹ := C.val_fw_le_inv_a_of_u_le_one F.hq12 hz12_a hu3_le
  have hcl_fw1_lt : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) < C.a⁻¹ :=
    C.val_sum_lt (C.U.erase pstar) _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
      C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
  have hw1_le : C.v (C.w F.q₁) ≤ C.a⁻¹ := by
    have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    rw [← h1]
    exact (C.V.valuation.map_add _ _).trans (max_le hfw12_le
      ((C.V.valuation.map_add _ _).trans (max_le hfw1p_le hcl_fw1_lt.le)))
  rcases lt_or_eq_of_le hfz2_le with hfz2_lt | hfz2_eq
  · -- `v(fz q₂ pstar) < a`: `fz q₂ q₁` balances `z q₂`!
    have hcl_fz1 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) < C.a :=
      C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
        C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
          (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
    have hcl_fz2 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) < C.a :=
      C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
        C.val_clean_fz_lt (F.q2_ne_p (Finset.mem_of_mem_erase hp))
          (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp)]; exact hr2_big)
    have h5val : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ)) = 1 := C.val_constR (by linarith [C.hμ])
    have hcom_lt : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.q₂) + Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₂) < C.a := by
      have heq : C.m F.q₁ * (C.z F.q₁ - C.z F.q₂) + Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₂ =
          (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) +
            Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.p₀) +
          (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁ - C.m F.q₂) * (C.z F.q₂ - C.z F.p₀) := by ring
      rw [heq, F.com_eq]
      have hMU_val : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁ - C.m F.q₂) = 1 := by
        have h1 : Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁ - C.m F.q₂ =
            Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) := by
          dsimp only [m]; push_cast; rfl
        rw [h1]; exact C.val_constR F.MU_pos.ne'
      exact (C.V.valuation.map_add _ _).trans_lt (max_lt
        (by rw [C.v.map_neg]; exact F.U_zerr_lt)
        (by rw [map_mul, hMU_val, one_mul]; exact hr2_lt))
    -- From fz_q2_eq: `fz q₂ q₁ - z q₂` has val < a!
    have hfz21_eq_z2 : C.v (C.fz F.q₂ F.q₁ - C.z F.q₂) < C.a := by
      have h2 := F.fz_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
      rw [show C.fz F.q₂ F.q₁ - C.z F.q₂ = -(C.fz F.q₂ pstar + ∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) by
        linear_combination h2, C.v.map_neg]
      exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfz2_lt hcl_fz2)
    -- Combine hfz21_eq_z2 and hcom_lt: `(5 + μ) * fz q₂ q₁ + m₁ * (z q₁ - z q₂) = m₁ * (1 - (5 + μ) u₃³) * (z q₁ - z q₂) = o(a)`!
    have hu3_cube_lt : C.v (1 - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3) < 1 := by
      have heq : C.m F.q₁ * (1 - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3) * (C.z F.q₁ - C.z F.q₂) =
          (C.m F.q₁ * (C.z F.q₁ - C.z F.q₂) + Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₂) +
          Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₂ F.q₁ - C.z F.q₂) := by
        dsimp only [fz]; rw [C.hsym F.q₂ F.q₁]; ring
      have hlt : C.v (C.m F.q₁ * (1 - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3) * (C.z F.q₁ - C.z F.q₂)) < C.a := by
        rw [heq]; exact (C.V.valuation.map_add _ _).trans_lt
          (max_lt hcom_lt (by rw [map_mul, h5val, one_mul]; exact hfz21_eq_z2))
      rw [map_mul, map_mul, C.val_m, one_mul, hz12_a] at hlt
      exact C.vg_lt_of_mul_right (by simpa only [one_mul] using hlt)
    have hu3_eq : C.v (C.u F.q₁ F.q₂) = 1 := by
      have heq : Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3 =
          1 - (1 - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3) := by ring
      have hv : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3) = 1 := by
        rw [heq]; exact (C.val_sub_eq_left (by rw [map_one]; exact hu3_cube_lt)).trans (map_one _)
      rw [map_mul, h5val, one_mul, map_pow] at hv
      exact (C.pow_eq_pow_iff (show (3 : ℕ) ≠ 0 by norm_num)).mp (hv.trans (one_pow 3).symm)
    have hu3_cube : C.res (C.u F.q₁ F.q₂) hu3_le ^ 3 = C.ιR (1 / (5 + C.μ)) := by
      have h5ne : C.ιR (5 + C.μ) ≠ 0 := by rw [← map_zero C.ιR]; exact C.ιR_injective.ne (by linarith [C.hμ])
      have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_sub _ _).trans
        (max_le (by rw [map_one]) (by rw [map_mul, h5val, map_pow, hu3_eq, one_pow, one_mul]))) hu3_cube_lt
      rw [C.res_sub (by rw [map_one]) (by rw [map_mul, h5val, map_pow, hu3_eq, one_pow, one_mul]) _,
        C.res_one, C.res_mul h5val.le (by rw [map_pow, hu3_eq, one_pow]) _,
        C.res_pow hu3_le 3 _, C.res_constR] at h0
      rw [map_div₀, map_one]; apply eq_div_of_mul_eq h5ne; linear_combination -h0
    -- From hu3_eq: `v(w q₁ - w q₂) = a⁻¹`, hence `v(w q₂) ≤ a⁻¹`, hence `m₂(z q₂ - z p₀) w q₂ = o(1)`!
    have hw12_eq : C.v (C.w F.q₁ - C.w F.q₂) = C.a⁻¹ := by
      have hd := C.val_u_sq F.hq12; rw [hu3_eq, one_pow, one_mul, hz12_a] at hd
      exact mul_left_cancel₀ C.a_ne (hd.trans (mul_inv_cancel₀ C.a_ne).symm)
    have hw2_le : C.v (C.w F.q₂) ≤ C.a⁻¹ := by
      rw [show C.w F.q₂ = C.w F.q₁ - (C.w F.q₁ - C.w F.q₂) by ring]
      exact (C.V.valuation.map_sub _ _).trans (max_le hw1_le hw12_eq.le)
    have ht2_lt : C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) < 1 := by
      rw [map_mul, map_mul, C.val_m, one_mul]
      calc r₂ * C.v (C.w F.q₂) ≤ r₂ * C.a⁻¹ := C.vg_mul_le_left' hw2_le _
        _ < C.a * C.a⁻¹ := C.vg_mul_lt_right hr2_lt (inv_pos.mpr C.ha)
        _ = 1 := mul_inv_cancel₀ C.a_ne
    -- From fz_q1_eq: `m_p u₁³ ≡ (5 + μ - m₁ - m₂)/(5 + μ)`!
    have hu1_cube : C.res (C.u F.q₁ pstar) hu1_le ^ 3 =
        C.ιR ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂) / (mass C.μ pstar * (5 + C.μ))) := by
      have h1 := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
      have hfz1_diff : C.v (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂ - C.z F.q₁) < C.a := by
        rw [show C.fz F.q₁ pstar + C.fz F.q₁ F.q₂ - C.z F.q₁ = -(∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) by
          linear_combination h1, C.v.map_neg]; exact hcl_fz1
      have h5z1 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ -
          (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁) * (C.z F.q₁ - C.z F.q₂)) < C.a := by
        have heq : Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ -
            (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁) * (C.z F.q₁ - C.z F.q₂) =
            C.m F.q₁ * (C.z F.q₁ - C.z F.q₂) + Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₂ := by ring
        rw [heq]; exact hcom_lt
      have hcomb_lt : C.v ((Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 -
          (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁ - C.m F.q₂)) * (C.z F.q₁ - C.z F.q₂)) < C.a := by
        have heq : (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 -
            (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁ - C.m F.q₂)) * (C.z F.q₁ - C.z F.q₂) =
            Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂ - C.z F.q₁) +
            (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ -
              (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁) * (C.z F.q₁ - C.z F.q₂)) +
            C.m F.q₂ * (1 - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3) * (C.z F.q₁ - C.z F.q₂) -
            Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 * (C.z F.q₂ - C.z pstar) := by
          dsimp only [fz]; ring
        rw [heq]
        have he1 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₁ pstar + C.fz F.q₁ F.q₂ - C.z F.q₁)) < C.a := by
          rw [map_mul, h5val, one_mul]; exact hfz1_diff
        have he3 : C.v (C.m F.q₂ * (1 - Germ.const ((5 + C.μ : ℝ) : ℂ) * C.u F.q₁ F.q₂ ^ 3) * (C.z F.q₁ - C.z F.q₂)) < C.a := by
          rw [map_mul, map_mul, C.val_m, one_mul, hz12_a]
          exact (C.vg_mul_lt_right hu3_cube_lt C.ha).trans_eq (one_mul _)
        have he4 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 * (C.z F.q₂ - C.z pstar)) < C.a := by
          rw [map_mul, map_mul, map_mul, h5val, C.val_m, one_mul, one_mul, map_pow, F.r2_eq hpstarU]
          exact (C.vg_mul_le_right' (pow_le_one' hu1_le 3) _).trans_lt (by simpa only [one_mul] using hr2_lt)
        exact (C.V.valuation.map_sub _ _).trans_lt (max_lt
          ((C.V.valuation.map_add _ _).trans_lt (max_lt
            ((C.V.valuation.map_add _ _).trans_lt (max_lt he1 h5z1)) he3)) he4)
      rw [map_mul, hz12_a] at hcomb_lt
      have hsub_lt : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 -
          (Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁ - C.m F.q₂)) < 1 :=
        C.vg_lt_of_mul_right (by simpa only [one_mul] using hcomb_lt)
      have hMU_eq : Germ.const ((5 + C.μ : ℝ) : ℂ) - C.m F.q₁ - C.m F.q₂ =
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) := by
        dsimp only [m]; push_cast; rfl
      rw [hMU_eq] at hsub_lt
      have hl : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3) ≤ 1 := by
        rw [map_mul, map_mul, h5val, C.val_m, one_mul, one_mul, map_pow]; exact pow_le_one' hu1_le 3
      have hr : C.v (Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) ≤ 1 :=
        (C.V.valuation_le_one_iff _).mpr (C.hv _)
      have hres := C.res_eq_of_sub_lt hl hr hsub_lt
      rw [C.res_mul (by rw [map_mul, h5val, C.val_m, one_mul]) (by rw [map_pow]; exact pow_le_one' hu1_le 3) hl,
        C.res_mul h5val.le (C.val_m _).le _, C.res_pow hu1_le 3 _,
        C.res_constR, C.res_constR, C.res_constR] at hres
      have hden_ne : C.ιR (mass C.μ pstar * (5 + C.μ)) ≠ 0 := by
        rw [← map_zero C.ιR]; exact C.ιR_injective.ne (mul_pos (C.mass_pos pstar) (by linarith [C.hμ])).ne'
      rw [map_div₀]; apply eq_div_of_mul_eq hden_ne
      rw [map_mul]; linear_combination hres
    -- Virial residue: `c ≡ m₁ m₂ u₃ + m₁ m_p u₁ + m₂ m_p * 0 (mod < 1)`!
    have hc_res : C.ιR C.c = C.ιR (mass C.μ F.q₁ * mass C.μ F.q₂) * C.res (C.u F.q₁ F.q₂) hu3_le +
        C.ιR (mass C.μ F.q₁ * mass C.μ pstar) * C.res (C.u F.q₁ pstar) hu1_le +
        C.ιR (mass C.μ F.q₂ * mass C.μ pstar) * C.res (0 : K) (by rw [map_zero]; exact zero_le) := by
      have hsub_lt : C.v (Germ.const (C.c : ℂ) -
          (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ + C.m F.q₁ * C.m pstar * C.u F.q₁ pstar)) < 1 := by
        have hv := F.virial_eq
        have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
        have hd1 := C.hdist F.q₁ pstar hq1p
        have hd3 := C.hdist F.q₁ F.q₂ F.hq12
        have hfw1p_id : C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.fw F.q₁ pstar -
            C.m F.q₁ * C.m pstar * C.u F.q₁ pstar =
            C.m F.q₁ * (C.z pstar - C.z F.p₀) * C.fw F.q₁ pstar := by
          dsimp only [fw]; linear_combination C.m F.q₁ * C.m pstar * C.u F.q₁ pstar * hd1
        have hfw12_id : C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.fw F.q₁ F.q₂ -
            C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ =
            C.m F.q₁ * (C.z F.q₂ - C.z F.p₀) * C.fw F.q₁ F.q₂ := by
          dsimp only [fw]; linear_combination C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ * hd3
        have heq : Germ.const (C.c : ℂ) -
            (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ + C.m F.q₁ * C.m pstar * C.u F.q₁ pstar) =
            (∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) +
            C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ +
            C.m F.q₁ * (C.z F.q₂ - C.z F.p₀) * C.fw F.q₁ F.q₂ +
            C.m F.q₁ * (C.z pstar - C.z F.p₀) * C.fw F.q₁ pstar +
            C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) := by
          linear_combination -hv - C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * h1 + hfw1p_id + hfw12_id
        rw [heq]
        have he3 : C.v (C.m F.q₁ * (C.z F.q₂ - C.z F.p₀) * C.fw F.q₁ F.q₂) < 1 := by
          rw [map_mul, map_mul, C.val_m, one_mul]
          exact (C.vg_mul_le_left' hfw12_le _).trans_lt ((C.vg_mul_lt_right hr2_lt (inv_pos.mpr C.ha)).trans_eq (mul_inv_cancel₀ C.a_ne))
        have he4 : C.v (C.m F.q₁ * (C.z pstar - C.z F.p₀) * C.fw F.q₁ pstar) < 1 := by
          rw [map_mul, map_mul, C.val_m, one_mul]
          exact (mul_le_mul' (C.hcl pstar hpstarU F.p₀ F.hp₀) (hfw1p_le.trans C.inv_a_lt_b.le)).trans_lt C.eps_mul_b_lt_one
        have he5 : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p)) < 1 := by
          rw [map_mul, map_mul, C.val_m, one_mul, F.hr1]
          exact (C.vg_mul_lt_left' hcl_fw1_lt C.ha).trans_eq (mul_inv_cancel₀ C.a_ne)
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ he5)
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ he4)
        refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ he3)
        exact (C.V.valuation.map_add _ _).trans_lt (max_lt (C.virial_U_lt F.hp₀) ht2_lt)
      have ht3 : C.v (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu3_le
      have ht1 : C.v (C.m F.q₁ * C.m pstar * C.u F.q₁ pstar) ≤ 1 := by
        rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu1_le
      have hres := C.res_eq_of_sub_lt ((C.V.valuation_le_one_iff _).mpr (C.hv _))
        ((C.V.valuation.map_add _ _).trans (max_le ht3 ht1)) hsub_lt
      rw [C.res_add ht3 ht1 _, C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu3_le ht3,
        C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu1_le ht1,
        C.res_mul (C.val_m _).le (C.val_m _).le _, C.res_mul (C.val_m _).le (C.val_m _).le _,
        C.res_constR, C.res_constR, C.res_constR, C.res_constR] at hres
      have hres0 : C.res (0 : K) (by rw [map_zero]; exact zero_le) = 0 := map_zero _
      rw [hres0, mul_zero, add_zero]
      simpa only [map_mul] using hres
    have hA3_le : 1 / (5 + C.μ) ≤ 1 / (mass C.μ F.q₁ + mass C.μ F.q₂) :=
      one_div_le_one_div_of_le (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)) (by linarith [F.MU_pos])
    exact C.three_cube_contradiction F.hq12 hpstarU hpstarU F.q1_notU F.q2_notU
      (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos pstar).le (by linarith [C.hμ])))
      le_rfl (div_nonneg zero_le_one (by linarith [C.hμ]))
      le_rfl (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos pstar).le (by linarith [C.hμ])))
      hA3_le hu1_le (by rw [map_zero]; exact zero_le) hu3_le hu1_cube
      (by rw [C.res_eq_zero_of_lt (by rw [map_zero]; exact zero_le) (by rw [map_zero]; exact zero_lt_one),
        zero_pow (by norm_num), map_zero])
      hu3_cube hc_res
  · -- `v(fz q₂ pstar) = a`: `fw q₂ pstar` strictly dominates `w q₂`, then `m₂(z q₂ - z p₀) w q₂` dominates virial!
    have hrel2p : C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 8 = C.a ^ 2 := by
      have h := C.val_fz_fw_rel hq2p; rw [F.r2_eq hpstarU, hfz2_eq] at h; exact h
    have hfw2p_pos : 0 < C.v (C.fw F.q₂ pstar) := by
      by_contra h0; push Not at h0
      rw [le_antisymm h0 zero_le, zero_pow (by norm_num), zero_mul] at hrel2p
      exact (pow_pos C.ha 2).ne hrel2p
    have hinv_a_lt : C.a⁻¹ < C.v (C.fw F.q₂ pstar) := by
      rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num), ← C.vg_mul_lt_mul_right_iff (pow_pos hr2_pos 8),
        hrel2p, ← C.vg_mul_lt_mul_right_iff (pow_pos C.ha 6), inv_pow,
        show (C.a ^ 6)⁻¹ * r₂ ^ 8 * C.a ^ 6 = ((C.a ^ 6)⁻¹ * C.a ^ 6) * r₂ ^ 8 by rw [mul_right_comm],
        inv_mul_cancel₀ (pow_pos C.ha 6).ne', one_mul, show C.a ^ 2 * C.a ^ 6 = C.a ^ 8 by rw [← pow_add]]
      exact (C.pow_lt_pow_iff (by norm_num)).mpr hr2_lt
    have hfw21_lt : C.v (C.fw F.q₂ F.q₁) < C.v (C.fw F.q₂ pstar) :=
      (F.val_fw_q1_q2_eq.symm ▸ hfw12_le).trans_lt hinv_a_lt
    have hcl_fw2 : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) < C.v (C.fw F.q₂ pstar) := by
      refine C.val_sum_lt (C.U.erase pstar) _ _ hfw2p_pos fun p hp => ?_
      have hpU := Finset.mem_of_mem_erase hp
      rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num)]
      have hsq := C.val_fw_sq (F.q2_ne_p hpU); rw [F.r2_eq hpU, hclean2 p hp] at hsq
      have h6 : C.v (C.fw F.q₂ p) ^ 6 * (r₂ ^ 9 * C.b ^ 3) = 1 := by
        have h3 := congrArg (· ^ 3) hsq
        rw [mul_pow, mul_pow, one_pow, ← pow_mul, ← pow_mul] at h3; exact h3
      have hpos : 0 < r₂ ^ 9 * C.b ^ 3 := mul_pos (pow_pos hr2_pos 9) (pow_pos C.hb 3)
      rw [← C.vg_mul_lt_mul_right_iff hpos, h6, show C.v (C.fw F.q₂ pstar) ^ 6 * (r₂ ^ 9 * C.b ^ 3) =
        (C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 8) * (r₂ * C.b ^ 3) by rw [pow_succ r₂ 8, ← mul_assoc, ← mul_assoc _ (r₂ ^ 8) r₂, mul_assoc],
        hrel2p, show C.a ^ 2 * (r₂ * C.b ^ 3) = r₂ * C.a ^ 2 * C.b ^ 3 by rw [← mul_assoc, mul_comm (C.a ^ 2)]]
      exact hr2_big
    have hw2_eq : C.v (C.w F.q₂) = C.v (C.fw F.q₂ pstar) := by
      have h2 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
      rw [← h2, show C.fw F.q₂ F.q₁ + (C.fw F.q₂ pstar + ∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) =
        C.fw F.q₂ pstar + (C.fw F.q₂ F.q₁ + ∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) by ring]
      exact C.val_add_eq_left ((C.V.valuation.map_add _ _).trans_lt (max_lt hfw21_lt hcl_fw2))
    have ht2_gt : 1 < C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
      rw [← C.pow_lt_pow_iff (show (6 : ℕ) ≠ 0 by norm_num), one_pow,
        ← C.vg_mul_lt_mul_right_iff (pow_pos hr2_pos 2), one_mul,
        map_mul, map_mul, C.val_m, one_mul, hw2_eq, mul_pow,
        show r₂ ^ 6 * C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 2 = C.v (C.fw F.q₂ pstar) ^ 6 * r₂ ^ 8 by
          rw [pow_add r₂ 6 2, mul_comm (r₂ ^ 6), mul_assoc], hrel2p]
      exact (C.pow_lt_pow_iff (by norm_num)).mpr hr2_lt
    have ht1_le : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, one_mul, F.hr1]
      exact (C.vg_mul_le_left' hw1_le _).trans_eq (mul_inv_cancel₀ C.a_ne)
    have hv := F.virial_eq
    have hdom : C.v (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ +
        C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ - Germ.const (C.c : ℂ)) =
        C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
      rw [show C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ +
          C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ - Germ.const (C.c : ℂ) =
        C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂ +
          (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) * C.w F.q₁ - Germ.const (C.c : ℂ)) by ring]
      exact C.val_add_eq_left ((C.V.valuation.map_sub _ _).trans_lt
        (max_lt (ht1_le.trans_lt ht2_gt) (C.val_c.symm ▸ ht2_gt)))
    have hrhs_lt : C.v (-(∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p)) <
        C.v (C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) * C.w F.q₂) := by
      rw [C.v.map_neg]; exact (C.virial_U_lt F.hp₀).trans ht2_gt
    exact hrhs_lt.ne (hv ▸ hdom)

/-- Subcase 3B-small with `r₂ = a, ρ < a`: `fw q₁ q₂` dominates `w`-eqs, giving `(m₁ + m₂) u₃³ = 1`, `m_p u₁³ = m_p u₂³ = M_U/(5+μ)`, closed by `three_cube_contradiction`. -/
lemma case_3B_small_rho_lt
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b)
    (hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b)
    (hfz1_le : C.v (C.fz F.q₁ pstar) ≤ C.a) (hfz2_le : C.v (C.fz F.q₂ pstar) ≤ C.a)
    (hr2_a : C.v (C.z F.q₂ - C.z F.p₀) = C.a)
    (hρ_lt : C.v (C.z F.q₁ - C.z F.q₂) < C.a) : False := by
  set ρ := C.v (C.z F.q₁ - C.z F.q₂)
  have hρ_pos : 0 < ρ := C.val_z_sub_pos F.hq12
  have hq1p : F.q₁ ≠ pstar := F.q1_ne_p hpstarU
  have hq2p : F.q₂ ≠ pstar := F.q2_ne_p hpstarU
  have hu1_le : C.v (C.u F.q₁ pstar) ≤ 1 := C.val_u_le_one_of_fz_le_a hq1p (F.r1_eq hpstarU) hfz1_le
  have hu2_le : C.v (C.u F.q₂ pstar) ≤ 1 := C.val_u_le_one_of_fz_le_a hq2p (by rw [F.r2_eq hpstarU, hr2_a]) hfz2_le
  have hfw1p_le : C.v (C.fw F.q₁ pstar) ≤ C.a⁻¹ := C.val_fw_le_inv_a_of_u_le_one hq1p (F.r1_eq hpstarU) hu1_le
  have hfw2p_le : C.v (C.fw F.q₂ pstar) ≤ C.a⁻¹ := C.val_fw_le_inv_a_of_u_le_one hq2p (by rw [F.r2_eq hpstarU, hr2_a]) hu2_le
  have hcl_fw1_lt : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) < C.a⁻¹ :=
    C.val_sum_lt (C.U.erase pstar) _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
      C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
  have hcl_fw2_lt : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) < C.a⁻¹ :=
    C.val_sum_lt (C.U.erase pstar) _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
      C.val_clean_fw_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
        (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
  have hfw1_U_le : C.v (∑ p ∈ C.U, C.fw F.q₁ p) ≤ C.a⁻¹ := by
    rw [← Finset.add_sum_erase C.U _ hpstarU]
    exact (C.V.valuation.map_add _ _).trans (max_le hfw1p_le hcl_fw1_lt.le)
  have hfw2_U_le : C.v (∑ p ∈ C.U, C.fw F.q₂ p) ≤ C.a⁻¹ := by
    rw [← Finset.add_sum_erase C.U _ hpstarU]
    exact (C.V.valuation.map_add _ _).trans (max_le hfw2p_le hcl_fw2_lt.le)
  set B := C.v (C.fw F.q₁ F.q₂)
  have hinv_a_lt_B : C.a⁻¹ < B := by
    by_contra hle; push Not at hle
    have hw1_le : C.v (C.w F.q₁) ≤ C.a⁻¹ := by
      rw [← F.fw_q1_eq]; exact (C.V.valuation.map_add _ _).trans (max_le hle hfw1_U_le)
    have hw2_le : C.v (C.w F.q₂) ≤ C.a⁻¹ := by
      rw [← F.fw_q2_eq]; exact (C.V.valuation.map_add _ _).trans (max_le (F.val_fw_q1_q2_eq.symm ▸ hle) hfw2_U_le)
    have hw12_le : C.v (C.w F.q₁ - C.w F.q₂) ≤ C.a⁻¹ := (C.V.valuation.map_sub _ _).trans (max_le hw1_le hw2_le)
    have hsq := C.val_fw_sq F.hq12
    have hlt : B ^ 2 * (ρ ^ 3 * C.v (C.w F.q₁ - C.w F.q₂)) < 1 := by
      calc B ^ 2 * (ρ ^ 3 * C.v (C.w F.q₁ - C.w F.q₂))
          ≤ (C.a⁻¹) ^ 2 * (ρ ^ 3 * C.a⁻¹) :=
            mul_le_mul' ((C.pow_le_pow_iff (by norm_num)).mpr hle) (C.vg_mul_le_left' hw12_le _)
        _ = (ρ * C.a⁻¹) ^ 3 := by rw [mul_pow]; simp only [pow_succ, pow_zero, mul_one, mul_assoc, mul_left_comm, mul_comm]
        _ < 1 := by
            rw [← one_pow 3]
            exact (C.pow_lt_pow_iff (by norm_num)).mpr
              ((C.vg_mul_lt_right hρ_lt (inv_pos.mpr C.ha)).trans_eq (mul_inv_cancel₀ C.a_ne))
    exact hlt.ne hsq
  -- `fw q₁ q₂` dominates both `w`-eqs => `(m₁ + m₂) u₃³ = 1 (mod < 1)`!
  have herr1 : C.v (C.w F.q₁ - C.fw F.q₁ F.q₂) < B := by
    rw [show C.w F.q₁ - C.fw F.q₁ F.q₂ = ∑ p ∈ C.U, C.fw F.q₁ p by linear_combination -F.fw_q1_eq]
    exact hfw1_U_le.trans_lt hinv_a_lt_B
  have herr2 : C.v (C.w F.q₂ - C.fw F.q₂ F.q₁) < B := by
    rw [show C.w F.q₂ - C.fw F.q₂ F.q₁ = ∑ p ∈ C.U, C.fw F.q₂ p by linear_combination -F.fw_q2_eq]
    exact hfw2_U_le.trans_lt hinv_a_lt_B
  have hw1_eq : C.v (C.w F.q₁) = B := by
    rw [show C.w F.q₁ = C.fw F.q₁ F.q₂ + (C.w F.q₁ - C.fw F.q₁ F.q₂) by ring]
    exact C.val_add_eq_left herr1
  have h12val : C.v (C.m F.q₁ + C.m F.q₂) = 1 := by
    have heq : C.m F.q₁ + C.m F.q₂ = Germ.const (((mass C.μ F.q₁ + mass C.μ F.q₂ : ℝ) : ℂ)) := by
      dsimp only [m]; push_cast; rfl
    rw [heq]; exact C.val_constR (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
  have hsum_w : C.v (C.m F.q₁ * C.w F.q₁ + C.m F.q₂ * C.w F.q₂) < B := by
    have heq : C.m F.q₁ * C.w F.q₁ + C.m F.q₂ * C.w F.q₂ =
        C.m F.q₁ * (C.w F.q₁ - C.fw F.q₁ F.q₂) + C.m F.q₂ * (C.w F.q₂ - C.fw F.q₂ F.q₁) := by
      dsimp only [fw]; rw [C.hsym F.q₂ F.q₁]; ring
    rw [heq]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt
      (by rw [map_mul, C.val_m, one_mul]; exact herr1)
      (by rw [map_mul, C.val_m, one_mul]; exact herr2))
  have hw12_eq : C.v (C.w F.q₁ - C.w F.q₂) = B := by
    have heq : C.m F.q₂ * (C.w F.q₁ - C.w F.q₂) =
        (C.m F.q₁ + C.m F.q₂) * C.w F.q₁ - (C.m F.q₁ * C.w F.q₁ + C.m F.q₂ * C.w F.q₂) := by ring
    have hv := congrArg C.v heq; rw [map_mul, C.val_m, one_mul] at hv
    have hl : C.v ((C.m F.q₁ + C.m F.q₂) * C.w F.q₁) = B := by rw [map_mul, h12val, one_mul, hw1_eq]
    exact hv.trans ((C.val_sub_eq_left (hl.symm ▸ hsum_w)).trans hl)
  have hfac_lt : C.v (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) < 1 := by
    have hdiff_lt : C.v ((1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) * (C.w F.q₁ - C.w F.q₂)) < B := by
      have heq : (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) * (C.w F.q₁ - C.w F.q₂) =
          (C.w F.q₁ - C.fw F.q₁ F.q₂) - (C.w F.q₂ - C.fw F.q₂ F.q₁) := by
        dsimp only [fw]; rw [C.hsym F.q₂ F.q₁]; ring
      rw [heq]; exact (C.V.valuation.map_sub _ _).trans_lt (max_lt herr1 herr2)
    rw [map_mul, hw12_eq] at hdiff_lt
    exact C.vg_lt_of_mul_right (by simpa only [one_mul] using hdiff_lt)
  have hu3_eq : C.v (C.u F.q₁ F.q₂) = 1 := by
    have heq : (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3 =
        1 - (1 - (C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) := by ring
    have hv : C.v ((C.m F.q₁ + C.m F.q₂) * C.u F.q₁ F.q₂ ^ 3) = 1 := by
      rw [heq]; exact (C.val_sub_eq_left (by rw [map_one]; exact hfac_lt)).trans (map_one _)
    rw [map_mul, h12val, one_mul, map_pow] at hv
    exact (C.pow_eq_pow_iff (show (3 : ℕ) ≠ 0 by norm_num)).mp (hv.trans (one_pow 3).symm)
  have hu3_cube : C.res (C.u F.q₁ F.q₂) hu3_eq.le ^ 3 = C.ιR (1 / (mass C.μ F.q₁ + mass C.μ F.q₂)) := by
    have hm12_ne : C.ιR (mass C.μ F.q₁ + mass C.μ F.q₂) ≠ 0 := by
      rw [← map_zero C.ιR]; exact C.ιR_injective.ne (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).ne'
    have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_sub _ _).trans
      (max_le (by rw [map_one]) (by rw [map_mul, h12val, map_pow, hu3_eq, one_pow, one_mul]))) hfac_lt
    rw [C.res_sub (by rw [map_one]) (by rw [map_mul, h12val, map_pow, hu3_eq, one_pow, one_mul]) _,
      C.res_one, C.res_mul h12val.le (by rw [map_pow, hu3_eq, one_pow]) _,
      C.res_add (C.val_m _).le (C.val_m _).le h12val.le,
      C.res_pow hu3_eq.le 3 _, C.res_constR, C.res_constR] at h0
    rw [map_div₀, map_one]; apply eq_div_of_mul_eq hm12_ne; rw [map_add]; linear_combination -h0
  -- Hence `v(fz q₁ q₂) = ρ < a`, and `z q₁ ≡ z q₂ (mod < a)`!
  have hfz12_lt : C.v (C.fz F.q₁ F.q₂) < C.a := by
    dsimp only [fz]; rw [map_mul, map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul, one_mul]; exact hρ_lt
  have hfz21_lt : C.v (C.fz F.q₂ F.q₁) < C.a := F.val_fz_q1_q2_eq.symm ▸ hfz12_lt
  have hcl_fz1 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) < C.a :=
    C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
  have hcl_fz2 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) < C.a :=
    C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
        (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
  have h5val : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ)) = 1 := C.val_constR (by linarith [C.hμ])
  have h5z1_lt : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ -
      Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀)) < C.a := by
    have heq : Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ -
        Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀) =
        (C.m F.q₁ * (C.z F.q₁ - C.z F.p₀) + C.m F.q₂ * (C.z F.q₂ - C.z F.p₀) +
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.p₀) +
        C.m F.q₂ * (C.z F.q₁ - C.z F.q₂) := by
      dsimp only [m]; push_cast; ring
    rw [heq, F.com_eq]
    exact (C.V.valuation.map_add _ _).trans_lt (max_lt
      (by rw [C.v.map_neg]; exact F.U_zerr_lt)
      (by rw [map_mul, C.val_m, one_mul]; exact hρ_lt))
  have hcube1 : C.res (C.u F.q₁ pstar) hu1_le ^ 3 =
      C.ιR ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂) / (mass C.μ pstar * (5 + C.μ))) := by
    have h1 := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    have hdiff_lt : C.v ((Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 -
        Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₁ - C.z F.p₀)) < C.a := by
      have heq : (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₁ - C.z F.p₀) =
          (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ -
            Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀)) -
          Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₁ F.q₂ + ∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) +
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 * (C.z pstar - C.z F.p₀) := by
        dsimp only [fz]; linear_combination Germ.const ((5 + C.μ : ℝ) : ℂ) * h1
      rw [heq]
      have he2 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₁ F.q₂ + ∑ p ∈ C.U.erase pstar, C.fz F.q₁ p)) < C.a := by
        rw [map_mul, h5val, one_mul]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfz12_lt hcl_fz1)
      have he3 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 * (C.z pstar - C.z F.p₀)) < C.a := by
        rw [map_mul, map_mul, map_mul, h5val, C.val_m, one_mul, one_mul, map_pow]
        exact (C.vg_mul_le_right' (pow_le_one' hu1_le 3) _).trans_lt
          (by rw [one_mul]; exact (C.hcl pstar hpstarU F.p₀ F.hp₀).trans_lt C.eps_lt_a)
      exact (C.V.valuation.map_add _ _).trans_lt (max_lt
        ((C.V.valuation.map_sub _ _).trans_lt (max_lt h5z1_lt he2)) he3)
    rw [map_mul, F.hr1] at hdiff_lt
    have hsub_lt : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3 -
        Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) < 1 :=
      C.vg_lt_of_mul_right (by simpa only [one_mul] using hdiff_lt)
    have hl : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₁ pstar ^ 3) ≤ 1 := by
      rw [map_mul, map_mul, h5val, C.val_m, one_mul, one_mul, map_pow]; exact pow_le_one' hu1_le 3
    have hres := C.res_eq_of_sub_lt hl ((C.V.valuation_le_one_iff _).mpr (C.hv _)) hsub_lt
    rw [C.res_mul (by rw [map_mul, h5val, C.val_m, one_mul]) (by rw [map_pow]; exact pow_le_one' hu1_le 3) hl,
      C.res_mul h5val.le (C.val_m _).le _, C.res_pow hu1_le 3 _,
      C.res_constR, C.res_constR, C.res_constR] at hres
    have hden_ne : C.ιR (mass C.μ pstar * (5 + C.μ)) ≠ 0 := by
      rw [← map_zero C.ιR]; exact C.ιR_injective.ne (mul_pos (C.mass_pos pstar) (by linarith [C.hμ])).ne'
    rw [map_div₀]; apply eq_div_of_mul_eq hden_ne; rw [map_mul]; linear_combination hres
  have hcube2 : C.res (C.u F.q₂ pstar) hu2_le ^ 3 =
      C.ιR ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂) / (mass C.μ pstar * (5 + C.μ))) := by
    have h2 := F.fz_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    have hdiff_lt : C.v ((Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3 -
        Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₁ - C.z F.p₀)) < C.a := by
      have heq : (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3 -
          Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) * (C.z F.q₁ - C.z F.p₀) =
          (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z F.q₁ -
            Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.p₀)) -
          Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.q₂) -
          Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) +
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3 * (C.z F.q₁ - C.z F.q₂) +
          Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3 * (C.z pstar - C.z F.p₀) := by
        dsimp only [fz]; linear_combination Germ.const ((5 + C.μ : ℝ) : ℂ) * h2
      rw [heq]
      have he2 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.z F.q₁ - C.z F.q₂)) < C.a := by
        rw [map_mul, h5val, one_mul]; exact hρ_lt
      have he3 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.fz F.q₂ F.q₁ + ∑ p ∈ C.U.erase pstar, C.fz F.q₂ p)) < C.a := by
        rw [map_mul, h5val, one_mul]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfz21_lt hcl_fz2)
      have he4 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3 * (C.z F.q₁ - C.z F.q₂)) < C.a := by
        rw [map_mul, map_mul, map_mul, h5val, C.val_m, one_mul, one_mul, map_pow]
        exact (C.vg_mul_le_right' (pow_le_one' hu2_le 3) _).trans_lt (by simpa only [one_mul] using hρ_lt)
      have he5 : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3 * (C.z pstar - C.z F.p₀)) < C.a := by
        rw [map_mul, map_mul, map_mul, h5val, C.val_m, one_mul, one_mul, map_pow]
        exact (C.vg_mul_le_right' (pow_le_one' hu2_le 3) _).trans_lt
          (by rw [one_mul]; exact (C.hcl pstar hpstarU F.p₀ F.hp₀).trans_lt C.eps_lt_a)
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ he5)
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ he4)
      refine (C.V.valuation.map_sub _ _).trans_lt (max_lt ?_ he3)
      exact (C.V.valuation.map_sub _ _).trans_lt (max_lt h5z1_lt he2)
    rw [map_mul, F.hr1] at hdiff_lt
    have hsub_lt : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3 -
        Germ.const ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂ : ℝ) : ℂ)) < 1 :=
      C.vg_lt_of_mul_right (by simpa only [one_mul] using hdiff_lt)
    have hl : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * C.m pstar * C.u F.q₂ pstar ^ 3) ≤ 1 := by
      rw [map_mul, map_mul, h5val, C.val_m, one_mul, one_mul, map_pow]; exact pow_le_one' hu2_le 3
    have hres := C.res_eq_of_sub_lt hl ((C.V.valuation_le_one_iff _).mpr (C.hv _)) hsub_lt
    rw [C.res_mul (by rw [map_mul, h5val, C.val_m, one_mul]) (by rw [map_pow]; exact pow_le_one' hu2_le 3) hl,
      C.res_mul h5val.le (C.val_m _).le _, C.res_pow hu2_le 3 _,
      C.res_constR, C.res_constR, C.res_constR] at hres
    have hden_ne : C.ιR (mass C.μ pstar * (5 + C.μ)) ≠ 0 := by
      rw [← map_zero C.ιR]; exact C.ιR_injective.ne (mul_pos (C.mass_pos pstar) (by linarith [C.hμ])).ne'
    rw [map_div₀]; apply eq_div_of_mul_eq hden_ne; rw [map_mul]; linear_combination hres
  -- Virial decomposition gives `c = m₁ m₂ u₃ + m₁ m_p u₁ + m₂ m_p u₂ (mod < 1)`!
  have hc_res : C.ιR C.c = C.ιR (mass C.μ F.q₁ * mass C.μ F.q₂) * C.res (C.u F.q₁ F.q₂) hu3_eq.le +
      C.ιR (mass C.μ F.q₁ * mass C.μ pstar) * C.res (C.u F.q₁ pstar) hu1_le +
      C.ιR (mass C.μ F.q₂ * mass C.μ pstar) * C.res (C.u F.q₂ pstar) hu2_le := by
    have h2val : C.v (2 : K) = 1 := by
      change C.v (Germ.const ((2 : ℝ) : ℂ)) = 1; exact C.val_constR (by norm_num)
    have herr_lt : C.v (Germ.const (C.c : ℂ) - (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ +
        C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + C.m F.q₂ * C.m pstar * C.u F.q₂ pstar)) < 1 := by
      suffices h2 : C.v (2 * (Germ.const (C.c : ℂ) - (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ +
          C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + C.m F.q₂ * C.m pstar * C.u F.q₂ pstar))) < 1 by
        rwa [map_mul, h2val, one_mul] at h2
      have hvd := C.virial_decomp F.p₀
      simp_rw [F.sum_compl] at hvd
      rw [C.hdiag F.q₁, C.hdiag F.q₂, mul_zero, mul_zero, zero_add, add_zero, C.hsym F.q₂ F.q₁] at hvd
      have heq : 2 * (Germ.const (C.c : ℂ) - (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ +
          C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + C.m F.q₂ * C.m pstar * C.u F.q₂ pstar)) =
          2 * (∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) +
          2 * (∑ p ∈ C.U.erase pstar, C.m F.q₁ * C.m p * C.u F.q₁ p) +
          2 * (∑ p ∈ C.U.erase pstar, C.m F.q₂ * C.m p * C.u F.q₂ p) +
          2 * (∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p)) +
          2 * (∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p)) := by
        have hs1 : ∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p =
            C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + ∑ p ∈ C.U.erase pstar, C.m F.q₁ * C.m p * C.u F.q₁ p :=
          (Finset.add_sum_erase C.U _ hpstarU).symm
        have hs2 : ∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p =
            C.m F.q₂ * C.m pstar * C.u F.q₂ pstar + ∑ p ∈ C.U.erase pstar, C.m F.q₂ * C.m p * C.u F.q₂ p :=
          (Finset.add_sum_erase C.U _ hpstarU).symm
        linear_combination hvd + 2 * hs1 + 2 * hs2
      rw [heq]
      have hlt_u1 : C.v (∑ p ∈ C.U.erase pstar, C.m F.q₁ * C.m p * C.u F.q₁ p) < 1 :=
        C.val_sum_lt (C.U.erase pstar) _ 1 zero_lt_one fun p hp => by
          rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]
          exact C.val_clean_u_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
            (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
      have hlt_u2 : C.v (∑ p ∈ C.U.erase pstar, C.m F.q₂ * C.m p * C.u F.q₂ p) < 1 :=
        C.val_sum_lt (C.U.erase pstar) _ 1 zero_lt_one fun p hp => by
          rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]
          exact C.val_clean_u_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
            (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
      have hlt_e1 : C.v (∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p)) < 1 :=
        C.val_sum_lt C.U _ 1 zero_lt_one fun p hp => by
          have hrew : C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p) =
              C.m F.q₁ * (C.z p - C.z F.p₀) * C.fw F.q₁ p := by dsimp only [fw]; ring
          rw [hrew, map_mul, map_mul, C.val_m, one_mul]
          have hfw_le : C.v (C.fw F.q₁ p) ≤ C.a⁻¹ := by
            by_cases hpp : p = pstar
            · subst hpp; exact hfw1p_le
            · exact (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p hp) (hclean1 p (Finset.mem_erase.mpr ⟨hpp, hp⟩))
                (F.r1_eq hp)).le
          exact (mul_le_mul' (C.hcl p hp F.p₀ F.hp₀) (hfw_le.trans C.inv_a_lt_b.le)).trans_lt C.eps_mul_b_lt_one
      have hlt_e2 : C.v (∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p)) < 1 :=
        C.val_sum_lt C.U _ 1 zero_lt_one fun p hp => by
          have hrew : C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p) =
              C.m F.q₂ * (C.z p - C.z F.p₀) * C.fw F.q₂ p := by dsimp only [fw]; ring
          rw [hrew, map_mul, map_mul, C.val_m, one_mul]
          have hfw_le : C.v (C.fw F.q₂ p) ≤ C.a⁻¹ := by
            by_cases hpp : p = pstar
            · subst hpp; exact hfw2p_le
            · exact (C.val_clean_fw_lt_of_eq_a (F.q2_ne_p hp) (hclean2 p (Finset.mem_erase.mpr ⟨hpp, hp⟩))
                (by rw [F.r2_eq hp, hr2_a])).le
          exact (mul_le_mul' (C.hcl p hp F.p₀ F.hp₀) (hfw_le.trans C.inv_a_lt_b.le)).trans_lt C.eps_mul_b_lt_one
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_e2))
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_e1))
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_u2))
      exact (C.V.valuation.map_add _ _).trans_lt (max_lt
        (by rw [map_mul, h2val, one_mul]; exact C.virial_U_lt F.hp₀)
        (by rw [map_mul, h2val, one_mul]; exact hlt_u1))
    have ht3 : C.v (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu3_eq.le
    have ht1 : C.v (C.m F.q₁ * C.m pstar * C.u F.q₁ pstar) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu1_le
    have ht2 : C.v (C.m F.q₂ * C.m pstar * C.u F.q₂ pstar) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu2_le
    have htot : C.v (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ + C.m F.q₁ * C.m pstar * C.u F.q₁ pstar +
        C.m F.q₂ * C.m pstar * C.u F.q₂ pstar) ≤ 1 :=
      (C.V.valuation.map_add _ _).trans (max_le ((C.V.valuation.map_add _ _).trans (max_le ht3 ht1)) ht2)
    have hres := C.res_eq_of_sub_lt ((C.V.valuation_le_one_iff _).mpr (C.hv _)) htot herr_lt
    rw [C.res_add ((C.V.valuation.map_add _ _).trans (max_le ht3 ht1)) ht2 htot,
      C.res_add ht3 ht1 _,
      C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu3_eq.le ht3,
      C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu1_le ht1,
      C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu2_le ht2,
      C.res_mul (C.val_m _).le (C.val_m _).le _,
      C.res_mul (C.val_m _).le (C.val_m _).le _,
      C.res_mul (C.val_m _).le (C.val_m _).le _] at hres
    simpa only [C.res_constR, map_mul] using hres
  exact C.three_cube_contradiction F.hq12 hpstarU hpstarU F.q1_notU F.q2_notU
    (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos pstar).le (by linarith [C.hμ])))
    (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos pstar).le (by linarith [C.hμ])))
    (div_nonneg zero_le_one (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)).le)
    le_rfl le_rfl le_rfl hu1_le hu2_le hu3_eq.le hcube1 hcube2 hu3_cube hc_res

/-- Euler residue-to-complex lifting helper for Subcase 3B-small (`r₂ = a, ρ = a`). -/
lemma case_3B_small_eq_euler
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    {t U₁ : IsLocalRing.ResidueField C.V} {e₂ e₃ : ℝ}
    (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hU1_ne : U₁ ≠ 0)
    (hE1 : C.ιR (5 + C.μ) * U₁ ^ 3 * (C.ιR (mass C.μ pstar) + C.ιR (mass C.μ F.q₂ * e₃) / (1 - t) ^ 2) =
      C.ιR (5 + C.μ - mass C.μ F.q₁) - C.ιR (mass C.μ F.q₂) * t)
    (hE2 : C.ιR (5 + C.μ) * U₁ ^ 3 * (C.ιR (mass C.μ pstar * e₂) / t ^ 2 - C.ιR (mass C.μ F.q₁ * e₃) / (1 - t) ^ 2) =
      C.ιR (5 + C.μ - mass C.μ F.q₂) * t - C.ιR (mass C.μ F.q₁))
    (hec : C.ιR C.c = U₁ * (C.ιR (mass C.μ F.q₁ * mass C.μ pstar) +
      C.ιR (mass C.μ F.q₂ * mass C.μ pstar * e₂) / t +
      C.ιR (mass C.μ F.q₁ * mass C.μ F.q₂ * e₃) / (1 - t))) : False := by
  have h1t : (1 : IsLocalRing.ResidueField C.V) - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hMtot_ne : C.ιR (5 + C.μ) ≠ 0 := by rw [← map_zero C.ιR]; exact C.ιR_injective.ne (by linarith [C.hμ])
  set m1 : ℝ := mass C.μ F.q₁
  set m2 : ℝ := mass C.μ F.q₂
  set mp : ℝ := mass C.μ pstar
  set Mt : ℝ := 5 + C.μ
  -- Step 1: Lift `t` to `ℂ` via nonzero degree-5 polynomial `P`!
  let X : Polynomial ℂ := Polynomial.X
  let C' : ℂ →+* Polynomial ℂ := Polynomial.C
  let P : Polynomial ℂ :=
    (C' (mp : ℂ) * (1 - X) ^ 2 + C' ((m2 * e₃ : ℝ) : ℂ)) * (C' ((Mt - m2 : ℝ) : ℂ) * X - C' (m1 : ℂ)) * X ^ 2 -
    (C' ((mp * e₂ : ℝ) : ℂ) * (1 - X) ^ 2 - C' ((m1 * e₃ : ℝ) : ℂ) * X ^ 2) * (C' ((Mt - m1 : ℝ) : ℂ) - C' (m2 : ℂ) * X)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev0 := congrArg (fun p => Polynomial.eval 0 p) h0
    simp only [P, X, C', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, sub_zero, one_pow, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_sub] at hev0
    have hprod_ne : (((mp * e₂ : ℝ) * (Mt - m1) : ℝ) : ℂ) ≠ 0 := by
      have hm1_lt : 0 < Mt - m1 := by
        have := F.MU_pos; have := C.mass_pos F.q₂; dsimp only [Mt, m1]; linarith
      have he2_ne : e₂ ≠ 0 := by rcases he₂ with rfl | rfl <;> norm_num
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (C.mass_pos pstar).ne' he2_ne) hm1_lt.ne')
    push_cast at hprod_ne hev0
    exact hprod_ne (by linear_combination -hev0)
  have hP_root : Polynomial.eval₂ (κ C.V C.hv) t P = 0 := by
    have hE1' : C.ιR Mt * U₁ ^ 3 * (C.ιR mp * (1 - t) ^ 2 + C.ιR (m2 * e₃)) =
        (C.ιR (Mt - m1) - C.ιR m2 * t) * (1 - t) ^ 2 := by
      have h := congrArg (· * (1 - t) ^ 2) hE1
      field_simp [h1t] at h; linear_combination h
    have hE2' : C.ιR Mt * U₁ ^ 3 * (C.ιR (mp * e₂) * (1 - t) ^ 2 - C.ιR (m1 * e₃) * t ^ 2) =
        (C.ιR (Mt - m2) * t - C.ιR m1) * t ^ 2 * (1 - t) ^ 2 := by
      have h := congrArg (· * (t ^ 2 * (1 - t) ^ 2)) hE2
      field_simp [ht0, h1t] at h; linear_combination h
    have hev : Polynomial.eval₂ (κ C.V C.hv) t P =
        (C.ιR mp * (1 - t) ^ 2 + C.ιR (m2 * e₃)) * (C.ιR (Mt - m2) * t - C.ιR m1) * t ^ 2 -
        (C.ιR (mp * e₂) * (1 - t) ^ 2 - C.ιR (m1 * e₃) * t ^ 2) * (C.ιR (Mt - m1) - C.ιR m2 * t) := by
      simp only [P, X, C', Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_add,
        Polynomial.eval₂_pow, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rfl
    have hmul0 : (C.ιR Mt * U₁ ^ 3) * Polynomial.eval₂ (κ C.V C.hv) t P = 0 := by
      rw [hev]
      linear_combination (C.ιR (Mt - m2) * t - C.ιR m1) * t ^ 2 * hE1' -
        (C.ιR (Mt - m1) - C.ιR m2 * t) * hE2'
    have hfac_ne : C.ιR Mt * U₁ ^ 3 ≠ 0 :=
      mul_ne_zero hMtot_ne (pow_ne_zero 3 hU1_ne)
    exact (mul_eq_zero.mp hmul0).resolve_left hfac_ne
  obtain ⟨tC, htC⟩ := residue_algebraic_to_complex C.V C.hv hP_ne hP_root
  have htC0 : tC ≠ 0 := fun h => ht0 (by rw [← htC, h, map_zero])
  have htC1 : tC ≠ 1 := fun h => ht1 (by rw [← htC, h, map_one])
  have h1tC : (1 : ℂ) - tC ≠ 0 := sub_ne_zero.mpr htC1.symm
  -- Step 2: Lift `U₁` to `ℂ` via `(E1 - E2)` (`U₁³ * D = 1 - t ≠ 0`)!
  set DC : ℂ := (mp : ℂ) * (1 - (e₂ : ℂ) / tC ^ 2) + ((m1 + m2 : ℝ) : ℂ) * (e₃ : ℂ) / (1 - tC) ^ 2
  have hdiff_res : U₁ ^ 3 * κ C.V C.hv DC = κ C.V C.hv (1 - tC) := by
    have hsub : C.ιR Mt * (U₁ ^ 3 * κ C.V C.hv DC - κ C.V C.hv (1 - tC)) = 0 := by
      have hDC : κ C.V C.hv DC = C.ιR mp * (1 - C.ιR e₂ / t ^ 2) +
          (C.ιR m1 + C.ιR m2) * C.ιR e₃ / (1 - t) ^ 2 := by
        dsimp only [DC]
        simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_one, htC, Complex.ofReal_add]
        rfl
      have h1t' : κ C.V C.hv (1 - tC) = 1 - t := by rw [map_sub, map_one, htC]
      rw [hDC, h1t']
      have hsub' := congrArg₂ (· - ·) hE1 hE2
      simp only [map_sub, map_mul] at hsub'
      linear_combination hsub'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hMtot_ne)
  have hDC_ne : DC ≠ 0 := by
    intro h0; rw [h0, map_zero, mul_zero] at hdiff_res
    exact h1tC ((κ C.V C.hv).injective (by rw [map_zero]; exact hdiff_res.symm))
  have hU1_cube : U₁ ^ 3 = κ C.V C.hv ((1 - tC) / DC) := by
    rw [map_div₀]; apply eq_div_of_mul_eq
    · rw [← map_zero (κ C.V C.hv)]; exact (κ C.V C.hv).injective.ne hDC_ne
    · exact hdiff_res
  obtain ⟨u1C, hu1C⟩ := residue_pow_mem_complex C.V C.hv (show 0 < 3 by norm_num) hU1_cube
  -- Step 3: Push `(E1), (E2), (Ec)` back into `ℂ` by injectivity of `κ`!
  have hE1C : ((5 + C.μ : ℝ) : ℂ) * u1C ^ 3 * ((mp : ℂ) + (m2 * e₃ : ℂ) / (1 - tC) ^ 2) =
      ((5 + C.μ - m1 : ℝ) : ℂ) - (m2 : ℂ) * tC := by
    apply (κ C.V C.hv).injective
    simp only [map_mul, map_add, map_sub, map_div₀, map_pow, map_one, hu1C, htC, ← Complex.ofReal_mul]
    exact hE1
  have hE2C : ((5 + C.μ : ℝ) : ℂ) * u1C ^ 3 * ((mp * e₂ : ℂ) / tC ^ 2 - (m1 * e₃ : ℂ) / (1 - tC) ^ 2) =
      ((5 + C.μ - m2 : ℝ) : ℂ) * tC - (m1 : ℂ) := by
    apply (κ C.V C.hv).injective
    simp only [map_mul, map_sub, map_div₀, map_pow, map_one, hu1C, htC, ← Complex.ofReal_mul]
    exact hE2
  have hecC : (C.c : ℂ) = u1C * ((m1 * mp : ℂ) + (m2 * mp * e₂ : ℂ) / tC +
      (m1 * m2 * e₃ : ℂ) / (1 - tC)) := by
    apply (κ C.V C.hv).injective
    simp only [map_mul, map_add, map_sub, map_div₀, map_one, hu1C, htC, ← Complex.ofReal_mul]
    exact hec
  -- Step 4: Dispatch `‖tC‖ ≤ 1` vs `1 < ‖tC‖` (inversion swaps `m₁ ↔ m₂`, `e₃' = -e₂*e₃`)!
  by_cases htle : ‖tC‖ ≤ 1
  · exact euler_c_contra C.hμ C.hc C.hstrict (C.validMasses F.hq12 (F.q1_ne_p hpstarU) (F.q2_ne_p hpstarU))
      he₂ he₃ htC0 htC1 htle hE1C hE2C hecC
  · push Not at htle
    set t' : ℂ := tC⁻¹
    set u1' : ℂ := (e₂ : ℂ) * u1C / tC
    set e3' : ℝ := -(e₂ * e₃)
    have ht'0 : t' ≠ 0 := inv_ne_zero htC0
    have ht'1 : t' ≠ 1 := fun h => htC1 (inv_eq_one.mp h)
    have ht'_le : ‖t'‖ ≤ 1 := by
      rw [norm_inv]; exact (inv_le_one_iff₀.mpr (Or.inr htle.le))
    have he3' : e3' = 1 ∨ e3' = -1 := by
      dsimp only [e3']; rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl <;> norm_num
    have h1t' : (1 : ℂ) - t' ≠ 0 := sub_ne_zero.mpr ht'1.symm
    have hE1' : ((5 + C.μ : ℝ) : ℂ) * u1' ^ 3 * ((mp : ℂ) + (m1 * e3' : ℂ) / (1 - t') ^ 2) =
        ((5 + C.μ - m2 : ℝ) : ℂ) - (m1 : ℂ) * t' := by
      have hsub : (1 : ℂ) - t' = -(1 - tC) / tC := by dsimp only [t']; field_simp [htC0]; ring
      dsimp only [u1', t', e3']; rw [hsub]; push_cast
      have hdiv := congrArg (· / tC) hE2C
      rcases he₂ with rfl | rfl <;> (push_cast at hdiv ⊢; field_simp [htC0, h1tC] at hdiv ⊢; linear_combination hdiv)
    have hE2' : ((5 + C.μ : ℝ) : ℂ) * u1' ^ 3 * ((mp * e₂ : ℂ) / t' ^ 2 - (m2 * e3' : ℂ) / (1 - t') ^ 2) =
        ((5 + C.μ - m1 : ℝ) : ℂ) * t' - (m2 : ℂ) := by
      have hsub : (1 : ℂ) - t' = -(1 - tC) / tC := by dsimp only [t']; field_simp [htC0]; ring
      dsimp only [u1', t', e3']; rw [hsub]; push_cast
      have hdiv := congrArg (· / tC) hE1C
      rcases he₂ with rfl | rfl <;> (push_cast at hdiv ⊢; field_simp [htC0, h1tC] at hdiv ⊢; linear_combination hdiv)
    have hec' : (C.c : ℂ) = u1' * ((m2 * mp : ℂ) + (m1 * mp * e₂ : ℂ) / t' +
        (m2 * m1 * e3' : ℂ) / (1 - t')) := by
      have hsub : (1 : ℂ) - t' = -(1 - tC) / tC := by dsimp only [t']; field_simp [htC0]; ring
      dsimp only [u1', t', e3']; rw [hsub]; push_cast
      rcases he₂ with rfl | rfl <;> (push_cast at hecC ⊢; field_simp [htC0, h1tC] at hecC ⊢; linear_combination hecC)
    exact euler_c_contra C.hμ C.hc C.hstrict (C.validMasses F.hq12.symm (F.q2_ne_p hpstarU) (F.q1_ne_p hpstarU))
      he₂ he3' ht'0 ht'1 ht'_le hE1' hE2' hec'

/-- Subcase 3B-small with `r₂ = a, ρ = a`: splits into Lagrange (→ `three_cube_contradiction`) and Euler (→ `case_3B_small_eq_euler`). -/
lemma case_3B_small_eq
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b)
    (hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b)
    (hfz1_le : C.v (C.fz F.q₁ pstar) ≤ C.a) (hfz2_le : C.v (C.fz F.q₂ pstar) ≤ C.a)
    (hfz12_le : C.v (C.fz F.q₁ F.q₂) ≤ C.a)
    (hr2_a : C.v (C.z F.q₂ - C.z F.p₀) = C.a)
    (hρ_a : C.v (C.z F.q₁ - C.z F.q₂) = C.a) : False := by
  have hq1p : F.q₁ ≠ pstar := F.q1_ne_p hpstarU
  have hq2p : F.q₂ ≠ pstar := F.q2_ne_p hpstarU
  have hz1p : C.v (C.z F.q₁ - C.z pstar) = C.a := F.r1_eq hpstarU
  have hz2p : C.v (C.z F.q₂ - C.z pstar) = C.a := by rw [F.r2_eq hpstarU, hr2_a]
  have hu1_le : C.v (C.u F.q₁ pstar) ≤ 1 := C.val_u_le_one_of_fz_le_a hq1p hz1p hfz1_le
  have hu2_le : C.v (C.u F.q₂ pstar) ≤ 1 := C.val_u_le_one_of_fz_le_a hq2p hz2p hfz2_le
  have hu3_le : C.v (C.u F.q₁ F.q₂) ≤ 1 := C.val_u_le_one_of_fz_le_a F.hq12 hρ_a hfz12_le
  have hfw1p_le : C.v (C.fw F.q₁ pstar) ≤ C.a⁻¹ := C.val_fw_le_inv_a_of_u_le_one hq1p hz1p hu1_le
  have hfw2p_le : C.v (C.fw F.q₂ pstar) ≤ C.a⁻¹ := C.val_fw_le_inv_a_of_u_le_one hq2p hz2p hu2_le
  have hfw12_le : C.v (C.fw F.q₁ F.q₂) ≤ C.a⁻¹ := C.val_fw_le_inv_a_of_u_le_one F.hq12 hρ_a hu3_le
  have hcl_fw1_lt : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) < C.a⁻¹ :=
    C.val_sum_lt (C.U.erase pstar) _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
      C.val_clean_fw_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
  have hcl_fw2_lt : C.v (∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) < C.a⁻¹ :=
    C.val_sum_lt (C.U.erase pstar) _ C.a⁻¹ (inv_pos.mpr C.ha) fun p hp =>
      C.val_clean_fw_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
        (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
  have hw1_le : C.v (C.w F.q₁) ≤ C.a⁻¹ := by
    have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    rw [← h1]; exact (C.V.valuation.map_add _ _).trans (max_le hfw12_le
      ((C.V.valuation.map_add _ _).trans (max_le hfw1p_le hcl_fw1_lt.le)))
  have hw2_le : C.v (C.w F.q₂) ≤ C.a⁻¹ := by
    have h2 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    rw [← h2]; exact (C.V.valuation.map_add _ _).trans (max_le (F.val_fw_q1_q2_eq.symm ▸ hfw12_le)
      ((C.V.valuation.map_add _ _).trans (max_le hfw2p_le hcl_fw2_lt.le)))
  -- Step 1: `hatt` forces `i₀ ∈ U`, so `v(z pstar) = a`!
  have hzpstar_a : C.v (C.z pstar) = C.a := by
    obtain ⟨i₀, hi0z, hi0w⟩ := C.hatt
    have hi0U : i₀ ∈ C.U := by
      rw [F.memU_iff]; refine ⟨?_, ?_⟩
      · rintro rfl; exact (hw1_le.trans_lt C.inv_a_lt_b).ne hi0w
      · rintro rfl; exact (hw2_le.trans_lt C.inv_a_lt_b).ne hi0w
    rw [show C.z pstar = C.z i₀ + (C.z pstar - C.z i₀) by ring]
    exact (C.val_add_eq_left (hi0z.symm ▸ ((C.hcl pstar hpstarU i₀ hi0U).trans_lt C.eps_lt_a))).trans hi0z
  -- Step 2: Not both `v(u₁) < 1` and `v(u₂) < 1`, hence `v(w pstar) ≤ a⁻¹`, hence `v(u₁) = v(u₂) = v(u₃) = 1`!
  have hcl_fz1 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) < C.a :=
    C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
        (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
  have hcl_fz2 : C.v (∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) < C.a :=
    C.val_sum_lt (C.U.erase pstar) _ C.a C.ha fun p hp =>
      C.val_clean_fz_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
        (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
  have hu12_one : C.v (C.u F.q₁ pstar) = 1 ∨ C.v (C.u F.q₂ pstar) = 1 := by
    by_contra hnot; push Not at hnot
    have hu1_lt : C.v (C.u F.q₁ pstar) < 1 := lt_of_le_of_ne hu1_le hnot.1
    have hu2_lt : C.v (C.u F.q₂ pstar) < 1 := lt_of_le_of_ne hu2_le hnot.2
    have hfz1_lt : C.v (C.fz F.q₁ pstar) < C.a := by
      dsimp only [fz]; rw [map_mul, map_mul, C.val_m, one_mul, map_pow, hz1p]
      exact (C.vg_mul_lt_right ((C.pow_lt_pow_iff (by norm_num)).mpr hu1_lt |>.trans_eq (one_pow 3)) C.ha).trans_eq (one_mul _)
    have hfz2_lt : C.v (C.fz F.q₂ pstar) < C.a := by
      dsimp only [fz]; rw [map_mul, map_mul, C.val_m, one_mul, map_pow, hz2p]
      exact (C.vg_mul_lt_right ((C.pow_lt_pow_iff (by norm_num)).mpr hu2_lt |>.trans_eq (one_pow 3)) C.ha).trans_eq (one_mul _)
    have h1 := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    have h2 := F.fz_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    have h12_sum : C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂ =
        C.m F.q₁ * (C.fz F.q₁ pstar + ∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) +
        C.m F.q₂ * (C.fz F.q₂ pstar + ∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) := by
      have hcan : C.m F.q₁ * C.fz F.q₁ F.q₂ + C.m F.q₂ * C.fz F.q₂ F.q₁ = 0 := by
        dsimp only [fz]; rw [C.hsym F.q₂ F.q₁]; ring
      linear_combination -C.m F.q₁ * h1 - C.m F.q₂ * h2 + hcan
    have hlhs_lt : C.v (C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) < C.a := by
      rw [h12_sum]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt
        (by rw [map_mul, C.val_m, one_mul]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfz1_lt hcl_fz1))
        (by rw [map_mul, C.val_m, one_mul]; exact (C.V.valuation.map_add _ _).trans_lt (max_lt hfz2_lt hcl_fz2)))
    have hcz' := C.hcz; rw [F.sum_univ] at hcz'
    have hU_eq : -(C.m F.q₁ * C.z F.q₁ + C.m F.q₂ * C.z F.q₂) =
        (∑ p ∈ C.U, C.m p) * C.z pstar + ∑ p ∈ C.U, C.m p * (C.z p - C.z pstar) := by
      have hsplit : ∑ p ∈ C.U, C.m p * (C.z p - C.z pstar) =
          (∑ p ∈ C.U, C.m p * C.z p) - (∑ p ∈ C.U, C.m p) * C.z pstar := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linear_combination -hcz' - hsplit
    have hsum_mU : C.v (∑ p ∈ C.U, C.m p) = 1 := C.val_sum_m ⟨pstar, hpstarU⟩
    have herr_U : C.v (∑ p ∈ C.U, C.m p * (C.z p - C.z pstar)) < C.a :=
      C.val_sum_lt C.U _ C.a C.ha fun p hp => by
        rw [map_mul, C.val_m, one_mul]; exact (C.hcl p hp pstar hpstarU).trans_lt C.eps_lt_a
    have hrhs_a : C.v ((∑ p ∈ C.U, C.m p) * C.z pstar + ∑ p ∈ C.U, C.m p * (C.z p - C.z pstar)) = C.a := by
      have hlead : C.v ((∑ p ∈ C.U, C.m p) * C.z pstar) = C.a := by rw [map_mul, hsum_mU, one_mul, hzpstar_a]
      exact (C.val_add_eq_left (hlead.symm ▸ herr_U)).trans hlead
    exact hlhs_lt.ne (by rw [← C.v.map_neg, hU_eq, hrhs_a])
  have hwp_le : C.v (C.w pstar) ≤ C.a⁻¹ := by
    rcases hu12_one with h1 | h2
    · have hw1p : C.v (C.w F.q₁ - C.w pstar) = C.a⁻¹ := by
        have hd := C.val_u_sq hq1p; rw [h1, one_pow, one_mul, hz1p] at hd
        exact mul_left_cancel₀ C.a_ne (hd.trans (mul_inv_cancel₀ C.a_ne).symm)
      rw [show C.w pstar = C.w F.q₁ - (C.w F.q₁ - C.w pstar) by ring]
      exact (C.V.valuation.map_sub _ _).trans (max_le hw1_le hw1p.le)
    · have hw2p : C.v (C.w F.q₂ - C.w pstar) = C.a⁻¹ := by
        have hd := C.val_u_sq hq2p; rw [h2, one_pow, one_mul, hz2p] at hd
        exact mul_left_cancel₀ C.a_ne (hd.trans (mul_inv_cancel₀ C.a_ne).symm)
      rw [show C.w pstar = C.w F.q₂ - (C.w F.q₂ - C.w pstar) by ring]
      exact (C.V.valuation.map_sub _ _).trans (max_le hw2_le hw2p.le)
  have hu1_eq : C.v (C.u F.q₁ pstar) = 1 := by
    refine le_antisymm hu1_le ?_
    have hw_le : C.v (C.w F.q₁ - C.w pstar) ≤ C.a⁻¹ := (C.V.valuation.map_sub _ _).trans (max_le hw1_le hwp_le)
    have hd := C.val_u_sq hq1p; rw [hz1p] at hd
    rw [← C.pow_le_pow_iff (show (2 : ℕ) ≠ 0 by norm_num), one_pow]
    have hle1 : C.a * C.v (C.w F.q₁ - C.w pstar) ≤ 1 := (C.vg_mul_le_left' hw_le _).trans_eq (mul_inv_cancel₀ C.a_ne)
    exact C.vg_le_of_mul_right (by rw [hd, one_mul]; exact hle1) (mul_pos C.ha (C.val_w_sub_pos hq1p))
  have hu2_eq : C.v (C.u F.q₂ pstar) = 1 := by
    refine le_antisymm hu2_le ?_
    have hw_le : C.v (C.w F.q₂ - C.w pstar) ≤ C.a⁻¹ := (C.V.valuation.map_sub _ _).trans (max_le hw2_le hwp_le)
    have hd := C.val_u_sq hq2p; rw [hz2p] at hd
    rw [← C.pow_le_pow_iff (show (2 : ℕ) ≠ 0 by norm_num), one_pow]
    have hle1 : C.a * C.v (C.w F.q₂ - C.w pstar) ≤ 1 := (C.vg_mul_le_left' hw_le _).trans_eq (mul_inv_cancel₀ C.a_ne)
    exact C.vg_le_of_mul_right (by rw [hd, one_mul]; exact hle1) (mul_pos C.ha (C.val_w_sub_pos hq2p))
  have hu3_eq : C.v (C.u F.q₁ F.q₂) = 1 := by
    refine le_antisymm hu3_le ?_
    have hw_le : C.v (C.w F.q₁ - C.w F.q₂) ≤ C.a⁻¹ := (C.V.valuation.map_sub _ _).trans (max_le hw1_le hw2_le)
    have hd := C.val_u_sq F.hq12; rw [hρ_a] at hd
    rw [← C.pow_le_pow_iff (show (2 : ℕ) ≠ 0 by norm_num), one_pow]
    have hle1 : C.a * C.v (C.w F.q₁ - C.w F.q₂) ≤ 1 := (C.vg_mul_le_left' hw_le _).trans_eq (mul_inv_cancel₀ C.a_ne)
    exact C.vg_le_of_mul_right (by rw [hd, one_mul]; exact hle1) (mul_pos C.ha (C.val_w_sub_pos F.hq12))
  -- Step 3: Set up residue coordinates anchored at `α := z q₁ - z pstar` (val `a`)!
  set α : K := C.z F.q₁ - C.z pstar
  have hα_ne : α ≠ 0 := by intro h0; rw [h0, map_zero] at hz1p; exact C.a_ne hz1p.symm
  have hZ0v : C.v (C.z pstar / α) = 1 := by rw [map_div₀, hzpstar_a, hz1p, div_self C.a_ne]
  have htv : C.v ((C.z F.q₂ - C.z pstar) / α) = 1 := by rw [map_div₀, hz2p, hz1p, div_self C.a_ne]
  have h1tv : C.v ((C.z F.q₁ - C.z F.q₂) / α) = 1 := by rw [map_div₀, hρ_a, hz1p, div_self C.a_ne]
  have hW1v : C.v (C.w F.q₁ * α) ≤ 1 := by rw [map_mul, hz1p]; exact (C.vg_mul_le_right' hw1_le _).trans_eq (inv_mul_cancel₀ C.a_ne)
  have hW2v : C.v (C.w F.q₂ * α) ≤ 1 := by rw [map_mul, hz1p]; exact (C.vg_mul_le_right' hw2_le _).trans_eq (inv_mul_cancel₀ C.a_ne)
  have hW0v : C.v (C.w pstar * α) ≤ 1 := by rw [map_mul, hz1p]; exact (C.vg_mul_le_right' hwp_le _).trans_eq (inv_mul_cancel₀ C.a_ne)
  set Z₀ := C.res (C.z pstar / α) hZ0v.le
  set t := C.res ((C.z F.q₂ - C.z pstar) / α) htv.le
  set W₁ := C.res (C.w F.q₁ * α) hW1v
  set W₂ := C.res (C.w F.q₂ * α) hW2v
  set W₀ := C.res (C.w pstar * α) hW0v
  set V₁ := W₁ - W₀
  set V₂ := W₂ - W₀
  set U₁ := C.res (C.u F.q₁ pstar) hu1_eq.le
  set U₂ := C.res (C.u F.q₂ pstar) hu2_eq.le
  set U₃ := C.res (C.u F.q₁ F.q₂) hu3_eq.le
  have hZ0_ne : Z₀ ≠ 0 := C.res_ne_zero_of_eq hZ0v.le hZ0v
  have ht0 : t ≠ 0 := C.res_ne_zero_of_eq htv.le htv
  have h1mt_res : C.res ((C.z F.q₁ - C.z F.q₂) / α) h1tv.le = 1 - t := by
    have heq : (C.z F.q₁ - C.z F.q₂) / α = 1 - (C.z F.q₂ - C.z pstar) / α := by
      field_simp [hα_ne]; dsimp only [α]; ring
    rw [C.res_congr heq h1tv.le (by rw [← heq]; exact h1tv.le),
      C.res_sub (by rw [map_one]) htv.le (by rw [← heq]; exact h1tv.le), C.res_one]
  have ht1 : t ≠ 1 := fun h => C.res_ne_zero_of_eq h1tv.le h1tv (by rw [h1mt_res, h, sub_self])
  have hU1_ne : U₁ ≠ 0 := C.res_ne_zero_of_eq hu1_eq.le hu1_eq
  have hU2_ne : U₂ ≠ 0 := C.res_ne_zero_of_eq hu2_eq.le hu2_eq
  have hU3_ne : U₃ ≠ 0 := C.res_ne_zero_of_eq hu3_eq.le hu3_eq
  have hV1_eq : C.res ((C.w F.q₁ - C.w pstar) * α)
      ((C.V.valuation.map_sub _ _).trans (max_le hW1v hW0v) |> fun h => by rwa [← sub_mul] at h) = V₁ := by
    rw [C.res_congr (sub_mul _ _ _) _ ((C.V.valuation.map_sub _ _).trans (max_le hW1v hW0v)),
      C.res_sub hW1v hW0v _]
  have hV2_eq : C.res ((C.w F.q₂ - C.w pstar) * α)
      ((C.V.valuation.map_sub _ _).trans (max_le hW2v hW0v) |> fun h => by rwa [← sub_mul] at h) = V₂ := by
    rw [C.res_congr (sub_mul _ _ _) _ ((C.V.valuation.map_sub _ _).trans (max_le hW2v hW0v)),
      C.res_sub hW2v hW0v _]
  have hV12_eq : C.res ((C.w F.q₁ - C.w F.q₂) * α)
      ((C.V.valuation.map_sub _ _).trans (max_le hW1v hW2v) |> fun h => by rwa [← sub_mul] at h) = V₁ - V₂ := by
    rw [C.res_congr (sub_mul _ _ _) _ ((C.V.valuation.map_sub _ _).trans (max_le hW1v hW2v)),
      C.res_sub hW1v hW2v _]; dsimp only [V₁, V₂]; ring
  -- Distance equations in `kV`!
  have hd1 : U₁ ^ 2 * V₁ = 1 := by
    have h1 := C.hdist F.q₁ pstar hq1p
    have hV1v : C.v ((C.w F.q₁ - C.w pstar) * α) ≤ 1 := by
      rw [sub_mul]; exact (C.V.valuation.map_sub _ _).trans (max_le hW1v hW0v)
    have hprod : C.u F.q₁ pstar ^ 2 * ((C.w F.q₁ - C.w pstar) * α) = 1 := by dsimp only [α]; linear_combination h1
    rw [← hV1_eq, ← C.res_pow hu1_eq.le 2 (by rw [map_pow, hu1_eq, one_pow]),
      ← C.res_mul _ hV1v (by rw [hprod, map_one])]
    exact (C.res_congr hprod _ (by rw [map_one])).trans (map_one _)
  have hd2 : U₂ ^ 2 * (t * V₂) = 1 := by
    have h2 := C.hdist F.q₂ pstar hq2p
    have hV2v : C.v ((C.w F.q₂ - C.w pstar) * α) ≤ 1 := by
      rw [sub_mul]; exact (C.V.valuation.map_sub _ _).trans (max_le hW2v hW0v)
    have hprod : C.u F.q₂ pstar ^ 2 * (((C.z F.q₂ - C.z pstar) / α) * ((C.w F.q₂ - C.w pstar) * α)) = 1 := by
      field_simp [hα_ne]; linear_combination h2
    rw [← hV2_eq, ← C.res_mul htv.le hV2v (by rw [map_mul, htv, one_mul]; exact hV2v),
      ← C.res_pow hu2_eq.le 2 (by rw [map_pow, hu2_eq, one_pow]),
      ← C.res_mul _ _ (by rw [hprod, map_one])]
    exact (C.res_congr hprod _ (by rw [map_one])).trans (map_one _)
  have hd3 : U₃ ^ 2 * ((1 - t) * (V₁ - V₂)) = 1 := by
    have h3 := C.hdist F.q₁ F.q₂ F.hq12
    have hV12v : C.v ((C.w F.q₁ - C.w F.q₂) * α) ≤ 1 := by
      rw [sub_mul]; exact (C.V.valuation.map_sub _ _).trans (max_le hW1v hW2v)
    have hprod : C.u F.q₁ F.q₂ ^ 2 * (((C.z F.q₁ - C.z F.q₂) / α) * ((C.w F.q₁ - C.w F.q₂) * α)) = 1 := by
      field_simp [hα_ne]; linear_combination h3
    rw [← h1mt_res, ← hV12_eq, ← C.res_mul h1tv.le hV12v (by rw [map_mul, h1tv, one_mul]; exact hV12v),
      ← C.res_pow hu3_eq.le 2 (by rw [map_pow, hu3_eq, one_pow]),
      ← C.res_mul _ _ (by rw [hprod, map_one])]
    exact (C.res_congr hprod _ (by rw [map_one])).trans (map_one _)
  -- COM equation in `kV`!
  have hcom_res : C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂) * t + C.ιR (5 + C.μ) * Z₀ = 0 := by
    have hcz' := C.hcz; rw [F.sum_univ] at hcz'
    have hU_shift : ∑ p ∈ C.U, C.m p * (C.z p - C.z pstar) =
        (∑ p ∈ C.U, C.m p * C.z p) - (∑ p ∈ C.U, C.m p) * C.z pstar := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_m : C.m F.q₁ + C.m F.q₂ + ∑ p ∈ C.U, C.m p = Germ.const ((5 + C.μ : ℝ) : ℂ) := by
      rw [← F.sum_univ, C.sum_m_univ]
    have heq : C.m F.q₁ + C.m F.q₂ * ((C.z F.q₂ - C.z pstar) / α) +
        Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.z pstar / α) =
        -(∑ p ∈ C.U, C.m p * (C.z p - C.z pstar)) / α := by
      field_simp [hα_ne]; dsimp only [α]; linear_combination hcz' + hU_shift - C.z pstar * hsum_m
    have hlt : C.v (C.m F.q₁ + C.m F.q₂ * ((C.z F.q₂ - C.z pstar) / α) +
        Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.z pstar / α)) < 1 := by
      rw [heq, map_div₀, C.v.map_neg, hz1p, C.vg_div_lt_one C.ha]
      exact C.val_sum_lt C.U _ C.a C.ha fun p hp => by
        rw [map_mul, C.val_m, one_mul]; exact (C.hcl p hp pstar hpstarU).trans_lt C.eps_lt_a
    have h5val : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ)) = 1 := C.val_constR (by linarith [C.hμ])
    have ht1' : C.v (C.m F.q₁) ≤ 1 := (C.val_m _).le
    have ht2' : C.v (C.m F.q₂ * ((C.z F.q₂ - C.z pstar) / α)) ≤ 1 := by rw [map_mul, C.val_m, htv, one_mul]
    have ht3' : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ) * (C.z pstar / α)) ≤ 1 := by rw [map_mul, h5val, hZ0v, one_mul]
    have h12' := (C.V.valuation.map_add _ _).trans (max_le ht1' ht2')
    have h0 := C.res_eq_zero_of_lt ((C.V.valuation.map_add _ _).trans (max_le h12' ht3')) hlt
    rw [C.res_add h12' ht3' _, C.res_add ht1' ht2' h12',
      C.res_mul (C.val_m _).le htv.le ht2', C.res_mul h5val.le hZ0v.le ht3',
      C.res_constR, C.res_constR, C.res_constR] at h0
    exact h0
  -- z-equations in `kV`!
  have hz1_res : C.ιR (mass C.μ pstar) * U₁ ^ 3 + C.ιR (mass C.μ F.q₂) * U₃ ^ 3 * (1 - t) = 1 + Z₀ := by
    have h1 := F.fz_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    have heq : (C.m pstar * C.u F.q₁ pstar ^ 3 + C.m F.q₂ * C.u F.q₁ F.q₂ ^ 3 * ((C.z F.q₁ - C.z F.q₂) / α)) -
        (1 + C.z pstar / α) = -(∑ p ∈ C.U.erase pstar, C.fz F.q₁ p) / α := by
      dsimp only [fz]; field_simp [hα_ne]; dsimp only [α]; linear_combination h1
    have hlt : C.v ((C.m pstar * C.u F.q₁ pstar ^ 3 + C.m F.q₂ * C.u F.q₁ F.q₂ ^ 3 * ((C.z F.q₁ - C.z F.q₂) / α)) -
        (1 + C.z pstar / α)) < 1 := by
      rw [heq, map_div₀, C.v.map_neg, hz1p, C.vg_div_lt_one C.ha]; exact hcl_fz1
    have ht1' : C.v (C.m pstar * C.u F.q₁ pstar ^ 3) ≤ 1 := by rw [map_mul, C.val_m, map_pow, hu1_eq, one_pow, one_mul]
    have ht2' : C.v (C.m F.q₂ * C.u F.q₁ F.q₂ ^ 3 * ((C.z F.q₁ - C.z F.q₂) / α)) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, map_pow, hu3_eq, h1tv, one_pow, one_mul, one_mul]
    have hl := (C.V.valuation.map_add _ _).trans (max_le ht1' ht2')
    have hr := (C.V.valuation.map_add _ _).trans (max_le (by rw [map_one]) hZ0v.le)
    have hres := C.res_eq_of_sub_lt hl hr hlt
    rw [C.res_add ht1' ht2' hl, C.res_mul (C.val_m _).le (by rw [map_pow, hu1_eq, one_pow]) ht1',
      C.res_pow hu1_eq.le 3 _, C.res_mul (by rw [map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul]) h1tv.le ht2',
      C.res_mul (C.val_m _).le (by rw [map_pow, hu3_eq, one_pow]) _,
      C.res_pow hu3_eq.le 3 _, h1mt_res, C.res_add (by rw [map_one]) hZ0v.le hr, C.res_one,
      C.res_constR, C.res_constR] at hres
    exact hres
  have hz2_res : C.ιR (mass C.μ pstar) * U₂ ^ 3 * t - C.ιR (mass C.μ F.q₁) * U₃ ^ 3 * (1 - t) = t + Z₀ := by
    have h2 := F.fz_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    have heq : (C.m pstar * C.u F.q₂ pstar ^ 3 * ((C.z F.q₂ - C.z pstar) / α) -
        C.m F.q₁ * C.u F.q₁ F.q₂ ^ 3 * ((C.z F.q₁ - C.z F.q₂) / α)) -
        ((C.z F.q₂ - C.z pstar) / α + C.z pstar / α) =
        -(∑ p ∈ C.U.erase pstar, C.fz F.q₂ p) / α := by
      dsimp only [fz] at h2 ⊢; rw [C.hsym F.q₂ F.q₁] at h2; field_simp [hα_ne]; linear_combination h2
    have hlt : C.v ((C.m pstar * C.u F.q₂ pstar ^ 3 * ((C.z F.q₂ - C.z pstar) / α) -
        C.m F.q₁ * C.u F.q₁ F.q₂ ^ 3 * ((C.z F.q₁ - C.z F.q₂) / α)) -
        ((C.z F.q₂ - C.z pstar) / α + C.z pstar / α)) < 1 := by
      rw [heq, map_div₀, C.v.map_neg, hz1p, C.vg_div_lt_one C.ha]; exact hcl_fz2
    have ht1' : C.v (C.m pstar * C.u F.q₂ pstar ^ 3 * ((C.z F.q₂ - C.z pstar) / α)) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, map_pow, hu2_eq, htv, one_pow, one_mul, one_mul]
    have ht2' : C.v (C.m F.q₁ * C.u F.q₁ F.q₂ ^ 3 * ((C.z F.q₁ - C.z F.q₂) / α)) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, map_pow, hu3_eq, h1tv, one_pow, one_mul, one_mul]
    have hl := (C.V.valuation.map_sub _ _).trans (max_le ht1' ht2')
    have hr := (C.V.valuation.map_add _ _).trans (max_le htv.le hZ0v.le)
    have hres := C.res_eq_of_sub_lt hl hr hlt
    rw [C.res_sub ht1' ht2' hl, C.res_mul (by rw [map_mul, C.val_m, map_pow, hu2_eq, one_pow, one_mul]) htv.le ht1',
      C.res_mul (C.val_m _).le (by rw [map_pow, hu2_eq, one_pow]) _, C.res_pow hu2_eq.le 3 _,
      C.res_mul (by rw [map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul]) h1tv.le ht2',
      C.res_mul (C.val_m _).le (by rw [map_pow, hu3_eq, one_pow]) _, C.res_pow hu3_eq.le 3 _,
      h1mt_res, C.res_add htv.le hZ0v.le hr, C.res_constR, C.res_constR] at hres
    exact hres
  -- w-equations in `kV`!
  have hw1_res : C.ιR (mass C.μ pstar) * U₁ ^ 3 * V₁ + C.ιR (mass C.μ F.q₂) * U₃ ^ 3 * (V₁ - V₂) = V₁ + W₀ := by
    have h1 := F.fw_q1_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h1
    have hV1v : C.v ((C.w F.q₁ - C.w pstar) * α) ≤ 1 := by
      rw [sub_mul]; exact (C.V.valuation.map_sub _ _).trans (max_le hW1v hW0v)
    have hV12v : C.v ((C.w F.q₁ - C.w F.q₂) * α) ≤ 1 := by
      rw [sub_mul]; exact (C.V.valuation.map_sub _ _).trans (max_le hW1v hW2v)
    have heq : (C.m pstar * C.u F.q₁ pstar ^ 3 * ((C.w F.q₁ - C.w pstar) * α) +
        C.m F.q₂ * C.u F.q₁ F.q₂ ^ 3 * ((C.w F.q₁ - C.w F.q₂) * α)) - C.w F.q₁ * α =
        -(∑ p ∈ C.U.erase pstar, C.fw F.q₁ p) * α := by
      dsimp only [fw]; linear_combination α * h1
    have hlt : C.v ((C.m pstar * C.u F.q₁ pstar ^ 3 * ((C.w F.q₁ - C.w pstar) * α) +
        C.m F.q₂ * C.u F.q₁ F.q₂ ^ 3 * ((C.w F.q₁ - C.w F.q₂) * α)) - C.w F.q₁ * α) < 1 := by
      rw [heq, map_mul, C.v.map_neg, hz1p]
      exact (C.vg_mul_lt_right hcl_fw1_lt C.ha).trans_eq (inv_mul_cancel₀ C.a_ne)
    have ht1' : C.v (C.m pstar * C.u F.q₁ pstar ^ 3 * ((C.w F.q₁ - C.w pstar) * α)) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, map_pow, hu1_eq, one_pow, one_mul, one_mul]; exact hV1v
    have ht2' : C.v (C.m F.q₂ * C.u F.q₁ F.q₂ ^ 3 * ((C.w F.q₁ - C.w F.q₂) * α)) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul, one_mul]; exact hV12v
    have hl := (C.V.valuation.map_add _ _).trans (max_le ht1' ht2')
    have hres := C.res_eq_of_sub_lt hl hW1v hlt
    rw [C.res_add ht1' ht2' hl, C.res_mul (by rw [map_mul, C.val_m, map_pow, hu1_eq, one_pow, one_mul]) hV1v ht1',
      C.res_mul (C.val_m _).le (by rw [map_pow, hu1_eq, one_pow]) _, C.res_pow hu1_eq.le 3 _, hV1_eq,
      C.res_mul (by rw [map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul]) hV12v ht2',
      C.res_mul (C.val_m _).le (by rw [map_pow, hu3_eq, one_pow]) _, C.res_pow hu3_eq.le 3 _, hV12_eq,
      C.res_constR, C.res_constR] at hres
    dsimp only [V₁]; linear_combination hres
  have hw2_res : C.ιR (mass C.μ pstar) * U₂ ^ 3 * V₂ - C.ιR (mass C.μ F.q₁) * U₃ ^ 3 * (V₁ - V₂) = V₂ + W₀ := by
    have h2 := F.fw_q2_eq; rw [← Finset.add_sum_erase C.U _ hpstarU] at h2
    have hV2v : C.v ((C.w F.q₂ - C.w pstar) * α) ≤ 1 := by
      rw [sub_mul]; exact (C.V.valuation.map_sub _ _).trans (max_le hW2v hW0v)
    have hV12v : C.v ((C.w F.q₁ - C.w F.q₂) * α) ≤ 1 := by
      rw [sub_mul]; exact (C.V.valuation.map_sub _ _).trans (max_le hW1v hW2v)
    have heq : (C.m pstar * C.u F.q₂ pstar ^ 3 * ((C.w F.q₂ - C.w pstar) * α) -
        C.m F.q₁ * C.u F.q₁ F.q₂ ^ 3 * ((C.w F.q₁ - C.w F.q₂) * α)) - C.w F.q₂ * α =
        -(∑ p ∈ C.U.erase pstar, C.fw F.q₂ p) * α := by
      dsimp only [fw] at h2 ⊢; rw [C.hsym F.q₂ F.q₁] at h2; linear_combination α * h2
    have hlt : C.v ((C.m pstar * C.u F.q₂ pstar ^ 3 * ((C.w F.q₂ - C.w pstar) * α) -
        C.m F.q₁ * C.u F.q₁ F.q₂ ^ 3 * ((C.w F.q₁ - C.w F.q₂) * α)) - C.w F.q₂ * α) < 1 := by
      rw [heq, map_mul, C.v.map_neg, hz1p]
      exact (C.vg_mul_lt_right hcl_fw2_lt C.ha).trans_eq (inv_mul_cancel₀ C.a_ne)
    have ht1' : C.v (C.m pstar * C.u F.q₂ pstar ^ 3 * ((C.w F.q₂ - C.w pstar) * α)) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, map_pow, hu2_eq, one_pow, one_mul, one_mul]; exact hV2v
    have ht2' : C.v (C.m F.q₁ * C.u F.q₁ F.q₂ ^ 3 * ((C.w F.q₁ - C.w F.q₂) * α)) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul, one_mul]; exact hV12v
    have hl := (C.V.valuation.map_sub _ _).trans (max_le ht1' ht2')
    have hres := C.res_eq_of_sub_lt hl hW2v hlt
    rw [C.res_sub ht1' ht2' hl, C.res_mul (by rw [map_mul, C.val_m, map_pow, hu2_eq, one_pow, one_mul]) hV2v ht1',
      C.res_mul (C.val_m _).le (by rw [map_pow, hu2_eq, one_pow]) _, C.res_pow hu2_eq.le 3 _, hV2_eq,
      C.res_mul (by rw [map_mul, C.val_m, map_pow, hu3_eq, one_pow, one_mul]) hV12v ht2',
      C.res_mul (C.val_m _).le (by rw [map_pow, hu3_eq, one_pow]) _, C.res_pow hu3_eq.le 3 _, hV12_eq,
      C.res_constR, C.res_constR] at hres
    dsimp only [V₂]; linear_combination hres
  -- Energy equation in `kV` via `C.virial_decomp F.p₀`!
  have hc_res : C.ιR C.c = C.ιR (mass C.μ F.q₁ * mass C.μ F.q₂) * U₃ +
      C.ιR (mass C.μ F.q₁ * mass C.μ pstar) * U₁ + C.ιR (mass C.μ F.q₂ * mass C.μ pstar) * U₂ := by
    have h2val : C.v (2 : K) = 1 := by
      change C.v (Germ.const ((2 : ℝ) : ℂ)) = 1; exact C.val_constR (by norm_num)
    have herr_lt : C.v (Germ.const (C.c : ℂ) - (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ +
        C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + C.m F.q₂ * C.m pstar * C.u F.q₂ pstar)) < 1 := by
      suffices h2 : C.v (2 * (Germ.const (C.c : ℂ) - (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ +
          C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + C.m F.q₂ * C.m pstar * C.u F.q₂ pstar))) < 1 by
        rwa [map_mul, h2val, one_mul] at h2
      have hvd := C.virial_decomp F.p₀
      simp_rw [F.sum_compl] at hvd
      rw [C.hdiag F.q₁, C.hdiag F.q₂, mul_zero, mul_zero, zero_add, add_zero, C.hsym F.q₂ F.q₁] at hvd
      have hs1 : ∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p =
          C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + ∑ p ∈ C.U.erase pstar, C.m F.q₁ * C.m p * C.u F.q₁ p :=
        (Finset.add_sum_erase C.U _ hpstarU).symm
      have hs2 : ∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p =
          C.m F.q₂ * C.m pstar * C.u F.q₂ pstar + ∑ p ∈ C.U.erase pstar, C.m F.q₂ * C.m p * C.u F.q₂ p :=
        (Finset.add_sum_erase C.U _ hpstarU).symm
      have heq : 2 * (Germ.const (C.c : ℂ) - (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ +
          C.m F.q₁ * C.m pstar * C.u F.q₁ pstar + C.m F.q₂ * C.m pstar * C.u F.q₂ pstar)) =
          2 * (∑ p ∈ C.U, C.m p * (C.z p - C.z F.p₀) * C.w p) +
          2 * (∑ p ∈ C.U.erase pstar, C.m F.q₁ * C.m p * C.u F.q₁ p) +
          2 * (∑ p ∈ C.U.erase pstar, C.m F.q₂ * C.m p * C.u F.q₂ p) +
          2 * (∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p)) +
          2 * (∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p)) := by
        linear_combination hvd + 2 * hs1 + 2 * hs2
      rw [heq]
      have hlt_u1 : C.v (∑ p ∈ C.U.erase pstar, C.m F.q₁ * C.m p * C.u F.q₁ p) < 1 :=
        C.val_sum_lt (C.U.erase pstar) _ 1 zero_lt_one fun p hp => by
          rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]
          exact C.val_clean_u_lt_of_eq_a (F.q1_ne_p (Finset.mem_of_mem_erase hp))
            (hclean1 p hp) (F.r1_eq (Finset.mem_of_mem_erase hp))
      have hlt_u2 : C.v (∑ p ∈ C.U.erase pstar, C.m F.q₂ * C.m p * C.u F.q₂ p) < 1 :=
        C.val_sum_lt (C.U.erase pstar) _ 1 zero_lt_one fun p hp => by
          rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]
          exact C.val_clean_u_lt_of_eq_a (F.q2_ne_p (Finset.mem_of_mem_erase hp))
            (hclean2 p hp) (by rw [F.r2_eq (Finset.mem_of_mem_erase hp), hr2_a])
      have hlt_e1 : C.v (∑ p ∈ C.U, C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p)) < 1 :=
        C.val_sum_lt C.U _ 1 zero_lt_one fun p hp => by
          have hrew : C.m F.q₁ * C.m p * C.u F.q₁ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₁ - C.w p) =
              C.m F.q₁ * (C.z p - C.z F.p₀) * C.fw F.q₁ p := by dsimp only [fw]; ring
          rw [hrew, map_mul, map_mul, C.val_m, one_mul]
          have hfw_le : C.v (C.fw F.q₁ p) ≤ C.a⁻¹ := by
            by_cases hpp : p = pstar
            · subst hpp; exact hfw1p_le
            · exact (C.val_clean_fw_lt_of_eq_a (F.q1_ne_p hp) (hclean1 p (Finset.mem_erase.mpr ⟨hpp, hp⟩))
                (F.r1_eq hp)).le
          exact (mul_le_mul' (C.hcl p hp F.p₀ F.hp₀) (hfw_le.trans C.inv_a_lt_b.le)).trans_lt C.eps_mul_b_lt_one
      have hlt_e2 : C.v (∑ p ∈ C.U, C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p)) < 1 :=
        C.val_sum_lt C.U _ 1 zero_lt_one fun p hp => by
          have hrew : C.m F.q₂ * C.m p * C.u F.q₂ p ^ 3 * (C.z p - C.z F.p₀) * (C.w F.q₂ - C.w p) =
              C.m F.q₂ * (C.z p - C.z F.p₀) * C.fw F.q₂ p := by dsimp only [fw]; ring
          rw [hrew, map_mul, map_mul, C.val_m, one_mul]
          have hfw_le : C.v (C.fw F.q₂ p) ≤ C.a⁻¹ := by
            by_cases hpp : p = pstar
            · subst hpp; exact hfw2p_le
            · exact (C.val_clean_fw_lt_of_eq_a (F.q2_ne_p hp) (hclean2 p (Finset.mem_erase.mpr ⟨hpp, hp⟩))
                (by rw [F.r2_eq hp, hr2_a])).le
          exact (mul_le_mul' (C.hcl p hp F.p₀ F.hp₀) (hfw_le.trans C.inv_a_lt_b.le)).trans_lt C.eps_mul_b_lt_one
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_e2))
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_e1))
      refine (C.V.valuation.map_add _ _).trans_lt (max_lt ?_ (by rw [map_mul, h2val, one_mul]; exact hlt_u2))
      exact (C.V.valuation.map_add _ _).trans_lt (max_lt
        (by rw [map_mul, h2val, one_mul]; exact C.virial_U_lt F.hp₀)
        (by rw [map_mul, h2val, one_mul]; exact hlt_u1))
    have ht3 : C.v (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu3_eq.le
    have ht1 : C.v (C.m F.q₁ * C.m pstar * C.u F.q₁ pstar) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu1_eq.le
    have ht2 : C.v (C.m F.q₂ * C.m pstar * C.u F.q₂ pstar) ≤ 1 := by
      rw [map_mul, map_mul, C.val_m, C.val_m, one_mul, one_mul]; exact hu2_eq.le
    have htot : C.v (C.m F.q₁ * C.m F.q₂ * C.u F.q₁ F.q₂ + C.m F.q₁ * C.m pstar * C.u F.q₁ pstar +
        C.m F.q₂ * C.m pstar * C.u F.q₂ pstar) ≤ 1 :=
      (C.V.valuation.map_add _ _).trans (max_le ((C.V.valuation.map_add _ _).trans (max_le ht3 ht1)) ht2)
    have hres := C.res_eq_of_sub_lt ((C.V.valuation_le_one_iff _).mpr (C.hv _)) htot herr_lt
    rw [C.res_add ((C.V.valuation.map_add _ _).trans (max_le ht3 ht1)) ht2 htot,
      C.res_add ht3 ht1 _,
      C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu3_eq.le ht3,
      C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu1_eq.le ht1,
      C.res_mul (by rw [map_mul, C.val_m, C.val_m, one_mul]) hu2_eq.le ht2,
      C.res_mul (C.val_m _).le (C.val_m _).le _,
      C.res_mul (C.val_m _).le (C.val_m _).le _,
      C.res_mul (C.val_m _).le (C.val_m _).le _] at hres
    simpa only [C.res_constR, map_mul] using hres
  -- Step 4: Lagrange vs Euler split via `δ₁ = (1 - (m₁ + m₂) U₃³) - m_p U₁³`!
  set δ₁ := 1 - (C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂)) * U₃ ^ 3 - C.ιR (mass C.μ pstar) * U₁ ^ 3
  set δ₂ := 1 - (C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂)) * U₃ ^ 3 - C.ιR (mass C.μ pstar) * U₂ ^ 3
  have hδz : δ₁ = δ₂ * t := by dsimp only [δ₁, δ₂]; linear_combination -(hz1_res - hz2_res)
  have hδw : δ₁ * V₁ = δ₂ * V₂ := by dsimp only [δ₁, δ₂]; linear_combination -(hw1_res - hw2_res)
  by_cases hδ1 : δ₁ = 0
  · -- Lagrange branch: `U₃³ = 1/(5 + μ)`, `m_p U₁³ = m_p U₂³ = M_U/(5 + μ)`!
    have hδ2 : δ₂ = 0 := (mul_eq_zero.mp (hδz.symm.trans hδ1)).resolve_right ht0
    have hZ0_u3 : C.ιR (5 + C.μ) * Z₀ * U₃ ^ 3 = Z₀ := by
      have h1 : C.ιR (mass C.μ pstar) * U₁ ^ 3 = 1 - (C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂)) * U₃ ^ 3 := by
        dsimp only [δ₁] at hδ1; linear_combination -hδ1
      linear_combination hz1_res - h1 + U₃ ^ 3 * hcom_res
    have h5ne : C.ιR (5 + C.μ) ≠ 0 := by rw [← map_zero C.ιR]; exact C.ιR_injective.ne (by linarith [C.hμ])
    have hden_ne : C.ιR (mass C.μ pstar * (5 + C.μ)) ≠ 0 := by
      rw [← map_zero C.ιR]; exact C.ιR_injective.ne (mul_pos (C.mass_pos pstar) (by linarith [C.hμ])).ne'
    have hu3_cube : U₃ ^ 3 = C.ιR (1 / (5 + C.μ)) := by
      have hmul : Z₀ * (C.ιR (5 + C.μ) * U₃ ^ 3 - 1) = 0 := by linear_combination hZ0_u3
      have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hZ0_ne)
      rw [map_div₀, map_one]; exact eq_div_of_mul_eq h5ne (by linear_combination h1)
    have hu1_cube : U₁ ^ 3 = C.ιR ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂) / (mass C.μ pstar * (5 + C.μ))) := by
      rw [map_div₀]; apply eq_div_of_mul_eq hden_ne
      have h1 : C.ιR (5 + C.μ) * U₃ ^ 3 = 1 := by
        rw [hu3_cube, map_div₀, map_one, mul_div_cancel₀ _ h5ne]
      simp only [map_sub, map_mul]
      dsimp only [δ₁] at hδ1
      linear_combination -C.ιR (5 + C.μ) * hδ1 - (C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂)) * h1
    have hu2_cube : U₂ ^ 3 = C.ιR ((5 + C.μ - mass C.μ F.q₁ - mass C.μ F.q₂) / (mass C.μ pstar * (5 + C.μ))) := by
      rw [map_div₀]; apply eq_div_of_mul_eq hden_ne
      have h1 : C.ιR (5 + C.μ) * U₃ ^ 3 = 1 := by
        rw [hu3_cube, map_div₀, map_one, mul_div_cancel₀ _ h5ne]
      simp only [map_sub, map_mul]
      dsimp only [δ₂] at hδ2
      linear_combination -C.ιR (5 + C.μ) * hδ2 - (C.ιR (mass C.μ F.q₁) + C.ιR (mass C.μ F.q₂)) * h1
    have hA3_le : 1 / (5 + C.μ) ≤ 1 / (mass C.μ F.q₁ + mass C.μ F.q₂) :=
      one_div_le_one_div_of_le (add_pos (C.mass_pos F.q₁) (C.mass_pos F.q₂)) (by linarith [F.MU_pos])
    exact C.three_cube_contradiction F.hq12 hpstarU hpstarU F.q1_notU F.q2_notU
      (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos pstar).le (by linarith [C.hμ])))
      (div_nonneg F.MU_pos.le (mul_nonneg (C.mass_pos pstar).le (by linarith [C.hμ])))
      (div_nonneg zero_le_one (by linarith [C.hμ]))
      le_rfl le_rfl hA3_le hu1_eq.le hu2_eq.le hu3_eq.le hu1_cube hu2_cube hu3_cube hc_res
  · -- Euler branch: `δ₁ ≠ 0 ⇒ V₂ = t * V₁ ⇒ U₂ = e₂ U₁ / t, U₃ = e₃ U₁ / (1 - t)`!
    have hδ2 : δ₂ ≠ 0 := fun h => hδ1 (by rw [hδz, h, zero_mul])
    have hV2_eq_tV1 : V₂ = t * V₁ := by
      have h1 : δ₂ * (V₂ - t * V₁) = 0 := by linear_combination -hδw + V₁ * hδz
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hδ2)
    have hV1_ne : V₁ ≠ 0 := fun h => by rw [h, mul_zero] at hd1; exact zero_ne_one hd1
    have h1t : (1 : IsLocalRing.ResidueField C.V) - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    have hU2_sq : (U₂ * t) ^ 2 = U₁ ^ 2 := by
      have h1 : V₁ * ((U₂ * t) ^ 2 - U₁ ^ 2) = 0 := by
        rw [hV2_eq_tV1] at hd2; linear_combination hd2 - hd1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hV1_ne)
    have hU3_sq : (U₃ * (1 - t)) ^ 2 = U₁ ^ 2 := by
      have h1 : V₁ * ((U₃ * (1 - t)) ^ 2 - U₁ ^ 2) = 0 := by
        rw [hV2_eq_tV1] at hd3; linear_combination hd3 - hd1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hV1_ne)
    obtain ⟨e₂, he₂, hU2_eq⟩ : ∃ e₂ : ℝ, (e₂ = 1 ∨ e₂ = -1) ∧ U₂ = C.ιR e₂ * U₁ / t := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hU2_sq with h | h
      · exact ⟨1, Or.inl rfl, by rw [map_one, one_mul]; exact eq_div_of_mul_eq ht0 h⟩
      · exact ⟨-1, Or.inr rfl, by rw [map_neg, map_one, neg_one_mul]; exact eq_div_of_mul_eq ht0 (by linear_combination h)⟩
    obtain ⟨e₃, he₃, hU3_eq⟩ : ∃ e₃ : ℝ, (e₃ = 1 ∨ e₃ = -1) ∧ U₃ = C.ιR e₃ * U₁ / (1 - t) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hU3_sq with h | h
      · exact ⟨1, Or.inl rfl, by rw [map_one, one_mul]; exact eq_div_of_mul_eq h1t h⟩
      · exact ⟨-1, Or.inr rfl, by rw [map_neg, map_one, neg_one_mul]; exact eq_div_of_mul_eq h1t (by linear_combination h)⟩
    have he2_cube : C.ιR e₂ ^ 3 = C.ιR e₂ := by rcases he₂ with rfl | rfl <;> simp [pow_succ]
    have he3_cube : C.ιR e₃ ^ 3 = C.ιR e₃ := by rcases he₃ with rfl | rfl <;> simp [pow_succ]
    have hE1 : C.ιR (5 + C.μ) * U₁ ^ 3 * (C.ιR (mass C.μ pstar) + C.ιR (mass C.μ F.q₂ * e₃) / (1 - t) ^ 2) =
        C.ιR (5 + C.μ - mass C.μ F.q₁) - C.ιR (mass C.μ F.q₂) * t := by
      rw [hU3_eq] at hz1_res
      rw [map_sub, map_mul]
      field_simp [h1t] at hz1_res ⊢
      linear_combination C.ιR (5 + C.μ) * hz1_res + (1 - t) ^ 2 * hcom_res -
        C.ιR (5 + C.μ) * C.ιR (mass C.μ F.q₂) * U₁ ^ 3 * he3_cube
    have hE2 : C.ιR (5 + C.μ) * U₁ ^ 3 * (C.ιR (mass C.μ pstar * e₂) / t ^ 2 - C.ιR (mass C.μ F.q₁ * e₃) / (1 - t) ^ 2) =
        C.ιR (5 + C.μ - mass C.μ F.q₂) * t - C.ιR (mass C.μ F.q₁) := by
      rw [hU2_eq, hU3_eq] at hz2_res
      rw [map_sub, map_mul, map_mul]
      field_simp [ht0, h1t] at hz2_res ⊢
      linear_combination C.ιR (5 + C.μ) * hz2_res + t ^ 2 * (1 - t) ^ 2 * hcom_res -
        C.ιR (5 + C.μ) * C.ιR (mass C.μ pstar) * U₁ ^ 3 * (1 - t) ^ 2 * he2_cube +
        C.ιR (5 + C.μ) * C.ιR (mass C.μ F.q₁) * U₁ ^ 3 * t ^ 2 * he3_cube
    have hec : C.ιR C.c = U₁ * (C.ιR (mass C.μ F.q₁ * mass C.μ pstar) +
        C.ιR (mass C.μ F.q₂ * mass C.μ pstar * e₂) / t +
        C.ιR (mass C.μ F.q₁ * mass C.μ F.q₂ * e₃) / (1 - t)) := by
      rw [hU2_eq, hU3_eq] at hc_res
      simp only [map_mul] at hc_res ⊢
      field_simp [ht0, h1t] at hc_res ⊢
      linear_combination hc_res
    exact F.case_3B_small_eq_euler hpstarU he₂ he₃ ht0 ht1 hU1_ne hE1 hE2 hec

/-- Subcase 3B-small master dispatcher (`A ≤ a`). -/
lemma case_3B_small (hr2_big : 1 < C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3)
    {pstar : Fin 6} (hpstarU : pstar ∈ C.U)
    (hcl1 : C.v (C.w F.q₁ - C.w pstar) < C.b) (hcl2 : C.v (C.w F.q₂ - C.w pstar) < C.b)
    (hA_le : max (C.v (C.fz F.q₁ pstar)) (max (C.v (C.fz F.q₂ pstar)) (C.v (C.fz F.q₁ F.q₂))) ≤ C.a) : False := by
  have hclean1 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₁ - C.w p) = C.b := by
    intro p hp; refine le_antisymm (C.val_w_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    exact Finset.ne_of_mem_erase hp (C.unique_w_close (Finset.mem_of_mem_erase hp) hpstarU hlt hcl1)
  have hclean2 : ∀ p ∈ C.U.erase pstar, C.v (C.w F.q₂ - C.w p) = C.b := by
    intro p hp; refine le_antisymm (C.val_w_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    exact Finset.ne_of_mem_erase hp (C.unique_w_close (Finset.mem_of_mem_erase hp) hpstarU hlt hcl2)
  have hfz1_le : C.v (C.fz F.q₁ pstar) ≤ C.a := (le_max_left _ _).trans hA_le
  have hfz2_le : C.v (C.fz F.q₂ pstar) ≤ C.a := ((le_max_left _ _).trans (le_max_right _ _)).trans hA_le
  have hfz12_le : C.v (C.fz F.q₁ F.q₂) ≤ C.a := ((le_max_right _ _).trans (le_max_right _ _)).trans hA_le
  rcases lt_or_eq_of_le F.hr2 with hr2_lt | hr2_a
  · exact F.case_3B_small_r2_lt hr2_big hpstarU hclean1 hclean2 hfz1_le hfz2_le hfz12_le hr2_lt
  · rcases lt_or_eq_of_le (C.val_z_sub_le F.q₁ F.q₂) with hρ_lt | hρ_a
    · exact F.case_3B_small_rho_lt hpstarU hclean1 hclean2 hfz1_le hfz2_le hr2_a hρ_lt
    · exact F.case_3B_small_eq hpstarU hclean1 hclean2 hfz1_le hfz2_le hfz12_le hr2_a hρ_a

end Card4

/-! ### Section 8: Top-Level `|U| = 4` Dispatch & `OMA.solution` -/

lemma case_card_4 (C : Ctx) (h4 : C.U.card = 4) : False := by
  have hUc_card : C.Uᶜ.card = 2 := by
    have h1 := Finset.card_add_card_compl C.U
    rw [Fintype.card_fin, h4] at h1; omega
  obtain ⟨qA, qB, hqAB, hUc_eq⟩ := Finset.card_eq_two.mp hUc_card
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < C.U.card by omega)
  -- Order `{q₁, q₂} = {qA, qB}` so `v(z q₂ - z p₀) ≤ v(z q₁ - z p₀)`.
  obtain ⟨q₁, q₂, hq12, hUc, hr2_le⟩ :
      ∃ q₁ q₂ : Fin 6, q₁ ≠ q₂ ∧ C.Uᶜ = {q₁, q₂} ∧
        C.v (C.z q₂ - C.z p₀) ≤ C.v (C.z q₁ - C.z p₀) := by
    rcases le_total (C.v (C.z qB - C.z p₀)) (C.v (C.z qA - C.z p₀)) with h | h
    · exact ⟨qA, qB, hqAB, hUc_eq, h⟩
    · exact ⟨qB, qA, hqAB.symm, by rw [hUc_eq, Finset.pair_comm], h⟩
  -- Prove `v(z q₁ - z p₀) = a` (else all `z i - z p₀` have val `< a`, forcing all `z i < a`, contradicting `hatt`).
  have hr1 : C.v (C.z q₁ - C.z p₀) = C.a := by
    refine le_antisymm (C.val_z_sub_le _ _) ?_
    by_contra hlt; push Not at hlt
    have hall : ∀ i : Fin 6, C.v (C.z i - C.z p₀) < C.a := by
      intro i
      by_cases hiU : i ∈ C.U
      · exact (C.hcl i hiU p₀ hp₀).trans_lt C.eps_lt_a
      · have hiUc : i ∈ C.Uᶜ := Finset.mem_compl.mpr hiU
        rw [hUc, Finset.mem_insert, Finset.mem_singleton] at hiUc
        rcases hiUc with rfl | rfl
        · exact hlt
        · exact hr2_le.trans_lt hlt
    have hzp0_lt : C.v (C.z p₀) < C.a := by
      have h5val : C.v (Germ.const ((5 + C.μ : ℝ) : ℂ)) = 1 := C.val_constR (by linarith [C.hμ])
      have heq : Germ.const ((5 + C.μ : ℝ) : ℂ) * C.z p₀ = -(∑ i : Fin 6, C.m i * (C.z i - C.z p₀)) := by
        have h1 : ∑ i : Fin 6, C.m i * (C.z i - C.z p₀) =
            (∑ i : Fin 6, C.m i * C.z i) - (∑ i : Fin 6, C.m i) * C.z p₀ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [C.hcz, C.sum_m_univ] at h1; linear_combination h1
      have hv := congrArg C.v heq
      rw [map_mul, h5val, one_mul, C.v.map_neg] at hv
      rw [hv]
      exact C.val_sum_lt Finset.univ _ C.a C.ha fun i _ => by rw [map_mul, C.val_m, one_mul]; exact hall i
    obtain ⟨i₀, hi0z, _⟩ := C.hatt
    have hi0_lt : C.v (C.z i₀) < C.a := by
      rw [show C.z i₀ = (C.z i₀ - C.z p₀) + C.z p₀ by ring]
      exact (C.V.valuation.map_add _ _).trans_lt (max_lt (hall i₀) hzp0_lt)
    exact hi0_lt.ne hi0z
  let F : Card4 C := ⟨q₁, q₂, hq12, hUc, p₀, hp₀, hr1, hr2_le.trans_eq hr1⟩
  by_cases hr2_sm : C.v (C.z F.q₂ - C.z F.p₀) * C.a ^ 2 * C.b ^ 3 ≤ 1
  · exact F.case_r2_small hr2_sm
  · push Not at hr2_sm
    by_cases h1 : ∃ p₁ ∈ C.U, C.v (C.w F.q₁ - C.w p₁) < C.b
    · obtain ⟨p₁, hp1U, hcl1⟩ := h1
      by_cases h2 : ∃ p₂ ∈ C.U, C.v (C.w F.q₂ - C.w p₂) < C.b
      · obtain ⟨p₂, hp2U, hcl2⟩ := h2
        by_cases hp12 : p₁ = p₂
        · subst hp12
          by_cases hA : C.a < max (C.v (C.fz F.q₁ p₁)) (max (C.v (C.fz F.q₂ p₁)) (C.v (C.fz F.q₁ F.q₂)))
          · exact F.case_3B_large hr2_sm hp1U hcl1 hcl2 hA
          · push Not at hA
            exact F.case_3B_small hr2_sm hp1U hcl1 hcl2 hA
        · exact F.case_3A hr2_sm hp1U hp2U hp12 hcl1 hcl2
      · push Not at h2
        have hno2 : ∀ p ∈ C.U, C.v (C.w F.q₂ - C.w p) = C.b :=
          fun p hp => le_antisymm (C.val_w_sub_le _ _) (h2 p hp)
        exact F.case_2 hr2_sm (Or.inl ⟨rfl, rfl⟩) hp1U hcl1 hno2
    · push Not at h1
      have hno1 : ∀ p ∈ C.U, C.v (C.w F.q₁ - C.w p) = C.b :=
        fun p hp => le_antisymm (C.val_w_sub_le _ _) (h1 p hp)
      by_cases h2 : ∃ p₂ ∈ C.U, C.v (C.w F.q₂ - C.w p₂) < C.b
      · obtain ⟨p₂, hp2U, hcl2⟩ := h2
        exact F.case_2 hr2_sm (Or.inr ⟨rfl, rfl⟩) hp2U hcl2 hno1
      · push Not at h2
        have hno2 : ∀ p ∈ C.U, C.v (C.w F.q₂ - C.w p) = C.b :=
          fun p hp => le_antisymm (C.val_w_sub_le _ _) (h2 p hp)
        exact F.case_1 hr2_sm hno1 hno2

lemma contradiction (C : Ctx) : False := by
  have hle6 : C.U.card ≤ 6 := by simpa using Finset.card_le_univ C.U
  have h4 := C.hU4
  have hcases : C.U.card = 4 ∨ C.U.card = 5 ∨ C.U.card = 6 := by omega
  rcases hcases with h | h | h
  · exact C.case_card_4 h
  · exact C.case_card_5 h
  · exact C.case_card_6 h

end Ctx
end SixBodyH3

theorem OMA.solution :
    OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R3.H3 := by
  intro μ hμ; dsimp only
  intro c z w u V a b hc hstrict hsym hdiag hdist hcz hrz hcw hrw hen hv ha hb hab gz gw hatt
  rintro ⟨D, U, hD, hU4, hcl, hsep, hout⟩
  exact SixBodyH3.Ctx.contradiction
    { μ := μ, hμ := hμ, c := c, hc := hc, hstrict := hstrict,
      z := z, w := w, u := u, V := V, a := a, b := b,
      hsym := hsym, hdiag := hdiag, hdist := hdist,
      hcz := hcz, hrz := hrz, hcw := hcw, hrw := hrw, hen := hen,
      hv := hv, ha := ha, hb := hb, hab := hab,
      gz := gz, gw := gw, hatt := hatt,
      D := D, U := U, hD := hD, hU4 := hU4, hcl := hcl, hsep := hsep, hout := hout }
