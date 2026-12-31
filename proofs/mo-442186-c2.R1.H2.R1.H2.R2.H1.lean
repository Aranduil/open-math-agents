import OMAReductions.R_mo_442186_c2_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open OMA.R_mo_442186_c2_R1_H2_R1
open OMA.R_mo_442186_c2_R1_H2_R1_H2_R2
open scoped Quaternion TensorProduct NumberField Matrix

namespace OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H1

noncomputable section

abbrev QAlg (p : ℕ) := QuaternionAt ℚ ((p : ℚ), (-2 : ℚ))

/-! ### Section 1: SU(1,1), PSU(1,1), Disk action, and Klein coordinates -/

structure SU11 where
  α : ℂ
  β : ℂ
  det_eq : Complex.normSq α - Complex.normSq β = 1

namespace SU11

private lemma ext {a b : SU11} (hα : a.α = b.α) (hβ : a.β = b.β) : a = b := by
  cases a; cases b; congr

private lemma normSq_mul_sub (α₁ β₁ α₂ β₂ : ℂ) :
    Complex.normSq (α₁ * α₂ + β₁ * star β₂) - Complex.normSq (α₁ * β₂ + β₁ * star α₂) =
      (Complex.normSq α₁ - Complex.normSq β₁) * (Complex.normSq α₂ - Complex.normSq β₂) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

instance : One SU11 := ⟨⟨1, 0, by simp⟩⟩

instance : Mul SU11 :=
  ⟨fun g h => ⟨g.α * h.α + g.β * star h.β, g.α * h.β + g.β * star h.α, by
    rw [normSq_mul_sub, g.det_eq, h.det_eq, mul_one]⟩⟩

instance : Inv SU11 :=
  ⟨fun g => ⟨star g.α, -g.β, by simp [Complex.normSq_conj, g.det_eq]⟩⟩

@[simp] lemma one_α : (1 : SU11).α = 1 := rfl
@[simp] lemma one_β : (1 : SU11).β = 0 := rfl
@[simp] lemma mul_α (g h : SU11) : (g * h).α = g.α * h.α + g.β * star h.β := rfl
@[simp] lemma mul_β (g h : SU11) : (g * h).β = g.α * h.β + g.β * star h.α := rfl
@[simp] lemma inv_α (g : SU11) : g⁻¹.α = star g.α := rfl
@[simp] lemma inv_β (g : SU11) : g⁻¹.β = -g.β := rfl

instance : Group SU11 where
  mul_assoc a b c := by
    apply SU11.ext <;> simp [mul_add, add_mul, mul_assoc] <;> ring
  one_mul a := by apply SU11.ext <;> simp
  mul_one a := by apply SU11.ext <;> simp
  inv_mul_cancel a := by
    apply SU11.ext
    · simp only [mul_α, inv_α, inv_β, one_α]
      have h1 : star a.α * a.α = (Complex.normSq a.α : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have h2 : a.β * star a.β = (Complex.normSq a.β : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [h1, neg_mul, h2, ← sub_eq_add_neg, ← Complex.ofReal_sub, a.det_eq]
      simp
    · simp only [mul_β, inv_α, inv_β, one_β]
      ring

def negOne : SU11 := ⟨-1, 0, by simp⟩

lemma negOne_mul (g : SU11) : negOne * g = ⟨-g.α, -g.β, by simp [g.det_eq]⟩ := by
  apply SU11.ext <;> simp [negOne]

lemma mul_negOne (g : SU11) : g * negOne = ⟨-g.α, -g.β, by simp [g.det_eq]⟩ := by
  apply SU11.ext <;> simp [negOne]

lemma negOne_sq : negOne * negOne = 1 := by
  apply SU11.ext <;> simp [negOne]

def signSubgroup : Subgroup SU11 where
  carrier := {g | g = 1 ∨ g = negOne}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · left; simp
    · right; simp
    · right; simp
    · left; exact negOne_sq
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · left; simp
    · right; apply SU11.ext <;> simp [negOne]

instance : signSubgroup.Normal where
  conj_mem n hn g := by
    rcases hn with rfl | rfl
    · left; simp
    · right
      rw [mul_negOne, ← negOne_mul, mul_assoc, mul_inv_cancel, mul_one]

def conjW2SU : SU11 ≃* SU11 where
  toFun g := ⟨g.α, -g.β, by simp [g.det_eq]⟩
  invFun g := ⟨g.α, -g.β, by simp [g.det_eq]⟩
  left_inv g := by apply SU11.ext <;> simp
  right_inv g := by apply SU11.ext <;> simp
  map_mul' g h := by apply SU11.ext <;> simp <;> ring

lemma alpha_ne_zero (g : SU11) : g.α ≠ 0 := by
  intro h
  have := g.det_eq
  rw [h, Complex.normSq_zero] at this
  have hβ : 0 ≤ Complex.normSq g.β := Complex.normSq_nonneg g.β
  linarith

lemma normSq_alpha_ge_one (g : SU11) : 1 ≤ Complex.normSq g.α := by
  have := g.det_eq
  have hβ : 0 ≤ Complex.normSq g.β := Complex.normSq_nonneg g.β
  linarith

end SU11

abbrev PSU11 := SU11 ⧸ SU11.signSubgroup

def conjW2 : PSU11 ≃* PSU11 :=
  QuotientGroup.congr SU11.signSubgroup SU11.signSubgroup SU11.conjW2SU (by
    ext g
    simp only [Subgroup.mem_map, SU11.signSubgroup, Subgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; apply SU11.ext <;> simp [SU11.conjW2SU]
      · right; apply SU11.ext <;> simp [SU11.conjW2SU, SU11.negOne]
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl, by apply SU11.ext <;> simp [SU11.conjW2SU]⟩
      · exact ⟨SU11.negOne, Or.inr rfl, by apply SU11.ext <;> simp [SU11.conjW2SU, SU11.negOne]⟩)

abbrev Disk := { z : ℂ // Complex.normSq z < 1 }

namespace Disk

def zero : Disk := ⟨0, by simp⟩

def neg (z : Disk) : Disk := ⟨-z.1, by simpa using z.2⟩

lemma neg_neg (z : Disk) : neg (neg z) = z := by ext; simp [neg]

lemma denom_normSq_sub (g : SU11) (z : ℂ) :
    Complex.normSq (star g.β * z + star g.α) - Complex.normSq (g.α * z + g.β) =
      1 - Complex.normSq z := by
  have h : Complex.normSq (star g.β * z + star g.α) - Complex.normSq (g.α * z + g.β) =
      (Complex.normSq g.α - Complex.normSq g.β) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h, g.det_eq, one_mul]

lemma denom_ne_zero (g : SU11) (z : Disk) : star g.β * z.1 + star g.α ≠ 0 := by
  intro h
  have h1 := denom_normSq_sub g z.1
  rw [h, Complex.normSq_zero] at h1
  have h2 : 0 ≤ Complex.normSq (g.α * z.1 + g.β) := Complex.normSq_nonneg _
  linarith [z.2]

def actSU (g : SU11) (z : Disk) : Disk :=
  ⟨(g.α * z.1 + g.β) / (star g.β * z.1 + star g.α), by
    rw [map_div₀]
    have hd : 0 < Complex.normSq (star g.β * z.1 + star g.α) :=
      Complex.normSq_pos.mpr (denom_ne_zero g z)
    rw [div_lt_one hd]
    linarith [denom_normSq_sub g z.1, z.2]⟩

lemma actSU_one (z : Disk) : actSU 1 z = z := by
  ext; simp [actSU]

lemma actSU_mul (g h : SU11) (z : Disk) : actSU (g * h) z = actSU g (actSU h z) := by
  ext
  simp only [actSU, SU11.mul_α, SU11.mul_β]
  have hd1 : star h.β * z.1 + star h.α ≠ 0 := denom_ne_zero h z
  have hd2 : star g.β * ((h.α * z.1 + h.β) / (star h.β * z.1 + star h.α)) + star g.α ≠ 0 :=
    denom_ne_zero g (actSU h z)
  have hd3 : star (g.α * h.β + g.β * star h.α) * z.1 + star (g.α * h.α + g.β * star h.β) ≠ 0 :=
    denom_ne_zero (g * h) z
  field_simp [hd1, hd2, hd3]
  simp only [star_add, star_mul, star_star]
  ring

lemma actSU_negOne (z : Disk) : actSU SU11.negOne z = z := by
  ext; simp [actSU, SU11.negOne]

lemma actSU_conjW2 (g : SU11) (z : Disk) :
    actSU (SU11.conjW2SU g) (neg z) = neg (actSU g z) := by
  ext
  simp only [actSU, SU11.conjW2SU, neg, MulEquiv.coe_mk, Equiv.coe_fn_mk, star_neg, mul_neg,
    neg_mul]
  rw [← neg_add, neg_div, _root_.neg_neg]

def act (g : PSU11) (z : Disk) : Disk :=
  Quotient.liftOn' g (fun u => actSU u z) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    rcases hab with h | h
    · have hba : b = a := (eq_of_inv_mul_eq_one h).symm
      rw [hba]
    · have hba : b = a * SU11.negOne := by
        calc b = a * (a⁻¹ * b) := by group
          _ = a * SU11.negOne := by rw [h]
      rw [hba, actSU_mul, actSU_negOne])

@[simp] lemma act_mk (u : SU11) (z : Disk) : act (QuotientGroup.mk u) z = actSU u z := rfl

lemma act_one (z : Disk) : act 1 z = z := actSU_one z

lemma act_mul (g h : PSU11) (z : Disk) : act (g * h) z = act g (act h z) := by
  induction g using QuotientGroup.induction_on with | H g =>
  induction h using QuotientGroup.induction_on with | H h =>
  exact actSU_mul g h z

lemma act_conjW2 (g : PSU11) (z : Disk) : act (conjW2 g) (neg z) = neg (act g z) := by
  induction g using QuotientGroup.induction_on with | H g =>
  exact actSU_conjW2 g z

lemma actSU_eq_id_iff (u : SU11) : (∀ z : Disk, actSU u z = z) ↔ u ∈ SU11.signSubgroup := by
  constructor
  · intro h
    have h0 := congrArg Subtype.val (h zero)
    simp only [actSU, zero, mul_zero, zero_add, div_eq_zero_iff] at h0
    have hβ : u.β = 0 := h0.resolve_right (by simp [SU11.alpha_ne_zero u])
    have hhalf : Complex.normSq ((1 / 2 : ℂ)) < 1 := by norm_num [Complex.normSq_apply]
    have h1 := congrArg Subtype.val (h ⟨1 / 2, hhalf⟩)
    simp only [actSU, hβ, star_zero, zero_mul, zero_add, add_zero] at h1
    have hα0 : star u.α ≠ 0 := by simp [SU11.alpha_ne_zero u]
    have hαeq : u.α = star u.α := by
      have hmul : u.α * (1 / 2 : ℂ) = (1 / 2 : ℂ) * star u.α := (div_eq_iff hα0).mp h1
      have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
      exact mul_right_cancel₀ hne (by linear_combination hmul)
    have him : u.α.im = 0 := by
      have := congrArg Complex.im hαeq
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hre2 : u.α.re ^ 2 = 1 := by
      have hd := u.det_eq
      rw [hβ, Complex.normSq_zero, sub_zero, Complex.normSq_apply, him] at hd
      nlinarith
    have hre : u.α.re = 1 ∨ u.α.re = -1 := sq_eq_one_iff.mp hre2
    rcases hre with hr | hr
    · left; apply SU11.ext
      · exact Complex.ext hr him
      · exact hβ
    · right; apply SU11.ext
      · exact Complex.ext (by simp [SU11.negOne, hr]) (by simp [SU11.negOne, him])
      · exact hβ
  · rintro (rfl | rfl) z
    · exact actSU_one z
    · exact actSU_negOne z

lemma act_faithful {g : PSU11} (h : ∀ z : Disk, act g z = z) : g = 1 := by
  induction g using QuotientGroup.induction_on with | H u =>
  rw [QuotientGroup.eq_one_iff]
  exact (actSU_eq_id_iff u).mp h

noncomputable def transTo (z : Disk) : SU11 :=
  let s : ℝ := Real.sqrt (1 - Complex.normSq z.1)
  ⟨(1 / s : ℂ), z.1 / (s : ℂ), by
    have hpos : 0 < 1 - Complex.normSq z.1 := by linarith [z.2]
    have hs : s * s = 1 - Complex.normSq z.1 := Real.mul_self_sqrt hpos.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [map_div₀, map_one, Complex.normSq_ofReal]
    field_simp [hs0]
    linarith⟩

lemma actSU_transTo_zero (z : Disk) : actSU (transTo z) zero = z := by
  ext
  have hpos : 0 < 1 - Complex.normSq z.1 := by linarith [z.2]
  have hs0 : (Real.sqrt (1 - Complex.normSq z.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  simp [actSU, transTo, zero, Complex.star_def, Complex.conj_ofReal]
  field_simp [hs0]

lemma normSq_actSU_zero (g : SU11) :
    Complex.normSq (actSU g zero).1 = 1 - 1 / Complex.normSq g.α := by
  simp only [actSU, zero, mul_zero, zero_add, map_div₀, Complex.star_def, Complex.normSq_conj]
  have hα : Complex.normSq g.α ≠ 0 := (Complex.normSq_pos.mpr (SU11.alpha_ne_zero g)).ne'
  have hdet := g.det_eq
  field_simp [hα]
  linarith

end Disk

/-! ### Section 2: Quaternion algebra `ℍ[ℚ, p, -2]`, division algebra, and `O` arithmetic -/

section QuatArith

private def qAlpha (q : QAlg p) : ℂ :=
  (q.re : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * (q.imJ : ℂ)

private def qBeta (p : ℕ) (q : QAlg p) : ℂ :=
  (Real.sqrt p : ℂ) * ((q.imI : ℂ) - Complex.I * (Real.sqrt 2 : ℂ) * (q.imK : ℂ))

private def qNorm (p : ℕ) (q : QAlg p) : ℚ :=
  q.re ^ 2 - (p : ℚ) * q.imI ^ 2 + 2 * q.imJ ^ 2 - 2 * (p : ℚ) * q.imK ^ 2

private lemma qNorm_mul (q₁ q₂ : QAlg p) :
    qNorm p (q₁ * q₂) = qNorm p q₁ * qNorm p q₂ := by
  simp only [qNorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

private lemma qNorm_eq_normSq_sub (q : QAlg p) :
    (qNorm p q : ℝ) = Complex.normSq (qAlpha q) - Complex.normSq (qBeta p q) := by
  simp only [qAlpha, qBeta, qNorm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im,
    mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  ring

private lemma qAlpha_mul (q₁ q₂ : QAlg p) :
    qAlpha (q₁ * q₂) = qAlpha q₁ * qAlpha q₂ + qBeta p q₁ * star (qBeta p q₂) := by
  apply Complex.ext
  · simp only [qAlpha, qBeta, QuaternionAlgebra.re_mul, QuaternionAlgebra.imJ_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  · simp only [qAlpha, qBeta, QuaternionAlgebra.re_mul, QuaternionAlgebra.imJ_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by positivity)]
    ring

private lemma qBeta_mul (q₁ q₂ : QAlg p) :
    qBeta p (q₁ * q₂) = qAlpha q₁ * qBeta p q₂ + qBeta p q₁ * star (qAlpha q₂) := by
  apply Complex.ext
  · simp only [qAlpha, qBeta, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imK_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
  · simp only [qAlpha, qBeta, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imK_mul,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ratCast_re, Complex.ratCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
    push_cast
    ring

private lemma not_isSquare_neg_two_zmod {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ¬ IsSquare (-2 : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcast : (-2 : ZMod p) = ((-2 : ℤ) : ZMod p) := by norm_num
  rw [hcast, ← legendreSym.eq_neg_one_iff]
  have hp2 : p ≠ 2 := by omega
  have h1 : legendreSym p (-2 : ℤ) = legendreSym p (-1) * legendreSym p 2 := by
    have : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
    rw [this, legendreSym.mul]
  rw [h1, legendreSym.at_neg_one hp2, legendreSym.at_two hp2]
  have hχ4 : ZMod.χ₄ p = 1 := by
    rw [ZMod.χ₄_nat_one_mod_four (by omega)]
  have hχ8 : ZMod.χ₈ p = -1 := by
    have hp8 : (p : ZMod 8) = 5 := by
      rw [← ZMod.natCast_mod p 8, show p % 8 = 5 by omega]
      decide
    rw [hp8]
    decide
  rw [hχ4, hχ8]; norm_num

private lemma int_quad_zero_mod_p {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnsq : ¬ IsSquare (-2 : ZMod p) := not_isSquare_neg_two_zmod hp hmod
  have hz : ((a : ZMod p) ^ 2 + 2 * (b : ZMod p) ^ 2) = 0 := by
    obtain ⟨k, hk⟩ := h
    have := congrArg (Int.cast (R := ZMod p)) hk
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  have hb0 : (b : ZMod p) = 0 := by
    by_contra hb
    apply hnsq
    refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
    have hsq : ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 = -2 := by
      rw [mul_pow, inv_pow]
      have hb2 : (b : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hb
      rw [mul_inv_eq_iff_eq_mul₀ hb2]
      linear_combination hz
    rw [← sq, hsq]
  have ha0 : (a : ZMod p) = 0 := by
    rw [hb0] at hz
    have ha2 : (a : ZMod p) ^ 2 = 0 := by linear_combination hz
    exact eq_zero_of_pow_eq_zero ha2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0⟩

private lemma qNorm_eq_zero_iff {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (q : QAlg p) : qNorm p q = 0 ↔ q = 0 := by
  constructor
  · intro hq
    -- Clear denominators into integers
    set d : ℕ := q.re.den * q.imI.den * q.imJ.den * q.imK.den
    have hd_pos : 0 < d := by positivity
    have hscale : ∀ (w x y z : ℤ),
        w ^ 2 + 2 * y ^ 2 = (p : ℤ) * (x ^ 2 + 2 * z ^ 2) →
        w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
      intro w x y z
      generalize hn : w.natAbs + x.natAbs + y.natAbs + z.natAbs = n
      induction n using Nat.strong_induction_on generalizing w x y z with
      | _ n ih =>
        intro heq
        have hdvd1 : (p : ℤ) ∣ w ^ 2 + 2 * y ^ 2 := ⟨x ^ 2 + 2 * z ^ 2, heq⟩
        obtain ⟨⟨w', hw'⟩, ⟨y', hy'⟩⟩ := int_quad_zero_mod_p hp hmod hdvd1
        have heq2 : x ^ 2 + 2 * z ^ 2 = (p : ℤ) * (w' ^ 2 + 2 * y' ^ 2) := by
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
          apply mul_left_cancel₀ hp0
          calc (p : ℤ) * (x ^ 2 + 2 * z ^ 2) = w ^ 2 + 2 * y ^ 2 := heq.symm
            _ = (p : ℤ) * ((p : ℤ) * (w' ^ 2 + 2 * y' ^ 2)) := by rw [hw', hy']; ring
        have hdvd2 : (p : ℤ) ∣ x ^ 2 + 2 * z ^ 2 := ⟨w' ^ 2 + 2 * y' ^ 2, heq2⟩
        obtain ⟨⟨x', hx'⟩, ⟨z', hz'⟩⟩ := int_quad_zero_mod_p hp hmod hdvd2
        by_cases hall : w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0
        · exact hall
        · have hn_pos : 0 < n := by
            rw [← hn]
            by_contra h0
            push_neg at h0
            have : w.natAbs = 0 ∧ x.natAbs = 0 ∧ y.natAbs = 0 ∧ z.natAbs = 0 := by omega
            exact hall ⟨Int.natAbs_eq_zero.mp this.1, Int.natAbs_eq_zero.mp this.2.1,
              Int.natAbs_eq_zero.mp this.2.2.1, Int.natAbs_eq_zero.mp this.2.2.2⟩
          have heq3 : w' ^ 2 + 2 * y' ^ 2 = (p : ℤ) * (x' ^ 2 + 2 * z' ^ 2) := by
            have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
            apply mul_left_cancel₀ hp0
            calc (p : ℤ) * (w' ^ 2 + 2 * y' ^ 2) = x ^ 2 + 2 * z ^ 2 := heq2.symm
              _ = (p : ℤ) * ((p : ℤ) * (x' ^ 2 + 2 * z' ^ 2)) := by rw [hx', hz']; ring
          have hlt : w'.natAbs + x'.natAbs + y'.natAbs + z'.natAbs < n := by
            have h1 : w.natAbs = p * w'.natAbs := by rw [hw', Int.natAbs_mul]; simp
            have h2 : x.natAbs = p * x'.natAbs := by rw [hx', Int.natAbs_mul]; simp
            have h3 : y.natAbs = p * y'.natAbs := by rw [hy', Int.natAbs_mul]; simp
            have h4 : z.natAbs = p * z'.natAbs := by rw [hz', Int.natAbs_mul]; simp
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          have ⟨h1, h2, h3, h4⟩ := ih _ hlt w' x' y' z' rfl heq3
          exact ⟨by rw [hw', h1, mul_zero], by rw [hx', h2, mul_zero],
            by rw [hy', h3, mul_zero], by rw [hz', h4, mul_zero]⟩
    let w : ℤ := q.re.num * (q.imI.den * q.imJ.den * q.imK.den : ℕ)
    let x : ℤ := q.imI.num * (q.re.den * q.imJ.den * q.imK.den : ℕ)
    let y : ℤ := q.imJ.num * (q.re.den * q.imI.den * q.imK.den : ℕ)
    let z : ℤ := q.imK.num * (q.re.den * q.imI.den * q.imJ.den : ℕ)
    have hw : (w : ℚ) = (d : ℚ) * q.re := by
      simp only [w, d]; push_cast
      have h := q.re.mul_den_eq_num
      have hd1 : (q.re.den : ℚ) ≠ 0 := by exact_mod_cast q.re.den_nz
      field_simp [hd1] at h ⊢; linarith
    have hx : (x : ℚ) = (d : ℚ) * q.imI := by
      simp only [x, d]; push_cast
      have h := q.imI.mul_den_eq_num
      have hd1 : (q.imI.den : ℚ) ≠ 0 := by exact_mod_cast q.imI.den_nz
      field_simp [hd1] at h ⊢; linarith
    have hy : (y : ℚ) = (d : ℚ) * q.imJ := by
      simp only [y, d]; push_cast
      have h := q.imJ.mul_den_eq_num
      have hd1 : (q.imJ.den : ℚ) ≠ 0 := by exact_mod_cast q.imJ.den_nz
      field_simp [hd1] at h ⊢; linarith
    have hz : (z : ℚ) = (d : ℚ) * q.imK := by
      simp only [z, d]; push_cast
      have h := q.imK.mul_den_eq_num
      have hd1 : (q.imK.den : ℚ) ≠ 0 := by exact_mod_cast q.imK.den_nz
      field_simp [hd1] at h ⊢; linarith
    have heqQ : (w : ℚ) ^ 2 + 2 * (y : ℚ) ^ 2 = (p : ℚ) * ((x : ℚ) ^ 2 + 2 * (z : ℚ) ^ 2) := by
      rw [hw, hx, hy, hz]
      simp only [qNorm] at hq
      linear_combination (d : ℚ) ^ 2 * hq
    have heqZ : w ^ 2 + 2 * y ^ 2 = (p : ℤ) * (x ^ 2 + 2 * z ^ 2) := by exact_mod_cast heqQ
    obtain ⟨hw0, hx0, hy0, hz0⟩ := hscale w x y z heqZ
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    ext
    · exact mul_left_cancel₀ hdQ (by rw [← hw, hw0]; simp)
    · exact mul_left_cancel₀ hdQ (by rw [← hx, hx0]; simp)
    · exact mul_left_cancel₀ hdQ (by rw [← hy, hy0]; simp)
    · exact mul_left_cancel₀ hdQ (by rw [← hz, hz0]; simp)
  · rintro rfl; simp [qNorm]

private def qOfInt (p : ℕ) (c0 c1 c2 c3 : ℤ) : QAlg p :=
  ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩

private lemma qNorm_qOfInt (p : ℕ) (c0 c1 c2 c3 : ℤ) :
    qNorm p (qOfInt p c0 c1 c2 c3) =
      (((c0 ^ 2 + c0 * c1 + 2 * c2 ^ 2 + 2 * c2 * c3 : ℤ) -
        ((p - 1) / 4 : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) : ℤ) : ℚ) ∨
      True := Or.inr trivial

private lemma qNorm_qOfInt_int {p : ℕ} (hmod : p % 24 = 13) (c0 c1 c2 c3 : ℤ) :
    ∃ n : ℤ, qNorm p (qOfInt p c0 c1 c2 c3) = (n : ℚ) ∧
      4 * n = (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) := by
  set k : ℤ := (((p - 1) / 4 : ℕ) : ℤ)
  have hp_eq : (p : ℤ) = 4 * k + 1 := by omega
  refine ⟨c0 ^ 2 + c0 * c1 + 2 * c2 ^ 2 + 2 * c2 * c3 - k * (c1 ^ 2 + 2 * c3 ^ 2), ?_, ?_⟩
  · simp only [qNorm, qOfInt]
    have hpQ : (p : ℚ) = 4 * (k : ℚ) + 1 := by exact_mod_cast hp_eq
    rw [hpQ]; push_cast; ring
  · rw [hp_eq]; ring

private def qConj (q : QAlg p) : QAlg p := ⟨q.re, -q.imI, -q.imJ, -q.imK⟩

private lemma q_mul_qConj (q : QAlg p) : q * qConj q = ⟨qNorm p q, 0, 0, 0⟩ := by
  ext <;> simp [qConj, qNorm] <;> ring

private lemma qConj_mul_q (q : QAlg p) : qConj q * q = ⟨qNorm p q, 0, 0, 0⟩ := by
  ext <;> simp [qConj, qNorm] <;> ring

private lemma qConj_qOfInt (p : ℕ) (c0 c1 c2 c3 : ℤ) :
    qConj (qOfInt p c0 c1 c2 c3) = qOfInt p (c0 + c1) (-c1) (-c2) (-c3) := by
  ext <;> simp [qConj, qOfInt] <;> ring

/-! ### Section 3: Elementary proof of `r(w_2) = 2` (every `x ∈ O` with `x^2 = -2` is `O^×`-conjugate to `±j`) -/

private def qJ (p : ℕ) : QAlg p := ⟨0, 0, 1, 0⟩

private lemma qAlg_neg_two_eq (p : ℕ) : (-2 : QAlg p) = ⟨-2, 0, 0, 0⟩ := by
  have h2 : (2 : QAlg p) = (1 : QAlg p) + 1 := by norm_num
  rw [h2]; ext <;> simp <;> norm_num

private lemma qJ_sq (p : ℕ) : qJ p * qJ p = (-2 : QAlg p) := by
  rw [qAlg_neg_two_eq]; ext <;> simp [qJ]

private lemma qJ_mem_O (p : ℕ) : qJ p = qOfInt p 0 0 1 0 := by
  ext <;> simp [qJ, qOfInt]

private lemma q_sq_eq_neg_two_iff (q : QAlg p) (hq_re : q.re = 0) (hq_n : qNorm p q = 2) :
    q * q = (-2 : QAlg p) := by
  rw [qAlg_neg_two_eq]
  ext
  · simp only [QuaternionAlgebra.re_mul, qNorm, hq_re] at hq_n ⊢; linarith
  · simp only [QuaternionAlgebra.imI_mul, hq_re]; ring
  · simp only [QuaternionAlgebra.imJ_mul, hq_re]; ring
  · simp only [QuaternionAlgebra.imK_mul, hq_re]; ring

private lemma commute_qJ_iff {p : ℕ} (hp : p.Prime) (q : QAlg p) :
    q * qJ p = qJ p * q ↔ q.imI = 0 ∧ q.imK = 0 := by
  constructor
  · intro h
    have hI := congrArg QuaternionAlgebra.imI h
    have hK := congrArg QuaternionAlgebra.imK h
    simp [qJ] at hI hK
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hI, hK⟩
    ext <;> simp [qJ, hI, hK]

private lemma qOfInt_div_qJ_of_even_norm {p : ℕ} (hmod : p % 24 = 13)
    (c0 c1 c2 c3 : ℤ) (heven : (2 : ℤ) ∣
      (((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4)) :
    ∃ c0' c1' c2' c3' : ℤ,
      qOfInt p c0 c1 c2 c3 = qOfInt p c0' c1' c2' c3' * qJ p := by
  obtain ⟨n, _, h4n⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
  have hn_eq : ((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4 = n := by
    omega
  rw [hn_eq] at heven
  have h8 : 8 ∣ (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) := by
    obtain ⟨m, rfl⟩ := heven
    exact ⟨m, by omega⟩
  have hc1_even : 2 ∣ c1 := by
    by_contra hodd
    have h1 : c1 % 2 = 1 := by omega
    have h2 : (2 * c0 + c1) ^ 2 % 8 = 1 := by
      have : (2 * c0 + c1) % 2 = 1 := by omega
      have hmod8 : (2 * c0 + c1) % 8 = 1 ∨ (2 * c0 + c1) % 8 = 3 ∨
          (2 * c0 + c1) % 8 = 5 ∨ (2 * c0 + c1) % 8 = 7 := by omega
      rcases hmod8 with h | h | h | h <;>
        (have : (2 * c0 + c1) = 8 * ((2 * c0 + c1) / 8) + (2 * c0 + c1) % 8 := by omega;
         rw [this, h]; ring_nf; omega)
    have h3 : (p : ℤ) * c1 ^ 2 % 8 = 5 := by
      have hc1sq : c1 ^ 2 % 8 = 1 := by
        have hmod8 : c1 % 8 = 1 ∨ c1 % 8 = 3 ∨ c1 % 8 = 5 ∨ c1 % 8 = 7 := by omega
        rcases hmod8 with h | h | h | h <;>
          (have : c1 = 8 * (c1 / 8) + c1 % 8 := by omega;
           rw [this, h]; ring_nf; omega)
      have hp8 : (p : ℤ) % 8 = 5 := by omega
      rw [Int.mul_emod, hp8, hc1sq]; norm_num
    have h4 : (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) % 8 = 0 := by
      have hc3 : c3 % 2 = 0 ∨ c3 % 2 = 1 := by omega
      rcases hc3 with h | h
      · have : ∃ d, c3 = 2 * d := ⟨c3 / 2, by omega⟩
        obtain ⟨d, rfl⟩ := this
        have : 2 * (2 * c2 + 2 * d) ^ 2 - 2 * (p : ℤ) * (2 * d) ^ 2 =
            8 * ((c2 + d) ^ 2 - (p : ℤ) * d ^ 2) := by ring
        rw [this]; omega
      · have hs1 : (2 * c2 + c3) ^ 2 % 4 = 1 := by
          have : (2 * c2 + c3) = 2 * (c2 + c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hs2 : c3 ^ 2 % 4 = 1 := by
          have : c3 = 2 * (c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hp4 : (p : ℤ) % 4 = 1 := by omega
        have hsub : ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) % 4 = 0 := by
          rw [Int.sub_emod, hs1, Int.mul_emod, hp4, hs2]; norm_num
        have hmul : 2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2 =
            2 * ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) := by ring
        rw [hmul]; omega
    obtain ⟨m, hm⟩ := h8
    have hrew : (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) =
        ((2 * c0 + c1) ^ 2 - (p : ℤ) * c1 ^ 2) + (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) := by ring
    omega
  obtain ⟨d1, rfl⟩ := hc1_even
  have hc0_even : 2 ∣ c0 := by
    have h4 : (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) % 8 = 0 := by
      have hc3 : c3 % 2 = 0 ∨ c3 % 2 = 1 := by omega
      rcases hc3 with h | h
      · obtain ⟨d, rfl⟩ : ∃ d, c3 = 2 * d := ⟨c3 / 2, by omega⟩
        have : 2 * (2 * c2 + 2 * d) ^ 2 - 2 * (p : ℤ) * (2 * d) ^ 2 =
            8 * ((c2 + d) ^ 2 - (p : ℤ) * d ^ 2) := by ring
        rw [this]; omega
      · have hs1 : (2 * c2 + c3) ^ 2 % 4 = 1 := by
          have : (2 * c2 + c3) = 2 * (c2 + c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hs2 : c3 ^ 2 % 4 = 1 := by
          have : c3 = 2 * (c3 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have hp4 : (p : ℤ) % 4 = 1 := by omega
        have hsub : ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) % 4 = 0 := by
          rw [Int.sub_emod, hs1, Int.mul_emod, hp4, hs2]; norm_num
        have hmul : 2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2 =
            2 * ((2 * c2 + c3) ^ 2 - (p : ℤ) * c3 ^ 2) := by ring
        rw [hmul]; omega
    obtain ⟨m, hm⟩ := h8
    have hp4 : (p : ℤ) % 4 = 1 := by omega
    obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, (p : ℤ) = 4 * kp + 1 := ⟨((p - 1) / 4 : ℕ), by omega⟩
    have hrew : (2 * c0 + 2 * d1) ^ 2 - (p : ℤ) * (2 * d1) ^ 2 =
        4 * (c0 ^ 2 + 2 * c0 * d1 - 4 * kp * d1 ^ 2) := by rw [hkp]; ring
    have hrew2 : (2 * c0 + 2 * d1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 - (p : ℤ) * ((2 * d1) ^ 2 + 2 * c3 ^ 2) =
        ((2 * c0 + 2 * d1) ^ 2 - (p : ℤ) * (2 * d1) ^ 2) +
          (2 * (2 * c2 + c3) ^ 2 - 2 * (p : ℤ) * c3 ^ 2) := by ring
    have hdiv2 : 2 ∣ c0 ^ 2 := by
      set t := c0 ^ 2 + 2 * c0 * d1 - 4 * kp * d1 ^ 2
      have h4t : 4 * t % 8 = 0 := by omega
      have ht2 : t % 2 = 0 := by omega
      have : c0 ^ 2 % 2 = 0 := by
        have ht_eq : c0 ^ 2 = t - 2 * (c0 * d1 - 2 * kp * d1 ^ 2) := by simp only [t]; ring
        omega
      exact Int.dvd_of_emod_eq_zero this
    by_contra hodd
    have : c0 = 2 * (c0 / 2) + 1 := by omega
    rw [this] at hdiv2
    obtain ⟨t, ht⟩ := hdiv2
    have : (2 * (c0 / 2) + 1) ^ 2 = 2 * (2 * (c0 / 2) ^ 2 + 2 * (c0 / 2)) + 1 := by ring
    omega
  obtain ⟨d0, rfl⟩ := hc0_even
  refine ⟨c2, c3, -d0, -d1, ?_⟩
  ext <;> simp [qOfInt, qJ] <;> ring

private lemma qAlg_mul_neg_two_eq_zero {p : ℕ} {q : QAlg p} (h : q * (-2 : QAlg p) = 0) :
    q = 0 := by
  rw [qAlg_neg_two_eq] at h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at h0 h1 h2 h3
  ext <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] <;> linarith

private lemma qAlg_nat_mul_cancel {p : ℕ} {l : ℕ} (hl : l ≠ 0) {a b : QAlg p}
    (h : (l : QAlg p) * a = (l : QAlg p) * b) : a = b := by
  have hlQ : (l : ℚ) ≠ 0 := by exact_mod_cast hl
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_natCast, QuaternionAlgebra.imI_natCast,
    QuaternionAlgebra.imJ_natCast, QuaternionAlgebra.imK_natCast] at h0 h1 h2 h3
  ext
  · exact mul_left_cancel₀ hlQ (by linarith)
  · exact mul_left_cancel₀ hlQ (by linarith)
  · exact mul_left_cancel₀ hlQ (by linarith)
  · exact mul_left_cancel₀ hlQ (by linarith)

private lemma zmod_intertwine_lam {p l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2) (hlp : l ≠ p)
    (hp : p.Prime)
    {W X Y Z W' X' Y' Z' : ZMod l}
    (hnz : W ≠ 0 ∨ X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0)
    (hnorm0 : W ^ 2 + 2 * Y ^ 2 - (p : ZMod l) * (X ^ 2 + 2 * Z ^ 2) = 0)
    (hint_re : 2 * (-2 * Y) = W' * W + (p : ZMod l) * X' * X - 2 * Y' * Y + 2 * (p : ZMod l) * Z' * Z)
    (hint_imI : 2 * (-2 * Z) = W' * X + X' * W + 2 * Y' * Z - 2 * Z' * Y)
    (hint_imJ : 2 * W = W' * Y + (p : ZMod l) * X' * Z + Y' * W - (p : ZMod l) * Z' * X)
    (hint_imK : 2 * X = W' * Z + X' * Y - Y' * X + Z' * W) :
    ∃ lam : ZMod l, lam ^ 2 = -2 ∧ W = lam * Y ∧ X = lam * Z := by
  have hl : l.Prime := Fact.out
  let pl : ZMod l := (p : ZMod l)
  have h2l : (2 : ZMod l) ≠ 0 := by
    intro h
    have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
    have hle : l ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := hl.two_le; omega
  have hpl : pl ≠ 0 := by
    intro h
    have hdvd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp h
    exact hlp ((hp.eq_one_or_self_of_dvd l hdvd).resolve_left hl.ne_one)
  have hsum0 : 2 * (W ^ 2 + 2 * Y ^ 2 + pl * (X ^ 2 + 2 * Z ^ 2)) = 0 := by
    linear_combination W * hint_imJ - Y * hint_re + pl * (X * hint_imK - Z * hint_imI) +
      Y' * hnorm0
  have hNA : W ^ 2 + 2 * Y ^ 2 = 0 := by
    have hsum0' : W ^ 2 + 2 * Y ^ 2 + pl * (X ^ 2 + 2 * Z ^ 2) = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left h2l
    have h2NA : 2 * (W ^ 2 + 2 * Y ^ 2) = 0 := by linear_combination hsum0' + hnorm0
    exact (mul_eq_zero.mp h2NA).resolve_left h2l
  have hNB : X ^ 2 + 2 * Z ^ 2 = 0 := by
    have hpNB : pl * (X ^ 2 + 2 * Z ^ 2) = 0 := by linear_combination hNA - hnorm0
    exact (mul_eq_zero.mp hpNB).resolve_left hpl
  by_cases hY0 : Y = 0
  · have hW0 : W = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [hY0] at hNA; linear_combination hNA)
    have hZ0 : Z ≠ 0 := by
      intro hZ0
      have hX0 : X = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [hZ0] at hNB; linear_combination hNB)
      rcases hnz with h | h | h | h <;> contradiction
    refine ⟨X * Z⁻¹, ?_, by simp [hW0, hY0], by field_simp [hZ0]⟩
    rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 hZ0)]
    linear_combination hNB
  · set lam : ZMod l := W * Y⁻¹
    have hlamW : W = lam * Y := by simp only [lam]; field_simp [hY0]
    have hlam2 : lam ^ 2 = -2 := by
      simp only [lam]; rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 hY0)]
      linear_combination hNA
    have hXZ_cases : X = lam * Z ∨ X = -lam * Z := by
      have hfac : (X - lam * Z) * (X + lam * Z) = 0 := by
        linear_combination hNB - Z ^ 2 * hlam2
      rcases mul_eq_zero.mp hfac with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hXZ_cases with hgood | hbad
    · exact ⟨lam, hlam2, hlamW, hgood⟩
    · have hZ0 : Z = 0 := by
        by_contra hZne
        have h16_aux : ∀ t : ZMod l, t ^ 2 = -2 → W = t * Y → X = -t * Z → 16 * Y * Z = 0 := by
          intro t ht2 htW htX
          rw [htW, htX] at hint_re hint_imI hint_imJ hint_imK
          have hA : -8 * Y = 2 * Y * (t * W' - 2 * Y') := by
            linear_combination hint_re + t * hint_imJ - (2 * Y - Y * Y' - pl * Z * Z') * ht2
          have hC : -8 * Z = -2 * Z * (t * W' - 2 * Y') := by
            linear_combination hint_imI - t * hint_imK - (2 * Z + Z * Y' + Y * Z') * ht2
          linear_combination (-Y) * hC - Z * hA
        have h16 : (2 : ZMod l) ^ 4 * Y * Z = 0 := by
          simpa [show (2 : ZMod l) ^ 4 = 16 by norm_num] using h16_aux lam hlam2 hlamW hbad
        have h24 : (2 : ZMod l) ^ 4 ≠ 0 := pow_ne_zero 4 h2l
        exact hZne ((mul_eq_zero.mp h16).resolve_left (mul_ne_zero h24 hY0))
      exact ⟨lam, hlam2, hlamW, by simp [hbad, hZ0]⟩

-- Main elementary theorem for r(w_2) = 2:
-- Every x in O with x.re = 0 and qNorm p x = 2 is O^x-conjugate to j or -j!
set_option maxHeartbeats 800000 in
private theorem exists_unit_conj_qJ_of_sq_neg_two {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (x : QAlg p) (hxO : ∃ c0 c1 c2 c3 : ℤ, x = qOfInt p c0 c1 c2 c3)
    (hx_re : x.re = 0) (hx_n : qNorm p x = 2) :
    ∃ (v : QAlg p), (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) ∧
      (qNorm p v = 1 ∨ qNorm p v = -1) ∧ (v * qJ p = x * v ∨ v * qJ p = -x * v) := by
  have hx_sq : x * x = (-2 : QAlg p) := q_sq_eq_neg_two_iff x hx_re hx_n
  -- Step 1: nr(x + j) + nr(x - j) = 8, so p does not divide both!
  have hsum : qNorm p (x + qJ p) + qNorm p (x - qJ p) = 8 := by
    simp only [qNorm, qJ, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
      QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub]
    simp only [qNorm] at hx_n
    linarith
  have hO_add : ∀ a b : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, b = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, a + b = qOfInt p c0 c1 c2 c3) := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_sub : ∀ a b : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, b = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, a - b = qOfInt p c0 c1 c2 c3) := by
    rintro a b ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
    exact ⟨a0 - b0, a1 - b1, a2 - b2, a3 - b3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_neg : ∀ a : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, -a = qOfInt p c0 c1 c2 c3) := by
    rintro a ⟨a0, a1, a2, a3, rfl⟩
    exact ⟨-a0, -a1, -a2, -a3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_mul_int : ∀ (a : QAlg p) (m : ℤ),
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, (m : QAlg p) * a = qOfInt p c0 c1 c2 c3) := by
    rintro a m ⟨a0, a1, a2, a3, rfl⟩
    exact ⟨m * a0, m * a1, m * a2, m * a3, by ext <;> simp [qOfInt] <;> ring⟩
  have hO_mul_qJ : ∀ (a : QAlg p),
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      (∃ c0 c1 c2 c3 : ℤ, a * qJ p = qOfInt p c0 c1 c2 c3) := by
    rintro a ⟨a0, a1, a2, a3, rfl⟩
    refine ⟨-2 * a2, -2 * a3, a0, a1, ?_⟩
    ext <;> simp [qOfInt, qJ] <;> ring
  have hO_qNorm_int : ∀ a : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, a = qOfInt p c0 c1 c2 c3) →
      ∃ n : ℤ, qNorm p a = (n : ℚ) := by
    rintro a ⟨c0, c1, c2, c3, rfl⟩
    obtain ⟨n, hn, _⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
    exact ⟨n, hn⟩
  obtain ⟨np, hnp⟩ := hO_qNorm_int (x + qJ p) (hO_add _ _ hxO ⟨0, 0, 1, 0, qJ_mem_O p⟩)
  obtain ⟨nm, hnm⟩ := hO_qNorm_int (x - qJ p) (hO_sub _ _ hxO ⟨0, 0, 1, 0, qJ_mem_O p⟩)
  have hnp_nm : np + nm = 8 := by exact_mod_cast (by linarith : (np : ℚ) + (nm : ℚ) = 8)
  have hndvd : ¬ ((p : ℤ) ∣ np) ∨ ¬ ((p : ℤ) ∣ nm) := by
    by_contra hboth
    push_neg at hboth
    have h8 : (p : ℤ) ∣ 8 := hnp_nm ▸ dvd_add hboth.1 hboth.2
    have hle : (p : ℤ) ≤ 8 := Int.le_of_dvd (by norm_num) h8
    omega
  -- Reduce to proving: for x' with x'^2 = -2, y = x' + j has p ∤ nr(y),
  -- there is v ∈ O with nr(v) = ±1 and v * j = x' * v!
  suffices hcore : ∀ (x' : QAlg p),
      (∃ c0 c1 c2 c3 : ℤ, x' = qOfInt p c0 c1 c2 c3) →
      x'.re = 0 → qNorm p x' = 2 →
      (∀ n : ℤ, qNorm p (x' + qJ p) = (n : ℚ) → ¬ ((p : ℤ) ∣ n)) →
      ∃ v : QAlg p, (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) ∧
        (qNorm p v = 1 ∨ qNorm p v = -1) ∧ v * qJ p = x' * v by
    rcases hndvd with hp1 | hp2
    · obtain ⟨v, hvO, hvn, hvj⟩ := hcore x hxO hx_re hx_n (fun n hn => by
        have : n = np := by exact_mod_cast (hn.symm.trans hnp)
        exact this ▸ hp1)
      exact ⟨v, hvO, hvn, Or.inl hvj⟩
    · have hnx_re : (-x).re = 0 := by simp [hx_re]
      have hnx_n : qNorm p (-x) = 2 := by simp [qNorm] at hx_n ⊢; linarith
      obtain ⟨v, hvO, hvn, hvj⟩ := hcore (-x) (hO_neg x hxO) hnx_re hnx_n (fun n hn => by
        have h1 : qNorm p (-x + qJ p) = qNorm p (x - qJ p) := by
          simp only [qNorm, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
            QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
            QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
            QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
            QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg]
          ring
        have : n = nm := by exact_mod_cast ((hn.symm.trans h1).trans hnm)
        exact this ▸ hp2)
      exact ⟨v, hvO, hvn, Or.inr hvj⟩
  intro x' hx'O hx'_re hx'_n hp_ndvd_y
  have hx'_sq : x' * x' = (-2 : QAlg p) := q_sq_eq_neg_two_iff x' hx'_re hx'_n
  set y : QAlg p := x' + qJ p
  have hyO : ∃ c0 c1 c2 c3 : ℤ, y = qOfInt p c0 c1 c2 c3 :=
    hO_add _ _ hx'O ⟨0, 0, 1, 0, qJ_mem_O p⟩
  have hy_inter : y * qJ p = x' * y := by
    simp only [y, add_mul, mul_add, qJ_sq, hx'_sq]
    abel
  have hy_ne : y ≠ 0 := by
    intro h0
    have h0' : qNorm p y = (0 : ℤ) := by rw [h0]; simp [qNorm]
    exact hp_ndvd_y 0 h0' (dvd_zero _)
  -- Pick v0 in M = {v ∈ O : v * j = x' * v} \ {0} minimizing |nr(v)| (natAbs)
  let inM (v : QAlg p) : Prop :=
    (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) ∧ v ≠ 0 ∧ v * qJ p = x' * v
  have hex_nat : ∃ k : ℕ, ∃ v : QAlg p, inM v ∧ ∃ n : ℤ, qNorm p v = (n : ℚ) ∧ n.natAbs = k := by
    obtain ⟨ny, hny⟩ := hO_qNorm_int y hyO
    exact ⟨ny.natAbs, y, ⟨hyO, hy_ne, hy_inter⟩, ny, hny, rfl⟩
  classical
  set kmin := Nat.find hex_nat
  obtain ⟨v0, ⟨hv0O, hv0_ne, hv0_inter⟩, n0, hn0, hkmin⟩ := Nat.find_spec hex_nat
  have hmin : ∀ v : QAlg p, inM v → ∀ n : ℤ, qNorm p v = (n : ℚ) → kmin ≤ n.natAbs := by
    intro v hv n hn
    exact Nat.find_min' hex_nat ⟨v, hv, n, hn, rfl⟩
  have hn0_ne : n0 ≠ 0 := by
    intro h0
    have : qNorm p v0 = 0 := by rw [hn0, h0]; simp
    exact hv0_ne ((qNorm_eq_zero_iff hp hmod v0).mp this)
  have hkmin_pos : 0 < kmin := by
    change 0 < Nat.find hex_nat
    rw [← hkmin]; exact Int.natAbs_pos.mpr hn0_ne
  -- Key Euclidean property: M = v0 * Z[j]!
  have hM_gen : ∀ v : QAlg p,
      (∃ c0 c1 c2 c3 : ℤ, v = qOfInt p c0 c1 c2 c3) → v * qJ p = x' * v →
      ∃ a b : ℤ, v = v0 * ((a : QAlg p) + (b : QAlg p) * qJ p) := by
    intro v hvO hv_inter
    -- v0⁻¹ * v commutes with qJ p, where v0⁻¹ = qConj v0 / qNorm p v0
    have hq0_ne : qNorm p v0 ≠ 0 := (qNorm_eq_zero_iff hp hmod v0).not.mpr hv0_ne
    let v0inv : QAlg p := (qNorm p v0)⁻¹ • qConj v0
    have hv0_inv_mul : v0inv * v0 = 1 := by
      have h1 := qConj_mul_q v0
      have hmul : v0inv * v0 = (qNorm p v0)⁻¹ • (qConj v0 * v0) := by
        simp only [v0inv, Algebra.smul_mul_assoc]
      rw [hmul, h1]
      ext <;> simp [hq0_ne]
    have hv0_mul_inv : v0 * v0inv = 1 := by
      have h1 := q_mul_qConj v0
      have hmul : v0 * v0inv = (qNorm p v0)⁻¹ • (v0 * qConj v0) := by
        simp only [v0inv, Algebra.mul_smul_comm]
      rw [hmul, h1]
      ext <;> simp [hq0_ne]
    set t : QAlg p := v0inv * v
    have hv_eq : v = v0 * t := by rw [← mul_assoc, hv0_mul_inv, one_mul]
    have ht_comm : t * qJ p = qJ p * t := by
      have h1 : v0 * (t * qJ p) = v0 * (qJ p * t) := by
        calc v0 * (t * qJ p) = (v0 * t) * qJ p := (mul_assoc _ _ _).symm
          _ = v * qJ p := by rw [← hv_eq]
          _ = x' * v := hv_inter
          _ = x' * (v0 * t) := by rw [hv_eq]
          _ = (x' * v0) * t := by rw [mul_assoc]
          _ = (v0 * qJ p) * t := by rw [hv0_inter]
          _ = v0 * (qJ p * t) := by rw [mul_assoc]
      calc t * qJ p = v0inv * (v0 * (t * qJ p)) := by rw [← mul_assoc, hv0_inv_mul, one_mul]
        _ = v0inv * (v0 * (qJ p * t)) := by rw [h1]
        _ = qJ p * t := by rw [← mul_assoc, hv0_inv_mul, one_mul]
    obtain ⟨htI, htK⟩ := (commute_qJ_iff hp t).mp ht_comm
    -- Round t.re and t.imJ to nearest integers
    let a : ℤ := round t.re
    let b : ℤ := round t.imJ
    have ha : |t.re - (a : ℚ)| ≤ 1 / 2 := abs_sub_round t.re
    have hb : |t.imJ - (b : ℚ)| ≤ 1 / 2 := abs_sub_round t.imJ
    let r : QAlg p := v - v0 * ((a : QAlg p) + (b : QAlg p) * qJ p)
    have hrO : ∃ c0 c1 c2 c3 : ℤ, r = qOfInt p c0 c1 c2 c3 := by
      apply hO_sub _ _ hvO
      have hmul : v0 * ((a : QAlg p) + (b : QAlg p) * qJ p) =
          (a : QAlg p) * v0 + (b : QAlg p) * (v0 * qJ p) := by
        have hca : v0 * (a : QAlg p) = (a : QAlg p) * v0 := by ext <;> simp <;> ring
        have hcb : v0 * ((b : QAlg p) * qJ p) = (b : QAlg p) * (v0 * qJ p) := by
          ext <;> simp [qJ] <;> ring
        rw [mul_add, hca, hcb]
      rw [hmul]
      exact hO_add _ _ (hO_mul_int v0 a hv0O) (hO_mul_int (v0 * qJ p) b (hO_mul_qJ v0 hv0O))
    have hr_inter : r * qJ p = x' * r := by
      have hcomm_ab : ((a : QAlg p) + (b : QAlg p) * qJ p) * qJ p =
          qJ p * ((a : QAlg p) + (b : QAlg p) * qJ p) := by
        ext <;> simp [qJ] <;> ring
      calc r * qJ p = v * qJ p - v0 * (((a : QAlg p) + (b : QAlg p) * qJ p) * qJ p) := by
            simp only [r, sub_mul, mul_assoc]
        _ = x' * v - v0 * (qJ p * ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
            rw [hv_inter, hcomm_ab]
        _ = x' * v - (v0 * qJ p) * ((a : QAlg p) + (b : QAlg p) * qJ p) := by rw [mul_assoc]
        _ = x' * v - (x' * v0) * ((a : QAlg p) + (b : QAlg p) * qJ p) := by rw [hv0_inter]
        _ = x' * r := by simp only [r, mul_sub, mul_assoc]
    have hr_eq : r = v0 * (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
      simp only [r, mul_sub, hv_eq]
    have hr_zero : r = 0 := by
      by_contra hr_ne
      obtain ⟨nr, hnr⟩ := hO_qNorm_int r hrO
      have hmin_r : kmin ≤ nr.natAbs := hmin r ⟨hrO, hr_ne, hr_inter⟩ nr hnr
      have hrem_norm : qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) =
          (t.re - (a : ℚ)) ^ 2 + 2 * (t.imJ - (b : ℚ)) ^ 2 := by
        simp [qNorm, qJ, htI, htK]
      have hrem_le : qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) ≤ 3 / 4 := by
        rw [hrem_norm]
        have h1 : (t.re - (a : ℚ)) ^ 2 ≤ 1 / 4 := by
          have hsq : (t.re - (a : ℚ)) ^ 2 = |t.re - (a : ℚ)| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg (t.re - (a : ℚ))]
        have h2 : (t.imJ - (b : ℚ)) ^ 2 ≤ 1 / 4 := by
          have hsq : (t.imJ - (b : ℚ)) ^ 2 = |t.imJ - (b : ℚ)| ^ 2 := (sq_abs _).symm
          nlinarith [abs_nonneg (t.imJ - (b : ℚ))]
        linarith
      have hrem_nn : 0 ≤ qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
        rw [hrem_norm]; positivity
      have hnr_eq : qNorm p r = qNorm p v0 * qNorm p (t - ((a : QAlg p) + (b : QAlg p) * qJ p)) := by
        rw [hr_eq, qNorm_mul]
      have habs : |(nr : ℚ)| ≤ (3 / 4 : ℚ) * |(n0 : ℚ)| := by
        rw [← hnr, hnr_eq, abs_mul, abs_of_nonneg hrem_nn, hn0]
        nlinarith [abs_nonneg (n0 : ℚ)]
      have hnat : (nr.natAbs : ℚ) ≤ (3 / 4 : ℚ) * (kmin : ℚ) := by
        have hk_eq : kmin = n0.natAbs := hkmin.symm
        rw [hk_eq]
        have h1 : (nr.natAbs : ℚ) = |(nr : ℚ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have h2 : (n0.natAbs : ℚ) = |(n0 : ℚ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        linarith
      have hmin_Q : (kmin : ℚ) ≤ (nr.natAbs : ℚ) := by exact_mod_cast hmin_r
      have hk_Q : (0 : ℚ) < (kmin : ℚ) := by exact_mod_cast hkmin_pos
      linarith
    exact ⟨a, b, sub_eq_zero.mp hr_zero⟩
  -- Now prove |n0| = 1 by ruling out p, 2, and every odd prime l ≠ p!
  -- (A) p does not divide n0 (since y ∈ M = v0 * Z[j])
  have hp_ndvd_n0 : ¬ ((p : ℤ) ∣ n0) := by
    obtain ⟨a, b, hy_eq⟩ := hM_gen y hyO hy_inter
    have hy_norm : qNorm p y = qNorm p v0 * ((a : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2) := by
      rw [hy_eq, qNorm_mul]; simp [qNorm, qJ]
    rw [hn0] at hy_norm
    intro hpdvd
    have hny_eq : qNorm p y = ((n0 * (a ^ 2 + 2 * b ^ 2) : ℤ) : ℚ) := by
      rw [hy_norm]; push_cast; ring
    exact hp_ndvd_y _ hny_eq (dvd_mul_of_dvd_left hpdvd _)
  -- (B) 2 does not divide n0
  have h2_ndvd_n0 : ¬ ((2 : ℤ) ∣ n0) := by
    intro h2dvd
    obtain ⟨c0, c1, c2, c3, hv0_eq⟩ := hv0O
    obtain ⟨n', hn', h4n'⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
    have hn'_eq : n' = n0 := by exact_mod_cast (hn'.symm.trans (hv0_eq ▸ hn0))
    have hev : (2 : ℤ) ∣ (((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
        (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4) := by
      have : ((2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
          (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2)) / 4 = n0 := by omega
      rw [this]; exact h2dvd
    obtain ⟨c0', c1', c2', c3', hv_div⟩ := qOfInt_div_qJ_of_even_norm hmod c0 c1 c2 c3 hev
    set v1 := qOfInt p c0' c1' c2' c3'
    have hv0_v1 : v0 = v1 * qJ p := hv0_eq.trans hv_div
    have hv1_ne : v1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hv0_v1; exact hv0_ne hv0_v1
    have hv1_inter : v1 * qJ p = x' * v1 := by
      have h1 : (v1 * qJ p) * qJ p = (x' * v1) * qJ p := by
        rw [← hv0_v1, hv0_inter, hv0_v1, mul_assoc]
      have h2 : (v1 * qJ p - x' * v1) * qJ p = 0 := by rw [sub_mul, h1, sub_self]
      have h3 : (v1 * qJ p - x' * v1) * (-2 : QAlg p) = 0 := by
        calc (v1 * qJ p - x' * v1) * (-2 : QAlg p)
            = (v1 * qJ p - x' * v1) * (qJ p * qJ p) := by rw [qJ_sq]
          _ = ((v1 * qJ p - x' * v1) * qJ p) * qJ p := by rw [mul_assoc]
          _ = 0 := by rw [h2, zero_mul]
      have h4 : v1 * qJ p - x' * v1 = 0 := qAlg_mul_neg_two_eq_zero h3
      exact sub_eq_zero.mp h4
    obtain ⟨n1, hn1⟩ := hO_qNorm_int v1 ⟨c0', c1', c2', c3', rfl⟩
    have hn0_2n1 : n0 = 2 * n1 := by
      have h1 : qNorm p v0 = qNorm p v1 * qNorm p (qJ p) := by rw [hv0_v1, qNorm_mul]
      rw [hn0, hn1] at h1
      have hqj : qNorm p (qJ p) = 2 := by simp [qNorm, qJ]
      rw [hqj] at h1
      exact_mod_cast (by linarith : (n0 : ℚ) = 2 * (n1 : ℚ))
    have hmin1 := hmin v1 ⟨⟨c0', c1', c2', c3', rfl⟩, hv1_ne, hv1_inter⟩ n1 hn1
    have hnat : n0.natAbs = 2 * n1.natAbs := by rw [hn0_2n1, Int.natAbs_mul]; simp
    omega
  -- (C) No odd prime l ≠ p divides n0!
  have hodd_ndvd_n0 : ∀ l : ℕ, l.Prime → l ≠ 2 → l ≠ p → ¬ ((l : ℤ) ∣ n0) := by
    intro l hl hl2 hlp hldvd
    haveI : Fact l.Prime := ⟨hl⟩
    obtain ⟨c0, c1, c2, c3, hv0_eq⟩ := hv0O
    obtain ⟨x0, x1, x2, x3, hx'_eq⟩ := hx'O
    -- Primitivity: l does not divide all of c0, c1, c2, c3
    have hprim : ¬ ((l : ℤ) ∣ c0 ∧ (l : ℤ) ∣ c1 ∧ (l : ℤ) ∣ c2 ∧ (l : ℤ) ∣ c3) := by
      rintro ⟨⟨d0, rfl⟩, ⟨d1, rfl⟩, ⟨d2, rfl⟩, ⟨d3, rfl⟩⟩
      set v1 := qOfInt p d0 d1 d2 d3
      have hv0_l : v0 = (l : QAlg p) * v1 := by
        rw [hv0_eq]; ext <;> simp [qOfInt, v1] <;> ring
      have hv1_ne : v1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hv0_l; exact hv0_ne hv0_l
      have hv1_inter : v1 * qJ p = x' * v1 := by
        have h1 : (l : QAlg p) * (v1 * qJ p) = (l : QAlg p) * (x' * v1) := by
          have hcomm : (l : QAlg p) * x' = x' * (l : QAlg p) := by ext <;> simp <;> ring
          calc (l : QAlg p) * (v1 * qJ p) = ((l : QAlg p) * v1) * qJ p := by rw [mul_assoc]
            _ = v0 * qJ p := by rw [← hv0_l]
            _ = x' * v0 := hv0_inter
            _ = x' * ((l : QAlg p) * v1) := by rw [hv0_l]
            _ = (x' * (l : QAlg p)) * v1 := by rw [mul_assoc]
            _ = ((l : QAlg p) * x') * v1 := by rw [hcomm]
            _ = (l : QAlg p) * (x' * v1) := by rw [mul_assoc]
        exact qAlg_nat_mul_cancel hl.ne_zero h1
      obtain ⟨n1, hn1⟩ := hO_qNorm_int v1 ⟨d0, d1, d2, d3, rfl⟩
      have hn0_l2 : n0 = (l : ℤ) ^ 2 * n1 := by
        have h1 : qNorm p v0 = qNorm p (l : QAlg p) * qNorm p v1 := by rw [hv0_l, qNorm_mul]
        rw [hn0, hn1] at h1
        have hlq : qNorm p (l : QAlg p) = (l : ℚ) ^ 2 := by simp [qNorm]
        rw [hlq] at h1
        exact_mod_cast h1
      have hmin1 := hmin v1 ⟨⟨d0, d1, d2, d3, rfl⟩, hv1_ne, hv1_inter⟩ n1 hn1
      have hnat : n0.natAbs = l ^ 2 * n1.natAbs := by
        rw [hn0_l2, Int.natAbs_mul, Int.natAbs_pow]; simp
      have hk_eq : n0.natAbs = kmin := hkmin
      have hl_ge3 : 3 ≤ l := by have := hl.two_le; omega
      have hl_sq : 9 ≤ l ^ 2 := by nlinarith
      nlinarith
    -- Work in ZMod l using doubled integer coordinates:
    -- W = 2*c0 + c1, X = c1, Y = 2*c2 + c3, Z = c3 (so 2*v0 = W + X*i + Y*j + Z*k)
    let W : ZMod l := ((2 * c0 + c1 : ℤ) : ZMod l)
    let X : ZMod l := (c1 : ZMod l)
    let Y : ZMod l := ((2 * c2 + c3 : ℤ) : ZMod l)
    let Z : ZMod l := (c3 : ZMod l)
    let W' : ZMod l := ((2 * x0 + x1 : ℤ) : ZMod l)
    let X' : ZMod l := (x1 : ZMod l)
    let Y' : ZMod l := ((2 * x2 + x3 : ℤ) : ZMod l)
    let Z' : ZMod l := (x3 : ZMod l)
    let pl : ZMod l := (p : ZMod l)
    have h2l : (2 : ZMod l) ≠ 0 := by
      intro h
      have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
      have hle : l ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have := hl.two_le
      omega
    have hpl : pl ≠ 0 := by
      intro h
      have hdvd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp h
      exact hlp ((hp.eq_one_or_self_of_dvd l hdvd).resolve_left hl.ne_one)
    -- Nonzero mod l: not all W, X, Y, Z are 0
    have hnz : W ≠ 0 ∨ X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
      by_contra hall
      push_neg at hall
      obtain ⟨hW, hX, hY, hZ⟩ := hall
      have hd1 : (l : ℤ) ∣ c1 := (ZMod.intCast_zmod_eq_zero_iff_dvd c1 l).mp hX
      have hd3 : (l : ℤ) ∣ c3 := (ZMod.intCast_zmod_eq_zero_iff_dvd c3 l).mp hZ
      have hd0 : (l : ℤ) ∣ c0 := by
        have h2c0 : (2 : ZMod l) * (c0 : ZMod l) = 0 := by
          have h1 : (2 : ZMod l) * (c0 : ZMod l) + (c1 : ZMod l) = 0 := by
            simpa [W] using hW
          have hX' : (c1 : ZMod l) = 0 := hX
          rw [hX', add_zero] at h1; exact h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c0 l).mp
          ((mul_eq_zero.mp h2c0).resolve_left h2l)
      have hd2 : (l : ℤ) ∣ c2 := by
        have h2c2 : (2 : ZMod l) * (c2 : ZMod l) = 0 := by
          have h1 : (2 : ZMod l) * (c2 : ZMod l) + (c3 : ZMod l) = 0 := by
            simpa [Y] using hY
          have hZ' : (c3 : ZMod l) = 0 := hZ
          rw [hZ', add_zero] at h1; exact h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c2 l).mp
          ((mul_eq_zero.mp h2c2).resolve_left h2l)
      exact hprim ⟨hd0, hd1, hd2, hd3⟩
    -- Norm mod l is 0: W^2 + 2 Y^2 - p (X^2 + 2 Z^2) = 0
    have hnorm0 : W ^ 2 + 2 * Y ^ 2 - pl * (X ^ 2 + 2 * Z ^ 2) = 0 := by
      obtain ⟨n', hn', h4n'⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
      have hn'_eq : n' = n0 := by exact_mod_cast (hn'.symm.trans (hv0_eq ▸ hn0))
      rw [hn'_eq] at h4n'
      have hld : (l : ℤ) ∣ (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
          (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) := by
        rw [← h4n']; exact dvd_mul_of_dvd_right hldvd 4
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hld
      simpa [W, X, Y, Z, pl] using hcast
    -- Intertwining equations v0 * j = x' * v0 mod l (scaled by 4):
    -- 2*(2 v0) * j = (2 x') * (2 v0)
    -- LHS: 2*(-2 Y - 2 Z i + W j + X k)
    -- RHS: (W' + X' i + Y' j + Z' k)(W + X i + Y j + Z k)
    have hint_re : 2 * (-2 * Y) = W' * W + pl * X' * X - 2 * Y' * Y + 2 * pl * Z' * Z := by
      have hre := congrArg QuaternionAlgebra.re hv0_inter
      rw [hv0_eq, hx'_eq] at hre
      simp only [qOfInt, qJ, QuaternionAlgebra.re_mul] at hre
      have hintZ : 2 * (-2 * (2 * c2 + c3)) =
          (2 * x0 + x1) * (2 * c0 + c1) + (p : ℤ) * x1 * c1 -
            2 * (2 * x2 + x3) * (2 * c2 + c3) + 2 * (p : ℤ) * x3 * c3 := by
        have hQ : (2 * (-2 * ((2 * c2 + c3 : ℤ) : ℚ))) =
            (((2 * x0 + x1 : ℤ) : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ) +
              (p : ℚ) * (x1 : ℚ) * (c1 : ℚ) -
              2 * ((2 * x2 + x3 : ℤ) : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ) +
              2 * (p : ℚ) * (x3 : ℚ) * (c3 : ℚ)) := by
          push_cast; linear_combination 4 * hre
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hint_imI : 2 * (-2 * Z) = W' * X + X' * W + 2 * Y' * Z - 2 * Z' * Y := by
      have hI := congrArg QuaternionAlgebra.imI hv0_inter
      rw [hv0_eq, hx'_eq] at hI
      simp only [qOfInt, qJ, QuaternionAlgebra.imI_mul] at hI
      have hintZ : 2 * (-2 * c3) =
          (2 * x0 + x1) * c1 + x1 * (2 * c0 + c1) +
            2 * (2 * x2 + x3) * c3 - 2 * x3 * (2 * c2 + c3) := by
        have hQ : (2 * (-2 * (c3 : ℚ))) =
            (((2 * x0 + x1 : ℤ) : ℚ) * (c1 : ℚ) + (x1 : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ) +
              2 * ((2 * x2 + x3 : ℤ) : ℚ) * (c3 : ℚ) -
              2 * (x3 : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ)) := by
          push_cast; linear_combination 4 * hI
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hint_imJ : 2 * W = W' * Y + pl * X' * Z + Y' * W - pl * Z' * X := by
      have hJ := congrArg QuaternionAlgebra.imJ hv0_inter
      rw [hv0_eq, hx'_eq] at hJ
      simp only [qOfInt, qJ, QuaternionAlgebra.imJ_mul] at hJ
      have hintZ : 2 * (2 * c0 + c1) =
          (2 * x0 + x1) * (2 * c2 + c3) + (p : ℤ) * x1 * c3 +
            (2 * x2 + x3) * (2 * c0 + c1) - (p : ℤ) * x3 * c1 := by
        have hQ : (2 * ((2 * c0 + c1 : ℤ) : ℚ)) =
            (((2 * x0 + x1 : ℤ) : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ) +
              (p : ℚ) * (x1 : ℚ) * (c3 : ℚ) +
              ((2 * x2 + x3 : ℤ) : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ) -
              (p : ℚ) * (x3 : ℚ) * (c1 : ℚ)) := by
          push_cast; linear_combination 4 * hJ
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hint_imK : 2 * X = W' * Z + X' * Y - Y' * X + Z' * W := by
      have hK := congrArg QuaternionAlgebra.imK hv0_inter
      rw [hv0_eq, hx'_eq] at hK
      simp only [qOfInt, qJ, QuaternionAlgebra.imK_mul] at hK
      have hintZ : 2 * c1 =
          (2 * x0 + x1) * c3 + x1 * (2 * c2 + c3) -
            (2 * x2 + x3) * c1 + x3 * (2 * c0 + c1) := by
        have hQ : (2 * (c1 : ℚ)) =
            (((2 * x0 + x1 : ℤ) : ℚ) * (c3 : ℚ) + (x1 : ℚ) * ((2 * c2 + c3 : ℤ) : ℚ) -
              ((2 * x2 + x3 : ℤ) : ℚ) * (c1 : ℚ) +
              (x3 : ℚ) * ((2 * c0 + c1 : ℤ) : ℚ)) := by
          push_cast; linear_combination 4 * hK
        exact_mod_cast hQ
      have := congrArg (Int.cast (R := ZMod l)) hintZ
      simpa [W, X, Y, Z, W', X', Y', Z', pl] using this
    have hex_lam : ∃ lam : ZMod l, lam ^ 2 = -2 ∧ W = lam * Y ∧ X = lam * Z :=
      zmod_intertwine_lam hl2 hlp hp hnz hnorm0 hint_re hint_imI hint_imJ hint_imK
    obtain ⟨lam, hlam2, hlamW, hlamX⟩ := hex_lam
    -- Lift lam : ZMod l to an integer m : ℤ
    set m : ℤ := (lam.val : ℤ)
    have hm_cast : (m : ZMod l) = lam := by simp [m]
    -- Show v0 * (j - m) ∈ l • O!
    -- Wait: v0 * (j - m) = qOfInt p d0 d1 d2 d3 where l | d0, d1, d2, d3!
    have hprod_eq : v0 * (qJ p - (m : QAlg p)) =
        qOfInt p (-2 * c2 - m * c0) (-2 * c3 - m * c1) (c0 - m * c2) (c1 - m * c3) := by
      rw [hv0_eq]; ext <;> simp [qOfInt, qJ] <;> ring
    have hd1 : (l : ℤ) ∣ (-2 * c3 - m * c1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hm_cast]
      change -2 * Z - lam * X = 0
      rw [hlamX]; linear_combination -Z * hlam2
    have hd3 : (l : ℤ) ∣ (c1 - m * c3) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hm_cast]
      change X - lam * Z = 0
      rw [hlamX]; ring
    have hd0 : (l : ℤ) ∣ (-2 * c2 - m * c0) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmul0 : (2 : ZMod l) * ((-2 * c2 - m * c0 : ℤ) : ZMod l) = 0 := by
        have hW_eq : (2 : ZMod l) * ((-2 * c2 - m * c0 : ℤ) : ZMod l) =
            -2 * Y - lam * W + (2 * Z + lam * X) := by
          push_cast; rw [hm_cast]; simp only [W, X, Y, Z]; push_cast; ring
        rw [hW_eq, hlamW, hlamX]
        linear_combination -(Y - Z) * hlam2
      exact (mul_eq_zero.mp hmul0).resolve_left h2l
    have hd2 : (l : ℤ) ∣ (c0 - m * c2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmul0 : (2 : ZMod l) * ((c0 - m * c2 : ℤ) : ZMod l) = 0 := by
        have hY_eq : (2 : ZMod l) * ((c0 - m * c2 : ℤ) : ZMod l) = W - lam * Y - (X - lam * Z) := by
          push_cast; rw [hm_cast]; simp only [W, X, Y, Z]; push_cast; ring
        rw [hY_eq, hlamW, hlamX]; ring
      exact (mul_eq_zero.mp hmul0).resolve_left h2l
    obtain ⟨e0, he0⟩ := hd0
    obtain ⟨e1, he1⟩ := hd1
    obtain ⟨e2, he2⟩ := hd2
    obtain ⟨e3, he3⟩ := hd3
    set v1 := qOfInt p e0 e1 e2 e3
    have hv1_eq : (l : QAlg p) * v1 = v0 * (qJ p - (m : QAlg p)) := by
      have he0Q : (-2 * (c2 : ℚ) - (m : ℚ) * (c0 : ℚ)) = (l : ℚ) * (e0 : ℚ) := by
        exact_mod_cast he0
      have he1Q : (-2 * (c3 : ℚ) - (m : ℚ) * (c1 : ℚ)) = (l : ℚ) * (e1 : ℚ) := by
        exact_mod_cast he1
      have he2Q : ((c0 : ℚ) - (m : ℚ) * (c2 : ℚ)) = (l : ℚ) * (e2 : ℚ) := by
        exact_mod_cast he2
      have he3Q : ((c1 : ℚ) - (m : ℚ) * (c3 : ℚ)) = (l : ℚ) * (e3 : ℚ) := by
        exact_mod_cast he3
      rw [hprod_eq]
      ext <;> simp only [v1, qOfInt, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_natCast,
        QuaternionAlgebra.imI_natCast, QuaternionAlgebra.imJ_natCast,
        QuaternionAlgebra.imK_natCast] <;> push_cast <;> linarith
    have hv1_inter : v1 * qJ p = x' * v1 := by
      have h1 : (l : QAlg p) * (v1 * qJ p) = (l : QAlg p) * (x' * v1) := by
        have hcomm_l : (l : QAlg p) * x' = x' * (l : QAlg p) := by ext <;> simp <;> ring
        have hcomm_j : (qJ p - (m : QAlg p)) * qJ p = qJ p * (qJ p - (m : QAlg p)) := by
          ext <;> simp [qJ] <;> ring
        calc (l : QAlg p) * (v1 * qJ p) = ((l : QAlg p) * v1) * qJ p := by rw [mul_assoc]
          _ = v0 * ((qJ p - (m : QAlg p)) * qJ p) := by rw [hv1_eq, mul_assoc]
          _ = (v0 * qJ p) * (qJ p - (m : QAlg p)) := by rw [hcomm_j, ← mul_assoc]
          _ = (x' * v0) * (qJ p - (m : QAlg p)) := by rw [hv0_inter]
          _ = x' * ((l : QAlg p) * v1) := by rw [mul_assoc, ← hv1_eq]
          _ = (x' * (l : QAlg p)) * v1 := by rw [← mul_assoc]
          _ = ((l : QAlg p) * x') * v1 := by rw [hcomm_l]
          _ = (l : QAlg p) * (x' * v1) := by rw [mul_assoc]
      exact qAlg_nat_mul_cancel hl.ne_zero h1
    obtain ⟨a, b, hv1_gen⟩ := hM_gen v1 ⟨e0, e1, e2, e3, rfl⟩ hv1_inter
    -- Cancel v0 on the left from v0 * (l * (a + b j)) = v0 * (j - m)!
    have hmul_eq : v0 * ((l : QAlg p) * ((a : QAlg p) + (b : QAlg p) * qJ p)) =
        v0 * (qJ p - (m : QAlg p)) := by
      have hcomm : v0 * (l : QAlg p) = (l : QAlg p) * v0 := by ext <;> simp <;> ring
      rw [← mul_assoc, hcomm, mul_assoc, ← hv1_gen, hv1_eq]
    have hq0_ne : qNorm p v0 ≠ 0 := (qNorm_eq_zero_iff hp hmod v0).not.mpr hv0_ne
    let v0inv : QAlg p := (qNorm p v0)⁻¹ • qConj v0
    have hv0_inv_mul : v0inv * v0 = 1 := by
      have h1 := qConj_mul_q v0
      have hmul : v0inv * v0 = (qNorm p v0)⁻¹ • (qConj v0 * v0) := by
        simp only [v0inv, Algebra.smul_mul_assoc]
      rw [hmul, h1]
      ext <;> simp [hq0_ne]
    have hcoeff : (l : QAlg p) * ((a : QAlg p) + (b : QAlg p) * qJ p) = qJ p - (m : QAlg p) := by
      calc _ = v0inv * (v0 * ((l : QAlg p) * ((a : QAlg p) + (b : QAlg p) * qJ p))) := by
            rw [← mul_assoc, hv0_inv_mul, one_mul]
        _ = v0inv * (v0 * (qJ p - (m : QAlg p))) := by rw [hmul_eq]
        _ = qJ p - (m : QAlg p) := by rw [← mul_assoc, hv0_inv_mul, one_mul]
    have hJcoeff := congrArg QuaternionAlgebra.imJ hcoeff
    simp [qJ] at hJcoeff
    have hZ : (l : ℤ) * b = 1 := by exact_mod_cast hJcoeff
    have hdvd1 : (l : ℤ) ∣ 1 := ⟨b, hZ.symm⟩
    have hle1 : l ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd1
      simpa using Nat.le_of_dvd (by norm_num) this
    exact absurd hle1 (by have := hl.two_le; omega)
  -- Therefore n0.natAbs = 1, so n0 = 1 ∨ n0 = -1!
  have hnat1 : n0.natAbs = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ n0.natAbs := by omega
    obtain ⟨l, hl_prime, hl_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n0.natAbs ≠ 1)
    have hl_dvdZ : (l : ℤ) ∣ n0 := Int.natCast_dvd.mpr hl_dvd
    by_cases hl2 : l = 2
    · subst hl2; exact h2_ndvd_n0 hl_dvdZ
    · by_cases hlp : l = p
      · subst hlp; exact hp_ndvd_n0 hl_dvdZ
      · exact hodd_ndvd_n0 l hl_prime hl2 hlp hl_dvdZ
  have hn0_pm : n0 = 1 ∨ n0 = -1 := Int.natAbs_eq_iff.mp hnat1
  refine ⟨v0, hv0O, ?_, hv0_inter⟩
  rcases hn0_pm with rfl | rfl
  · left; simpa using hn0
  · right; simpa using hn0

/-! ### Section 4: `Γ_PSU`, Discreteness, Cocompactness (Minkowski), and `r(w_2) = 2` on `Disk` -/

private lemma qOfInt_mul {p : ℕ} (hmod : p % 24 = 13) (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) :
    ∃ c0 c1 c2 c3 : ℤ, qOfInt p a0 a1 a2 a3 * qOfInt p b0 b1 b2 b3 = qOfInt p c0 c1 c2 c3 := by
  set k : ℤ := (((p - 1) / 4 : ℕ) : ℤ)
  have hpQ : (p : ℚ) = 4 * (k : ℚ) + 1 := by
    have : (p : ℤ) = 4 * k + 1 := by omega
    exact_mod_cast this
  refine ⟨a0 * b0 + k * a1 * b1 - 2 * a2 * b2 - 2 * a2 * b3 + 2 * k * a3 * b3,
    a0 * b1 + a1 * b0 + a1 * b1 + 2 * a2 * b3 - 2 * a3 * b2,
    a0 * b2 + k * a1 * b3 + a2 * b0 + a2 * b1 - k * a3 * b1,
    a0 * b3 + a1 * b2 + a1 * b3 - a2 * b1 + a3 * b0, ?_⟩
  ext <;> simp only [qOfInt, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, hpQ] <;> push_cast <;> ring

private noncomputable def qToSU (p : ℕ) (q : QAlg p) (hq : qNorm p q = 1) : SU11 :=
  ⟨qAlpha q, qBeta p q, by
    have := qNorm_eq_normSq_sub q
    rw [hq] at this
    simpa using this.symm⟩

private lemma qToSU_mul {p : ℕ} {q₁ q₂ : QAlg p} (h₁ : qNorm p q₁ = 1) (h₂ : qNorm p q₂ = 1) :
    qToSU p (q₁ * q₂) (by rw [qNorm_mul, h₁, h₂, mul_one]) = qToSU p q₁ h₁ * qToSU p q₂ h₂ := by
  apply SU11.ext
  · exact qAlpha_mul q₁ q₂
  · exact qBeta_mul q₁ q₂

private def gammaSU (p : ℕ) (hmod : p % 24 = 13) : Subgroup SU11 where
  carrier := { g | ∃ c0 c1 c2 c3 : ℤ, ∃ hq : qNorm p (qOfInt p c0 c1 c2 c3) = 1,
    g = qToSU p (qOfInt p c0 c1 c2 c3) hq }
  one_mem' := by
    refine ⟨1, 0, 0, 0, by simp [qNorm, qOfInt], ?_⟩
    apply SU11.ext <;> simp [qToSU, qAlpha, qBeta, qOfInt]
  mul_mem' := by
    rintro _ _ ⟨a0, a1, a2, a3, ha, rfl⟩ ⟨b0, b1, b2, b3, hb, rfl⟩
    obtain ⟨c0, c1, c2, c3, hmul⟩ := qOfInt_mul hmod a0 a1 a2 a3 b0 b1 b2 b3
    have hc : qNorm p (qOfInt p c0 c1 c2 c3) = 1 := by
      rw [← hmul, qNorm_mul, ha, hb, mul_one]
    refine ⟨c0, c1, c2, c3, hc, ?_⟩
    rw [← qToSU_mul ha hb]
    apply SU11.ext <;> simp [qToSU, hmul]
  inv_mem' := by
    rintro _ ⟨a0, a1, a2, a3, ha, rfl⟩
    refine ⟨a0 + a1, -a1, -a2, -a3, ?_, ?_⟩
    · rw [← qConj_qOfInt]; simpa [qNorm, qConj] using ha
    · apply SU11.ext
      · simp only [SU11.inv_α, qToSU, qAlpha, qOfInt, star_add, star_mul, Complex.star_def,
          Complex.conj_I, Complex.conj_ofReal, map_ratCast]
        push_cast; ring
      · simp only [SU11.inv_β, qToSU, qBeta, qOfInt]
        push_cast; ring

private def gammaPSU (p : ℕ) (hmod : p % 24 = 13) : Subgroup PSU11 :=
  (gammaSU p hmod).map (QuotientGroup.mk' SU11.signSubgroup)

private lemma gammaSU_conjW2 {p : ℕ} (hmod : p % 24 = 13) {g : SU11}
    (hg : g ∈ gammaSU p hmod) : SU11.conjW2SU g ∈ gammaSU p hmod := by
  obtain ⟨c0, c1, c2, c3, hq, rfl⟩ := hg
  have hq' : qNorm p (qOfInt p (c0 + c1) (-c1) (c2 + c3) (-c3)) = 1 := by
    have : qNorm p (qOfInt p (c0 + c1) (-c1) (c2 + c3) (-c3)) = qNorm p (qOfInt p c0 c1 c2 c3) := by
      simp only [qNorm, qOfInt]; push_cast; ring
    rw [this, hq]
  refine ⟨c0 + c1, -c1, c2 + c3, -c3, hq', ?_⟩
  apply SU11.ext <;> simp [SU11.conjW2SU, qToSU, qAlpha, qBeta, qOfInt] <;> push_cast <;> ring

private lemma gammaPSU_conjW2 {p : ℕ} (hmod : p % 24 = 13) {g : PSU11}
    (hg : g ∈ gammaPSU p hmod) : conjW2 g ∈ gammaPSU p hmod := by
  obtain ⟨u, hu, rfl⟩ := hg
  exact ⟨SU11.conjW2SU u, gammaSU_conjW2 hmod hu, rfl⟩

private lemma gammaSU_discrete {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) (M : ℝ) :
    Set.Finite { g : SU11 | g ∈ gammaSU p hmod ∧ Complex.normSq g.α ≤ M } := by
  -- Bound integer coordinates (c0, c1, c2, c3) in terms of M
  set K : ℤ := Int.ceil (4 * max M 1) + 4
  have hK_ge : 4 * max M 1 ≤ (K : ℝ) := by
    have h1 := Int.le_ceil (4 * max M 1)
    have h2 : (K : ℝ) = (Int.ceil (4 * max M 1) : ℝ) + 4 := by simp [K]
    linarith
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K)
  let f : ℤ × ℤ × ℤ × ℤ → SU11 := fun t =>
    if h : qNorm p (qOfInt p t.1 t.2.1 t.2.2.1 t.2.2.2) = 1 then
      qToSU p (qOfInt p t.1 t.2.1 t.2.2.1 t.2.2.2) h
    else 1
  refine (box.finite_toSet.image f).subset ?_
  rintro g ⟨⟨c0, c1, c2, c3, hq, rfl⟩, hM⟩
  refine ⟨(c0, c1, c2, c3), ?_, by simp [f, hq]⟩
  have hnormSq : Complex.normSq (qAlpha (qOfInt p c0 c1 c2 c3)) =
      (((2 * c0 + c1 : ℤ) : ℝ) ^ 2 + 2 * ((2 * c2 + c3 : ℤ) : ℝ) ^ 2) / 4 := by
    simp only [qAlpha, qOfInt, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast; nlinarith
  have hnormSq_le : Complex.normSq (qAlpha (qOfInt p c0 c1 c2 c3)) ≤ max M 1 :=
    le_trans hM (le_max_left _ _)
  have hA2B2 : ((2 * c0 + c1 : ℤ) : ℝ) ^ 2 + 2 * ((2 * c2 + c3 : ℤ) : ℝ) ^ 2 ≤ (K : ℝ) := by
    linarith
  have hA2B2Z : (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 ≤ K := by exact_mod_cast hA2B2
  have hnorm_eq : (2 * c0 + c1) ^ 2 + 2 * (2 * c2 + c3) ^ 2 -
      (p : ℤ) * (c1 ^ 2 + 2 * c3 ^ 2) = 4 := by
    obtain ⟨n, hn, h4n⟩ := qNorm_qOfInt_int hmod c0 c1 c2 c3
    have : n = 1 := by exact_mod_cast (hn.symm.trans hq)
    omega
  have hp_ge1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.one_le
  have hK_nn : 0 ≤ K := by
    have : (0 : ℝ) ≤ (K : ℝ) := by linarith [le_max_right M 1]
    exact_mod_cast this
  have hbd_sq : ∀ x : ℤ, x ^ 2 ≤ K → -K ≤ x ∧ x ≤ K := by
    intro x hx
    constructor <;> nlinarith
  have hA : -K ≤ 2 * c0 + c1 ∧ 2 * c0 + c1 ≤ K := hbd_sq _ (by nlinarith)
  have hB : -K ≤ 2 * c2 + c3 ∧ 2 * c2 + c3 ≤ K := hbd_sq _ (by nlinarith)
  have hc1_sq : c1 ^ 2 ≤ K := by nlinarith
  have hc3_sq : c3 ^ 2 ≤ K := by nlinarith
  have hc1 : -K ≤ c1 ∧ c1 ≤ K := hbd_sq _ hc1_sq
  have hc3 : -K ≤ c3 ∧ c3 ≤ K := hbd_sq _ hc3_sq
  have hc0 : -K ≤ c0 ∧ c0 ≤ K := by omega
  have hc2 : -K ≤ c2 ∧ c2 ≤ K := by omega
  simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hc0, hc1, hc2, hc3⟩

/-! #### Cocompactness of `gammaSU` via Minkowski's Convex Body Theorem -/

private noncomputable def latMat1 (p : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1 / 2, 0, 0;
     0, 0, Real.sqrt 2, Real.sqrt 2 / 2;
     0, Real.sqrt p / 2, 0, 0;
     0, 0, 0, -(Real.sqrt p * Real.sqrt 2 / 2)]

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have hfin : ((3 : Fin 4).val = 3) ∧
      (Fin.succ (0 : Fin 3) = 1) ∧ (Fin.succ (1 : Fin 3) = 2) ∧ (Fin.succ (2 : Fin 3) = 3) ∧
      (Fin.succAbove (0 : Fin 4) 0 = 1) ∧ (Fin.succAbove (0 : Fin 4) 1 = 2) ∧ (Fin.succAbove (0 : Fin 4) 2 = 3) ∧
      (Fin.succAbove (1 : Fin 4) 0 = 0) ∧ (Fin.succAbove (1 : Fin 4) 1 = 2) ∧ (Fin.succAbove (1 : Fin 4) 2 = 3) ∧
      (Fin.succAbove (2 : Fin 4) 0 = 0) ∧ (Fin.succAbove (2 : Fin 4) 1 = 1) ∧ (Fin.succAbove (2 : Fin 4) 2 = 3) ∧
      (Fin.succAbove (3 : Fin 4) 0 = 0) ∧ (Fin.succAbove (3 : Fin 4) 1 = 1) ∧ (Fin.succAbove (3 : Fin 4) 2 = 2) := by
    decide
  rcases hfin with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  ring

private lemma det_latMat1 (p : ℕ) : (latMat1 p).det = (p : ℝ) / 2 := by
  rw [det_fin_four]
  simp [latMat1]
  ring_nf
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  ring

private noncomputable def leftMulMat (h : SU11) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a0 := h.α.re; let a1 := h.α.im; let b0 := h.β.re; let b1 := h.β.im
  !![a0, -a1, b0, b1;
     a1, a0, b1, -b0;
     b0, b1, a0, -a1;
     b1, -b0, a1, a0]

private lemma det_leftMulMat (h : SU11) : (leftMulMat h).det = 1 := by
  rw [det_fin_four]
  simp only [leftMulMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  have hdet : h.α.re ^ 2 + h.α.im ^ 2 - (h.β.re ^ 2 + h.β.im ^ 2) = 1 := by
    have := h.det_eq
    simp only [Complex.normSq_apply] at this
    nlinarith
  linear_combination (h.α.re ^ 2 + h.α.im ^ 2 - (h.β.re ^ 2 + h.β.im ^ 2) + 1) * hdet

private lemma leftMulMat_mulVec_q (p : ℕ) (h : SU11) (c : Fin 4 → ℤ) :
    let q := qOfInt p (c 0) (c 1) (c 2) (c 3)
    let v := (leftMulMat h * latMat1 p).mulVec (fun i => (c i : ℝ))
    let α' := h.α * qAlpha q + h.β * star (qBeta p q)
    let β' := h.α * qBeta p q + h.β * star (qAlpha q)
    v 0 = α'.re ∧ v 1 = α'.im ∧ v 2 = β'.re ∧ v 3 = β'.im := by
  intro q v α' β'
  have hv : v = (leftMulMat h).mulVec ((latMat1 p).mulVec (fun i => (c i : ℝ))) := by
    simp only [v, Matrix.mulVec_mulVec]
  have h1 : (latMat1 p).mulVec (fun i => (c i : ℝ)) =
      ![(qAlpha q).re, (qAlpha q).im, (qBeta p q).re, (qBeta p q).im] := by
    ext i
    fin_cases i <;>
      simp [latMat1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, q, qOfInt, qAlpha, qBeta] <;>
      ring
  rw [hv, h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [leftMulMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, α', β',
      Complex.star_def] <;> ring

private lemma minkowski_short_elem {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) (h : SU11) :
    ∃ (c : Fin 4 → ℤ), qOfInt p (c 0) (c 1) (c 2) (c 3) ≠ 0 ∧
      let q := qOfInt p (c 0) (c 1) (c 2) (c 3)
      let α' := h.α * qAlpha q + h.β * star (qBeta p q)
      let β' := h.α * qBeta p q + h.β * star (qAlpha q)
      |α'.re| < (p : ℝ) + 2 ∧ |α'.im| < (p : ℝ) + 2 ∧
      |β'.re| < (p : ℝ) + 2 ∧ |β'.im| < (p : ℝ) + 2 := by
  set A : Matrix (Fin 4) (Fin 4) ℝ := leftMulMat h * latMat1 p
  have hAdet : A.det = (p : ℝ) / 2 := by
    simp only [A, Matrix.det_mul, det_leftMulMat, det_latMat1, one_mul]
  have hAdet_ne : A.det ≠ 0 := by
    rw [hAdet]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    linarith
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  let eA : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    LinearEquiv.ofLinear (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv A hAunit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul A hAunit, Matrix.toLin'_one])
  let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := (Pi.basisFun ℝ (Fin 4)).map eA
  have hMatb : Matrix.of b = Aᵀ := by
    ext i j
    simp [b, eA, Matrix.of_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hvol_fund : MeasureTheory.volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal ((p : ℝ) / 2) := by
    rw [ZSpan.volume_fundamentalDomain, hMatb, Matrix.det_transpose, hAdet]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) / 2 := by positivity
    rw [abs_of_nonneg hp_nn]
  set R : ℝ := (p : ℝ) + 2
  have hR_pos : 0 < R := by positivity
  let s : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Ioo (-R) R
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have := hx i (Set.mem_univ i)
    simp only [Set.mem_Ioo, Pi.neg_apply] at this ⊢
    constructor <;> linarith
  have hs_conv : Convex ℝ s := convex_pi fun _ _ => convex_Ioo (-R) R
  have hvol_s : MeasureTheory.volume s = ENNReal.ofReal ((2 * R) ^ 4) := by
    change MeasureTheory.volume (Set.univ.pi fun _ : Fin 4 => Set.Ioo (-R) R) = _
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith)]
    ring_nf
  have hlt : MeasureTheory.volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) <
      MeasureTheory.volume s := by
    rw [hvol_fund, hvol_s, Module.finrank_fin_fun]
    have h2pow : (2 : ENNReal) ^ 4 = ENNReal.ofReal (16 : ℝ) := by norm_num
    rw [h2pow, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have : (2 * R) ^ 4 = 16 * ((p : ℝ) + 2) ^ 4 := by simp [R]; ring
    rw [this]
    nlinarith [sq_nonneg (p : ℝ), sq_nonneg ((p : ℝ) + 2)]
  have hfund0 := ZSpan.isAddFundamentalDomain b (MeasureTheory.volume : MeasureTheory.Measure (Fin 4 → ℝ))
  let L : AddSubgroup (Fin 4 → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hfund : MeasureTheory.IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) MeasureTheory.volume :=
    ⟨hfund0.nullMeasurableSet, hfund0.ae_covers, hfund0.aedisjoint⟩
  have hsurj : Function.Surjective (fun c : Fin 4 → ℤ =>
      (⟨∑ i : Fin 4, c i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩ : L)) := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submodule.span ℤ (Set.range b) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact ⟨c, Subtype.ext hc⟩
  haveI : Countable L := hsurj.countable
  obtain ⟨⟨x, hx_mem⟩, hx_ne, hx_s⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hs_symm hs_conv hlt
  have hx_ne0 : x ≠ 0 := fun h0 => hx_ne (Subtype.ext h0)
  have hx_span : x ∈ Submodule.span ℤ (Set.range b) := hx_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
  obtain ⟨c, hc⟩ := hx_span
  have hx_eq : x = A.mulVec (fun i => (c i : ℝ)) := by
    rw [← hc]
    ext j
    simp [b, eA, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, zsmul_eq_mul, mul_comm]
  have hq_ne : qOfInt p (c 0) (c 1) (c 2) (c 3) ≠ 0 := by
    intro h0
    have hc0 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
      have hre := congrArg QuaternionAlgebra.re h0
      have hI := congrArg QuaternionAlgebra.imI h0
      have hJ := congrArg QuaternionAlgebra.imJ h0
      have hK := congrArg QuaternionAlgebra.imK h0
      simp only [qOfInt, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at hre hI hJ hK
      have hc1 : c 1 = 0 := by exact_mod_cast (by linarith : ((c 1 : ℤ) : ℚ) = 0)
      have hc3 : c 3 = 0 := by exact_mod_cast (by linarith : ((c 3 : ℤ) : ℚ) = 0)
      rw [hc1] at hre; rw [hc3] at hJ
      have hc0' : c 0 = 0 := by exact_mod_cast (by linarith : ((c 0 : ℤ) : ℚ) = 0)
      have hc2' : c 2 = 0 := by exact_mod_cast (by linarith : ((c 2 : ℤ) : ℚ) = 0)
      exact ⟨hc0', hc1, hc2', hc3⟩
    apply hx_ne0
    rw [hx_eq]
    have hfun : (fun i : Fin 4 => (c i : ℝ)) = 0 := by
      ext i; fin_cases i <;> simp [hc0]
    rw [hfun, Matrix.mulVec_zero]
  obtain ⟨hv0, hv1, hv2, hv3⟩ := leftMulMat_mulVec_q p h c
  have hbd : ∀ i : Fin 4, |x i| < R := fun i => abs_lt.mpr (hx_s i (Set.mem_univ i))
  refine ⟨c, hq_ne, ?_, ?_, ?_, ?_⟩
  · rw [← hv0, ← hx_eq]; exact hbd 0
  · rw [← hv1, ← hx_eq]; exact hbd 1
  · rw [← hv2, ← hx_eq]; exact hbd 2
  · rw [← hv3, ← hx_eq]; exact hbd 3

private theorem gammaSU_cocompact {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∃ R : ℝ, R < 1 ∧ ∀ z : Disk, ∃ g ∈ gammaSU p hmod,
      Complex.normSq (Disk.actSU g z).1 ≤ R := by
  set M0 : ℕ := 2 * (p + 2) ^ 2
  -- Finite type of (N, residue class mod N) with 1 ≤ |N| ≤ M0
  let NormType := { N : ℤ // N ≠ 0 ∧ N.natAbs ≤ M0 }
  haveI : Finite NormType := by
    have hsub : Set.Finite { N : ℤ | N ≠ 0 ∧ N.natAbs ≤ M0 } :=
      (Finset.Icc (-(M0 : ℤ)) (M0 : ℤ)).finite_toSet.subset (fun N ⟨_, hle⟩ => by
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega)
    exact hsub.to_subtype
  haveI : ∀ N : NormType, NeZero N.1.natAbs := fun N => ⟨Int.natAbs_ne_zero.mpr N.2.1⟩
  let Idx := Σ N : NormType, (Fin 4 → ZMod N.1.natAbs)
  haveI : Finite Idx := inferInstance
  let Attainable (idx : Idx) : Prop :=
    ∃ c : Fin 4 → ℤ, qNorm p (qOfInt p (c 0) (c 1) (c 2) (c 3)) = (idx.1.1 : ℚ) ∧
      ∀ i : Fin 4, (c i : ZMod idx.1.1.natAbs) = idx.2 i
  classical
  let rep (idx : Idx) : Fin 4 → ℤ :=
    if h : Attainable idx then Classical.choose h else 0
  let repBound (idx : Idx) : ℝ :=
    let q0 := qOfInt p (rep idx 0) (rep idx 1) (rep idx 2) (rep idx 3)
    Complex.normSq (qAlpha q0) + Complex.normSq (qBeta p q0)
  -- Uniform bound B over the finite type Idx
  have hfin_range : (Set.range repBound).Finite := Set.finite_range repBound
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ idx : Idx, repBound idx ≤ B := by
    refine ⟨max 1 (hfin_range.toFinset.sup' (by
      have h1M0 : (1 : ℤ).natAbs ≤ M0 := by
        simp only [M0, Int.natAbs_one]
        have : 1 ≤ (p + 2) ^ 2 := Nat.one_le_pow 2 (p + 2) (by omega)
        omega
      refine ⟨repBound ⟨⟨1, by norm_num, h1M0⟩, 0⟩, ?_⟩
      exact hfin_range.mem_toFinset.mpr ⟨_, rfl⟩) id), le_max_left _ _, fun idx => ?_⟩
    exact le_trans (Finset.le_sup' id (hfin_range.mem_toFinset.mpr ⟨idx, rfl⟩)) (le_max_right _ _)
  set R0 : ℝ := (p : ℝ) + 2
  set C : ℝ := 8 * R0 ^ 2 * B
  have hC_ge : 1 ≤ C := by
    have hR0 : 1 ≤ R0 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      simp only [R0]; linarith
    have hCdef : C = 8 * R0 ^ 2 * B := rfl
    nlinarith [hB.1]
  refine ⟨1 - 1 / (C + 1), sub_lt_self 1 (by positivity), ?_⟩
  intro z
  set h : SU11 := Disk.transTo z
  obtain ⟨c, hq_ne, h0, h1, h2, h3⟩ := minkowski_short_elem hp hmod h⁻¹
  set q := qOfInt p (c 0) (c 1) (c 2) (c 3)
  set α' := h⁻¹.α * qAlpha q + h⁻¹.β * star (qBeta p q)
  set β' := h⁻¹.α * qBeta p q + h⁻¹.β * star (qAlpha q)
  have hnormSq_α' : Complex.normSq α' < 2 * R0 ^ 2 := by
    rw [Complex.normSq_apply]
    have ha : α'.re ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h0)
    have hb : α'.im ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h1)
    nlinarith
  have hnormSq_β' : Complex.normSq β' < 2 * R0 ^ 2 := by
    rw [Complex.normSq_apply]
    have ha : β'.re ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h2)
    have hb : β'.im ^ 2 < R0 ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (by positivity : 0 < R0)]; exact h3)
    nlinarith
  obtain ⟨N, hNq, _⟩ := qNorm_qOfInt_int hmod (c 0) (c 1) (c 2) (c 3)
  have hN_ne : N ≠ 0 := by
    intro h0N
    have : qNorm p q = 0 := by rw [hNq, h0N]; simp
    exact hq_ne ((qNorm_eq_zero_iff hp hmod q).mp this)
  have hN_eq_sub : (N : ℝ) = Complex.normSq α' - Complex.normSq β' := by
    have h1 := SU11.normSq_mul_sub h⁻¹.α h⁻¹.β (qAlpha q) (qBeta p q)
    rw [h⁻¹.det_eq, one_mul, ← qNorm_eq_normSq_sub q, hNq] at h1
    simpa [α', β'] using h1.symm
  have hN_le : N.natAbs ≤ M0 := by
    have habs : |(N : ℝ)| < (M0 : ℝ) := by
      rw [hN_eq_sub, abs_lt]
      have hnn1 : 0 ≤ Complex.normSq α' := Complex.normSq_nonneg _
      have hnn2 : 0 ≤ Complex.normSq β' := Complex.normSq_nonneg _
      have hM0R : (M0 : ℝ) = 2 * R0 ^ 2 := by simp [M0, R0]
      constructor <;> linarith
    have hnatR : (N.natAbs : ℝ) < (M0 : ℝ) := by
      have : (N.natAbs : ℝ) = |(N : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith
    have hnat : N.natAbs < M0 := by exact_mod_cast hnatR
    omega
  let idx : Idx := ⟨⟨N, hN_ne, hN_le⟩, fun i => (c i : ZMod N.natAbs)⟩
  have hatt : Attainable idx := ⟨c, hNq, fun _ => rfl⟩
  have hrep_spec := Classical.choose_spec hatt
  set c0 := rep idx
  have hc0_eq : c0 = Classical.choose hatt := by simp [c0, rep, hatt]
  rw [← hc0_eq] at hrep_spec
  set q0 := qOfInt p (c0 0) (c0 1) (c0 2) (c0 3)
  -- c i - c0 i is divisible by N for all i
  have hdvd : ∀ i : Fin 4, N ∣ (c i - c0 i) := by
    intro i
    have hz : ((c i - c0 i : ℤ) : ZMod N.natAbs) = 0 := by
      push_cast; rw [hrep_spec.2 i]; simp [idx]
    have hnat_dvd : (N.natAbs : ℤ) ∣ (c i - c0 i) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (c i - c0 i) N.natAbs).mp hz
    exact Int.natAbs_dvd.mp hnat_dvd
  choose r hr using hdvd
  set qr := qOfInt p (r 0) (r 1) (r 2) (r 3)
  have hq_sub : q = q0 + (N : QAlg p) * qr := by
    ext <;> simp only [q, q0, qr, qOfInt, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_intCast, QuaternionAlgebra.imI_intCast, QuaternionAlgebra.imJ_intCast,
      QuaternionAlgebra.imK_intCast] <;>
    (have hr0 : ((c 0 : ℚ) - (c0 0 : ℚ)) = (N : ℚ) * (r 0 : ℚ) := by exact_mod_cast hr 0;
     have hr1 : ((c 1 : ℚ) - (c0 1 : ℚ)) = (N : ℚ) * (r 1 : ℚ) := by exact_mod_cast hr 1;
     have hr2 : ((c 2 : ℚ) - (c0 2 : ℚ)) = (N : ℚ) * (r 2 : ℚ) := by exact_mod_cast hr 2;
     have hr3 : ((c 3 : ℚ) - (c0 3 : ℚ)) = (N : ℚ) * (r 3 : ℚ) := by exact_mod_cast hr 3;
     linarith)
  -- γ := 1 + qr * qConj q0 ∈ O, and γ * q0 = q, so qNorm p γ = 1!
  set γ : QAlg p := 1 + qr * qConj q0
  have hγO : ∃ d0 d1 d2 d3 : ℤ, γ = qOfInt p d0 d1 d2 d3 := by
    have hconj : qConj q0 = qOfInt p (c0 0 + c0 1) (-c0 1) (-c0 2) (-c0 3) :=
      qConj_qOfInt p (c0 0) (c0 1) (c0 2) (c0 3)
    obtain ⟨m0, m1, m2, m3, hm⟩ := qOfInt_mul hmod (r 0) (r 1) (r 2) (r 3)
      (c0 0 + c0 1) (-c0 1) (-c0 2) (-c0 3)
    refine ⟨1 + m0, m1, m2, m3, ?_⟩
    have h1 : (1 : QAlg p) = qOfInt p 1 0 0 0 := by ext <;> simp [qOfInt]
    rw [show γ = 1 + qr * qConj q0 from rfl, hconj, hm, h1]
    ext <;> simp [qOfInt] <;> ring
  have hγ_mul : γ * q0 = q := by
    rw [show γ = 1 + qr * qConj q0 from rfl, add_mul, one_mul, mul_assoc, qConj_mul_q q0,
      hrep_spec.1, hq_sub]
    have hsc : qr * ⟨(N : ℚ), 0, 0, 0⟩ = (N : QAlg p) * qr := by ext <;> simp <;> ring
    rw [hsc]
  have hγ_norm : qNorm p γ = 1 := by
    have h1 : qNorm p γ * qNorm p q0 = qNorm p q := by rw [← qNorm_mul, hγ_mul]
    rw [hrep_spec.1, hNq] at h1
    have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN_ne
    exact mul_right_cancel₀ hNQ (by linarith)
  set gSU : SU11 := qToSU p γ hγ_norm
  have hgSU_mem : gSU ∈ gammaSU p hmod := by
    obtain ⟨d0, d1, d2, d3, hd⟩ := hγO
    refine ⟨d0, d1, d2, d3, hd ▸ hγ_norm, ?_⟩
    apply SU11.ext <;> simp [gSU, qToSU, hd]
  -- Bound normSq (h⁻¹ * gSU).α via (h⁻¹ * gSU) * q0 = h⁻¹ * q!
  set u := h⁻¹ * gSU
  have hu_mul_α : u.α * qAlpha q0 + u.β * star (qBeta p q0) = α' := by
    have hα : qAlpha q = qAlpha γ * qAlpha q0 + qBeta p γ * star (qBeta p q0) := by
      rw [← hγ_mul]; exact qAlpha_mul γ q0
    have hβ : qBeta p q = qAlpha γ * qBeta p q0 + qBeta p γ * star (qAlpha q0) := by
      rw [← hγ_mul]; exact qBeta_mul γ q0
    simp only [u, α', gSU, qToSU, SU11.mul_α, SU11.mul_β, hα, hβ, star_add, star_mul, star_star]
    ring
  have hu_mul_β : u.α * qBeta p q0 + u.β * star (qAlpha q0) = β' := by
    have hα : qAlpha q = qAlpha γ * qAlpha q0 + qBeta p γ * star (qBeta p q0) := by
      rw [← hγ_mul]; exact qAlpha_mul γ q0
    have hβ : qBeta p q = qAlpha γ * qBeta p q0 + qBeta p γ * star (qAlpha q0) := by
      rw [← hγ_mul]; exact qBeta_mul γ q0
    simp only [u, β', gSU, qToSU, SU11.mul_α, SU11.mul_β, hα, hβ, star_add, star_mul, star_star]
    ring
  have huα_eq : (N : ℂ) * u.α = α' * star (qAlpha q0) - β' * star (qBeta p q0) := by
    have hdet0 : qAlpha q0 * star (qAlpha q0) - qBeta p q0 * star (qBeta p q0) = (N : ℂ) := by
      have h1 := qNorm_eq_normSq_sub q0
      rw [hrep_spec.1] at h1
      have ha : qAlpha q0 * star (qAlpha q0) = (Complex.normSq (qAlpha q0) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hb : qBeta p q0 * star (qBeta p q0) = (Complex.normSq (qBeta p q0) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [ha, hb, ← Complex.ofReal_sub, ← h1]
      simp [idx]
    linear_combination star (qAlpha q0) * hu_mul_α - star (qBeta p q0) * hu_mul_β - u.α * hdet0
  have huα_bd : Complex.normSq u.α ≤ C := by
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hpos : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN_ne
      have hsq : (1 : ℤ) ≤ N ^ 2 := by
        have h1 : (N.natAbs : ℤ) ^ 2 = N ^ 2 := Int.natAbs_sq N
        have h2 : (1 : ℤ) ≤ (N.natAbs : ℤ) := by exact_mod_cast hpos
        nlinarith
      exact_mod_cast hsq
    have hNsq : Complex.normSq ((N : ℂ) * u.α) = (N : ℝ) ^ 2 * Complex.normSq u.α := by
      rw [map_mul, Complex.normSq_intCast, sq]
    have htri : Complex.normSq (α' * star (qAlpha q0) - β' * star (qBeta p q0)) ≤
        2 * (Complex.normSq α' * Complex.normSq (qAlpha q0) +
          Complex.normSq β' * Complex.normSq (qBeta p q0)) := by
      have hsub : ∀ x y : ℂ, Complex.normSq (x - y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
        intro x y
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        nlinarith [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]
      have h1 := hsub (α' * star (qAlpha q0)) (β' * star (qBeta p q0))
      simpa [map_mul, Complex.normSq_conj] using h1
    have hrepB : Complex.normSq (qAlpha q0) + Complex.normSq (qBeta p q0) ≤ B := hB.2 idx
    have hnn1 : 0 ≤ Complex.normSq (qAlpha q0) := Complex.normSq_nonneg _
    have hnn2 : 0 ≤ Complex.normSq (qBeta p q0) := Complex.normSq_nonneg _
    have hnn3 : 0 ≤ Complex.normSq u.α := Complex.normSq_nonneg _
    have hstep : Complex.normSq ((N : ℂ) * u.α) ≤ C := by
      rw [huα_eq]
      calc Complex.normSq (α' * star (qAlpha q0) - β' * star (qBeta p q0))
          ≤ 2 * (Complex.normSq α' * Complex.normSq (qAlpha q0) +
              Complex.normSq β' * Complex.normSq (qBeta p q0)) := htri
        _ ≤ 2 * (2 * R0 ^ 2 * Complex.normSq (qAlpha q0) +
              2 * R0 ^ 2 * Complex.normSq (qBeta p q0)) := by nlinarith
        _ = 4 * R0 ^ 2 * (Complex.normSq (qAlpha q0) + Complex.normSq (qBeta p q0)) := by ring
        _ ≤ 4 * R0 ^ 2 * B := by nlinarith
        _ ≤ C := by simp only [C]; nlinarith [hB.1]
    rw [hNsq] at hstep
    nlinarith
  -- Now act by gSU⁻¹ on z = actSU h zero!
  refine ⟨gSU⁻¹, (gammaSU p hmod).inv_mem hgSU_mem, ?_⟩
  have hact : Disk.actSU gSU⁻¹ z = Disk.actSU u⁻¹ Disk.zero := by
    have hz : z = Disk.actSU h Disk.zero := (Disk.actSU_transTo_zero z).symm
    rw [hz, ← Disk.actSU_mul]
    have : u⁻¹ = gSU⁻¹ * h := by simp [u]
    rw [this]
  rw [hact, Disk.normSq_actSU_zero]
  have huinv : Complex.normSq u⁻¹.α = Complex.normSq u.α := by simp [Complex.normSq_conj]
  rw [huinv]
  have hpos : 0 < Complex.normSq u.α := Complex.normSq_pos.mpr (SU11.alpha_ne_zero u)
  have hle : 1 / (C + 1) ≤ 1 / Complex.normSq u.α :=
    one_div_le_one_div_of_le hpos (by linarith)
  linarith

/-! #### Exact `w_2`-fixed points on `gammaPSU \ Disk` (`r(w_2) = 2`) -/

private def w2SU : SU11 := ⟨Complex.I, 0, by simp⟩

private lemma actSU_w2SU (z : Disk) : Disk.actSU w2SU z = Disk.neg z := by
  ext
  simp only [Disk.actSU, w2SU, Disk.neg, star_zero, zero_mul, zero_add, add_zero,
    Complex.star_def, Complex.conj_I]
  rw [div_neg, mul_div_cancel_left₀ _ Complex.I_ne_zero]

private lemma w2SU_sq : w2SU * w2SU = SU11.negOne := by
  apply SU11.ext <;> simp [w2SU, SU11.negOne, Complex.I_mul_I]

private lemma w2SU_inv : w2SU⁻¹ = SU11.negOne * w2SU := by
  apply SU11.ext <;> simp [w2SU, SU11.negOne, Complex.star_def, Complex.conj_I]

private lemma w2SU_conj (u : SU11) : w2SU * u * w2SU⁻¹ = SU11.conjW2SU u := by
  apply SU11.ext
  · change (w2SU * u * w2SU⁻¹).α = u.α
    simp only [SU11.mul_α, SU11.inv_α, SU11.inv_β, w2SU,
      Complex.star_def, Complex.conj_I, star_zero, mul_zero, add_zero, zero_mul, neg_zero]
    linear_combination -u.α * Complex.I_sq
  · change (w2SU * u * w2SU⁻¹).β = -u.β
    simp only [SU11.mul_β, SU11.inv_α, SU11.inv_β, w2SU,
      Complex.star_def, Complex.conj_I, map_neg, neg_neg, mul_zero, add_zero, zero_mul, neg_zero, zero_add]
    linear_combination u.β * Complex.I_sq

private lemma negOne_comm (g : SU11) : SU11.negOne * g = g * SU11.negOne := by
  rw [SU11.negOne_mul, SU11.mul_negOne]

private lemma gammaPSU_free_action {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (htf : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g)
    {g : PSU11} (hg : g ∈ gammaPSU p hmod) {z : Disk} (hfix : Disk.act g z = z) : g = 1 := by
  by_contra hne
  obtain ⟨u, hu, rfl⟩ := hg
  set t : SU11 := Disk.transTo z
  set v : SU11 := t⁻¹ * u * t
  have hv_fix0 : Disk.actSU v Disk.zero = Disk.zero := by
    rw [show v = t⁻¹ * u * t from rfl, Disk.actSU_mul, Disk.actSU_mul, Disk.actSU_transTo_zero]
    have hu_fix : Disk.actSU u z = z := hfix
    rw [hu_fix, ← Disk.actSU_transTo_zero z, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
  have hv_β0 : v.β = 0 := by
    have h0 := congrArg Subtype.val hv_fix0
    simp only [Disk.actSU, Disk.zero, mul_zero, zero_add, div_eq_zero_iff] at h0
    exact h0.resolve_right (by simp [SU11.alpha_ne_zero v])
  have hv_pow_β0 : ∀ n : ℕ, (v ^ n).β = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      simp [SU11.mul_β, ih, hv_β0]
  have hv_pow_α1 : ∀ n : ℕ, Complex.normSq (v ^ n).α = 1 := by
    intro n
    have := (v ^ n).det_eq
    rw [hv_pow_β0 n, Complex.normSq_zero, sub_zero] at this
    exact this
  -- For every n, u^n = t * v^n * t⁻¹, so Complex.normSq (u^n).α is uniformly bounded!
  set M : ℝ := 4 * Complex.normSq t.α ^ 2
  have hun_bd : ∀ n : ℕ, Complex.normSq (u ^ n).α ≤ M := by
    intro n
    have hun_eq : u ^ n = t * (v ^ n) * t⁻¹ := by
      have hu_eq : u = t * v * t⁻¹ := by simp only [v]; group
      rw [hu_eq, conj_pow]
    rw [hun_eq]
    have hα : (t * v ^ n * t⁻¹).α = t.α * (v ^ n).α * star t.α - t.β * star (v ^ n).α * star t.β := by
      simp [SU11.mul_α, SU11.mul_β, hv_pow_β0 n]; ring
    rw [hα]
    have hsub : ∀ x y : ℂ, Complex.normSq (x - y) ≤ 2 * (Complex.normSq x + Complex.normSq y) := by
      intro x y
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]
    have h1 := hsub (t.α * (v ^ n).α * star t.α) (t.β * star (v ^ n).α * star t.β)
    simp only [map_mul, Complex.star_def, Complex.normSq_conj, hv_pow_α1 n, mul_one] at h1
    have hβ_le : Complex.normSq t.β ≤ Complex.normSq t.α := by linarith [t.det_eq]
    have hnn : 0 ≤ Complex.normSq t.β := Complex.normSq_nonneg _
    have hMdef : M = 4 * Complex.normSq t.α ^ 2 := rfl
    simp only [Complex.star_def]
    nlinarith
  have hfin : Set.Finite (Set.range (fun n : ℕ => u ^ n)) := by
    refine (gammaSU_discrete hp hmod M).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨(gammaSU p hmod).pow_mem hu n, hun_bd n⟩
  have hnotinj : ¬ Function.Injective (fun n : ℕ => u ^ n) := by
    intro hinj
    exact Set.infinite_range_of_injective hinj hfin
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨m, n, heq, hmn⟩ := hnotinj
  have hpow1 : ∃ k : ℕ, 0 < k ∧ u ^ k = 1 := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine ⟨n - m, by omega, ?_⟩
      have : u ^ m * u ^ (n - m) = u ^ m * 1 := by rw [← pow_add, Nat.add_sub_of_le hlt.le, heq, mul_one]
      exact mul_left_cancel this
    · refine ⟨m - n, by omega, ?_⟩
      have : u ^ n * u ^ (m - n) = u ^ n * 1 := by rw [← pow_add, Nat.add_sub_of_le hgt.le, ← heq, mul_one]
      exact mul_left_cancel this
  obtain ⟨k, hk, huk⟩ := hpow1
  have hfinord : IsOfFinOrder (QuotientGroup.mk u : PSU11) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨k, hk, ?_⟩
    rw [← QuotientGroup.mk_pow, huk]
    rfl
  exact htf _ ⟨u, hu, rfl⟩ hne hfinord

private lemma su11_involution_re_zero {M : SU11} (hsq : M * M ∈ SU11.signSubgroup)
    (hnot : M ∉ SU11.signSubgroup) : M.α.re = 0 := by
  rcases hsq with h1 | hneg
  · exfalso
    have hβ0 : 2 * (M.α.re : ℂ) * M.β = 0 := by
      have h := congrArg SU11.β h1
      simp only [SU11.mul_β, SU11.one_β] at h
      have hsum : M.α + star M.α = (2 * M.α.re : ℂ) := by
        apply Complex.ext <;> simp [Complex.star_def] <;> ring
      linear_combination h - M.β * hsum
    rcases mul_eq_zero.mp hβ0 with h2re | hβ
    · have hre0 : M.α.re = 0 := by
        have : (M.α.re : ℂ) = 0 := (mul_eq_zero.mp h2re).resolve_left (by norm_num)
        exact_mod_cast this
      have hα1 := congrArg (fun g => g.α.re) h1
      simp only [SU11.mul_α, SU11.one_α, Complex.add_re, Complex.mul_re, Complex.one_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, hre0] at hα1
      have hdet := M.det_eq
      simp only [Complex.normSq_apply, hre0] at hdet
      linarith
    · have hαsq : M.α * M.α = 1 := by
        have h := congrArg SU11.α h1
        simpa [SU11.mul_α, hβ] using h
      have hpm : M.α = 1 ∨ M.α = -1 := mul_self_eq_one_iff.mp hαsq
      rcases hpm with hα1 | hαn1
      · exact hnot (Or.inl (by apply SU11.ext <;> simp [hα1, hβ]))
      · exact hnot (Or.inr (by apply SU11.ext <;> simp [SU11.negOne, hαn1, hβ]))
  · have hαn1 := congrArg (fun g => g.α.re) hneg
    simp only [SU11.mul_α, SU11.negOne, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.one_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hαn1
    have hdet := M.det_eq
    simp only [Complex.normSq_apply] at hdet
    nlinarith

private lemma su11_re_zero_exists_unique_fix (M : SU11) (hre : M.α.re = 0) :
    ∃! z : Disk, Disk.actSU M z = z := by
  -- Existence: M.α = I * a with a^2 = 1 + |β|^2 ≥ 1
  set a : ℝ := M.α.im
  have hα_eq : M.α = Complex.I * (a : ℂ) := by
    apply Complex.ext <;> simp [a, hre]
  have ha2 : a ^ 2 - Complex.normSq M.β = 1 := by
    have := M.det_eq
    rw [Complex.normSq_apply, hre] at this
    nlinarith
  set sgn : ℝ := if 0 ≤ a then 1 else -1
  have hsgn2 : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hasgn_pos : 1 ≤ |a| := by
    have : 1 ≤ |a| ^ 2 := by rw [sq_abs]; linarith [Complex.normSq_nonneg M.β]
    nlinarith [abs_nonneg a]
  have hden_ne : a + sgn ≠ 0 := by
    simp only [sgn]; split_ifs with h
    · linarith
    · linarith
  have hden_sq : (a + sgn) ^ 2 > Complex.normSq M.β := by
    have : a * sgn = |a| := by
      simp only [sgn]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    nlinarith
  let z0 : Disk := ⟨Complex.I * M.β / ((a + sgn : ℝ) : ℂ), by
    rw [map_div₀, map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    have hpos : 0 < (a + sgn) * (a + sgn) := mul_self_pos.mpr hden_ne
    rw [div_lt_one hpos]
    nlinarith⟩
  have hz0_fix : Disk.actSU M z0 = z0 := by
    ext
    have hd1 : star M.β * z0.1 + star M.α ≠ 0 := Disk.denom_ne_zero M z0
    simp only [Disk.actSU, z0, hα_eq] at hd1 ⊢
    have hd2 : ((a + sgn : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    have hβnorm : star M.β * M.β = (Complex.normSq M.β : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hβeq : (Complex.normSq M.β : ℂ) = ((a : ℂ) ^ 2 - 1) := by
      have : Complex.normSq M.β = a ^ 2 - 1 := by linarith
      rw [this]; push_cast; ring
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn2
    rw [div_eq_div_iff hd1 hd2]
    have hLHS : (Complex.I * ↑a * (Complex.I * M.β / ↑(a + sgn)) + M.β) * ↑(a + sgn) =
        (sgn : ℂ) * M.β := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd2]
      push_cast
      linear_combination (a : ℂ) * M.β * Complex.I_sq
    have hRHS : Complex.I * M.β * (star M.β * (Complex.I * M.β / ↑(a + sgn)) + star (Complex.I * ↑a)) *
        ↑(a + sgn) = (sgn : ℂ) * M.β * ↑(a + sgn) := by
      have h1 : Complex.I * M.β * (star M.β * (Complex.I * M.β / ↑(a + sgn)) + star (Complex.I * ↑a)) *
          ↑(a + sgn) =
          Complex.I * M.β * (star M.β * (Complex.I * M.β) + star (Complex.I * ↑a) * ↑(a + sgn)) := by
        rw [mul_assoc (Complex.I * M.β), add_mul, mul_assoc (star M.β), div_mul_cancel₀ _ hd2]
      rw [h1]
      simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      have hstar : (starRingEnd ℂ) M.β * M.β = (a : ℂ) ^ 2 - 1 := by
        simpa [Complex.star_def] using hβnorm.trans hβeq
      push_cast
      linear_combination (Complex.I ^ 2 * M.β) * hstar + (-M.β) * hsgnC +
        (M.β * ((a : ℂ) ^ 2 - 1) - M.β * (a : ℂ) * ((a : ℂ) + (sgn : ℂ))) * Complex.I_sq
    rw [hLHS]
    exact (mul_right_cancel₀ hd2 hRHS).symm
  refine ⟨z0, hz0_fix, ?_⟩
  intro z hz
  -- Conjugate M by transTo z0 so fixed point z0 becomes 0!
  set t := Disk.transTo z0
  set N := t⁻¹ * M * t
  have hN0 : Disk.actSU N Disk.zero = Disk.zero := by
    rw [show N = t⁻¹ * M * t from rfl, Disk.actSU_mul, Disk.actSU_mul, Disk.actSU_transTo_zero,
      hz0_fix, ← Disk.actSU_transTo_zero z0, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
  have hNβ : N.β = 0 := by
    have h0 := congrArg Subtype.val hN0
    simp only [Disk.actSU, Disk.zero, mul_zero, zero_add, div_eq_zero_iff] at h0
    exact h0.resolve_right (by simp [SU11.alpha_ne_zero N])
  have hMsq : M * M = SU11.negOne := by
    apply SU11.ext
    · simp only [SU11.mul_α, SU11.negOne, hα_eq]
      have hβnorm : M.β * star M.β = (Complex.normSq M.β : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hβnorm]
      have : (Complex.normSq M.β : ℂ) = (a : ℂ) ^ 2 - 1 := by
        have : Complex.normSq M.β = a ^ 2 - 1 := by linarith
        rw [this]; push_cast; ring
      rw [this]; ring_nf; simp
    · simp only [SU11.mul_β, SU11.negOne, hα_eq, star_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]; ring
  have hNsq : N * N = SU11.negOne := by
    calc N * N = t⁻¹ * (M * M) * t := by simp [N]; group
      _ = t⁻¹ * SU11.negOne * t := by rw [hMsq]
      _ = SU11.negOne := by
          rw [SU11.mul_negOne, ← SU11.negOne_mul, mul_assoc, inv_mul_cancel, mul_one]
  have hNαsq : N.α * N.α = -1 := by
    have h := congrArg SU11.α hNsq
    simpa [SU11.mul_α, SU11.negOne, hNβ] using h
  have hNα_pm : N.α = Complex.I ∨ N.α = -Complex.I := by
    have : (N.α - Complex.I) * (N.α + Complex.I) = 0 := by
      linear_combination hNαsq - Complex.I_sq
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hN_neg : ∀ w : Disk, Disk.actSU N w = Disk.neg w := by
    intro w; ext
    rcases hNα_pm with hαI | hαnI
    · simp only [Disk.actSU, Disk.neg, hNβ, hαI, star_zero, zero_mul, zero_add, add_zero,
        Complex.star_def, Complex.conj_I]
      rw [div_neg, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    · simp only [Disk.actSU, Disk.neg, hNβ, hαnI, star_zero, zero_mul, zero_add, add_zero,
        star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_mul]
      rw [neg_div, mul_div_cancel_left₀ _ Complex.I_ne_zero]
  set w := Disk.actSU t⁻¹ z
  have hw_fix : Disk.actSU N w = w := by
    rw [show N = t⁻¹ * M * t from rfl, show w = Disk.actSU t⁻¹ z from rfl,
      ← Disk.actSU_mul, mul_assoc, mul_inv_cancel, mul_one, Disk.actSU_mul, hz]
  rw [hN_neg w] at hw_fix
  have hw0 : w = Disk.zero := by
    ext
    have h := congrArg Subtype.val hw_fix
    simp only [Disk.neg, Disk.zero] at h ⊢
    linear_combination -h / 2
  calc z = Disk.actSU t w := by
        rw [show w = Disk.actSU t⁻¹ z from rfl, ← Disk.actSU_mul, mul_inv_cancel, Disk.actSU_one]
    _ = Disk.actSU t Disk.zero := by rw [hw0]
    _ = z0 := Disk.actSU_transTo_zero z0

private lemma neg_pell_exists {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13) :
    ∃ r s : ℤ, r ^ 2 - (p : ℤ) * s ^ 2 = -1 := by
  -- Use Pell.Solution₁ + descent (same short proof as in R1.H2.R1)
  have hp_pos : 0 < p := hp.pos
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have hp_nsqZ : ¬ IsSquare (p : ℤ) := by
    rintro ⟨k, hk⟩
    have hk' : p = k.natAbs * k.natAbs := by
      have h1 : (p : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
        rw [← sq, Int.natAbs_sq, sq]; exact hk
      exact_mod_cast h1
    have hpk : p ∣ k.natAbs := hp.dvd_mul.mp ⟨1, by omega⟩ |>.elim id id
    obtain ⟨m, hm⟩ := hpk
    rw [hm] at hk'
    have hm0 : m ≠ 0 := by intro h; subst h; simp at hk'; omega
    have h2 : p * m * m = 1 := Nat.eq_of_mul_eq_mul_left hp_pos (by linarith)
    have h3 : 2 ≤ p := hp.two_le
    have h4 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hpm : 2 ≤ p * m := by nlinarith
    nlinarith
  obtain ⟨sol, _, hy0⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hp_posZ hp_nsqZ
  have hex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = 1 := by
    refine ⟨sol.y.natAbs, Int.natAbs_pos.mpr (by omega), sol.x.natAbs, ?_⟩
    rw [Int.natAbs_sq sol.x, Int.natAbs_sq sol.y]; exact sol.prop
  classical
  let y := Nat.find hex
  obtain ⟨hy_pos, x, hxy⟩ := Nat.find_spec hex
  have hy_min : ∀ y' < y, ¬ (0 < y' ∧ ∃ x' : ℕ, (x' : ℤ) ^ 2 - (p : ℤ) * (y' : ℤ) ^ 2 = 1) :=
    fun y' hlt => Nat.find_min hex hlt
  have hx_nat : x ^ 2 = p * y ^ 2 + 1 := by zify; linarith
  have hx_odd : x % 2 = 1 := by
    by_contra hev
    have h1 : x ^ 2 % 4 = 0 := by
      have : x = 2 * (x / 2) := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2) % 4 = 0 ∨ (p * y ^ 2) % 4 = 1 := by
      rcases Nat.even_or_odd y with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [hm]; ring_nf; omega
      · right
        have hp4 : p % 4 = 1 := by omega
        have hsq : (2 * m + 1) ^ 2 % 4 = 1 := by ring_nf; omega
        rw [hm, Nat.mul_mod, hp4, hsq]
    omega
  have hy_even : y % 2 = 0 := by
    by_contra hodd
    have h1 : x ^ 2 % 2 = 1 := by
      have : x = 2 * (x / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2 + 1) % 2 = 0 := by
      have hp2 : p % 2 = 1 := by omega
      have hy2 : y ^ 2 % 2 = 1 := by
        have : y = 2 * (y / 2) + 1 := by omega
        rw [this]; ring_nf; omega
      rw [Nat.add_mod, Nat.mul_mod, hp2, hy2]
    omega
  set k := (x - 1) / 2
  set m := y / 2
  have hkm : k * (k + 1) = p * m ^ 2 := by
    have hx_eq : x = 2 * k + 1 := by omega
    have hy_eq : y = 2 * m := by omega
    rw [hx_eq, hy_eq] at hx_nat
    have h4 : 4 * (k * (k + 1)) + 1 = 4 * (p * m ^ 2) + 1 := by
      have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      have h2 : p * (2 * m) ^ 2 + 1 = 4 * (p * m ^ 2) + 1 := by ring
      linarith
    omega
  have isSq : ∀ u v t : ℕ, Nat.Coprime u v → u * v = t ^ 2 → IsSquare u := by
    intro u v t hcop h
    by_cases hu : u = 0
    · subst hu; exact ⟨0, rfl⟩
    set g := Nat.gcd u t
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t (Nat.pos_of_ne_zero hu)
    obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u t
    obtain ⟨t', ht'⟩ := Nat.gcd_dvd_right u t
    have hcop_ut : Nat.Coprime u' t' := by
      have h1 := Nat.coprime_div_gcd_div_gcd hg_pos
      have hu_div : u / g = u' := by rw [hu', Nat.mul_div_cancel_left _ hg_pos]
      have ht_div : t / g = t' := by rw [ht', Nat.mul_div_cancel_left _ hg_pos]
      rwa [hu_div, ht_div] at h1
    have hmul : u' * v = g * (t' * t') := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (u' * v) = (g * u') * v := by ring
        _ = u * v := by rw [← hu']
        _ = t ^ 2 := h
        _ = (g * t') * (g * t') := by rw [sq, ht']
        _ = g * (g * (t' * t')) := by ring
    have hdvd1 : u' ∣ g := (hcop_ut.mul_right hcop_ut).dvd_of_dvd_mul_right ⟨v, hmul.symm⟩
    have hcop_gv : Nat.Coprime g v := (Nat.coprime_mul_iff_left.mp (hu' ▸ hcop)).1
    have hdvd2 : g ∣ u' := hcop_gv.dvd_of_dvd_mul_right ⟨t' * t', hmul⟩
    exact ⟨g, by rw [hu', Nat.dvd_antisymm hdvd1 hdvd2]⟩
  have hcop : Nat.Coprime k (k + 1) := by simp
  rcases hp.dvd_mul.mp ⟨m ^ 2, hkm⟩ with ⟨a, ha⟩ | ⟨a, ha⟩
  · exfalso
    have hprod : a * (k + 1) = m ^ 2 :=
      Nat.eq_of_mul_eq_mul_left hp_pos (by rw [← hkm, ha]; ring)
    have hcop_a : Nat.Coprime a (k + 1) := by
      have : Nat.Coprime (p * a) (k + 1) := by rwa [← ha]
      exact (Nat.coprime_mul_iff_left.mp this).2
    obtain ⟨s, hs⟩ := isSq a (k + 1) m hcop_a hprod
    obtain ⟨r, hr⟩ := isSq (k + 1) a m hcop_a.symm (by rw [mul_comm, hprod])
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp at ha; have : k = 0 := ha; have : 0 < m := by omega
        nlinarith [hp.pos]
      · exact h
    have hs_pos : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; simp at hs; omega)
    have hs_le : s ≤ m := by
      have : s * s ≤ m * m := by
        calc s * s = a := hs.symm
          _ ≤ a * (k + 1) := Nat.le_mul_of_pos_right a (by omega)
          _ = m * m := by rw [← sq, hprod]
      nlinarith
    refine hy_min s (by omega) ⟨hs_pos, r, ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) + 1 := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k + 1)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith
  · have hprod : k * a = m ^ 2 :=
      Nat.eq_of_mul_eq_mul_left hp_pos (by rw [← hkm, ha]; ring)
    have hcop_a : Nat.Coprime k a := by
      have : Nat.Coprime k (p * a) := by rwa [← ha]
      exact (Nat.coprime_mul_iff_right.mp this).2
    obtain ⟨r, hr⟩ := isSq k a m hcop_a hprod
    obtain ⟨s, hs⟩ := isSq a k m hcop_a.symm (by rw [mul_comm, hprod])
    refine ⟨(r : ℤ), (s : ℤ), ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) + 1 = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith

private lemma qToSU_inj {p : ℕ} (hp : p.Prime) (q a : QAlg p)
    (hα : qAlpha q = qAlpha a) (hβ : qBeta p q = qBeta p a) : q = a := by
  have hre := congrArg Complex.re hα
  have him := congrArg Complex.im hα
  have hbre := congrArg Complex.re hβ
  have hbim := congrArg Complex.im hβ
  simp only [qAlpha, qBeta, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im] at hre him hbre hbim
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  have h1 : (q.re : ℝ) = (a.re : ℝ) := by linarith
  have h2 : (q.imJ : ℝ) = (a.imJ : ℝ) := mul_left_cancel₀ hs2 (by linarith)
  have h3 : (q.imI : ℝ) = (a.imI : ℝ) := mul_left_cancel₀ hsp (by linarith)
  have h4 : (q.imK : ℝ) = (a.imK : ℝ) := mul_left_cancel₀ (mul_ne_zero hsp hs2) (by linarith)
  ext
  · exact_mod_cast h1
  · exact_mod_cast h3
  · exact_mod_cast h2
  · exact_mod_cast h4

private lemma w2SU_mul_qToSU {p : ℕ} (q : QAlg p) (hq : qNorm p q = 1) :
    (w2SU * qToSU p q hq).α = qAlpha (qJ p * q) / (Real.sqrt 2 : ℂ) ∧
    (w2SU * qToSU p q hq).β = qBeta p (qJ p * q) / (Real.sqrt 2 : ℂ) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · rw [qAlpha_mul]
    simp only [w2SU, qToSU, SU11.mul_α, qAlpha, qBeta, qJ]
    push_cast; field_simp [hs2]; ring
  · rw [qBeta_mul]
    simp only [w2SU, qToSU, SU11.mul_β, qAlpha, qBeta, qJ]
    push_cast; field_simp [hs2]; ring

private lemma qToSU_inv_eq_conj {p : ℕ} (q : QAlg p) (hq : qNorm p q = 1) :
    (qToSU p q hq)⁻¹ = qToSU p (qConj q) (by simpa [qNorm, qConj] using hq) := by
  apply SU11.ext
  · simp only [SU11.inv_α, qToSU, qAlpha, qConj, star_add, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, map_ratCast]
    push_cast; ring
  · simp only [SU11.inv_β, qToSU, qBeta, qConj]
    push_cast; ring

private lemma su11_mul_div_sqrt2 {p : ℕ} (a b : QAlg p) (ha : qNorm p a = 1) (M : SU11)
    (hMα : M.α = qAlpha b / (Real.sqrt 2 : ℂ)) (hMβ : M.β = qBeta p b / (Real.sqrt 2 : ℂ)) :
    (qToSU p a ha * M).α = qAlpha (a * b) / (Real.sqrt 2 : ℂ) ∧
    (qToSU p a ha * M).β = qBeta p (a * b) / (Real.sqrt 2 : ℂ) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · rw [SU11.mul_α, hMα, hMβ, qAlpha_mul]
    simp only [qToSU, star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hs2]
  · rw [SU11.mul_β, hMα, hMβ, qBeta_mul]
    simp only [qToSU, star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hs2]

private lemma su11_div_sqrt2_mul {p : ℕ} (b a : QAlg p) (ha : qNorm p a = 1) (M : SU11)
    (hMα : M.α = qAlpha b / (Real.sqrt 2 : ℂ)) (hMβ : M.β = qBeta p b / (Real.sqrt 2 : ℂ)) :
    (M * qToSU p a ha).α = qAlpha (b * a) / (Real.sqrt 2 : ℂ) ∧
    (M * qToSU p a ha).β = qBeta p (b * a) / (Real.sqrt 2 : ℂ) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · rw [SU11.mul_α, hMα, hMβ, qAlpha_mul]
    simp only [qToSU]
    field_simp [hs2]
  · rw [SU11.mul_β, hMα, hMβ, qBeta_mul]
    simp only [qToSU]
    field_simp [hs2]

private lemma gammaPSU_w2_not_orbit_zero_alg {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (r s : ℤ) (hrs : r ^ 2 - (p : ℤ) * s ^ 2 = -1)
    (c0 c1 c2 c3 : ℤ) (hγn : qNorm p (qOfInt p c0 c1 c2 c3) = 1)
    (u0 x1 : QAlg p) (hu0_eq : u0 = qOfInt p (r - s) (2 * s) 0 0)
    (hx1_eq : x1 = -(u0 * qJ p * qConj u0))
    (hq_eq : x1 = qConj (qOfInt p c0 c1 c2 c3) * qJ p * qOfInt p c0 c1 c2 c3 ∨
      x1 = -(qConj (qOfInt p c0 c1 c2 c3) * qJ p * qOfInt p c0 c1 c2 c3)) : False := by
  have hu0_val : u0 = ⟨(r : ℚ), (s : ℚ), 0, 0⟩ := by
    rw [hu0_eq]; ext <;> simp [qOfInt] <;> ring
  have hu0_norm : qNorm p u0 = -1 := by
    rw [hu0_val]; simp only [qNorm]
    have : (r : ℚ) ^ 2 - (p : ℚ) * (s : ℚ) ^ 2 = -1 := by exact_mod_cast hrs
    linarith
  obtain ⟨γ, hγ_def⟩ : ∃ γ : QAlg p, γ = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
  rw [← hγ_def] at hγn hq_eq
  obtain ⟨w, hw_def⟩ : ∃ w : QAlg p, w = γ * u0 := ⟨_, rfl⟩
  have hw_norm : qNorm p w = -1 := by rw [hw_def, qNorm_mul, hγn, hu0_norm]; ring
  have hwO : ∃ d0 d1 d2 d3 : ℤ, w = qOfInt p d0 d1 d2 d3 := by
    rw [hw_def, hγ_def, hu0_eq]
    exact qOfInt_mul hmod c0 c1 c2 c3 (r - s) (2 * s) 0 0
  have hγ_inv : γ * qConj γ = 1 := by rw [q_mul_qConj, hγn]; ext <;> simp
  have hu0_inv : qConj u0 * u0 = -1 := by rw [qConj_mul_q, hu0_norm]; ext <;> simp
  have hw_comm : w * qJ p = qJ p * w ∨ w * qJ p = -(qJ p * w) := by
    have hLHS : γ * x1 * u0 = w * qJ p := by
      rw [hx1_eq]
      calc γ * -(u0 * qJ p * qConj u0) * u0
          = -(γ * u0 * qJ p * (qConj u0 * u0)) := by simp [mul_assoc]
        _ = -(w * qJ p * (-1 : QAlg p)) := by rw [← hw_def, hu0_inv]
        _ = w * qJ p := by simp [mul_assoc]
    rcases hq_eq with h | h
    · left
      rw [← hLHS, h]
      calc γ * (qConj γ * qJ p * γ) * u0 = (γ * qConj γ) * qJ p * (γ * u0) := by simp [mul_assoc]
        _ = qJ p * w := by rw [hγ_inv, one_mul, ← hw_def]
    · right
      rw [← hLHS, h]
      calc γ * -(qConj γ * qJ p * γ) * u0 = -((γ * qConj γ) * qJ p * (γ * u0)) := by simp [mul_assoc]
        _ = -(qJ p * w) := by rw [hγ_inv, one_mul, ← hw_def]
  rcases hw_comm with hcomm | hanti
  · obtain ⟨hwI, hwK⟩ := (commute_qJ_iff hp w).mp hcomm
    have hnn : 0 ≤ qNorm p w := by
      simp only [qNorm, hwI, hwK, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, sub_zero]
      positivity
    linarith
  · have hw_re : w.re = 0 := by
      have hJ := congrArg QuaternionAlgebra.imJ hanti
      simp only [qJ, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_neg] at hJ
      linarith
    have hw_imJ : w.imJ = 0 := by
      have hre := congrArg QuaternionAlgebra.re hanti
      simp only [qJ, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_neg] at hre
      linarith
    obtain ⟨d0, d1, d2, d3, hwd⟩ := hwO
    rw [hwd] at hw_re hw_imJ hw_norm
    simp only [qOfInt] at hw_re hw_imJ
    have hd1 : d1 = -2 * d0 := by exact_mod_cast (by linarith : (d1 : ℚ) = -2 * (d0 : ℚ))
    have hd3 : d3 = -2 * d2 := by exact_mod_cast (by linarith : (d3 : ℚ) = -2 * (d2 : ℚ))
    have hp_eq : (p : ℤ) * (d0 ^ 2 + 2 * d2 ^ 2) = 1 := by
      have hQ : (p : ℚ) * ((d0 : ℚ) ^ 2 + 2 * (d2 : ℚ) ^ 2) = 1 := by
        simp only [qNorm, qOfInt, hd1, hd3] at hw_norm
        push_cast at hw_norm; linarith
      exact_mod_cast hQ
    have hdvd1 : (p : ℤ) ∣ 1 := ⟨d0 ^ 2 + 2 * d2 ^ 2, hp_eq.symm⟩
    have hle : p ≤ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd1
      simpa using Nat.le_of_dvd (by norm_num) this
    have := hp.two_le; omega

private lemma gammaPSU_w2_not_orbit_zero {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (htf : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g)
    (r s : ℤ) (hrs : r ^ 2 - (p : ℤ) * s ^ 2 = -1)
    (u0 x1 q1 : QAlg p) (hu0_eq : u0 = qOfInt p (r - s) (2 * s) 0 0)
    (hx1_eq : x1 = -(u0 * qJ p * qConj u0))
    (hq1_norm : qNorm p q1 = 1) (hq1_mul : qJ p * q1 = x1)
    (g1SU : SU11) (hg1_eq : g1SU = qToSU p q1 hq1_norm) (hg1SU : g1SU ∈ gammaSU p hmod)
    (z1 : Disk) (hz1_fix : Disk.actSU (w2SU * g1SU) z1 = z1) :
    ∀ g ∈ gammaPSU p hmod, Disk.act g z1 ≠ Disk.zero := by
  rintro g ⟨γU, hγmem, rfl⟩ hact0
  rcases hγmem with ⟨c0, c1, c2, c3, hγn, hγU_def⟩
  have hγmem' : γU ∈ gammaSU p hmod := ⟨c0, c1, c2, c3, hγn, hγU_def⟩
  obtain ⟨M1, hM1_def⟩ : ∃ M1 : SU11, M1 = w2SU * g1SU := ⟨_, rfl⟩
  rw [← hM1_def] at hz1_fix
  obtain ⟨N, hN_def⟩ : ∃ N : SU11, N = γU⁻¹ * w2SU * γU := ⟨_, rfl⟩
  have hN_fix : Disk.actSU N z1 = z1 := by
    have hact0' : Disk.actSU γU z1 = Disk.zero := by
      rw [QuotientGroup.mk'_apply, Disk.act_mk] at hact0
      exact hact0
    have hz1_eq : z1 = Disk.actSU γU⁻¹ Disk.zero := by
      rw [← hact0', ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
    rw [hN_def, hz1_eq, ← Disk.actSU_mul]
    have hmul : γU⁻¹ * w2SU * γU * γU⁻¹ = γU⁻¹ * w2SU := by rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [hmul, Disk.actSU_mul, actSU_w2SU]
    simp [Disk.neg, Disk.zero]
  have hM1N_eq : M1 * N⁻¹ = SU11.conjW2SU (g1SU * γU⁻¹) * γU := by
    have hNinv : N⁻¹ = γU⁻¹ * w2SU⁻¹ * γU := by
      rw [hN_def]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hNinv, hM1_def]
    calc w2SU * g1SU * (γU⁻¹ * w2SU⁻¹ * γU)
        = (w2SU * (g1SU * γU⁻¹) * w2SU⁻¹) * γU := by simp only [mul_assoc]
      _ = SU11.conjW2SU (g1SU * γU⁻¹) * γU := by rw [w2SU_conj]
  have hM1N_mem : QuotientGroup.mk (M1 * N⁻¹) ∈ gammaPSU p hmod := by
    refine ⟨M1 * N⁻¹, ?_, QuotientGroup.mk'_apply SU11.signSubgroup (M1 * N⁻¹)⟩
    rw [hM1N_eq]
    exact (gammaSU p hmod).mul_mem
      (gammaSU_conjW2 hmod ((gammaSU p hmod).mul_mem hg1SU ((gammaSU p hmod).inv_mem hγmem')))
      hγmem'
  have hM1N_fix : Disk.actSU (M1 * N⁻¹) z1 = z1 := by
    rw [Disk.actSU_mul]
    have hNinv_fix : Disk.actSU N⁻¹ z1 = z1 := by
      calc Disk.actSU N⁻¹ z1 = Disk.actSU N⁻¹ (Disk.actSU N z1) := by rw [hN_fix]
        _ = z1 := by rw [← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]
    rw [hNinv_fix, hz1_fix]
  have hM1N_one : QuotientGroup.mk (M1 * N⁻¹) = 1 :=
    gammaPSU_free_action hp hmod htf hM1N_mem (by rw [Disk.act_mk]; exact hM1N_fix)
  rw [QuotientGroup.eq_one_iff] at hM1N_one
  have hM1_pm_N : M1 = N ∨ M1 = SU11.negOne * N := by
    rcases hM1N_one with h | h
    · left; exact eq_of_mul_inv_eq_one h
    · right
      calc M1 = (M1 * N⁻¹) * N := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = SU11.negOne * N := by rw [h]
  obtain ⟨γ, hγ_def⟩ : ∃ γ : QAlg p, γ = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
  have hγn' : qNorm p γ = 1 := hγ_def ▸ hγn
  have hγU_def' : γU = qToSU p γ hγn' := by
    rw [hγU_def]; apply SU11.ext <;> simp [qToSU, hγ_def]
  have hN_pair : N.α = qAlpha (qConj γ * qJ p * γ) / (Real.sqrt 2 : ℂ) ∧
      N.β = qBeta p (qConj γ * qJ p * γ) / (Real.sqrt 2 : ℂ) := by
    have h1 := w2SU_mul_qToSU γ hγn'
    have h2 := su11_mul_div_sqrt2 (qConj γ) (qJ p * γ) (by simpa [qNorm, qConj] using hγn')
      (w2SU * qToSU p γ hγn') h1.1 h1.2
    have hN_eq : N = qToSU p (qConj γ) (by simpa [qNorm, qConj] using hγn') * (w2SU * qToSU p γ hγn') := by
      rw [hN_def, hγU_def', qToSU_inv_eq_conj, mul_assoc]
    rw [hN_eq]; simpa [mul_assoc] using h2
  have hM1_pair : M1.α = qAlpha x1 / (Real.sqrt 2 : ℂ) ∧ M1.β = qBeta p x1 / (Real.sqrt 2 : ℂ) := by
    have h1 := w2SU_mul_qToSU q1 hq1_norm
    rw [hq1_mul] at h1
    rw [hM1_def, hg1_eq]; exact h1
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hq_eq : x1 = qConj γ * qJ p * γ ∨ x1 = -(qConj γ * qJ p * γ) := by
    rcases hM1_pm_N with h | h
    · left
      have hα := congrArg SU11.α h
      have hβ := congrArg SU11.β h
      rw [hM1_pair.1, hN_pair.1] at hα
      rw [hM1_pair.2, hN_pair.2] at hβ
      exact qToSU_inj hp _ _ ((div_left_inj' hs2).mp hα) ((div_left_inj' hs2).mp hβ)
    · right
      have hα := congrArg SU11.α h
      have hβ := congrArg SU11.β h
      rw [SU11.negOne_mul] at hα hβ
      simp only at hα hβ
      rw [hM1_pair.1, hN_pair.1] at hα
      rw [hM1_pair.2, hN_pair.2] at hβ
      have hα' : qAlpha x1 = qAlpha (-(qConj γ * qJ p * γ)) := by
        have : qAlpha x1 = -qAlpha (qConj γ * qJ p * γ) :=
          (div_left_inj' hs2).mp (by rw [neg_div]; exact hα)
        rw [this]; simp [qAlpha]; ring
      have hβ' : qBeta p x1 = qBeta p (-(qConj γ * qJ p * γ)) := by
        have : qBeta p x1 = -qBeta p (qConj γ * qJ p * γ) :=
          (div_left_inj' hs2).mp (by rw [neg_div]; exact hβ)
        rw [this]; simp [qBeta]; ring
      exact qToSU_inj hp _ _ hα' hβ'
  rw [hγ_def] at hq_eq
  exact gammaPSU_w2_not_orbit_zero_alg hp hmod r s hrs c0 c1 c2 c3 hγn u0 x1 hu0_eq hx1_eq hq_eq

private lemma gammaPSU_w2_case1 {p : ℕ} (hmod : p % 24 = 13)
    (q v x : QAlg p) (hqn : qNorm p q = 1) (hx : x = qJ p * q)
    (hvO : ∃ v0 v1 v2 v3 : ℤ, v = qOfInt p v0 v1 v2 v3) (hvn1 : qNorm p v = 1)
    (hv_conj : v * qJ p = x * v ∨ v * qJ p = -x * v)
    (M : SU11) (hM_def : M = w2SU * qToSU p q hqn) (hM_re : M.α.re = 0)
    (z : Disk) (hM_fix : Disk.actSU M z = z) :
    ∃ g ∈ gammaPSU p hmod, Disk.act g z = Disk.zero := by
  obtain ⟨v0, v1, v2, v3, hv_eq⟩ := hvO
  obtain ⟨vSU, hvSU_def⟩ : ∃ vSU : SU11, vSU = qToSU p v hvn1 := ⟨_, rfl⟩
  have hvSU_mem : vSU ∈ gammaSU p hmod :=
    ⟨v0, v1, v2, v3, hv_eq ▸ hvn1, by rw [hvSU_def]; apply SU11.ext <;> simp [qToSU, hv_eq]⟩
  have hv_inv : v * qConj v = 1 := by rw [q_mul_qConj, hvn1]; ext <;> simp
  have hM_pair : M.α = qAlpha x / (Real.sqrt 2 : ℂ) ∧ M.β = qBeta p x / (Real.sqrt 2 : ℂ) := by
    rw [hM_def, hx]; exact w2SU_mul_qToSU q hqn
  have hRHS_pair : (vSU * w2SU * vSU⁻¹).α = qAlpha (v * qJ p * qConj v) / (Real.sqrt 2 : ℂ) ∧
      (vSU * w2SU * vSU⁻¹).β = qBeta p (v * qJ p * qConj v) / (Real.sqrt 2 : ℂ) := by
    have h1 := w2SU_mul_qToSU (qConj v) (by simpa [qNorm, qConj] using hvn1)
    have h2 := su11_mul_div_sqrt2 v (qJ p * qConj v) hvn1 _ h1.1 h1.2
    have hrew : vSU * w2SU * vSU⁻¹ =
        qToSU p v hvn1 * (w2SU * qToSU p (qConj v) (by simpa [qNorm, qConj] using hvn1)) := by
      rw [hvSU_def, qToSU_inv_eq_conj, mul_assoc]
    rw [hrew]; simpa [mul_assoc] using h2
  have hM_eq_conj : M = vSU * w2SU * vSU⁻¹ ∨ M = SU11.negOne * (vSU * w2SU * vSU⁻¹) := by
    rcases hv_conj with hpos | hneg
    · left
      have hxq : v * qJ p * qConj v = x := by rw [hpos, mul_assoc, hv_inv, mul_one]
      apply SU11.ext <;> [rw [hM_pair.1, hRHS_pair.1, hxq]; rw [hM_pair.2, hRHS_pair.2, hxq]]
    · right
      have hxq : v * qJ p * qConj v = -x := by rw [hneg, mul_assoc, hv_inv, mul_one]
      rw [SU11.negOne_mul]
      apply SU11.ext
      · dsimp only; rw [hM_pair.1, hRHS_pair.1, hxq]; simp [qAlpha]; ring
      · dsimp only; rw [hM_pair.2, hRHS_pair.2, hxq]; simp [qBeta]; ring
  have hM_fix_v0 : Disk.actSU M (Disk.actSU vSU Disk.zero) = Disk.actSU vSU Disk.zero := by
    have hconj_fix : Disk.actSU (vSU * w2SU * vSU⁻¹) (Disk.actSU vSU Disk.zero) = Disk.actSU vSU Disk.zero := by
      rw [← Disk.actSU_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, Disk.actSU_mul, actSU_w2SU]
      simp [Disk.neg, Disk.zero]
    rcases hM_eq_conj with h | h
    · rw [h]; exact hconj_fix
    · rw [h, Disk.actSU_mul, hconj_fix, Disk.actSU_negOne]
  obtain ⟨_, _, hM_uniq⟩ := su11_re_zero_exists_unique_fix M hM_re
  have hz_eq : z = Disk.actSU vSU Disk.zero := (hM_uniq z hM_fix).trans (hM_uniq _ hM_fix_v0).symm
  refine ⟨QuotientGroup.mk vSU⁻¹, ⟨vSU⁻¹, (gammaSU p hmod).inv_mem hvSU_mem, rfl⟩, ?_⟩
  change Disk.actSU vSU⁻¹ z = Disk.zero
  rw [hz_eq, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]

private lemma gammaPSU_w2_case2 {p : ℕ} (hmod : p % 24 = 13)
    (r s : ℤ) (u0 x1 q1 q v x : QAlg p)
    (hu0_eq : u0 = qOfInt p (r - s) (2 * s) 0 0) (hu0_norm : qNorm p u0 = -1)
    (hx1_eq : x1 = -(u0 * qJ p * qConj u0))
    (hq1_norm : qNorm p q1 = 1) (hq1_mul : qJ p * q1 = x1)
    (hqn : qNorm p q = 1) (hx : x = qJ p * q)
    (hvO : ∃ v0 v1 v2 v3 : ℤ, v = qOfInt p v0 v1 v2 v3) (hvn_neg1 : qNorm p v = -1)
    (hv_conj : v * qJ p = x * v ∨ v * qJ p = -x * v)
    (M1 M : SU11) (hM1_def : M1 = w2SU * qToSU p q1 hq1_norm)
    (hM_def : M = w2SU * qToSU p q hqn) (hM_re : M.α.re = 0)
    (z1 z : Disk) (hz1_fix : Disk.actSU M1 z1 = z1) (hM_fix : Disk.actSU M z = z) :
    ∃ g ∈ gammaPSU p hmod, Disk.act g z = z1 := by
  obtain ⟨v0, v1, v2, v3, hv_eq⟩ := hvO
  obtain ⟨γ, hγ_def⟩ : ∃ γ : QAlg p, γ = -(v * qConj u0) := ⟨_, rfl⟩
  have hγ_norm : qNorm p γ = 1 := by
    have hneg : ∀ a : QAlg p, qNorm p (-a) = qNorm p a := fun a => by simp [qNorm]
    rw [hγ_def, hneg, qNorm_mul, hvn_neg1]
    have hc : qNorm p (qConj u0) = -1 := by simpa [qNorm, qConj] using hu0_norm
    rw [hc]; norm_num
  have hγO : ∃ d0 d1 d2 d3 : ℤ, γ = qOfInt p d0 d1 d2 d3 := by
    have hc : qConj u0 = qOfInt p (r + s) (-2 * s) 0 0 := by
      rw [hu0_eq, qConj_qOfInt]; congr 1 <;> ring
    obtain ⟨d0, d1, d2, d3, hd⟩ := qOfInt_mul hmod v0 v1 v2 v3 (r + s) (-2 * s) 0 0
    refine ⟨-d0, -d1, -d2, -d3, ?_⟩
    rw [hγ_def, hv_eq, hc, hd]
    ext <;> simp [qOfInt] <;> ring
  obtain ⟨γSU, hγSU_def⟩ : ∃ γSU : SU11, γSU = qToSU p γ hγ_norm := ⟨_, rfl⟩
  have hγSU_mem : γSU ∈ gammaSU p hmod := by
    obtain ⟨d0, d1, d2, d3, hd⟩ := hγO
    exact ⟨d0, d1, d2, d3, hd ▸ hγ_norm, by rw [hγSU_def]; apply SU11.ext <;> simp [qToSU, hd]⟩
  have hu0_inv : qConj u0 * u0 = -1 := by rw [qConj_mul_q, hu0_norm]; ext <;> simp
  have hγ_inv : γ * qConj γ = 1 := by rw [q_mul_qConj, hγ_norm]; ext <;> simp
  have hγ_conj_x1 : γ * x1 * qConj γ = x ∨ γ * x1 * qConj γ = -x := by
    have h1 : γ * x1 = -(v * qJ p * qConj u0) := by
      rw [hγ_def, hx1_eq]
      calc (-(v * qConj u0)) * (-(u0 * qJ p * qConj u0))
          = v * (qConj u0 * u0) * qJ p * qConj u0 := by simp [mul_assoc]
        _ = v * (-1 : QAlg p) * qJ p * qConj u0 := by rw [hu0_inv]
        _ = -(v * qJ p * qConj u0) := by simp [mul_assoc]
    rcases hv_conj with hpos | hneg
    · left
      calc γ * x1 * qConj γ = -(v * qJ p * qConj u0) * qConj γ := by rw [h1]
        _ = -(x * v * qConj u0) * qConj γ := by rw [hpos]
        _ = x * (-(v * qConj u0)) * qConj γ := by simp [mul_assoc]
        _ = x * (γ * qConj γ) := by rw [← hγ_def, mul_assoc]
        _ = x := by rw [hγ_inv, mul_one]
    · right
      calc γ * x1 * qConj γ = -(v * qJ p * qConj u0) * qConj γ := by rw [h1]
        _ = -(-x * v * qConj u0) * qConj γ := by rw [hneg]
        _ = -x * (-(v * qConj u0)) * qConj γ := by simp [mul_assoc]
        _ = -x * (γ * qConj γ) := by rw [← hγ_def, mul_assoc]
        _ = -x := by rw [hγ_inv, mul_one]
  have hM_pair : M.α = qAlpha x / (Real.sqrt 2 : ℂ) ∧ M.β = qBeta p x / (Real.sqrt 2 : ℂ) := by
    rw [hM_def, hx]; exact w2SU_mul_qToSU q hqn
  have hRHS_pair : (γSU * M1 * γSU⁻¹).α = qAlpha (γ * x1 * qConj γ) / (Real.sqrt 2 : ℂ) ∧
      (γSU * M1 * γSU⁻¹).β = qBeta p (γ * x1 * qConj γ) / (Real.sqrt 2 : ℂ) := by
    have hM1_pair : M1.α = qAlpha x1 / (Real.sqrt 2 : ℂ) ∧ M1.β = qBeta p x1 / (Real.sqrt 2 : ℂ) := by
      rw [hM1_def, ← hq1_mul]; exact w2SU_mul_qToSU q1 hq1_norm
    have h1 := su11_div_sqrt2_mul x1 (qConj γ) (by simpa [qNorm, qConj] using hγ_norm) M1 hM1_pair.1 hM1_pair.2
    have h2 := su11_mul_div_sqrt2 γ (x1 * qConj γ) hγ_norm _ h1.1 h1.2
    have hrew : γSU * M1 * γSU⁻¹ =
        qToSU p γ hγ_norm * (M1 * qToSU p (qConj γ) (by simpa [qNorm, qConj] using hγ_norm)) := by
      rw [hγSU_def, qToSU_inv_eq_conj, mul_assoc]
    rw [hrew]; simpa [mul_assoc] using h2
  have hM_eq_conj : M = γSU * M1 * γSU⁻¹ ∨ M = SU11.negOne * (γSU * M1 * γSU⁻¹) := by
    rcases hγ_conj_x1 with hpos | hneg
    · left; apply SU11.ext <;> [rw [hM_pair.1, hRHS_pair.1, hpos]; rw [hM_pair.2, hRHS_pair.2, hpos]]
    · right
      rw [SU11.negOne_mul]
      apply SU11.ext
      · dsimp only; rw [hM_pair.1, hRHS_pair.1, hneg]; simp [qAlpha]; ring
      · dsimp only; rw [hM_pair.2, hRHS_pair.2, hneg]; simp [qBeta]; ring
  have hM_fix_γz1 : Disk.actSU M (Disk.actSU γSU z1) = Disk.actSU γSU z1 := by
    have hconj_fix : Disk.actSU (γSU * M1 * γSU⁻¹) (Disk.actSU γSU z1) = Disk.actSU γSU z1 := by
      rw [← Disk.actSU_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, Disk.actSU_mul, hz1_fix]
    rcases hM_eq_conj with h | h
    · rw [h]; exact hconj_fix
    · rw [h, Disk.actSU_mul, hconj_fix, Disk.actSU_negOne]
  obtain ⟨_, _, hM_uniq⟩ := su11_re_zero_exists_unique_fix M hM_re
  have hz_eq : z = Disk.actSU γSU z1 := (hM_uniq z hM_fix).trans (hM_uniq _ hM_fix_γz1).symm
  refine ⟨QuotientGroup.mk γSU⁻¹, ⟨γSU⁻¹, (gammaSU p hmod).inv_mem hγSU_mem, rfl⟩, ?_⟩
  change Disk.actSU γSU⁻¹ z = z1
  rw [hz_eq, ← Disk.actSU_mul, inv_mul_cancel, Disk.actSU_one]

private theorem gammaPSU_w2_fixed_points {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (htf : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g) :
    ∃ z₁ : Disk,
      (∃ g ∈ gammaPSU p hmod, Disk.act g z₁ = Disk.neg z₁) ∧
      (∀ g ∈ gammaPSU p hmod, Disk.act g z₁ ≠ Disk.zero) ∧
      (∀ z : Disk, (∃ g ∈ gammaPSU p hmod, Disk.act g z = Disk.neg z) →
        (∃ g ∈ gammaPSU p hmod, Disk.act g z = Disk.zero) ∨
        (∃ g ∈ gammaPSU p hmod, Disk.act g z = z₁)) := by
  obtain ⟨r, s, hrs⟩ := neg_pell_exists hp hmod
  obtain ⟨u0, hu0_eq⟩ : ∃ u0 : QAlg p, u0 = qOfInt p (r - s) (2 * s) 0 0 := ⟨_, rfl⟩
  have hu0_val : u0 = ⟨(r : ℚ), (s : ℚ), 0, 0⟩ := by rw [hu0_eq]; ext <;> simp [qOfInt] <;> ring
  have hu0_norm : qNorm p u0 = -1 := by
    rw [hu0_val]; simp only [qNorm]
    have : (r : ℚ) ^ 2 - (p : ℚ) * (s : ℚ) ^ 2 = -1 := by exact_mod_cast hrs
    linarith
  obtain ⟨x1, hx1_eq⟩ : ∃ x1 : QAlg p, x1 = -(u0 * qJ p * qConj u0) := ⟨_, rfl⟩
  have hx1_norm : qNorm p x1 = 2 := by
    have hneg : ∀ q : QAlg p, qNorm p (-q) = qNorm p q := fun q => by simp [qNorm]
    rw [hx1_eq, hneg, qNorm_mul, qNorm_mul, hu0_norm]
    have hc : qNorm p (qConj u0) = -1 := by simpa [qNorm, qConj] using hu0_norm
    have hj : qNorm p (qJ p) = 2 := by simp [qNorm, qJ]
    rw [hc, hj]; norm_num
  obtain ⟨q1, hq1_def⟩ : ∃ q1 : QAlg p, q1 = -(qConj u0 * qConj u0) := ⟨_, rfl⟩
  have hq1_mul : qJ p * q1 = x1 := by rw [hq1_def, hx1_eq]; ext <;> simp [hu0_val, qJ, qConj] <;> ring
  have hq1_norm : qNorm p q1 = 1 := by
    have h1 : qNorm p (qJ p) * qNorm p q1 = qNorm p x1 := by rw [← qNorm_mul, hq1_mul]
    have hj : qNorm p (qJ p) = 2 := by simp [qNorm, qJ]
    rw [hj, hx1_norm] at h1; linarith
  have hq1O : ∃ c0 c1 c2 c3 : ℤ, q1 = qOfInt p c0 c1 c2 c3 := by
    have hc : qConj u0 = qOfInt p (r + s) (-2 * s) 0 0 := by
      rw [hu0_eq, qConj_qOfInt]; congr 1 <;> ring
    obtain ⟨b0, b1, b2, b3, hb⟩ := qOfInt_mul hmod (r + s) (-2 * s) 0 0 (r + s) (-2 * s) 0 0
    refine ⟨-b0, -b1, -b2, -b3, ?_⟩
    rw [hq1_def, hc, hb]; ext <;> simp [qOfInt] <;> ring
  obtain ⟨g1SU, hg1_eq⟩ : ∃ g1SU : SU11, g1SU = qToSU p q1 hq1_norm := ⟨_, rfl⟩
  have hg1SU : g1SU ∈ gammaSU p hmod := by
    obtain ⟨c0, c1, c2, c3, h⟩ := hq1O
    exact ⟨c0, c1, c2, c3, h ▸ hq1_norm, by rw [hg1_eq]; apply SU11.ext <;> simp [qToSU, h]⟩
  obtain ⟨M1, hM1_def⟩ : ∃ M1 : SU11, M1 = w2SU * g1SU := ⟨_, rfl⟩
  have hM1_re : M1.α.re = 0 := by
    have hq1_imJ : q1.imJ = 0 := by rw [hq1_def]; simp [hu0_val, qConj]
    rw [hM1_def, hg1_eq]; simp [w2SU, qToSU, qAlpha, hq1_imJ]
  obtain ⟨z1, hz1_fix, _⟩ := su11_re_zero_exists_unique_fix M1 hM1_re
  have hz1_w2 : Disk.act (QuotientGroup.mk g1SU) z1 = Disk.neg z1 := by
    have h1 : Disk.actSU w2SU (Disk.actSU g1SU z1) = z1 := by rw [← Disk.actSU_mul, ← hM1_def]; exact hz1_fix
    rw [actSU_w2SU] at h1
    change Disk.actSU g1SU z1 = Disk.neg z1
    calc Disk.actSU g1SU z1 = Disk.neg (Disk.neg (Disk.actSU g1SU z1)) := (Disk.neg_neg _).symm
      _ = Disk.neg z1 := by rw [h1]
  refine ⟨z1, ⟨QuotientGroup.mk g1SU, ⟨g1SU, hg1SU, QuotientGroup.mk'_apply SU11.signSubgroup g1SU⟩, hz1_w2⟩,
    gammaPSU_w2_not_orbit_zero hp hmod htf r s hrs u0 x1 q1 hu0_eq hx1_eq hq1_norm hq1_mul g1SU hg1_eq hg1SU z1 (hM1_def ▸ hz1_fix), ?_⟩
  rintro z ⟨g, ⟨u, hu_mem, rfl⟩, hz_neg⟩
  rcases hu_mem with ⟨c0, c1, c2, c3, hqn, hu_def⟩
  have hu_mem' : u ∈ gammaSU p hmod := ⟨c0, c1, c2, c3, hqn, hu_def⟩
  obtain ⟨q, hq_def⟩ : ∃ q : QAlg p, q = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
  have hqn' : qNorm p q = 1 := hq_def ▸ hqn
  have hu_def' : u = qToSU p q hqn' := by rw [hu_def]; apply SU11.ext <;> simp [qToSU, hq_def]
  obtain ⟨M, hM_def⟩ : ∃ M : SU11, M = w2SU * u := ⟨_, rfl⟩
  have hM_fix : Disk.actSU M z = z := by
    have hz_neg' : Disk.actSU u z = Disk.neg z := by
      rw [QuotientGroup.mk'_apply, Disk.act_mk] at hz_neg
      exact hz_neg
    rw [hM_def, Disk.actSU_mul, hz_neg', actSU_w2SU, Disk.neg_neg]
  have hM_not_sign : M ∉ SU11.signSubgroup := by
    intro hmem
    have hu_eq : u = w2SU⁻¹ * M := by rw [hM_def, ← mul_assoc, inv_mul_cancel, one_mul]
    have hu2 : u ^ 2 ∈ SU11.signSubgroup := by
      rw [sq, hu_eq, w2SU_inv]
      rcases hmem with h | h
      · rw [h, mul_one]
        have : SU11.negOne * w2SU * (SU11.negOne * w2SU) = SU11.negOne := by
          calc SU11.negOne * w2SU * (SU11.negOne * w2SU)
              = (SU11.negOne * SU11.negOne) * (w2SU * w2SU) := by
                rw [mul_assoc, ← mul_assoc w2SU SU11.negOne, ← negOne_comm, mul_assoc, mul_assoc]
            _ = SU11.negOne := by rw [SU11.negOne_sq, one_mul, w2SU_sq]
        rw [this]; exact Or.inr rfl
      · rw [h]
        have hstep : SU11.negOne * w2SU * SU11.negOne = w2SU := by
          rw [mul_assoc, ← negOne_comm, ← mul_assoc, SU11.negOne_sq, one_mul]
        rw [hstep, w2SU_sq]; exact Or.inr rfl
    have hu_ne1 : (QuotientGroup.mk u : PSU11) ≠ 1 := by
      intro h1
      rw [QuotientGroup.eq_one_iff] at h1
      have hw2_sign : w2SU ∈ SU11.signSubgroup := by
        have : w2SU = M * u⁻¹ := by rw [hM_def, mul_assoc, mul_inv_cancel, mul_one]
        rw [this]
        exact SU11.signSubgroup.mul_mem hmem (SU11.signSubgroup.inv_mem h1)
      rcases hw2_sign with h | h
      · have := congrArg (fun x : SU11 => x.α.im) h; simp [w2SU] at this
      · have := congrArg (fun x : SU11 => x.α.im) h; simp [w2SU, SU11.negOne] at this
    have hfinord : IsOfFinOrder (QuotientGroup.mk u : PSU11) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      exact ⟨2, by norm_num, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hu2⟩
    exact htf _ ⟨u, hu_mem', QuotientGroup.mk'_apply SU11.signSubgroup u⟩ hu_ne1 hfinord
  have hM_sq : M * M ∈ SU11.signSubgroup := by
    have hM2_eq : M * M = SU11.negOne * (SU11.conjW2SU u * u) := by
      calc M * M = (w2SU * u * w2SU⁻¹) * (w2SU * w2SU) * u := by
            rw [hM_def]; simp only [mul_assoc, inv_mul_cancel_left]
        _ = SU11.conjW2SU u * SU11.negOne * u := by rw [w2SU_conj, w2SU_sq]
        _ = SU11.negOne * (SU11.conjW2SU u * u) := by rw [← negOne_comm, mul_assoc]
    have hM2_fix : Disk.actSU (M * M) z = z := by rw [Disk.actSU_mul, hM_fix, hM_fix]
    have hmem : QuotientGroup.mk (M * M) ∈ gammaPSU p hmod := by
      refine ⟨SU11.conjW2SU u * u,
        (gammaSU p hmod).mul_mem (gammaSU_conjW2 hmod hu_mem') hu_mem', ?_⟩
      rw [QuotientGroup.mk'_apply, hM2_eq, QuotientGroup.eq]
      have hdiff : (SU11.conjW2SU u * u)⁻¹ * (SU11.negOne * (SU11.conjW2SU u * u)) = SU11.negOne := by
        rw [negOne_comm, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hdiff]; exact Or.inr rfl
    exact (QuotientGroup.eq_one_iff (M * M)).mp
      (gammaPSU_free_action hp hmod htf hmem (by rw [Disk.act_mk]; exact hM2_fix))
  have hM_re : M.α.re = 0 := su11_involution_re_zero hM_sq hM_not_sign
  have hM_eq_q : M = w2SU * qToSU p q hqn' := by rw [hM_def, hu_def']
  obtain ⟨x, hx_def⟩ : ∃ x : QAlg p, x = qJ p * q := ⟨_, rfl⟩
  have hxO : ∃ d0 d1 d2 d3 : ℤ, x = qOfInt p d0 d1 d2 d3 := by
    rw [hx_def, hq_def, qJ_mem_O p]; exact qOfInt_mul hmod 0 0 1 0 c0 c1 c2 c3
  have hx_re : x.re = 0 := by
    have hMre' : -(Real.sqrt 2) * (q.imJ : ℝ) = 0 := by
      rw [hM_eq_q] at hM_re; simpa [w2SU, qToSU, qAlpha] using hM_re
    have hqJ0 : (q.imJ : ℝ) = 0 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hqJ0Q : q.imJ = 0 := by exact_mod_cast hqJ0
    rw [hx_def]; simp [qJ, hqJ0Q]
  have hx_norm : qNorm p x = 2 := by
    rw [hx_def, qNorm_mul, hqn', mul_one]; simp [qNorm, qJ]
  obtain ⟨v, hvO, hvn, hv_conj⟩ := exists_unit_conj_qJ_of_sq_neg_two hp hmod x hxO hx_re hx_norm
  rcases hvn with hvn1 | hvn_neg1
  · exact Or.inl (gammaPSU_w2_case1 hmod q v x hqn' hx_def hvO hvn1 hv_conj M hM_eq_q hM_re z hM_fix)
  · exact Or.inr (gammaPSU_w2_case2 hmod r s u0 x1 q1 q v x hu0_eq hu0_norm hx1_eq hq1_norm hq1_mul
      hqn' hx_def hvO hvn_neg1 hv_conj M1 M (hM1_def.trans (by rw [hg1_eq])) hM_eq_q hM_re z1 z hz1_fix hM_fix)


/-! #### Isomorphisms `projectiveNormOne ℚ e O ≃* gammaPSU ≃* gammaPSL2C` and final assembly -/

private def suToMatRaw (g : SU11) : RealMatrix :=
  !![g.α.re + g.β.re, (g.α.im - g.β.im) / Real.sqrt 2;
     -Real.sqrt 2 * (g.α.im + g.β.im), g.α.re - g.β.re]

private lemma suToMatRaw_one : suToMatRaw 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suToMatRaw]

private lemma suToMatRaw_negOne : suToMatRaw SU11.negOne = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suToMatRaw, SU11.negOne]

private lemma suToMatRaw_mul (g h : SU11) :
    suToMatRaw (g * h) = suToMatRaw g * suToMatRaw h := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [suToMatRaw, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hs2]
    try (ring_nf; try (rw [hsq2]; ring))

private lemma suToMatRaw_det (g : SU11) : (suToMatRaw g).det = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdet : g.α.re * g.α.re + g.α.im * g.α.im - (g.β.re * g.β.re + g.β.im * g.β.im) = 1 := by
    simpa [Complex.normSq_apply] using g.det_eq
  rw [Matrix.det_fin_two]
  simp only [suToMatRaw, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hs2]
  linarith

private def suToMat : SU11 →* RealMatrixˣ where
  toFun g := ⟨suToMatRaw g, suToMatRaw g⁻¹,
    by rw [← suToMatRaw_mul, mul_inv_cancel, suToMatRaw_one],
    by rw [← suToMatRaw_mul, inv_mul_cancel, suToMatRaw_one]⟩
  map_one' := Units.ext suToMatRaw_one
  map_mul' g h := Units.ext (suToMatRaw_mul g h)

private lemma suToMat_mem_center_iff (g : SU11) :
    suToMat g ∈ Subgroup.center RealMatrixˣ ↔ g ∈ SU11.signSubgroup := by
  constructor
  · intro hcent
    let Smat : RealMatrix := !![0, 1; 1, 0]
    have hSsq : Smat * Smat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_two]
    let S : RealMatrixˣ := ⟨Smat, Smat, hSsq, hSsq⟩
    let Dmat : RealMatrix := !![1, 0; 0, -1]
    have hDsq : Dmat * Dmat = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dmat, Matrix.mul_apply, Fin.sum_univ_two]
    let D : RealMatrixˣ := ⟨Dmat, Dmat, hDsq, hDsq⟩
    have hS : (S * suToMat g : RealMatrixˣ) = suToMat g * S :=
      Subgroup.mem_center_iff.mp hcent S
    have hD : (D * suToMat g : RealMatrixˣ) = suToMat g * D :=
      Subgroup.mem_center_iff.mp hcent D
    have hD01 : ((D * suToMat g : RealMatrixˣ) : RealMatrix) 0 1 =
        ((suToMat g * D : RealMatrixˣ) : RealMatrix) 0 1 := by rw [hD]
    have hD10 : ((D * suToMat g : RealMatrixˣ) : RealMatrix) 1 0 =
        ((suToMat g * D : RealMatrixˣ) : RealMatrix) 1 0 := by rw [hD]
    have hS01 : ((S * suToMat g : RealMatrixˣ) : RealMatrix) 0 1 =
        ((suToMat g * S : RealMatrixˣ) : RealMatrix) 0 1 := by rw [hS]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, suToMat, suToMatRaw,
      D, Dmat, S, Smat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at hD01 hD10 hS01
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsub : g.α.im - g.β.im = 0 := by
      have : (g.α.im - g.β.im) / Real.sqrt 2 = 0 := by linarith
      exact (div_eq_zero_iff.mp this).resolve_right hs2
    have hadd : g.α.im + g.β.im = 0 := by
      have : Real.sqrt 2 * (g.α.im + g.β.im) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hs2
    have hαim : g.α.im = 0 := by linarith
    have hβim : g.β.im = 0 := by linarith
    have hβre : g.β.re = 0 := by linarith
    have hβ0 : g.β = 0 := Complex.ext hβre hβim
    have hαre2 : g.α.re ^ 2 = 1 := by
      have hd := g.det_eq
      rw [hβ0, Complex.normSq_zero, sub_zero, Complex.normSq_apply, hαim] at hd
      nlinarith
    rcases sq_eq_one_iff.mp hαre2 with hr | hr
    · left; apply SU11.ext
      · exact Complex.ext hr hαim
      · exact hβ0
    · right; apply SU11.ext
      · exact Complex.ext (by simp [SU11.negOne, hr]) (by simp [SU11.negOne, hαim])
      · exact hβ0
  · rintro (rfl | rfl)
    · rw [map_one]; exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro X
      apply Units.ext
      change (X : RealMatrix) * suToMatRaw SU11.negOne = suToMatRaw SU11.negOne * (X : RealMatrix)
      rw [suToMatRaw_negOne, mul_neg, neg_mul, mul_one, one_mul]

private def psuToPGL : PSU11 →* RealMatrixˣ ⧸ Subgroup.center RealMatrixˣ :=
  QuotientGroup.map SU11.signSubgroup (Subgroup.center RealMatrixˣ) suToMat
    (fun g hg => (suToMat_mem_center_iff g).mpr hg)

private lemma psuToPGL_injective : Function.Injective psuToPGL := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with | H g =>
  change QuotientGroup.mk (suToMat g) = 1 at hx
  rw [QuotientGroup.eq_one_iff] at hx ⊢
  exact (suToMat_mem_center_iff g).mp hx

private lemma suToMatRaw_qToSU {p : ℕ} (q : QAlg p) (hq : qNorm p q = 1) :
    suToMatRaw (qToSU p q hq) =
      !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
         -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p] := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [suToMatRaw, qToSU, qAlpha, qBeta]
    try field_simp [hs2]
    try (ring_nf; try (rw [hsq2]; ring))

private lemma mat_det_eq_qNorm {p : ℕ} (q : QAlg p) :
    (!![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
       -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]).det =
      (qNorm p q : ℝ) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, qNorm]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

private lemma negOne_mem_gammaSU {p : ℕ} (hmod : p % 24 = 13) :
    SU11.negOne ∈ gammaSU p hmod := by
  refine ⟨-1, 0, 0, 0, by simp [qNorm, qOfInt], ?_⟩
  apply SU11.ext <;> simp [qToSU, qAlpha, qBeta, qOfInt, SU11.negOne]

private def projectiveNormOne_equiv_gammaPSU {p : ℕ} (hmod : p % 24 = 13)
    (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
    (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)))
    (he : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      e ((1 : ℝ) ⊗ₜ[ℚ] q) =
        !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
           -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p])
    (hO : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
        q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) :
    projectiveNormOne ℚ e O ≃* gammaPSU p hmod := by
  let intoMatrices : O →+* RealMatrix :=
    e.toAlgHom.toRingHom.comp
      ((Algebra.TensorProduct.includeRight :
        QuaternionAt ℚ ((p : ℚ), -2) →ₐ[ℚ] ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)).toRingHom.comp
        O.val.toRingHom)
  have hmap : ∀ g ∈ gammaPSU p hmod, psuToPGL g ∈ projectiveNormOne ℚ e O := by
    rintro g ⟨u, ⟨c0, c1, c2, c3, hq, rfl⟩, rfl⟩
    obtain ⟨q, hq_def⟩ : ∃ q : QAlg p, q = qOfInt p c0 c1 c2 c3 := ⟨_, rfl⟩
    have hq' : qNorm p q = 1 := hq_def ▸ hq
    have hqO : q ∈ O := (hO q).mpr ⟨c0, c1, c2, c3, hq_def⟩
    have hqcO : qConj q ∈ O := (hO (qConj q)).mpr
      ⟨c0 + c1, -c1, -c2, -c3, by rw [hq_def]; exact qConj_qOfInt p c0 c1 c2 c3⟩
    have hq_mul : q * qConj q = 1 := by rw [q_mul_qConj, hq']; ext <;> simp
    have hqc_mul : qConj q * q = 1 := by rw [qConj_mul_q, hq']; ext <;> simp
    let uO : Oˣ := ⟨⟨q, hqO⟩, ⟨qConj q, hqcO⟩, Subtype.ext hq_mul, Subtype.ext hqc_mul⟩
    have hUeq : Units.map intoMatrices.toMonoidHom uO = suToMat (qToSU p q hq') := by
      apply Units.ext
      change e ((1 : ℝ) ⊗ₜ[ℚ] q) = suToMatRaw (qToSU p q hq')
      rw [he q, suToMatRaw_qToSU q hq']
    have hqSU_eq : qToSU p (qOfInt p c0 c1 c2 c3) hq = qToSU p q hq' := by
      apply SU11.ext <;> simp [qToSU, hq_def]
    refine ⟨suToMat (qToSU p q hq'), ⟨⟨uO, hUeq⟩, ?_⟩, ?_⟩
    · show suToMat (qToSU p q hq') ∈ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)).ker
      rw [MonoidHom.mem_ker]
      apply Units.ext
      exact suToMatRaw_det (qToSU p q hq')
    · change QuotientGroup.mk (suToMat (qToSU p q hq')) =
        QuotientGroup.mk (suToMat (qToSU p (qOfInt p c0 c1 c2 c3) hq))
      rw [hqSU_eq]
  let φ : gammaPSU p hmod →* projectiveNormOne ℚ e O :=
    { toFun := fun g => ⟨psuToPGL g.1, hmap g.1 g.2⟩
      map_one' := Subtype.ext (map_one psuToPGL)
      map_mul' := fun a b => Subtype.ext (map_mul psuToPGL a.1 b.1) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      exact Subtype.ext (psuToPGL_injective (congrArg Subtype.val hab))
    · rintro ⟨x, U, ⟨⟨uO, rfl⟩, hdet⟩, rfl⟩
      set q : QAlg p := (uO : O).val
      have hqO : q ∈ O := (uO : O).2
      obtain ⟨c0, c1, c2, c3, hqc⟩ := (hO q).mp hqO
      change q = qOfInt p c0 c1 c2 c3 at hqc
      have hdet1 : (e ((1 : ℝ) ⊗ₜ[ℚ] q)).det = 1 := by
        have h1 : (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ))
            (Units.map intoMatrices.toMonoidHom uO) = 1 := MonoidHom.mem_ker.mp hdet
        exact congrArg Units.val h1
      have hqnR : (qNorm p q : ℝ) = 1 := by
        rw [← mat_det_eq_qNorm q, ← he q]; exact hdet1
      have hqn : qNorm p q = 1 := by exact_mod_cast hqnR
      have hqn' : qNorm p (qOfInt p c0 c1 c2 c3) = 1 := hqc ▸ hqn
      let u : SU11 := qToSU p (qOfInt p c0 c1 c2 c3) hqn'
      refine ⟨⟨QuotientGroup.mk u, ⟨u, ⟨c0, c1, c2, c3, hqn', rfl⟩,
        QuotientGroup.mk'_apply SU11.signSubgroup u⟩⟩, ?_⟩
      apply Subtype.ext
      change QuotientGroup.mk (suToMat u) = QuotientGroup.mk (Units.map intoMatrices.toMonoidHom uO)
      congr 1
      apply Units.ext
      change suToMatRaw u = e ((1 : ℝ) ⊗ₜ[ℚ] q)
      rw [suToMatRaw_qToSU, ← hqc, he q]
  exact (MulEquiv.ofBijective φ hbij).symm

abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev PSL2C := SL2C ⧸ Subgroup.center SL2C

private def suToSL2C : SU11 →* SL2C where
  toFun g := ⟨!![g.α, g.β; star g.β, star g.α], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : g.α * star g.α = (Complex.normSq g.α : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have h2 : g.β * star g.β = (Complex.normSq g.β : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    rw [h1, h2, ← Complex.ofReal_sub, g.det_eq]; simp⟩
  map_one' := by
    apply Subtype.ext; ext i j
    change !![(1 : SU11).α, (1 : SU11).β; star (1 : SU11).β, star (1 : SU11).α] i j =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    apply Subtype.ext; ext i j
    change !![(g * h).α, (g * h).β; star (g * h).β, star (g * h).α] i j =
      (!![g.α, g.β; star g.β, star g.α] * !![h.α, h.β; star h.β, star h.α]) i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] private lemma suToSL2C_00 (g : SU11) : (suToSL2C g).1 0 0 = g.α := rfl
@[simp] private lemma suToSL2C_01 (g : SU11) : (suToSL2C g).1 0 1 = g.β := rfl
@[simp] private lemma suToSL2C_10 (g : SU11) : (suToSL2C g).1 1 0 = star g.β := rfl
@[simp] private lemma suToSL2C_11 (g : SU11) : (suToSL2C g).1 1 1 = star g.α := rfl

private lemma sl2c_mem_center_iff (C : SL2C) :
    C ∈ Subgroup.center SL2C ↔ C = 1 ∨ C = suToSL2C SU11.negOne := by
  constructor
  · intro hcent
    let E1 : SL2C := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩
    let E2 : SL2C := ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two]⟩
    have h1 : E1 * C = C * E1 := Subgroup.mem_center_iff.mp hcent E1
    have h2 : E2 * C = C * E2 := Subgroup.mem_center_iff.mp hcent E2
    have h100 : (E1.1 * C.1) 0 0 = (C.1 * E1.1) 0 0 := congrArg (fun M : SL2C => M.1 0 0) h1
    have h101 : (E1.1 * C.1) 0 1 = (C.1 * E1.1) 0 1 := congrArg (fun M : SL2C => M.1 0 1) h1
    have h200 : (E2.1 * C.1) 0 0 = (C.1 * E2.1) 0 0 := congrArg (fun M : SL2C => M.1 0 0) h2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E1, E2, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, zero_mul, mul_zero,
      add_zero] at h100 h101 h200
    have hc10 : C.1 1 0 = 0 := by
      have : C.1 0 0 + C.1 1 0 = C.1 0 0 + 0 := by simpa using h100
      exact add_left_cancel this
    have hc01 : C.1 0 1 = 0 := by
      have : C.1 0 0 + 0 = C.1 0 0 + C.1 0 1 := by simpa using h200
      exact (add_left_cancel this).symm
    have hc11 : C.1 1 1 = C.1 0 0 := by
      rw [hc01, zero_add, add_zero] at h101; exact h101
    have hdet : C.1 0 0 * C.1 0 0 = 1 := by
      have hd := C.2
      rw [Matrix.det_fin_two, hc10, hc01, hc11, mul_zero, sub_zero] at hd
      exact hd
    have hsq : C.1 0 0 ^ 2 = 1 := by rw [sq]; exact hdet
    rcases sq_eq_one_iff.mp hsq with h0 | h0
    · left; apply Subtype.ext; ext i j
      change C.1 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      fin_cases i <;> fin_cases j <;> simp [h0, hc01, hc10, hc11]
    · right; apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [suToSL2C_00, suToSL2C_01, suToSL2C_10, suToSL2C_11, SU11.negOne, h0, hc01, hc10, hc11]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro X
      apply Subtype.ext; ext i j
      change (X.1 * (suToSL2C SU11.negOne).1) i j = ((suToSL2C SU11.negOne).1 * X.1) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, suToSL2C_00, suToSL2C_01, suToSL2C_10, suToSL2C_11,
          SU11.negOne]

private lemma suToSL2C_mem_center_iff (g : SU11) :
    suToSL2C g ∈ Subgroup.center SL2C ↔ g ∈ SU11.signSubgroup := by
  rw [sl2c_mem_center_iff]
  constructor
  · rintro (h | h)
    · left
      have h00 : g.α = 1 := by simpa [suToSL2C_00] using congrArg (fun M : SL2C => M.1 0 0) h
      have h01 : g.β = 0 := by simpa [suToSL2C_01] using congrArg (fun M : SL2C => M.1 0 1) h
      exact SU11.ext h00 h01
    · right
      have h00 : g.α = -1 := by
        simpa [suToSL2C_00, SU11.negOne] using congrArg (fun M : SL2C => M.1 0 0) h
      have h01 : g.β = 0 := by
        simpa [suToSL2C_01, SU11.negOne] using congrArg (fun M : SL2C => M.1 0 1) h
      exact SU11.ext h00 h01
  · rintro (rfl | rfl)
    · left; exact map_one suToSL2C
    · right; rfl

private def psuToPSL2C : PSU11 →* PSL2C :=
  QuotientGroup.map SU11.signSubgroup (Subgroup.center SL2C) suToSL2C
    (fun g hg => (suToSL2C_mem_center_iff g).mpr hg)

private lemma psuToPSL2C_injective : Function.Injective psuToPSL2C := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with | H g =>
  change QuotientGroup.mk (suToSL2C g) = 1 at hx
  rw [QuotientGroup.eq_one_iff] at hx ⊢
  exact (suToSL2C_mem_center_iff g).mp hx

private def gammaPSL2C (p : ℕ) (hmod : p % 24 = 13) : Subgroup PSL2C :=
  (gammaPSU p hmod).map psuToPSL2C

private lemma mk_mem_gammaPSL2C_iff {p : ℕ} (hmod : p % 24 = 13) (u : SL2C) :
    QuotientGroup.mk u ∈ gammaPSL2C p hmod ↔ ∃ g ∈ gammaSU p hmod, u = suToSL2C g := by
  constructor
  · rintro ⟨x, ⟨g, hg, rfl⟩, hx⟩
    have hrel : (suToSL2C g)⁻¹ * u ∈ Subgroup.center SL2C := by
      apply QuotientGroup.eq.mp
      exact hx
    rcases (sl2c_mem_center_iff _).mp hrel with h1 | hneg
    · exact ⟨g, hg, (eq_of_inv_mul_eq_one h1).symm⟩
    · refine ⟨g * SU11.negOne, (gammaSU p hmod).mul_mem hg (negOne_mem_gammaSU hmod), ?_⟩
      rw [map_mul, ← hneg, ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨QuotientGroup.mk g, ⟨g, hg, QuotientGroup.mk'_apply SU11.signSubgroup g⟩, rfl⟩

private lemma sl2c_act_eq_actSU (g : SU11) (z : Disk) :
    ((suToSL2C g).1 0 0 * z.1 + (suToSL2C g).1 0 1) /
      ((suToSL2C g).1 1 0 * z.1 + (suToSL2C g).1 1 1) = (Disk.actSU g z).1 := rfl

end QuatArith

theorem h1_proof : OMA.R_mo_442186_c2_R1_H2_R1_H2_R2.H1 := by
  intro p hp hmod e O he hO hord htf
  let e1 : projectiveNormOne ℚ e O ≃* gammaPSU p hmod :=
    projectiveNormOne_equiv_gammaPSU hmod e O he hO
  let e2Hom : gammaPSU p hmod →* gammaPSL2C p hmod :=
    { toFun := fun g => ⟨psuToPSL2C g.1, ⟨g.1, g.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one psuToPSL2C)
      map_mul' := fun a b => Subtype.ext (map_mul psuToPSL2C a.1 b.1) }
  let e2 : gammaPSU p hmod ≃* gammaPSL2C p hmod :=
    MulEquiv.ofBijective e2Hom
      ⟨fun a b hab => Subtype.ext (psuToPSL2C_injective (congrArg Subtype.val hab)),
       fun ⟨_, g, hg, rfl⟩ => ⟨⟨g, hg⟩, rfl⟩⟩
  let eIso : projectiveNormOne ℚ e O ≃* gammaPSL2C p hmod := e1.trans e2
  have htfPSU : ∀ g ∈ gammaPSU p hmod, g ≠ 1 → ¬ IsOfFinOrder g := by
    intro g hg hgne hfin
    let x : projectiveNormOne ℚ e O := e1.symm ⟨g, hg⟩
    have hxne : x ≠ 1 := by
      intro hx1
      have hgx : (⟨g, hg⟩ : gammaPSU p hmod) = 1 := by
        calc (⟨g, hg⟩ : gammaPSU p hmod) = e1 x := (e1.apply_symm_apply _).symm
          _ = e1 1 := congrArg e1 hx1
          _ = 1 := map_one e1
      exact hgne (congrArg Subtype.val hgx)
    have hxfin : IsOfFinOrder x := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      obtain ⟨n, hn, hgn⟩ := hfin
      refine ⟨n, hn, ?_⟩
      have hsub : (⟨g, hg⟩ : gammaPSU p hmod) ^ n = 1 := Subtype.ext (by simpa using hgn)
      calc x ^ n = e1.symm ((⟨g, hg⟩ : gammaPSU p hmod) ^ n) := (map_pow e1.symm _ n).symm
        _ = e1.symm 1 := by rw [hsub]
        _ = 1 := map_one e1.symm
    exact htf x hxne hxfin
  have htfPSL : ∀ g ∈ gammaPSL2C p hmod, g ≠ 1 → ¬ IsOfFinOrder g := by
    intro g hg hgne hfin
    let x : projectiveNormOne ℚ e O := eIso.symm ⟨g, hg⟩
    have hxne : x ≠ 1 := by
      intro hx1
      have hgx : (⟨g, hg⟩ : gammaPSL2C p hmod) = 1 := by
        calc (⟨g, hg⟩ : gammaPSL2C p hmod) = eIso x := (eIso.apply_symm_apply _).symm
          _ = eIso 1 := congrArg eIso hx1
          _ = 1 := map_one eIso
      exact hgne (congrArg Subtype.val hgx)
    have hxfin : IsOfFinOrder x := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      obtain ⟨n, hn, hgn⟩ := hfin
      refine ⟨n, hn, ?_⟩
      have hsub : (⟨g, hg⟩ : gammaPSL2C p hmod) ^ n = 1 := Subtype.ext (by simpa using hgn)
      calc x ^ n = eIso.symm ((⟨g, hg⟩ : gammaPSL2C p hmod) ^ n) := (map_pow eIso.symm _ n).symm
        _ = eIso.symm 1 := by rw [hsub]
        _ = 1 := map_one eIso.symm
    exact htf x hxne hxfin
  refine ⟨gammaPSL2C p hmod, ⟨eIso⟩, ?_, ?_, htfPSL, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨g, _, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
    exact ⟨rfl, rfl⟩
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
    refine ⟨suToSL2C (SU11.conjW2SU g),
      (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨SU11.conjW2SU g, gammaSU_conjW2 hmod hg, rfl⟩,
      rfl, rfl, ?_, rfl⟩
    change star (-g.β) = -(star g.β)
    exact star_neg g.β
  · intro M
    have hsub : { u : SL2C | QuotientGroup.mk u ∈ gammaPSL2C p hmod ∧ Complex.normSq (u.1 0 0) ≤ M } ⊆
        suToSL2C '' { g : SU11 | g ∈ gammaSU p hmod ∧ Complex.normSq g.α ≤ M } := by
      rintro u ⟨hu, hle⟩
      obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
      exact ⟨g, ⟨hg, hle⟩, rfl⟩
    exact ((gammaSU_discrete hp hmod M).image suToSL2C).subset hsub
  · obtain ⟨R, hR, hz⟩ := gammaSU_cocompact hp hmod
    refine ⟨R, hR, fun z hzn => ?_⟩
    obtain ⟨g, hg, hle⟩ := hz ⟨z, hzn⟩
    refine ⟨suToSL2C g, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨g, hg, rfl⟩, hle⟩
  · obtain ⟨z₁, ⟨g₁, ⟨u₁, hu₁, rfl⟩, hz₁_neg⟩, hz₁_ne0, hall⟩ :=
      gammaPSU_w2_fixed_points hp hmod htfPSU
    refine ⟨z₁.1, z₁.2, ?_, ?_, ?_⟩
    · refine ⟨suToSL2C u₁, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨u₁, hu₁, rfl⟩,
        congrArg Subtype.val hz₁_neg⟩
    · rintro ⟨u, hu, h0⟩
      obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
      exact hz₁_ne0 (QuotientGroup.mk g) ⟨g, hg, QuotientGroup.mk'_apply SU11.signSubgroup g⟩
        (Subtype.ext h0)
    · rintro z hzn ⟨u, hu, hneg⟩
      obtain ⟨g, hg, rfl⟩ := (mk_mem_gammaPSL2C_iff hmod u).mp hu
      have hneg' : Disk.act (QuotientGroup.mk g) ⟨z, hzn⟩ = Disk.neg ⟨z, hzn⟩ :=
        Subtype.ext hneg
      rcases hall ⟨z, hzn⟩ ⟨QuotientGroup.mk g, ⟨g, hg, QuotientGroup.mk'_apply SU11.signSubgroup g⟩,
          hneg'⟩ with ⟨g0, ⟨u0, hu0, rfl⟩, h0⟩ | ⟨g0, ⟨u0, hu0, rfl⟩, h1⟩
      · left
        exact ⟨suToSL2C u0, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨u0, hu0, rfl⟩,
          congrArg Subtype.val h0⟩
      · right
        exact ⟨suToSL2C u0, (mk_mem_gammaPSL2C_iff hmod _).mpr ⟨u0, hu0, rfl⟩,
          congrArg Subtype.val h1⟩

end

end OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_442186_c2_R1_H2_R1_H2_R2.H1 :=
  OMA.P_mo_442186_c2_R1_H2_R1_H2_R2_H1.h1_proof
