import OMAStatements.S_mo_497847
import Mathlib

-- Problem: Homomorphisms between groups of diffeomorphisms
-- Upstream: formal-conjectures statements/mo-497847.lean:0 (declaration OMA.S_mo_497847.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section Part1
/-! Part 1: the flat gap function `dl`, its inverse, and the key change of coordinate. -/
namespace M497847
open Real Set
open scoped ContDiff

/-- flat gap function: `dl s = exp (1 - exp (1/s - 1))` for `s > 0`, `0` for `s ≤ 0`. -/
noncomputable def dl (s : ℝ) : ℝ := exp 1 * expNegInvGlue (exp 1 * expNegInvGlue s)

lemma eg_pos {s : ℝ} (h : 0 < s) : expNegInvGlue s = exp (-s⁻¹) := by
  simp [expNegInvGlue, not_le.2 h]

lemma dl_contDiff : ContDiff ℝ ∞ dl :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.mul expNegInvGlue.contDiff))

lemma dl_nonpos {s : ℝ} (h : s ≤ 0) : dl s = 0 := by
  simp [dl, expNegInvGlue.zero_of_nonpos h, expNegInvGlue.zero_of_nonpos le_rfl]

lemma eeg {s : ℝ} (h : 0 < s) : exp 1 * expNegInvGlue s = (exp (s⁻¹ - 1))⁻¹ := by
  rw [eg_pos h, ← exp_add, ← exp_neg]; congr 1; ring

lemma dl_eq {s : ℝ} (h : 0 < s) : dl s = exp (1 - exp (s⁻¹ - 1)) := by
  have h1 : 0 < exp 1 * expNegInvGlue s := mul_pos (exp_pos _) (expNegInvGlue.pos_of_pos h)
  rw [dl, eg_pos h1, eeg h, inv_inv, ← exp_add]; rfl

lemma dl_pos {s : ℝ} (h : 0 < s) : 0 < dl s := by rw [dl_eq h]; exact exp_pos _

lemma dl_nonneg (s : ℝ) : 0 ≤ dl s := by
  rcases le_or_gt s 0 with h | h
  · rw [dl_nonpos h]
  · exact (dl_pos h).le

lemma dl_one : dl 1 = 1 := by rw [dl_eq one_pos]; simp

lemma dl_strictMonoOn : StrictMonoOn dl (Ici 0) := by
  intro a ha b _ hab
  have hb : 0 < b := lt_of_le_of_lt ha hab
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ a from ha) with h | h
  · rw [← h, dl_nonpos le_rfl]; exact dl_pos hb
  · rw [dl_eq h, dl_eq hb]
    have := inv_strictAnti₀ h hab
    exact exp_lt_exp.2 (by linarith [exp_lt_exp.2 (show b⁻¹ - 1 < a⁻¹ - 1 by linarith)])

lemma dl_mono : Monotone dl := by
  intro a b hab
  rcases le_or_gt a 0 with h | h
  · rw [dl_nonpos h]; exact dl_nonneg b
  · exact dl_strictMonoOn.monotoneOn (mem_Ici.2 h.le) (mem_Ici.2 (h.le.trans hab)) hab

/-- derivative of `dl` at a positive point is positive -/
lemma dl_hasDerivAt {s : ℝ} (h : 0 < s) :
    HasDerivAt dl (dl s * (exp (s⁻¹ - 1) * (s ^ 2)⁻¹)) s := by
  have h1 : HasDerivAt (fun x : ℝ => exp (1 - exp (x⁻¹ - 1)))
      (exp (1 - exp (s⁻¹ - 1)) * (-(exp (s⁻¹ - 1) * (-(s ^ 2)⁻¹)))) s :=
    (((hasDerivAt_inv h.ne').sub_const 1).exp.const_sub 1).exp
  have h2 : dl =ᶠ[nhds s] fun x : ℝ => exp (1 - exp (x⁻¹ - 1)) := by
    filter_upwards [lt_mem_nhds h] with x hx using dl_eq hx
  exact (h1.congr_of_eventuallyEq h2).congr_deriv (by rw [dl_eq h]; ring)

/-- inverse of `dl` on `(0,1]`, extended by `0`. -/
noncomputable def ph (g : ℝ) : ℝ := if 0 < g then (1 + log (1 - log g))⁻¹ else 0

lemma ph_pos {g : ℝ} (h : 0 < g) (h1 : g ≤ 1) : 0 < ph g := by
  have := log_nonneg (show 1 ≤ 1 - log g by linarith [log_nonpos h.le h1])
  rw [ph, if_pos h]; positivity

lemma dl_ph {g : ℝ} (h : 0 ≤ g) (h1 : g ≤ 1) : dl (ph g) = g := by
  rcases eq_or_lt_of_le h with h0 | h0
  · rw [← h0]; simp [ph, dl_nonpos]
  · rw [dl_eq (ph_pos h0 h1), ph, if_pos h0, inv_inv, add_sub_cancel_left,
      exp_log (by linarith [log_nonpos h0.le h1]), sub_sub_cancel, exp_log h0]

lemma ph_dl {s : ℝ} (h : 0 ≤ s) : ph (dl s) = s := by
  rcases eq_or_lt_of_le h with h0 | h0
  · rw [← h0]; simp [ph, dl_nonpos]
  · rw [ph, if_pos (dl_pos h0), dl_eq h0, log_exp, sub_sub_cancel, log_exp, add_sub_cancel, inv_inv]

lemma ph_contDiffAt {g : ℝ} (h : 0 < g) (h1 : g ≤ 1) : ContDiffAt ℝ ∞ ph g := by
  have h2 : 1 ≤ 1 - log g := by linarith [log_nonpos h.le h1]
  have h3 := log_nonneg h2
  have : ContDiffAt ℝ ∞ (fun g : ℝ => (1 + log (1 - log g))⁻¹) g :=
    (contDiffAt_const.add ((contDiffAt_const.sub (contDiffAt_log.2 h.ne')).log (by linarith))).inv
      (by positivity)
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with x hx
  rw [ph, if_pos hx]

/-- the collar coordinate after multiplying the gap by `G`; equal to `s` for `s ≤ 0`. -/
noncomputable def kg (s G : ℝ) : ℝ := s / (1 + s * log (1 - exp 1 * expNegInvGlue s * log G))

lemma kg_nonpos {s : ℝ} (h : s ≤ 0) (G : ℝ) : kg s G = s := by
  simp [kg, expNegInvGlue.zero_of_nonpos h]

lemma kg_aux {s G : ℝ} (h : 0 < s) (hG : 0 < G) (h1 : dl s * G ≤ 1) :
    0 < 1 - exp 1 * expNegInvGlue s * log G ∧
    0 < 1 + s * log (1 - exp 1 * expNegInvGlue s * log G) ∧ dl (kg s G) = dl s * G := by
  have hE := eeg h
  have hl : log (dl s * G) = 1 - exp (s⁻¹ - 1) + log G := by
    rw [log_mul (dl_pos h).ne' hG.ne', dl_eq h, log_exp]
  have hl0 : log (dl s * G) ≤ 0 := log_nonpos (mul_pos (dl_pos h) hG).le h1
  have hX : 1 - exp 1 * expNegInvGlue s * log G
      = (exp (s⁻¹ - 1))⁻¹ * (1 - log (dl s * G)) := by
    rw [hE, hl]; field_simp; ring
  have hX0 : 0 < 1 - exp 1 * expNegInvGlue s * log G := by
    rw [hX]; exact mul_pos (inv_pos.2 (exp_pos _)) (by linarith)
  have hlog : log (1 - exp 1 * expNegInvGlue s * log G)
      = -(s⁻¹ - 1) + log (1 - log (dl s * G)) := by
    rw [hX, log_mul (inv_pos.2 (exp_pos _)).ne' (by linarith), log_inv, log_exp]
  have hD : 1 + s * log (1 - exp 1 * expNegInvGlue s * log G)
      = s * (1 + log (1 - log (dl s * G))) := by
    rw [hlog]; field_simp; ring
  have hn := log_nonneg (show 1 ≤ 1 - log (dl s * G) by linarith)
  have hD0 : 0 < 1 + s * log (1 - exp 1 * expNegInvGlue s * log G) := by
    rw [hD]; positivity
  refine ⟨hX0, hD0, ?_⟩
  have : kg s G = ph (dl s * G) := by
    rw [kg, hD, ph, if_pos (mul_pos (dl_pos h) hG)]; field_simp
  rw [this, dl_ph (mul_pos (dl_pos h) hG).le h1]

lemma kg_contDiffAt {s G : ℝ} (hG : 0 < G) (h1 : dl s * G ≤ 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => kg q.1 q.2) (s, G) := by
  have hpos : 0 < 1 - exp 1 * expNegInvGlue s * log G ∧
      0 < 1 + s * log (1 - exp 1 * expNegInvGlue s * log G) := by
    rcases le_or_gt s 0 with h | h
    · simp [expNegInvGlue.zero_of_nonpos h]
    · exact ⟨(kg_aux h hG h1).1, (kg_aux h hG h1).2.1⟩
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1) (s, G) := contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => log q.2) (s, G) := contDiffAt_snd.log hG.ne'
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => expNegInvGlue q.1) (s, G) :=
    expNegInvGlue.contDiff.contDiffAt.comp (s, G) hs
  exact hs.div (contDiffAt_const.add (hs.mul
    ((contDiffAt_const.sub ((contDiffAt_const.mul he).mul hg)).log hpos.1.ne'))) hpos.2.ne'

end M497847
end Part1

section Part2
/-! Part 2: algebra of `T ↦ |T - v_i|` (Heron identity, Ptolemy), and the map `Θ(A,T) = (A²T, A³(1+T³))`. -/
namespace M497847
open Real Set
open scoped ContDiff

/-- Heron: with `x,y,z = |T - v_i|²`, `v_i` the cube roots of unity. -/
lemma heron_poly (a b r : ℝ) (hr : r ^ 2 = 3) :
    let x := (a - 1) ^ 2 + b ^ 2
    let y := (a + 1 / 2) ^ 2 + (b + r / 2) ^ 2
    let z := (a + 1 / 2) ^ 2 + (b - r / 2) ^ 2
    2 * (x * y + y * z + z * x) - (x ^ 2 + y ^ 2 + z ^ 2) = 3 * (1 - (a ^ 2 + b ^ 2)) ^ 2 := by
  intro x y z
  simp only [x, y, z]
  ring_nf
  rw [hr]
  ring

lemma heron_sides (s0 s1 s2 : ℝ) :
    (s1 + s2 - s0) * (s2 + s0 - s1) * (s0 + s1 - s2) * (s0 + s1 + s2)
      = 2 * (s0 ^ 2 * s1 ^ 2 + s1 ^ 2 * s2 ^ 2 + s2 ^ 2 * s0 ^ 2)
        - ((s0 ^ 2) ^ 2 + (s1 ^ 2) ^ 2 + (s2 ^ 2) ^ 2) := by ring

/-- a nonnegative Heron product forces every triangle inequality -/
lemma tri_of_heron {s0 s1 s2 : ℝ} (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h : 0 ≤ (s1 + s2 - s0) * (s2 + s0 - s1) * (s0 + s1 - s2) * (s0 + s1 + s2)) :
    0 ≤ s1 + s2 - s0 := by
  by_contra hn
  push Not at hn
  have a1 : 0 < s2 + s0 - s1 := by linarith
  have a2 : 0 < s0 + s1 - s2 := by linarith
  have a3 : 0 < s0 + s1 + s2 := by linarith
  have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn a1) a2) a3
  linarith

/-- `Θ(A,T) = (A² T, A³ (1 + T³))` -/
def Th (q : ℂ × ℂ) : ℂ × ℂ := (q.1 ^ 2 * q.2, q.1 ^ 3 * (1 + q.2 ^ 3))

lemma Th_inv (A : ℂ) {T : ℂ} (hT : T ≠ 0) : Th (A * T, T⁻¹) = Th (A, T) := by
  simp only [Th, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp; ring

lemma Th_rot (A T : ℂ) {w : ℂ} (hw : w ^ 3 = 1) : Th (w * A, w * T) = Th (A, T) := by
  simp only [Th, Prod.mk.injEq]
  constructor
  · linear_combination (A ^ 2 * T) * hw
  · linear_combination (A ^ 3 * (1 + T ^ 3) * 1 + A ^ 3 * T ^ 3 * w ^ 3) * hw

/-- every nonzero point is a value of `Θ` with `A ≠ 0`, `|T| ≤ 1`. -/
lemma Th_surj {P Q : ℂ} (h : (P, Q) ≠ 0) : ∃ A T : ℂ, A ≠ 0 ∧ ‖T‖ ≤ 1 ∧ Th (A, T) = (P, Q) := by
  -- roots of `r² - Q r + P³`
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (Q ^ 2 - 4 * P ^ 3) (n := 2) (by norm_num)
  obtain ⟨r1, r2, hs, hp, hle⟩ : ∃ r1 r2 : ℂ, r1 + r2 = Q ∧ r1 * r2 = P ^ 3 ∧ ‖r2‖ ≤ ‖r1‖ := by
    rcases le_total ‖(Q - d) / 2‖ ‖(Q + d) / 2‖ with hl | hl
    · exact ⟨(Q + d) / 2, (Q - d) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hd, hl⟩
    · exact ⟨(Q - d) / 2, (Q + d) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hd, hl⟩
  have h1 : r1 ≠ 0 := by
    rintro rfl
    have h2 : r2 = 0 := by simpa using hle
    apply h
    have : P ^ 3 = 0 := by rw [← hp]; simp
    simp [Prod.ext_iff, ← hs, h2, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this]
  obtain ⟨A, hA⟩ := IsAlgClosed.exists_pow_nat_eq r1 (n := 3) (by norm_num)
  have hA0 : A ≠ 0 := by rintro rfl; exact h1 (by rw [← hA]; simp)
  have hT3 : (P / A ^ 2) ^ 3 = r2 / r1 := by
    rw [div_pow, ← hp, ← hA]; field_simp
  refine ⟨A, P / A ^ 2, hA0, ?_, ?_⟩
  · have : ‖P / A ^ 2‖ ^ 3 ≤ 1 := by
      rw [← norm_pow, hT3, norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _)
    by_contra hn
    push Not at hn
    exact absurd this (not_le.2 (one_lt_pow₀ hn (by norm_num)))
  · simp only [Th, hT3, Prod.mk.injEq]
    refine ⟨by field_simp, ?_⟩
    rw [hA, ← hs]; field_simp

/-- equal values with `|T|,|T'| < 1`, `A ≠ 0` differ by a cube root of unity;
on `|T| = 1` there is also the swap `(A,T) ↦ (A T, T⁻¹)`. -/
lemma Th_inj {A T A' T' : ℂ} (hA : A ≠ 0) (hA' : A' ≠ 0) (hT : ‖T‖ ≤ 1) (hT' : ‖T'‖ ≤ 1)
    (h : Th (A, T) = Th (A', T')) :
    ∃ w : ℂ, w ^ 3 = 1 ∧ ((A' = w * A ∧ T' = w * T) ∨
      (‖T‖ = 1 ∧ A' = w * (A * T) ∧ T' = w * T⁻¹)) := by
  simp only [Th, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have key : (A' ^ 3 - A ^ 3) * (A' ^ 3 - (A * T) ^ 3) = 0 := by
    have h3 : (A ^ 2 * T) ^ 3 = (A' ^ 2 * T') ^ 3 := by rw [h1]
    linear_combination A' ^ 3 * h2 * (-1) + h3
  rcases mul_eq_zero.1 key with hk | hk
  · refine ⟨A' / A, ?_, Or.inl ⟨by field_simp, ?_⟩⟩
    · rw [div_pow, sub_eq_zero.1 hk, div_self (pow_ne_zero 3 hA)]
    · have h3 := sub_eq_zero.1 hk
      field_simp
      have : A' ^ 2 * (T' * A) = A' ^ 2 * (A' * T) := by
        linear_combination (-A) * h1 - T * h3
      exact mul_left_cancel₀ (pow_ne_zero 2 hA') this
  · have h3 := sub_eq_zero.1 hk
    have hT0 : T ≠ 0 := by
      rintro rfl; simp at h3; exact hA' h3
    have hAT : A * T ≠ 0 := mul_ne_zero hA hT0
    -- `T'³ = T⁻³`
    have h4 : T' = A' / (A * T) * T⁻¹ := by
      field_simp
      have : A' ^ 2 * (T' * A * T ^ 2) = A' ^ 2 * A' := by
        linear_combination (-(A * T ^ 2)) * h1 - h3
      exact mul_left_cancel₀ (pow_ne_zero 2 hA') this
    have hw : (A' / (A * T)) ^ 3 = 1 := by
      rw [div_pow, h3, div_self (pow_ne_zero 3 hAT)]
    have hwn : ‖A' / (A * T)‖ = 1 := by
      have : ‖A' / (A * T)‖ ^ 3 = 1 := by rw [← norm_pow, hw, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
    refine ⟨A' / (A * T), hw, Or.inr ⟨le_antisymm hT ?_, by field_simp, h4⟩⟩
    rw [h4, norm_mul, hwn, one_mul, norm_inv] at hT'
    exact (inv_le_one₀ (norm_pos_iff.2 hT0)).1 hT'

/-- `Θ` has an invertible derivative off `T³ = 1` -/
lemma Th_hasStrictFDerivAt {A T : ℂ} (hA : A ≠ 0) (hT : T ^ 3 ≠ 1) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasStrictFDerivAt Th (L : ℂ × ℂ →L[ℂ] ℂ × ℂ) (A, T) := by
  have hf : HasStrictFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (A, T) :=
    hasStrictFDerivAt_fst
  have hs : HasStrictFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) (A, T) :=
    hasStrictFDerivAt_snd
  have hd := ((hf.pow 2).mul hs).prodMk ((hf.pow 3).mul ((hs.pow 3).const_add 1))
  set L0 := _root_.id (α := (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) _ with hL0
  have hd' : HasStrictFDerivAt Th L0 (A, T) := hd
  have hinj : Function.Injective L0 := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    simp only [hL0, _root_.id, Prod.ext_iff, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_zero, Prod.snd_zero, nsmul_eq_mul] at huv
    obtain ⟨e1, e2⟩ := huv
    norm_num at e1 e2
    have hv : (3 * A ^ 4 * (T ^ 3 - 1)) * v = 0 := by
      linear_combination (2 * A * T) * e2 - (3 * A ^ 2 * (1 + T ^ 3)) * e1
    have hv0 : v = 0 := by
      rcases mul_eq_zero.1 hv with h | h
      · exact absurd h (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hA)) (sub_ne_zero.2 hT))
      · exact h
    subst hv0
    simp only [mul_zero, zero_add, add_zero, mul_eq_zero] at e1 e2
    have hu : u = 0 := by
      by_contra hu
      have hT0 : T = 0 := by
        have : A * T * u = 0 := by
          rcases e1 with h | h <;> simp_all
        rcases mul_eq_zero.1 this with h | h
        · exact (mul_eq_zero.1 h).resolve_left hA
        · exact absurd h hu
      subst hT0
      simp [hA, hu] at e2
    simp [hu]
  let e := LinearEquiv.ofInjectiveEndo (L0 : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) hinj
  have he : (e.toContinuousLinearEquiv : ℂ × ℂ →L[ℂ] ℂ × ℂ) = L0 :=
    ContinuousLinearMap.ext fun x => rfl
  exact ⟨e.toContinuousLinearEquiv, by rw [he]; exact hd'⟩

end M497847
end Part2

section Part3
/-! Part 3: one-dimensional implicit roots, and the scale `lam` with `Σ dl (lam * l_i) = 1`. -/
namespace M497847
open Real Set
open scoped ContDiff

/-- Smoothness of an implicitly defined real function: `G (p, x p) = c`, the root is unique in an
open set of parameters and values, and `∂ₓ G ≠ 0`. -/
lemma implicit_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : E × ℝ → ℝ} {x : E → ℝ} {p0 : E} {c d : ℝ}
    (hG : ContDiffAt ℝ ∞ G (p0, x p0))
    (hd : HasDerivAt (fun y => G (p0, y)) d (x p0)) (hd0 : d ≠ 0) (h0 : G (p0, x p0) = c)
    (huniq : ∀ᶠ q in nhds (p0, x p0), G q = c → x q.1 = q.2) :
    ContDiffAt ℝ ∞ x p0 := by
  set H : E × ℝ → E × ℝ := fun q => (q.1, G q) with hH
  have hHs : ContDiffAt ℝ ∞ H (p0, x p0) := contDiffAt_fst.prodMk hG
  have hGd : HasFDerivAt G (fderiv ℝ G (p0, x p0)) (p0, x p0) :=
    (hG.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ G (p0, x p0) with hL
  have hLd : L (0, 1) = d := by
    have h1 : HasDerivAt (fun y : ℝ => (p0, y)) ((0 : E), (1 : ℝ)) (x p0) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hGd.comp_hasDerivAt (x p0) h1).unique hd
  have hLs : ∀ (u : E) (v : ℝ), L (u, v) = L (u, 0) + v * d := by
    intro u v
    have : ((u, v) : E × ℝ) = (u, 0) + v • ((0 : E), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, hLd, smul_eq_mul]
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E ℝ).prod L)
    ((ContinuousLinearMap.fst ℝ E ℝ).prod
      (d⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
        L.comp ((ContinuousLinearMap.fst ℝ E ℝ).prod 0))))
    (by
      rintro ⟨u, v⟩
      simp [hLs u v]
      field_simp)
    (by
      rintro ⟨u, v⟩
      simp [hLs u (d⁻¹ * (v - L (u, 0)))]
      field_simp
      ring)
  have hHd : HasFDerivAt H (e : E × ℝ →L[ℝ] E × ℝ) (p0, x p0) := by
    have : (e : E × ℝ →L[ℝ] E × ℝ) = (ContinuousLinearMap.fst ℝ E ℝ).prod L :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [this]; exact hasFDerivAt_fst.prodMk hGd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let loc := hHs.localInverse hHd hn
  have hloc : ContDiffAt ℝ ∞ loc (H (p0, x p0)) := hHs.to_localInverse hHd hn
  have hHp : H (p0, x p0) = (p0, c) := by simp [hH, h0]
  rw [hHp] at hloc
  have hstr := hHs.hasStrictFDerivAt' hHd hn
  have hr : ∀ᶠ q in nhds (H (p0, x p0)), H (loc q) = q := hstr.eventually_right_inverse
  have hl0 : loc (p0, c) = (p0, x p0) := by
    have := hstr.localInverse_apply_image
    rw [hHp] at this; exact this
  rw [hHp] at hr
  have hι : ContDiffAt ℝ ∞ (fun p : E => (p, c)) p0 := contDiffAt_id.prodMk contDiffAt_const
  have hcomp : ContDiffAt ℝ ∞ (fun p : E => (loc (p, c)).2) p0 :=
    contDiffAt_snd.comp p0 (hloc.comp p0 hι)
  refine hcomp.congr_of_eventuallyEq ?_
  have hcont : Filter.Tendsto (fun p : E => loc (p, c)) (nhds p0) (nhds (p0, x p0)) := by
    have := (hloc.comp p0 hι).continuousAt.tendsto
    simpa [Function.comp_def, hl0] using this
  have hι' : Filter.Tendsto (fun p : E => (p, c)) (nhds p0) (nhds (p0, c)) := hι.continuousAt
  filter_upwards [hcont.eventually huniq, hι'.eventually hr] with p hp1 hp2
  have e1 : (loc (p, c)).1 = p := congrArg Prod.fst hp2
  have e2 : G (loc (p, c)) = c := congrArg Prod.snd hp2
  have := hp1 e2
  rwa [e1] at this

/-- total gap at scale `x` -/
noncomputable def tot (l : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  dl (x * l.1) + dl (x * l.2.1) + dl (x * l.2.2)

lemma tot_strictMono {l : ℝ × ℝ × ℝ} (h0 : 0 ≤ l.1) (h1 : 0 ≤ l.2.1) (h2 : 0 ≤ l.2.2)
    (h : 0 < l.1 + l.2.1 + l.2.2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : tot l x < tot l y := by
  have mono : ∀ a : ℝ, 0 ≤ a → dl (x * a) ≤ dl (y * a) := fun a ha =>
    dl_mono (mul_le_mul_of_nonneg_right hxy.le ha)
  have smono : ∀ a : ℝ, 0 < a → dl (x * a) < dl (y * a) := fun a ha =>
    dl_strictMonoOn (mem_Ici.2 (mul_nonneg hx ha.le))
      (mem_Ici.2 (mul_nonneg (hx.trans hxy.le) ha.le)) (mul_lt_mul_of_pos_right hxy ha)
  have m0 := mono _ h0; have m1 := mono _ h1; have m2 := mono _ h2
  unfold tot
  rcases h0.eq_or_lt with a | a
  · rcases h1.eq_or_lt with b | b
    · have := smono l.2.2 (by linarith); linarith
    · have := smono _ b; linarith
  · have := smono _ a; linarith

lemma exists_lam {l : ℝ × ℝ × ℝ} (h0 : 0 ≤ l.1) (h1 : 0 ≤ l.2.1) (h2 : 0 ≤ l.2.2)
    (h : 0 < l.1 + l.2.1 + l.2.2) : ∃! x : ℝ, 0 < x ∧ tot l x = 1 := by
  have hc : Continuous (tot l) := by
    unfold tot
    have := dl_contDiff.continuous
    fun_prop
  obtain ⟨X, hX, hX1⟩ : ∃ X : ℝ, 0 < X ∧ 1 ≤ tot l X := by
    have key : ∀ a : ℝ, 0 < a → 1 ≤ dl (a⁻¹ * a) := fun a ha => by
      rw [inv_mul_cancel₀ ha.ne', dl_one]
    rcases h0.eq_or_lt with a | a
    · rcases h1.eq_or_lt with b | b
      · have c : 0 < l.2.2 := by linarith
        exact ⟨l.2.2⁻¹, inv_pos.2 c, by
          have := key _ c; unfold tot; linarith [dl_nonneg (l.2.2⁻¹ * l.1), dl_nonneg (l.2.2⁻¹ * l.2.1)]⟩
      · exact ⟨l.2.1⁻¹, inv_pos.2 b, by
          have := key _ b; unfold tot; linarith [dl_nonneg (l.2.1⁻¹ * l.1), dl_nonneg (l.2.1⁻¹ * l.2.2)]⟩
    · exact ⟨l.1⁻¹, inv_pos.2 a, by
        have := key _ a; unfold tot; linarith [dl_nonneg (l.1⁻¹ * l.2.1), dl_nonneg (l.1⁻¹ * l.2.2)]⟩
  have ht0 : tot l 0 = 0 := by simp [tot, dl_nonpos le_rfl]
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc hX.le hc.continuousOn
    (show (1 : ℝ) ∈ Icc (tot l 0) (tot l X) by rw [ht0]; exact ⟨zero_le_one, hX1⟩)
  have hx0 : 0 < x := by
    rcases hx.1.eq_or_lt with a | a
    · rw [← a, ht0] at hx1; norm_num at hx1
    · exact a
  refine ⟨x, ⟨hx0, hx1⟩, ?_⟩
  rintro y ⟨hy, hy1⟩
  rcases lt_trichotomy y x with a | a | a
  · have := tot_strictMono h0 h1 h2 h hy.le a; linarith
  · exact a
  · have := tot_strictMono h0 h1 h2 h hx0.le a; linarith

end M497847
end Part3

section Part4
/-! Part 4: flat extension across `w = 0`: if `h (r⁴ e^{2iθ}, p) = r⁻ᵏ e(κ r) J(θ, r, p)` with `J` smooth
up to `r = 0`, and `h (0, p) = 0`, then `h` is smooth at `(0, p0)`. -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `(θ, r) ↦ r⁴ e^{2iθ}` -/
noncomputable def pol (θ r : ℝ) : ℂ := (r : ℂ) ^ 4 * Complex.exp (2 * θ * Complex.I)

lemma pol_ne {θ r : ℝ} (h : 0 < r) : pol θ r ≠ 0 :=
  mul_ne_zero (pow_ne_zero 4 (Complex.ofReal_ne_zero.2 h.ne')) (Complex.exp_ne_zero _)

lemma norm_pol (θ : ℝ) {r : ℝ} (h : 0 ≤ r) : ‖pol θ r‖ = r ^ 4 := by
  rw [pol, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h,
    show (2 * θ * Complex.I : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma exists_pol {w : ℂ} (hw : w ≠ 0) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * π), pol θ (‖w‖ ^ (1 / 4 : ℝ)) = w := by
  have hr : ((‖w‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 4 = (‖w‖ : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  refine ⟨Complex.arg w / 2 + π, ⟨by linarith, by linarith⟩, ?_⟩
  rw [pol, hr]
  have : Complex.exp (2 * ((Complex.arg w / 2 + π : ℝ) : ℂ) * Complex.I)
      = Complex.exp (Complex.arg w * Complex.I) := by
    rw [show (2 * ((Complex.arg w / 2 + π : ℝ) : ℂ) * Complex.I)
      = Complex.arg w * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [this, Complex.norm_mul_exp_arg_mul_I]

/-- real and imaginary part of the first coordinate -/
noncomputable def A0 : (ℂ × P) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ P)
noncomputable def B0 : (ℂ × P) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ P)

/-- the linear functional `(ζ, π) ↦ Re(e^{-2iθ}ζ)/4` -/
noncomputable def Lr (q : ℝ × ℝ × P) : (ℂ × P) →L[ℝ] ℝ :=
  (cos (2 * q.1) / 4) • A0 + (sin (2 * q.1) / 4) • B0

/-- the linear map `(ζ, π) ↦ (r Im(e^{-2iθ}ζ)/2, r² Re(e^{-2iθ}ζ)/4, r⁵ π)` -/
noncomputable def Lp (q : ℝ × ℝ × P) : (ℂ × P) →L[ℝ] (ℝ × ℝ × P) :=
  (q.2.1 / 2 * cos (2 * q.1)) • B0.smulRight ((1 : ℝ), ((0 : ℝ), (0 : P)))
  + (-(q.2.1 / 2 * sin (2 * q.1))) • A0.smulRight ((1 : ℝ), ((0 : ℝ), (0 : P)))
  + (q.2.1 ^ 2) • (Lr q).smulRight ((0 : ℝ), ((1 : ℝ), (0 : P)))
  + (q.2.1 ^ 5) • ((ContinuousLinearMap.inr ℝ ℝ (ℝ × P)).comp
      ((ContinuousLinearMap.inr ℝ ℝ P).comp (ContinuousLinearMap.snd ℝ ℂ P)))

lemma cos_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ × P => cos (2 * q.1)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
lemma sin_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ × P => sin (2 * q.1)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
lemma r_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ × P => q.2.1) := contDiff_fst.comp contDiff_snd

lemma Lr_contDiff : ContDiff ℝ ∞ (Lr (P := P)) :=
  ((cos_cd.div_const 4).smul contDiff_const).add ((sin_cd.div_const 4).smul contDiff_const)

lemma Lp_contDiff : ContDiff ℝ ∞ (Lp (P := P)) :=
  (((((r_cd.div_const 2).mul cos_cd).smul contDiff_const).add
    (((r_cd.div_const 2).mul sin_cd).neg.smul contDiff_const)).add
    ((r_cd.pow 2).smul (Lr_contDiff.smulRight contDiff_const))).add
    ((r_cd.pow 5).smul contDiff_const)

/-- the new coefficient after one derivative -/
noncomputable def Jnext {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (κ : ℝ)
    (J : ℝ × ℝ × P → F) (q : ℝ × ℝ × P) : (ℂ × P) →L[ℝ] F :=
  (((κ⁻¹ - k * q.2.1) • Lr q).smulRight (J q)) + (fderiv ℝ J q).comp (Lp q)

lemma Jnext_contDiffAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (κ : ℝ)
    {J : ℝ × ℝ × P → F} {q : ℝ × ℝ × P} (hJ : ContDiffAt ℝ ∞ J q) :
    ContDiffAt ℝ ∞ (Jnext k κ J) q := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × P => κ⁻¹ - k * q.2.1) :=
    contDiff_const.sub (contDiff_const.mul r_cd)
  exact ((h1.smul Lr_contDiff).contDiffAt.smulRight hJ).add
    ((hJ.fderiv_right (m := ∞) (by simp)).clm_comp Lp_contDiff.contDiffAt)

lemma hasDerivAt_eg {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue ((x ^ 2)⁻¹ * expNegInvGlue x) x := by
  have h1 : HasDerivAt (fun y : ℝ => exp (-y⁻¹)) (exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x :=
    (hasDerivAt_inv hx.ne').neg.exp
  have h2 : expNegInvGlue =ᶠ[𝓝 x] fun y : ℝ => exp (-y⁻¹) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [expNegInvGlue, not_le.2 hy]
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [h2.eq_of_nhds]; ring

/-- the scalar prefactor `r⁻ᵏ e(κ r)` -/
noncomputable def pre (k : ℕ) (κ r : ℝ) : ℝ := (r ^ k)⁻¹ * expNegInvGlue (κ * r)

lemma pre_hasDerivAt (k : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    HasDerivAt (pre k κ) (pre (k + 5) κ r * (r ^ 3 * (κ⁻¹ - k * r))) r := by
  have h1 : HasDerivAt (fun y : ℝ => expNegInvGlue (κ * y))
      ((((κ * r) ^ 2)⁻¹ * expNegInvGlue (κ * r)) * (κ * 1)) r :=
    (hasDerivAt_eg (mul_pos hκ hr)).comp r ((hasDerivAt_id r).const_mul κ)
  have h2 : HasDerivAt (fun y : ℝ => (y ^ k)⁻¹) (-(k * r ^ (k - 1)) / (r ^ k) ^ 2) r :=
    (hasDerivAt_pow k r).inv (pow_ne_zero k hr.ne')
  refine (h2.mul h1).congr_deriv ?_
  unfold pre
  rcases k with _ | k
  · field_simp; simp [mul_comm]
  · simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

lemma pre_small (k : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → pre k κ r ≤ r ^ 8 := by
  have h := expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ (k + 8))
  have h1 : Tendsto (fun r : ℝ => κ * r) (𝓝 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => κ * r := by fun_prop
    simpa using this.tendsto 0
  have h2 := (h.comp h1).eventually (gt_mem_nhds (show (0 : ℝ) < (κ ^ (k + 8))⁻¹ by positivity))
  filter_upwards [h2] with r hr hr0
  simp only [Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_X] at hr
  have h3 : (r ^ (k + 8))⁻¹ * expNegInvGlue (κ * r) < 1 := by
    have : (r ^ (k + 8))⁻¹ * expNegInvGlue (κ * r)
        = κ ^ (k + 8) * ((κ * r)⁻¹ ^ (k + 8) * expNegInvGlue (κ * r)) := by
      rw [mul_inv, mul_pow, inv_pow, inv_pow]; field_simp
    rw [this]
    calc _ < κ ^ (k + 8) * (κ ^ (k + 8))⁻¹ := mul_lt_mul_of_pos_left hr (by positivity)
      _ = 1 := by field_simp
  calc pre k κ r = r ^ 8 * ((r ^ (k + 8))⁻¹ * expNegInvGlue (κ * r)) := by
        unfold pre; rw [pow_add]; field_simp
    _ ≤ r ^ 8 * 1 := mul_le_mul_of_nonneg_left h3.le (by positivity)
    _ = r ^ 8 := mul_one _

lemma pre_eq (k : ℕ) (κ : ℝ) {r : ℝ} (hr : 0 < r) : pre k κ r = pre (k + 5) κ r * r ^ 5 := by
  unfold pre; rw [pow_add]; field_simp

/-- derivative of `h` off `w = 0`, in polar form -/
lemma flat_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℂ × P → F}
    {J : ℝ × ℝ × P → F} {k : ℕ} {κ θ0 r0 : ℝ} {p0 : P} (hκ : 0 < κ) (hr : 0 < r0)
    (hJ : DifferentiableAt ℝ J (θ0, r0, p0))
    (hh : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ0, r0, p0), h (pol q.1 q.2.1, q.2.2) = pre k κ q.2.1 • J q) :
    HasFDerivAt h (pre (k + 5) κ r0 • Jnext k κ J (θ0, r0, p0)) (pol θ0 r0, p0) := by
  set w0 := pol θ0 r0 with hw0
  have hw : w0 ≠ 0 := pol_ne hr
  set z0 : ℂ × P := (w0, p0) with hz0
  -- the complex logarithm of `z.1 / w0`
  set D : (ℂ × P) →L[ℝ] ℂ :=
    ((ContinuousLinearMap.mul ℝ ℂ) w0⁻¹).comp (ContinuousLinearMap.fst ℝ ℂ P) with hD
  have hlog : HasFDerivAt (fun z : ℂ × P => Complex.log (w0⁻¹ * z.1)) D z0 := by
    have h1 : HasFDerivAt (fun z : ℂ × P => w0⁻¹ * z.1) D z0 := D.hasFDerivAt
    have h2 : w0⁻¹ * z0.1 = 1 := inv_mul_cancel₀ hw
    have h3 : HasDerivAt Complex.log (1 : ℂ) (w0⁻¹ * z0.1) := by
      rw [h2]; have := Complex.hasDerivAt_log (z := 1) (by simp); rwa [inv_one] at this
    refine ((h3.hasFDerivAt.restrictScalars ℝ).comp z0 h1).congr_fderiv ?_
    ext x <;> simp
  have hl0 : Complex.log (w0⁻¹ * z0.1) = 0 := by
    rw [show w0⁻¹ * z0.1 = 1 from inv_mul_cancel₀ hw, Complex.log_one]
  set ι : ℂ × P → ℝ × ℝ × P := fun z =>
    (θ0 + (Complex.log (w0⁻¹ * z.1)).im / 2, r0 * exp ((Complex.log (w0⁻¹ * z.1)).re / 4), z.2)
    with hι
  have hι0 : ι z0 = (θ0, r0, p0) := by simp only [hι, hl0]; simp [hz0]
  set M1 : (ℂ × P) →L[ℝ] ℝ := (1 / 2 : ℝ) • Complex.imCLM.comp D
  set M2 : (ℂ × P) →L[ℝ] ℝ := (r0 / 4) • Complex.reCLM.comp D
  have hιd : HasFDerivAt ι (M1.prod (M2.prod (ContinuousLinearMap.snd ℝ ℂ P))) z0 := by
    have a1 : HasFDerivAt (fun z : ℂ × P => θ0 + (Complex.log (w0⁻¹ * z.1)).im / 2) M1 z0 := by
      have := ((Complex.imCLM.hasFDerivAt.comp z0 hlog).const_mul (1 / 2 : ℝ)).const_add θ0
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp; ring
    have a2 : HasFDerivAt (fun z : ℂ × P => r0 * exp ((Complex.log (w0⁻¹ * z.1)).re / 4)) M2 z0 := by
      have b := ((Complex.reCLM.hasFDerivAt.comp z0 hlog).const_mul (1 / 4 : ℝ)).exp.const_mul r0
      refine (b.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).congr_fderiv ?_
      · simp only [Function.comp_apply, Complex.reCLM_apply]; congr 2; ring
      · ext x <;> simp [M2, hl0] <;> ring
    exact a1.prodMk (a2.prodMk hasFDerivAt_snd)
  have hpol : ∀ᶠ z : ℂ × P in 𝓝 z0, pol (ι z).1 (ι z).2.1 = z.1 := by
    have : ∀ᶠ z : ℂ × P in 𝓝 z0, z.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne hw
    filter_upwards [this] with z hz
    have hne : w0⁻¹ * z.1 ≠ 0 := mul_ne_zero (inv_ne_zero hw) hz
    set ℓ := Complex.log (w0⁻¹ * z.1) with hℓ
    have e1 : pol (ι z).1 (ι z).2.1 = w0 * Complex.exp ℓ := by
      have hw0' : w0 = (r0 : ℂ) ^ 4 * Complex.exp (2 * θ0 * Complex.I) := rfl
      change ((r0 * exp (ℓ.re / 4) : ℝ) : ℂ) ^ 4 *
        Complex.exp (2 * ((θ0 + ℓ.im / 2 : ℝ) : ℂ) * Complex.I) = w0 * Complex.exp ℓ
      rw [hw0']
      have : Complex.exp ℓ = Complex.exp (ℓ.re / 4) ^ 4 * Complex.exp (2 * (ℓ.im / 2) * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        conv_lhs => rw [← Complex.re_add_im ℓ]
        push_cast; ring
      rw [this]
      push_cast
      rw [mul_pow, show (2 * (θ0 + (ℓ.im : ℂ) / 2) * Complex.I)
        = 2 * θ0 * Complex.I + 2 * (ℓ.im / 2) * Complex.I by ring, Complex.exp_add]
      ring
    rw [e1, hℓ, Complex.exp_log hne]; field_simp
  have hcont : Tendsto ι (𝓝 z0) (𝓝 (θ0, r0, p0)) := by
    rw [← hι0]; exact hιd.continuousAt
  have heq : h =ᶠ[𝓝 z0] fun z => pre k κ (ι z).2.1 • J (ι z) := by
    filter_upwards [hpol, hcont.eventually hh] with z h1 h2
    rw [← h2, h1]
  have hJ' : HasFDerivAt J (fderiv ℝ J (θ0, r0, p0)) (ι z0) := by rw [hι0]; exact hJ.hasFDerivAt
  have hp' : HasDerivAt (pre k κ) (pre (k + 5) κ r0 * (r0 ^ 3 * (κ⁻¹ - k * r0))) (ι z0).2.1 := by
    rw [hι0]; exact pre_hasDerivAt k hκ hr
  have hr' : HasFDerivAt (fun z => (ι z).2.1) M2 z0 := hιd.snd.fst
  have hfin := (hp'.comp_hasFDerivAt z0 hr').smul (hJ'.comp z0 hιd)
  refine (hfin.congr_of_eventuallyEq heq).congr_fderiv ?_
  -- compare the two linear maps
  have hwinv : ∀ ζ : ℂ, (w0⁻¹ * ζ).re = (r0 ^ 4)⁻¹ * (cos (2 * θ0) * ζ.re + sin (2 * θ0) * ζ.im) ∧
      (w0⁻¹ * ζ).im = (r0 ^ 4)⁻¹ * (cos (2 * θ0) * ζ.im - sin (2 * θ0) * ζ.re) := by
    intro ζ
    have : w0⁻¹ = (((r0 ^ 4)⁻¹ : ℝ) : ℂ) * (⟨cos (2 * θ0), -sin (2 * θ0)⟩ : ℂ) := by
      rw [hw0, pol, mul_inv, ← Complex.exp_neg]
      congr 1
      · push_cast; rfl
      · rw [show -(2 * θ0 * Complex.I : ℂ) = ((-(2 * θ0) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, cos_neg]
        · rw [Complex.exp_ofReal_mul_I_im, sin_neg]
    rw [this, mul_assoc]
    constructor
    · rw [Complex.re_ofReal_mul]; simp [Complex.mul_re]
    · rw [Complex.im_ofReal_mul]; simp [Complex.mul_im]; ring_nf; simp
  have hvec : ∀ x : ℂ × P, Lp (θ0, r0, p0) x
      = (r0 ^ 5) • (M1.prod (M2.prod (ContinuousLinearMap.snd ℝ ℂ P))) x := by
    intro x
    obtain ⟨e1, e2⟩ := hwinv x.1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Lp, Lr, A0, B0, M1, D, e2]; field_simp; ring
    · simp [Lp, Lr, A0, B0, M2, D, e1]; field_simp
    · simp [Lp]
  have hscal : ∀ x : ℂ × P, r0 ^ 3 * M2 x = Lr (θ0, r0, p0) x := by
    intro x
    obtain ⟨e1, e2⟩ := hwinv x.1
    simp [Lr, A0, B0, M2, D, e1]; field_simp
  refine ContinuousLinearMap.ext fun x => ?_
  have hv := hvec x
  have hs := hscal x
  simp only [Jnext, hι0, Function.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hv, map_smul,
    smul_apply, smul_eq_mul, smul_add, smul_smul, ← hs]
  rw [pre_eq k κ hr, add_comm]
  congr 1
  congr 1
  ring

end M497847
end Part4

section Part5
/-! Part 5: the flat extension theorem. -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma flat_deriv_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℂ × P → F}
    {J : ℝ × ℝ × P → F} {k : ℕ} {κ : ℝ} {p0 : P} (hκ : 0 < κ)
    (hJ : ∀ θ : ℝ, ContDiffAt ℝ ∞ J (θ, 0, p0))
    (hh : ∀ θ : ℝ, ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      h (pol q.1 q.2.1, q.2.2) = pre k κ q.2.1 • J q) (θ : ℝ) :
    ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      HasFDerivAt h (pre (k + 5) κ q.2.1 • Jnext k κ J q) (pol q.1 q.2.1, q.2.2) := by
  have h1 : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), DifferentiableAt ℝ J q := by
    have : ContDiffAt ℝ 1 J (θ, 0, p0) := (hJ θ).of_le (by exact_mod_cast le_top)
    filter_upwards [this.eventually (by simp)] with q hq using hq.differentiableAt (by simp)
  filter_upwards [h1, (hh θ).eventually_nhds] with q hq1 hq2 hq0
  obtain ⟨a, r, p⟩ := q
  refine flat_deriv hκ hq0 hq1 ?_
  have : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (a, r, p), 0 < q.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hq0)
  filter_upwards [hq2, this] with q' e1 e2 using e1 e2

lemma flat_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℂ × P → F}
    {J : ℝ × ℝ × P → F} {k : ℕ} {κ : ℝ} {p0 : P} (hκ : 0 < κ)
    (hJ : ∀ θ : ℝ, ContDiffAt ℝ ∞ J (θ, 0, p0)) (h0 : ∀ᶠ p in 𝓝 p0, h (0, p) = 0)
    (hh : ∀ θ : ℝ, ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      h (pol q.1 q.2.1, q.2.2) = pre k κ q.2.1 • J q) :
    ∀ᶠ z : ℂ × P in 𝓝 (0, p0), ‖h z‖ ≤ ‖z.1‖ ^ 2 ∧ DifferentiableAt ℝ h z := by
  -- the polar tube
  have hG : ∀ θ : ℝ, ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      ‖h (pol q.1 q.2.1, q.2.2)‖ ≤ ‖pol q.1 q.2.1‖ ^ 2 ∧
        DifferentiableAt ℝ h (pol q.1 q.2.1, q.2.2) := by
    intro θ
    have a1 : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), q.2.1 * ‖J q‖ < 1 := by
      have c : ContinuousAt (fun q : ℝ × ℝ × P => q.2.1 * ‖J q‖) (θ, 0, p0) :=
        (continuous_fst.comp continuous_snd).continuousAt.mul (hJ θ).continuousAt.norm
      exact c.eventually (gt_mem_nhds (by simp))
    have a2 : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 → pre (k + 1) κ q.2.1 ≤ q.2.1 ^ 8 :=
      ((continuous_fst.comp continuous_snd).tendsto' (θ, 0, p0) 0 rfl).eventually (pre_small _ hκ)
    filter_upwards [a1, a2, hh θ, flat_deriv_near hκ hJ hh θ] with q b1 b2 b3 b4 hq
    refine ⟨?_, (b4 hq).differentiableAt⟩
    have hpre : pre k κ q.2.1 = q.2.1 * pre (k + 1) κ q.2.1 := by
      unfold pre; rw [pow_succ]; field_simp
    have hpn : 0 ≤ pre (k + 1) κ q.2.1 :=
      mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
    rw [b3 hq, norm_smul, norm_pol _ hq.le, hpre, Real.norm_of_nonneg (mul_nonneg hq.le hpn)]
    calc q.2.1 * pre (k + 1) κ q.2.1 * ‖J q‖ = pre (k + 1) κ q.2.1 * (q.2.1 * ‖J q‖) := by ring
      _ ≤ q.2.1 ^ 8 * 1 := mul_le_mul (b2 hq) b1.le (mul_nonneg hq.le (norm_nonneg _)) (by positivity)
      _ = (q.2.1 ^ 4) ^ 2 := by ring
  have tube := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).eventually_forall_of_forall_eventually
    (x₀ := ((0 : ℝ), p0))
    (P := fun rp θ => 0 < rp.1 → ‖h (pol θ rp.1, rp.2)‖ ≤ ‖pol θ rp.1‖ ^ 2 ∧
        DifferentiableAt ℝ h (pol θ rp.1, rp.2))
    (fun θ _ => by
      have c : Continuous (fun y : (ℝ × P) × ℝ => (y.2, y.1.1, y.1.2)) := by fun_prop
      exact (c.tendsto' ((0, p0), θ) (θ, 0, p0) rfl).eventually (hG θ))
  have hρ : Tendsto (fun z : ℂ × P => (‖z.1‖ ^ (1 / 4 : ℝ), z.2)) (𝓝 (0, p0)) (𝓝 (0, p0)) := by
    have c : Continuous (fun z : ℂ × P => (‖z.1‖ ^ (1 / 4 : ℝ), z.2)) :=
      ((continuous_norm.comp continuous_fst).rpow_const (fun _ => Or.inr (by norm_num))).prodMk
        continuous_snd
    exact c.tendsto' _ _ (by simp)
  have hp : Tendsto (fun z : ℂ × P => z.2) (𝓝 (0, p0)) (𝓝 p0) := continuous_snd.tendsto' _ _ rfl
  -- the norm bound and differentiability off `z.1 = 0`
  have hB : ∀ᶠ z : ℂ × P in 𝓝 (0, p0), ‖h z‖ ≤ ‖z.1‖ ^ 2 ∧
      (z.1 ≠ 0 → DifferentiableAt ℝ h z) := by
    filter_upwards [hρ.eventually tube, hp.eventually h0] with z hz1 hz2
    by_cases hz : z.1 = 0
    · refine ⟨?_, fun hn => absurd hz hn⟩
      rw [show z = (0, z.2) from Prod.ext hz rfl, hz2]; simp
    · obtain ⟨θ, hθ, hw⟩ := exists_pol hz
      have := hz1 θ hθ (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)
      simp only [hw] at this
      exact ⟨this.1, fun _ => this.2⟩
  filter_upwards [hB, hB.eventually_nhds] with z hz hzz
  refine ⟨hz.1, ?_⟩
  by_cases hz0 : z.1 = 0
  · refine (Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two).differentiableAt (f' := 0)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hzz] with y hy
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    refine hy.1.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have : y.1 = (y - z).1 := by simp [hz0]
    rw [this]; exact norm_fst_le _
  · exact hz.2 hz0

lemma flat_fderiv_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℂ × P → F} {p0 : P}
    (hb : ∀ᶠ z : ℂ × P in 𝓝 (0, p0), ‖h z‖ ≤ ‖z.1‖ ^ 2) :
    ∀ᶠ p in 𝓝 p0, fderiv ℝ h (0, p) = 0 := by
  have hι : Tendsto (fun p : P => ((0 : ℂ), p)) (𝓝 p0) (𝓝 (0, p0)) :=
    (Continuous.prodMk_right (0 : ℂ)).tendsto p0
  filter_upwards [hι.eventually hb.eventually_nhds] with p hp
  refine (Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two).fderiv
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hp] with y hy
  rw [one_mul, Real.norm_of_nonneg (by positivity)]
  refine hy.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  have : y.1 = (y - ((0 : ℂ), p)).1 := by simp
  rw [this]; exact norm_fst_le _

/-- **Flat extension.** -/
theorem flat_extend_nat (κ : ℝ) (hκ : 0 < κ) (p0 : P) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℂ × P → F) (J : ℝ × ℝ × P → F)
      (k : ℕ), (∀ θ : ℝ, ContDiffAt ℝ ∞ J (θ, 0, p0)) → (∀ᶠ p in 𝓝 p0, h (0, p) = 0) →
      (∀ θ : ℝ, ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
        h (pol q.1 q.2.1, q.2.2) = pre k κ q.2.1 • J q) → ContDiffAt ℝ n h (0, p0) := by
  induction n with
  | zero =>
    intro F _ _ h J k hJ h0 hh
    have hb := flat_bound hκ hJ h0 hh
    exact contDiffAt_zero.2 ⟨_, hb, fun z hz => hz.2.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro F _ _ h J k hJ h0 hh
    have hb := flat_bound hκ hJ h0 hh
    push_cast
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ h, ⟨_, hb, fun z hz => hz.2.hasFDerivAt⟩, ?_⟩
    refine ih _ (fderiv ℝ h) (Jnext k κ J) (k + 5) (fun θ => Jnext_contDiffAt k κ (hJ θ))
      (flat_fderiv_zero (hb.mono fun z hz => hz.1)) fun θ => ?_
    filter_upwards [flat_deriv_near hκ hJ hh θ] with q hq hq0 using (hq hq0).fderiv

theorem flat_extend {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : ℝ} (hκ : 0 < κ)
    {p0 : P} {h : ℂ × P → F} {J : ℝ × ℝ × P → F} (k : ℕ)
    (hJ : ∀ θ : ℝ, ContDiffAt ℝ ∞ J (θ, 0, p0)) (h0 : ∀ᶠ p in 𝓝 p0, h (0, p) = 0)
    (hh : ∀ θ : ℝ, ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      h (pol q.1 q.2.1, q.2.2) = pre k κ q.2.1 • J q) : ContDiffAt ℝ ∞ h (0, p0) :=
  contDiffAt_infty.2 fun n => flat_extend_nat κ hκ p0 n F h J k hJ h0 hh

end M497847
end Part5

section Part6
/-! Part 6: the disc coordinate `T` and the side lengths `s_i = |T - v_i|` (Pompeiu triangle). -/
namespace M497847
open Real Set
open scoped ContDiff

/-- the three cube roots of unity `1, e(-1/3), e(1/3)` -/
noncomputable def v0 : ℂ := 1
noncomputable def v1 : ℂ := ⟨-1 / 2, -(√3 / 2)⟩
noncomputable def v2 : ℂ := ⟨-1 / 2, √3 / 2⟩

lemma sq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma ns0 (T : ℂ) : ‖T - v0‖ ^ 2 = (T.re - 1) ^ 2 + T.im ^ 2 := by simp [nsq, v0]
lemma ns1 (T : ℂ) : ‖T - v1‖ ^ 2 = (T.re + 1 / 2) ^ 2 + (T.im + √3 / 2) ^ 2 := by
  simp [nsq, v1]; ring
lemma ns2 (T : ℂ) : ‖T - v2‖ ^ 2 = (T.re + 1 / 2) ^ 2 + (T.im - √3 / 2) ^ 2 := by
  simp [nsq, v2]; ring

lemma heron_norm (T : ℂ) :
    (‖T - v1‖ + ‖T - v2‖ - ‖T - v0‖) * (‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖)
      * (‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖) * (‖T - v0‖ + ‖T - v1‖ + ‖T - v2‖)
      = 3 * (1 - ‖T‖ ^ 2) ^ 2 := by
  rw [heron_sides, ns0, ns1, ns2, nsq, ← heron_poly T.re T.im (√3) sq3]

lemma pt0 (T : ℂ) : 0 ≤ ‖T - v1‖ + ‖T - v2‖ - ‖T - v0‖ :=
  tri_of_heron (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by rw [heron_norm]; positivity)
lemma pt1 (T : ℂ) : 0 ≤ ‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖ :=
  tri_of_heron (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by have := heron_norm T; have h : 0 ≤ 3 * (1 - ‖T‖ ^ 2) ^ 2 := by positivity
        rw [← this] at h; convert h using 1; ring)
lemma pt2 (T : ℂ) : 0 ≤ ‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖ :=
  tri_of_heron (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by have := heron_norm T; have h : 0 ≤ 3 * (1 - ‖T‖ ^ 2) ^ 2 := by positivity
        rw [← this] at h; convert h using 1; ring)

/-- numerator of the inverse map: `Σ x_i v_i` -/
noncomputable def cen (x0 x1 x2 : ℝ) : ℂ := x0 * v0 + x1 * v1 + x2 * v2

lemma cen_re (x0 x1 x2 : ℝ) : (cen x0 x1 x2).re = x0 - (x1 + x2) / 2 := by
  simp [cen, v0, v1, v2]; ring
lemma cen_im (x0 x1 x2 : ℝ) : (cen x0 x1 x2).im = √3 / 2 * (x2 - x1) := by
  simp [cen, v0, v1, v2]; ring

lemma cen_norms (T : ℂ) : cen (‖T - v0‖ ^ 2) (‖T - v1‖ ^ 2) (‖T - v2‖ ^ 2) = -3 * T := by
  apply Complex.ext
  · rw [cen_re, ns0, ns1, ns2]; simp; ring_nf; rw [sq3]; ring
  · rw [cen_im, ns1, ns2]; simp; ring_nf; rw [sq3]; ring

lemma sum_norms (T : ℂ) : ‖T - v0‖ ^ 2 + ‖T - v1‖ ^ 2 + ‖T - v2‖ ^ 2 = 3 * (1 + ‖T‖ ^ 2) := by
  rw [ns0, ns1, ns2, nsq]; ring_nf; rw [sq3]; ring

/-- `T` from squared sides `x_i` and `R`, where `R² = 3 (2 Σ x_i x_j - Σ x_i²)` -/
noncomputable def Tx (x0 x1 x2 R : ℝ) : ℂ := ((-2 / (x0 + x1 + x2 + R) : ℝ) : ℂ) * cen x0 x1 x2

lemma Tx_norm {x0 x1 x2 R : ℝ} (hN : x0 + x1 + x2 + R ≠ 0)
    (hR : R ^ 2 = 3 * (2 * (x0 * x1 + x1 * x2 + x2 * x0) - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2))) :
    ‖Tx x0 x1 x2 R‖ ^ 2 = (x0 + x1 + x2 - R) / (x0 + x1 + x2 + R) := by
  rw [Tx, norm_mul, mul_pow, nsq (cen _ _ _), cen_re, cen_im, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, show (√3 / 2) ^ 2 = (3 / 4 : ℝ) by
      rw [div_pow, sq3]; norm_num]
  field_simp
  linear_combination 4 * hR

lemma Tx_side0 {x0 x1 x2 R : ℝ} (hN : x0 + x1 + x2 + R ≠ 0)
    (hR : R ^ 2 = 3 * (2 * (x0 * x1 + x1 * x2 + x2 * x0) - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2))) :
    ‖Tx x0 x1 x2 R - v0‖ ^ 2 = 6 * x0 / (x0 + x1 + x2 + R) := by
  have h := Tx_norm hN hR
  rw [nsq] at h
  have e : ‖Tx x0 x1 x2 R - v0‖ ^ 2
      = ((Tx x0 x1 x2 R).re ^ 2 + (Tx x0 x1 x2 R).im ^ 2) + 1 - 2 * (Tx x0 x1 x2 R).re := by
    rw [ns0]; ring
  rw [e, h, Tx, Complex.re_ofReal_mul, cen_re]; field_simp; ring

lemma Tx_side1 {x0 x1 x2 R : ℝ} (hN : x0 + x1 + x2 + R ≠ 0)
    (hR : R ^ 2 = 3 * (2 * (x0 * x1 + x1 * x2 + x2 * x0) - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2))) :
    ‖Tx x0 x1 x2 R - v1‖ ^ 2 = 6 * x1 / (x0 + x1 + x2 + R) := by
  have h := Tx_norm hN hR
  rw [nsq] at h
  have e : ‖Tx x0 x1 x2 R - v1‖ ^ 2 = ((Tx x0 x1 x2 R).re ^ 2 + (Tx x0 x1 x2 R).im ^ 2) + 1
      + (Tx x0 x1 x2 R).re + √3 * (Tx x0 x1 x2 R).im := by
    rw [ns1]; ring_nf; rw [sq3]; ring
  rw [e, h, Tx, Complex.re_ofReal_mul, Complex.im_ofReal_mul, cen_re, cen_im]
  field_simp; ring_nf; rw [sq3]; ring

lemma Tx_side2 {x0 x1 x2 R : ℝ} (hN : x0 + x1 + x2 + R ≠ 0)
    (hR : R ^ 2 = 3 * (2 * (x0 * x1 + x1 * x2 + x2 * x0) - (x0 ^ 2 + x1 ^ 2 + x2 ^ 2))) :
    ‖Tx x0 x1 x2 R - v2‖ ^ 2 = 6 * x2 / (x0 + x1 + x2 + R) := by
  have h := Tx_norm hN hR
  rw [nsq] at h
  have e : ‖Tx x0 x1 x2 R - v2‖ ^ 2 = ((Tx x0 x1 x2 R).re ^ 2 + (Tx x0 x1 x2 R).im ^ 2) + 1
      + (Tx x0 x1 x2 R).re - √3 * (Tx x0 x1 x2 R).im := by
    rw [ns2]; ring_nf; rw [sq3]; ring
  rw [e, h, Tx, Complex.re_ofReal_mul, Complex.im_ofReal_mul, cen_re, cen_im]
  field_simp; ring_nf; rw [sq3]; ring

/-- the inverse formula applied to the sides `c |T - v_i|` gives back `T`
(`R = 3c²(1 - |T|²)`, negative for `|T| > 1`). -/
lemma Tx_of_sides (T : ℂ) {c : ℝ} (hc : c ≠ 0) :
    Tx (c * ‖T - v0‖ ^ 2) (c * ‖T - v1‖ ^ 2) (c * ‖T - v2‖ ^ 2) (3 * c * (1 - ‖T‖ ^ 2)) = T := by
  have h1 : c * ‖T - v0‖ ^ 2 + c * ‖T - v1‖ ^ 2 + c * ‖T - v2‖ ^ 2 + 3 * c * (1 - ‖T‖ ^ 2)
      = 6 * c := by linear_combination c * sum_norms T
  have h2 : cen (c * ‖T - v0‖ ^ 2) (c * ‖T - v1‖ ^ 2) (c * ‖T - v2‖ ^ 2) = c * (-3 * T) := by
    rw [← cen_norms]; simp only [cen]; push_cast; ring
  rw [Tx, h1, h2]
  have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  push_cast; field_simp; norm_num

end M497847
end Part6

section Part7
/-! Part 7: a unit-circle valued smooth function `f (t, x)` moves `x + d` by the angle `∫ ω`. -/
namespace M497847
open Real Set MeasureTheory
open scoped ContDiff

/-- angular speed (in turns) of `x ↦ f (t, x)` -/
noncomputable def angv (f : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ :=
  ((starRingEnd ℂ) (f q) * fderiv ℝ f q (0, 1)).im / (2 * π)

lemma angv_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (angv f) := by
  have h1 : ContDiff ℝ ∞ (fun q => (starRingEnd ℂ) (f q)) := Complex.conjCLE.contDiff.comp hf
  have h2 : ContDiff ℝ ∞ (fun q => fderiv ℝ f q (0, 1)) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (Complex.imCLM.contDiff.comp (h1.mul h2)).div_const _

lemma hasDerivAt_x {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    HasDerivAt (fun y => f (t, y)) (fderiv ℝ f (t, x) (0, 1)) x := by
  have h1 : HasFDerivAt f (fderiv ℝ f (t, x)) (t, x) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  exact h1.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-- `∂ₓ f = 2πi ω f` when `|f| = 1`. -/
lemma fderiv_eq_angv {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h1 : ∀ q, ‖f q‖ = 1) (t x : ℝ) :
    fderiv ℝ f (t, x) (0, 1) = 2 * π * angv f (t, x) * Complex.I * f (t, x) := by
  set z := f (t, x) with hz
  set z' := fderiv ℝ f (t, x) (0, 1) with hz'
  have hd := hasDerivAt_x hf t x
  have hre : HasDerivAt (fun y => (f (t, y)).re) z'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  have him : HasDerivAt (fun y => (f (t, y)).im) z'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hn : ∀ y, (f (t, y)).re ^ 2 + (f (t, y)).im ^ 2 = 1 := fun y => by
    have := h1 (t, y)
    have h2 : ‖f (t, y)‖ ^ 2 = 1 := by rw [this]; norm_num
    rw [← h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h0 : z.re * z'.re + z.im * z'.im = 0 := by
    have a := (hre.pow 2).add (him.pow 2)
    have b : HasDerivAt (fun y => (f (t, y)).re ^ 2 + (f (t, y)).im ^ 2) 0 x := by
      simp only [hn]; exact hasDerivAt_const _ _
    have := a.unique b
    simp at this
    linarith
  have hu : z.re ^ 2 + z.im ^ 2 = 1 := hn x
  have hω : 2 * π * angv f (t, x) = z.re * z'.im - z.im * z'.re := by
    unfold angv
    rw [← hz, ← hz']
    simp [Complex.mul_im]
    field_simp
    ring
  have hω' : (2 * π * angv f (t, x) : ℂ) = ((z.re * z'.im - z.im * z'.re : ℝ) : ℂ) := by
    rw [← hω]; push_cast; ring
  rw [hω']
  apply Complex.ext
  · simp
    linear_combination (-z'.re) * hu + z.re * h0
  · simp
    linear_combination (-z'.im) * hu + z.im * h0

/-- mean angular speed on `[x, x + d]` -/
noncomputable def mang (f : ℝ × ℝ → ℂ) (t x d : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, angv f (t, x + v * d)

lemma mang_mul {f : ℝ × ℝ → ℂ} (t x d : ℝ) :
    d * mang f t x d = ∫ u in x..x + d, angv f (t, u) := by
  have := intervalIntegral.mul_integral_comp_add_mul (f := fun u => angv f (t, u))
    (a := 0) (b := 1) d x
  simp only [mul_zero, add_zero, mul_one] at this
  rw [← this, mang]
  simp only [mul_comm]

lemma f_shift {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h1 : ∀ q, ‖f q‖ = 1) (t x d : ℝ) :
    f (t, x + d) = f (t, x) * Complex.exp (2 * π * (d * mang f t x d : ℝ) * Complex.I) := by
  rw [mang_mul]
  have hc : Continuous fun u => angv f (t, u) := (angv_contDiff hf).continuous.comp (by fun_prop)
  set S : ℝ → ℝ := fun y => ∫ u in x..y, angv f (t, u) with hS
  have hSd : ∀ y, HasDerivAt S (angv f (t, y)) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  set g : ℝ → ℂ := fun y => f (t, y) * Complex.exp (-(2 * π * (S y : ℂ) * Complex.I)) with hg
  have hgd : ∀ y, HasDerivAt g 0 y := by
    intro y
    have a := (((hSd y).ofReal_comp.const_mul (2 * π : ℂ)).mul_const Complex.I).neg.cexp
    have b := (hasDerivAt_x hf t y).mul a
    refine b.congr_deriv ?_
    rw [fderiv_eq_angv hf h1]; ring
  have hconst := is_const_of_deriv_eq_zero (fun y => (hgd y).differentiableAt)
    (fun y => (hgd y).deriv) (x + d) x
  have hx : S x = 0 := by simp [hS]
  simp only [hg, hx] at hconst
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hconst
  change f (t, x + d) = f (t, x) * Complex.exp (2 * π * (S (x + d) : ℂ) * Complex.I)
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end M497847
end Part7

section Part8
/-! Part 8: the group-theoretic shell. `Perm (S¹)` acts on the subsets with at most three points;
a bijection of these with `S³` for which isotopies act smoothly gives the homomorphism. -/
namespace M497847
open Real Set
open scoped ContDiff
open OMA.S_mo_497847

/-- nonempty subsets of the circle with at most three points -/
abbrev Tri : Type := {s : Set (Sphere 1) // s.Nonempty ∧ s.Finite ∧ s.ncard ≤ 3}

/-- the action on subsets by images -/
def act : Equiv.Perm (Sphere 1) →* Equiv.Perm Tri where
  toFun f :=
    { toFun := fun s => ⟨f '' s.1, s.2.1.image f, s.2.2.1.image f, by
        rw [Set.ncard_image_of_injective _ f.injective]; exact s.2.2.2⟩
      invFun := fun s => ⟨f.symm '' s.1, s.2.1.image _, s.2.2.1.image _, by
        rw [Set.ncard_image_of_injective _ f.symm.injective]; exact s.2.2.2⟩
      left_inv := fun s => Subtype.ext (by simp [Set.image_image])
      right_inv := fun s => Subtype.ext (by simp [Set.image_image]) }
  map_one' := by ext1 s; exact Subtype.ext (by simp)
  map_mul' f g := by
    ext1 s
    exact Subtype.ext (by simp [Set.image_image])

lemma act_symm (f : Equiv.Perm (Sphere 1)) : act f.symm = (act f).symm := map_inv act f

lemma act_ne {f : Equiv.Perm (Sphere 1)} (hf : f ≠ 1) : act f ≠ 1 := by
  intro h
  apply hf
  ext1 x
  have h1 := congrArg (fun e : Equiv.Perm Tri =>
    (e ⟨{x}, singleton_nonempty x, finite_singleton x, by simp⟩).1) h
  have h2 : f '' {x} = {x} := h1
  simpa using h2

end M497847
end Part8

section Part9
/-! Part 9: the rotation by `π` is a nontrivial element of `Diff₀(S¹)`. -/
namespace M497847
open Real Set
open scoped ContDiff
open OMA.S_mo_497847

/-- rotation of the plane by the angle `t` -/
noncomputable def rotv (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[cos t * x 0 - sin t * x 1, sin t * x 0 + cos t * x 1]

lemma mem_sph (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp

lemma rotv_mem (t : ℝ) (x : Sphere 1) :
    rotv t x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h := (mem_sph _).1 x.2
  rw [mem_sph]
  simp only [rotv, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination h + ((x.1 0) ^ 2 + (x.1 1) ^ 2) * (sin_sq_add_cos_sq t)

lemma rotv_neg (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : rotv (-t) (rotv t x) = x := by
  ext i
  fin_cases i
  · simp [rotv]; linear_combination x 0 * sin_sq_add_cos_sq t
  · simp [rotv]; linear_combination x 1 * sin_sq_add_cos_sq t

/-- rotation as a permutation of the circle -/
noncomputable def rotp (t : ℝ) : Equiv.Perm (Sphere 1) where
  toFun x := ⟨rotv t x, rotv_mem t x⟩
  invFun x := ⟨rotv (-t) x, rotv_mem (-t) x⟩
  left_inv x := Subtype.ext (rotv_neg t x)
  right_inv x := Subtype.ext (by simpa using rotv_neg (-t) x)

lemma rotv_contDiff (c : ℝ) : ContDiff ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin (1 + 1)) => rotv (c * p.1) p.2) := by
  have hx : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (1 + 1)) => p.2 i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (1 + 1)) => c * p.1) :=
    contDiff_const.mul contDiff_fst
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (ht.cos.mul (hx 0)).sub (ht.sin.mul (hx 1))
  · exact (ht.sin.mul (hx 0)).add (ht.cos.mul (hx 1))

theorem exists_nontrivial : ∃ f : Equiv.Perm (Sphere 1), InDiffZero f ∧ f ≠ 1 := by
  refine ⟨rotp π, ⟨fun t => rotp (π * t), ⟨⟨_, (rotv_contDiff π).contDiffOn, fun t x => rfl⟩,
    ⟨_, (rotv_contDiff (-π)).contDiffOn, fun t x => ?_⟩⟩, ?_, by simp⟩, ?_⟩
  · change rotv (-π * t) x = rotv (-(π * t)) x
    rw [neg_mul]
  · ext1 x
    refine Subtype.ext ?_
    change rotv (π * 0) x = x
    ext i
    fin_cases i <;> simp [rotv]
  · intro h
    have hm : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rw [mem_sph]; simp
    have h1 := congrArg (fun e : Equiv.Perm (Sphere 1) => (e ⟨_, hm⟩).1 0) h
    have h2 : rotv π !₂[1, 0] 0 = (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 := h1
    simp [rotv] at h2
    linarith

end M497847
end Part9

section Part10
/-! Part 10: definitions of the model in the normalised side data `σ = (s, l1, l2)`, `s` signed. -/
namespace M497847
open Real Set
open scoped ContDiff
open OMA.S_mo_497847

/-- `e(x) = exp (2πix)` -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * π * x * Complex.I)

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  rw [ee, ee, ee, ← Complex.exp_add]; congr 1; push_cast; ring
lemma ee_zero : ee 0 = 1 := by simp [ee]
lemma ee_one : ee 1 = 1 := by simp [ee, Complex.exp_two_pi_mul_I]
lemma ee_neg (x : ℝ) : ee (-x) = (ee x)⁻¹ := by
  rw [ee, ee, ← Complex.exp_neg]; congr 1; push_cast; ring
lemma ee_norm (x : ℝ) : ‖ee x‖ = 1 := by
  rw [ee, show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
lemma ee_ne (x : ℝ) : ee x ≠ 0 := Complex.exp_ne_zero _
lemma ee_re (x : ℝ) : (ee x).re = cos (2 * π * x) := by
  rw [ee, show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]
lemma ee_im (x : ℝ) : (ee x).im = sin (2 * π * x) := by
  rw [ee, show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
lemma ee_contDiff : ContDiff ℝ ∞ ee := by
  unfold ee
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
lemma ee_eq_iff {x y : ℝ} : ee x = ee y ↔ ∃ n : ℤ, x = y + n := by
  rw [ee, ee, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (2 * π * Complex.I : ℂ) * (x - (y + n)) = 0 := by linear_combination h
    have h2 := (mul_eq_zero.1 h1).resolve_left Complex.two_pi_I_ne_zero
    exact_mod_cast sub_eq_zero.1 h2
  · rw [h]; push_cast; ring
lemma exists_ee {z : ℂ} (h : ‖z‖ = 1) : ∃ x : ℝ, ee x = z := by
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I z
  rw [h, Complex.ofReal_one, one_mul] at h1
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  conv_rhs => rw [← h1]
  rw [ee]; congr 1
  push_cast; field_simp

/-- the point of the circle with angle `x` turns -/
noncomputable def pt (x : ℝ) : Sphere 1 := ⟨!₂[cos (2 * π * x), sin (2 * π * x)], by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp⟩

/-- a point of the circle as a complex number -/
noncomputable def toC (x : EuclideanSpace ℝ (Fin (1 + 1))) : ℂ := ⟨x 0, x 1⟩

lemma toC_pt (x : ℝ) : toC (pt x) = ee x := by
  apply Complex.ext
  · rw [ee_re]; simp [toC, pt]
  · rw [ee_im]; simp [toC, pt]

lemma toC_inj {x y : Sphere 1} (h : toC x = toC y) : x = y := by
  refine Subtype.ext ?_
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  ext i; fin_cases i
  · exact h1
  · exact h2

lemma toC_norm (x : Sphere 1) : ‖toC x‖ = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
  have h2 : ‖toC x‖ ^ 2 = 1 := by
    rw [nsq]; simpa [toC] using h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2

lemma pt_eq_iff {x y : ℝ} : pt x = pt y ↔ ee x = ee y :=
  ⟨fun h => by rw [← toC_pt, ← toC_pt, h], fun h => toC_inj (by rw [toC_pt, toC_pt, h])⟩

lemma pt_surj (z : Sphere 1) : ∃ x : ℝ, pt x = z := by
  obtain ⟨x, hx⟩ := exists_ee (toC_norm z)
  exact ⟨x, toC_inj (by rw [toC_pt, hx])⟩

/-- admissible side data: `l1, l2 ≥ 0`, total gap one -/
def Sg (σ : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ σ.2.1 ∧ 0 ≤ σ.2.2 ∧ dl σ.1 + dl (-σ.1) + dl σ.2.1 + dl σ.2.2 = 1

/-- crossing the Moebius band -/
def sw (σ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-σ.1, σ.2.2, σ.2.1)

lemma sw_sw (σ : ℝ × ℝ × ℝ) : sw (sw σ) = σ := by simp [sw]
lemma Sg_sw {σ : ℝ × ℝ × ℝ} (h : Sg σ) : Sg (sw σ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  simp only [sw, neg_neg]; linarith

/-- the disc coordinate -/
noncomputable def TT (σ : ℝ × ℝ × ℝ) : ℂ :=
  Tx ((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2)
    (√48 * (σ.1 * σ.2.1 * σ.2.2 * √(σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2)))

noncomputable def phs (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

noncomputable def Vv (T : ℂ) (u g1 g2 : ℝ) : ℂ :=
  (starRingEnd ℂ) T * ee (-2 * ((2 * u + g1) / 3)) *
    (u * ee u + g1 * ee (2 * u + g1) + g2 * ee (u + g1))
noncomputable def kk (T : ℂ) (u g1 g2 : ℝ) : ℂ :=
  (√(‖Vv T u g1 g2‖ ^ 2 + (u * g1 * g2) ^ 2) : ℝ) + Vv T u g1 g2
noncomputable def bt (T : ℂ) (u g1 g2 : ℝ) : ℂ := ee ((2 * u + g1) / 3) * phs (kk T u g1 g2)

/-- phase of `A` relative to the first point -/
noncomputable def BB (σ : ℝ × ℝ × ℝ) : ℂ :=
  if 0 ≤ σ.1 then bt (TT σ) (dl σ.1) (dl σ.2.1) (dl σ.2.2)
  else ee (dl σ.2.1) * bt (TT (sw σ)) (dl (-σ.1)) (dl σ.2.2) (dl σ.2.1) / phs (TT σ)

/-- the nonzero point of `ℂ²` with first point `z` and side data `σ` -/
noncomputable def HZ (z : ℂ) (σ : ℝ × ℝ × ℝ) : ℂ × ℂ := Th (z * BB σ, TT σ)

/-- the subset of the circle with first point `x` and side data `σ` -/
def tr (x : ℝ) (σ : ℝ × ℝ × ℝ) : Set (Sphere 1) :=
  {pt x, pt (x + dl σ.1), pt (x + dl σ.1 + dl σ.2.1), pt (x + dl σ.1 + dl σ.2.1 + dl (-σ.1))}

/-- the weighted scaling -/
noncomputable def ws (c : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := ((c : ℂ) ^ 2 * p.1, (c : ℂ) ^ 3 * p.2)

/-- the new side data after the circle map `f (t, ·)` -/
noncomputable def ac (f : ℝ × ℝ → ℂ) (t x : ℝ) (σ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (kg σ.1 (mang f t x (dl σ.1))
      - kg (-σ.1) (mang f t (x + dl σ.1 + dl σ.2.1) (dl (-σ.1))) - σ.1,
    kg σ.2.1 (mang f t (x + dl σ.1) (dl σ.2.1)),
    kg σ.2.2 (mang f t (x + dl σ.1 + dl σ.2.1 + dl (-σ.1)) (dl σ.2.2)))

end M497847
end Part10

section Part11
/-! Part 11: the circle maps of an isotopy as unit complex functions, and their action on side data. -/
namespace M497847
open Real Set MeasureTheory
open scoped ContDiff Convolution
open OMA.S_mo_497847

-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/HopfProblem/Recognition/Smale1.lean#L1677
theorem contDiff_int01 {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : P × ℝ → F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p => ∫ t in (0 : ℝ)..1, G (p, t)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let g : P → ℝ → F := fun p t => χ (-t) • G (p, -t)
  have hg : ContDiff ℝ ∞ (fun q : P × ℝ => g q.1 q.2) :=
    (hχ.comp contDiff_snd.neg).smul (hG.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have hk : IsCompact (-tsupport χ) := χ.hasCompactSupport.isCompact.neg
  have hgs : ∀ p t, p ∈ (univ : Set P) → t ∉ -tsupport χ → g p t = 0 := by
    intro p t _ ht
    have ht' : -t ∉ tsupport χ := by simpa using ht
    change χ (-t) • G (p, -t) = 0
    rw [image_eq_zero_of_notMem_tsupport ht', zero_smul]
  have hf : LocallyIntegrable (fun _ : ℝ => (1 : ℝ)) μ := locallyIntegrable_const _
  have hc := contDiffOn_convolution_right_with_param_comp (μ := μ) (n := (⊤ : ℕ∞)) L (v :=
      fun _ : P => (0 : ℝ)) contDiffOn_const isOpen_univ hk hgs hf hg.contDiffOn
  have heq (p : P) : ((fun _ : ℝ => (1 : ℝ)) ⋆[L, μ] g p) 0 = ∫ t in (0 : ℝ)..1, G (p, t) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    change (∫ t, (1 : ℝ) • (χ (-(0 - t)) • G (p, -(0 - t))) ∂μ) = ∫ t in Ioc 0 1, G (p, t)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hχt : χ t = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ht.1], by change t ≤ 2; linarith [ht.2]⟩)
    simp only [zero_sub, neg_neg, hχt, one_smul]
  rw [← funext heq]
  exact contDiffOn_univ.mp hc

lemma mang_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => mang f q.1 q.2.1 q.2.2) := by
  refine contDiff_int01 (fun p : (ℝ × ℝ × ℝ) × ℝ => angv f (p.1.1, p.1.2.1 + p.2 * p.1.2.2)) ?_
  exact (angv_contDiff hf).comp (by fun_prop)

def Good (f : ℝ × ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ q, ‖f q‖ = 1) ∧ (∀ q, 0 < angv f q) ∧ (∀ t x, f (t, x + 1) = f (t, x)) ∧
    ∀ t x, ∫ u in x..x + 1, angv f (t, u) = 1

lemma ee_hasDerivAt (x : ℝ) : HasDerivAt ee (2 * π * Complex.I * ee x) x := by
  have h := ((((hasDerivAt_id x).ofReal_comp).const_mul (2 * π : ℂ)).mul_const Complex.I).cexp
  refine h.congr_deriv ?_
  simp only [ee, id, Complex.ofReal_one, mul_one]; ring

lemma toC_contDiff : ContDiff ℝ ∞ toC := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((h 0).prodMk (h 1))

/-- inverse of `toC` -/
noncomputable def ofC (z : ℂ) : EuclideanSpace ℝ (Fin (1 + 1)) := !₂[z.re, z.im]

lemma ofC_contDiff : ContDiff ℝ ∞ ofC := by
  unfold ofC
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff

lemma ofC_toC (v : EuclideanSpace ℝ (Fin (1 + 1))) : ofC (toC v) = v := by
  ext i; fin_cases i <;> rfl

lemma ofC_ee (x : ℝ) : ofC (ee x) = pt x := by rw [← toC_pt, ofC_toC]

lemma sph_ne (z : Sphere 1) : (z : EuclideanSpace ℝ (Fin (1 + 1))) ≠ 0 := by
  intro h
  have h1 := z.2
  rw [mem_sphere_zero_iff_norm, h] at h1
  simp at h1

lemma mang_one_eq {f : ℝ × ℝ → ℂ} (t x : ℝ) : ∫ u in x..x + 1, angv f (t, u) = mang f t x 1 := by
  rw [← mang_mul, one_mul]

lemma good_of_isotopy {F : ℝ → Equiv.Perm (Sphere 1)} (hF : IsSmoothIsotopy F) (h0 : F 0 = 1) :
    ∃ f, Good f ∧ ∀ t x, f (t, x) = toC (F t (pt x)) := by
  obtain ⟨⟨Φ, hΦ, hΦF⟩, Ψ, hΨ, hΨF⟩ := hF
  set f : ℝ × ℝ → ℂ := fun q => toC (Φ (q.1, ofC (ee q.2))) with hfdef
  have hfF : ∀ t x, f (t, x) = toC (F t (pt x)) := fun t x => by
    simp only [hfdef]; rw [ofC_ee, hΦF]
  have hf : ContDiff ℝ ∞ f := toC_contDiff.comp (hΦ.comp_contDiff
    (contDiff_fst.prodMk (ofC_contDiff.comp (ee_contDiff.comp contDiff_snd)))
    (fun q => by change ofC (ee q.2) ≠ 0; rw [ofC_ee]; exact sph_ne _))
  have h1 : ∀ q, ‖f q‖ = 1 := fun q => by rw [show q = (q.1, q.2) from rfl, hfF, toC_norm]
  have hper : ∀ t x, f (t, x + 1) = f (t, x) := fun t x => by
    simp only [hfdef]; rw [ee_add, ee_one, mul_one]
  have hf0 : ∀ x, f (0, x) = ee x := fun x => by rw [hfF, h0]; exact toC_pt x
  -- the inverse map shows that the angular speed never vanishes
  have hne : ∀ q, angv f q ≠ 0 := by
    rintro ⟨t, x⟩ hq
    have hd := hasDerivAt_x hf t x
    rw [fderiv_eq_angv hf h1, hq] at hd
    simp only [Complex.ofReal_zero, mul_zero, zero_mul] at hd
    set Ψ' : ℂ → ℂ := fun z => toC (Ψ (t, ofC z)) with hΨ'
    have hΨd : DifferentiableAt ℝ Ψ' (f (t, x)) := by
      have ho : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin (1 + 1)) | p.2 ≠ 0} :=
        isOpen_ne.preimage continuous_snd
      have hm : (t, ofC (f (t, x))) ∈ {p : ℝ × EuclideanSpace ℝ (Fin (1 + 1)) | p.2 ≠ 0} := by
        change ofC (f (t, x)) ≠ 0
        rw [hfF, ofC_toC]; exact sph_ne _
      have a1 : ContDiffAt ℝ ∞ Ψ (t, ofC (f (t, x))) := hΨ.contDiffAt (ho.mem_nhds hm)
      have a2 : ContDiffAt ℝ ∞ Ψ' (f (t, x)) :=
        toC_contDiff.contDiffAt.comp (f (t, x))
          (a1.comp (f (t, x)) (contDiffAt_const.prodMk ofC_contDiff.contDiffAt))
      exact a2.differentiableAt (by simp)
    have h2 : HasDerivAt (fun y => Ψ' (f (t, y))) (fderiv ℝ Ψ' (f (t, x)) 0) x :=
      HasFDerivAt.comp_hasDerivAt (f := fun y => f (t, y)) x hΨd.hasFDerivAt hd
    have h3 : (fun y => Ψ' (f (t, y))) = ee := by
      funext y
      simp only [hΨ']
      rw [hfF, ofC_toC, hΨF, Equiv.symm_apply_apply, toC_pt]
    rw [h3, map_zero] at h2
    have h4 := h2.unique (ee_hasDerivAt x)
    exact mul_ne_zero Complex.two_pi_I_ne_zero (ee_ne x) h4.symm
  have ha0 : ∀ x, angv f (0, x) = 1 := by
    intro x
    have hd := hasDerivAt_x hf 0 x
    simp only [hf0] at hd
    have h2 := hd.unique (ee_hasDerivAt x)
    have h3 := fderiv_eq_angv hf h1 0 x
    rw [h2, hf0] at h3
    have h4 : (2 * π * Complex.I * ee x) * ((angv f (0, x) : ℂ) - 1) = 0 := by
      linear_combination -h3
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero Complex.two_pi_I_ne_zero (ee_ne x))
    exact_mod_cast sub_eq_zero.1 h5
  have hpos : ∀ q, 0 < angv f q := by
    intro q
    by_contra hq
    obtain ⟨p, hp⟩ := mem_range_of_exists_le_of_exists_ge (angv_contDiff hf).continuous
      ⟨q, not_lt.1 hq⟩ ⟨((0 : ℝ), (0 : ℝ)), by rw [ha0]; exact zero_le_one⟩
    exact hne p hp
  refine ⟨f, ⟨hf, h1, hpos, hper, fun t x => ?_⟩, hfF⟩
  -- the total turn is an integer depending continuously on `(t, x)`
  rw [mang_one_eq]
  have hc : Continuous (fun q : ℝ × ℝ => mang f q.1 q.2 1) :=
    (mang_contDiff hf).continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, q.2, (1 : ℝ)))
  have hint : ∀ q : ℝ × ℝ, ∃ n : ℤ, mang f q.1 q.2 1 = n := by
    intro q
    have h2 := f_shift hf h1 q.1 q.2 1
    rw [hper, one_mul] at h2
    have h3 : f (q.1, q.2) * (ee (mang f q.1 q.2 1) - 1) = 0 := by
      have : f (q.1, q.2) = f (q.1, q.2) * ee (mang f q.1 q.2 1) := h2
      linear_combination -this
    have hn : f (q.1, q.2) ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hn)
    rw [← ee_zero, ee_eq_iff] at h4
    simpa using h4
  have h01 : mang f 0 0 1 = 1 := by simp [mang, ha0]
  obtain ⟨n, hn⟩ := hint (t, x)
  simp only at hn
  rcases lt_trichotomy n 1 with h | h | h
  · obtain ⟨p, hp⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 1 / 2)
      ⟨(t, x), by
        have : (n : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 h
        simp only [hn]; linarith⟩ ⟨(0, 0), by simp only [h01]; norm_num⟩
    obtain ⟨m, hm⟩ := hint p
    simp only [hm] at hp
    have h5 : (2 * m : ℝ) = 1 := by linarith
    have h6 : 2 * m = 1 := by exact_mod_cast h5
    omega
  · rw [hn, h]; simp
  · obtain ⟨p, hp⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 3 / 2)
      ⟨(0, 0), by simp only [h01]; norm_num⟩ ⟨(t, x), by
        have : (2 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_iff.2 h
        simp only [hn]; linarith⟩
    obtain ⟨m, hm⟩ := hint p
    simp only [hm] at hp
    have h5 : (2 * m : ℝ) = 3 := by linarith
    have h6 : 2 * m = 3 := by exact_mod_cast h5
    omega

lemma angv_ii {f : ℝ × ℝ → ℂ} (hf : Good f) (t a b : ℝ) :
    IntervalIntegrable (fun u => angv f (t, u)) volume a b :=
  ((angv_contDiff hf.1).continuous.comp (by fun_prop)).intervalIntegrable _ _

lemma mang_pos {f : ℝ × ℝ → ℂ} (hf : Good f) (t x d : ℝ) : 0 < mang f t x d :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (((angv_contDiff hf.1).continuous.comp (by fun_prop)).intervalIntegrable _ _)
    (fun _ => hf.2.2.1 _) one_pos

/-- `mang` over four consecutive intervals of total length one -/
lemma mang_total {f : ℝ × ℝ → ℂ} (hf : Good f) (t x a b c d : ℝ) (h : a + b + c + d = 1) :
    a * mang f t x a + b * mang f t (x + a) b + c * mang f t (x + a + b) c
      + d * mang f t (x + a + b + c) d = 1 := by
  rw [mang_mul, mang_mul, mang_mul, mang_mul,
    intervalIntegral.integral_add_adjacent_intervals (angv_ii hf t _ _) (angv_ii hf t _ _),
    intervalIntegral.integral_add_adjacent_intervals (angv_ii hf t _ _) (angv_ii hf t _ _),
    intervalIntegral.integral_add_adjacent_intervals (angv_ii hf t _ _) (angv_ii hf t _ _),
    show x + a + b + c + d = x + 1 by linarith, hf.2.2.2.2]

lemma mang_le {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) {d : ℝ} (_h0 : 0 ≤ d) (h1 : d ≤ 1) :
    d * mang f t x d ≤ 1 := by
  have h := mang_total hf t x d (1 - d) 0 0 (by ring)
  have := mul_nonneg (sub_nonneg.2 h1) (mang_pos hf t (x + d) (1 - d)).le
  linarith

lemma dl_kg {s G : ℝ} (hG : 0 < G) (h : dl s * G ≤ 1) : dl (kg s G) = dl s * G := by
  rcases le_or_gt s 0 with h0 | h0
  · rw [kg_nonpos h0, dl_nonpos h0, zero_mul]
  · exact (kg_aux h0 hG h).2.2

lemma kg_nonneg {s G : ℝ} (h0 : 0 ≤ s) (hG : 0 < G) (h : dl s * G ≤ 1) : 0 ≤ kg s G := by
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, kg_nonpos le_rfl]
  · exact div_nonneg h0 (kg_aux h1 hG h).2.1.le

lemma Sg_le {σ : ℝ × ℝ × ℝ} (h : Sg σ) :
    dl σ.1 ≤ 1 ∧ dl (-σ.1) ≤ 1 ∧ dl σ.2.1 ≤ 1 ∧ dl σ.2.2 ≤ 1 := by
  have h1 := dl_nonneg σ.1
  have h2 := dl_nonneg (-σ.1)
  have h3 := dl_nonneg σ.2.1
  have h4 := dl_nonneg σ.2.2
  have := h.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma ac_gaps {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) {σ : ℝ × ℝ × ℝ} (hσ : Sg σ) :
    dl (ac f t x σ).1 = dl σ.1 * mang f t x (dl σ.1) ∧
    dl (-(ac f t x σ).1) = dl (-σ.1) * mang f t (x + dl σ.1 + dl σ.2.1) (dl (-σ.1)) ∧
    dl (ac f t x σ).2.1 = dl σ.2.1 * mang f t (x + dl σ.1) (dl σ.2.1) ∧
    dl (ac f t x σ).2.2
      = dl σ.2.2 * mang f t (x + dl σ.1 + dl σ.2.1 + dl (-σ.1)) (dl σ.2.2) := by
  obtain ⟨a1, a2, a3, a4⟩ := Sg_le hσ
  have b1 := mang_le hf t x (dl_nonneg _) a1
  have b2 := mang_le hf t (x + dl σ.1 + dl σ.2.1) (dl_nonneg _) a2
  have p1 := mang_pos hf t x (dl σ.1)
  have p2 := mang_pos hf t (x + dl σ.1 + dl σ.2.1) (dl (-σ.1))
  refine ⟨?_, ?_, dl_kg (mang_pos hf _ _ _) (mang_le hf _ _ (dl_nonneg _) a3),
    dl_kg (mang_pos hf _ _ _) (mang_le hf _ _ (dl_nonneg _) a4)⟩
  · rcases le_total 0 σ.1 with h | h
    · have e : (ac f t x σ).1 = kg σ.1 (mang f t x (dl σ.1)) := by
        simp only [ac]; rw [kg_nonpos (neg_nonpos.2 h)]; ring
      rw [e, dl_kg p1 b1]
    · have e : (ac f t x σ).1
          = -kg (-σ.1) (mang f t (x + dl σ.1 + dl σ.2.1) (dl (-σ.1))) := by
        simp only [ac]; rw [kg_nonpos h]; ring
      rw [e, dl_nonpos (neg_nonpos.2 (kg_nonneg (neg_nonneg.2 h) p2 b2)), dl_nonpos h, zero_mul]
  · rcases le_total 0 σ.1 with h | h
    · have e : (ac f t x σ).1 = kg σ.1 (mang f t x (dl σ.1)) := by
        simp only [ac]; rw [kg_nonpos (neg_nonpos.2 h)]; ring
      rw [e, dl_nonpos (neg_nonpos.2 (kg_nonneg h p1 b1)), dl_nonpos (neg_nonpos.2 h), zero_mul]
    · have e : -(ac f t x σ).1
          = kg (-σ.1) (mang f t (x + dl σ.1 + dl σ.2.1) (dl (-σ.1))) := by
        simp only [ac]; rw [kg_nonpos h]; ring
      rw [e, dl_kg p2 b2]

lemma ac_Sg {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) {σ : ℝ × ℝ × ℝ} (hσ : Sg σ) :
    Sg (ac f t x σ) := by
  obtain ⟨g1, g2, g3, g4⟩ := ac_gaps hf t x hσ
  obtain ⟨-, -, a3, a4⟩ := Sg_le hσ
  refine ⟨kg_nonneg hσ.1 (mang_pos hf _ _ _) (mang_le hf _ _ (dl_nonneg _) a3),
    kg_nonneg hσ.2.1 (mang_pos hf _ _ _) (mang_le hf _ _ (dl_nonneg _) a4), ?_⟩
  rw [g1, g2, g3, g4]
  have := mang_total hf t x (dl σ.1) (dl σ.2.1) (dl (-σ.1)) (dl σ.2.2) (by linarith [hσ.2.2])
  linarith

lemma ac_tr {F : ℝ → Equiv.Perm (Sphere 1)} {f : ℝ × ℝ → ℂ} (hf : Good f)
    (hFf : ∀ t x, f (t, x) = toC (F t (pt x))) (t x x' : ℝ) {σ : ℝ × ℝ × ℝ} (hσ : Sg σ)
    (hx' : ee x' = f (t, x)) : (F t) '' tr x σ = tr x' (ac f t x σ) := by
  obtain ⟨g1, g2, g3, -⟩ := ac_gaps hf t x hσ
  have key : ∀ y y' d, ee y' = f (t, y) → ee (y' + d * mang f t y d) = f (t, y + d) := by
    intro y y' d h
    rw [ee_add, h, f_shift hf.1 hf.2.1]; rfl
  have hpt : ∀ y y', ee y' = f (t, y) → F t (pt y) = pt y' := fun y y' h =>
    toC_inj (by rw [toC_pt, h, hFf])
  have e1 := key _ _ (dl σ.1) hx'
  have e2 := key _ _ (dl σ.2.1) e1
  have e3 := key _ _ (dl (-σ.1)) e2
  simp only [tr, image_insert_eq, image_singleton]
  rw [g1, g2, g3, hpt _ _ hx', hpt _ _ e1, hpt _ _ e2, hpt _ _ e3]

lemma ac_contDiffAt {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) {σ : ℝ × ℝ × ℝ} (hσ : Sg σ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => ac f q.1 q.2.1 q.2.2) (t, x, σ) := by
  obtain ⟨a1, a2, a3, a4⟩ := Sg_le hσ
  have hm := mang_contDiff hf.1
  have ct : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.1) := contDiff_fst
  have cx : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.1) := contDiff_fst.comp contDiff_snd
  have cs : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have c2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => q.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have ds := dl_contDiff.comp cs
  have dn := dl_contDiff.comp cs.neg
  have d1 := dl_contDiff.comp c1
  have d2 := dl_contDiff.comp c2
  have step : ∀ (S X : ℝ × ℝ × (ℝ × ℝ × ℝ) → ℝ), ContDiff ℝ ∞ S → ContDiff ℝ ∞ X →
      dl (S (t, x, σ)) ≤ 1 →
      ContDiffAt ℝ ∞ (fun q => kg (S q) (mang f q.1 (X q) (dl (S q)))) (t, x, σ) := by
    intro S X hS hX h1
    have hM : ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => mang f q.1 (X q) (dl (S q))) :=
      hm.comp (ct.prodMk (hX.prodMk (dl_contDiff.comp hS)))
    exact (kg_contDiffAt (mang_pos hf t (X (t, x, σ)) (dl (S (t, x, σ))))
      (mang_le hf _ _ (dl_nonneg _) h1)).comp (t, x, σ) (hS.prodMk hM).contDiffAt
  exact (((step _ _ cs cx a1).sub (step _ _ cs.neg ((cx.add ds).add d1) a2)).sub cs.contDiffAt).prodMk
    ((step _ _ c1 (cx.add ds) a3).prodMk (step _ _ c2 (((cx.add ds).add d1).add dn) a4))

end M497847
end Part11

section Part12
/-! Part 12: subsets with at most three points against `ℂ² ∖ 0` modulo weighted scaling. -/
namespace M497847.Bij
open Real Set
open scoped ContDiff
open OMA.S_mo_497847

lemma TR (s a b : ℝ) : (√48 * (s * a * b * √(s ^ 2 + a ^ 2 + b ^ 2))) ^ 2
    = 3 * (2 * ((a ^ 2 + b ^ 2) ^ 2 * (s ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + b ^ 2) ^ 2 * (s ^ 2 + a ^ 2) ^ 2
        + (s ^ 2 + a ^ 2) ^ 2 * (a ^ 2 + b ^ 2) ^ 2)
      - (((a ^ 2 + b ^ 2) ^ 2) ^ 2 + ((s ^ 2 + b ^ 2) ^ 2) ^ 2 + ((s ^ 2 + a ^ 2) ^ 2) ^ 2)) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring

lemma Sg_pos {s a b : ℝ} (h : Sg (s, a, b)) : 0 < s ^ 2 + a ^ 2 + b ^ 2 := by
  by_contra hn
  have hs : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg a, sq_nonneg b]
  have ha : a = 0 := by nlinarith [sq_nonneg s, sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg s, sq_nonneg a, sq_nonneg b]
  subst hs ha hb
  have := h.2.2
  simp [dl_nonpos le_rfl] at this

/-- denominator of `TT` -/
noncomputable def Nd (s a b : ℝ) : ℝ := (a ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + a ^ 2) ^ 2
  + √48 * (s * a * b * √(s ^ 2 + a ^ 2 + b ^ 2))

lemma Nd_pos {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) : 0 < Nd s a b := by
  have h0 := Sg_pos h
  have ha : 0 ≤ a := h.1
  have hb : 0 ≤ b := h.2.1
  have h1 : Nd s a b = (s ^ 2 + a ^ 2 + b ^ 2) ^ 2 + (s ^ 2) ^ 2 + (a ^ 2) ^ 2 + (b ^ 2) ^ 2
      + √48 * (s * a * b * √(s ^ 2 + a ^ 2 + b ^ 2)) := by unfold Nd; ring
  rw [h1]; positivity

lemma TT_sides {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) : ∃ c : ℝ, 0 < c ∧
    ‖TT (s, a, b) - v0‖ = c * (a ^ 2 + b ^ 2) ∧ ‖TT (s, a, b) - v1‖ = c * (s ^ 2 + b ^ 2) ∧
    ‖TT (s, a, b) - v2‖ = c * (s ^ 2 + a ^ 2) := by
  have hN := Nd_pos h hs
  have h0 := Tx_side0 hN.ne' (TR s a b)
  have h1 := Tx_side1 hN.ne' (TR s a b)
  have h2 := Tx_side2 hN.ne' (TR s a b)
  refine ⟨√(6 / Nd s a b), by positivity, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine h0.trans ?_; unfold Nd; ring
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine h1.trans ?_; unfold Nd; ring
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine h2.trans ?_; unfold Nd; ring

lemma TT_normsq {s a b : ℝ} (hN : Nd s a b ≠ 0) :
    ‖TT (s, a, b)‖ ^ 2 = 1 - 2 * (√48 * (s * a * b * √(s ^ 2 + a ^ 2 + b ^ 2))) / Nd s a b := by
  have gen : ∀ M R : ℝ, M + R ≠ 0 → (M - R) / (M + R) = 1 - 2 * R / (M + R) := by
    intro M R h; field_simp; ring
  exact (Tx_norm hN (TR s a b)).trans (gen _ _ hN)

lemma TT_norm_le {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) : ‖TT (s, a, b)‖ ≤ 1 := by
  have hN := Nd_pos h hs
  have ha : 0 ≤ a := h.1
  have hb : 0 ≤ b := h.2.1
  have h1 := TT_normsq hN.ne'
  have h2 : 0 ≤ 2 * (√48 * (s * a * b * √(s ^ 2 + a ^ 2 + b ^ 2))) / Nd s a b := by positivity
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)

lemma TT_norm_one_iff {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) :
    ‖TT (s, a, b)‖ = 1 ↔ s = 0 ∨ a = 0 ∨ b = 0 := by
  have hN := Nd_pos h hs
  have h0 := Sg_pos h
  have h1 := TT_normsq hN.ne'
  have h3 : √(s ^ 2 + a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have h4 : √(48 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h2
    rw [h2] at h1
    have h5 : 2 * (√48 * (s * a * b * √(s ^ 2 + a ^ 2 + b ^ 2))) / Nd s a b = 0 := by linarith
    simpa [hN.ne', h3, h4, or_assoc] using h5
  · intro h2
    have h5 : s * a * b = 0 := by rcases h2 with h | h | h <;> simp [h]
    rw [h5] at h1
    have h6 : ‖TT (s, a, b)‖ ^ 2 = 1 := by rw [h1]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h6

lemma TT_sw {s a b : ℝ} (hT : TT (s, a, b) ≠ 0) : TT (-s, b, a) = (TT (s, a, b))⁻¹ := by
  have hN : Nd s a b ≠ 0 := by
    intro h
    apply hT
    unfold Nd at h
    simp only [TT, Tx, h]; simp
  have h1 := Tx_norm hN (TR s a b)
  set R := √48 * (s * a * b * √(s ^ 2 + a ^ 2 + b ^ 2)) with hR
  set M := (a ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + a ^ 2) ^ 2 with hM
  have h2 : ‖TT (s, a, b)‖ ^ 2 = (M - R) / (M + R) := h1
  have hN' : M + R ≠ 0 := hN
  have h3 : M - R ≠ 0 := by
    intro h; rw [h, zero_div] at h2
    exact hT (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h2))
  have e1 : TT (s, a, b) = ((-2 / (M + R) : ℝ) : ℂ)
      * cen ((a ^ 2 + b ^ 2) ^ 2) ((s ^ 2 + b ^ 2) ^ 2) ((s ^ 2 + a ^ 2) ^ 2) := rfl
  have e2 : TT (-s, b, a) = ((-2 / (M - R) : ℝ) : ℂ)
      * (starRingEnd ℂ) (cen ((a ^ 2 + b ^ 2) ^ 2) ((s ^ 2 + b ^ 2) ^ 2) ((s ^ 2 + a ^ 2) ^ 2)) := by
    have e3 : (starRingEnd ℂ) (cen ((a ^ 2 + b ^ 2) ^ 2) ((s ^ 2 + b ^ 2) ^ 2) ((s ^ 2 + a ^ 2) ^ 2))
        = cen ((a ^ 2 + b ^ 2) ^ 2) ((s ^ 2 + a ^ 2) ^ 2) ((s ^ 2 + b ^ 2) ^ 2) := by
      apply Complex.ext
      · rw [Complex.conj_re, cen_re, cen_re]; ring
      · rw [Complex.conj_im, cen_im, cen_im]; ring
    rw [e3]
    simp only [TT, Tx]
    rw [show (b ^ 2 + a ^ 2) ^ 2 + ((-s) ^ 2 + a ^ 2) ^ 2 + ((-s) ^ 2 + b ^ 2) ^ 2
        + √48 * (-s * b * a * √((-s) ^ 2 + b ^ 2 + a ^ 2)) = M - R by
      rw [show (-s) ^ 2 + b ^ 2 + a ^ 2 = s ^ 2 + a ^ 2 + b ^ 2 by ring, hM, hR]; ring]
    rw [neg_sq, add_comm (b ^ 2) (a ^ 2)]
  have e4 : TT (-s, b, a) = (((M + R) / (M - R) : ℝ) : ℂ) * (starRingEnd ℂ) (TT (s, a, b)) := by
    rw [e2, e1, map_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; field_simp
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h2, e4, inv_div, mul_comm]

lemma sw_eq (s a b : ℝ) : sw (s, a, b) = (-s, b, a) := rfl

/-- every point of the closed disc is a `TT σ` -/
lemma TT_surj {T : ℂ} (hT : ‖T‖ ≤ 1) : ∃ s a b : ℝ, 0 ≤ s ∧ Sg (s, a, b) ∧ TT (s, a, b) = T := by
  set d0 := ‖T - v0‖ with hd0
  set d1 := ‖T - v1‖ with hd1
  set d2 := ‖T - v2‖ with hd2
  have p0 : 0 ≤ d1 + d2 - d0 := pt0 T
  have p1 : 0 ≤ d2 + d0 - d1 := pt1 T
  have p2 : 0 ≤ d0 + d1 - d2 := pt2 T
  have hsum : 0 < d0 + d1 + d2 := by
    have h1 : 0 < d0 ^ 2 + d1 ^ 2 + d2 ^ 2 := by rw [hd0, hd1, hd2, sum_norms]; positivity
    by_contra hn
    have a0 : 0 ≤ d0 := norm_nonneg _
    have a1 : 0 ≤ d1 := norm_nonneg _
    have a2 : 0 ≤ d2 := norm_nonneg _
    have b0 : d0 = 0 := by linarith
    have b1 : d1 = 0 := by linarith
    have b2 : d2 = 0 := by linarith
    rw [b0, b1, b2] at h1; norm_num at h1
  have hl : 0 < √(d1 + d2 - d0) + √(d2 + d0 - d1) + √(d0 + d1 - d2) := by
    by_contra hn
    have a0 := Real.sqrt_nonneg (d1 + d2 - d0)
    have a1 := Real.sqrt_nonneg (d2 + d0 - d1)
    have a2 := Real.sqrt_nonneg (d0 + d1 - d2)
    have b0 := (Real.sqrt_eq_zero p0).1 (by linarith)
    have b1 := (Real.sqrt_eq_zero p1).1 (by linarith)
    have b2 := (Real.sqrt_eq_zero p2).1 (by linarith)
    linarith
  obtain ⟨x, ⟨hx, hx1⟩, -⟩ := exists_lam
    (l := (√(d1 + d2 - d0), √(d2 + d0 - d1), √(d0 + d1 - d2)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hl
  have hs : 0 ≤ x * √(d1 + d2 - d0) := by positivity
  refine ⟨x * √(d1 + d2 - d0), x * √(d2 + d0 - d1), x * √(d0 + d1 - d2), hs,
    ⟨by positivity, by positivity, ?_⟩, ?_⟩
  · simp only [tot] at hx1
    simp only
    rw [dl_nonpos (by linarith : -(x * √(d1 + d2 - d0)) ≤ 0)]; linarith
  · have q0 : (x * √(d1 + d2 - d0)) ^ 2 = x ^ 2 * (d1 + d2 - d0) := by rw [mul_pow, Real.sq_sqrt p0]
    have q1 : (x * √(d2 + d0 - d1)) ^ 2 = x ^ 2 * (d2 + d0 - d1) := by rw [mul_pow, Real.sq_sqrt p1]
    have q2 : (x * √(d0 + d1 - d2)) ^ 2 = x ^ 2 * (d0 + d1 - d2) := by rw [mul_pow, Real.sq_sqrt p2]
    have hR : √48 * (x * √(d1 + d2 - d0) * (x * √(d2 + d0 - d1)) * (x * √(d0 + d1 - d2)) *
        √((x * √(d1 + d2 - d0)) ^ 2 + (x * √(d2 + d0 - d1)) ^ 2 + (x * √(d0 + d1 - d2)) ^ 2))
        = 3 * (4 * x ^ 4) * (1 - ‖T‖ ^ 2) := by
      have hT2 : 0 ≤ 1 - ‖T‖ ^ 2 := by
        have := (sq_le_one_iff₀ (norm_nonneg T)).2 hT; linarith
      refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
      have hh := heron_norm T
      rw [← hd0, ← hd1, ← hd2] at hh
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
        q0, q1, q2]
      linear_combination (48 * x ^ 8) * hh
    simp only [TT]
    rw [hR, q0, q1, q2]
    have := Tx_of_sides T (c := 4 * x ^ 4) (by positivity)
    rw [← hd0, ← hd1, ← hd2] at this
    refine Eq.trans ?_ this
    congr 1 <;> ring

lemma TT_unique {s a b s' a' b' : ℝ} (h : Sg (s, a, b)) (h' : Sg (s', a', b')) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (e : TT (s, a, b) = TT (s', a', b')) : s = s' ∧ a = a' ∧ b = b' := by
  obtain ⟨c, hc, c0, c1, c2⟩ := TT_sides h hs
  obtain ⟨c', hc', c0', c1', c2'⟩ := TT_sides h' hs'
  rw [e, c0'] at c0; rw [e, c1'] at c1; rw [e, c2'] at c2
  have ha : 0 ≤ a := h.1
  have hb : 0 ≤ b := h.2.1
  have ha' : 0 ≤ a' := h'.1
  have hb' : 0 ≤ b' := h'.2.1
  set q := √(c / c') with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q ^ 2 = c / c' := Real.sq_sqrt (by positivity)
  have key : ∀ y y' : ℝ, 0 ≤ y → 0 ≤ y' → c' * y' ^ 2 = c * y ^ 2 → y' = q * y := by
    intro y y' hy hy' hyy
    refine (sq_eq_sq₀ hy' (by positivity)).1 ?_
    rw [mul_pow, hq2]; field_simp; linarith
  have e0 := key s s' hs hs' (by linarith)
  have e1 := key a a' ha ha' (by linarith)
  have e2 := key b b' hb hb' (by linarith)
  have t1 : tot (s, a, b) 1 = 1 := by
    have := h.2.2
    simp only [dl_nonpos (by linarith : -s ≤ 0)] at this
    simp only [tot, one_mul]; linarith
  have t2 : tot (s, a, b) q = 1 := by
    have := h'.2.2
    simp only [dl_nonpos (by linarith : -s' ≤ 0)] at this
    simp only [tot, ← e0, ← e1, ← e2]; linarith
  have hp : 0 < s + a + b := by
    have := Sg_pos h
    by_contra hn
    have b0 : s = 0 := by linarith
    have b1 : a = 0 := by linarith
    have b2 : b = 0 := by linarith
    rw [b0, b1, b2] at this; norm_num at this
  have q1 : q = 1 := by
    rcases lt_trichotomy q 1 with g | g | g
    · have := tot_strictMono (l := (s, a, b)) hs ha hb hp hq0.le g; linarith
    · exact g
    · have := tot_strictMono (l := (s, a, b)) hs ha hb hp zero_le_one g; linarith
  rw [q1, one_mul] at e0 e1 e2
  exact ⟨e0.symm, e1.symm, e2.symm⟩

/-! rotation of the labels -/

lemma v2_eq : v2 = ee (1 / 3) := by
  have h : 2 * π * (1 / 3) = π - π / 3 := by ring
  apply Complex.ext
  · rw [ee_re, h, cos_pi_sub, cos_pi_div_three]; simp [v2]; norm_num
  · rw [ee_im, h, sin_pi_sub, sin_pi_div_three]; simp [v2]

lemma conj_ee (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  apply Complex.ext
  · rw [Complex.conj_re, ee_re, ee_re, mul_neg, cos_neg]
  · rw [Complex.conj_im, ee_im, ee_im, mul_neg, sin_neg]

lemma ee_shift {p q : ℝ} (h : p = q - 1) : ee p = ee q :=
  ee_eq_iff.2 ⟨-1, by push_cast; linarith⟩

lemma v2_cube : v2 ^ 3 = 1 := by
  rw [v2_eq, pow_succ, pow_two, ← ee_add, ← ee_add, show (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = 1 by norm_num,
    ee_one]

lemma v2_ne : v2 ≠ 0 := by rw [v2_eq]; exact ee_ne _

lemma v2_quad : v2 * (1 + v2) = -1 := by
  have h : (v2 - 1) * (v2 * (1 + v2) + 1) = 0 := by linear_combination v2_cube
  have h1 : v2 - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [v2] at this; norm_num at this
  linear_combination (mul_eq_zero.1 h).resolve_left h1

lemma Vv_rot (T : ℂ) {u g1 g2 : ℝ} (h : u + g1 + g2 = 1) : Vv (v2 * T) g1 g2 u = Vv T u g1 g2 := by
  have h1 : ee (-(1 / 3)) * ee (-2 * ((2 * g1 + g2) / 3)) * ee g1
      = ee (-2 * ((2 * u + g1) / 3)) * ee (2 * u + g1) := by
    rw [← ee_add, ← ee_add, ← ee_add]; exact ee_shift (by linear_combination (-2 / 3 : ℝ) * h)
  have h2 : ee (-(1 / 3)) * ee (-2 * ((2 * g1 + g2) / 3)) * ee (2 * g1 + g2)
      = ee (-2 * ((2 * u + g1) / 3)) * ee (u + g1) := by
    rw [← ee_add, ← ee_add, ← ee_add]; exact (ee_eq_iff.2 ⟨0, by push_cast; linear_combination (1 / 3 : ℝ) * h⟩)
  have h3 : ee (-(1 / 3)) * ee (-2 * ((2 * g1 + g2) / 3)) * ee (g1 + g2)
      = ee (-2 * ((2 * u + g1) / 3)) * ee u := by
    rw [← ee_add, ← ee_add, ← ee_add]; exact (ee_eq_iff.2 ⟨0, by push_cast; linear_combination (1 / 3 : ℝ) * h⟩)
  unfold Vv
  rw [map_mul, v2_eq, conj_ee]
  linear_combination ((starRingEnd ℂ) T * g1) * h1 + ((starRingEnd ℂ) T * g2) * h2
    + ((starRingEnd ℂ) T * u) * h3

lemma kk_rot (T : ℂ) {u g1 g2 : ℝ} (h : u + g1 + g2 = 1) : kk (v2 * T) g1 g2 u = kk T u g1 g2 := by
  rw [kk, kk, Vv_rot T h, show g1 * g2 * u = u * g1 * g2 by ring]

lemma cen_rot (x0 x1 x2 : ℝ) : cen x1 x2 x0 = v2 * cen x0 x1 x2 := by
  apply Complex.ext
  · rw [cen_re, Complex.mul_re, cen_re, cen_im]; simp only [v2]
    linear_combination ((x2 - x1) / 4) * sq3
  · rw [cen_im, Complex.mul_im, cen_re, cen_im]; simp only [v2]; ring

lemma TT_rot (s a b : ℝ) : TT (a, b, s) = v2 * TT (s, a, b) := by
  simp only [TT, Tx]
  rw [show b ^ 2 + s ^ 2 = s ^ 2 + b ^ 2 by ring, show a ^ 2 + s ^ 2 = s ^ 2 + a ^ 2 by ring,
    show a ^ 2 + b ^ 2 + s ^ 2 = s ^ 2 + a ^ 2 + b ^ 2 by ring,
    cen_rot ((a ^ 2 + b ^ 2) ^ 2), show a * b * s = s * a * b by ring,
    show (s ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + a ^ 2) ^ 2 + (a ^ 2 + b ^ 2) ^ 2
      = (a ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + b ^ 2) ^ 2 + (s ^ 2 + a ^ 2) ^ 2 by ring]
  ring

lemma Sg_sum {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) : dl s + dl a + dl b = 1 := by
  have := h.2.2
  simp only [dl_nonpos (by linarith : -s ≤ 0)] at this
  linarith

lemma Sg_rot {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) : Sg (a, b, s) := by
  have ha : 0 ≤ a := h.1
  refine ⟨h.2.1, hs, ?_⟩
  simp only [dl_nonpos (by linarith : -a ≤ 0)]
  linarith [Sg_sum h hs]

/-- the phase of `A` -/
noncomputable def AA (x : ℝ) (σ : ℝ × ℝ × ℝ) : ℂ := ee x * BB σ

lemma BB_pos {s a b : ℝ} (hs : 0 ≤ s) : BB (s, a, b) = bt (TT (s, a, b)) (dl s) (dl a) (dl b) :=
  if_pos hs

lemma AA_rot {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) (x : ℝ) :
    AA (x + dl s) (a, b, s) = v2 * AA x (s, a, b) := by
  have ha : 0 ≤ a := h.1
  have h1 := Sg_sum h hs
  rw [AA, AA, BB_pos hs, BB_pos ha, bt, bt, TT_rot, kk_rot _ h1, v2_eq, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← ee_add, ← ee_add, ← ee_add]
  congr 2
  linear_combination (1 / 3 : ℝ) * h1

lemma HZ_eq (x : ℝ) (σ : ℝ × ℝ × ℝ) : HZ (ee x) σ = Th (AA x σ, TT σ) := rfl

lemma HZ_rot {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) (x : ℝ) :
    HZ (ee (x + dl s)) (a, b, s) = HZ (ee x) (s, a, b) := by
  rw [HZ_eq, HZ_eq, AA_rot h hs, TT_rot, Th_rot _ _ v2_cube]

lemma pt_congr {x y : ℝ} (n : ℤ) (h : x = y + n) : pt x = pt y := pt_eq_iff.2 (ee_eq_iff.2 ⟨n, h⟩)

lemma tr_pos {s : ℝ} (hs : 0 ≤ s) (x a b : ℝ) :
    tr x (s, a, b) = {pt x, pt (x + dl s), pt (x + dl s + dl a)} := by
  simp only [tr, dl_nonpos (by linarith : -s ≤ 0), add_zero, pair_eq_singleton]

lemma tr_rot {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) (x : ℝ) :
    tr (x + dl s) (a, b, s) = tr x (s, a, b) := by
  rw [tr_pos hs, tr_pos h.1, pt_congr (x := x + dl s + dl a + dl b) (y := x) 1
    (by push_cast; linarith [Sg_sum h hs])]
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-! crossing the Moebius band -/

lemma phs_mul (z w : ℂ) : phs z * phs w = phs (z * w) := by
  simp only [phs, norm_mul, Complex.ofReal_mul]; rw [div_mul_div_comm]
lemma phs_norm {z : ℂ} (h : z ≠ 0) : ‖phs z‖ = 1 := by
  rw [phs, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
lemma phs_unit {z : ℂ} (h : ‖z‖ = 1) : phs z = z := by simp [phs, h]
lemma phs_pos {r : ℝ} (h : 0 < r) : phs (r : ℂ) = 1 := by
  rw [phs, Complex.norm_real, Real.norm_of_nonneg h.le, div_self (Complex.ofReal_ne_zero.2 h.ne')]

lemma conj_unit {z : ℂ} (h : ‖z‖ = 1) : z * (starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num

lemma phs_half {V : ℂ} (h : ‖V‖ = 1) (h1 : 1 + V ≠ 0) : phs (1 + V) ^ 2 = V := by
  have h2 : ((‖1 + V‖ : ℝ) : ℂ) ^ 2 = (1 + V) * (1 + (starRingEnd ℂ) V) := by
    have := Complex.mul_conj (1 + V)
    rw [Complex.normSq_eq_norm_sq, map_add, map_one] at this
    rw [this]; push_cast; ring
  have h3 : ((‖1 + V‖ : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1))
  rw [phs, div_pow, div_eq_iff h3, h2]
  linear_combination (-(1 + V)) * conj_unit h

lemma dot_gt {tx ty ex ey : ℝ} (h1 : tx ^ 2 + ty ^ 2 = 1) (h2 : ex ^ 2 + ey ^ 2 = 1)
    (h3 : 1 / 2 ≤ tx) (h4 : 1 / 2 ≤ ex) (h5 : 0 ≤ ty * ey) (h6 : tx = 1 → ex ≠ 1 / 2)
    (h7 : ex = 1 → tx ≠ 1 / 2) : 1 / 2 < tx * ex + ty * ey := by
  have key : ∀ p q r s : ℝ, p ^ 2 + q ^ 2 = 1 → r ^ 2 + s ^ 2 = 1 → 1 / 2 ≤ p → 1 / 2 ≤ r →
      0 ≤ q * s → (p = 1 → r ≠ 1 / 2) → r ≤ p → 1 / 2 < p * r + q * s := by
    intro p q r s h1 h2 h3 h4 h5 h6 h7
    have a1 : q ^ 2 ≤ s ^ 2 := by nlinarith
    have a2 : q ^ 2 ≤ q * s := by
      refine abs_le_of_sq_le_sq' ?_ h5 |>.2
      nlinarith [sq_nonneg q, sq_nonneg s, mul_le_mul_of_nonneg_left a1 (sq_nonneg q)]
    have a3 : p ≤ 1 := by nlinarith [sq_nonneg q]
    rcases a3.eq_or_lt with a4 | a4
    · have := h6 a4
      have : 1 / 2 < r := lt_of_le_of_ne h4 (Ne.symm this)
      rw [a4]; nlinarith
    · nlinarith
  rcases le_total ex tx with h | h
  · exact key _ _ _ _ h1 h2 h3 h4 h5 h6 h
  · have := key ex ey tx ty h2 h1 h4 h3 (by linarith) h7 h
    linarith

lemma arc_key {a b : ℝ} (h : Sg (0, a, b)) :
    1 / 2 < (v2 * ((starRingEnd ℂ) (TT (0, a, b)) * ee (dl a / 3))).re := by
  have ha : 0 ≤ a := h.1
  have hb : 0 ≤ b := h.2.1
  have hsum := Sg_sum h le_rfl
  rw [dl_nonpos le_rfl, zero_add] at hsum
  have hab := Sg_pos h
  have hM : 0 < 2 * (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2) := by
    have : 2 * (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2) = (0 ^ 2 + a ^ 2 + b ^ 2) ^ 2 + a ^ 4 + b ^ 4 := by ring
    rw [this]; positivity
  have hTn : ‖TT (0, a, b)‖ = 1 := (TT_norm_one_iff h le_rfl).2 (Or.inl rfl)
  set tx := (a ^ 4 + b ^ 4 + 4 * a ^ 2 * b ^ 2) / (2 * (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2)) with htx
  set ty := √3 * (a ^ 4 - b ^ 4) / (2 * (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2)) with hty
  have hN : (a ^ 2 + b ^ 2) ^ 2 + (0 ^ 2 + b ^ 2) ^ 2 + (0 ^ 2 + a ^ 2) ^ 2
        + √48 * (0 * a * b * √(0 ^ 2 + a ^ 2 + b ^ 2)) = 2 * (a ^ 4 + b ^ 4 + a ^ 2 * b ^ 2) := by
    ring
  have hre : (TT (0, a, b)).re = -tx := by
    simp only [TT, Tx]
    rw [Complex.re_ofReal_mul, cen_re, hN, htx]; field_simp; ring
  have him : (TT (0, a, b)).im = -ty := by
    simp only [TT, Tx]
    rw [Complex.im_ofReal_mul, cen_im, hN, hty]; field_simp; ring
  have h1 : tx ^ 2 + ty ^ 2 = 1 := by
    have := nsq (TT (0, a, b)); rw [hTn, hre, him] at this; linarith
  set d := dl a with hd
  set φ := 2 * π * (d / 3 - 1 / 6) with hφ
  have hd0 : 0 ≤ d := dl_nonneg a
  have hd1 : d ≤ 1 := by linarith [dl_nonneg b]
  have hπ := Real.pi_pos
  have hφ1 : |φ| ≤ π / 3 := by
    rw [abs_le, hφ]; constructor <;> nlinarith
  have h4 : 1 / 2 ≤ cos φ := by
    rw [← cos_pi_div_three, ← cos_abs φ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hφ1
  have h3 : 1 / 2 ≤ tx := by
    rw [htx, le_div_iff₀ hM]; nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  have h5 : 0 ≤ ty * sin φ := by
    rcases le_total b a with g | g
    · have g1 : dl b ≤ dl a := dl_mono g
      refine mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (by linarith [pow_le_pow_left₀ hb g 4])) hM.le) (sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
      · rw [hφ]; exact mul_nonneg (by positivity) (by linarith)
      · linarith [(abs_le.1 hφ1).2]
    · have g1 : dl a ≤ dl b := dl_mono g
      refine mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
          (by linarith [pow_le_pow_left₀ ha g 4])) hM.le) (sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
      · rw [hφ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      · linarith [(abs_le.1 hφ1).1]
  have e1 : tx = 1 ↔ a = b := by
    rw [htx, div_eq_one_iff_eq hM.ne']
    constructor
    · intro g
      have : (a ^ 2 - b ^ 2) ^ 2 = 0 := by linear_combination (-1 : ℝ) * g
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      exact (sq_eq_sq₀ ha hb).1 (by linarith)
    · rintro rfl; ring
  have e2 : cos φ = 1 ↔ a = b := by
    rw [cos_eq_one_iff_of_lt_of_lt (by linarith [(abs_le.1 hφ1).1]) (by linarith [(abs_le.1 hφ1).2])]
    constructor
    · intro g
      have : d / 3 - 1 / 6 = 0 := (mul_eq_zero.1 g).resolve_left (by positivity)
      exact dl_strictMonoOn.injOn ha hb (by linarith)
    · rintro rfl
      rw [hφ, show d = 1 / 2 by linarith]; norm_num
  have fin := dot_gt h1 (cos_sq_add_sin_sq φ) h3 h4 h5
    (fun g => by rw [e2.2 (e1.1 g)]; norm_num) (fun g => by rw [e1.2 (e2.1 g)]; norm_num)
  have e3 : v2 * ((starRingEnd ℂ) (TT (0, a, b)) * ee (d / 3))
      = (starRingEnd ℂ) (TT (0, a, b)) * ee (1 / 3 + d / 3) := by rw [v2_eq, ee_add]; ring
  have e4 : 2 * π * (1 / 3 + d / 3) = φ + π := by rw [hφ]; ring
  rw [e3, Complex.mul_re, Complex.conj_re, Complex.conj_im, ee_re, ee_im, e4, cos_add_pi, sin_add_pi,
    hre, him]
  linarith

lemma kk0 {T : ℂ} (hT : ‖T‖ = 1) {d d' : ℝ} (h : d + d' = 1) :
    kk T 0 d d' = 1 + (starRingEnd ℂ) T * ee (d / 3) := by
  have hc : (d : ℂ) + d' = 1 := by exact_mod_cast h
  have e : ee (-2 * (d / 3)) * ee d = ee (d / 3) := by rw [← ee_add]; congr 1; ring
  have hV : Vv T 0 d d' = (starRingEnd ℂ) T * ee (d / 3) := by
    simp only [Vv, mul_zero, zero_add, Complex.ofReal_zero, zero_mul]
    linear_combination ((starRingEnd ℂ) T * (d + d')) * e + (starRingEnd ℂ) T * ee (d / 3) * hc
  have hn : ‖Vv T 0 d d'‖ = 1 := by rw [hV, norm_mul, RCLike.norm_conj, hT, ee_norm, one_mul]
  rw [kk, hn, hV]; simp

/-- crossing the band at `s = 0` -/
lemma AA_sw0 {a b : ℝ} (h : Sg (0, a, b)) (x : ℝ) :
    AA (x + dl a) (0, b, a) = AA x (0, a, b) * TT (0, a, b) ∧
      kk (TT (0, a, b)) (dl 0) (dl a) (dl b) ≠ 0 := by
  have hsum := Sg_sum h le_rfl
  have hTn : ‖TT (0, a, b)‖ = 1 := (TT_norm_one_iff h le_rfl).2 (Or.inl rfl)
  have hkey := arc_key h
  have hT0 : TT (0, a, b) ≠ 0 := by intro h; rw [h] at hTn; simp at hTn
  have hsw := TT_sw hT0
  rw [neg_zero] at hsw
  rw [AA, AA, BB_pos le_rfl, BB_pos le_rfl, hsw]
  rw [dl_nonpos le_rfl, zero_add] at hsum
  rw [dl_nonpos le_rfl]
  set T := TT (0, a, b)
  set d := dl a
  set d' := dl b
  have hTT := conj_unit hTn
  have hinv : T⁻¹ = (starRingEnd ℂ) T := inv_eq_of_mul_eq_one_right hTT
  have hTn' : ‖(starRingEnd ℂ) T‖ = 1 := by rw [RCLike.norm_conj, hTn]
  rw [hinv, bt, bt, kk0 hTn hsum, kk0 hTn' (by linarith), Complex.conj_conj]
  set V := (starRingEnd ℂ) T * ee (d / 3) with hV
  set V' := T * ee (d' / 3) with hV'
  have hVn : ‖V‖ = 1 := by rw [hV, norm_mul, hTn', ee_norm, one_mul]
  have a1 : v2 * V' = (starRingEnd ℂ) (v2 * V) := by
    have : ee (1 / 3) * ee (d' / 3) = ee (-(1 / 3)) * ee (-(d / 3)) := by
      rw [← ee_add, ← ee_add]
      exact (ee_shift (by linear_combination (-1 / 3 : ℝ) * hsum)).symm
    rw [map_mul, hV, map_mul, Complex.conj_conj, v2_eq, conj_ee, conj_ee, hV']
    linear_combination T * this
  have a2 : V * V' = v2 := by
    have : ee (d / 3) * ee (d' / 3) = ee (1 / 3) := by
      rw [← ee_add]; congr 1; linear_combination (1 / 3 : ℝ) * hsum
    rw [v2_eq, hV, hV']
    linear_combination (T * (starRingEnd ℂ) T) * this + ee (1 / 3) * hTT
  have a3 := Complex.add_conj (v2 * V)
  have hP : v2 * ((1 + V) * (1 + V')) = ((2 * (v2 * V).re - 1 : ℝ) : ℂ) := by
    push_cast at a3 ⊢
    linear_combination v2_quad + a3 + a1 + v2 * a2
  have hr : 0 < 2 * (v2 * V).re - 1 := by linarith
  have hne : 1 + V ≠ 0 := by
    intro g
    rw [g, zero_mul, mul_zero] at hP
    exact hr.ne (by exact_mod_cast hP)
  refine ⟨?_, hne⟩
  have hX2 := phs_half hVn hne
  have hX0 : phs (1 + V) ≠ 0 := by
    intro g; have := phs_norm hne; rw [g] at this; simp at this
  have hXY : v2 * (phs (1 + V) * phs (1 + V')) = 1 := by
    have : phs v2 = v2 := phs_unit (by rw [v2_eq, ee_norm])
    rw [← this, phs_mul, phs_mul, hP, phs_pos hr]
  set X := phs (1 + V)
  set Y := phs (1 + V')
  have h5 : ee (x + d) * ee ((2 * 0 + d') / 3) = ee x * ee (2 * d / 3) * v2 := by
    rw [v2_eq, ← ee_add, ← ee_add, ← ee_add]; congr 1; linear_combination (1 / 3 : ℝ) * hsum
  have h6 : ee ((2 * 0 + d) / 3) * ee (d / 3) = ee (2 * d / 3) := by
    rw [← ee_add]; congr 1; ring
  apply mul_left_cancel₀ hX0
  linear_combination (X * Y) * h5 + (ee x * ee (2 * d / 3)) * hXY
    - (ee x * ee ((2 * 0 + d) / 3) * T) * hX2 - ee x * h6
    - (ee x * ee ((2 * 0 + d) / 3) * ee (d / 3)) * hTT

lemma kk_ne {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) :
    kk (TT (s, a, b)) (dl s) (dl a) (dl b) ≠ 0 := by
  have ha : 0 ≤ a := h.1
  have hb : 0 ≤ b := h.2.1
  have h1 := Sg_rot h hs
  have h2 := Sg_rot h1 ha
  have k1 : kk (TT (a, b, s)) (dl a) (dl b) (dl s) = kk (TT (s, a, b)) (dl s) (dl a) (dl b) := by
    rw [TT_rot, kk_rot _ (Sg_sum h hs)]
  have k2 : kk (TT (b, s, a)) (dl b) (dl s) (dl a) = kk (TT (a, b, s)) (dl a) (dl b) (dl s) := by
    rw [TT_rot a b s, kk_rot _ (Sg_sum h1 ha)]
  rcases hs.eq_or_lt with g | g
  · subst g; exact (AA_sw0 h 0).2
  rcases ha.eq_or_lt with g1 | g1
  · subst g1; rw [← k1]; exact (AA_sw0 h1 0).2
  rcases hb.eq_or_lt with g2 | g2
  · subst g2; rw [← k1, ← k2]; exact (AA_sw0 h2 0).2
  intro h0
  have hG : 0 < dl s * dl a * dl b := mul_pos (mul_pos (dl_pos g) (dl_pos g1)) (dl_pos g2)
  set V := Vv (TT (s, a, b)) (dl s) (dl a) (dl b)
  have h3 : V = -((√(‖V‖ ^ 2 + (dl s * dl a * dl b) ^ 2) : ℝ) : ℂ) := by
    unfold kk at h0; linear_combination h0
  have h4 : ‖V‖ = √(‖V‖ ^ 2 + (dl s * dl a * dl b) ^ 2) := by
    conv_lhs => rw [h3]
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h5 : ‖V‖ ^ 2 = ‖V‖ ^ 2 + (dl s * dl a * dl b) ^ 2 := by
    conv_lhs => rw [h4]
    exact Real.sq_sqrt (by positivity)
  have := pow_pos hG 2
  linarith

lemma BB_norm {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) : ‖BB (s, a, b)‖ = 1 := by
  rw [BB_pos hs, bt, norm_mul, ee_norm, phs_norm (kk_ne h hs), one_mul]

lemma AA_norm {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) (x : ℝ) : ‖AA x (s, a, b)‖ = 1 := by
  rw [AA, norm_mul, ee_norm, BB_norm h hs, one_mul]

lemma ws_Th (c : ℝ) (A T : ℂ) : ws c (Th (A, T)) = Th (c * A, T) := by
  simp only [ws, Th, Prod.mk.injEq]; constructor <;> ring

lemma ws_ws (c d : ℝ) (p : ℂ × ℂ) : ws c (ws d p) = ws (c * d) p := by
  simp only [ws, Prod.mk.injEq]; push_cast; constructor <;> ring

lemma ws_one (p : ℂ × ℂ) : ws 1 p = p := by simp [ws]

lemma HZ_sw0 {a b : ℝ} (h : Sg (0, a, b)) (x : ℝ) :
    HZ (ee (x + dl a)) (0, b, a) = HZ (ee x) (0, a, b) := by
  have hTn : ‖TT (0, a, b)‖ = 1 := (TT_norm_one_iff h le_rfl).2 (Or.inl rfl)
  have hT0 : TT (0, a, b) ≠ 0 := by intro h; rw [h] at hTn; simp at hTn
  have hsw := TT_sw hT0
  rw [neg_zero] at hsw
  rw [HZ_eq, HZ_eq, (AA_sw0 h x).1, hsw, Th_inv _ hT0]

lemma HZ_sw {s a b : ℝ} (hs : s < 0) (hT : TT (s, a, b) ≠ 0) (x : ℝ) :
    HZ (ee x) (s, a, b) = ws ‖TT (s, a, b)‖ (HZ (ee (x + dl a)) (-s, b, a)) := by
  have h1 : BB (s, a, b) = ee (dl a) * BB (-s, b, a) / phs (TT (s, a, b)) := by
    rw [BB_pos (by linarith : 0 ≤ -s)]; exact if_neg (not_le.2 hs)
  rw [HZ_eq, HZ_eq, ws_Th, ← Th_inv _ hT, TT_sw hT, AA, AA, h1, ee_add]
  have h2 : (‖TT (s, a, b)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hT)
  congr 2
  rw [phs]; field_simp

lemma tr_sw {s a b : ℝ} (h : Sg (s, a, b)) (hs : s ≤ 0) (x : ℝ) :
    tr x (s, a, b) = tr (x + dl a) (-s, b, a) := by
  have h1 := Sg_sum (Sg_sw h) (by simpa [sw] using hs)
  simp only [sw] at h1
  rw [tr_pos (s := -s) (by linarith), pt_congr (x := x + dl a + dl (-s) + dl b) (y := x) 1
    (by push_cast; linarith)]
  simp only [tr, dl_nonpos hs, add_zero]
  ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- reduction to `s ≥ 0` -/
lemma red {s a b : ℝ} (h : Sg (s, a, b)) (hg : 0 ≤ s ∨ TT (s, a, b) ≠ 0) (x : ℝ) :
    ∃ y s' a' b' : ℝ, 0 ≤ s' ∧ Sg (s', a', b') ∧ tr x (s, a, b) = tr y (s', a', b') ∧
      ∃ c : ℝ, 0 < c ∧ HZ (ee x) (s, a, b) = ws c (HZ (ee y) (s', a', b')) := by
  rcases le_or_gt 0 s with hs | hs
  · exact ⟨x, s, a, b, hs, h, rfl, 1, one_pos, (ws_one _).symm⟩
  · have hT := hg.resolve_left (not_le.2 hs)
    exact ⟨x + dl a, -s, b, a, by linarith, Sg_sw h, tr_sw h hs.le x, _, norm_pos_iff.2 hT,
      HZ_sw hs hT x⟩

/-! `HZ` determines the set -/

lemma tr_congr {x y : ℝ} (h : ee x = ee y) (σ : ℝ × ℝ × ℝ) : tr x σ = tr y σ := by
  obtain ⟨n, rfl⟩ := ee_eq_iff.1 h
  simp only [tr]
  rw [pt_congr (x := y + n) (y := y) n rfl, pt_congr (x := y + n + dl σ.1) (y := y + dl σ.1) n (by ring),
    pt_congr (x := y + n + dl σ.1 + dl σ.2.1) (y := y + dl σ.1 + dl σ.2.1) n (by ring),
    pt_congr (x := y + n + dl σ.1 + dl σ.2.1 + dl (-σ.1))
      (y := y + dl σ.1 + dl σ.2.1 + dl (-σ.1)) n (by ring)]

lemma tr_core0 {s a b s' a' b' x x' : ℝ} (h : Sg (s, a, b)) (h' : Sg (s', a', b')) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (e1 : AA x' (s', a', b') = AA x (s, a, b)) (e2 : TT (s', a', b') = TT (s, a, b)) :
    tr x (s, a, b) = tr x' (s', a', b') := by
  obtain ⟨rfl, rfl, rfl⟩ := TT_unique h' h hs' hs e2
  have hB : BB (s', a', b') ≠ 0 := by
    intro g; have := BB_norm h' hs'; rw [g] at this; simp at this
  exact tr_congr (mul_right_cancel₀ hB e1).symm _

lemma tr_core {s a b s' a' b' x x' : ℝ} (h : Sg (s, a, b)) (h' : Sg (s', a', b')) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') {w : ℂ} (hw : w ^ 3 = 1) (e1 : AA x' (s', a', b') = w * AA x (s, a, b))
    (e2 : TT (s', a', b') = w * TT (s, a, b)) :
    tr x (s, a, b) = tr x' (s', a', b') := by
  have ha : 0 ≤ a := h.1
  have hb : 0 ≤ b := h.2.1
  have h1 := Sg_rot h hs
  have h2 := Sg_rot h1 ha
  have hf : (w - 1) * ((w - v2) * (w - v2 ^ 2)) = 0 := by
    linear_combination hw - v2_cube + (w - w ^ 2) * v2_quad + w * (v2 - 1) * v2_quad
      + w * (v2_cube - v2_cube)
      + 0 * v2_quad
  rcases mul_eq_zero.1 hf with g | g
  · rw [sub_eq_zero.1 g, one_mul] at e1 e2
    exact tr_core0 h h' hs hs' e1 e2
  rcases mul_eq_zero.1 g with g | g
  · rw [sub_eq_zero.1 g] at e1 e2
    rw [← tr_rot h hs]
    exact tr_core0 h1 h' ha hs' (by rw [e1, AA_rot h hs]) (by rw [e2, TT_rot s a b])
  · rw [sub_eq_zero.1 g] at e1 e2
    rw [← tr_rot h hs, ← tr_rot h1 ha]
    exact tr_core0 h2 h' hb hs' (by rw [e1, AA_rot h1 ha, AA_rot h hs]; ring)
      (by rw [e2, TT_rot a b s, TT_rot s a b]; ring)

/-- the swapped representative on `|T| = 1` -/
lemma swap_rep {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) (hT : ‖TT (s, a, b)‖ = 1) (x : ℝ) :
    ∃ y s' a' b' : ℝ, 0 ≤ s' ∧ Sg (s', a', b') ∧ tr y (s', a', b') = tr x (s, a, b) ∧
      ∃ w : ℂ, w ^ 3 = 1 ∧ AA y (s', a', b') = w * (AA x (s, a, b) * TT (s, a, b)) ∧
        TT (s', a', b') = w * (TT (s, a, b))⁻¹ := by
  have base : ∀ a b x : ℝ, Sg (0, a, b) → ∃ y s' a' b' : ℝ, 0 ≤ s' ∧ Sg (s', a', b') ∧
      tr y (s', a', b') = tr x (0, a, b) ∧
      ∃ w : ℂ, w ^ 3 = 1 ∧ AA y (s', a', b') = w * (AA x (0, a, b) * TT (0, a, b)) ∧
        TT (s', a', b') = w * (TT (0, a, b))⁻¹ := by
    intro a b x h
    have hTn : ‖TT (0, a, b)‖ = 1 := (TT_norm_one_iff h le_rfl).2 (Or.inl rfl)
    have hT0 : TT (0, a, b) ≠ 0 := by intro h; rw [h] at hTn; simp at hTn
    have hsw := TT_sw hT0
    have h1 := Sg_sw h
    have h2 := tr_sw h le_rfl x
    simp only [sw, neg_zero] at hsw h1 h2
    exact ⟨x + dl a, 0, b, a, le_rfl, h1, h2.symm, 1, by norm_num, by rw [(AA_sw0 h x).1, one_mul],
      by rw [hsw, one_mul]⟩
  have hv : v2⁻¹ = v2 ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination v2_cube)
  have step : ∀ s a b x : ℝ, 0 ≤ s → Sg (s, a, b) → (∃ y s' a' b' : ℝ, 0 ≤ s' ∧ Sg (s', a', b') ∧
      tr y (s', a', b') = tr (x + dl s) (a, b, s) ∧
      ∃ w : ℂ, w ^ 3 = 1 ∧ AA y (s', a', b') = w * (AA (x + dl s) (a, b, s) * TT (a, b, s)) ∧
        TT (s', a', b') = w * (TT (a, b, s))⁻¹) → ∃ y s' a' b' : ℝ, 0 ≤ s' ∧ Sg (s', a', b') ∧
      tr y (s', a', b') = tr x (s, a, b) ∧
      ∃ w : ℂ, w ^ 3 = 1 ∧ AA y (s', a', b') = w * (AA x (s, a, b) * TT (s, a, b)) ∧
        TT (s', a', b') = w * (TT (s, a, b))⁻¹ := by
    rintro s a b x hs h ⟨y, s', a', b', q1, q2, q3, w, q4, q5, q6⟩
    refine ⟨y, s', a', b', q1, q2, q3.trans (tr_rot h hs x), w * v2 ^ 2, ?_, ?_, ?_⟩
    · rw [mul_pow, q4, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, v2_cube]; norm_num
    · rw [q5, AA_rot h hs, TT_rot]; ring
    · rw [q6, TT_rot, mul_inv, hv]; ring
  have ha : 0 ≤ a := h.1
  rcases (TT_norm_one_iff h hs).1 hT with rfl | rfl | rfl
  · exact base a b x h
  · exact step _ _ _ _ hs h (base _ _ _ (Sg_rot h hs))
  · exact step _ _ _ _ hs h (step _ _ _ _ ha (Sg_rot h hs)
      (base _ _ _ (Sg_rot (Sg_rot h hs) ha)))

lemma tr_of_HZ {s a b s' a' b' x x' c : ℝ} (h : Sg (s, a, b)) (h' : Sg (s', a', b')) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (hc : 0 < c) (e : HZ (ee x') (s', a', b') = ws c (HZ (ee x) (s, a, b))) :
    tr x (s, a, b) = tr x' (s', a', b') := by
  have n1 := AA_norm h hs x
  have n2 := AA_norm h' hs' x'
  have ne : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 := by rintro z hz rfl; simp at hz
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  rw [HZ_eq, HZ_eq, ws_Th] at e
  obtain ⟨w, hw, hh⟩ := Th_inj (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (ne _ n1)) (ne _ n2)
    (TT_norm_le h hs) (TT_norm_le h' hs') e.symm
  have hwn : ‖w‖ = 1 := by
    have : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hw, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  rcases hh with ⟨e1, e2⟩ | ⟨hT, e1, e2⟩
  · have hc1 : c = 1 := by
      have := congrArg norm e1
      rw [n2, norm_mul, norm_mul, hwn, n1, hcn] at this; linarith
    rw [hc1, Complex.ofReal_one, one_mul] at e1
    exact tr_core h h' hs hs' hw e1 e2
  · have hc1 : c = 1 := by
      have := congrArg norm e1
      rw [n2, norm_mul, norm_mul, norm_mul, hwn, n1, hcn, hT] at this; linarith
    rw [hc1, Complex.ofReal_one, one_mul] at e1
    obtain ⟨y, p, q, r, q1, q2, q3, w', q4, q5, q6⟩ := swap_rep h hs hT x
    rw [← q3]
    have hw2 : w'⁻¹ * w' = 1 := inv_mul_cancel₀ (by rintro rfl; norm_num at q4)
    refine tr_core q2 h' q1 hs' (w := w * w'⁻¹) (by rw [mul_pow, inv_pow, hw, q4]; norm_num) ?_ ?_
    · rw [e1, q5]; linear_combination (-(w * (AA x (s, a, b) * TT (s, a, b)))) * hw2
    · rw [e2, q6]; linear_combination (-(w * (TT (s, a, b))⁻¹)) * hw2

/-! the set determines `HZ` -/

/-- side data with first gaps `u`, `v - u` -/
noncomputable def mk (u v : ℝ) : ℝ × ℝ × ℝ := (ph u, ph (v - u), ph (1 - v))

lemma ph_nn {g : ℝ} (h : 0 ≤ g) (h1 : g ≤ 1) : 0 ≤ ph g := by
  rcases h.eq_or_lt with a | a
  · rw [← a]; simp [ph]
  · exact (ph_pos a h1).le

lemma mk_Sg {u v : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ 1) : Sg (mk u v) := by
  have a0 := ph_nn h0 (h1.trans h2)
  refine ⟨ph_nn (by linarith) (by linarith), ph_nn (by linarith) (by linarith), ?_⟩
  simp only [mk]
  rw [dl_nonpos (by linarith : -ph u ≤ 0), dl_ph h0 (by linarith), dl_ph (by linarith) (by linarith),
    dl_ph (by linarith) (by linarith)]
  ring

lemma tr_mk {u v : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ 1) (x : ℝ) :
    tr x (mk u v) = {pt x, pt (x + u), pt (x + v)} := by
  rw [mk, tr_pos (ph_nn h0 (h1.trans h2)), dl_ph h0 (by linarith), dl_ph (by linarith) (by linarith),
    add_assoc, add_sub_cancel]

lemma eq_mk {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) : (s, a, b) = mk (dl s) (dl s + dl a) := by
  have h1 := Sg_sum h hs
  rw [mk, add_sub_cancel_left, show 1 - (dl s + dl a) = dl b by linarith, ph_dl hs, ph_dl h.1,
    ph_dl h.2.1]

lemma ph_zero : ph 0 = 0 := by simp [ph]

lemma mk_one {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) (x : ℝ) :
    HZ (ee x) (mk 0 d) = HZ (ee x) (mk d 1) := by
  have h := HZ_rot (mk_Sg le_rfl h0 h1) (s := ph 0) (a := ph (d - 0)) (b := ph (1 - d))
    (by rw [ph_zero]) x
  rw [ph_zero, dl_nonpos le_rfl, add_zero, sub_zero] at h
  rw [mk, mk, sub_zero, sub_self, ph_zero, h]

lemma mk_diag {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) (x : ℝ) :
    HZ (ee x) (mk 0 d) = HZ (ee x) (mk d d) := by
  have hS := mk_Sg le_rfl h0 h1
  have hS' := mk_Sg h0 le_rfl h1
  simp only [mk, sub_zero, sub_self, ph_zero] at hS hS'
  have a1 := HZ_sw0 hS x
  have a2 := HZ_rot hS' (ph_nn h0 h1) x
  simp only [mk, sub_zero, sub_self, ph_zero]
  rw [← a1, ← a2]

lemma pt_near {x p q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h2 : 0 ≤ q) (h3 : q ≤ 1)
    (h : pt (x + p) = pt (x + q)) : p = q ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  obtain ⟨n, hn⟩ := ee_eq_iff.1 (pt_eq_iff.1 h)
  have hpq : p = q + n := by linarith
  have l1 : (-1 : ℝ) ≤ n := by linarith
  have l2 : (n : ℝ) ≤ 1 := by linarith
  have l1' : -1 ≤ n := by exact_mod_cast l1
  have l2' : n ≤ 1 := by exact_mod_cast l2
  interval_cases n
  · right; left; push_cast at hpq; constructor <;> linarith
  · left; push_cast at hpq; linarith
  · right; right; push_cast at hpq; constructor <;> linarith

lemma mk_deg {u v : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ 1) (h : u = 0 ∨ u = v ∨ v = 1) (x : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ HZ (ee x) (mk u v) = HZ (ee x) (mk 0 d) ∧
      ({pt x, pt (x + u), pt (x + v)} : Set (Sphere 1)) = {pt x, pt (x + d)} := by
  rcases h with rfl | rfl | rfl
  · exact ⟨v, h1, h2, rfl, by simp⟩
  · exact ⟨u, h0, h2, (mk_diag h0 h2 x).symm, by simp⟩
  · refine ⟨u, h0, h1, (mk_one h0 h1 x).symm, ?_⟩
    rw [pt_congr (x := x + 1) (y := x) 1 (by push_cast; ring)]
    ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

lemma mk_eq {u v u' v' x : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ 1) (h0' : 0 ≤ u') (h1' : u' ≤ v')
    (h2' : v' ≤ 1) (h : ({pt x, pt (x + u), pt (x + v)} : Set (Sphere 1))
      = {pt x, pt (x + u'), pt (x + v')}) :
    HZ (ee x) (mk u v) = HZ (ee x) (mk u' v') := by
  -- interior points of one set occur in the other
  have mem : ∀ p q r : ℝ, 0 < p → p < 1 → 0 ≤ q → q ≤ r → r ≤ 1 →
      pt (x + p) ∈ ({pt x, pt (x + q), pt (x + r)} : Set (Sphere 1)) → p = q ∨ p = r := by
    intro p q r hp hp1 hq hqr hr hm
    rcases hm with hm | hm | hm
    · have hm' : pt (x + p) = pt (x + 0) := by rw [add_zero]; exact hm
      rcases pt_near hp.le hp1.le le_rfl zero_le_one hm' with g | g | g <;> [skip; skip; skip] <;>
        first | (exfalso; linarith) | (exfalso; linarith [g.1])
    · rcases pt_near hp.le hp1.le hq (hqr.trans hr) hm with g | g | g
      · exact Or.inl g
      · exfalso; linarith [g.1]
      · exfalso; linarith [g.1]
    · rcases pt_near hp.le hp1.le (hq.trans hqr) hr hm with g | g | g
      · exact Or.inr g
      · exfalso; linarith [g.1]
      · exfalso; linarith [g.1]
  have gen : ∀ u v u' v' : ℝ, 0 < u → u < v → v < 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
      ({pt x, pt (x + u), pt (x + v)} : Set (Sphere 1)) = {pt x, pt (x + u'), pt (x + v')} →
      u = u' ∧ v = v' := by
    intro u v u' v' a0 a1 a2 a3 a4 a5 e
    have m1 := mem u u' v' a0 (a1.trans a2) a3 a4 a5 (by rw [← e]; simp)
    have m2 := mem v u' v' (a0.trans a1) a2 a3 a4 a5 (by rw [← e]; simp)
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> constructor <;> linarith
  by_cases hd : u = 0 ∨ u = v ∨ v = 1
  · by_cases hd' : u' = 0 ∨ u' = v' ∨ v' = 1
    · obtain ⟨d, d0, d1, e1, e2⟩ := mk_deg h0 h1 h2 hd x
      obtain ⟨d', d0', d1', e1', e2'⟩ := mk_deg h0' h1' h2' hd' x
      rw [e1, e1']
      rw [e2, e2'] at h
      by_cases hdd : d = d'
      · rw [hdd]
      have cl : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → p ≠ q →
          pt (x + p) ∈ ({pt x, pt (x + q)} : Set (Sphere 1)) → p = 0 ∨ p = 1 := by
        intro p q a0 a1 a2 a3 a4 hm
        rcases hm with hm | hm
        · have hm' : pt (x + p) = pt (x + 0) := by rw [add_zero]; exact hm
          rcases pt_near a0 a1 le_rfl zero_le_one hm' with g | g | g
          · exact Or.inl g
          · exact Or.inl g.1
          · exact Or.inr g.1
        · rcases pt_near a0 a1 a2 a3 hm with g | g | g
          · exact absurd g a4
          · exact Or.inl g.1
          · exact Or.inr g.1
      have k1 := cl d d' d0 d1 d0' d1' hdd (by rw [← h]; simp)
      have k2 := cl d' d d0' d1' d0 d1 (Ne.symm hdd) (by rw [h]; simp)
      have k0 : HZ (ee x) (mk 0 0) = HZ (ee x) (mk 0 1) := mk_one le_rfl zero_le_one x
      rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
      · rfl
      · exact k0
      · exact k0.symm
      · rfl
    · push Not at hd'
      obtain ⟨a, b, c⟩ := hd'
      obtain ⟨rfl, rfl⟩ := gen u' v' u v (lt_of_le_of_ne h0' (Ne.symm a)) (lt_of_le_of_ne h1' b)
        (lt_of_le_of_ne h2' c) h0 h1 h2 h.symm
      rfl
  · push Not at hd
    obtain ⟨a, b, c⟩ := hd
    obtain ⟨rfl, rfl⟩ := gen u v u' v' (lt_of_le_of_ne h0 (Ne.symm a)) (lt_of_le_of_ne h1 b)
      (lt_of_le_of_ne h2 c) h0' h1' h2' h
    rfl

lemma HZ_of_tr {s a b s' a' b' x x' : ℝ} (h : Sg (s, a, b)) (h' : Sg (s', a', b')) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (e : tr x (s, a, b) = tr x' (s', a', b')) :
    HZ (ee x) (s, a, b) = HZ (ee x') (s', a', b') := by
  -- the case of a common first point
  have same : ∀ s a b x : ℝ, 0 ≤ s → Sg (s, a, b) → tr x (s, a, b) = tr x' (s', a', b') →
      pt x' = pt x → HZ (ee x) (s, a, b) = HZ (ee x') (s', a', b') := by
    intro s a b x hs h e hx
    have hx' := pt_eq_iff.1 hx
    rw [tr_congr hx'.symm] at e
    rw [← hx']
    have k1 := Sg_sum h hs
    have k2 := Sg_sum h' hs'
    have l1 := dl_nonneg s
    have l2 := dl_nonneg a
    have l3 := dl_nonneg b
    have l1' := dl_nonneg s'
    have l2' := dl_nonneg a'
    have l3' := dl_nonneg b'
    rw [eq_mk h hs, eq_mk h' hs'] at e ⊢
    rw [tr_mk l1 (by linarith) (by linarith), tr_mk l1' (by linarith) (by linarith)] at e
    exact mk_eq l1 (by linarith) (by linarith) l1' (by linarith) (by linarith) e
  have ha : 0 ≤ a := h.1
  have h1 := Sg_rot h hs
  have hm : pt x' ∈ tr x (s, a, b) := by rw [e]; simp [tr]
  rw [tr_pos hs] at hm
  rcases hm with hm | hm | hm
  · exact same _ _ _ _ hs h e hm
  · rw [← HZ_rot h hs]
    exact same _ _ _ _ ha h1 (by rw [tr_rot h hs, e]) hm
  · rw [← HZ_rot h hs, ← HZ_rot h1 ha]
    exact same _ _ _ _ h.2.1 (Sg_rot h1 ha) (by rw [tr_rot h1 ha, tr_rot h hs, e]) hm

/-- **the set and the point of `ℂ²` modulo scaling determine each other** -/
theorem tr_iff_HZ {x x' : ℝ} {σ σ' : ℝ × ℝ × ℝ} (h : Sg σ) (h' : Sg σ')
    (hg : 0 ≤ σ.1 ∨ TT σ ≠ 0) (hg' : 0 ≤ σ'.1 ∨ TT σ' ≠ 0) :
    tr x σ = tr x' σ' ↔ ∃ c : ℝ, 0 < c ∧ HZ (ee x') σ' = ws c (HZ (ee x) σ) := by
  obtain ⟨s, a, b⟩ := σ
  obtain ⟨s', a', b'⟩ := σ'
  obtain ⟨y, p, q, r, p0, p1, p2, c, hc, p3⟩ := red h hg x
  obtain ⟨y', p', q', r', p0', p1', p2', c', hc', p3'⟩ := red h' hg' x'
  rw [p2, p2', p3, p3']
  constructor
  · intro e
    refine ⟨c' * c⁻¹, by positivity, ?_⟩
    rw [ws_ws, HZ_of_tr p1 p1' p0 p0' e]; congr 1; field_simp
  · rintro ⟨d, hd, e⟩
    refine tr_of_HZ p1 p1' p0 p0' (c := c'⁻¹ * (d * c)) (by positivity) ?_
    rw [← ws_ws, ← ws_ws, ← e, ws_ws, inv_mul_cancel₀ hc'.ne', ws_one]

theorem HZ_surj {p : ℂ × ℂ} (hp : p ≠ 0) : ∃ (c x : ℝ) (σ : ℝ × ℝ × ℝ), 0 < c ∧ Sg σ ∧ 0 ≤ σ.1 ∧
    p = ws c (HZ (ee x) σ) := by
  obtain ⟨A, T, hA, hT, e⟩ := Th_surj (P := p.1) (Q := p.2) hp
  obtain ⟨s, a, b, hs, h, rfl⟩ := TT_surj hT
  have hB := BB_norm h hs
  have hB0 : BB (s, a, b) ≠ 0 := by intro g; rw [g] at hB; simp at hB
  have hAn : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hA)
  obtain ⟨x, hx⟩ := exists_ee (z := A / ‖A‖ / BB (s, a, b)) (by
    rw [norm_div, hB, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hA), div_one])
  refine ⟨‖A‖, x, (s, a, b), norm_pos_iff.2 hA, h, hs, ?_⟩
  rw [HZ, ws_Th, hx]
  refine Eq.trans e.symm ?_
  congr 2; field_simp

lemma HZ_ne {x : ℝ} {σ : ℝ × ℝ × ℝ} (h : Sg σ) (hg : 0 ≤ σ.1 ∨ TT σ ≠ 0) : HZ (ee x) σ ≠ 0 := by
  obtain ⟨s, a, b⟩ := σ
  obtain ⟨y, p, q, r, p0, p1, p2, c, hc, p3⟩ := red h hg x
  have hA : AA y (p, q, r) ≠ 0 := by
    intro g; have := AA_norm p1 p0 y; rw [g] at this; simp at this
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [p3, HZ_eq]
  intro g
  simp only [ws, Th, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, pow_eq_zero_iff,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, hc', hA, false_or] at g
  rw [g.1] at g; simp at g

lemma tr_mem (x : ℝ) (σ : ℝ × ℝ × ℝ) (h : Sg σ) :
    (tr x σ).Nonempty ∧ (tr x σ).Finite ∧ (tr x σ).ncard ≤ 3 := by
  have three : ∀ p q r : Sphere 1, ({p, q, r} : Set (Sphere 1)).ncard ≤ 3 := fun p q r =>
    (Set.ncard_insert_le _ _).trans (by
      have := Set.ncard_insert_le q ({r} : Set (Sphere 1)); rw [Set.ncard_singleton] at this; omega)
  refine ⟨⟨pt x, by simp [tr]⟩, by simp [tr], ?_⟩
  obtain ⟨s, a, b⟩ := σ
  rcases le_total 0 s with hs | hs
  · rw [tr_pos hs]; exact three _ _ _
  · rw [tr_sw h hs, tr_pos (by linarith)]; exact three _ _ _

theorem tr_surj (S : Tri) : ∃ (x : ℝ) (σ : ℝ × ℝ × ℝ), Sg σ ∧ 0 ≤ σ.1 ∧ tr x σ = S.1 := by
  obtain ⟨S, hne, hf, hc⟩ := S
  obtain ⟨p, q, r, hS⟩ : ∃ p q r : Sphere 1, S = {p, q, r} := by
    have h0 : S.ncard ≠ 0 := ((Set.ncard_pos hf).2 hne).ne'
    have : S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 := by omega
    rcases this with g | g | g
    · obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 g; exact ⟨p, p, p, by simp [hp]⟩
    · obtain ⟨p, q, -, hp⟩ := Set.ncard_eq_two.1 g; exact ⟨p, p, q, by simp [hp]⟩
    · obtain ⟨p, q, r, -, -, -, hp⟩ := Set.ncard_eq_three.1 g; exact ⟨p, q, r, hp⟩
  obtain ⟨x, rfl⟩ := pt_surj p
  obtain ⟨y, rfl⟩ := pt_surj q
  obtain ⟨z, rfl⟩ := pt_surj r
  have fr : ∀ y : ℝ, pt y = pt (x + Int.fract (y - x)) := fun y =>
    pt_congr ⌊y - x⌋ (by have := Int.fract_add_floor (y - x); linarith)
  have f0 := Int.fract_nonneg (y - x)
  have f1 := (Int.fract_lt_one (y - x)).le
  have g0 := Int.fract_nonneg (z - x)
  have g1 := (Int.fract_lt_one (z - x)).le
  simp only [hS]
  rw [fr y, fr z]
  rcases le_total (Int.fract (y - x)) (Int.fract (z - x)) with g | g
  · exact ⟨x, _, mk_Sg f0 g g1, ph_nn f0 f1, tr_mk f0 g g1 x⟩
  · refine ⟨x, _, mk_Sg g0 g f1, ph_nn g0 g1, (tr_mk g0 g f1 x).trans ?_⟩
    ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto

end M497847.Bij
end Part12

section Part13
/-! Part 13: weighted normalisation, flat extension with local polar data, Hadamard with flat inputs. -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

/-! ### weighted normalisation -/

/-- squared norms as polynomials -/
def sqn (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2
lemma sqn_eq (z : ℂ) : sqn z = ‖z‖ ^ 2 := (nsq z).symm
lemma sqn_nonneg (z : ℂ) : 0 ≤ sqn z := by unfold sqn; positivity
lemma sqn_contDiff : ContDiff ℝ ∞ sqn :=
  (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

def wG (q : (ℂ × ℂ) × ℝ) : ℝ := q.2 ^ 2 * sqn q.1.1 + q.2 ^ 3 * sqn q.1.2

lemma wG_contDiff : ContDiff ℝ ∞ wG :=
  ((contDiff_snd.pow 2).mul (sqn_contDiff.comp (contDiff_fst.comp contDiff_fst))).add
    ((contDiff_snd.pow 3).mul (sqn_contDiff.comp (contDiff_snd.comp contDiff_fst)))

lemma sqn_pos {p : ℂ × ℂ} (h : p ≠ 0) : 0 < sqn p.1 + sqn p.2 := by
  have h1 := sqn_nonneg p.1
  have h2 := sqn_nonneg p.2
  refine lt_of_le_of_ne (by linarith) fun h0 => h ?_
  have a : ‖p.1‖ ^ 2 = 0 := by rw [← sqn_eq]; linarith
  have b : ‖p.2‖ ^ 2 = 0 := by rw [← sqn_eq]; linarith
  exact Prod.ext (norm_eq_zero.1 (by simpa using a)) (norm_eq_zero.1 (by simpa using b))

lemma wG_lt {p : ℂ × ℂ} (h : p ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    wG (p, x) < wG (p, y) := by
  have h0 := sqn_pos h
  have h1 := sqn_nonneg p.1
  have h2 := sqn_nonneg p.2
  have a2 : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx (by norm_num)
  have a3 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx (by norm_num)
  simp only [wG]
  rcases h1.eq_or_lt with a | a
  · have b : 0 < sqn p.2 := by linarith
    rw [← a]; linarith [mul_lt_mul_of_pos_right a3 b]
  · linarith [mul_lt_mul_of_pos_right a2 a, mul_le_mul_of_nonneg_right a3.le h2]

lemma exists_nu {p : ℂ × ℂ} (h : p ≠ 0) : ∃ x : ℝ, 0 < x ∧ wG (p, x) = 1 := by
  have h0 := sqn_pos h
  have h1 := sqn_nonneg p.1
  have h2 := sqn_nonneg p.2
  set S := sqn p.1 + sqn p.2 with hS
  have hX : (0 : ℝ) < 1 + S⁻¹ := by positivity
  have hX1 : (1 : ℝ) ≤ 1 + S⁻¹ := by linarith [inv_pos.2 h0]
  have hv : 1 ≤ wG (p, 1 + S⁻¹) := by
    have a2 : 1 + S⁻¹ ≤ (1 + S⁻¹) ^ 2 := le_self_pow₀ hX1 (by norm_num)
    have a3 : 1 + S⁻¹ ≤ (1 + S⁻¹) ^ 3 := le_self_pow₀ hX1 (by norm_num)
    have : (1 + S⁻¹) * S = S + 1 := by field_simp
    simp only [wG]
    nlinarith [mul_le_mul_of_nonneg_right a2 h1, mul_le_mul_of_nonneg_right a3 h2]
  have hc : Continuous fun x : ℝ => wG (p, x) := wG_contDiff.continuous.comp (by fun_prop)
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc hX.le hc.continuousOn
    (show (1 : ℝ) ∈ Icc (wG (p, 0)) (wG (p, 1 + S⁻¹)) from ⟨by simp [wG], hv⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hx1⟩
  rintro rfl
  simp [wG] at hx1

open Classical in
/-- the unique `ν > 0` with `ν²|P|² + ν³|Q|² = 1` -/
noncomputable def nu (p : ℂ × ℂ) : ℝ := if h : p ≠ 0 then (exists_nu h).choose else 1

lemma nu_pos (p : ℂ × ℂ) : 0 < nu p := by
  unfold nu; split_ifs with h
  · exact (exists_nu h).choose_spec.1
  · exact one_pos
lemma nu_spec {p : ℂ × ℂ} (h : p ≠ 0) : wG (p, nu p) = 1 := by
  rw [nu, dif_pos h]; exact (exists_nu h).choose_spec.2
lemma nu_uniq {p : ℂ × ℂ} (h : p ≠ 0) {x : ℝ} (hx : 0 < x) (h1 : wG (p, x) = 1) : nu p = x := by
  rcases lt_trichotomy (nu p) x with a | a | a
  · have := wG_lt h (nu_pos p).le a; rw [nu_spec h, h1] at this; exact absurd this (lt_irrefl _)
  · exact a
  · have := wG_lt h hx.le a; rw [nu_spec h, h1] at this; exact absurd this (lt_irrefl _)

lemma nu_contDiffAt {p : ℂ × ℂ} (h : p ≠ 0) : ContDiffAt ℝ ∞ nu p := by
  have hd : HasDerivAt (fun y : ℝ => wG (p, y))
      ((2 * nu p) * sqn p.1 + (3 * nu p ^ 2) * sqn p.2) (nu p) := by
    have a := ((hasDerivAt_pow 2 (nu p)).mul_const (sqn p.1)).add
      ((hasDerivAt_pow 3 (nu p)).mul_const (sqn p.2))
    refine a.congr_deriv ?_
    norm_num
  have hn := nu_pos p
  refine implicit_contDiffAt wG_contDiff.contDiffAt hd ?_ (nu_spec h) ?_
  · have h0 := sqn_pos h
    have h1 := sqn_nonneg p.1
    have h2 := sqn_nonneg p.2
    rcases h1.eq_or_lt with a | a
    · have b : 0 < sqn p.2 := by linarith
      positivity
    · positivity
  · have e1 : ∀ᶠ q : (ℂ × ℂ) × ℝ in 𝓝 (p, nu p), q.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually_ne h
    have e2 : ∀ᶠ q : (ℂ × ℂ) × ℝ in 𝓝 (p, nu p), 0 < q.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds hn)
    filter_upwards [e1, e2] with q a b c using nu_uniq a b c

lemma ws_ws (a b : ℝ) (p : ℂ × ℂ) : ws a (ws b p) = ws (a * b) p := by
  simp only [ws]; push_cast; ext <;> simp <;> ring
lemma ws_one (p : ℂ × ℂ) : ws 1 p = p := by simp [ws]
lemma ws_ne {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ} (h : p ≠ 0) : ws c p ≠ 0 := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  intro h0
  apply h
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [ws, Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hc'))
    ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 3 hc'))

lemma wG_ws (c x : ℝ) (p : ℂ × ℂ) : wG (ws c p, x) = wG (p, c ^ 2 * x) := by
  simp only [wG, ws, sqn_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have : |c| ^ 2 = c ^ 2 := sq_abs c
  have h1 : (|c| ^ 2 * ‖p.1‖) ^ 2 = (c ^ 2) ^ 2 * ‖p.1‖ ^ 2 := by rw [this]; ring
  have h2 : (|c| ^ 3 * ‖p.2‖) ^ 2 = (c ^ 2) ^ 3 * ‖p.2‖ ^ 2 := by rw [← this]; ring
  rw [h1, h2]; ring

lemma nu_ws {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ} (h : p ≠ 0) : nu (ws c p) = nu p / c ^ 2 := by
  have hn := nu_pos p
  refine nu_uniq (ws_ne hc h) (by positivity) ?_
  rw [wG_ws, mul_div_cancel₀ _ (by positivity), nu_spec h]

/-- weighted normalisation to the unit sphere -/
noncomputable def NN (p : ℂ × ℂ) : ℂ × ℂ := ws (√(nu p)) p

lemma NN_eq_ws (p : ℂ × ℂ) : ∃ c : ℝ, 0 < c ∧ NN p = ws c p :=
  ⟨_, Real.sqrt_pos.2 (nu_pos p), rfl⟩

lemma NN_norm {p : ℂ × ℂ} (h : p ≠ 0) : ‖(NN p).1‖ ^ 2 + ‖(NN p).2‖ ^ 2 = 1 := by
  have h1 : wG (NN p, 1) = 1 := by
    rw [NN, wG_ws, Real.sq_sqrt (nu_pos p).le, mul_one, nu_spec h]
  simpa [wG, sqn_eq] using h1

lemma NN_ws {c : ℝ} (hc : 0 < c) {p : ℂ × ℂ} (h : p ≠ 0) : NN (ws c p) = NN p := by
  rw [NN, NN, ws_ws, nu_ws hc h, Real.sqrt_div (nu_pos p).le, Real.sqrt_sq hc.le,
    div_mul_cancel₀ _ hc.ne']

lemma NN_self {p : ℂ × ℂ} (h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1) : NN p = p := by
  have h0 : p ≠ 0 := by rintro rfl; simp at h
  rw [NN, nu_uniq h0 one_pos (by simpa [wG, sqn_eq] using h), Real.sqrt_one, ws_one]

lemma NN_contDiffAt {p : ℂ × ℂ} (h : p ≠ 0) : ContDiffAt ℝ ∞ NN p := by
  have h1 : ContDiffAt ℝ ∞ (fun q => ((√(nu q) : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p ((nu_contDiffAt h).sqrt (nu_pos p).ne')
  exact ((h1.pow 2).mul contDiffAt_fst).prodMk ((h1.pow 3).mul contDiffAt_snd)

/-- `ℂ² = ℝ⁴` -/
noncomputable def emb (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin (3 + 1)) :=
  !₂[p.1.re, p.1.im, p.2.re, p.2.im]
noncomputable def embi (y : EuclideanSpace ℝ (Fin (3 + 1))) : ℂ × ℂ := (⟨y 0, y 1⟩, ⟨y 2, y 3⟩)

lemma embi_emb (p : ℂ × ℂ) : embi (emb p) = p := by
  ext <;> simp [emb, embi]
lemma emb_embi (y : EuclideanSpace ℝ (Fin (3 + 1))) : emb (embi y) = y := by
  ext i; fin_cases i <;> simp [emb, embi]
lemma emb_norm (p : ℂ × ℂ) : ‖emb p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, nsq, nsq]
  simp [emb]; ring
lemma embi_norm (y : EuclideanSpace ℝ (Fin (3 + 1))) :
    ‖(embi y).1‖ ^ 2 + ‖(embi y).2‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← emb_norm, emb_embi]
lemma emb_mem {p : ℂ × ℂ} (h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1) :
    emb p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).1
    (by rw [emb_norm, h])
lemma embi_ne {y : EuclideanSpace ℝ (Fin (3 + 1))} (h : y ≠ 0) : embi y ≠ 0 := by
  intro h0
  apply h
  rw [← emb_embi y, h0]; ext i; fin_cases i <;> simp [emb]
lemma emb_contDiff : ContDiff ℝ ∞ emb := by
  have h1 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2) := contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp h1
  · exact Complex.imCLM.contDiff.comp h1
  · exact Complex.reCLM.contDiff.comp h2
  · exact Complex.imCLM.contDiff.comp h2
lemma embi_contDiff : ContDiff ℝ ∞ embi := by
  have hx : ∀ i : Fin (3 + 1), ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (3 + 1)) => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((hx 0).prodMk (hx 1))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((hx 2).prodMk (hx 3)))

/-! ### splitting of the flat functions -/

lemma eg_split {r c : ℝ} (hr : 0 < r) (hc : c < 1) :
    expNegInvGlue (r * c) = expNegInvGlue r * expNegInvGlue (r * c / (1 - c)) := by
  have h1 : 0 < 1 - c := by linarith
  rcases le_or_gt c 0 with h | h
  · have a : r * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le h
    rw [expNegInvGlue.zero_of_nonpos a,
      expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg a h1.le), mul_zero]
  · rw [eg_pos (mul_pos hr h), eg_pos hr, eg_pos (div_pos (mul_pos hr h) h1), ← exp_add]
    congr 1; field_simp; ring

section split
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the smooth cofactor of `expNegInvGlue (R c)` over `expNegInvGlue R` -/
noncomputable def cof (R c : E → ℝ) (q : E) : ℝ := expNegInvGlue (R q * c q / (1 - c q))

lemma cof_contDiffAt {R c : E → ℝ} {q0 : E} (hR : ContDiffAt ℝ ∞ R q0) (hc : ContDiffAt ℝ ∞ c q0)
    (h1 : c q0 < 1) : ContDiffAt ℝ ∞ (cof R c) q0 :=
  expNegInvGlue.contDiff.contDiffAt.comp q0
    ((hR.mul hc).div (contDiffAt_const.sub hc) (by linarith))

/-- the smooth cofactor of `dl (R c)` over `expNegInvGlue R` -/
noncomputable def dcof (R c : E → ℝ) (q : E) : ℝ :=
  exp 1 * (exp 1 * cof R c q) *
    ((exp 1 * expNegInvGlue (R q * c q))⁻¹ * expNegInvGlue (exp 1 * expNegInvGlue (R q * c q)))

lemma inv_eg_contDiff : ContDiff ℝ ∞ (fun x : ℝ => x⁻¹ * expNegInvGlue x) := by
  simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) Polynomial.X

lemma dcof_contDiffAt {R c : E → ℝ} {q0 : E} (hR : ContDiffAt ℝ ∞ R q0) (hc : ContDiffAt ℝ ∞ c q0)
    (h1 : c q0 < 1) : ContDiffAt ℝ ∞ (dcof R c) q0 :=
  (contDiffAt_const.mul (contDiffAt_const.mul (cof_contDiffAt hR hc h1))).mul
    (inv_eg_contDiff.contDiffAt.comp q0
      (contDiffAt_const.mul (expNegInvGlue.contDiff.contDiffAt.comp q0 (hR.mul hc))))

lemma dl_split (R c : E → ℝ) {q : E} (hr : 0 < R q) (hc : c q < 1) :
    dl (R q * c q) = expNegInvGlue (R q) * dcof R c q := by
  have h := eg_split hr hc
  set Y := expNegInvGlue (R q * c q) with hY
  have h2 : expNegInvGlue (exp 1 * Y) = exp 1 * Y * ((exp 1 * Y)⁻¹ * expNegInvGlue (exp 1 * Y)) := by
    rcases eq_or_ne Y 0 with h0 | h0
    · simp [h0]
    · have := (exp_pos 1).ne'; field_simp
  have h' : Y = expNegInvGlue (R q) * cof R c q := h
  rw [dl, ← hY, h2, dcof, ← hY]
  generalize (exp 1 * Y)⁻¹ * expNegInvGlue (exp 1 * Y) = Z
  linear_combination (exp 1 * exp 1 * Z) * h'

end split

/-! ### flat extension with local data -/

section flat
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `h` has a smooth flat polar representation near the direction `θ` -/
def FlatAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : ℝ) (p0 : P) (k : ℕ)
    (h : ℂ × P → F) (θ : ℝ) : Prop :=
  ∃ J : ℝ × ℝ × P → F, ContDiffAt ℝ ∞ J (θ, 0, p0) ∧
    ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 → h (pol q.1 q.2.1, q.2.2) = pre k κ q.2.1 • J q

lemma flat_deriv_near1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℂ × P → F}
    {J : ℝ × ℝ × P → F} {k : ℕ} {κ : ℝ} {p0 : P} (hκ : 0 < κ) {θ : ℝ}
    (hJ : ContDiffAt ℝ ∞ J (θ, 0, p0))
    (hh : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      h (pol q.1 q.2.1, q.2.2) = pre k κ q.2.1 • J q) :
    ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      HasFDerivAt h (pre (k + 5) κ q.2.1 • Jnext k κ J q) (pol q.1 q.2.1, q.2.2) := by
  have h1 : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), DifferentiableAt ℝ J q := by
    have : ContDiffAt ℝ 1 J (θ, 0, p0) := hJ.of_le (by exact_mod_cast le_top)
    filter_upwards [this.eventually (by simp)] with q hq using hq.differentiableAt (by simp)
  filter_upwards [h1, hh.eventually_nhds] with q hq1 hq2 hq0
  obtain ⟨a, r, p⟩ := q
  refine flat_deriv hκ hq0 hq1 ?_
  have : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (a, r, p), 0 < q.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hq0)
  filter_upwards [hq2, this] with q' e1 e2 using e1 e2

lemma exists_pol' {w : ℂ} (hw : w ≠ 0) : ∃ θ ∈ Icc (0 : ℝ) π, pol θ (‖w‖ ^ (1 / 4 : ℝ)) = w := by
  obtain ⟨θ, hθ, h⟩ := exists_pol hw
  rcases le_total θ π with h1 | h1
  · exact ⟨θ, ⟨hθ.1, h1⟩, h⟩
  · refine ⟨θ - π, ⟨by linarith, by linarith [hθ.2]⟩, ?_⟩
    refine Eq.trans ?_ h
    rw [pol, pol]; congr 1
    rw [show (2 * ((θ - π : ℝ) : ℂ) * Complex.I) = 2 * θ * Complex.I - 2 * π * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

lemma flat_bound1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℂ × P → F}
    {k : ℕ} {κ : ℝ} {p0 : P} (hκ : 0 < κ) (h0 : ∀ᶠ p in 𝓝 p0, h (0, p) = 0)
    (hh : ∀ θ ∈ Icc (0 : ℝ) π, FlatAt κ p0 k h θ) :
    ∀ᶠ z : ℂ × P in 𝓝 (0, p0), ‖h z‖ ≤ ‖z.1‖ ^ 2 ∧ DifferentiableAt ℝ h z := by
  have hG : ∀ θ ∈ Icc (0 : ℝ) π, ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 →
      ‖h (pol q.1 q.2.1, q.2.2)‖ ≤ ‖pol q.1 q.2.1‖ ^ 2 ∧
        DifferentiableAt ℝ h (pol q.1 q.2.1, q.2.2) := by
    intro θ hθ
    obtain ⟨J, hJ, hhJ⟩ := hh θ hθ
    have a1 : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), q.2.1 * ‖J q‖ < 1 := by
      have c : ContinuousAt (fun q : ℝ × ℝ × P => q.2.1 * ‖J q‖) (θ, 0, p0) :=
        (continuous_fst.comp continuous_snd).continuousAt.mul hJ.continuousAt.norm
      exact c.eventually (gt_mem_nhds (by simp))
    have a2 : ∀ᶠ q : ℝ × ℝ × P in 𝓝 (θ, 0, p0), 0 < q.2.1 → pre (k + 1) κ q.2.1 ≤ q.2.1 ^ 8 :=
      ((continuous_fst.comp continuous_snd).tendsto' (θ, 0, p0) 0 rfl).eventually (pre_small _ hκ)
    filter_upwards [a1, a2, hhJ, flat_deriv_near1 hκ hJ hhJ] with q b1 b2 b3 b4 hq
    refine ⟨?_, (b4 hq).differentiableAt⟩
    have hpre : pre k κ q.2.1 = q.2.1 * pre (k + 1) κ q.2.1 := by
      unfold pre; rw [pow_succ]; field_simp
    have hpn : 0 ≤ pre (k + 1) κ q.2.1 :=
      mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
    rw [b3 hq, norm_smul, norm_pol _ hq.le, hpre, Real.norm_of_nonneg (mul_nonneg hq.le hpn)]
    calc q.2.1 * pre (k + 1) κ q.2.1 * ‖J q‖ = pre (k + 1) κ q.2.1 * (q.2.1 * ‖J q‖) := by ring
      _ ≤ q.2.1 ^ 8 * 1 := mul_le_mul (b2 hq) b1.le (mul_nonneg hq.le (norm_nonneg _)) (by positivity)
      _ = (q.2.1 ^ 4) ^ 2 := by ring
  have tube := (isCompact_Icc (a := (0 : ℝ)) (b := π)).eventually_forall_of_forall_eventually
    (x₀ := ((0 : ℝ), p0))
    (P := fun rp θ => 0 < rp.1 → ‖h (pol θ rp.1, rp.2)‖ ≤ ‖pol θ rp.1‖ ^ 2 ∧
        DifferentiableAt ℝ h (pol θ rp.1, rp.2))
    (fun θ hθ => by
      have c : Continuous (fun y : (ℝ × P) × ℝ => (y.2, y.1.1, y.1.2)) := by fun_prop
      exact (c.tendsto' ((0, p0), θ) (θ, 0, p0) rfl).eventually (hG θ hθ))
  have hρ : Tendsto (fun z : ℂ × P => (‖z.1‖ ^ (1 / 4 : ℝ), z.2)) (𝓝 (0, p0)) (𝓝 (0, p0)) := by
    have c : Continuous (fun z : ℂ × P => (‖z.1‖ ^ (1 / 4 : ℝ), z.2)) :=
      ((continuous_norm.comp continuous_fst).rpow_const (fun _ => Or.inr (by norm_num))).prodMk
        continuous_snd
    exact c.tendsto' _ _ (by simp)
  have hp : Tendsto (fun z : ℂ × P => z.2) (𝓝 (0, p0)) (𝓝 p0) := continuous_snd.tendsto' _ _ rfl
  have hB : ∀ᶠ z : ℂ × P in 𝓝 (0, p0), ‖h z‖ ≤ ‖z.1‖ ^ 2 ∧
      (z.1 ≠ 0 → DifferentiableAt ℝ h z) := by
    filter_upwards [hρ.eventually tube, hp.eventually h0] with z hz1 hz2
    by_cases hz : z.1 = 0
    · refine ⟨?_, fun hn => absurd hz hn⟩
      rw [show z = (0, z.2) from Prod.ext hz rfl, hz2]; simp
    · obtain ⟨θ, hθ, hw⟩ := exists_pol' hz
      have := hz1 θ hθ (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _)
      simp only [hw] at this
      exact ⟨this.1, fun _ => this.2⟩
  filter_upwards [hB, hB.eventually_nhds] with z hz hzz
  refine ⟨hz.1, ?_⟩
  by_cases hz0 : z.1 = 0
  · refine (Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two).differentiableAt (f' := 0)
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hzz] with y hy
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    refine hy.1.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have : y.1 = (y - z).1 := by simp [hz0]
    rw [this]; exact norm_fst_le _
  · exact hz.2 hz0

lemma flat_extend1_nat (κ : ℝ) (hκ : 0 < κ) (p0 : P) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℂ × P → F) (k : ℕ),
      (∀ᶠ p in 𝓝 p0, h (0, p) = 0) → (∀ θ ∈ Icc (0 : ℝ) π, FlatAt κ p0 k h θ) →
      ContDiffAt ℝ n h (0, p0) := by
  induction n with
  | zero =>
    intro F _ _ h k h0 hh
    have hb := flat_bound1 hκ h0 hh
    exact contDiffAt_zero.2 ⟨_, hb, fun z hz => hz.2.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro F _ _ h k h0 hh
    have hb := flat_bound1 hκ h0 hh
    push_cast
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ h, ⟨_, hb, fun z hz => hz.2.hasFDerivAt⟩, ?_⟩
    refine ih _ (fderiv ℝ h) (k + 5) (flat_fderiv_zero (hb.mono fun z hz => hz.1)) fun θ hθ => ?_
    obtain ⟨J, hJ, hhJ⟩ := hh θ hθ
    refine ⟨Jnext k κ J, Jnext_contDiffAt k κ hJ, ?_⟩
    filter_upwards [flat_deriv_near1 hκ hJ hhJ] with q hq hq0 using (hq hq0).fderiv

/-- **Flat extension**, with local polar data for the directions `θ ∈ [0, π]` only. -/
theorem flat_extend1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : ℝ} (hκ : 0 < κ)
    {p0 : P} {h : ℂ × P → F} (k : ℕ) (h0 : ∀ᶠ p in 𝓝 p0, h (0, p) = 0)
    (hh : ∀ θ ∈ Icc (0 : ℝ) π, FlatAt κ p0 k h θ) : ContDiffAt ℝ ∞ h (0, p0) :=
  contDiffAt_infty.2 fun n => flat_extend1_nat κ hκ p0 n F h k h0 hh

end flat

/-! ### Hadamard's lemma with flat inputs -/

/-- smoothness of `p ↦ ∫₀¹ G (p, t) dt`.
Adapted (finite smoothness, bump cutoff) from
-- Source: https://github.com/LeanPool/lean-pool/blob/HEAD/LeanPool/HopfProblem/Recognition/Smale1.lean#L1677 -/
theorem contDiff_param_integral {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} (G : P × ℝ → F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun p => ∫ t in (0 : ℝ)..1, G (p, t)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 1)
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let g : P → ℝ → F := fun p t => χ (-t) • G (p, -t)
  have hg : ContDiff ℝ n (fun q : P × ℝ => g q.1 q.2) :=
    (χ.contDiff.comp contDiff_snd.neg).smul (hG.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have hk : IsCompact (-tsupport χ) := χ.hasCompactSupport.isCompact.neg
  have hgs : ∀ p t, p ∈ (Set.univ : Set P) → t ∉ -tsupport χ → g p t = 0 := by
    intro p t _ ht
    have ht' : -t ∉ tsupport χ := by simpa using ht
    change χ (-t) • G (p, -t) = 0
    rw [image_eq_zero_of_notMem_tsupport ht', zero_smul]
  have hf : MeasureTheory.LocallyIntegrable (fun _ : ℝ => (1 : ℝ)) μ :=
    MeasureTheory.locallyIntegrable_const _
  have hc := MeasureTheory.contDiffOn_convolution_right_with_param_comp (μ := μ) (n := n) L
    (v := fun _ : P => (0 : ℝ)) contDiffOn_const isOpen_univ hk hgs hf hg.contDiffOn
  have heq (p : P) : (MeasureTheory.convolution (fun _ : ℝ => (1 : ℝ)) (g p) L μ) 0
      = ∫ t in (0 : ℝ)..1, G (p, t) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    change (∫ t, (1 : ℝ) • (χ (-(0 - t)) • G (p, -(0 - t))) ∂μ) = ∫ t in Set.Ioc 0 1, G (p, t)
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have hχt : χ t = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg ht.1.le]
      exact ht.2.trans (by norm_num))
    simp only [zero_sub, neg_neg, hχt, one_smul]
  rw [← funext heq]
  exact contDiffOn_univ.mp hc

/-- a function smooth at a point agrees near it with a globally smooth one -/
lemma exists_global {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : X → F} {x0 : X} {n : ℕ}
    (h : ContDiffAt ℝ n Ψ x0) : ∃ Ψ' : X → F, ContDiff ℝ n Ψ' ∧ Ψ' =ᶠ[𝓝 x0] Ψ := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually (by simp))
  let f : ContDiffBump x0 := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun x => f x • Ψ x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ Metric.ball x0 δ
    · exact f.contDiffAt.smul (hb x hx)
    · have h1 : x ∉ tsupport f := by
        rw [f.tsupport_eq]
        intro h2
        exact hx (Metric.closedBall_subset_ball (show δ / 2 < δ by linarith) h2)
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
  · filter_upwards [f.eventuallyEq_one] with x hx
    simp only [hx, Pi.one_apply, one_smul]

/-- **Hadamard with flat inputs.** -/
theorem hadamard_flat {E W F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Ψ : E × W → F} {q0 : E}
    (hΨ : ContDiffAt ℝ ∞ Ψ (q0, 0)) {ρ : E → ℝ} {η : E → W} (hρ : ContDiffAt ℝ ∞ ρ q0)
    (hη : ContDiffAt ℝ ∞ η q0) (h0 : ρ q0 = 0) :
    ∃ J : E → F, ContDiffAt ℝ ∞ J q0 ∧
      ∀ᶠ q in 𝓝 q0, Ψ (q, ρ q • η q) - Ψ (q, 0) = ρ q • J q := by
  set ε : E → W := fun q => ρ q • η q with hε
  have hεc : ContDiffAt ℝ ∞ ε q0 := hρ.smul hη
  have hε0 : ε q0 = 0 := by simp [hε, h0]
  -- along the segments everything stays near `(q0, 0)`
  have hseg : ∀ {p : E × W → Prop}, (∀ᶠ z in 𝓝 (q0, 0), p z) →
      ∀ᶠ q in 𝓝 q0, ∀ τ ∈ Icc (0 : ℝ) 1, p (q, τ • ε q) := by
    intro p hp
    have := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (x₀ := q0) (P := fun q τ => p (q, τ • ε q)) (fun τ _ => by
        have c : ContinuousAt (fun y : E × ℝ => (y.1, y.2 • ε y.1)) (q0, τ) :=
          continuousAt_fst.prodMk (continuousAt_snd.smul
            (ContinuousAt.comp (f := Prod.fst) (x := (q0, τ)) hεc.continuousAt continuousAt_fst))
        have c' : Tendsto (fun y : E × ℝ => (y.1, y.2 • ε y.1)) (𝓝 (q0, τ)) (𝓝 (q0, 0)) := by
          have := c.tendsto; simpa only [hε0, smul_zero] using this
        exact c'.eventually hp)
    exact this
  refine ⟨fun q => ∫ τ in (0 : ℝ)..1, fderiv ℝ Ψ (q, τ • ε q) (0, η q), ?_, ?_⟩
  · refine contDiffAt_infty.2 fun n => ?_
    obtain ⟨Ψ', hΨ', he⟩ := exists_global (n := n + 1) (hΨ.of_le (by exact_mod_cast le_top))
    have hM : ContDiff ℝ (n : ℕ∞) (fun z : (E × W × W) × ℝ =>
        fderiv ℝ Ψ' (z.1.1, z.2 • z.1.2.1) ((0 : E), z.1.2.2)) := by
      have a : ContDiff ℝ n (fderiv ℝ Ψ') := hΨ'.fderiv_right (by norm_cast)
      exact (a.comp (by fun_prop)).clm_apply (by fun_prop)
    have hI := (contDiff_param_integral _ hM).contDiffAt (x := (q0, ε q0, η q0))
    have hq : ContDiffAt ℝ n (fun q => (q, ε q, η q)) q0 :=
      contDiffAt_id.prodMk ((contDiffAt_infty.1 hεc n).prodMk (contDiffAt_infty.1 hη n))
    refine (ContDiffAt.comp q0 hI hq).congr_of_eventuallyEq ?_
    filter_upwards [hseg he.eventuallyEq_nhds] with q hq
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    change fderiv ℝ Ψ (q, τ • ε q) (0, η q) = fderiv ℝ Ψ' (q, τ • ε q) (0, η q)
    rw [(hq τ hτ).fderiv_eq]
  · obtain ⟨Ψ', hΨ', he⟩ := exists_global (n := 1) (hΨ.of_le (by exact_mod_cast le_top))
    filter_upwards [hseg he.eventuallyEq_nhds] with q hq
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => Ψ' (q, τ • ε q))
        (fderiv ℝ Ψ' (q, τ • ε q) (0, ε q)) τ := by
      intro τ
      have h1 : HasDerivAt (fun τ : ℝ => (q, τ • ε q)) ((0 : E), ε q) τ := by
        have := (hasDerivAt_id τ).smul_const (ε q)
        rw [one_smul] at this
        exact (hasDerivAt_const τ q).prodMk this
      exact ((hΨ'.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ h1
    have hc : Continuous fun τ : ℝ => fderiv ℝ Ψ' (q, τ • ε q) (0, ε q) :=
      ((hΨ'.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      (hc.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul] at hF
    have e1 : Ψ' (q, ε q) = Ψ (q, ε q) := by
      have := (hq 1 (by simp)).self_of_nhds; simpa only [one_smul] using this
    have e0 : Ψ' (q, 0) = Ψ (q, 0) := by
      have := (hq 0 (by simp)).self_of_nhds; simpa only [zero_smul] using this
    rw [e1, e0] at hF
    rw [← hF, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    change fderiv ℝ Ψ' (q, τ • ε q) (0, ε q) = ρ q • fderiv ℝ Ψ (q, τ • ε q) (0, η q)
    rw [(hq τ hτ).fderiv_eq, ← map_smul]
    simp [hε]

end M497847
end Part13

section Part14
/-! Part 14: `TT` and `BB` are smooth at the admissible side data with `s ≥ 0` (off the other arcs). -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

lemma Sg_ne {σ : ℝ × ℝ × ℝ} (h : Sg σ) : 0 < σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2 := by
  by_contra hn
  have h0 : σ.1 = 0 := by nlinarith [sq_nonneg σ.1, sq_nonneg σ.2.1, sq_nonneg σ.2.2]
  have h1 : σ.2.1 = 0 := by nlinarith [sq_nonneg σ.1, sq_nonneg σ.2.1, sq_nonneg σ.2.2]
  have h2 : σ.2.2 = 0 := by nlinarith [sq_nonneg σ.1, sq_nonneg σ.2.1, sq_nonneg σ.2.2]
  have := h.2.2
  rw [h0, h1, h2] at this
  simp [dl_nonpos] at this

/-- `N` and `R` of the formula for `TT` -/
noncomputable def Nn (σ : ℝ × ℝ × ℝ) : ℝ :=
  (σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2 + (σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2 + (σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2
noncomputable def Rr (σ : ℝ × ℝ × ℝ) : ℝ :=
  √48 * (σ.1 * σ.2.1 * σ.2.2 * √(σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2))

lemma TT_def (σ : ℝ × ℝ × ℝ) : TT σ = Tx ((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2)
    ((σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2) (Rr σ) := rfl

lemma Rr_sq (σ : ℝ × ℝ × ℝ) : Rr σ ^ 2 =
    3 * (2 * ((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2 * (σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2
      + (σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2 * (σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2
      + (σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2 * (σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2)
      - (((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ^ 2 + ((σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ^ 2
        + ((σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2) ^ 2)) := by
  rw [Rr, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring

lemma Nn_pos {σ : ℝ × ℝ × ℝ} (h : 0 < σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2) : 0 < Nn σ := by
  unfold Nn
  by_contra hn
  have e1 : σ.2.1 ^ 2 + σ.2.2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (σ.2.1 ^ 2 + σ.2.2 ^ 2), sq_nonneg (σ.1 ^ 2 + σ.2.2 ^ 2),
      sq_nonneg (σ.1 ^ 2 + σ.2.1 ^ 2)]
  have e2 : σ.1 ^ 2 + σ.2.2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (σ.2.1 ^ 2 + σ.2.2 ^ 2), sq_nonneg (σ.1 ^ 2 + σ.2.2 ^ 2),
      sq_nonneg (σ.1 ^ 2 + σ.2.1 ^ 2)]
  nlinarith [sq_nonneg σ.2.1, sq_nonneg σ.2.2, sq_nonneg σ.1]

lemma NR_pos {σ : ℝ × ℝ × ℝ} (h : 0 < σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2)
    (h0 : 0 ≤ σ.1) (h1 : 0 ≤ σ.2.1) (h2 : 0 ≤ σ.2.2) : 0 < Nn σ + Rr σ := by
  have : 0 ≤ Rr σ := by unfold Rr; positivity
  linarith [Nn_pos h]

lemma Nn_cd : ContDiff ℝ ∞ Nn := by
  unfold Nn
  have a : ContDiff ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.1) := contDiff_fst
  have b : ContDiff ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.2.1) := contDiff_fst.comp contDiff_snd
  have c : ContDiff ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.2.2) := contDiff_snd.comp contDiff_snd
  fun_prop

lemma Rr_cd {σ : ℝ × ℝ × ℝ} (h : 0 < σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2) : ContDiffAt ℝ ∞ Rr σ := by
  unfold Rr
  have a : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.1) σ := contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.2.1) σ := (contDiff_fst.comp contDiff_snd).contDiffAt
  have c : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.2.2) σ := (contDiff_snd.comp contDiff_snd).contDiffAt
  exact contDiffAt_const.mul (((a.mul b).mul c).mul ((((a.pow 2).add (b.pow 2)).add (c.pow 2)).sqrt h.ne'))

lemma ofReal_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => ((f y : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x h

lemma TT_cd {σ : ℝ × ℝ × ℝ} (h : 0 < σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2) (hN : Nn σ + Rr σ ≠ 0) :
    ContDiffAt ℝ ∞ TT σ := by
  have a : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.1) σ := contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.2.1) σ := (contDiff_fst.comp contDiff_snd).contDiffAt
  have c : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => σ.2.2) σ := (contDiff_snd.comp contDiff_snd).contDiffAt
  have hh : TT = fun σ => ((-2 / (Nn σ + Rr σ) : ℝ) : ℂ) *
      cen ((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2) := rfl
  rw [hh]
  unfold cen
  refine (ofReal_cd (contDiffAt_const.div (Nn_cd.contDiffAt.add (Rr_cd h)) hN)).mul
    ((((ofReal_cd ?_).mul contDiffAt_const).add ((ofReal_cd ?_).mul contDiffAt_const)).add
      ((ofReal_cd ?_).mul contDiffAt_const))
  · exact ((b.pow 2).add (c.pow 2)).pow 2
  · exact ((a.pow 2).add (c.pow 2)).pow 2
  · exact ((a.pow 2).add (b.pow 2)).pow 2

lemma TT_norm_sq {σ : ℝ × ℝ × ℝ} (hN : Nn σ + Rr σ ≠ 0) :
    ‖TT σ‖ ^ 2 = (Nn σ - Rr σ) / (Nn σ + Rr σ) := by
  rw [TT_def, Tx_norm hN (Rr_sq σ)]; rfl

lemma TT_mul_sw {σ : ℝ × ℝ × ℝ} (h1 : Nn σ + Rr σ ≠ 0) (h2 : Nn σ - Rr σ ≠ 0) :
    TT σ * TT (sw σ) = 1 := by
  have hs : TT (sw σ) = ((-2 / (Nn σ - Rr σ) : ℝ) : ℂ) * (starRingEnd ℂ)
      (cen ((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2)) := by
    have e1 : Nn (sw σ) = Nn σ := by simp only [Nn, sw]; ring
    have e2 : Rr (sw σ) = -Rr σ := by
      simp only [Rr, sw]
      rw [show (-σ.1) ^ 2 + σ.2.2 ^ 2 + σ.2.1 ^ 2 = σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2 by ring]; ring
    have e3 : TT (sw σ) = ((-2 / (Nn (sw σ) + Rr (sw σ)) : ℝ) : ℂ) *
      cen (((sw σ).2.1 ^ 2 + (sw σ).2.2 ^ 2) ^ 2) (((sw σ).1 ^ 2 + (sw σ).2.2 ^ 2) ^ 2)
        (((sw σ).1 ^ 2 + (sw σ).2.1 ^ 2) ^ 2) := rfl
    rw [e3, e1, e2, ← sub_eq_add_neg]
    congr 1
    apply Complex.ext
    · rw [Complex.conj_re, cen_re, cen_re]; simp only [sw]; ring
    · rw [Complex.conj_im, cen_im, cen_im]; simp only [sw]; ring
  have hT : TT σ = ((-2 / (Nn σ + Rr σ) : ℝ) : ℂ) *
      cen ((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2) := rfl
  have hn := TT_norm_sq h1
  set C := cen ((σ.2.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.2 ^ 2) ^ 2) ((σ.1 ^ 2 + σ.2.1 ^ 2) ^ 2)
  rw [hT, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hn
  have hC : ‖C‖ ^ 2 * 4 = (Nn σ - Rr σ) * (Nn σ + Rr σ) := by
    field_simp at hn; linarith
  rw [hT, hs]
  have : C * (starRingEnd ℂ) C = ((‖C‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc _ = ((-2 / (Nn σ + Rr σ) * (-2 / (Nn σ - Rr σ)) : ℝ) : ℂ) * (C * (starRingEnd ℂ) C) := by
        push_cast; ring
    _ = ((-2 / (Nn σ + Rr σ) * (-2 / (Nn σ - Rr σ)) * ‖C‖ ^ 2 : ℝ) : ℂ) := by rw [this]; push_cast; ring
    _ = 1 := by
        rw [show -2 / (Nn σ + Rr σ) * (-2 / (Nn σ - Rr σ)) * ‖C‖ ^ 2 = 1 by
          field_simp; linarith]
        simp

lemma phs_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    (h : ContDiffAt ℝ ∞ f x) (h0 : f x ≠ 0) : ContDiffAt ℝ ∞ (fun y => phs (f y)) x := by
  have : (fun y => phs (f y)) = fun y => ((‖f y‖⁻¹ : ℝ) : ℂ) * f y := by
    funext y; rw [phs, div_eq_inv_mul]; push_cast; rfl
  rw [this]
  exact (ofReal_cd ((h.norm ℝ h0).inv (norm_ne_zero_iff.2 h0))).mul h

lemma phs_norm {z : ℂ} (h : z ≠ 0) : ‖phs z‖ = 1 := by
  rw [phs, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

lemma phs_pos_mul {c : ℝ} (hc : 0 < c) (z : ℂ) : phs ((c : ℂ) * z) = phs z := by
  have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [phs, phs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  push_cast; rw [mul_div_mul_left _ _ this]

lemma ee_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => ee (f y)) x :=
  ee_contDiff.contDiffAt.comp x h

/-- smoothness of the phase factor -/
lemma bt_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → ℂ} {u a b : E → ℝ} {x : E}
    (hT : ContDiffAt ℝ ∞ T x) (hu : ContDiffAt ℝ ∞ u x) (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (h0 : kk (T x) (u x) (a x) (b x) ≠ 0)
    (h1 : ‖Vv (T x) (u x) (a x) (b x)‖ ^ 2 + (u x * a x * b x) ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => bt (T y) (u y) (a y) (b y)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => (2 * u y + a y) / 3) x :=
    ((contDiffAt_const.mul hu).add ha).div_const _
  have hV : ContDiffAt ℝ ∞ (fun y => Vv (T y) (u y) (a y) (b y)) x := by
    unfold Vv
    refine ((Complex.conjCLE.contDiff.contDiffAt.comp x hT).mul (ee_cd (contDiffAt_const.mul hc))).mul
      ((((ofReal_cd hu).mul (ee_cd hu)).add ((ofReal_cd ha).mul (ee_cd ?_))).add
        ((ofReal_cd hb).mul (ee_cd ?_)))
    · exact (contDiffAt_const.mul hu).add ha
    · exact hu.add ha
  have hk : ContDiffAt ℝ ∞ (fun y => kk (T y) (u y) (a y) (b y)) x := by
    unfold kk
    exact (ofReal_cd (((hV.norm_sq ℝ).add (((hu.mul ha).mul hb).pow 2)).sqrt h1)).add hV
  unfold bt
  exact (ee_cd hc).mul (phs_cd hk h0)

/-- interior: `G > 0` gives `kk ≠ 0` -/
lemma kk_ne {T : ℂ} {u a b : ℝ} (h : 0 < u * a * b) : kk T u a b ≠ 0 := by
  intro h0
  have h1 : ‖Vv T u a b‖ < √(‖Vv T u a b‖ ^ 2 + (u * a * b) ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h2 : Vv T u a b = -((√(‖Vv T u a b‖ ^ 2 + (u * a * b) ^ 2) : ℝ) : ℂ) := by
    unfold kk at h0; linear_combination h0
  have h3 : ‖Vv T u a b‖ = √(‖Vv T u a b‖ ^ 2 + (u * a * b) ^ 2) := by
    conv_lhs => rw [h2, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact absurd h3 h1.ne

/-- a smooth function that agrees with `BB` on the admissible side data -/
def SmB (σ₀ : ℝ × ℝ × ℝ) : Prop :=
  ∃ B : ℝ × ℝ × ℝ → ℂ, ContDiffAt ℝ ∞ B σ₀ ∧ ∀ᶠ σ in 𝓝 σ₀, Sg σ → BB σ = B σ

lemma dl_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => dl (f y)) x := dl_contDiff.contDiffAt.comp x h

lemma BB_interior {σ : ℝ × ℝ × ℝ} (h0 : 0 < σ.1) (h1 : 0 < σ.2.1) (h2 : 0 < σ.2.2) : SmB σ := by
  have hp : 0 < σ.1 ^ 2 + σ.2.1 ^ 2 + σ.2.2 ^ 2 := by positivity
  have hG : 0 < dl σ.1 * dl σ.2.1 * dl σ.2.2 := mul_pos (mul_pos (dl_pos h0) (dl_pos h1)) (dl_pos h2)
  refine ⟨fun σ => bt (TT σ) (dl σ.1) (dl σ.2.1) (dl σ.2.2),
    bt_cd (TT_cd hp (NR_pos hp h0.le h1.le h2.le).ne') (dl_cd contDiffAt_fst)
      (dl_cd (contDiff_fst.comp contDiff_snd).contDiffAt)
      (dl_cd (contDiff_snd.comp contDiff_snd).contDiffAt) (kk_ne hG) (by positivity), ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h0)] with s hs _
  exact if_pos (le_of_lt hs)

end M497847
end Part14

section Part15
/-! Part 15: the phase `BB` glues smoothly across the Moebius band `s = 0`. -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

lemma ee_third : ee (1 / 3) = v2 := by
  have h : 2 * π * (1 / 3) = π - π / 3 := by ring
  apply Complex.ext
  · rw [ee_re, h, Real.cos_pi_sub, Real.cos_pi_div_three]; simp [v2]; norm_num
  · rw [ee_im, h, Real.sin_pi_sub, Real.sin_pi_div_three]; simp [v2]

/-- the two square roots agree when `ω z` is within `1/6` turn of `1` -/
lemma phs_glue {z : ℂ} (hz : ‖z‖ = 1) (h : 1 / 2 < (v2 * z).re) :
    1 + z ≠ 0 ∧ 1 + v2 * (starRingEnd ℂ) z ≠ 0 ∧
      phs (1 + z) = v2 * z * phs (1 + v2 * (starRingEnd ℂ) z) := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← nsq, hz]; norm_num
  have h3 := sq3
  have hv : ‖v2‖ = 1 := by rw [← ee_third, ee_norm]
  set q : ℝ := 2 * (v2 * z).re - 1 with hq
  have hq0 : 0 < q := by linarith
  set w2 : ℂ := v2 * z * (1 + v2 * (starRingEnd ℂ) z) with hw2
  have key : (1 + z) * (starRingEnd ℂ) w2 = (q : ℂ) := by
    apply Complex.ext
    · simp [hq, hw2, v2, Complex.mul_re, Complex.mul_im]
      ring_nf
      simp only [h3, show √3 ^ 3 = 3 * √3 by rw [pow_succ, h3], show √3 ^ 4 = 9 by
        rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]; norm_num]
      linear_combination (-1 - z.re / 2 - √3 / 2 * z.im) * hz2
    · simp [hq, hw2, v2, Complex.mul_re, Complex.mul_im]
      ring_nf
      simp only [h3, show √3 ^ 3 = 3 * √3 by rw [pow_succ, h3], show √3 ^ 4 = 9 by
        rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]; norm_num]
      linear_combination (√3 / 2 * z.re - z.im / 2) * hz2
  have hne : (1 + z) * (starRingEnd ℂ) w2 ≠ 0 := by
    rw [key]; exact Complex.ofReal_ne_zero.2 hq0.ne'
  have h1 : 1 + z ≠ 0 := left_ne_zero_of_mul hne
  have h2 : w2 ≠ 0 := fun h0 => right_ne_zero_of_mul hne (by rw [h0, map_zero])
  refine ⟨h1, right_ne_zero_of_mul h2, ?_⟩
  have hn : 0 < ‖w2‖ ^ 2 := by positivity
  have e1 : 1 + z = ((q / ‖w2‖ ^ 2 : ℝ) : ℂ) * w2 := by
    have : (starRingEnd ℂ) w2 * w2 = ((‖w2‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn' : ((‖w2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hn', ← this, ← key]; ring
  rw [e1, phs_pos_mul (div_pos hq0 hn), hw2]
  simp only [phs, norm_mul, hv, hz, one_mul]
  ring

lemma Vv_zero (T : ℂ) (g : ℝ) : Vv T 0 g (1 - g) = (starRingEnd ℂ) T * ee (g / 3) := by
  unfold Vv
  have h1 : ee (-2 * ((2 * 0 + g) / 3)) * ee g = ee (g / 3) := by rw [← ee_add]; congr 1; ring
  simp only [mul_zero, zero_add, Complex.ofReal_zero, zero_mul]
  rw [← h1]; push_cast; simp only [mul_zero, zero_add]; ring

/-- the identity behind the gluing -/
lemma bt_glue {T : ℂ} (hT : T ≠ 0) (g : ℝ)
    (h : ‖T‖ / 2 < (v2 * ((starRingEnd ℂ) T * ee (g / 3))).re) :
    kk T 0 g (1 - g) ≠ 0 ∧ kk T⁻¹ 0 (1 - g) g ≠ 0 ∧
      bt T 0 g (1 - g) = ee g * bt T⁻¹ 0 (1 - g) g / phs T := by
  have hr : 0 < ‖T‖ := norm_pos_iff.2 hT
  have hrc : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  set z : ℂ := (starRingEnd ℂ) (phs T) * ee (g / 3) with hz
  have hTp : T = ‖T‖ * phs T := by rw [phs]; field_simp
  have hpn : ‖phs T‖ = 1 := phs_norm hT
  have hp0 : phs T ≠ 0 := norm_ne_zero_iff.1 (by rw [hpn]; exact one_ne_zero)
  have hpp : phs T * (starRingEnd ℂ) (phs T) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hpn]; norm_num
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_mul, RCLike.norm_conj, hpn, ee_norm, one_mul]
  have hV : (starRingEnd ℂ) T * ee (g / 3) = ‖T‖ * z := by
    conv_lhs => rw [hTp]
    rw [map_mul, Complex.conj_ofReal, hz]; ring
  have hre : 1 / 2 < (v2 * z).re := by
    rw [hV, show v2 * (‖T‖ * z) = ‖T‖ * (v2 * z) by ring, Complex.re_ofReal_mul] at h
    by_contra hn
    have := mul_le_mul_of_nonneg_left (not_lt.1 hn) hr.le
    linarith
  obtain ⟨h1, h2, h3⟩ := phs_glue hz1 hre
  -- first side
  have k1 : kk T 0 g (1 - g) = ‖T‖ * (1 + z) := by
    unfold kk
    rw [Vv_zero, hV, norm_mul, hz1, mul_one, Complex.norm_real, norm_norm]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq hr.le]; ring
  -- second side
  have hw : (starRingEnd ℂ) z = phs T * ee (-(g / 3)) := by
    rw [hz, map_mul, Complex.conj_conj, ee_neg]
    congr 1
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, ee_norm]; simp
  have hV2 : (starRingEnd ℂ) T⁻¹ * ee ((1 - g) / 3) = ((‖T‖⁻¹ : ℝ) : ℂ) * (v2 * (starRingEnd ℂ) z) := by
    have e1 : (starRingEnd ℂ) T⁻¹ = ((‖T‖⁻¹ : ℝ) : ℂ) * phs T := by
      rw [map_inv₀]
      conv_lhs => rw [hTp]
      rw [map_mul, Complex.conj_ofReal, mul_inv]
      push_cast
      congr 1
      exact inv_eq_of_mul_eq_one_left hpp
    rw [e1, hw, ← ee_third, show (1 - g) / 3 = 1 / 3 + -(g / 3) by ring, ee_add]; ring
  have hz2n : ‖v2 * (starRingEnd ℂ) z‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hz1, ← ee_third, ee_norm, one_mul]
  have k2 : kk T⁻¹ 0 (1 - g) g = ((‖T‖⁻¹ : ℝ) : ℂ) * (1 + v2 * (starRingEnd ℂ) z) := by
    have hVv := Vv_zero T⁻¹ (1 - g)
    rw [sub_sub_cancel, hV2] at hVv
    unfold kk
    rw [hVv, norm_mul, hz2n, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by positivity)]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [k1]; exact mul_ne_zero hrc h1
  · rw [k2]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) h2
  · unfold bt
    rw [k1, k2, phs_pos_mul hr, phs_pos_mul (by positivity), h3, eq_div_iff hp0]
    have e3 : ee g * ee ((2 * 0 + (1 - g)) / 3) = ee ((2 * 0 + g) / 3) * (v2 * ee (g / 3)) := by
      rw [← ee_third, ← ee_add, ← ee_add, ← ee_add]; congr 1; ring
    calc ee ((2 * 0 + g) / 3) * (v2 * z * phs (1 + v2 * (starRingEnd ℂ) z)) * phs T
        = ee ((2 * 0 + g) / 3) * (v2 * ee (g / 3)) * (phs T * (starRingEnd ℂ) (phs T))
          * phs (1 + v2 * (starRingEnd ℂ) z) := by rw [hz]; ring
      _ = _ := by rw [hpp, ← e3]; ring

/-- plane trigonometry: two angles of the same sign and size at most `π/3` -/
lemma cos_diff_aux {x s X Y : ℝ} (hx : 1 / 2 ≤ x) (hX : 1 / 2 ≤ X) (h1 : x ^ 2 + s ^ 2 = 1)
    (h2 : X ^ 2 + Y ^ 2 = 1) (hs : 0 < s * Y) : 1 / 2 < x * X + s * Y := by
  have hs0 : s ≠ 0 := left_ne_zero_of_mul hs.ne'
  have hY0 : Y ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hs2 : 0 < s ^ 2 := by positivity
  have hY2 : 0 < Y ^ 2 := by positivity
  have hx1 : x < 1 := by nlinarith
  have hX1 : X < 1 := by nlinarith
  rcases le_total x X with h | h
  · have : Y ^ 2 ≤ s ^ 2 := by nlinarith
    have : Y ^ 2 ≤ s * Y := by
      refine (abs_le_of_sq_le_sq' ?_ hs.le).2
      nlinarith
    nlinarith
  · have : s ^ 2 ≤ Y ^ 2 := by nlinarith
    have : s ^ 2 ≤ s * Y := by
      refine (abs_le_of_sq_le_sq' ?_ hs.le).2
      nlinarith
    nlinarith

lemma M_angle {σ : ℝ × ℝ × ℝ} (h : Sg σ) (h0 : σ.1 = 0) :
    ‖TT σ‖ = 1 ∧ 1 / 2 < (v2 * ((starRingEnd ℂ) (TT σ) * ee (dl σ.2.1 / 3))).re := by
  have hp := Sg_ne h
  obtain ⟨s, a, b⟩ := σ
  simp only at h0
  subst h0
  obtain ⟨ha, hb, hg⟩ := h
  simp only [neg_zero, dl_nonpos le_rfl, zero_add] at ha hb hg hp
  have hR : Rr (0, a, b) = 0 := by simp [Rr]
  have hN := Nn_pos (σ := (0, a, b)) (by simpa using hp)
  have hn1 : ‖TT (0, a, b)‖ = 1 := by
    have := TT_norm_sq (σ := (0, a, b)) (by rw [hR, add_zero]; exact hN.ne')
    rw [hR, sub_zero, add_zero, div_self hN.ne'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨hn1, ?_⟩
  set D := a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4 with hD
  have hND : Nn (0, a, b) = 2 * D := by simp only [Nn, hD]; ring
  have hD0 : 0 < D := by linarith
  have hTT : TT (0, a, b) = ((-2 / (2 * D) : ℝ) : ℂ) *
      cen ((a ^ 2 + b ^ 2) ^ 2) ((0 ^ 2 + b ^ 2) ^ 2) ((0 ^ 2 + a ^ 2) ^ 2) := by
    have : TT (0, a, b) = ((-2 / (Nn (0, a, b) + Rr (0, a, b)) : ℝ) : ℂ) *
      cen ((a ^ 2 + b ^ 2) ^ 2) ((0 ^ 2 + b ^ 2) ^ 2) ((0 ^ 2 + a ^ 2) ^ 2) := rfl
    rw [this, hR, add_zero, hND]
  have hX : (TT (0, a, b)).re = -((4 * a ^ 2 * b ^ 2 + a ^ 4 + b ^ 4) / (2 * D)) := by
    rw [hTT, Complex.re_ofReal_mul, cen_re]; field_simp; ring
  have hY : (TT (0, a, b)).im = -(√3 / 2 * ((a ^ 4 - b ^ 4) / D)) := by
    rw [hTT, Complex.im_ofReal_mul, cen_im]; field_simp; ring
  set X := (4 * a ^ 2 * b ^ 2 + a ^ 4 + b ^ 4) / (2 * D) with hXd
  set Y := √3 / 2 * ((a ^ 4 - b ^ 4) / D) with hYd
  have hXY : X ^ 2 + Y ^ 2 = 1 := by
    have := nsq (TT (0, a, b))
    rw [hn1, hX, hY] at this; linarith
  have hX2 : 1 / 2 ≤ X := by
    rw [hXd, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  set g := dl a with hgd
  set α := 2 * π * ((g - 1 / 2) / 3) with hα
  have hg0 : 0 ≤ g := dl_nonneg a
  have hg1 : g ≤ 1 := by linarith [dl_nonneg b]
  have hπ := Real.pi_pos
  have hal : |α| ≤ π / 3 := by
    rw [abs_le, hα]; constructor <;> nlinarith
  have hc : 1 / 2 ≤ cos α := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hal
  have hee : v2 * ee (g / 3) = -ee ((g - 1 / 2) / 3) := by
    have hhalf : ee (1 / 2) = -1 := by
      apply Complex.ext
      · rw [ee_re, show 2 * π * (1 / 2) = π by ring]; simp
      · rw [ee_im, show 2 * π * (1 / 2) = π by ring]; simp
    rw [← ee_third, ← ee_add, show 1 / 3 + g / 3 = 1 / 2 + (g - 1 / 2) / 3 by ring, ee_add, hhalf]
    ring
  have hval : (v2 * ((starRingEnd ℂ) (TT (0, a, b)) * ee (g / 3))).re = cos α * X + sin α * Y := by
    rw [show v2 * ((starRingEnd ℂ) (TT (0, a, b)) * ee (g / 3))
      = (v2 * ee (g / 3)) * (starRingEnd ℂ) (TT (0, a, b)) by ring, hee, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, ee_re, ee_im, hX, hY]
    ring
  change 1 / 2 < (v2 * ((starRingEnd ℂ) (TT (0, a, b)) * ee (g / 3))).re
  rw [hval]
  have h3 : 0 < √3 := by positivity
  rcases lt_trichotomy a b with hab | hab | hab
  · have hgl : g < 1 / 2 := by
      have := dl_strictMonoOn (mem_Ici.2 ha) (mem_Ici.2 hb) hab
      linarith
    have hsin : sin α < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by rw [hα]; nlinarith) (by linarith [(abs_le.1 hal).1])
    have hYn : Y < 0 := by
      have : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
      rw [hYd]
      exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hD0)
    exact cos_diff_aux hc hX2 (Real.cos_sq_add_sin_sq α) hXY (mul_pos_of_neg_of_neg hsin hYn)
  · have hg2 : g = 1 / 2 := by rw [← hab] at hg; linarith
    have hα0 : α = 0 := by rw [hα, hg2]; ring
    have hY0 : Y = 0 := by rw [hYd, hab]; ring
    rw [hY0] at hXY
    rw [hα0, hY0, Real.cos_zero]
    nlinarith
  · have hgl : 1 / 2 < g := by
      have := dl_strictMonoOn (mem_Ici.2 hb) (mem_Ici.2 ha) hab
      linarith
    have hsin : 0 < sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by rw [hα]; exact mul_pos (by positivity) (by linarith))
        (by linarith [(abs_le.1 hal).2])
    have hYn : 0 < Y := by
      have : b ^ 4 < a ^ 4 := pow_lt_pow_left₀ hab hb (by norm_num)
      rw [hYd]
      exact mul_pos (by positivity) (div_pos (by linarith) hD0)
    exact cos_diff_aux hc hX2 (Real.cos_sq_add_sin_sq α) hXY (mul_pos hsin hYn)

lemma kk_ne' {T : ℂ} {u a b : ℝ} (h : kk T u a b ≠ 0) :
    ‖Vv T u a b‖ ^ 2 + (u * a * b) ^ 2 ≠ 0 := by
  intro h0
  apply h
  have h1 : ‖Vv T u a b‖ = 0 := by
    nlinarith [sq_nonneg ‖Vv T u a b‖, sq_nonneg (u * a * b), norm_nonneg (Vv T u a b)]
  unfold kk
  rw [h0, norm_eq_zero.1 h1]; simp

theorem BB_band {σ : ℝ × ℝ × ℝ} (h : Sg σ) (h0 : σ.1 = 0) : SmB σ := by
  obtain ⟨hn, hang⟩ := M_angle h h0
  have hp := Sg_ne h
  have hR : Rr σ = 0 := by simp [Rr, h0]
  have hN := Nn_pos hp
  have hT0 : TT σ ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hTc := TT_cd hp (by rw [hR, add_zero]; exact hN.ne')
  have c1 : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => dl σ.1) σ := dl_cd contDiffAt_fst
  have c1' : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => dl (-σ.1)) σ := dl_cd contDiffAt_fst.neg
  have c2 : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => dl σ.2.1) σ :=
    dl_cd (contDiff_fst.comp contDiff_snd).contDiffAt
  have hTi : ContDiffAt ℝ ∞ (fun σ => (TT σ)⁻¹) σ := hTc.inv hT0
  obtain ⟨g1, g2, -⟩ := bt_glue hT0 (dl σ.2.1) (by rw [hn]; exact hang)
  have hd : dl σ.1 = 0 := by rw [h0]; exact dl_nonpos le_rfl
  have hd' : dl (-σ.1) = 0 := by rw [h0, neg_zero]; exact dl_nonpos le_rfl
  refine ⟨fun σ => bt (TT σ) (dl σ.1) (dl σ.2.1) (1 - dl σ.2.1 - dl σ.1)
      + (ee (dl σ.2.1) * bt (TT σ)⁻¹ (dl (-σ.1)) (1 - dl σ.2.1 - dl (-σ.1)) (dl σ.2.1) * (phs (TT σ))⁻¹
        - ee (dl σ.2.1) * bt (TT σ)⁻¹ 0 (1 - dl σ.2.1) (dl σ.2.1) * (phs (TT σ))⁻¹), ?_, ?_⟩
  · have hph : ContDiffAt ℝ ∞ (fun σ => (phs (TT σ))⁻¹) σ := (phs_cd hTc hT0).inv
      (norm_ne_zero_iff.1 (by rw [phs_norm hT0]; exact one_ne_zero))
    have k1 : kk (TT σ) (dl σ.1) (dl σ.2.1) (1 - dl σ.2.1 - dl σ.1) ≠ 0 := by
      rw [hd, sub_zero]; exact g1
    have k2 : kk (TT σ)⁻¹ (dl (-σ.1)) (1 - dl σ.2.1 - dl (-σ.1)) (dl σ.2.1) ≠ 0 := by
      rw [hd', sub_zero]; exact g2
    refine (bt_cd hTc c1 c2 ((contDiffAt_const.sub c2).sub c1) k1 (kk_ne' k1)).add
      ((((ee_cd c2).mul (bt_cd hTi c1' ((contDiffAt_const.sub c2).sub c1') c2 k2 (kk_ne' k2))).mul
        hph).sub (((ee_cd c2).mul (bt_cd hTi contDiffAt_const (contDiffAt_const.sub c2) c2 g2
          (kk_ne' g2))).mul hph))
  · have e1 : ∀ᶠ τ in 𝓝 σ, TT τ ≠ 0 := hTc.continuousAt.eventually_ne hT0
    have hRc := (Rr_cd hp).continuousAt
    have hNc := Nn_cd.continuous.continuousAt (x := σ)
    have e2 : ∀ᶠ τ in 𝓝 σ, Nn τ + Rr τ ≠ 0 :=
      (hNc.add hRc).eventually_ne (by rw [Pi.add_apply, hR, add_zero]; exact hN.ne')
    have e3 : ∀ᶠ τ in 𝓝 σ, Nn τ - Rr τ ≠ 0 :=
      (hNc.sub hRc).eventually_ne (by rw [Pi.sub_apply, hR, sub_zero]; exact hN.ne')
    have e4 : ∀ᶠ τ in 𝓝 σ, ‖TT τ‖ / 2 < (v2 * ((starRingEnd ℂ) (TT τ) * ee (dl τ.2.1 / 3))).re := by
      refine ContinuousAt.eventually_lt (hTc.continuousAt.norm.div_const 2) ?_ (by rw [hn]; exact hang)
      exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
        ((Complex.continuous_conj.continuousAt.comp hTc.continuousAt).mul
          (ee_cd (c2.div_const 3)).continuousAt))
    filter_upwards [e1, e2, e3, e4] with τ f1 f2 f3 f4 hτ
    have hsum := hτ.2.2
    rcases le_or_gt 0 τ.1 with hs | hs
    · have : dl (-τ.1) = 0 := dl_nonpos (by linarith)
      rw [this] at hsum ⊢
      rw [BB, if_pos hs, sub_zero, sub_self, add_zero,
        show 1 - dl τ.2.1 - dl τ.1 = dl τ.2.2 by linarith]
    · have hu : dl τ.1 = 0 := dl_nonpos hs.le
      rw [hu] at hsum ⊢
      obtain ⟨-, -, g3⟩ := bt_glue f1 (dl τ.2.1) f4
      have hsw : TT (sw τ) = (TT τ)⁻¹ := eq_inv_of_mul_eq_one_right (TT_mul_sw f2 f3)
      rw [BB, if_neg (not_le.2 hs), sub_zero, g3, hsw,
        show 1 - dl τ.2.1 - dl (-τ.1) = dl τ.2.2 by linarith]
      ring

end M497847
end Part15

section Part16
/-! Part 16: the scale `lam` depends smoothly on the sides, `TT` of the sides of `T` is `T`,
and the definitions shared by the two local analyses. -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

/-- `Γ` is the induced motion, read on all of `ℂ²` minus the origin -/
def Desc (f : ℝ × ℝ → ℂ) (Γ : ℝ × (ℂ × ℂ) → ℂ × ℂ) : Prop :=
  ∀ (t x : ℝ) (σ : ℝ × ℝ × ℝ) (c : ℝ), Sg σ → 0 < c →
    (0 ≤ σ.1 ∨ (TT σ ≠ 0 ∧ TT (ac f t x σ) ≠ 0)) →
    Γ (t, ws c (HZ (ee x) σ)) = NN (HZ (f (t, x)) (ac f t x σ))

/-- `√(1 + w/4)` near `w = 0` -/
noncomputable def Cc (w : ℂ) : ℂ := (1 + w / 4) ^ (1 / 2 : ℂ)
/-- the root of `ζ - ζ⁻¹ = r² e^{iθ}` near `1` -/
noncomputable def zt (θ r : ℝ) : ℂ := Cc (pol θ r) + (r : ℂ) ^ 2 * Complex.exp (θ * Complex.I) / 2

lemma dl_deriv_nonpos {s : ℝ} (h : s ≤ 0) : HasDerivAt dl 0 s := by
  have h1 : HasDerivAt dl (deriv dl s) s := (dl_contDiff.differentiable (by simp) s).hasDerivAt
  have : IsLocalMin dl s := Filter.Eventually.of_forall fun y => by rw [dl_nonpos h]; exact dl_nonneg y
  rwa [this.deriv_eq_zero] at h1

/-- derivative of `x ↦ dl (x a)` at `x > 0` is `≥ 0`, and `> 0` if `a > 0` -/
lemma dl_scale {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun y => dl (y * a)) d x ∧ 0 ≤ d ∧ (0 < a → 0 < d) := by
  have hm : HasDerivAt (fun y : ℝ => y * a) a x := by simpa using (hasDerivAt_id x).mul_const a
  rcases le_or_gt a 0 with h | h
  · refine ⟨0 * a, HasDerivAt.comp (h₂ := dl) (h := fun y : ℝ => y * a) x (dl_deriv_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.le h)) hm, by simp,
      fun h' => absurd h' (not_lt.2 h)⟩
  · have hxa := mul_pos hx h
    have hd : 0 < dl (x * a) * (exp ((x * a)⁻¹ - 1) * ((x * a) ^ 2)⁻¹) * a := by
      have := dl_pos hxa
      positivity
    exact ⟨_, HasDerivAt.comp (h₂ := dl) (h := fun y : ℝ => y * a) x (dl_hasDerivAt hxa) hm, hd.le, fun _ => hd⟩

/-- total gap with a signed first side -/
noncomputable def tot4 (l : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  dl (x * l.1) + dl (x * -l.1) + dl (x * l.2.1) + dl (x * l.2.2)

lemma tot4_eq {l : ℝ × ℝ × ℝ} {x : ℝ} (hx : 0 < x) : tot4 l x = tot (|l.1|, max l.2.1 0, l.2.2) x := by
  unfold tot4 tot
  have e1 : dl (x * l.1) + dl (x * -l.1) = dl (x * |l.1|) := by
    rcases le_total 0 l.1 with h | h
    · rw [abs_of_nonneg h, dl_nonpos (s := x * -l.1) (by nlinarith), add_zero]
    · rw [abs_of_nonpos h, dl_nonpos (s := x * l.1) (by nlinarith), zero_add]
  have e2 : dl (x * l.2.1) = dl (x * max l.2.1 0) := by
    rcases le_total 0 l.2.1 with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, mul_zero, dl_nonpos (s := x * l.2.1) (by nlinarith), dl_nonpos le_rfl]
  simp only [e1, e2]

lemma tot4_root {l : ℝ × ℝ × ℝ} (h : 0 < l.2.2) : ∃! x : ℝ, 0 < x ∧ tot4 l x = 1 := by
  obtain ⟨x, ⟨hx, hx1⟩, hu⟩ := exists_lam (l := (|l.1|, max l.2.1 0, l.2.2)) (abs_nonneg _)
    (le_max_right _ _) h.le (by
      have := abs_nonneg l.1; have := le_max_right l.2.1 0; simp only; linarith)
  exact ⟨x, ⟨hx, by rw [tot4_eq hx]; exact hx1⟩, fun y hy => hu y ⟨hy.1, by rw [← tot4_eq hy.1]; exact hy.2⟩⟩

lemma lam_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : E → ℝ × ℝ × ℝ} {e0 : E} (hL : ContDiffAt ℝ ∞ L e0) (h2 : 0 < (L e0).2.2) :
    ∃ lam : E → ℝ, ContDiffAt ℝ ∞ lam e0 ∧ ∀ᶠ e in 𝓝 e0, 0 < lam e ∧ tot4 (L e) (lam e) = 1 ∧
      (0 ≤ (L e).2.1 → Sg (lam e • L e)) := by
  classical
  let lam : E → ℝ := fun e => if h : 0 < (L e).2.2 then (tot4_root h).choose else 1
  have hlam : ∀ e, 0 < (L e).2.2 → (0 < lam e ∧ tot4 (L e) (lam e) = 1) ∧
      ∀ y, 0 < y ∧ tot4 (L e) y = 1 → y = lam e := by
    intro e h
    have := (tot4_root h).choose_spec
    simp only [lam, dif_pos h]; exact this
  have hev : ∀ᶠ e in 𝓝 e0, 0 < (L e).2.2 :=
    (continuous_snd.comp continuous_snd).continuousAt.comp hL.continuousAt |>.eventually (lt_mem_nhds h2)
  have hL1 : ContDiffAt ℝ ∞ (fun q : E × ℝ => L q.1) (e0, lam e0) :=
    ContDiffAt.comp (e0, lam e0) (g := L) (f := Prod.fst) hL contDiffAt_fst
  have a1 : ContDiffAt ℝ ∞ (fun q : E × ℝ => (L q.1).1) (e0, lam e0) := contDiffAt_fst.comp _ hL1
  have a2 : ContDiffAt ℝ ∞ (fun q : E × ℝ => (L q.1).2.1) (e0, lam e0) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt.comp _ hL1
  have a3 : ContDiffAt ℝ ∞ (fun q : E × ℝ => (L q.1).2.2) (e0, lam e0) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt.comp _ hL1
  have a0 : ContDiffAt ℝ ∞ (fun q : E × ℝ => q.2) (e0, lam e0) := contDiffAt_snd
  obtain ⟨⟨hp, hr⟩, -⟩ := hlam e0 h2
  obtain ⟨d1, k1, n1, -⟩ := dl_scale hp (L e0).1
  obtain ⟨d2, k2, n2, -⟩ := dl_scale hp (-(L e0).1)
  obtain ⟨d3, k3, n3, -⟩ := dl_scale hp (L e0).2.1
  obtain ⟨d4, k4, -, n4⟩ := dl_scale hp (L e0).2.2
  have hd4 := n4 h2
  have hs : ContDiffAt ℝ ∞ lam e0 := by
    refine implicit_contDiffAt (G := fun q : E × ℝ => tot4 (L q.1) q.2) (c := 1)
      (d := d1 + d2 + d3 + d4) ?_ (((k1.add k2).add k3).add k4) (by linarith) hr ?_
    · exact (((dl_cd (a0.mul a1)).add (dl_cd (a0.mul a1.neg))).add (dl_cd (a0.mul a2))).add
        (dl_cd (a0.mul a3))
    · have b1 : ∀ᶠ q : E × ℝ in 𝓝 (e0, lam e0), 0 < (L q.1).2.2 :=
        (continuous_fst.tendsto (e0, lam e0)).eventually hev
      have b2 : ∀ᶠ q : E × ℝ in 𝓝 (e0, lam e0), 0 < q.2 :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds hp)
      filter_upwards [b1, b2] with q c1 c2 c3
      exact ((hlam q.1 c1).2 q.2 ⟨c2, c3⟩).symm
  refine ⟨lam, hs, ?_⟩
  filter_upwards [hev] with e he
  obtain ⟨⟨b1, b2⟩, -⟩ := hlam e he
  refine ⟨b1, b2, fun h => ⟨mul_nonneg b1.le h, mul_nonneg b1.le he.le, ?_⟩⟩
  have : -(lam e • L e).1 = lam e * -(L e).1 := by simp
  rw [this]; exact b2

lemma TT_of_sides {T : ℂ} {l : ℝ × ℝ × ℝ} {m : ℝ} (hm : 0 < m)
    (h0 : l.1 ^ 2 = ‖T - v1‖ + ‖T - v2‖ - ‖T - v0‖)
    (h1 : l.2.1 ^ 2 = ‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖)
    (h2 : l.2.2 ^ 2 = ‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖)
    (h3 : l.1 * l.2.1 * l.2.2 * √(l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2) = √3 * (1 - ‖T‖ ^ 2)) :
    TT (m • l) = T := by
  have hc : (4 * m ^ 4 : ℝ) ≠ 0 := by positivity
  have key := Tx_of_sides T hc
  have e48 : √48 = 4 * √3 := by
    rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsq : √((m * l.1) ^ 2 + (m * l.2.1) ^ 2 + (m * l.2.2) ^ 2)
      = m * √(l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2) := by
    rw [show (m * l.1) ^ 2 + (m * l.2.1) ^ 2 + (m * l.2.2) ^ 2
      = m ^ 2 * (l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2) by ring, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  conv_rhs => rw [← key]
  change Tx (((m * l.2.1) ^ 2 + (m * l.2.2) ^ 2) ^ 2) (((m * l.1) ^ 2 + (m * l.2.2) ^ 2) ^ 2)
    (((m * l.1) ^ 2 + (m * l.2.1) ^ 2) ^ 2)
    (√48 * (m * l.1 * (m * l.2.1) * (m * l.2.2) * √((m * l.1) ^ 2 + (m * l.2.1) ^ 2 + (m * l.2.2) ^ 2))) = _
  congr 1
  · simp only [mul_pow, h1, h2]; ring
  · simp only [mul_pow, h0, h2]; ring
  · simp only [mul_pow, h0, h1]; ring
  · rw [hsq, e48]
    calc _ = 4 * m ^ 4 * √3 * (l.1 * l.2.1 * l.2.2 * √(l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2)) := by ring
      _ = 4 * m ^ 4 * (√3 ^ 2) * (1 - ‖T‖ ^ 2) := by rw [h3]; ring
      _ = _ := by rw [sq3]; ring

end M497847
end Part16

section Part17
/-! Part 17: polar coordinates at the trefoil: the side data of `T = v₂ ζ(θ,r)²`. -/
namespace M497847.Pol
open Real Set Filter Topology
open scoped ContDiff

lemma Cc_sq (w : ℂ) : Cc w ^ 2 = 1 + w / 4 := by
  rw [Cc, ← Complex.cpow_nat_mul]; norm_num

lemma Cc_zero : Cc 0 = 1 := by simp [Cc]

lemma Cc_cd : ContDiffAt ℝ ∞ Cc 0 := by
  have h : AnalyticAt ℂ Cc 0 := by
    unfold Cc
    refine AnalyticAt.cpow (analyticAt_const.add (analyticAt_id.div analyticAt_const (by norm_num)))
      analyticAt_const ?_
    simp
  exact h.contDiffAt.restrict_scalars ℝ

/-- `e^{iθ}` -/
noncomputable def Ei (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma pol_eq (θ r : ℝ) : pol θ r = ((r : ℂ) ^ 2 * Ei θ) ^ 2 := by
  rw [pol, Ei, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  · ring
  · congr 1; push_cast; ring

lemma zt_eq (θ r : ℝ) : zt θ r = Cc (pol θ r) + (r : ℂ) ^ 2 * Ei θ / 2 := rfl

lemma zt_mul (θ r : ℝ) : zt θ r * (Cc (pol θ r) - (r : ℂ) ^ 2 * Ei θ / 2) = 1 := by
  rw [zt_eq]
  linear_combination Cc_sq (pol θ r) + (1 / 4 : ℂ) * pol_eq θ r

lemma zt_ne (θ r : ℝ) : zt θ r ≠ 0 := left_ne_zero_of_mul (by rw [zt_mul]; exact one_ne_zero)

lemma zt_inv (θ r : ℝ) : (zt θ r)⁻¹ = Cc (pol θ r) - (r : ℂ) ^ 2 * Ei θ / 2 :=
  inv_eq_of_mul_eq_one_right (zt_mul θ r)

lemma zt_sub (θ r : ℝ) : zt θ r - (zt θ r)⁻¹ = (r : ℂ) ^ 2 * Ei θ := by
  rw [zt_inv, zt_eq]; ring

lemma zt_add (θ r : ℝ) : zt θ r + (zt θ r)⁻¹ = 2 * Cc (pol θ r) := by
  rw [zt_inv, zt_eq]; ring

lemma pol_zero (θ : ℝ) : pol θ 0 = 0 := by simp [pol]

lemma zt_zero (θ : ℝ) : zt θ 0 = 1 := by rw [zt_eq, pol_zero, Cc_zero]; simp

lemma Ei_cd : ContDiff ℝ ∞ Ei := by
  unfold Ei
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma Ei_norm (θ : ℝ) : ‖Ei θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma pol_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => pol q.1 q.2) := by
  have h : (fun q : ℝ × ℝ => pol q.1 q.2) = fun q => (((q.2 : ℝ) : ℂ) ^ 2 * Ei q.1) ^ 2 :=
    funext fun q => pol_eq _ _
  rw [h]
  exact (((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2).mul (Ei_cd.comp contDiff_fst)).pow 2

lemma Ccp_cd (θ0 : ℝ) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Cc (pol q.1 q.2)) (θ0, 0) :=
  ContDiffAt.comp (θ0, (0 : ℝ)) (g := Cc) (f := fun q : ℝ × ℝ => pol q.1 q.2)
    (by simpa only [pol_zero] using Cc_cd) pol_cd.contDiffAt

lemma zt_cd (θ0 : ℝ) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => zt q.1 q.2) (θ0, 0) := by
  have h : (fun q : ℝ × ℝ => zt q.1 q.2)
      = fun q => Cc (pol q.1 q.2) + ((q.2 : ℝ) : ℂ) ^ 2 * Ei q.1 / 2 := rfl
  rw [h]
  exact (Ccp_cd θ0).add ((((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2).mul
    (Ei_cd.comp contDiff_fst)).div_const 2).contDiffAt

/-- the disc coordinate in polar form -/
noncomputable def TP (q : ℝ × ℝ) : ℂ := v2 * zt q.1 q.2 ^ 2
noncomputable def d0 (q : ℝ × ℝ) : ℝ := ‖TP q - v0‖
noncomputable def d1 (q : ℝ × ℝ) : ℝ := ‖TP q - v1‖
noncomputable def WW (q : ℝ × ℝ) : ℝ :=
  3 / 2 * (v2 * zt q.1 q.2 * Ei q.1).re + √3 / 2 * (v2 * zt q.1 q.2 * Ei q.1).im
noncomputable def pi1 (q : ℝ × ℝ) : ℝ := ‖zt q.1 q.2‖ - 2 * WW q / (d1 q + d0 q)
noncomputable def p2 (q : ℝ × ℝ) : ℝ := d0 q + d1 q - q.2 ^ 2 * ‖zt q.1 q.2‖
noncomputable def SS (q : ℝ × ℝ) : ℝ := d0 q + d1 q + q.2 ^ 2 * ‖zt q.1 q.2‖
noncomputable def MM (q : ℝ × ℝ) : ℝ := (Cc (pol q.1 q.2) * (starRingEnd ℂ) (Ei q.1)).re
noncomputable def L0 (q : ℝ × ℝ) : ℝ :=
  -(2 * √3 * ‖zt q.1 q.2‖ ^ 2 * MM q) / (√(pi1 q) * √(p2 q) * √(SS q))
noncomputable def LL (q : ℝ × ℝ) : ℝ × ℝ × ℝ := (q.2 * L0 q, q.2 * √(pi1 q), √(p2 q))

lemma v2_norm : ‖v2‖ = 1 := by
  have h : ‖v2‖ ^ 2 = 1 := by rw [nsq]; simp only [v2]; ring_nf; rw [sq3]; norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma TP_sub (q : ℝ × ℝ) : TP q = v2 + ((q.2 ^ 2 : ℝ) : ℂ) * (v2 * zt q.1 q.2 * Ei q.1) := by
  have h := zt_sub q.1 q.2
  have h1 : zt q.1 q.2 ^ 2 - 1 = zt q.1 q.2 * ((q.2 : ℂ) ^ 2 * Ei q.1) := by
    rw [← h, mul_sub, mul_inv_cancel₀ (zt_ne _ _)]; ring
  rw [TP]; push_cast; linear_combination v2 * h1

lemma d2_eq (q : ℝ × ℝ) : ‖TP q - v2‖ = q.2 ^ 2 * ‖zt q.1 q.2‖ := by
  rw [TP_sub, add_sub_cancel_left, norm_mul, norm_mul, norm_mul, Ei_norm, v2_norm,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring

lemma d1_sub_d0 (q : ℝ × ℝ) : d1 q ^ 2 - d0 q ^ 2 = 2 * q.2 ^ 2 * WW q := by
  rw [d1, d0, ns0, ns1, TP_sub, WW]
  set a := v2 * zt q.1 q.2 * Ei q.1
  rw [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp only [v2]
  linear_combination (3 / 4 : ℝ) * sq3

lemma pi1_eq {q : ℝ × ℝ} (h : 0 < d1 q + d0 q) :
    q.2 ^ 2 * pi1 q = ‖TP q - v2‖ + ‖TP q - v0‖ - ‖TP q - v1‖ := by
  have h1 := d1_sub_d0 q
  have h2 : q.2 ^ 2 * (2 * WW q / (d1 q + d0 q)) = d1 q - d0 q := by
    rw [mul_div_assoc', div_eq_iff h.ne']; linarith
  rw [d2_eq, pi1, mul_sub, h2]; simp only [d0, d1]; ring

lemma one_sub_TP (q : ℝ × ℝ) : 1 - ‖TP q‖ ^ 2 = -(q.2 ^ 2 * (2 * ‖zt q.1 q.2‖ ^ 2 * MM q)) := by
  have h1 : ‖zt q.1 q.2‖ ^ 2 - ‖(zt q.1 q.2)⁻¹‖ ^ 2 = 2 * q.2 ^ 2 * MM q := by
    rw [zt_inv, zt_eq, MM, nsq, nsq,
      show (q.2 : ℂ) ^ 2 * Ei q.1 / 2 = ((q.2 ^ 2 / 2 : ℝ) : ℂ) * Ei q.1 by push_cast; ring]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : ‖zt q.1 q.2‖ ≠ 0 := norm_ne_zero_iff.2 (zt_ne _ _)
  rw [norm_inv] at h1
  rw [TP, norm_mul, v2_norm, one_mul, norm_pow]
  have h3 : ‖zt q.1 q.2‖ ^ 2 * (‖zt q.1 q.2‖⁻¹) ^ 2 = 1 := by field_simp
  linear_combination (-‖zt q.1 q.2‖ ^ 2) * h1 - h3

lemma TT_LL {q : ℝ × ℝ} {m : ℝ} (hm : 0 < m) (hr : 0 < q.2) (hd : 0 < d1 q + d0 q)
    (h1 : 0 < pi1 q) (h2 : 0 < p2 q) : TT (m • LL q) = TP q := by
  have hS : 0 < SS q := by unfold SS; have := norm_nonneg (zt q.1 q.2); nlinarith [mul_nonneg (sq_nonneg q.2) this]
  have e2 : p2 q = ‖TP q - v0‖ + ‖TP q - v1‖ - ‖TP q - v2‖ := by rw [d2_eq]; rfl
  have eS : SS q = ‖TP q - v0‖ + ‖TP q - v1‖ + ‖TP q - v2‖ := by rw [d2_eq]; rfl
  have s1 : √(pi1 q) ^ 2 = pi1 q := Real.sq_sqrt h1.le
  have s2 : √(p2 q) ^ 2 = p2 q := Real.sq_sqrt h2.le
  have sS : √(SS q) ^ 2 = SS q := Real.sq_sqrt hS.le
  have n1 : √(pi1 q) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have n2 : √(p2 q) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  have nS : √(SS q) ≠ 0 := (Real.sqrt_pos.2 hS).ne'
  have hprod : L0 q * √(pi1 q) * √(p2 q) * √(SS q) = -(2 * √3 * ‖zt q.1 q.2‖ ^ 2 * MM q) := by
    unfold L0; field_simp
  have k1 : (q.2 * √(pi1 q)) ^ 2 = ‖TP q - v2‖ + ‖TP q - v0‖ - ‖TP q - v1‖ := by
    rw [mul_pow, s1, pi1_eq hd]
  have hO := one_sub_TP q
  have k0 : (q.2 * L0 q) ^ 2 = ‖TP q - v1‖ + ‖TP q - v2‖ - ‖TP q - v0‖ := by
    have hH := heron_norm (TP q)
    rw [← k1, ← e2, ← eS, hO, mul_pow, s1] at hH
    have hp2 : (L0 q * √(pi1 q) * √(p2 q) * √(SS q)) ^ 2
        = L0 q ^ 2 * pi1 q * p2 q * SS q := by rw [mul_pow, mul_pow, mul_pow, s1, s2, sS]
    rw [hprod] at hp2
    have hne : q.2 ^ 2 * pi1 q * p2 q * SS q ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    have h3 := sq3
    linear_combination (-q.2 ^ 4) * hp2 - hH + 4 * q.2 ^ 4 * ‖zt q.1 q.2‖ ^ 4 * MM q ^ 2 * h3
  refine TT_of_sides hm k0 k1 (by change √(p2 q) ^ 2 = _; rw [s2, e2]) ?_
  have hsum : (LL q).1 ^ 2 + (LL q).2.1 ^ 2 + (LL q).2.2 ^ 2 = SS q := by
    change (q.2 * L0 q) ^ 2 + (q.2 * √(pi1 q)) ^ 2 + √(p2 q) ^ 2 = _
    rw [k0, k1, s2, e2, eS]; ring
  rw [hsum, hO]
  change q.2 * L0 q * (q.2 * √(pi1 q)) * √(p2 q) * √(SS q) = _
  linear_combination q.2 ^ 2 * hprod

/-! values at `r = 0` -/
lemma TP_zero (θ : ℝ) : TP (θ, 0) = v2 := by simp [TP, zt_zero]
lemma d0_zero (θ : ℝ) : d0 (θ, 0) = √3 := by
  have h : d0 (θ, 0) ^ 2 = √3 ^ 2 := by
    rw [d0, ns0, TP_zero]; simp only [v2]; ring_nf; rw [sq3]; norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 h
lemma d1_zero (θ : ℝ) : d1 (θ, 0) = √3 := by
  have h : d1 (θ, 0) ^ 2 = √3 ^ 2 := by
    rw [d1, ns1, TP_zero]; simp only [v2]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 h
lemma Ei_re (θ : ℝ) : (Ei θ).re = cos θ := Complex.exp_ofReal_mul_I_re θ
lemma Ei_im (θ : ℝ) : (Ei θ).im = sin θ := Complex.exp_ofReal_mul_I_im θ
lemma pi1_zero (θ : ℝ) : pi1 (θ, 0) = 1 + sin θ := by
  have h : WW (θ, 0) = -(√3 * sin θ) := by
    simp only [WW, zt_zero, mul_one, Complex.mul_re, Complex.mul_im, Ei_re, Ei_im, v2]
    linear_combination (cos θ / 4 : ℝ) * sq3
  rw [pi1, h, d0_zero, d1_zero, zt_zero, norm_one]
  have : √3 ≠ 0 := by positivity
  field_simp; ring
lemma p2_zero (θ : ℝ) : p2 (θ, 0) = 2 * √3 := by simp [p2, d0_zero, d1_zero]; ring
lemma SS_zero (θ : ℝ) : SS (θ, 0) = 2 * √3 := by simp [SS, d0_zero, d1_zero]; ring
lemma MM_zero (θ : ℝ) : MM (θ, 0) = cos θ := by simp [MM, pol_zero, Cc_zero, Ei_re]

theorem polar_sides (θ0 : ℝ) (hθ : θ0 ∈ Set.Icc 0 π) :
    ∃ S0 S1 S2 : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ S0 (θ0, 0) ∧ ContDiffAt ℝ ∞ S1 (θ0, 0) ∧
      ContDiffAt ℝ ∞ S2 (θ0, 0) ∧ |S0 (θ0, 0)| < 1 ∧ |S1 (θ0, 0)| < 1 ∧ S2 (θ0, 0) = 1 ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (θ0, 0), 0 < q.2 →
        Sg (q.2 * S0 q, q.2 * S1 q, S2 q) ∧
          TT (q.2 * S0 q, q.2 * S1 q, S2 q) = v2 * zt q.1 q.2 ^ 2 := by
  have hsin : 0 ≤ sin θ0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have h3 : (1 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have cr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2) (θ0, 0) := contDiffAt_snd
  have cz := zt_cd θ0
  have czn : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ‖zt q.1 q.2‖) (θ0, 0) := cz.norm ℝ (zt_ne _ _)
  have cT : ContDiffAt ℝ ∞ TP (θ0, 0) := contDiffAt_const.mul (cz.pow 2)
  have c0 : ContDiffAt ℝ ∞ d0 (θ0, 0) := (cT.sub contDiffAt_const).norm ℝ
    (norm_ne_zero_iff.1 (by have := d0_zero θ0; unfold d0 at this; rw [this]; positivity))
  have c1 : ContDiffAt ℝ ∞ d1 (θ0, 0) := (cT.sub contDiffAt_const).norm ℝ
    (norm_ne_zero_iff.1 (by have := d1_zero θ0; unfold d1 at this; rw [this]; positivity))
  have cE : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Ei q.1) (θ0, 0) := (Ei_cd.comp contDiff_fst).contDiffAt
  have ca : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => v2 * zt q.1 q.2 * Ei q.1) (θ0, 0) :=
    (contDiffAt_const.mul cz).mul cE
  have cW : ContDiffAt ℝ ∞ WW (θ0, 0) :=
    (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp (θ0, (0 : ℝ)) ca)).add
      (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp (θ0, (0 : ℝ)) ca))
  have hd : 0 < d1 (θ0, 0) + d0 (θ0, 0) := by rw [d0_zero, d1_zero]; positivity
  have cpi : ContDiffAt ℝ ∞ pi1 (θ0, 0) :=
    czn.sub ((contDiffAt_const.mul cW).div (c1.add c0) hd.ne')
  have cp : ContDiffAt ℝ ∞ p2 (θ0, 0) := (c0.add c1).sub ((cr.pow 2).mul czn)
  have cS : ContDiffAt ℝ ∞ SS (θ0, 0) := (c0.add c1).add ((cr.pow 2).mul czn)
  have cM : ContDiffAt ℝ ∞ MM (θ0, 0) := Complex.reCLM.contDiff.contDiffAt.comp (θ0, (0 : ℝ))
    ((Ccp_cd θ0).mul (Complex.conjCLE.contDiff.contDiffAt.comp (θ0, (0 : ℝ)) cE))
  have q1 : 0 < pi1 (θ0, 0) := by rw [pi1_zero]; linarith
  have q2 : 0 < p2 (θ0, 0) := by rw [p2_zero]; positivity
  have qS : 0 < SS (θ0, 0) := by rw [SS_zero]; positivity
  have r1 := cpi.sqrt q1.ne'
  have r2 := cp.sqrt q2.ne'
  have rS := cS.sqrt qS.ne'
  have cL0 : ContDiffAt ℝ ∞ L0 (θ0, 0) :=
    ((contDiffAt_const.mul (czn.pow 2)).mul cM).neg.div ((r1.mul r2).mul rS)
      (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.2 q1).ne' (Real.sqrt_pos.2 q2).ne')
        (Real.sqrt_pos.2 qS).ne')
  have cLL : ContDiffAt ℝ ∞ LL (θ0, 0) := (cr.mul cL0).prodMk ((cr.mul r1).prodMk r2)
  obtain ⟨lam, hl, hev⟩ := lam_smooth cLL (Real.sqrt_pos.2 q2)
  obtain ⟨hl0, htot, -⟩ := hev.self_of_nhds
  have hl2 : lam (θ0, 0) * √(p2 (θ0, 0)) = 1 := by
    have h : dl (lam (θ0, 0) * √(p2 (θ0, 0))) = 1 := by
      simpa [tot4, LL, dl_nonpos le_rfl] using htot
    have h' := ph_dl (s := lam (θ0, 0) * √(p2 (θ0, 0))) (by positivity)
    rw [h, ← dl_one, ph_dl zero_le_one] at h'
    exact h'.symm
  have hlsq : lam (θ0, 0) ^ 2 * (2 * √3) = 1 := by
    rw [← p2_zero θ0, ← Real.sq_sqrt q2.le, ← mul_pow, hl2, one_pow]
  refine ⟨fun q => lam q * L0 q, fun q => lam q * √(pi1 q), fun q => lam q * √(p2 q),
    hl.mul cL0, hl.mul r1, hl.mul r2, ?_, ?_, hl2, ?_⟩
  · have hL : L0 (θ0, 0) ^ 2 * (1 + sin θ0) = cos θ0 ^ 2 := by
      have e : L0 (θ0, 0) = -(2 * √3 * cos θ0) / (√(1 + sin θ0) * √(2 * √3) * √(2 * √3)) := by
        rw [L0, zt_zero, norm_one, MM_zero, pi1_zero, p2_zero, SS_zero]; norm_num
      have h5 : √(2 * √3) * √(2 * √3) = 2 * √3 := Real.mul_self_sqrt (by positivity)
      have h6 : √(1 + sin θ0) ^ 2 = 1 + sin θ0 := Real.sq_sqrt (by linarith)
      have h7 : √(1 + sin θ0) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have h8 : √3 ≠ 0 := by positivity
      rw [e, mul_assoc √(1 + sin θ0), h5, div_pow, mul_pow, h6]
      have : 1 + sin θ0 ≠ 0 := by linarith
      field_simp
    have hL' : L0 (θ0, 0) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ0, sq_nonneg (L0 (θ0, 0))]
    rw [← sq_lt_one_iff_abs_lt_one, mul_pow]
    nlinarith [sq_nonneg (lam (θ0, 0)), mul_le_mul_of_nonneg_left hL' (sq_nonneg (lam (θ0, 0))),
      pow_pos hl0 2]
  · rw [← sq_lt_one_iff_abs_lt_one, mul_pow, Real.sq_sqrt q1.le, pi1_zero]
    nlinarith [Real.sin_le_one θ0, pow_pos hl0 2]
  · have a1 := (c1.add c0).continuousAt.eventually (lt_mem_nhds hd)
    have a2 := cpi.continuousAt.eventually (lt_mem_nhds q1)
    have a3 := cp.continuousAt.eventually (lt_mem_nhds q2)
    filter_upwards [hev, a1, a2, a3] with q b0 b1 b2 b3 hq
    have e : (q.2 * (lam q * L0 q), q.2 * (lam q * √(pi1 q)), lam q * √(p2 q)) = lam q • LL q := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [LL, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [e]
    exact ⟨b0.2.2 (mul_nonneg hq.le (Real.sqrt_nonneg _)), TT_LL b0.1 hq b1 b2 b3⟩

end M497847.Pol
end Part17

section Part18
/-! Part 18: the flat expansion at the trefoil `K` (three points together). -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

/-! ### Flat equivalence: `u = v + e(r) J` for `r > 0` -/
section fe
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {W W' F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup F] [NormedSpace ℝ F]

def FE (q0 : ℝ × ℝ × P) (u v : ℝ × ℝ × P → W) : Prop :=
  ContDiffAt ℝ ∞ v q0 ∧ ∃ J : ℝ × ℝ × P → W, ContDiffAt ℝ ∞ J q0 ∧
    ∀ᶠ q in 𝓝 q0, 0 < q.2.1 → u q = v q + expNegInvGlue q.2.1 • J q

variable {q0 : ℝ × ℝ × P}

lemma FE.refl {v : ℝ × ℝ × P → W} (hv : ContDiffAt ℝ ∞ v q0) : FE q0 v v :=
  ⟨hv, fun _ => 0, contDiffAt_const, Eventually.of_forall fun q _ => by simp⟩

lemma FE.congr_right {u v v' : ℝ × ℝ × P → W} (h : FE q0 u v) (hv : ContDiffAt ℝ ∞ v' q0)
    (he : ∀ᶠ q in 𝓝 q0, 0 < q.2.1 → v q = v' q) : FE q0 u v' := by
  obtain ⟨-, J, hJ, hu⟩ := h
  refine ⟨hv, J, hJ, ?_⟩
  filter_upwards [he, hu] with q h1 h2 h3
  rw [h2 h3, h1 h3]

lemma FE.congr_left {u u' v : ℝ × ℝ × P → W} (h : FE q0 u v)
    (he : ∀ᶠ q in 𝓝 q0, 0 < q.2.1 → u' q = u q) : FE q0 u' v := by
  obtain ⟨hv, J, hJ, hu⟩ := h
  refine ⟨hv, J, hJ, ?_⟩
  filter_upwards [he, hu] with q h1 h2 h3
  rw [h1 h3, h2 h3]

lemma FE.trans {u v w : ℝ × ℝ × P → W} (h : FE q0 u v) (h' : FE q0 v w) : FE q0 u w := by
  obtain ⟨-, J, hJ, hu⟩ := h
  obtain ⟨hw, J', hJ', hv⟩ := h'
  refine ⟨hw, fun q => J' q + J q, hJ'.add hJ, ?_⟩
  filter_upwards [hu, hv] with q h1 h2 h3
  rw [h1 h3, h2 h3, smul_add, add_assoc]

lemma FE.prod {u v : ℝ × ℝ × P → W} {u' v' : ℝ × ℝ × P → W'} (h : FE q0 u v) (h' : FE q0 u' v') :
    FE q0 (fun q => (u q, u' q)) (fun q => (v q, v' q)) := by
  obtain ⟨hv, J, hJ, hu⟩ := h
  obtain ⟨hv', J', hJ', hu'⟩ := h'
  refine ⟨hv.prodMk hv', fun q => (J q, J' q), hJ.prodMk hJ', ?_⟩
  filter_upwards [hu, hu'] with q h1 h2 h3
  rw [h1 h3, h2 h3]; rfl

lemma eg_zero : expNegInvGlue 0 = 0 := expNegInvGlue.zero_of_nonpos le_rfl

lemma eg_r_cd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × P => expNegInvGlue q.2.1) q0 :=
  expNegInvGlue.contDiff.contDiffAt.comp q0 r_cd.contDiffAt

lemma FE.comp [FiniteDimensional ℝ P] [FiniteDimensional ℝ W] [CompleteSpace F]
    {u v : ℝ × ℝ × P → W} {Ψ : W → F} (h0 : q0.2.1 = 0) (h : FE q0 u v)
    (hΨ : ContDiffAt ℝ ∞ Ψ (v q0)) : FE q0 (fun q => Ψ (u q)) (fun q => Ψ (v q)) := by
  obtain ⟨hv, J, hJ, hu⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ × P) × W => Ψ (v a.1 + a.2)) (q0, 0) := by
    have h2 : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ × P) × W => v a.1 + a.2) (q0, 0) :=
      (ContDiffAt.comp (q0, (0 : W)) (g := v) (f := Prod.fst) hv contDiffAt_fst).add contDiffAt_snd
    exact ContDiffAt.comp (q0, (0 : W)) (g := Ψ) (by simpa using hΨ) h2
  obtain ⟨J', hJ', he⟩ := hadamard_flat h1 (ρ := fun q => expNegInvGlue q.2.1) eg_r_cd hJ
    (by rw [h0]; exact eg_zero)
  refine ⟨hΨ.comp q0 hv, J', hJ', ?_⟩
  filter_upwards [he, hu] with q h2 h3 h4
  rw [h3 h4, ← h2]; simp

lemma FE.ev {u v : ℝ × ℝ × P → W} (h0 : q0.2.1 = 0) (h : FE q0 u v) {p : W → Prop}
    (hp : ∀ᶠ y in 𝓝 (v q0), p y) : ∀ᶠ q in 𝓝 q0, 0 < q.2.1 → p (u q) := by
  obtain ⟨hv, J, hJ, hu⟩ := h
  have hc : ContinuousAt (fun q : ℝ × ℝ × P => v q + expNegInvGlue q.2.1 • J q) q0 :=
    hv.continuousAt.add (eg_r_cd.continuousAt.smul hJ.continuousAt)
  have h1 : Tendsto (fun q : ℝ × ℝ × P => v q + expNegInvGlue q.2.1 • J q) (𝓝 q0) (𝓝 (v q0)) := by
    have := hc.tendsto
    rwa [h0, eg_zero, zero_smul, add_zero] at this
  filter_upwards [h1.eventually hp, hu] with q h2 h3 h4
  rw [h3 h4]; exact h2

/-- `dl (r c)` and `e (r c)` are flat when `c < 1` -/
lemma FE_dl {c : ℝ × ℝ × P → ℝ} (hc : ContDiffAt ℝ ∞ c q0) (h1 : c q0 < 1) :
    FE q0 (fun q => dl (q.2.1 * c q)) (fun _ => 0) := by
  refine ⟨contDiffAt_const, _, dcof_contDiffAt r_cd.contDiffAt hc h1, ?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with q h2 h3
  rw [dl_split (fun q : ℝ × ℝ × P => q.2.1) c h3 h2, zero_add, smul_eq_mul]

lemma FE_eg {c : ℝ × ℝ × P → ℝ} (hc : ContDiffAt ℝ ∞ c q0) (h1 : c q0 < 1) :
    FE q0 (fun q => expNegInvGlue (q.2.1 * c q)) (fun _ => 0) := by
  refine ⟨contDiffAt_const, _, cof_contDiffAt r_cd.contDiffAt hc h1, ?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with q h2 h3
  rw [eg_split h3 h2, zero_add, smul_eq_mul]; rfl
end fe

/-! ### Coordinates `(B, w)` near `K`: `B = A ζ`, `T = v2 ζ²` -/

lemma v2n : ‖v2‖ = 1 := by rw [← ee_third, ee_norm]
lemma v20 : v2 ≠ 0 := norm_ne_zero_iff.1 (by rw [v2n]; exact one_ne_zero)
lemma v23 : v2 ^ 3 = 1 := by
  rw [← ee_third, show ee (1 / 3) ^ 3 = ee (1 / 3) * ee (1 / 3) * ee (1 / 3) by ring, ← ee_add,
    ← ee_add, show (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = 1 by norm_num, ee_one]
lemma v2c : (starRingEnd ℂ) v2 = v2 ^ 2 := by
  have h : v2 * (starRingEnd ℂ) v2 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, v2n]; norm_num
  refine mul_left_cancel₀ v20 ?_
  rw [h, ← v23]; ring

noncomputable def Gm (B w : ℂ) : ℂ × ℂ := (B ^ 2 * v2, 2 * B ^ 3 * (Cc w * (1 + w)))

lemma pol_sq (θ r : ℝ) : pol θ r = ((r : ℂ) ^ 2 * Complex.exp (θ * Complex.I)) ^ 2 := by
  rw [pol, mul_pow, ← Complex.exp_nat_mul]; congr 1
  · ring
  · congr 1; push_cast; ring

/-- `Θ (B ζ⁻¹, v2 ζ²)` depends on `ζ - ζ⁻¹` only through its square -/
lemma Gm_eq {B ζ z' C w x : ℂ} (h1 : ζ * z' = 1) (hz : ζ = C + x / 2) (hz' : z' = C - x / 2)
    (hC : C ^ 2 = 1 + w / 4) (hCc : C = Cc w) : Th (B * ζ⁻¹, v2 * ζ ^ 2) = Gm B w := by
  have h2 : ζ⁻¹ = z' := inv_eq_of_mul_eq_one_right h1
  have hs : ζ + z' = 2 * C := by rw [hz, hz']; ring
  rw [h2]
  simp only [Th, Gm, Prod.mk.injEq, ← hCc]
  constructor
  · linear_combination (B ^ 2 * v2 * (ζ * z' + 1)) * h1
  · have e1 : z' ^ 3 + ζ ^ 3 = 2 * C * (1 + w) := by
      have : z' ^ 3 + ζ ^ 3 = (ζ + z') * ((ζ + z') ^ 2 - 3 * (ζ * z')) := by ring
      rw [this, hs, h1]; linear_combination (8 * C) * hC
    linear_combination B ^ 3 * e1 + (B ^ 3 * z' ^ 3 * ζ ^ 6) * v23
      + (B ^ 3 * ζ ^ 3 * ((ζ * z') ^ 2 + ζ * z' + 1)) * h1

lemma ws_Th (c : ℝ) (A T : ℂ) : ws c (Th (A, T)) = Th (c * A, T) := by
  simp only [ws, Th, Prod.mk.injEq]; constructor <;> ring

lemma Cc_zero : Cc 0 = 1 := by simp [Cc]

lemma Cc_cd : ContDiffAt ℂ ∞ Cc 0 := by
  have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => 1 + w / 4) 0 := by fun_prop
  have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => Complex.exp (Complex.log (1 + w / 4) * (1 / 2))) 0 :=
    ((ContDiffAt.comp (0 : ℂ) (g := Complex.log) (Complex.contDiffAt_log (by simp)) h1).mul
      contDiffAt_const).cexp
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually_ne (show (1 + (0 : ℂ) / 4) ≠ 0 by simp)] with w hw
  rw [Cc, Complex.cpow_def_of_ne_zero hw]

lemma Cc_deriv : HasDerivAt Cc (1 / 8) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + w / 4) (1 / 4) 0 :=
    ((hasDerivAt_id (0 : ℂ)).div_const 4).const_add 1
  have := h1.cpow_const (c := (1 / 2 : ℂ)) (by simp)
  refine this.congr_deriv ?_
  simp; norm_num

/-- `(B, w)` are local coordinates -/
lemma Gm_local {B0 : ℂ} (hB : B0 ≠ 0) : ∃ G : ℂ × ℂ → ℂ × ℂ, ContDiffAt ℝ ∞ G (Gm B0 0) ∧
    G (Gm B0 0) = (B0, 0) ∧ ∀ᶠ p in 𝓝 (Gm B0 0), Gm (G p).1 (G p).2 = p := by
  set Φ : ℂ × ℂ → ℂ × ℂ := fun a => Gm a.1 a.2 with hΦ
  have hw : ContDiffAt ℂ ∞ (fun a : ℂ × ℂ => Cc a.2) (B0, 0) :=
    ContDiffAt.comp (B0, (0 : ℂ)) (g := Cc) (f := Prod.snd) Cc_cd contDiffAt_snd
  have hcd : ContDiffAt ℂ ∞ Φ (B0, 0) :=
    ((contDiffAt_fst.pow 2).mul contDiffAt_const).prodMk
      ((contDiffAt_const.mul (contDiffAt_fst.pow 3)).mul (hw.mul (contDiffAt_const.add contDiffAt_snd)))
  have hd := (hcd.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℂ Φ (B0, 0) with hL
  -- partial derivatives
  have d1 : L (1, 0) = (2 * B0 * v2, 6 * B0 ^ 2) := by
    have a : HasDerivAt (fun B : ℂ => (B, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) B0 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have b := hd.comp_hasDerivAt B0 a
    have c : HasDerivAt (fun B : ℂ => Gm B 0) (2 * B0 * v2, 6 * B0 ^ 2) B0 := by
      have e1 := ((hasDerivAt_id B0).pow 2).mul_const v2
      have e2 := (((hasDerivAt_id B0).pow 3).const_mul 2).mul_const (Cc 0 * (1 + 0))
      refine (e1.prodMk e2).congr_deriv ?_
      simp [Cc_zero]; ring
    exact b.unique c
  have d2 : L (0, 1) = (0, 2 * B0 ^ 3 * (9 / 8)) := by
    have a : HasDerivAt (fun w : ℂ => (B0, w)) ((0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have b := hd.comp_hasDerivAt (0 : ℂ) a
    have c : HasDerivAt (fun w : ℂ => Gm B0 w) (0, 2 * B0 ^ 3 * (9 / 8)) 0 := by
      have e2 := (Cc_deriv.mul ((hasDerivAt_id (0 : ℂ)).const_add 1)).const_mul (2 * B0 ^ 3)
      refine ((hasDerivAt_const (0 : ℂ) (B0 ^ 2 * v2)).prodMk e2).congr_deriv ?_
      simp [Cc_zero]; norm_num
    exact b.unique c
  have hLs : ∀ u v : ℂ, L (u, v) = (2 * B0 * v2 * u, 6 * B0 ^ 2 * u + 2 * B0 ^ 3 * (9 / 8) * v) := by
    intro u v
    have : ((u, v) : ℂ × ℂ) = u • ((1 : ℂ), (0 : ℂ)) + v • ((0 : ℂ), (1 : ℂ)) := by simp
    rw [this, map_add, map_smul, map_smul, d1, d2]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    rw [hLs, Prod.mk_eq_zero] at huv
    obtain ⟨e1, e2⟩ := huv
    have hu : u = 0 := (mul_eq_zero.1 e1).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hB) v20)
    rw [hu, mul_zero, zero_add] at e2
    have hv : v = 0 := (mul_eq_zero.1 e2).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hB)) (by norm_num))
    rw [hu, hv]; rfl
  let e := (LinearEquiv.ofInjectiveEndo (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) hinj).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) (B0, 0) := by
    have : (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) = L := ContinuousLinearMap.ext fun x => rfl
    rw [this]; exact hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hcd.localInverse he hn, (hcd.to_localInverse he hn).restrict_scalars ℝ,
    (hcd.hasStrictFDerivAt' he hn).localInverse_apply_image,
    (hcd.hasStrictFDerivAt' he hn).eventually_right_inverse⟩

/-! ### Facts on `ζ`, the first point, and the phase at `ε = 0` -/

lemma Cc_sq (w : ℂ) : Cc w ^ 2 = 1 + w / 4 := by
  have := Complex.cpow_nat_inv_pow (1 + w / 4) (n := 2) two_ne_zero
  rw [Cc]; conv_rhs => rw [← this]
  norm_num

lemma zt_mul (θ r : ℝ) :
    zt θ r * (Cc (pol θ r) - (r : ℂ) ^ 2 * Complex.exp (θ * Complex.I) / 2) = 1 := by
  have h1 := Cc_sq (pol θ r)
  have h2 := pol_sq θ r
  unfold zt
  linear_combination h1 + (1 / 4 : ℂ) * h2

lemma pol_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => pol q.1 q.2) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (h2.pow 4).mul ((contDiff_const.mul h1).mul contDiff_const).cexp

lemma pol_zero (θ : ℝ) : pol θ 0 = 0 := by simp [pol]

lemma zt_cd (θ0 : ℝ) : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => zt q.1 q.2) (θ0, 0) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Cc (pol q.1 q.2)) (θ0, 0) :=
    ContDiffAt.comp (θ0, (0 : ℝ)) (g := Cc)
      (by simp only [pol_zero]; exact Cc_cd.restrict_scalars ℝ) pol_cd.contDiffAt
  exact h3.add (((h2.pow 2).mul (h1.mul contDiff_const).cexp).div_const 2).contDiffAt

lemma zt_zero (θ : ℝ) : zt θ 0 = 1 := by simp [zt, pol_zero, Cc_zero]

/-- a real angle of `Y`, near `x0` -/
noncomputable def Lx (x0 : ℝ) (Y : ℂ) : ℝ := x0 + (Complex.log (Y / ee x0)).im / (2 * π)

lemma ee_Lx (x0 : ℝ) {Y : ℂ} (hY : Y ≠ 0) : ee (Lx x0 Y) = phs Y := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (Y / ee x0)
  rw [norm_div, ee_norm, div_one] at h1
  have h2 : (‖Y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hY)
  have h3 : ee ((Complex.log (Y / ee x0)).im / (2 * π)) = Complex.exp ((Y / ee x0).arg * Complex.I) := by
    rw [ee, Complex.log_im]; congr 1
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp
  rw [Lx, ee_add, h3, phs, eq_div_iff h2]
  have h4 := ee_ne x0
  calc _ = ee x0 * (‖Y‖ * Complex.exp ((Y / ee x0).arg * Complex.I)) := by ring
    _ = Y := by rw [h1]; field_simp

lemma Lx_pos (x0 : ℝ) {c : ℝ} (hc : 0 < c) (Y : ℂ) : Lx x0 ((c : ℂ) * Y) = Lx x0 Y := by
  rw [Lx, Lx, mul_div_assoc, Complex.log_im, Complex.log_im, Complex.arg_real_mul _ hc]

lemma Lx_cd {x0 : ℝ} {Y : ℂ} (h : phs Y = ee x0) (hY : Y ≠ 0) : ContDiffAt ℝ ∞ (Lx x0) Y := by
  have h2 : (‖Y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hY)
  have hs : Y / ee x0 ∈ Complex.slitPlane := by
    have : Y / ee x0 = (‖Y‖ : ℂ) := by
      rw [← h, phs]; field_simp
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hY)
  have h1 : ContDiffAt ℝ ∞ (fun Y : ℂ => Y / ee x0) Y := by
    simp only [div_eq_mul_inv]; exact contDiffAt_id.mul contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ (fun Y : ℂ => Complex.log (Y / ee x0)) Y :=
    ContDiffAt.comp Y (g := Complex.log) ((Complex.contDiffAt_log hs).restrict_scalars ℝ) h1
  exact contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp Y h3).div_const _)

lemma phs_mul_norm {Y : ℂ} (hY : Y ≠ 0) : (‖Y‖ : ℂ) * phs Y = Y := by
  have h2 : (‖Y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hY)
  rw [phs]; field_simp

/-- the phase when all three points are together -/
lemma bt_K : ∀ᶠ ζ : ℂ in 𝓝 1, bt (v2 * ζ ^ 2) 0 0 1 = -v2 * ((‖ζ‖ : ℂ) * ζ⁻¹) := by
  have hc : ContinuousAt (fun ζ : ℂ => (v2 ^ 2 * ζ).re) 1 := by fun_prop
  have h0 : (v2 ^ 2 * (1 : ℂ)).re < 0 := by
    rw [mul_one, ← v2c]; simp [v2]; norm_num
  filter_upwards [continuousAt_id.eventually_ne one_ne_zero,
    hc.eventually (gt_mem_nhds h0)] with ζ hζ hre
  change ζ ≠ 0 at hζ
  set z := (starRingEnd ℂ) ζ with hz
  have hn : ((‖ζ‖ : ℝ) : ℂ) ^ 2 = ζ * z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hT : (starRingEnd ℂ) (v2 * ζ ^ 2) = v2 ^ 2 * z ^ 2 := by rw [map_mul, map_pow, v2c]
  have hTn : ‖v2 * ζ ^ 2‖ = ‖ζ‖ ^ 2 := by rw [norm_mul, v2n, one_mul, norm_pow]
  have hV : Vv (v2 * ζ ^ 2) 0 0 1 = v2 ^ 2 * z ^ 2 := by
    have := Vv_zero (v2 * ζ ^ 2) 0
    rw [sub_zero, zero_div, ee_zero, mul_one, hT] at this; exact this
  have hVn : ‖v2 ^ 2 * z ^ 2‖ = ‖ζ‖ ^ 2 := by
    rw [← hT, RCLike.norm_conj, hTn]
  have hκ : ((-2 * (v2 ^ 2 * ζ).re : ℝ) : ℂ) = -(v2 ^ 2 * ζ + v2 * z) := by
    have h1 := Complex.add_conj (v2 ^ 2 * ζ)
    have h2 : (starRingEnd ℂ) (v2 ^ 2 * ζ) = v2 * z := by
      rw [map_mul, map_pow, v2c]; linear_combination (v2 * z) * v23
    rw [h2] at h1; rw [h1]; push_cast; ring
  have hkk : kk (v2 * ζ ^ 2) 0 0 1
      = ((‖ζ‖ ^ 2 * (-2 * (v2 ^ 2 * ζ).re) : ℝ) : ℂ) * (-v2 * ζ⁻¹) := by
    unfold kk
    rw [hV, hVn, Complex.ofReal_mul, hκ]
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by positivity)]
    push_cast
    rw [hn]; field_simp
    linear_combination (-(ζ * z)) * v23
  have hpos : 0 < ‖ζ‖ ^ 2 * (-2 * (v2 ^ 2 * ζ).re) :=
    mul_pos (pow_pos (norm_pos_iff.2 hζ) 2) (by linarith)
  rw [bt, hkk, phs_pos_mul hpos]
  simp only [mul_zero, add_zero, zero_div, ee_zero, one_mul]
  rw [phs, norm_mul, norm_neg, v2n, one_mul, norm_inv]
  push_cast
  rw [div_inv_eq_mul]; ring

/-- `BB` as one formula in `(T, u, u', g1)` -/
noncomputable def Pb (a : ℂ × ℝ × ℝ × ℝ) : ℂ :=
  bt a.1 a.2.1 a.2.2.2 (1 - a.2.2.2 - a.2.1)
    + (ee a.2.2.2 * bt a.1⁻¹ a.2.2.1 (1 - a.2.2.2 - a.2.2.1) a.2.2.2 * (phs a.1)⁻¹
      - ee a.2.2.2 * bt a.1⁻¹ 0 (1 - a.2.2.2) a.2.2.2 * (phs a.1)⁻¹)

lemma Pb_zero (T : ℂ) : Pb (T, 0, 0, 0) = bt T 0 0 1 := by simp [Pb]

lemma v2_ang : ‖v2‖ / 2 < (v2 * ((starRingEnd ℂ) v2 * ee (0 / 3))).re := by
  rw [zero_div, ee_zero, mul_one, v2c, show v2 * v2 ^ 2 = 1 by rw [← v23]; ring, v2n]; norm_num

lemma Pb_cd : ContDiffAt ℝ ∞ Pb (v2, 0, 0, 0) := by
  obtain ⟨g1, g2, -⟩ := bt_glue v20 0 v2_ang
  rw [sub_zero] at g1 g2
  have c0 : ContDiffAt ℝ ∞ (fun a : ℂ × ℝ × ℝ × ℝ => a.1) (v2, 0, 0, 0) := contDiffAt_fst
  have c1 : ContDiffAt ℝ ∞ (fun a : ℂ × ℝ × ℝ × ℝ => a.2.1) (v2, 0, 0, 0) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have c2 : ContDiffAt ℝ ∞ (fun a : ℂ × ℝ × ℝ × ℝ => a.2.2.1) (v2, 0, 0, 0) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have c3 : ContDiffAt ℝ ∞ (fun a : ℂ × ℝ × ℝ × ℝ => a.2.2.2) (v2, 0, 0, 0) :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have ci : ContDiffAt ℝ ∞ (fun a : ℂ × ℝ × ℝ × ℝ => a.1⁻¹) (v2, 0, 0, 0) := c0.inv v20
  have hph : ContDiffAt ℝ ∞ (fun a : ℂ × ℝ × ℝ × ℝ => (phs a.1)⁻¹) (v2, 0, 0, 0) :=
    (phs_cd c0 v20).inv (norm_ne_zero_iff.1 (by rw [phs_norm v20]; exact one_ne_zero))
  have k1 : kk v2 0 0 (1 - 0 - 0) ≠ 0 := by simpa using g1
  have k2 : kk v2⁻¹ 0 (1 - 0 - 0) 0 ≠ 0 := by simpa using g2
  have k3 : kk v2⁻¹ 0 (1 - 0) 0 ≠ 0 := by simpa using g2
  exact (bt_cd c0 c1 c3 ((contDiffAt_const.sub c3).sub c1) k1 (kk_ne' k1)).add
    ((((ee_cd c3).mul (bt_cd ci c2 ((contDiffAt_const.sub c3).sub c2) c3 k2 (kk_ne' k2))).mul hph).sub
      (((ee_cd c3).mul (bt_cd ci contDiffAt_const (contDiffAt_const.sub c3) c3 k3 (kk_ne' k3))).mul hph))

lemma Sg_K : Sg (0, 0, 1) := by
  refine ⟨le_rfl, zero_le_one, ?_⟩
  simp [dl_nonpos le_rfl, dl_one]

lemma Rr_K : Rr (0, 0, 1) = 0 := by simp [Rr]

lemma TT_K : TT (0, 0, 1) = v2 := by
  have : TT (0, 0, 1) = ((-2 / (Nn (0, 0, 1) + Rr (0, 0, 1)) : ℝ) : ℂ) *
      cen ((0 ^ 2 + 1 ^ 2) ^ 2) ((0 ^ 2 + 1 ^ 2) ^ 2) ((0 ^ 2 + 0 ^ 2) ^ 2) := rfl
  rw [this, Rr_K]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, cen_re]; simp [Nn, v2]; norm_num
  · rw [Complex.im_ofReal_mul, cen_im]; simp [Nn, v2]; norm_num

lemma TT_cdK : ContDiffAt ℝ ∞ TT (0, 0, 1) :=
  TT_cd (Sg_ne Sg_K) (by rw [Rr_K, add_zero]; exact (Nn_pos (Sg_ne Sg_K)).ne')

lemma BB_form : ∀ᶠ τ in 𝓝 ((0, 0, 1) : ℝ × ℝ × ℝ), Sg τ →
    BB τ = Pb (TT τ, dl τ.1, dl (-τ.1), dl τ.2.1) := by
  have hp := Sg_ne Sg_K
  have hN := Nn_pos hp
  have hTc := TT_cdK
  have hRc := (Rr_cd hp).continuousAt
  have hNc := Nn_cd.continuous.continuousAt (x := ((0, 0, 1) : ℝ × ℝ × ℝ))
  have c2 : ContDiffAt ℝ ∞ (fun σ : ℝ × ℝ × ℝ => dl σ.2.1) (0, 0, 1) :=
    dl_cd (contDiff_fst.comp contDiff_snd).contDiffAt
  have e1 : ∀ᶠ τ in 𝓝 ((0, 0, 1) : ℝ × ℝ × ℝ), TT τ ≠ 0 :=
    hTc.continuousAt.eventually_ne (by rw [TT_K]; exact v20)
  have e2 : ∀ᶠ τ in 𝓝 ((0, 0, 1) : ℝ × ℝ × ℝ), Nn τ + Rr τ ≠ 0 :=
    (hNc.add hRc).eventually_ne (by rw [Pi.add_apply, Rr_K, add_zero]; exact hN.ne')
  have e3 : ∀ᶠ τ in 𝓝 ((0, 0, 1) : ℝ × ℝ × ℝ), Nn τ - Rr τ ≠ 0 :=
    (hNc.sub hRc).eventually_ne (by rw [Pi.sub_apply, Rr_K, sub_zero]; exact hN.ne')
  have e4 : ∀ᶠ τ in 𝓝 ((0, 0, 1) : ℝ × ℝ × ℝ),
      ‖TT τ‖ / 2 < (v2 * ((starRingEnd ℂ) (TT τ) * ee (dl τ.2.1 / 3))).re := by
    refine ContinuousAt.eventually_lt (hTc.continuousAt.norm.div_const 2) ?_
      (by simp only [TT_K, dl_nonpos le_rfl]; exact v2_ang)
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
      ((Complex.continuous_conj.continuousAt.comp hTc.continuousAt).mul
        (ee_cd (c2.div_const 3)).continuousAt))
  filter_upwards [e1, e2, e3, e4] with τ f1 f2 f3 f4 hτ
  have hsum := hτ.2.2
  simp only [Pb]
  rcases le_or_gt 0 τ.1 with hs | hs
  · have : dl (-τ.1) = 0 := dl_nonpos (by linarith)
    rw [this] at hsum ⊢
    rw [BB, if_pos hs, sub_zero, sub_self, add_zero,
      show 1 - dl τ.2.1 - dl τ.1 = dl τ.2.2 by linarith]
  · have hu : dl τ.1 = 0 := dl_nonpos hs.le
    rw [hu] at hsum ⊢
    obtain ⟨-, -, g3⟩ := bt_glue f1 (dl τ.2.1) f4
    have hsw : TT (sw τ) = (TT τ)⁻¹ := eq_inv_of_mul_eq_one_right (TT_mul_sw f2 f3)
    rw [BB, if_neg (not_le.2 hs), sub_zero, g3, hsw,
      show 1 - dl τ.2.1 - dl (-τ.1) = dl τ.2.2 by linarith]
    ring

lemma BB_K : BB (0, 0, 1) = -v2 := by
  rw [BB_form.self_of_nhds Sg_K, TT_K]
  simp only [neg_zero, dl_nonpos le_rfl, Pb_zero]
  have := bt_K.self_of_nhds
  simpa using this

lemma mang_one {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) : mang f t x 1 = 1 := by
  have := mang_mul (f := f) t x 1
  rwa [hf.2.2.2.2, one_mul] at this

lemma kg_one (s : ℝ) : kg s 1 = s := by simp [kg]

lemma ac_K {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) : ac f t x (0, 0, 1) = (0, 0, 1) := by
  simp only [ac, neg_zero, dl_nonpos le_rfl, dl_one, mang_one hf, kg_one, kg_nonpos le_rfl]
  simp

lemma FE_kg {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {q0 : ℝ × ℝ × P} (h0 : q0.2.1 = 0) {s m m' : ℝ × ℝ × P → ℝ} (cs : ContDiffAt ℝ ∞ s q0)
    (he : FE q0 (fun q => expNegInvGlue (s q)) (fun _ => 0)) (hm : FE q0 m m') (hm0 : 0 < m' q0) :
    FE q0 (fun q => kg (s q) (m q)) s := by
  have hΨ : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => a.1 / (1 + a.1 * log (1 - exp 1 * a.2.1 * log a.2.2)))
      (s q0, 0, m' q0) := by
    have b1 : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => a.1) (s q0, 0, m' q0) := contDiffAt_fst
    have b2 : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => a.2.1) (s q0, 0, m' q0) :=
      (contDiff_fst.comp contDiff_snd).contDiffAt
    have b3 : ContDiffAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => log a.2.2) (s q0, 0, m' q0) :=
      ((contDiff_snd.comp contDiff_snd).contDiffAt).log hm0.ne'
    exact b1.div (contDiffAt_const.add (b1.mul
      ((contDiffAt_const.sub ((contDiffAt_const.mul b2).mul b3)).log (by simp)))) (by simp)
  exact (((FE.refl cs).prod (he.prod hm)).comp h0 hΨ).congr_right cs
    (Eventually.of_forall fun q _ => by simp)

/-! ### The flat chain -/

/-- the normalised side data in polar coordinates at `K` -/
def PolS : Prop := ∀ θ0 ∈ Icc (0 : ℝ) π, ∃ S0 S1 S2 : ℝ × ℝ → ℝ,
  ContDiffAt ℝ ∞ S0 (θ0, 0) ∧ ContDiffAt ℝ ∞ S1 (θ0, 0) ∧ ContDiffAt ℝ ∞ S2 (θ0, 0) ∧
  |S0 (θ0, 0)| < 1 ∧ |S1 (θ0, 0)| < 1 ∧ S2 (θ0, 0) = 1 ∧
  ∀ᶠ q : ℝ × ℝ in 𝓝 (θ0, 0), 0 < q.2 → Sg (q.2 * S0 q, q.2 * S1 q, S2 q) ∧
    TT (q.2 * S0 q, q.2 * S1 q, S2 q) = v2 * zt q.1 q.2 ^ 2

lemma Th_cd : ContDiff ℝ ∞ Th := by
  unfold Th
  exact ((contDiff_fst.pow 2).mul contDiff_snd).prodMk
    ((contDiff_fst.pow 3).mul (contDiff_const.add (contDiff_snd.pow 3)))

lemma Gm_cd (B : ℂ) : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ => Gm a.1 a.2) (B, 0) := by
  have hw : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ => Cc a.2) (B, 0) :=
    ContDiffAt.comp (B, (0 : ℂ)) (g := Cc) (f := Prod.snd) (Cc_cd.restrict_scalars ℝ) contDiffAt_snd
  exact ((contDiffAt_fst.pow 2).mul contDiffAt_const).prodMk
    ((contDiffAt_const.mul (contDiffAt_fst.pow 3)).mul (hw.mul (contDiffAt_const.add contDiffAt_snd)))

lemma Gm_ne {B : ℂ} (hB : B ≠ 0) (w : ℂ) : Gm B w ≠ 0 := fun h =>
  mul_ne_zero (pow_ne_zero 2 hB) v20 (congrArg Prod.fst h)

lemma Gm_zt (B : ℂ) (θ r : ℝ) : Th (B * (zt θ r)⁻¹, v2 * zt θ r ^ 2) = Gm B (pol θ r) :=
  Gm_eq (zt_mul θ r) (x := (r : ℂ) ^ 2 * Complex.exp (θ * Complex.I)) rfl rfl (Cc_sq _) rfl

set_option maxHeartbeats 1600000 in
lemma chain_core {f : ℝ × ℝ → ℂ} {Γ : ℝ × (ℂ × ℂ) → ℂ × ℂ} (hf : Good f)
    (hΓ : Desc f Γ) (x0 : ℝ) {q0 : ℝ × ℝ × (ℝ × ℂ)} (h0 : q0.2.1 = 0) (hB0 : q0.2.2.2 ≠ 0)
    (hx : phs (-v2 ^ 2 * q0.2.2.2) = ee x0) {σ : ℝ × ℝ × (ℝ × ℂ) → ℝ × ℝ × ℝ}
    {ζ w : ℝ × ℝ × (ℝ × ℂ) → ℂ} (cσ : ContDiffAt ℝ ∞ σ q0) (hσ0 : σ q0 = (0, 0, 1))
    (cζ : ContDiffAt ℝ ∞ ζ q0) (hζ1 : ζ q0 = 1) (cw : ContDiffAt ℝ ∞ w q0) (hw0 : w q0 = 0)
    (hGz : ∀ B q, Th (B * (ζ q)⁻¹, v2 * ζ q ^ 2) = Gm B (w q))
    (hSq : ∀ᶠ q in 𝓝 q0, 0 < q.2.1 → Sg (σ q) ∧ TT (σ q) = v2 * ζ q ^ 2)
    (d0 : FE q0 (fun q => dl (σ q).1) (fun _ => 0))
    (e0 : FE q0 (fun q => expNegInvGlue (σ q).1) (fun _ => 0))
    (d0' : FE q0 (fun q => dl (-(σ q).1)) (fun _ => 0))
    (e0' : FE q0 (fun q => expNegInvGlue (-(σ q).1)) (fun _ => 0))
    (d1 : FE q0 (fun q => dl (σ q).2.1) (fun _ => 0))
    (e1 : FE q0 (fun q => expNegInvGlue (σ q).2.1) (fun _ => 0)) :
    FE q0 (fun q => Γ (q.2.2.1, Gm q.2.2.2 (w q)))
      (fun q => NN (Gm (-v2 * f (q.2.2.1, Lx x0 (-v2 ^ 2 * q.2.2.2))) (w q))) := by
  have ct : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => q.2.2.1) q0 :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have cB : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => q.2.2.2) q0 :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hζne : ζ q0 ≠ 0 := by rw [hζ1]; exact one_ne_zero
  have hYne : -v2 ^ 2 * q0.2.2.2 ≠ 0 := mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 v20)) hB0
  obtain ⟨T, hT⟩ : ∃ T : ℝ × ℝ × (ℝ × ℂ) → ℂ, T = fun q => v2 * ζ q ^ 2 := ⟨_, rfl⟩
  obtain ⟨β1, hβ1⟩ : ∃ β1 : ℝ × ℝ × (ℝ × ℂ) → ℂ, β1 = fun q => -v2 * ((‖ζ q‖ : ℂ) * (ζ q)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ × ℝ × (ℝ × ℂ) → ℝ, X = fun q => Lx x0 (-v2 ^ 2 * q.2.2.2) := ⟨_, rfl⟩
  have cT : ContDiffAt ℝ ∞ T q0 := by rw [hT]; exact contDiffAt_const.mul (cζ.pow 2)
  have hT0 : T q0 = v2 := by simp only [hT, hζ1]; simp
  have cβ : ContDiffAt ℝ ∞ β1 q0 := by
    rw [hβ1]; exact contDiffAt_const.mul ((ofReal_cd (cζ.norm ℝ hζne)).mul (cζ.inv hζne))
  have hβ0 : β1 q0 = -v2 := by simp only [hβ1, hζ1]; simp
  have cX : ContDiffAt ℝ ∞ X q0 := by
    rw [hX]
    exact ContDiffAt.comp q0 (g := Lx x0) (Lx_cd hx hYne) (contDiffAt_const.mul cB)
  have d2 : FE q0 (fun q => dl (σ q).2.2) (fun _ => 1) := by
    have cd : ContDiff ℝ ∞ (fun a : (ℝ × ℝ) × ℝ => 1 - a.1.1 - a.1.2 - a.2) := by fun_prop
    refine ((((d0.prod d0').prod d1).comp h0 cd.contDiffAt).congr_left ?_).congr_right
      contDiffAt_const (Eventually.of_forall fun q _ => by simp)
    filter_upwards [hSq] with q h1 h2
    have := (h1 h2).1.2.2
    linarith
  -- the phase
  have hbt : ∀ᶠ q in 𝓝 q0, bt (T q) 0 0 1 = β1 q := by
    rw [hT, hβ1]
    have : Tendsto ζ (𝓝 q0) (𝓝 1) := by
      have := cζ.continuousAt.tendsto; rwa [hζ1] at this
    exact this.eventually bt_K
  have hform : ∀ᶠ q in 𝓝 q0, Sg (σ q) →
      BB (σ q) = Pb (TT (σ q), dl (σ q).1, dl (-(σ q).1), dl (σ q).2.1) := by
    have : Tendsto σ (𝓝 q0) (𝓝 (0, 0, 1)) := by rw [← hσ0]; exact cσ.continuousAt
    exact this.eventually BB_form
  have cPb : ContDiffAt ℝ ∞ Pb (T q0, 0, 0, 0) := by rw [hT0]; exact Pb_cd
  have bb : FE q0 (fun q => BB (σ q)) β1 := by
    refine ((((FE.refl cT).prod (d0.prod (d0'.prod d1))).comp h0 cPb).congr_left ?_).congr_right cβ ?_
    · filter_upwards [hform, hSq] with q h1 h2 h3
      rw [h1 (h2 h3).1, (h2 h3).2, hT]
    · filter_upwards [hbt] with q h1 _
      rw [Pb_zero, h1]
  -- the first point
  have hζe : ∀ᶠ q in 𝓝 q0, ζ q ≠ 0 := cζ.continuousAt.eventually_ne hζne
  have hv2i : (-v2)⁻¹ = -v2 ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [neg_mul_neg, ← v23]; ring
  have key1 : ∀ q, ζ q ≠ 0 →
      q.2.2.2 * (ζ q)⁻¹ * (β1 q)⁻¹ = ((‖ζ q‖⁻¹ : ℝ) : ℂ) * (-v2 ^ 2 * q.2.2.2) := by
    intro q h1
    have h2 : (‖ζ q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1)
    simp only [hβ1]
    rw [mul_inv, mul_inv, inv_inv, hv2i]; push_cast; field_simp
  have cY : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ => Lx x0 (a.1 * a.2⁻¹)) (q0.2.2.2 * (ζ q0)⁻¹, β1 q0) := by
    have hy : q0.2.2.2 * (ζ q0)⁻¹ * (β1 q0)⁻¹ = -v2 ^ 2 * q0.2.2.2 := by
      rw [key1 q0 hζne, hζ1]; simp
    have h1 : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ => a.1 * a.2⁻¹) (q0.2.2.2 * (ζ q0)⁻¹, β1 q0) :=
      contDiffAt_fst.mul (contDiffAt_snd.inv (by rw [hβ0]; exact neg_ne_zero.2 v20))
    exact ContDiffAt.comp (q0.2.2.2 * (ζ q0)⁻¹, β1 q0) (g := Lx x0)
      (by simp only [hy]; exact Lx_cd hx hYne) h1
  have xx : FE q0 (fun q => Lx x0 (q.2.2.2 * (ζ q)⁻¹ * (BB (σ q))⁻¹)) X := by
    refine (((FE.refl (cB.mul (cζ.inv hζne))).prod bb).comp h0 cY).congr_right cX ?_
    filter_upwards [hζe] with q h1 _
    simp only [hX, Pi.inv_apply]
    rw [key1 q h1, Lx_pos x0 (inv_pos.2 (norm_pos_iff.2 h1))]
  obtain ⟨xq, hxq⟩ : ∃ xq : ℝ × ℝ × (ℝ × ℂ) → ℝ,
      xq = fun q => Lx x0 (q.2.2.2 * (ζ q)⁻¹ * (BB (σ q))⁻¹) := ⟨_, rfl⟩
  rw [← hxq] at xx
  -- the mean speeds
  have mm : ∀ {u v u' v' : ℝ × ℝ × (ℝ × ℂ) → ℝ}, FE q0 u v → FE q0 u' v' →
      FE q0 (fun q => mang f q.2.2.1 (u q) (u' q)) (fun q => mang f q.2.2.1 (v q) (v' q)) := by
    intro u v u' v' h1 h2
    exact ((FE.refl ct).prod (h1.prod h2)).comp h0
      (Ψ := fun a : ℝ × ℝ × ℝ => mang f a.1 a.2.1 a.2.2) (mang_contDiff hf.1).contDiffAt
  have aa : ∀ {u v u' v' : ℝ × ℝ × (ℝ × ℂ) → ℝ}, FE q0 u v → FE q0 u' v' →
      FE q0 (fun q => u q + u' q) (fun q => v q + v' q) := by
    intro u v u' v' h1 h2
    exact (h1.prod h2).comp h0 (Ψ := fun a : ℝ × ℝ => a.1 + a.2)
      (contDiff_fst.add contDiff_snd).contDiffAt
  have m1 := mm xx d0
  have m2 := mm (aa (aa xx d0) d1) d0'
  have m3 := mm (aa xx d0) d1
  have m4 := mm (aa (aa (aa xx d0) d1) d0') d2
  have k1 := FE_kg h0 (cσ.fst) e0 m1 (mang_pos hf _ _ _)
  have k2 := FE_kg h0 (cσ.fst.neg) e0' m2 (mang_pos hf _ _ _)
  have k3 := FE_kg h0 (cσ.snd.fst) e1 m3 (mang_pos hf _ _ _)
  have k4 : FE q0 (fun q => kg (σ q).2.2 (mang f q.2.2.1 (xq q + dl (σ q).1 + dl (σ q).2.1
      + dl (-(σ q).1)) (dl (σ q).2.2))) (fun q => (σ q).2.2) := by
    refine (((FE.refl cσ.snd.snd).prod m4).comp h0 (Ψ := fun a : ℝ × ℝ => kg a.1 a.2) ?_).congr_right
      cσ.snd.snd (Eventually.of_forall fun q _ => by simp only [mang_one hf, kg_one])
    simp only [mang_one hf]
    refine kg_contDiffAt one_pos ?_
    rw [hσ0]; simp [dl_one]
  have ss : FE q0 (fun q => ac f q.2.2.1 (xq q) (σ q)) σ := by
    have k12 : FE q0 (fun q => kg (σ q).1 (mang f q.2.2.1 (xq q) (dl (σ q).1))
        - kg (-(σ q).1) (mang f q.2.2.1 (xq q + dl (σ q).1 + dl (σ q).2.1) (dl (-(σ q).1)))
        - (σ q).1) (fun q => (σ q).1) := by
      have cd : ContDiff ℝ ∞ (fun a : (ℝ × ℝ) × ℝ => a.1.1 - a.1.2 - a.2) := by fun_prop
      exact (((k1.prod k2).prod (FE.refl cσ.fst)).comp h0 cd.contDiffAt).congr_right cσ.fst
        (Eventually.of_forall fun q _ => by simp)
    exact k12.prod (k3.prod k4)
  -- the new disc coordinate and phase
  have cTσ : ContDiffAt ℝ ∞ TT (σ q0) := by rw [hσ0]; exact TT_cdK
  have tt : FE q0 (fun q => TT (ac f q.2.2.1 (xq q) (σ q))) T :=
    (ss.comp h0 cTσ).congr_right cT (hSq.mono fun q h1 h2 => by rw [(h1 h2).2, hT])
  have g0 : FE q0 (fun q => dl (ac f q.2.2.1 (xq q) (σ q)).1) (fun _ => 0) :=
    (ss.comp h0 (Ψ := fun a : ℝ × ℝ × ℝ => dl a.1) (dl_cd contDiffAt_fst)).trans d0
  have g0' : FE q0 (fun q => dl (-(ac f q.2.2.1 (xq q) (σ q)).1)) (fun _ => 0) :=
    (ss.comp h0 (Ψ := fun a : ℝ × ℝ × ℝ => dl (-a.1)) (dl_cd contDiffAt_fst.neg)).trans d0'
  have g1 : FE q0 (fun q => dl (ac f q.2.2.1 (xq q) (σ q)).2.1) (fun _ => 0) :=
    (ss.comp h0 (Ψ := fun a : ℝ × ℝ × ℝ => dl a.2.1)
      (dl_cd (contDiff_fst.comp contDiff_snd).contDiffAt)).trans d1
  have hform' := ss.ev h0 (p := fun τ => Sg τ → BB τ = Pb (TT τ, dl τ.1, dl (-τ.1), dl τ.2.1))
    (by rw [hσ0]; exact BB_form)
  have bb' : FE q0 (fun q => BB (ac f q.2.2.1 (xq q) (σ q))) β1 := by
    refine (((tt.prod (g0.prod (g0'.prod g1))).comp h0 cPb).congr_left ?_).congr_right cβ ?_
    · filter_upwards [hform', hSq] with q h1 h2 h3
      exact h1 h3 (ac_Sg hf _ _ (h2 h3).1)
    · filter_upwards [hbt] with q h1 _
      rw [Pb_zero, h1]
  have ff : FE q0 (fun q => f (q.2.2.1, xq q)) (fun q => f (q.2.2.1, X q)) :=
    ((FE.refl ct).prod xx).comp h0 (Ψ := f) hf.1.contDiffAt
  have hfne : ∀ a, f a ≠ 0 := fun a => norm_ne_zero_iff.1 (by rw [hf.2.1 a]; exact one_ne_zero)
  have hTh : Th (f (q0.2.2.1, X q0) * β1 q0, T q0) ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp only [Th, hT0, hβ0, Prod.fst_zero] at h1
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (hfne _) (neg_ne_zero.2 v20))) v20 h1
  have cΨ : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ × ℂ => NN (Th (a.1 * a.2.1, a.2.2)))
      (f (q0.2.2.1, X q0), β1 q0, T q0) := by
    have h1 : ContDiff ℝ ∞ (fun a : ℂ × ℂ × ℂ => Th (a.1 * a.2.1, a.2.2)) :=
      Th_cd.comp ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))
    exact ContDiffAt.comp (f (q0.2.2.1, X q0), β1 q0, T q0) (g := NN) (NN_contDiffAt hTh)
      h1.contDiffAt
  have HH := (ff.prod (bb'.prod tt)).comp h0 cΨ
  refine (HH.congr_left ?_).congr_right ?_ ?_
  · -- the value of `Γ`
    have n1 := bb.ev h0 (p := fun z => z ≠ 0)
      (isOpen_ne.mem_nhds (by rw [hβ0]; exact neg_ne_zero.2 v20))
    have n2 := tt.ev h0 (p := fun z => z ≠ 0) (isOpen_ne.mem_nhds (by rw [hT0]; exact v20))
    have n3 : ∀ᶠ q in 𝓝 q0, q.2.2.2 ≠ 0 := cB.continuousAt.eventually_ne hB0
    filter_upwards [n1, n2, n3, hζe, hSq] with q h1 h2 h3 h4 h5 h6
    have hβ := h1 h6
    obtain ⟨hs1, hs2⟩ := h5 h6
    have hY : q.2.2.2 * (ζ q)⁻¹ * (BB (σ q))⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero h3 (inv_ne_zero h4)) (inv_ne_zero hβ)
    have hG : Gm q.2.2.2 (w q)
        = ws ‖q.2.2.2 * (ζ q)⁻¹ * (BB (σ q))⁻¹‖ (HZ (ee (xq q)) (σ q)) := by
      rw [HZ, ws_Th, ← mul_assoc, hxq]
      simp only
      rw [ee_Lx x0 hY, phs_mul_norm hY, inv_mul_cancel_right₀ hβ, hs2]
      exact (hGz _ _).symm
    have hT1 : TT (σ q) ≠ 0 := by rw [hs2]; exact mul_ne_zero v20 (pow_ne_zero 2 h4)
    rw [hG, hΓ q.2.2.1 (xq q) (σ q) _ hs1 (norm_pos_iff.2 hY) (Or.inr ⟨hT1, h2 h6⟩), HZ]
  · -- smoothness of the reference
    have c1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => -v2 * f (q.2.2.1, X q)) q0 :=
      contDiffAt_const.mul (hf.1.contDiffAt.comp q0 (ct.prodMk cX))
    have c4 : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ => NN (Gm a.1 a.2))
        (-v2 * f (q0.2.2.1, X q0), w q0) := by
      rw [hw0]
      exact ContDiffAt.comp (-v2 * f (q0.2.2.1, X q0), (0 : ℂ)) (g := NN)
        (NN_contDiffAt (Gm_ne (mul_ne_zero (neg_ne_zero.2 v20) (hfne _)) _)) (Gm_cd _)
    have c5 := ContDiffAt.comp q0 (g := fun a : ℂ × ℂ => NN (Gm a.1 a.2)) c4 (c1.prodMk cw)
    rw [hX] at c5
    exact c5
  · filter_upwards [hζe] with q h1 _
    have h2 : Th (f (q.2.2.1, X q) * β1 q, T q)
        = ws ‖ζ q‖ (Gm (-v2 * f (q.2.2.1, X q)) (w q)) := by
      rw [← hGz, ws_Th]
      simp only [hβ1, hT]
      congr 2; ring
    rw [h2, NN_ws (norm_pos_iff.2 h1) (Gm_ne (mul_ne_zero (neg_ne_zero.2 v20) (hfne _)) _), hX]

lemma polar_step {f : ℝ × ℝ → ℂ} {Γ : ℝ × (ℂ × ℂ) → ℂ × ℂ} (hP : PolS) (hf : Good f)
    (hΓ : Desc f Γ) (x0 : ℝ) {q0 : ℝ × ℝ × (ℝ × ℂ)} (h0 : q0.2.1 = 0) (hB0 : q0.2.2.2 ≠ 0)
    (hx : phs (-v2 ^ 2 * q0.2.2.2) = ee x0) (hθ : q0.1 ∈ Icc (0 : ℝ) π) :
    FE q0 (fun q => Γ (q.2.2.1, Gm q.2.2.2 (pol q.1 q.2.1)))
      (fun q => NN (Gm (-v2 * f (q.2.2.1, Lx x0 (-v2 ^ 2 * q.2.2.2))) (pol q.1 q.2.1))) := by
  obtain ⟨S0, S1, S2, hS0, hS1, hS2, b0, b1, b2, hS⟩ := hP q0.1 hθ
  have hq : ((q0.1, 0) : ℝ × ℝ) = (q0.1, q0.2.1) := by rw [h0]
  rw [hq] at hS0 hS1 hS2 b0 b1 b2 hS
  have cpr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => (q.1, q.2.1)) q0 :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  have cr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => q.2.1) q0 := r_cd.contDiffAt
  have s0 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => S0 (q.1, q.2.1)) q0 :=
    ContDiffAt.comp q0 (g := S0) hS0 cpr
  have s1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => S1 (q.1, q.2.1)) q0 :=
    ContDiffAt.comp q0 (g := S1) hS1 cpr
  have s2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => S2 (q.1, q.2.1)) q0 :=
    ContDiffAt.comp q0 (g := S2) hS2 cpr
  have zc := zt_cd q0.1
  rw [hq] at zc
  have cζ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℂ) => zt q.1 q.2.1) q0 :=
    ContDiffAt.comp q0 (g := fun a : ℝ × ℝ => zt a.1 a.2)
      (f := fun q : ℝ × ℝ × (ℝ × ℂ) => (q.1, q.2.1)) zc cpr
  have hSq := cpr.continuousAt.tendsto.eventually hS
  have n0 := FE_dl (q0 := q0) s0.neg (by linarith [(abs_lt.1 b0).1])
  have n1 := FE_eg (q0 := q0) s0.neg (by linarith [(abs_lt.1 b0).1])
  refine chain_core (σ := fun q => (q.2.1 * S0 (q.1, q.2.1), q.2.1 * S1 (q.1, q.2.1), S2 (q.1, q.2.1)))
    (ζ := fun q => zt q.1 q.2.1) (w := fun q => pol q.1 q.2.1) hf hΓ x0 h0 hB0 hx
    ((cr.mul s0).prodMk ((cr.mul s1).prodMk s2)) ?_ cζ (by simp only [h0, zt_zero])
    (ContDiffAt.comp q0 (g := fun a : ℝ × ℝ => pol a.1 a.2)
      (f := fun q : ℝ × ℝ × (ℝ × ℂ) => (q.1, q.2.1)) pol_cd.contDiffAt cpr)
    (by simp only [h0, pol_zero])
    (fun B q => Gm_zt B q.1 q.2.1) hSq (FE_dl s0 (abs_lt.1 b0).2) (FE_eg s0 (abs_lt.1 b0).2)
    ?_ ?_ (FE_dl s1 (abs_lt.1 b1).2) (FE_eg s1 (abs_lt.1 b1).2)
  · simp only [b2]; simp only [h0, zero_mul]
  · simpa only [mul_neg] using n0
  · simpa only [mul_neg] using n1

/-- value on `K` itself -/
lemma K_value {f : ℝ × ℝ → ℂ} {Γ : ℝ × (ℂ × ℂ) → ℂ × ℂ} (hf : Good f) (hΓ : Desc f Γ) (t x0 : ℝ)
    {B : ℂ} (hB : B ≠ 0) :
    Γ (t, Gm B 0) = NN (Gm (-v2 * f (t, Lx x0 (-v2 ^ 2 * B))) 0) := by
  have hY : -v2 ^ 2 * B ≠ 0 := mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 v20)) hB
  have hG0 : ∀ A : ℂ, Gm A 0 = Th (A, v2) := by
    intro A
    simp only [Gm, Th, Cc_zero, v23, Prod.mk.injEq]
    exact ⟨trivial, by ring⟩
  have h1 : Gm B 0 = ws ‖-v2 ^ 2 * B‖ (HZ (ee (Lx x0 (-v2 ^ 2 * B))) (0, 0, 1)) := by
    rw [HZ, ws_Th, BB_K, TT_K, ee_Lx x0 hY, ← mul_assoc, phs_mul_norm hY, hG0]
    congr 2
    linear_combination (-B) * v23
  rw [h1, hΓ t _ _ _ Sg_K (norm_pos_iff.2 hY) (Or.inl le_rfl), ac_K hf, HZ, BB_K, TT_K, hG0,
    mul_comm (f _)]

set_option maxHeartbeats 1600000 in
theorem caseII {f : ℝ × ℝ → ℂ} {Γ : ℝ × (ℂ × ℂ) → ℂ × ℂ} (hP : PolS) (hf : Good f)
    (hΓ : Desc f Γ) (t0 x0 : ℝ) {c0 : ℝ} (hc : 0 < c0) :
    ContDiffAt ℝ ∞ Γ (t0, ws c0 (HZ (ee x0) (0, 0, 1))) := by
  have hc' : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set B0 : ℂ := c0 * (ee x0 * -v2) with hB
  have hB0 : B0 ≠ 0 := mul_ne_zero hc' (mul_ne_zero (ee_ne _) (neg_ne_zero.2 v20))
  have hx : phs (-v2 ^ 2 * B0) = ee x0 := by
    have : -v2 ^ 2 * B0 = c0 * ee x0 := by rw [hB]; linear_combination (c0 * ee x0) * v23
    rw [this, phs_pos_mul hc, phs, ee_norm]; simp
  have hp0 : ws c0 (HZ (ee x0) (0, 0, 1)) = Gm B0 0 := by
    rw [HZ, ws_Th, BB_K, TT_K]
    simp only [Gm, Th, Cc_zero, v23, Prod.mk.injEq]
    exact ⟨by rw [hB], by rw [hB]; ring⟩
  have hfne : ∀ a, f a ≠ 0 := fun a => norm_ne_zero_iff.1 (by rw [hf.2.1 a]; exact one_ne_zero)
  -- the reference
  obtain ⟨R, hR⟩ : ∃ R : ℂ × (ℝ × ℂ) → ℂ × ℂ, R = fun z =>
    NN (Gm (-v2 * f (z.2.1, Lx x0 (-v2 ^ 2 * z.2.2))) z.1) := ⟨_, rfl⟩
  have hYne : -v2 ^ 2 * B0 ≠ 0 := mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 v20)) hB0
  have cR : ContDiffAt ℝ ∞ R (0, (t0, B0)) := by
    rw [hR]
    have ct : ContDiffAt ℝ ∞ (fun z : ℂ × (ℝ × ℂ) => z.2.1) (0, (t0, B0)) :=
      (contDiff_fst.comp contDiff_snd).contDiffAt
    have cB : ContDiffAt ℝ ∞ (fun z : ℂ × (ℝ × ℂ) => -v2 ^ 2 * z.2.2) (0, (t0, B0)) :=
      contDiffAt_const.mul (contDiff_snd.comp contDiff_snd).contDiffAt
    have cX : ContDiffAt ℝ ∞ (fun z : ℂ × (ℝ × ℂ) => Lx x0 (-v2 ^ 2 * z.2.2)) (0, (t0, B0)) :=
      ContDiffAt.comp ((0 : ℂ), (t0, B0)) (g := Lx x0) (Lx_cd hx hYne) cB
    have c1 : ContDiffAt ℝ ∞ (fun z : ℂ × (ℝ × ℂ) => (-v2 * f (z.2.1, Lx x0 (-v2 ^ 2 * z.2.2)), z.1))
        (0, (t0, B0)) :=
      (contDiffAt_const.mul (ContDiffAt.comp ((0 : ℂ), (t0, B0)) (g := f) hf.1.contDiffAt
        (ct.prodMk cX))).prodMk contDiffAt_fst
    exact ContDiffAt.comp ((0 : ℂ), (t0, B0)) (g := NN)
      (NN_contDiffAt (Gm_ne (mul_ne_zero (neg_ne_zero.2 v20) (hfne _)) _))
      (ContDiffAt.comp ((0 : ℂ), (t0, B0)) (g := fun a : ℂ × ℂ => Gm a.1 a.2)
        (f := fun z : ℂ × (ℝ × ℂ) => (-v2 * f (z.2.1, Lx x0 (-v2 ^ 2 * z.2.2)), z.1)) (Gm_cd _) c1)
  -- the flat difference
  have hflat : ContDiffAt ℝ ∞ (fun z : ℂ × (ℝ × ℂ) => Γ (z.2.1, Gm z.2.2 z.1) - R z)
      (0, (t0, B0)) := by
    refine flat_extend1 (P := ℝ × ℂ) (F := ℂ × ℂ) (κ := 1) (p0 := (t0, B0))
      (h := fun z : ℂ × (ℝ × ℂ) => Γ (z.2.1, Gm z.2.2 z.1) - R z) one_pos 0 ?_ fun θ hθ => ?_
    · have : ∀ᶠ p : ℝ × ℂ in 𝓝 (t0, B0), p.2 ≠ 0 := continuous_snd.continuousAt.eventually_ne hB0
      filter_upwards [this] with p hp
      rw [sub_eq_zero, hR]; exact K_value hf hΓ p.1 x0 hp
    · obtain ⟨-, J, hJ, he⟩ := polar_step hP hf hΓ x0 (q0 := (θ, 0, (t0, B0))) rfl hB0 hx hθ
      refine ⟨J, hJ, ?_⟩
      filter_upwards [he] with q h1 h2
      simp only [hR]
      rw [h1 h2]; simp [pre]
  have hall : ContDiffAt ℝ ∞ (fun z : ℂ × (ℝ × ℂ) => Γ (z.2.1, Gm z.2.2 z.1)) (0, (t0, B0)) :=
    (hflat.add cR).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)
  -- back to `(P, Q)`
  obtain ⟨G, cG, hG0, hGr⟩ := Gm_local hB0
  rw [hp0]
  have c5 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => G p.2) (t0, Gm B0 0) :=
    ContDiffAt.comp (t0, Gm B0 0) (g := G) (f := Prod.snd) cG contDiffAt_snd
  have c6 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => ((G p.2).2, (p.1, (G p.2).1))) (t0, Gm B0 0) :=
    c5.snd.prodMk (contDiffAt_fst.prodMk c5.fst)
  have c7 := ContDiffAt.comp (t0, Gm B0 0)
    (g := fun z : ℂ × (ℝ × ℂ) => Γ (z.2.1, Gm z.2.2 z.1)) (by simp only [hG0]; exact hall) c6
  refine c7.congr_of_eventuallyEq ?_
  have hs : Tendsto (fun p : ℝ × (ℂ × ℂ) => p.2) (𝓝 (t0, Gm B0 0)) (𝓝 (Gm B0 0)) :=
    continuous_snd.tendsto' _ _ rfl
  filter_upwards [hs.eventually hGr] with p hp
  simp only [Function.comp_apply]
  rw [hp]

end M497847
end Part18

section Part19
/-! Part 19: the induced motion is smooth at the sets with at least two points (off the knot `K`). -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff

lemma dl_zero {s : ℝ} (h : dl s = 0) : s ≤ 0 := by
  by_contra hn
  exact absurd h (dl_pos (not_le.1 hn)).ne'

lemma pos_of_dl {s : ℝ} (h : 0 < dl s) : 0 < s := by
  by_contra hn
  rw [dl_nonpos (not_lt.1 hn)] at h; exact lt_irrefl _ h

lemma phs_mul_normI (z : ℂ) (h : z ≠ 0) : (‖z‖ : ℂ) * phs z = z := by
  have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  rw [phs]; field_simp

lemma BB_norm' {σ : ℝ × ℝ × ℝ} (h : Sg σ) (hg : 0 ≤ σ.1 ∨ TT σ ≠ 0) : ‖BB σ‖ = 1 := by
  obtain ⟨s, a, b⟩ := σ
  rcases le_or_gt 0 s with hs | hs
  · exact Bij.BB_norm h hs
  · have hT := hg.resolve_left (not_le.2 hs)
    have h1 : BB (s, a, b) = ee (dl a) * BB (-s, b, a) / phs (TT (s, a, b)) := by
      rw [Bij.BB_pos (by linarith : 0 ≤ -s)]; exact if_neg (not_le.2 hs)
    rw [h1, norm_div, norm_mul, ee_norm, phs_norm hT, Bij.BB_norm (Sg_sw h) (by linarith)]; norm_num

lemma cube_factor (T : ℂ) : (T - v0) * (T - v1) * (T - v2) = T ^ 3 - 1 := by
  have e1 : v1 + v2 = -1 := by
    apply Complex.ext
    · simp [v1, v2]; try norm_num
    · simp [v1, v2]
  have e2 : v1 * v2 = 1 := by
    apply Complex.ext
    · simp [v1, v2, Complex.mul_re]; ring_nf; rw [sq3]; norm_num
    · simp [v1, v2, Complex.mul_im]; ring
  rw [v0]
  linear_combination (-(T - 1) * T) * e1 + (T - 1) * e2

/-- the signed sides of a point `T` near the arc `0` -/
noncomputable def Ls (T : ℂ) : ℝ × ℝ × ℝ :=
  (√3 * (1 - ‖T‖ ^ 2) / √((‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖) * (‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖)
      * (‖T - v0‖ + ‖T - v1‖ + ‖T - v2‖)),
    √(‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖), √(‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖))

lemma Ls_TT {T : ℂ} (h1 : 0 < ‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖)
    (h2 : 0 < ‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖) {m : ℝ} (hm : 0 < m) : TT (m • Ls T) = T := by
  have hh := heron_norm T
  have hS : 0 < ‖T - v0‖ + ‖T - v1‖ + ‖T - v2‖ := by
    linarith [norm_nonneg (T - v0), norm_nonneg (T - v1), norm_nonneg (T - v2)]
  set p1 := ‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖ with hp1
  set p2 := ‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖ with hp2
  set S := ‖T - v0‖ + ‖T - v1‖ + ‖T - v2‖ with hSd
  have hD : 0 < p1 * p2 * S := by positivity
  have e0 : (√3 * (1 - ‖T‖ ^ 2) / √(p1 * p2 * S)) ^ 2 = ‖T - v1‖ + ‖T - v2‖ - ‖T - v0‖ := by
    rw [div_pow, mul_pow, Real.sq_sqrt hD.le, sq3, ← hh]; field_simp
  refine TT_of_sides hm e0 (Real.sq_sqrt h1.le) (Real.sq_sqrt h2.le) ?_
  change √3 * (1 - ‖T‖ ^ 2) / √(p1 * p2 * S) * √p1 * √p2 *
    √((√3 * (1 - ‖T‖ ^ 2) / √(p1 * p2 * S)) ^ 2 + √p1 ^ 2 + √p2 ^ 2) = _
  rw [e0, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le,
    show ‖T - v1‖ + ‖T - v2‖ - ‖T - v0‖ + p1 + p2 = S by rw [hp1, hp2, hSd]; ring,
    Real.sqrt_mul (mul_pos h1 h2).le, Real.sqrt_mul h1.le]
  have a1 : √p1 ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  have a2 : √p2 ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  have a3 : √S ≠ 0 := (Real.sqrt_pos.2 hS).ne'
  field_simp

lemma Ls_cd {T : ℂ} (h0 : T ≠ v0) (hv1 : T ≠ v1) (hv2 : T ≠ v2)
    (h1 : 0 < ‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖)
    (h2 : 0 < ‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖) : ContDiffAt ℝ ∞ Ls T := by
  have n0 : ContDiffAt ℝ ∞ (fun T : ℂ => ‖T - v0‖) T :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h0)
  have n1 : ContDiffAt ℝ ∞ (fun T : ℂ => ‖T - v1‖) T :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hv1)
  have n2 : ContDiffAt ℝ ∞ (fun T : ℂ => ‖T - v2‖) T :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hv2)
  have nn : ContDiffAt ℝ ∞ (fun T : ℂ => ‖T‖ ^ 2) T := contDiffAt_id.norm_sq ℝ
  have hS : 0 < ‖T - v0‖ + ‖T - v1‖ + ‖T - v2‖ := by
    linarith [norm_nonneg (T - v0), norm_nonneg (T - v1), norm_nonneg (T - v2)]
  have hD := mul_pos (mul_pos h1 h2) hS
  have q1 := (n2.add n0).sub n1
  have q2 := (n0.add n1).sub n2
  have q3 := (n0.add n1).add n2
  exact ((contDiffAt_const.mul (contDiffAt_const.sub nn)).div (((q1.mul q2).mul q3).sqrt hD.ne')
    (Real.sqrt_pos.2 hD).ne').prodMk ((q1.sqrt h1.ne').prodMk (q2.sqrt h2.ne'))

/-- side data as a smooth function of `T` near an admissible `σ₀` with `l1, l2 > 0` -/
lemma sides_of_T {s a b : ℝ} (h : Sg (s, a, b)) (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b) :
    TT (s, a, b) ^ 3 ≠ 1 ∧ ∃ S : ℂ → ℝ × ℝ × ℝ, ContDiffAt ℝ ∞ S (TT (s, a, b)) ∧
      S (TT (s, a, b)) = (s, a, b) ∧ ∀ᶠ T in 𝓝 (TT (s, a, b)), Sg (S T) ∧ TT (S T) = T := by
  obtain ⟨c, hc, c0, c1, c2⟩ := Bij.TT_sides h hs
  have hn := Bij.TT_norm_le h hs
  set T0 := TT (s, a, b) with hT0
  have a2 : 0 < a ^ 2 := by positivity
  have b2 : 0 < b ^ 2 := by positivity
  have s2 : 0 ≤ s ^ 2 := sq_nonneg s
  have n0 : 0 < ‖T0 - v0‖ := by rw [c0]; exact mul_pos hc (by linarith)
  have n1 : 0 < ‖T0 - v1‖ := by rw [c1]; exact mul_pos hc (by linarith)
  have n2 : 0 < ‖T0 - v2‖ := by rw [c2]; exact mul_pos hc (by linarith)
  have m0 := sub_ne_zero.1 (norm_pos_iff.1 n0)
  have m1 := sub_ne_zero.1 (norm_pos_iff.1 n1)
  have m2 := sub_ne_zero.1 (norm_pos_iff.1 n2)
  have h1 : 0 < ‖T0 - v2‖ + ‖T0 - v0‖ - ‖T0 - v1‖ := by
    rw [c0, c1, c2]; nlinarith [mul_pos hc a2]
  have h2 : 0 < ‖T0 - v0‖ + ‖T0 - v1‖ - ‖T0 - v2‖ := by
    rw [c0, c1, c2]; nlinarith [mul_pos hc b2]
  refine ⟨fun h3 => ?_, ?_⟩
  · have := cube_factor T0
    rw [h3, sub_self] at this
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 m0) (sub_ne_zero.2 m1)) (sub_ne_zero.2 m2) this
  have hL := Ls_cd m0 m1 m2 h1 h2
  obtain ⟨lam, hl, hev⟩ := lam_smooth hL (Real.sqrt_pos.2 h2)
  have k0 : ContinuousAt (fun T : ℂ => ‖T - v0‖) T0 := by fun_prop
  have k1 : ContinuousAt (fun T : ℂ => ‖T - v1‖) T0 := by fun_prop
  have k2 : ContinuousAt (fun T : ℂ => ‖T - v2‖) T0 := by fun_prop
  have e1 : ∀ᶠ T in 𝓝 T0, 0 < ‖T - v2‖ + ‖T - v0‖ - ‖T - v1‖ :=
    ((k2.add k0).sub k1).eventually (lt_mem_nhds h1)
  have e2 : ∀ᶠ T in 𝓝 T0, 0 < ‖T - v0‖ + ‖T - v1‖ - ‖T - v2‖ :=
    ((k0.add k1).sub k2).eventually (lt_mem_nhds h2)
  have hall : ∀ᶠ T in 𝓝 T0, Sg (lam T • Ls T) ∧ TT (lam T • Ls T) = T := by
    filter_upwards [hev, e1, e2] with T f1 f2 f3
    exact ⟨f1.2.2 (Real.sqrt_nonneg _), Ls_TT f2 f3 f1.1⟩
  refine ⟨fun T => lam T • Ls T, hl.smul hL, ?_, hall⟩
  obtain ⟨g1, g2⟩ := hall.self_of_nhds
  have hl0 := hev.self_of_nhds.1
  have hpos : 0 ≤ (lam T0 • Ls T0).1 := by
    refine mul_nonneg hl0.le (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ?_) (Real.sqrt_nonneg _))
    nlinarith [norm_nonneg T0]
  obtain ⟨r1, r2, r3⟩ := Bij.TT_unique (s := (lam T0 • Ls T0).1) (a := (lam T0 • Ls T0).2.1)
    (b := (lam T0 • Ls T0).2.2) g1 h hpos hs g2
  exact Prod.ext r1 (Prod.ext r2 r3)

lemma Th_cdI : ContDiff ℝ ∞ Th := by
  unfold Th
  exact ((contDiff_fst.pow 2).mul contDiff_snd).prodMk
    ((contDiff_fst.pow 3).mul (contDiff_const.add (contDiff_snd.pow 3)))

/-- smooth angle of a unit complex number near `e(x₀)` -/
noncomputable def angl (x0 : ℝ) (u : ℂ) : ℝ := x0 + (Complex.log (u * (ee x0)⁻¹)).im / (2 * π)

lemma ee_angl (x0 : ℝ) {u : ℂ} (hu : ‖u‖ = 1) : ee (angl x0 u) = u := by
  have hn : ‖u * (ee x0)⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hu, ee_norm]; norm_num
  have hz : u * (ee x0)⁻¹ ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have h1 : ee ((Complex.log (u * (ee x0)⁻¹)).im / (2 * π)) = u * (ee x0)⁻¹ := by
    have h2 : ((Complex.log (u * (ee x0)⁻¹)).im : ℂ) * Complex.I = Complex.log (u * (ee x0)⁻¹) := by
      apply Complex.ext
      · rw [Complex.log_re, hn, Real.log_one]; simp
      · simp
    conv_rhs => rw [← Complex.exp_log hz, ← h2]
    rw [ee]; congr 1
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast; field_simp
  rw [angl, ee_add, h1]; field_simp [ee_ne x0]

lemma angl_self (x0 : ℝ) : angl x0 (ee x0) = x0 := by
  rw [angl, mul_inv_cancel₀ (ee_ne x0)]; simp

lemma angl_cd (x0 : ℝ) : ContDiffAt ℝ ∞ (angl x0) (ee x0) := by
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => u * (ee x0)⁻¹) (ee x0) := contDiffAt_id.mul contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ Complex.log (ee x0 * (ee x0)⁻¹) := by
    rw [mul_inv_cancel₀ (ee_ne x0)]
    exact (Complex.contDiffAt_log (by simp)).restrict_scalars ℝ
  exact contDiffAt_const.add
    ((Complex.imCLM.contDiff.contDiffAt.comp _ (ContDiffAt.comp (ee x0) h2 h1)).div_const _)

lemma SmB_ac {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) {σ : ℝ × ℝ × ℝ} (h : Sg σ) (hs : 0 ≤ σ.1)
    (ha : 0 < σ.2.1) (hb : 0 < σ.2.2) :
    SmB (ac f t x σ) ∧ 0 ≤ (ac f t x σ).1 ∧ (σ.1 = 0 → (ac f t x σ).1 = 0) := by
  obtain ⟨g1, g2, g3, g4⟩ := ac_gaps hf t x h
  have hS := ac_Sg hf t x h
  have pa : 0 < (ac f t x σ).2.1 := pos_of_dl (by rw [g3]; exact mul_pos (dl_pos ha) (mang_pos hf _ _ _))
  have pb : 0 < (ac f t x σ).2.2 := pos_of_dl (by rw [g4]; exact mul_pos (dl_pos hb) (mang_pos hf _ _ _))
  rcases hs.eq_or_lt with h0 | h0
  · have z1 : dl (ac f t x σ).1 = 0 := by rw [g1, ← h0, dl_nonpos le_rfl, zero_mul]
    have z2 : dl (-(ac f t x σ).1) = 0 := by rw [g2, ← h0, neg_zero, dl_nonpos le_rfl, zero_mul]
    have z : (ac f t x σ).1 = 0 := le_antisymm (dl_zero z1) (by linarith [dl_zero z2])
    exact ⟨BB_band hS z, z.ge, fun _ => z⟩
  · have ps : 0 < (ac f t x σ).1 := pos_of_dl (by rw [g1]; exact mul_pos (dl_pos h0) (mang_pos hf _ _ _))
    exact ⟨BB_interior ps pa pb, ps.le, fun h => absurd h h0.ne'⟩

theorem caseI {f : ℝ × ℝ → ℂ} {Γ : ℝ × (ℂ × ℂ) → ℂ × ℂ} (hf : Good f) (hΓ : Desc f Γ) (t0 x0 : ℝ)
    {σ₀ : ℝ × ℝ × ℝ} (h : Sg σ₀) (hs : 0 ≤ σ₀.1) (ha : 0 < σ₀.2.1) (hb : 0 < σ₀.2.2) {c0 : ℝ}
    (hc : 0 < c0) : ContDiffAt ℝ ∞ Γ (t0, ws c0 (HZ (ee x0) σ₀)) := by
  obtain ⟨hT3, S, hS, hS0, hSe⟩ := sides_of_T (s := σ₀.1) (a := σ₀.2.1) (b := σ₀.2.2) h hs ha hb
  change ContDiffAt ℝ ∞ S (TT σ₀) at hS
  change S (TT σ₀) = σ₀ at hS0
  change ∀ᶠ T in 𝓝 (TT σ₀), Sg (S T) ∧ TT (S T) = T at hSe
  change TT σ₀ ^ 3 ≠ 1 at hT3
  have hBn : ‖BB σ₀‖ = 1 := BB_norm' h (Or.inl hs)
  have hB0 : BB σ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hBn]; exact one_ne_zero)
  set A0 : ℂ := c0 * (ee x0 * BB σ₀) with hA0
  have hc' : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hA0n : A0 ≠ 0 := mul_ne_zero hc' (mul_ne_zero (ee_ne x0) hB0)
  have hp0 : ws c0 (HZ (ee x0) σ₀) = Th (A0, TT σ₀) := Bij.ws_Th _ _ _
  rw [hp0]
  set p0 := Th (A0, TT σ₀) with hp0d
  -- local inverse of `Th`
  obtain ⟨L, hL⟩ := Th_hasStrictFDerivAt hA0n hT3
  have hThc : ContDiffAt ℂ ∞ Th (A0, TT σ₀) := by
    unfold Th
    exact (((contDiff_fst.pow 2).mul contDiff_snd).prodMk
      ((contDiff_fst.pow 3).mul (contDiff_const.add (contDiff_snd.pow 3)))).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set loc := hThc.localInverse hL.hasFDerivAt hn with hloc
  have hlc : ContDiffAt ℝ ∞ loc p0 := (hThc.to_localInverse hL.hasFDerivAt hn).restrict_scalars ℝ
  have hstr := hThc.hasStrictFDerivAt' hL.hasFDerivAt hn
  have hr : ∀ᶠ p in 𝓝 p0, Th (loc p) = p := hstr.eventually_right_inverse
  have hl0 : loc p0 = (A0, TT σ₀) := hstr.localInverse_apply_image
  -- smooth pieces
  have cA : ContDiffAt ℝ ∞ (fun p => (loc p).1) p0 := contDiffAt_fst.comp p0 hlc
  have cT : ContDiffAt ℝ ∞ (fun p => (loc p).2) p0 := contDiffAt_snd.comp p0 hlc
  have cS : ContDiffAt ℝ ∞ (fun p => S (loc p).2) p0 :=
    ContDiffAt.comp (g := S) p0 (by rw [hl0]; exact hS) cT
  have vS : S (loc p0).2 = σ₀ := by rw [hl0]; exact hS0
  obtain ⟨B, hB, hBe⟩ : SmB σ₀ := by
    rcases hs.eq_or_lt with h0 | h0
    · exact BB_band h h0.symm
    · exact BB_interior h0 ha hb
  have vB : B σ₀ = BB σ₀ := (hBe.self_of_nhds h).symm
  set U : ℂ × ℂ → ℂ := fun p => phs (loc p).1 * (B (S (loc p).2))⁻¹ with hU
  have cU : ContDiffAt ℝ ∞ U p0 :=
    (phs_cd cA (by rw [hl0]; exact hA0n)).mul
      ((ContDiffAt.comp (g := B) p0 (by rw [vS]; exact hB) cS).inv
        (by change B (S (loc p0).2) ≠ 0; rw [vS, vB]; exact hB0))
  have vU : U p0 = ee x0 := by
    change phs (loc p0).1 * (B (S (loc p0).2))⁻¹ = ee x0
    rw [vS, vB, hl0]
    change phs A0 * _ = _
    rw [hA0, phs_pos_mul hc, phs, norm_mul, ee_norm, hBn, one_mul, Complex.ofReal_one, div_one,
      mul_inv_cancel_right₀ hB0]
  set X : ℂ × ℂ → ℝ := fun p => angl x0 (U p) with hX
  have cX : ContDiffAt ℝ ∞ X p0 := ContDiffAt.comp (g := angl x0) p0 (by rw [vU]; exact angl_cd x0) cU
  have vX : X p0 = x0 := by simp only [hX, vU]; exact angl_self x0
  -- the moved data
  obtain ⟨hB', hs', hz'⟩ := SmB_ac hf t0 x0 h hs ha hb
  obtain ⟨B', cB', eB'⟩ := hB'
  have hSac := ac_Sg hf t0 x0 h
  set N : ℝ × (ℂ × ℂ) → ℝ × ℝ × ℝ := fun q => ac f q.1 (X q.2) (S (loc q.2).2) with hN
  have cN : ContDiffAt ℝ ∞ N (t0, p0) := by
    have a1 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (q.1, X q.2, S (loc q.2).2)) (t0, p0) :=
      contDiffAt_fst.prodMk ((ContDiffAt.comp (g := X) (t0, p0) cX contDiffAt_snd).prodMk
        (ContDiffAt.comp (g := fun p => S (loc p).2) (t0, p0) cS contDiffAt_snd))
    refine ContDiffAt.comp (g := fun q : ℝ × ℝ × (ℝ × ℝ × ℝ) => ac f q.1 q.2.1 q.2.2) (t0, p0) ?_ a1
    simp only [vX, vS]
    exact ac_contDiffAt hf t0 x0 h
  have vN : N (t0, p0) = ac f t0 x0 σ₀ := by simp only [hN, vX, vS]
  have hSp := Sg_ne hSac
  have cTT' : ContDiffAt ℝ ∞ TT (ac f t0 x0 σ₀) := TT_cd hSp (NR_pos hSp hs' hSac.1 hSac.2.1).ne'
  have cTN : ContDiffAt ℝ ∞ (fun q => TT (N q)) (t0, p0) :=
    ContDiffAt.comp (g := TT) (t0, p0) (by rw [vN]; exact cTT') cN
  have cf : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => f (q.1, X q.2)) (t0, p0) :=
    hf.1.contDiffAt.comp (t0, p0)
      (contDiffAt_fst.prodMk (ContDiffAt.comp (g := X) (t0, p0) cX contDiffAt_snd))
  set K : ℝ × (ℂ × ℂ) → ℂ × ℂ := fun q => Th (f (q.1, X q.2) * B' (N q), TT (N q)) with hK
  have cK : ContDiffAt ℝ ∞ K (t0, p0) :=
    Th_cdI.contDiffAt.comp (t0, p0)
      ((cf.mul (ContDiffAt.comp (g := B') (t0, p0) (by rw [vN]; exact cB') cN)).prodMk cTN)
  have vB' : B' (ac f t0 x0 σ₀) = BB (ac f t0 x0 σ₀) := (eB'.self_of_nhds hSac).symm
  have K0 : K (t0, p0) ≠ 0 := by
    obtain ⟨x1, hx1⟩ := exists_ee (hf.2.1 (t0, x0))
    have : K (t0, p0) = HZ (ee x1) (ac f t0 x0 σ₀) := by
      simp only [hK, vN, vX, vB', HZ, hx1]
    rw [this]; exact Bij.HZ_ne hSac (Or.inl hs')
  refine (ContDiffAt.comp (g := NN) (t0, p0) (NN_contDiffAt K0) cK).congr_of_eventuallyEq ?_
  -- the descent identity near the base point
  have w1 : Tendsto (fun q : ℝ × (ℂ × ℂ) => q.2) (𝓝 (t0, p0)) (𝓝 p0) := continuous_snd.tendsto _
  have w2 : Tendsto (fun p => (loc p).2) (𝓝 p0) (𝓝 (TT σ₀)) := by
    have := cT.continuousAt.tendsto; rwa [hl0] at this
  have w3 : Tendsto (fun p => S (loc p).2) (𝓝 p0) (𝓝 σ₀) := by
    have := cS.continuousAt.tendsto; rwa [vS] at this
  have w4 : Tendsto N (𝓝 (t0, p0)) (𝓝 (ac f t0 x0 σ₀)) := by
    have := cN.continuousAt.tendsto; rwa [vN] at this
  have nd : ∀ᶠ q : ℝ × (ℂ × ℂ) in 𝓝 (t0, p0), 0 ≤ (S (loc q.2).2).1 ∨
      (TT (S (loc q.2).2) ≠ 0 ∧ TT (N q) ≠ 0) := by
    rcases hs.eq_or_lt with h0 | h0
    · have z := hz' h0.symm
      have y1 : TT σ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [(M_angle h h0.symm).1]; exact one_ne_zero)
      have y2 : TT (ac f t0 x0 σ₀) ≠ 0 :=
        norm_ne_zero_iff.1 (by rw [(M_angle hSac z).1]; exact one_ne_zero)
      have hp := Sg_ne h
      have y3 := (TT_cd hp (NR_pos hp hs ha.le hb.le).ne').continuousAt.eventually_ne y1
      filter_upwards [w1.eventually (w3.eventually y3), w4.eventually (cTT'.continuousAt.eventually_ne y2)]
        with q g1 g2 using Or.inr ⟨g1, g2⟩
    · have y3 : ∀ᶠ σ : ℝ × ℝ × ℝ in 𝓝 σ₀, 0 < σ.1 :=
        continuous_fst.continuousAt.eventually (lt_mem_nhds h0)
      filter_upwards [w1.eventually (w3.eventually y3)] with q g1 using Or.inl g1.le
  have eA : ∀ᶠ p in 𝓝 p0, (loc p).1 ≠ 0 := cA.continuousAt.eventually_ne (by rw [hl0]; exact hA0n)
  filter_upwards [nd, w1.eventually hr, w1.eventually (w2.eventually hSe), w1.eventually (w3.eventually hBe),
    w4.eventually eB', w1.eventually eA] with q g1 g2 g3 g4 g5 g6
  obtain ⟨g3a, g3b⟩ := g3
  have hBB : BB (S (loc q.2).2) = B (S (loc q.2).2) := g4 g3a
  have hBn' : ‖BB (S (loc q.2).2)‖ = 1 := BB_norm' g3a (g1.imp_right And.left)
  have hBne : BB (S (loc q.2).2) ≠ 0 := norm_ne_zero_iff.1 (by rw [hBn']; exact one_ne_zero)
  have hUn : ‖U q.2‖ = 1 := by
    simp only [hU]; rw [← hBB, norm_mul, norm_inv, hBn', phs_norm g6]; norm_num
  have hXe : ee (X q.2) = U q.2 := ee_angl x0 hUn
  have hq : q.2 = ws ‖(loc q.2).1‖ (HZ (ee (X q.2)) (S (loc q.2).2)) := by
    conv_lhs => rw [← g2]
    rw [HZ, Bij.ws_Th, g3b, hXe]
    congr 2
    simp only [hU]
    rw [← hBB, inv_mul_cancel_right₀ hBne, phs_mul_normI _ g6]
  have hfin := hΓ q.1 (X q.2) (S (loc q.2).2) ‖(loc q.2).1‖ g3a (norm_pos_iff.2 g6) g1
  rw [← hq] at hfin
  have hg5 := g5 (ac_Sg hf q.1 (X q.2) g3a)
  change Γ (q.1, q.2) = NN (K q)
  rw [hfin]
  simp only [hK, HZ]
  rw [← hg5]

end M497847
end Part19

section Part20
/-! Part 20: the bijection `Tri ≃ S³` and the assembly. -/
namespace M497847
open Real Set Filter Topology
open scoped ContDiff
open OMA.S_mo_497847

lemma ac_nonneg {f : ℝ × ℝ → ℂ} (hf : Good f) (t x : ℝ) {σ : ℝ × ℝ × ℝ} (h : Sg σ) (hs : 0 ≤ σ.1) :
    0 ≤ (ac f t x σ).1 := by
  have h2 := (ac_gaps hf t x h).2.1
  rw [dl_nonpos (by linarith : -σ.1 ≤ 0), zero_mul] at h2
  linarith [dl_zero h2]

/-- equal normal forms mean proportional points -/
lemma ws_of_NN {p q : ℂ × ℂ} (h : NN p = NN q) : ∃ c : ℝ, 0 < c ∧ q = ws c p := by
  obtain ⟨a, ha, e1⟩ := NN_eq_ws p
  obtain ⟨b, hb, e2⟩ := NN_eq_ws q
  refine ⟨b⁻¹ * a, by positivity, ?_⟩
  rw [← ws_ws, ← e1, h, e2, ws_ws, inv_mul_cancel₀ hb.ne', ws_one]

/-- **the model**: a bijection of `Tri` with `S³` given by `NN ∘ HZ` in side data -/
theorem exists_model : ∃ h : Tri ≃ Sphere 3, ∀ (S : Tri) (x : ℝ) (σ : ℝ × ℝ × ℝ), Sg σ →
    (0 ≤ σ.1 ∨ TT σ ≠ 0) → tr x σ = S.1 →
    ((h S : Sphere 3) : EuclideanSpace ℝ (Fin (3 + 1))) = emb (NN (HZ (ee x) σ)) := by
  choose X Y hY1 hY2 hY3 using Bij.tr_surj
  let g : Tri → Sphere 3 := fun S => ⟨emb (NN (HZ (ee (X S)) (Y S))),
    emb_mem (NN_norm (Bij.HZ_ne (hY1 S) (Or.inl (hY2 S))))⟩
  have hg : ∀ (S : Tri) (x : ℝ) (σ : ℝ × ℝ × ℝ), Sg σ → (0 ≤ σ.1 ∨ TT σ ≠ 0) → tr x σ = S.1 →
      ((g S : Sphere 3) : EuclideanSpace ℝ (Fin (3 + 1))) = emb (NN (HZ (ee x) σ)) := by
    intro S x σ h1 h2 h3
    obtain ⟨c, hc, e⟩ := (Bij.tr_iff_HZ h1 (hY1 S) h2 (Or.inl (hY2 S))).1 (h3.trans (hY3 S).symm)
    change emb (NN (HZ (ee (X S)) (Y S))) = _
    rw [e, NN_ws hc (Bij.HZ_ne h1 h2)]
  have hinj : Function.Injective g := by
    intro S S' e
    have e1 : emb (NN (HZ (ee (X S)) (Y S))) = emb (NN (HZ (ee (X S')) (Y S'))) :=
      congrArg Subtype.val e
    have e2 := congrArg embi e1
    rw [embi_emb, embi_emb] at e2
    have := (Bij.tr_iff_HZ (hY1 S) (hY1 S') (Or.inl (hY2 S)) (Or.inl (hY2 S'))).2 (ws_of_NN e2)
    exact Subtype.ext (by rw [← hY3 S, ← hY3 S', this])
  have hsurj : Function.Surjective g := by
    intro y
    have hy1 : ‖(y : EuclideanSpace ℝ (Fin (3 + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have hn : ‖(embi y).1‖ ^ 2 + ‖(embi y).2‖ ^ 2 = 1 := by rw [embi_norm, hy1]; norm_num
    have hy0 : (y : EuclideanSpace ℝ (Fin (3 + 1))) ≠ 0 := norm_ne_zero_iff.1 (by rw [hy1]; exact one_ne_zero)
    obtain ⟨c, x, σ, hc, h1, h2, e⟩ := Bij.HZ_surj (embi_ne hy0)
    refine ⟨⟨tr x σ, Bij.tr_mem x σ h1⟩, Subtype.ext ?_⟩
    rw [hg _ x σ h1 (Or.inl h2) rfl, ← NN_ws hc (Bij.HZ_ne h1 (Or.inl h2)), ← e, NN_self hn, emb_embi]
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, hg⟩

/-- the induced motion on `ℂ²` minus the origin -/
theorem exists_Desc {F : ℝ → Equiv.Perm (Sphere 1)} {f : ℝ × ℝ → ℂ} (hf : Good f)
    (hFf : ∀ t x, f (t, x) = toC (F t (pt x))) : ∃ Γ, Desc f Γ := by
  classical
  choose C X Y hC hY1 hY2 hY3 using fun p : {p : ℂ × ℂ // p ≠ 0} => Bij.HZ_surj p.2
  refine ⟨fun q => if h : q.2 ≠ 0 then
    NN (HZ (f (q.1, X ⟨q.2, h⟩)) (ac f q.1 (X ⟨q.2, h⟩) (Y ⟨q.2, h⟩))) else 0, ?_⟩
  intro t x σ c h1 hc hnd
  have hg1 : 0 ≤ σ.1 ∨ TT σ ≠ 0 := hnd.imp_right And.left
  have hp : ws c (HZ (ee x) σ) ≠ 0 := ws_ne hc (Bij.HZ_ne h1 hg1)
  simp only [dif_pos hp]
  set P : {p : ℂ × ℂ // p ≠ 0} := ⟨ws c (HZ (ee x) σ), hp⟩ with hP
  have e : ws c (HZ (ee x) σ) = ws (C P) (HZ (ee (X P)) (Y P)) := hY3 P
  have htr : tr x σ = tr (X P) (Y P) := by
    refine (Bij.tr_iff_HZ h1 (hY1 P) hg1 (Or.inl (hY2 P))).2 ⟨(C P)⁻¹ * c, mul_pos (inv_pos.2 (hC P)) hc, ?_⟩
    rw [← ws_ws, e, ws_ws, inv_mul_cancel₀ (hC P).ne', ws_one]
  obtain ⟨x1, hx1⟩ := exists_ee (hf.2.1 (t, x))
  obtain ⟨x2, hx2⟩ := exists_ee (hf.2.1 (t, X P))
  have h3 : tr x1 (ac f t x σ) = tr x2 (ac f t (X P) (Y P)) := by
    rw [← ac_tr hf hFf t x x1 h1 hx1, ← ac_tr hf hFf t (X P) x2 (hY1 P) hx2, htr]
  have g1 : 0 ≤ (ac f t x σ).1 ∨ TT (ac f t x σ) ≠ 0 := by
    rcases hnd with h | h
    · exact Or.inl (ac_nonneg hf t x h1 h)
    · exact Or.inr h.2
  obtain ⟨d, hd, e'⟩ := (Bij.tr_iff_HZ (ac_Sg hf t x h1) (ac_Sg hf t (X P) (hY1 P)) g1
    (Or.inl (ac_nonneg hf t (X P) (hY1 P) (hY2 P)))).1 h3
  rw [← hx1, ← hx2, e', NN_ws hd (Bij.HZ_ne (ac_Sg hf t x h1) g1)]

lemma dl_eq_one {s : ℝ} (h : dl s = 1) : s = 1 := by
  have hs : 0 < s := pos_of_dl (by rw [h]; exact one_pos)
  exact dl_strictMonoOn.injOn (mem_Ici.2 hs.le) (mem_Ici.2 zero_le_one) (h.trans dl_one.symm)

/-- every point has side data either with two positive last sides or at the knot -/
lemma cover {p : ℂ × ℂ} (hp : p ≠ 0) : ∃ (c x : ℝ) (σ : ℝ × ℝ × ℝ), 0 < c ∧ Sg σ ∧
    p = ws c (HZ (ee x) σ) ∧ ((0 ≤ σ.1 ∧ 0 < σ.2.1 ∧ 0 < σ.2.2) ∨ σ = (0, 0, 1)) := by
  obtain ⟨c, x, ⟨s, a, b⟩, hc, h, hs, e⟩ := Bij.HZ_surj hp
  have ha : 0 ≤ a := h.1
  have hb : 0 ≤ b := h.2.1
  have hs : 0 ≤ s := hs
  have h1 := Bij.Sg_rot h hs
  have h2 := Bij.Sg_rot h1 ha
  have e1 := e
  rw [← Bij.HZ_rot h hs] at e1
  have e2 := e1
  rw [← Bij.HZ_rot h1 ha] at e2
  have hsum := Bij.Sg_sum h hs
  have z := dl_nonpos (le_refl (0 : ℝ))
  rcases hs.eq_or_lt with s0 | s0 <;> rcases ha.eq_or_lt with a0 | a0 <;>
    rcases hb.eq_or_lt with b0 | b0
  · rw [← s0, ← a0, ← b0, z] at hsum; norm_num at hsum
  · refine ⟨c, x, (s, a, b), hc, h, e, Or.inr ?_⟩
    rw [← s0, ← a0, z] at hsum
    rw [← s0, ← a0, dl_eq_one (by linarith : dl b = 1)]
  · refine ⟨c, _, _, hc, h2, e2, Or.inr ?_⟩
    rw [← s0, ← b0, z] at hsum
    rw [← s0, ← b0, dl_eq_one (by linarith : dl a = 1)]
  · exact ⟨c, x, (s, a, b), hc, h, e, Or.inl ⟨hs, a0, b0⟩⟩
  · refine ⟨c, _, _, hc, h1, e1, Or.inr ?_⟩
    rw [← a0, ← b0, z] at hsum
    rw [← a0, ← b0, dl_eq_one (by linarith : dl s = 1)]
  · exact ⟨c, _, _, hc, h1, e1, Or.inl ⟨ha, b0, s0⟩⟩
  · exact ⟨c, _, _, hc, h2, e2, Or.inl ⟨hb, s0, a0⟩⟩
  · exact ⟨c, x, (s, a, b), hc, h, e, Or.inl ⟨hs, a0, b0⟩⟩

/-- the assembly, given the local analysis at the knot -/
theorem main_of_caseII
    (hII : ∀ {f : ℝ × ℝ → ℂ} {Γ : ℝ × (ℂ × ℂ) → ℂ × ℂ}, Good f → Desc f Γ → ∀ (t0 x0 : ℝ) {c0 : ℝ},
      0 < c0 → ContDiffAt ℝ ∞ Γ (t0, ws c0 (HZ (ee x0) (0, 0, 1)))) :
    ∃ n m : ℕ, 0 < n ∧ n < m ∧
      ∃ φ : Equiv.Perm (Sphere n) → Equiv.Perm (Sphere m),
        (∀ f, InDiffZero f → InDiffZero (φ f)) ∧
        (∀ f g, InDiffZero f → InDiffZero g → φ (f * g) = φ f * φ g) ∧
        ∃ f, InDiffZero f ∧ φ f ≠ 1 := by
  obtain ⟨h, hh⟩ := exists_model
  have hs : ∀ F : ℝ → Equiv.Perm (Sphere 1), IsSmoothIsotopy F → F 0 = 1 →
      ∃ Φ : ℝ × EuclideanSpace ℝ (Fin (3 + 1)) → EuclideanSpace ℝ (Fin (3 + 1)),
        ContDiffOn ℝ ∞ Φ {p | p.2 ≠ 0} ∧ ∀ (t : ℝ) (x : Sphere 3),
          Φ (t, (x : EuclideanSpace ℝ (Fin (3 + 1)))) = (h (act (F t) (h.symm x)) : Sphere 3) := by
    intro F hF hF0
    obtain ⟨f, hf, hFf⟩ := good_of_isotopy hF hF0
    obtain ⟨Γ, hΓ⟩ := exists_Desc hf hFf
    have hsm : ∀ (t : ℝ) {p : ℂ × ℂ}, p ≠ 0 → ContDiffAt ℝ ∞ Γ (t, p) := by
      intro t p hp
      obtain ⟨c, x, σ, hc, h1, e, h2 | h2⟩ := cover hp
      · rw [e]; exact caseI hf hΓ t x h1 h2.1 h2.2.1 h2.2.2 hc
      · rw [e, h2]; exact hII hf hΓ t x hc
    refine ⟨fun q => emb (Γ (q.1, embi q.2)), ?_, ?_⟩
    · rintro ⟨t, y⟩ hy
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (3 + 1)) => (q.1, embi q.2)) (t, y) :=
        contDiffAt_fst.prodMk (embi_contDiff.contDiffAt.comp (t, y) contDiffAt_snd)
      exact (emb_contDiff.contDiffAt.comp (t, y)
        (ContDiffAt.comp (g := Γ) (t, y) (hsm t (embi_ne hy)) h1)).contDiffWithinAt
    · intro t y
      set S := h.symm y with hS
      obtain ⟨x, σ, h1, h2, h3⟩ := Bij.tr_surj S
      have hy : (y : EuclideanSpace ℝ (Fin (3 + 1))) = emb (NN (HZ (ee x) σ)) := by
        rw [← hh S x σ h1 (Or.inl h2) h3, hS, Equiv.apply_symm_apply]
      obtain ⟨c, hc, e⟩ := NN_eq_ws (HZ (ee x) σ)
      obtain ⟨x1, hx1⟩ := exists_ee (hf.2.1 (t, x))
      have h4 : tr x1 (ac f t x σ) = (act (F t) S).1 := by
        rw [← ac_tr hf hFf t x x1 h1 hx1, h3]; rfl
      rw [hh _ x1 _ (ac_Sg hf t x h1) (Or.inl (ac_nonneg hf t x h1 h2)) h4]
      change emb (Γ (t, embi (y : EuclideanSpace ℝ (Fin (3 + 1))))) = _
      rw [hy, embi_emb, e, hΓ t x σ c h1 hc (Or.inl h2), hx1]
  refine ⟨1, 3, one_pos, by norm_num, fun f => h.permCongr (act f), ?_, ?_, ?_⟩
  · rintro f ⟨F, hF, hF0, hF1⟩
    refine ⟨fun t => h.permCongr (act (F t)), ⟨?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨Φ, h1, h2⟩ := hs F hF hF0
      exact ⟨Φ, h1, fun t x => by rw [h2]; rfl⟩
    · obtain ⟨Φ, h1, h2⟩ := hs (fun t => (F t).symm) ⟨hF.2, by simpa using hF.1⟩ (by simp only [hF0]; rfl)
      refine ⟨Φ, h1, fun t x => ?_⟩
      rw [h2, act_symm]; rfl
    · ext1 x; simp [hF0, Equiv.permCongr_apply]
    · simp only [hF1]
  · intro f g _ _
    ext1 x
    simp [Equiv.permCongr_apply]
  · obtain ⟨f, hf, hf1⟩ := exists_nontrivial
    refine ⟨f, hf, fun h1 => act_ne hf1 ?_⟩
    apply h.permCongr.injective
    refine Eq.trans h1 ?_
    ext1 x; simp [Equiv.permCongr_apply]

end M497847
end Part20

theorem OMA.solution : type_of% @OMA.S_mo_497847.main := by
  refine M497847.main_of_caseII ?_
  intro f Γ hf hΓ t0 x0 c0 hc
  exact M497847.caseII M497847.Pol.polar_sides hf hΓ t0 x0 hc
