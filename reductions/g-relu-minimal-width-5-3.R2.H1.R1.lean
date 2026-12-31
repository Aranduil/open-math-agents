import OMAReductions.R_g_relu_minimal_width_5_3_R2
import Mathlib

-- Credit: @Qwert-ly
-- Statement adapted by @thatoneguy006. Reduction R2 by @Ironstarboy (#418869).

/-!
This reduction constructs the explicit Hopf-composite witness
`F(x) = ‖x‖ • normalize (A x)` where `A` is the double Hopf map on
`Vec 5`. We prove continuity, sup-norm preservation, and the radial
homotopy between the maps induced by `F` and `A` on the punctured
product space. Two topological hypotheses remain: essentiality of the
normalized Hopf composite on the unit sphere, and the radial
restriction transfer from sphere to punctured space.
-/

namespace OMA.R_g_relu_minimal_width_5_3_R2_H1_R1

open OMA.S_g_relu_minimal_width_5_3

def H1 : Prop :=
  let h : Vec 4 → Vec 3 := fun v =>
    let r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
    ![2 * (v 0 * v 2 + v 1 * v 3) / r,
      2 * (v 1 * v 2 - v 0 * v 3) / r,
      (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) / r]
  let A : Vec 5 → Vec 3 := fun x =>
    let u := h ![x 0, x 1, x 2, x 3]
    h ![u 0, u 1, u 2, x 4]
  ∀ c : Vec 3 × ℂ, c ≠ 0 →
    ¬ ∃ f g : C({p : Vec 5 × ℂ // ‖p‖ = 1}, {q : Vec 3 × ℂ // q ≠ 0}),
      (∀ x, (f x).val = (A x.val.1, x.val.2)) ∧
      (∀ x, (g x).val = c) ∧ f.Homotopic g

def H2 : Prop :=
  ∀ G : Vec 5 → Vec 3,
    (∀ c : Vec 3 × ℂ, c ≠ 0 →
      ¬ ∃ f g : C({p : Vec 5 × ℂ // ‖p‖ = 1}, {q : Vec 3 × ℂ // q ≠ 0}),
        (∀ x, (f x).val = (G x.val.1, x.val.2)) ∧
        (∀ x, (g x).val = c) ∧ f.Homotopic g) →
    (∀ c : Vec 3 × ℂ, c ≠ 0 →
      ¬ ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
        (∀ x, (f x).val = (G x.val.1, x.val.2)) ∧
        (∀ x, (g x).val = c) ∧ f.Homotopic g)

section Helpers

open Classical
open scoped unitInterval

private def v4 (a b c d : ℝ) : Vec 4 := ![a, b, c, d]
private def v3 (a b c : ℝ) : Vec 3 := ![a, b, c]

private lemma v4_0 (a b c d : ℝ) : v4 a b c d 0 = a := by simp [v4]
private lemma v4_1 (a b c d : ℝ) : v4 a b c d 1 = b := by simp [v4]
private lemma v4_2 (a b c d : ℝ) : v4 a b c d 2 = c := by simp [v4]
private lemma v4_3 (a b c d : ℝ) : v4 a b c d 3 = d := by simp [v4]
private lemma v3_0 (a b c : ℝ) : v3 a b c 0 = a := by simp [v3]
private lemma v3_1 (a b c : ℝ) : v3 a b c 1 = b := by simp [v3]
private lemma v3_2 (a b c : ℝ) : v3 a b c 2 = c := by simp [v3]

private noncomputable def sq4 (v : Vec 4) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

private noncomputable def sq3 (v : Vec 3) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private noncomputable def sq5 (v : Vec 5) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2

private lemma sq4_nonneg (v : Vec 4) : 0 ≤ sq4 v := by
  unfold sq4; positivity

private noncomputable def hopf (v : Vec 4) : Vec 3 :=
  let r : ℝ := Real.sqrt (sq4 v)
  v3 (2 * (v 0 * v 2 + v 1 * v 3) / r)
     (2 * (v 1 * v 2 - v 0 * v 3) / r)
     ((v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) / r)

private noncomputable def A (x : Vec 5) : Vec 3 :=
  let u := hopf (v4 (x 0) (x 1) (x 2) (x 3))
  hopf (v4 (u 0) (u 1) (u 2) (x 4))

private noncomputable def F (x : Vec 5) : Vec 3 :=
  ‖x‖ • NormedSpace.normalize (A x)

private lemma hopf_zero : hopf 0 = 0 := by
  funext i
  fin_cases i <;> simp [hopf, sq4, v3]

private lemma hopf_normSq (v : Vec 4) : sq3 (hopf v) = sq4 v := by
  unfold hopf sq3 sq4
  simp only [v3_0, v3_1, v3_2]
  set r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)
  have hrnn : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by positivity
  have hsq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    rw [Real.sq_sqrt hrnn]
  by_cases h0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0
  · have h0' : r = 0 := by rw [Real.sqrt_eq_zero hrnn, h0]
    have hv0 : v 0 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv1 : v 1 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have hv3 : v 3 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    simp [h0', hv0, hv1, hv2, hv3]
  · have hrne : r ≠ 0 := by
      intro hz
      apply h0
      rw [← hsq, hz]
      norm_num
    field_simp
    nlinarith [hsq]

private lemma hopf_norm_le (v : Vec 4) : ‖hopf v‖ ≤ 2 * ‖v‖ := by
  have hsq3 : sq3 (hopf v) = sq4 v := hopf_normSq v
  have hcoord : ∀ i : Fin 3, |hopf v i| ≤ 2 * ‖v‖ := by
    intro i
    have hi_le : (hopf v i) ^ 2 ≤ sq3 (hopf v) := by
      fin_cases i
      · change (hopf v 0) ^ 2 ≤ sq3 (hopf v)
        unfold sq3
        nlinarith [sq_nonneg (hopf v 1), sq_nonneg (hopf v 2)]
      · change (hopf v 1) ^ 2 ≤ sq3 (hopf v)
        unfold sq3
        nlinarith [sq_nonneg (hopf v 0), sq_nonneg (hopf v 2)]
      · change (hopf v 2) ^ 2 ≤ sq3 (hopf v)
        unfold sq3
        nlinarith [sq_nonneg (hopf v 0), sq_nonneg (hopf v 1)]
    have hv_le : sq4 v ≤ 4 * ‖v‖ ^ 2 := by
      have h0 : |v 0| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v (0 : Fin 4)
      have h1 : |v 1| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v (1 : Fin 4)
      have h2 : |v 2| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v (2 : Fin 4)
      have h3 : |v 3| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v (3 : Fin 4)
      have hs0 : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
        nlinarith [sq_abs (v 0), abs_nonneg (v 0), norm_nonneg v]
      have hs1 : v 1 ^ 2 ≤ ‖v‖ ^ 2 := by
        nlinarith [sq_abs (v 1), abs_nonneg (v 1), norm_nonneg v]
      have hs2 : v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
        nlinarith [sq_abs (v 2), abs_nonneg (v 2), norm_nonneg v]
      have hs3 : v 3 ^ 2 ≤ ‖v‖ ^ 2 := by
        nlinarith [sq_abs (v 3), abs_nonneg (v 3), norm_nonneg v]
      unfold sq4
      linarith
    have hsq : (hopf v i) ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      nlinarith [hi_le, hsq3, hv_le]
    exact abs_le_of_sq_le_sq hsq (by positivity)
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖v‖)]
  intro i
  simpa [Real.norm_eq_abs] using hcoord i

private lemma hopf_apply_0 (v : Vec 4) :
    hopf v 0 = 2 * (v 0 * v 2 + v 1 * v 3) / Real.sqrt (sq4 v) := by
  simp [hopf, v3]

private lemma hopf_apply_1 (v : Vec 4) :
    hopf v 1 = 2 * (v 1 * v 2 - v 0 * v 3) / Real.sqrt (sq4 v) := by
  simp [hopf, v3]

private lemma hopf_apply_2 (v : Vec 4) :
    hopf v 2 =
      (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) / Real.sqrt (sq4 v) := by
  simp [hopf, v3]

private lemma hopf_continuousAt_zero : ContinuousAt hopf 0 := by
  rw [ContinuousAt, hopf_zero]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => hopf_norm_le v) ?_
  have hcont : Continuous (fun v : Vec 4 => 2 * ‖v‖) :=
    continuous_const.mul continuous_norm
  have h := hcont.tendsto (0 : Vec 4)
  simpa using h

private lemma hopf_continuousAt_ne (v : Vec 4) (hv : v ≠ 0) :
    ContinuousAt hopf v := by
  have hsq4pos : 0 < sq4 v := by
    have hnn : 0 ≤ sq4 v := sq4_nonneg v
    have hne : sq4 v ≠ 0 := by
      intro h
      apply hv
      unfold sq4 at h
      have h0 : v 0 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      have h1 : v 1 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      have h2 : v 2 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      have h3 : v 3 = 0 := by
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hsqrtne : Real.sqrt (sq4 v) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hsq4pos)
  have hden : ContinuousAt (fun w : Vec 4 => Real.sqrt (sq4 w)) v :=
    (Real.continuous_sqrt.comp (by unfold sq4; fun_prop)).continuousAt
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · change ContinuousAt (fun w : Vec 4 => hopf w 0) v
    have h0 : (fun w : Vec 4 => hopf w 0) =
        fun w => 2 * (w 0 * w 2 + w 1 * w 3) / Real.sqrt (sq4 w) := by
      funext w
      exact hopf_apply_0 w
    rw [h0]
    exact ContinuousAt.div (by fun_prop) hden hsqrtne
  · change ContinuousAt (fun w : Vec 4 => hopf w 1) v
    have h1 : (fun w : Vec 4 => hopf w 1) =
        fun w => 2 * (w 1 * w 2 - w 0 * w 3) / Real.sqrt (sq4 w) := by
      funext w
      exact hopf_apply_1 w
    rw [h1]
    exact ContinuousAt.div (by fun_prop) hden hsqrtne
  · change ContinuousAt (fun w : Vec 4 => hopf w 2) v
    have h2 : (fun w : Vec 4 => hopf w 2) =
        fun w => (w 0 ^ 2 + w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2) /
          Real.sqrt (sq4 w) := by
      funext w
      exact hopf_apply_2 w
    rw [h2]
    exact ContinuousAt.div (by fun_prop) hden hsqrtne

private lemma hopf_continuous : Continuous hopf := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · rw [hv]
    exact hopf_continuousAt_zero
  · exact hopf_continuousAt_ne v hv

private lemma continuous_pack :
    Continuous (fun x : Vec 5 => v4 (x 0) (x 1) (x 2) (x 3)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · simpa [v4] using (continuous_apply (0 : Fin 5) : Continuous (fun x : Vec 5 => x 0))
  · simpa [v4] using (continuous_apply (1 : Fin 5) : Continuous (fun x : Vec 5 => x 1))
  · simpa [v4] using (continuous_apply (2 : Fin 5) : Continuous (fun x : Vec 5 => x 2))
  · simpa [v4] using (continuous_apply (3 : Fin 5) : Continuous (fun x : Vec 5 => x 3))

private lemma continuous_hopf4 :
    Continuous (fun x : Vec 5 => hopf (v4 (x 0) (x 1) (x 2) (x 3))) :=
  hopf_continuous.comp continuous_pack

private lemma continuous_A : Continuous A := by
  have hg : Continuous (fun x : Vec 5 =>
      v4 (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 0)
         (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 1)
         (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 2)
         (x 4)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x : Vec 5 =>
        hopf (v4 (x 0) (x 1) (x 2) (x 3)) 0)
      exact (continuous_apply (0 : Fin 3)).comp continuous_hopf4
    · change Continuous (fun x : Vec 5 =>
        hopf (v4 (x 0) (x 1) (x 2) (x 3)) 1)
      exact (continuous_apply (1 : Fin 3)).comp continuous_hopf4
    · change Continuous (fun x : Vec 5 =>
        hopf (v4 (x 0) (x 1) (x 2) (x 3)) 2)
      exact (continuous_apply (2 : Fin 3)).comp continuous_hopf4
    · change Continuous (fun x : Vec 5 => x 4)
      exact continuous_apply (4 : Fin 5)
  change Continuous (fun x : Vec 5 =>
    hopf (v4 (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 0)
              (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 1)
              (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 2)
              (x 4)))
  exact hopf_continuous.comp hg

private lemma sq4_v4 (a b c d : ℝ) :
    sq4 (v4 a b c d) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  simp [sq4, v4]

private lemma A_normSq (x : Vec 5) : sq3 (A x) = sq5 x := by
  change sq3 (hopf (v4 (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 0)
      (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 1)
      (hopf (v4 (x 0) (x 1) (x 2) (x 3)) 2) (x 4))) = sq5 x
  rw [hopf_normSq, sq4_v4]
  change sq3 (hopf (v4 (x 0) (x 1) (x 2) (x 3))) + x 4 ^ 2 = sq5 x
  rw [hopf_normSq, sq4_v4]
  unfold sq5
  ring

private lemma sq3_zero_iff (v : Vec 3) : sq3 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold sq3 at h
    have h0 : v 0 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    rw [h]
    simp [sq3]

private lemma sq4_zero_iff (v : Vec 4) : sq4 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold sq4 at h
    have h0 : v 0 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h1 : v 1 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    rw [h]
    simp [sq4]

private lemma sq5_zero_iff (v : Vec 5) : sq5 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    unfold sq5 at h
    have h0 : v 0 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 3), sq_nonneg (v 4)]
    have h1 : v 1 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 3), sq_nonneg (v 4)]
    have h2 : v 2 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 3), sq_nonneg (v 4)]
    have h3 : v 3 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 3), sq_nonneg (v 4)]
    have h4 : v 4 = 0 := by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 3), sq_nonneg (v 4)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro h
    rw [h]
    simp [sq5]

private lemma A_eq_zero_iff (x : Vec 5) : A x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : sq5 x = 0 := by
      rw [← A_normSq x, h]
      simp [sq3]
    exact (sq5_zero_iff x).mp hsq
  · intro h
    apply (sq3_zero_iff (A x)).mp
    rw [A_normSq x, h]
    simp [sq5]

private lemma F_norm (x : Vec 5) : ‖F x‖ = ‖x‖ := by
  unfold F
  by_cases hx : x = 0
  · rw [hx]
    have hA0 : A 0 = 0 := (A_eq_zero_iff 0).mpr rfl
    rw [hA0]
    simp
  · have hAx : A x ≠ 0 := fun h => hx ((A_eq_zero_iff x).mp h)
    rw [norm_smul, NormedSpace.norm_normalize hAx, mul_one,
      Real.norm_of_nonneg (norm_nonneg x)]

private lemma F_eq_zero_iff (x : Vec 5) : F x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hnorm : ‖x‖ = 0 := by
      rw [← F_norm x, h, norm_zero]
    exact norm_eq_zero.mp hnorm
  · intro h
    rw [h]
    have hA0 : A 0 = 0 := (A_eq_zero_iff 0).mpr rfl
    simp [F, hA0]

private lemma F_continuousAt_zero : ContinuousAt F 0 := by
  have hF0 : F 0 = 0 := (F_eq_zero_iff 0).mpr rfl
  rw [ContinuousAt, hF0, tendsto_zero_iff_norm_tendsto_zero]
  have hEq : (fun x : Vec 5 => ‖F x‖) = fun x => ‖x‖ := funext F_norm
  rw [hEq]
  have hcont : Continuous (fun x : Vec 5 => ‖x‖) := continuous_norm
  have h := hcont.tendsto (0 : Vec 5)
  simpa using h

private lemma F_continuousAt_ne (x : Vec 5) (hx : x ≠ 0) :
    ContinuousAt F x := by
  have hAx : A x ≠ 0 := fun h => hx ((A_eq_zero_iff x).mp h)
  have hnA : ‖A x‖ ≠ 0 := norm_ne_zero_iff.mpr hAx
  have hnormA : Continuous (fun y : Vec 5 => ‖A y‖) :=
    continuous_norm.comp continuous_A
  have hinv : ContinuousAt (fun y : Vec 5 => (‖A y‖)⁻¹) x :=
    hnormA.continuousAt.inv₀ hnA
  have h1 : ContinuousAt (fun y : Vec 5 => ‖y‖) x := continuous_norm.continuousAt
  have h2 : ContinuousAt (fun y : Vec 5 => (‖A y‖)⁻¹ • A y) x :=
    hinv.smul continuous_A.continuousAt
  have h3 : ContinuousAt (fun y : Vec 5 => ‖y‖ • ((‖A y‖)⁻¹ • A y)) x :=
    h1.smul h2
  change ContinuousAt (fun y : Vec 5 => ‖y‖ • ((‖A y‖)⁻¹ • A y)) x
  exact h3

private lemma F_continuous : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · rw [hx]
    exact F_continuousAt_zero
  · exact F_continuousAt_ne x hx

private lemma A_pair_ne_zero (p : Vec 5 × ℂ) (hp : p ≠ 0) :
    (A p.1, p.2) ≠ 0 := by
  intro h
  apply hp
  have h1 : A p.1 = 0 := congrArg Prod.fst h
  have h2 : p.2 = 0 := congrArg Prod.snd h
  exact Prod.ext ((A_eq_zero_iff p.1).mp h1) h2

private lemma F_pair_ne_zero (p : Vec 5 × ℂ) (hp : p ≠ 0) :
    (F p.1, p.2) ≠ 0 := by
  intro h
  apply hp
  have h1 : F p.1 = 0 := congrArg Prod.fst h
  have h2 : p.2 = 0 := congrArg Prod.snd h
  exact Prod.ext ((F_eq_zero_iff p.1).mp h1) h2

private noncomputable def mapA :
    C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}) :=
  ⟨fun p => ⟨(A p.val.1, p.val.2), A_pair_ne_zero p.val p.property⟩,
    Continuous.subtype_mk
      ((continuous_A.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))
      (fun p => A_pair_ne_zero p.val p.property)⟩

private noncomputable def mapF :
    C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}) :=
  ⟨fun p => ⟨(F p.val.1, p.val.2), F_pair_ne_zero p.val p.property⟩,
    Continuous.subtype_mk
      ((F_continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))
      (fun p => F_pair_ne_zero p.val p.property)⟩

private lemma segment_ne_zero (p : Vec 5 × ℂ) (hp : p ≠ 0) (t : unitInterval) :
    (((1 - (t : ℝ)) • F p.1 + (t : ℝ) • A p.1), p.2) ≠ 0 := by
  intro hzero
  have hz : p.2 = 0 := congrArg Prod.snd hzero
  have hcomb_zero : (1 - (t : ℝ)) • F p.1 + (t : ℝ) • A p.1 = 0 :=
    congrArg Prod.fst hzero
  have hx : p.1 ≠ 0 := by
    intro hx
    apply hp
    exact Prod.ext hx hz
  have hAx : A p.1 ≠ 0 := fun h => hx ((A_eq_zero_iff p.1).mp h)
  have hnA : 0 < ‖A p.1‖ := norm_pos_iff.mpr hAx
  have hnX : 0 < ‖p.1‖ := norm_pos_iff.mpr hx
  have hu : NormedSpace.normalize (A p.1) ≠ 0 := by
    intro hu
    exact hAx ((NormedSpace.normalize_eq_zero_iff (A p.1)).mp hu)
  have hEq : (1 - (t : ℝ)) • F p.1 + (t : ℝ) • A p.1 =
      ((1 - (t : ℝ)) * ‖p.1‖ + (t : ℝ) * ‖A p.1‖) •
        NormedSpace.normalize (A p.1) := by
    change (1 - (t : ℝ)) • (‖p.1‖ • NormedSpace.normalize (A p.1)) +
        (t : ℝ) • A p.1 =
      ((1 - (t : ℝ)) * ‖p.1‖ + (t : ℝ) * ‖A p.1‖) •
        NormedSpace.normalize (A p.1)
    have hAeq : (t : ℝ) • A p.1 =
        (t : ℝ) • (‖A p.1‖ • NormedSpace.normalize (A p.1)) := by
      rw [NormedSpace.norm_smul_normalize (A p.1)]
    rw [hAeq]
    rw [smul_smul, smul_smul, ← add_smul]
  have hcoef : 0 < (1 - (t : ℝ)) * ‖p.1‖ + (t : ℝ) * ‖A p.1‖ := by
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    rcases le_total (t : ℝ) (1 / 2) with hle | hgt
    · have hpos : 0 < (1 - (t : ℝ)) := by linarith
      have hpos1 : 0 < (1 - (t : ℝ)) * ‖p.1‖ := mul_pos hpos hnX
      have hnon2 : 0 ≤ (t : ℝ) * ‖A p.1‖ := mul_nonneg ht0 (le_of_lt hnA)
      linarith
    · have hpos : 0 < (t : ℝ) := by linarith
      have hpos2 : 0 < (t : ℝ) * ‖A p.1‖ := mul_pos hpos hnA
      have hnon1 : 0 ≤ (1 - (t : ℝ)) * ‖p.1‖ :=
        mul_nonneg (by linarith) (le_of_lt hnX)
      linarith
  rw [hEq] at hcomb_zero
  rcases smul_eq_zero.mp hcomb_zero with hc | hu0
  · exact hcoef.ne' hc
  · exact hu hu0

private lemma mapF_homotopic_mapA : mapF.Homotopic mapA := by
  refine ⟨{
    toFun := fun q =>
      ⟨(((1 - (q.1 : ℝ)) • F q.2.val.1 + (q.1 : ℝ) • A q.2.val.1), q.2.val.2),
        segment_ne_zero q.2.val q.2.property q.1⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · have hq1 : Continuous (fun q : unitInterval × {p : Vec 5 × ℂ // p ≠ 0} =>
        (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hqx : Continuous (fun q : unitInterval × {p : Vec 5 × ℂ // p ≠ 0} =>
        q.2.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hqz : Continuous (fun q : unitInterval × {p : Vec 5 × ℂ // p ≠ 0} =>
        q.2.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have hseg : Continuous (fun q : unitInterval × {p : Vec 5 × ℂ // p ≠ 0} =>
        (1 - (q.1 : ℝ)) • F q.2.val.1 + (q.1 : ℝ) • A q.2.val.1) :=
      ((continuous_const.sub hq1).smul (F_continuous.comp hqx)).add
        (hq1.smul (continuous_A.comp hqx))
    have hpair : Continuous (fun q : unitInterval × {p : Vec 5 × ℂ // p ≠ 0} =>
        (((1 - (q.1 : ℝ)) • F q.2.val.1 + (q.1 : ℝ) • A q.2.val.1),
          q.2.val.2)) :=
      hseg.prodMk hqz
    exact Continuous.subtype_mk hpair
      (fun q => segment_ne_zero q.2.val q.2.property q.1)
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp [mapF]
    · simp [mapF]
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp [mapA]
    · simp [mapA]

private lemma no_contraction_transfer
    (hAno : ∀ c : Vec 3 × ℂ, c ≠ 0 →
      ¬ ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
        (∀ x, (f x).val = (A x.val.1, x.val.2)) ∧
        (∀ x, (g x).val = c) ∧ f.Homotopic g) :
    ¬ ∃ c : Vec 3 × ℂ,
      ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
        (∀ x, (f x).val = (F x.val.1, x.val.2)) ∧
        (∀ x, (g x).val = c) ∧ f.Homotopic g := by
  rintro ⟨c, f, g, hf, hg, hfg⟩
  have hp0 : ((0 : Vec 5), (1 : ℂ)) ≠ 0 := by
    intro h
    have h2 : (1 : ℂ) = 0 := congrArg Prod.snd h
    exact one_ne_zero h2
  have hc : c ≠ 0 := by
    intro hc0
    have hgv : (g ⟨((0 : Vec 5), (1 : ℂ)), hp0⟩).val = c := hg _
    have hne : (g ⟨((0 : Vec 5), (1 : ℂ)), hp0⟩).val ≠ 0 :=
      (g ⟨((0 : Vec 5), (1 : ℂ)), hp0⟩).property
    exact hne (by rw [hgv, hc0])
  have hf_eq : f = mapF := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    simpa [mapF] using hf p
  have hmapF_g : mapF.Homotopic g := by
    rw [← hf_eq]
    exact hfg
  have hA_g : mapA.Homotopic g :=
    (mapF_homotopic_mapA.symm).trans hmapF_g
  exact hAno c hc ⟨mapA, g, (fun p => rfl), hg, hA_g⟩

end Helpers

theorem main : H1 → H2 → OMA.R_g_relu_minimal_width_5_3_R2.H1 := by
  intro h1 h2
  have hAno : ∀ c : Vec 3 × ℂ, c ≠ 0 →
      ¬ ∃ f g : C({p : Vec 5 × ℂ // p ≠ 0}, {q : Vec 3 × ℂ // q ≠ 0}),
        (∀ x, (f x).val = (A x.val.1, x.val.2)) ∧
        (∀ x, (g x).val = c) ∧ f.Homotopic g := h2 A h1
  exact ⟨F, F_continuous, F_norm, no_contraction_transfer hAno⟩

end OMA.R_g_relu_minimal_width_5_3_R2_H1_R1
