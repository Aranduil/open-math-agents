import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! The Euler-product phase and the periodic gamma remainder. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Complex Filter Set MeasureTheory
open scoped Topology Interval

noncomputable section

private def gammaPoint (t : ℝ) : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I

private def eulerPhase (t : ℝ) (n : ℕ) : ℝ :=
  (gammaPoint t * (Real.log n : ℂ) -
    ∑ j ∈ Finset.range (n + 1), Complex.log (gammaPoint t + j)).im

private def kernel (x : ℝ) : ℝ :=
  let r := Int.fract x
  r * (1 - r) * (2 * r - 1) / 12

private def remainderIntegrand (b x : ℝ) : ℝ :=
  let y := x + 1 / 4
  kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / (y ^ 2 + b ^ 2) ^ 3)

private def gammaError (t : ℝ) : ℝ :=
  let b := t / 2
  let a : ℝ := 1 / 4
  b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4
    - b / (12 * (a ^ 2 + b ^ 2)) + ∫ x in Ioi (0 : ℝ), remainderIntegrand b x

private def correction (w : ℂ) : ℂ :=
  (w + 1 / 2) * (Complex.log (w + 1) - Complex.log w) - 1

private lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Complex.log (z + j) =
      (z + n + 1 / 2) * Complex.log (z + n) - (z - 1 / 2) * Complex.log z - n -
        ∑ k ∈ Finset.range n, correction (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, correction]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

private lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (Complex.log (z + n) -
      (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hne (r : ℝ) : z + (r : ℂ) ≠ 0 := by
    intro h
    apply hz
    simpa using congrArg Complex.im h
  have hz0 : z ≠ 0 := by simpa using hne 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt Complex.log 1 1 := by
    simpa using Complex.hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul
      (z * (z + 1 / 2)) |>.const_add z
  have hh := hc.mul hs
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have heq : z + n = n * (1 + z / n) := by field_simp; ring
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    intro h
    apply hne n
    rw [ofReal_natCast, heq, h, mul_zero]
  have hsplit : Complex.log (z + n) = (Real.log n : ℂ) + Complex.log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]
    congr 1
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

private lemma leading_phase {t : ℝ} (ht : 0 < t) :
    ((gammaPoint t - 1 / 2) * Complex.log (gammaPoint t)).im =
      let b := t / 2
      let a : ℝ := 1 / 4
      b * Real.log b - Real.pi / 8 +
        (b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4) := by
  let b := t / 2
  let a : ℝ := 1 / 4
  let z := gammaPoint t
  change ((z - 1 / 2) * Complex.log z).im =
    b * Real.log b - Real.pi / 8 +
      (b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by norm_num [a]
  have hre : z.re = a := by norm_num [z, gammaPoint, a, Complex.div_re, Complex.normSq_apply]
  have him : z.im = b := by norm_num [z, gammaPoint, b, Complex.div_im, Complex.normSq_apply]
  have harg : z.arg = Real.arctan (b / a) := by
    have hpos : 0 < z.re := by rw [hre]; exact ha
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos))
    rw [← him, ← hre, ← Complex.tan_arg, Real.arctan_tan hlo hhi]
  have harg' : z.arg = Real.pi / 2 - Real.arctan (a / b) := by
    have heq : b / a = (a / b)⁻¹ := by rw [inv_div]
    rw [harg, heq, Real.arctan_inv_of_pos (div_pos ha hb)]
  have hnorm : Real.log ‖z‖ = Real.log b + Real.log (1 + (a / b) ^ 2) / 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    have hsq : a ^ 2 + b ^ 2 = b ^ 2 * (1 + (a / b) ^ 2) := by field_simp; ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le,
      Real.log_mul hb.ne' (Real.sqrt_pos.2 (by positivity)).ne', Real.log_sqrt (by positivity)]
  rw [Complex.mul_im, Complex.log_re, Complex.log_im, harg', hnorm]
  norm_num [hre, him, a, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  <;> ring

private lemma euler_limit {t : ℝ} (ht : 1000 ≤ t)
    (h : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (correction (gammaPoint t + k)).im) atTop
      (𝓝 (let b := t / 2;
        - b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
          ∫ x in Ioi (0 : ℝ), remainderIntegrand b x))) :
    Tendsto (eulerPhase t) atTop
      (𝓝 (t / 2 * Real.log (t / 2) - t / 2 - Real.pi / 8 + gammaError t)) := by
  let z := gammaPoint t
  have hzi : z.im = t / 2 := by
    norm_num [z, gammaPoint, Complex.div_im, Complex.normSq_apply]
  have hshift := (Complex.continuous_im.tendsto _).comp
    (tendsto_log_shift (z := z) (by rw [hzi]; linarith))
  have hlim := (h.const_add (((z - 1 / 2) * Complex.log z).im)).sub hshift
  have hvalue :
      ((z - 1 / 2) * Complex.log z).im +
          (let b := t / 2; -b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
            ∫ x in Ioi (0 : ℝ), remainderIntegrand b x) - z.im =
        t / 2 * Real.log (t / 2) - t / 2 - Real.pi / 8 + gammaError t := by
    rw [hzi, show z = gammaPoint t by rfl, leading_phase (show 0 < t by linarith)]
    dsimp [gammaError]
    ring
  rw [hvalue] at hlim
  refine hlim.congr (fun n => ?_)
  simp only [Function.comp_def, eulerPhase, sum_log_eq, Complex.sub_im,
      Complex.natCast_im, sub_zero, Complex.im_sum, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.add_im, add_zero]
  simp [z, Complex.log_re, Complex.norm_natCast] <;> ring

private def zeroCount (t : ℝ) : ℝ :=
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private def zetaArgument (t : ℝ) : ℝ :=
  ∫ σ in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).im

private def mainTerm (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8

private def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

private def rectangleCount (t : ℝ) : ℂ :=
  let z : ℂ := -1
  let w : ℂ := 2 + (t : ℂ) * I
  let F := logDeriv xi
  (1 / (2 * (Real.pi : ℂ) * I)) •
    ((∫ x in z.re..w.re, F ((x : ℂ) + (z.im : ℂ) * I)) -
      (∫ x in z.re..w.re, F ((x : ℂ) + (w.im : ℂ) * I)) +
      I • (∫ y in z.im..w.im, F ((w.re : ℝ) + (y : ℂ) * I)) -
      I • (∫ y in z.im..w.im, F ((z.re : ℝ) + (y : ℂ) * I)))

/-- The argument principle on the rectangle for the entire completed zeta function. -/
def H1 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) → rectangleCount t = (zeroCount t : ℂ)

/-- Convergence of the summed Gudermann correction to the periodic integral. -/
def H2 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (correction (gammaPoint t + k)).im) atTop
      (𝓝 (let b := t / 2;
        - b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
          ∫ x in Ioi (0 : ℝ), remainderIntegrand b x))

/-- The evaluation of the same contour using the normalized Euler-product phase. -/
def H3 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) → ∀ phase : ℝ,
      Tendsto (eulerPhase t) atTop (𝓝 phase) →
        rectangleCount t =
          ((1 + (zetaArgument t + phase - t / 2 * Real.log Real.pi) / Real.pi : ℝ) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro hcount hcorrection heval
  change ∀ᵐ t ∂volume.restrict (Ici (1000 : ℝ)),
    zeroCount t - mainTerm t = (zetaArgument t + gammaError t) / Real.pi
  have hbad : (Complex.im '' riemannZetaZeros).Countable :=
    ((IsLindelof.of_coe (s := riemannZetaZeros)).countable_of_isDiscrete
      isDiscrete_riemannZetaZeros).image _
  have hae := ae_restrict_of_ae (hbad.ae_notMem volume) (s := Ici (1000 : ℝ))
  filter_upwards [hae, ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (1000 : ℝ)))]
    with t hgood ht
  have hz (ρ : ℂ) (hr : riemannZeta ρ = 0) : ρ.im ≠ t :=
    fun he => hgood ⟨ρ, hr, he⟩
  have he : zeroCount t = _ := Complex.ofReal_injective
    ((hcount t ht hz).symm.trans (heval t ht hz _ (euler_limit ht (hcorrection t ht))))
  rw [he]
  have ht0 : 0 < t := by have := ht.out; linarith
  have hπ := Real.pi_pos
  have hdiv : t / (2 * Real.pi) = (t / 2) / Real.pi := by ring
  rw [mainTerm, hdiv, Real.log_div (by positivity) hπ.ne']
  field_simp
  <;> ring

end

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

section

/-! The upper rectangle for the pole-free completed zeta function. -/

-- Credit: @bigdegenenergy
-- Rectangle integral lemmas adapted from riemannZeta.distinct_prop_lt.R2.H1.
-- Those lemmas come from Zeta23, Copyright 2026 Anthropic, PBC, Apache 2.0.
-- Real-axis nonvanishing adapted from oeis-a336276.

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

section
open _root_.Complex _root_.Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}


def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩
end

section
open _root_.Complex BigOperators Nat Classical Real Topology Filter
open _root_.Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1.Complex.inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := Real.arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := Real.arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := Real.arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := Real.arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, Real.arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
end

section
open _root_.Complex _root_.Set Topology Filter Asymptotics Real

noncomputable section

namespace Zeta23
namespace Analytic

theorem residueTheorem_finset {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hS : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (fHolo : HolomorphicOn f (Rectangle z w \ (S : Set ℂ)))
    (near : ∀ p ∈ S, (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = ∑ p ∈ S, A p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.coe_empty, sdiff_empty] at fHolo
    rw [Finset.sum_empty]
    show (1 / (2 * π * I)) • RectangleIntegral f z w = 0
    rw [fHolo.vanishesOnRectangle subset_rfl, smul_zero]
  | @insert p S hpS ih =>
    have hp : Rectangle z w ∈ 𝓝 p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Rectangle z w ∈ 𝓝 q := fun q hq => hS q (Finset.mem_insert_of_mem hq)

    set P : ℂ → ℂ := fun s => A p / (s - p) with hP
    set f₁ : ℂ → ℂ := f - P with hf₁
    set f₂ : ℂ → ℂ := Function.update f₁ p (limUnder (𝓝[≠] p) f₁) with hf₂
    have hPdiff : ∀ s, s ≠ p → DifferentiableAt ℂ P s := by
      intro s hs
      have : s - p ≠ 0 := sub_ne_zero.mpr hs
      simp only [hP]
      fun_prop (disch := assumption)
    have hf₁holo : HolomorphicOn f₁ (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) := by
      refine fHolo.sub ?_
      intro s hs
      apply (hPdiff s ?_).differentiableWithinAt
      intro h
      apply hs.2
      simp [h]
    have hSclosed : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
    have hRS : Rectangle z w \ (S : Set ℂ) ∈ 𝓝 p := by
      apply Filter.inter_mem hp
      exact hSclosed.isOpen_compl.mem_nhds (by simpa using hpS)
    obtain ⟨U, hU, hbdd⟩ := IsBigO_to_BddAbove (near p (Finset.mem_insert_self p S))
    have hV : U ∩ (Rectangle z w \ (S : Set ℂ)) ∈ 𝓝 p := Filter.inter_mem hU hRS
    have hf₁V : DifferentiableOn ℂ f₁ ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p}) := by
      apply hf₁holo.mono
      rintro s ⟨⟨_, hsR, hsS⟩, hsp⟩
      refine ⟨hsR, ?_⟩
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or]
      exact ⟨by simpa using hsp, by simpa using hsS⟩
    have hbddV : BddAbove (norm ∘ f₁ '' ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p})) :=
      hbdd.mono (image_mono (Set.sdiff_subset_sdiff_left inter_subset_left))
    have hf₂V : DifferentiableOn ℂ f₂ (U ∩ (Rectangle z w \ (S : Set ℂ))) :=
      differentiableOn_update_limUnder_of_bddAbove hV hf₁V hbddV
    have hf₂eq : ∀ s, s ≠ p → f₂ s = f₁ s := fun s hs => Function.update_of_ne hs _ _

    have hf₂holo : HolomorphicOn f₂ (Rectangle z w \ (S : Set ℂ)) := by
      intro s hs
      by_cases hsp : s = p
      · rw [hsp]
        exact (hf₂V.differentiableAt hV).differentiableWithinAt
      · have h1 : DifferentiableWithinAt ℂ f₁
            (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) s :=
          hf₁holo s ⟨hs.1, by
            simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or]
            exact ⟨hsp, by simpa using hs.2⟩⟩
        have hset : (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ))
            = (Rectangle z w \ (S : Set ℂ)) ∩ {p}ᶜ := by
          ext x
          simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, Finset.mem_coe, not_or,
            mem_inter_iff, mem_compl_iff, mem_singleton_iff]
          tauto
        rw [hset] at h1
        have hpc : {p}ᶜ ∈ 𝓝[Rectangle z w \ (S : Set ℂ)] s :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hsp)
        rw [differentiableWithinAt_inter' hpc] at h1
        refine h1.congr_of_eventuallyEq ?_ (hf₂eq s hsp)
        filter_upwards [hpc] with x hx
        exact hf₂eq x hx

    have near₂ : ∀ q ∈ S, (f₂ - fun s => A q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
      intro q hq
      have hqp : q ≠ p := fun h => hpS (h ▸ hq)
      have hev : ((f - fun s => A q / (s - q)) - P)
          =ᶠ[𝓝[≠] q] (f₂ - fun s => A q / (s - q)) := by
        have : {p}ᶜ ∈ 𝓝[≠] q :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hqp)
        filter_upwards [this] with s hs
        simp only [Pi.sub_apply, hf₂eq s hs, hf₁]
        ring
      have hPO : P =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
        have hc : ContinuousAt P q := (hPdiff q hqp).continuousAt
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      exact ((near q (Finset.mem_insert_of_mem hq)).sub hPO).congr' hev EventuallyEq.rfl
    have ih' := ih hS' hf₂holo near₂

    have hborder : EqOn f (f₂ + P) (RectangleBorder z w) := by
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      simp only [Pi.add_apply, hf₂eq s hsp, hf₁, Pi.sub_apply, sub_add_cancel]
    have hbS : ∀ s ∈ RectangleBorder z w, s ∈ Rectangle z w \ (S : Set ℂ) := fun s hs =>
      ⟨rectangleBorder_subset_rectangle z w hs,
        fun hsS => not_mem_rectangleBorder_of_rectangle_mem_nhds (hS' s hsS) hs⟩
    have hi₂ : RectangleBorderIntegrable f₂ z w :=
      ContinuousOn.rectangleBorder_integrable (hf₂holo.continuousOn.mono hbS)
    have hiP : RectangleBorderIntegrable P z w := by
      apply ContinuousOn.rectangleBorder_integrable
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      exact (hPdiff s hsp).continuousAt.continuousWithinAt
    rw [RectangleIntegral'_congr hborder, Finset.sum_insert hpS]
    show (1 / (2 * π * I)) • RectangleIntegral (f₂ + P) z w = _
    rw [RectangleBorderIntegrable.add hi₂ hiP, smul_add]
    show RectangleIntegral' f₂ z w + RectangleIntegral' P z w = _
    rw [ih', ResidueTheoremInRectangle hre him hp, add_comm]

theorem rectangleIntegral'_mul_logDeriv_of_poles {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (Z P : Finset ℂ) (hZP : Disjoint Z P)
    (hPint : ∀ p ∈ P, Rectangle z w ∈ 𝓝 p)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w \ (P : Set ℂ)))
    (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (hZ : ∀ s ∈ Rectangle z w \ (P : Set ℂ), f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w)
    (m : ℂ → ℕ)
    (hpole : ∀ p ∈ P, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (s - p) ^ m p * f s) (𝓝[≠] p) (𝓝 c)) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ - ∑ p ∈ P, (m p : ℂ) * g p := by
  classical
  have hZnotP : ∀ ρ ∈ Z, ρ ∉ P := fun ρ hρ hρP => Finset.disjoint_left.mp hZP hρ hρP
  have hZmem : ∀ ρ ∈ Z, ρ ∈ Rectangle z w \ (P : Set ℂ) := fun ρ hρ =>
    ⟨hZsub hρ, by simpa using hZnotP ρ hρ⟩

  have hZint : ∀ ρ ∈ Z, Rectangle z w ∈ 𝓝 ρ := by
    intro ρ hρ
    have hρR : ρ ∈ Rectangle z w := hZsub hρ
    have hρB : ρ ∉ RectangleBorder z w := fun h => hborder ρ h ((hZ ρ (hZmem ρ hρ)).mpr hρ)
    obtain ⟨h1, h2⟩ := hρR
    have h1' : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by simpa [uIcc_of_le hre] using h1
    have h2' : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by simpa [uIcc_of_le him] using h2
    simp only [RectangleBorder, _root_.Set.mem_union, mem_reProdIm, _root_.Set.mem_singleton_iff, not_or] at hρB
    obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hρB
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
    refine ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm, h2⟩),
      lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h, h2⟩)⟩,
      ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1, h.symm⟩),
      lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1, h⟩)⟩⟩

  let A : ℂ → ℂ := fun q => if q ∈ P then -((m q : ℂ) * g q) else (analyticOrderNatAt f q : ℂ) * g q
  have hint : ∀ q ∈ Z ∪ P, Rectangle z w ∈ 𝓝 q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    exacts [hZint q hq, hPint q hq]
  have key := residueTheorem_finset (f := fun s => g s * logDeriv f s) hre him (Z ∪ P) A hint
    ?holo ?near
  · rw [key, Finset.sum_union hZP]
    have hZsum : ∑ q ∈ Z, A q = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ :=
      Finset.sum_congr rfl (fun q hq => by simp [A, hZnotP q hq])
    have hPsum : ∑ q ∈ P, A q = -∑ p ∈ P, (m p : ℂ) * g p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun q hq => by simp [A, hq])
    rw [hZsum, hPsum, sub_eq_add_neg]
  case holo =>
    intro s hs
    have hsP : s ∉ P := fun h => hs.2 (by simp [h])
    have hsZ : s ∉ Z := fun h => hs.2 (by simp [h])
    have hsRP : s ∈ Rectangle z w \ (P : Set ℂ) := ⟨hs.1, by simpa using hsP⟩
    have hfs : f s ≠ 0 := fun h => hsZ ((hZ s hsRP).mp h)
    have hfa := hf s hsRP
    have hga := hg s hs.1
    apply DifferentiableAt.differentiableWithinAt
    show DifferentiableAt ℂ (fun s => g s * (deriv f s / f s)) s
    exact hga.differentiableAt.mul (hfa.deriv.differentiableAt.div hfa.differentiableAt hfs)
  case near =>
    intro q hq
    rcases Finset.mem_union.mp hq with hρ | hp
    ·
      have hρRP := hZmem q hρ
      have hga := hg q (hZsub hρ)
      have hA : A q = (analyticOrderNatAt f q : ℂ) * g q := by simp [A, hZnotP q hρ]
      by_cases htop : analyticOrderAt f q = ⊤
      ·
        have h0 : ∀ᶠ s in 𝓝 q, f s = 0 := analyticOrderAt_eq_top.mp htop
        have hO : (fun _ : ℂ => (0 : ℂ)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := isBigO_zero _ _
        refine hO.congr' ?_ EventuallyEq.rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h0.eventually_nhds)] with s hs
        have hs' : f =ᶠ[𝓝 s] fun _ => (0 : ℂ) := hs
        have hds : deriv f s = 0 := by
          rw [hs'.deriv_eq]; simp
        simp [hA, logDeriv_apply, hds, analyticOrderNatAt, htop]
      obtain ⟨h, hh, hh0, hfh⟩ := (hf q hρRP).analyticOrderAt_ne_top.mp htop
      have hh_ne : ∀ᶠ s in 𝓝 q, h s ≠ 0 := hh.continuousAt.eventually_ne hh0
      have h2 : ∀ᶠ s in 𝓝 q, f =ᶠ[𝓝 s] (fun s => (s - q) ^ analyticOrderNatAt f q • h s) :=
        hfh.eventually_nhds
      have h3 : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ h s := hh.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q)) + g s * logDeriv h s
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2,
          mem_nhdsWithin_of_mem_nhds hh_ne, mem_nhdsWithin_of_mem_nhds h3]
          with s hs hfs hhs hhas
        have hsq : s - q ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
        have hld : logDeriv f s = (analyticOrderNatAt f q : ℂ) / (s - q) + logDeriv h s := by
          have e1 : logDeriv f s
              = logDeriv (fun s => (s - q) ^ analyticOrderNatAt f q * h s) s := by
            simp only [logDeriv_apply, hfs.deriv_eq, hfs.self_of_nhds, smul_eq_mul]
          rw [e1, logDeriv_mul (f := fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) (g := h) s
            (pow_ne_zero _ hsq) hhs (by fun_prop) hhas.differentiableAt]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) s
              = (analyticOrderNatAt f q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q)
                = (fun x : ℂ => x ^ analyticOrderNatAt f q) ∘ (fun s => s - q) from rfl,
              logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        simp only [Pi.sub_apply, hld, hA]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv h q)) := by
        have : ContinuousAt (fun s => g s * logDeriv h s) q := by
          show ContinuousAt (fun s => g s * (deriv h s / h s)) q
          exact hga.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q))
          + g s * logDeriv h s) =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        ((hslope.const_mul (analyticOrderNatAt f q : ℂ)).add hcont).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl
    ·
      obtain ⟨c, hc, hT⟩ := hpole q hp
      have hqR : q ∈ Rectangle z w := mem_of_mem_nhds (hPint q hp)
      have hga := hg q hqR
      have hA : A q = -((m q : ℂ) * g q) := by simp [A, hp]

      set F : ℂ → ℂ := fun s => (s - q) ^ m q * f s with hF
      set G : ℂ → ℂ := Function.update F q c with hG
      have hGq : G q = c := Function.update_self _ _ _
      have hGF : ∀ s, s ≠ q → G s = F s := fun s hs => Function.update_of_ne hs _ _
      have hPc : ((P : Set ℂ) \ {q})ᶜ ∈ 𝓝 q :=
        (P.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      have hnear : ∀ᶠ s in 𝓝[≠] q, s ≠ q ∧ s ∈ Rectangle z w \ (P : Set ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hPint q hp),
          mem_nhdsWithin_of_mem_nhds hPc, self_mem_nhdsWithin] with s h1 h2 h3
        have h3' : s ≠ q := by simpa using h3
        exact ⟨h3', h1, fun hsP => h2 ⟨hsP, by simpa using h3'⟩⟩
      have hGdiff : ∀ᶠ s in 𝓝[≠] q, DifferentiableAt ℂ G s := by
        filter_upwards [hnear] with s ⟨hsq, hsRP⟩
        have hFs : DifferentiableAt ℂ F s :=
          ((differentiableAt_id.sub_const q).pow _).mul (hf s hsRP).differentiableAt
        refine hFs.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
        exact hGF x hx
      have hGcont : ContinuousAt G q := by
        rw [hG, continuousAt_update_same]
        exact hT
      have hGan : AnalyticAt ℂ G q :=
        analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hGdiff hGcont
      have hG0 : G q ≠ 0 := by rwa [hGq]
      have hFne : ∀ᶠ s in 𝓝[≠] q, F s ≠ 0 := hT.eventually_ne hc
      have hGan' : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ G s := hGan.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q))
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [hnear, hFne, mem_nhdsWithin_of_mem_nhds hGan'] with s ⟨hsq, hsRP⟩ hFs hGs
        have hsq' : s - q ≠ 0 := sub_ne_zero.mpr hsq
        have hfs : f s ≠ 0 := fun h => hFs (by simp [hF, h])
        have hfd : DifferentiableAt ℂ f s := (hf s hsRP).differentiableAt
        have hldF : logDeriv F s = (m q : ℂ) / (s - q) + logDeriv f s := by
          rw [hF, logDeriv_mul (f := fun s : ℂ => (s - q) ^ m q) (g := f) s
            (pow_ne_zero _ hsq') hfs (by fun_prop) hfd]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ m q) s = (m q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ m q) = (fun x : ℂ => x ^ m q) ∘ (fun s => s - q)
                from rfl, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        have hGFs : G =ᶠ[𝓝 s] F := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
          exact hGF x hx
        have hldG : logDeriv G s = logDeriv F s := by
          simp only [logDeriv_apply, hGFs.deriv_eq, hGFs.self_of_nhds]
        simp only [Pi.sub_apply, hA, hldG, hldF]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv G s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv G q)) := by
        have : ContinuousAt (fun s => g s * logDeriv G s) q := by
          show ContinuousAt (fun s => g s * (deriv G s / G s)) q
          exact hga.continuousAt.mul (hGan.deriv.continuousAt.div hGan.continuousAt hG0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q)))
          =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        (hcont.sub (hslope.const_mul (m q : ℂ))).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl

theorem rectangleIntegral'_mul_logDeriv {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle z w, f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  have h := rectangleIntegral'_mul_logDeriv_of_poles hre him Z ∅ (Finset.disjoint_empty_right _)
    (by simp) (by simpa using hf) hg hborder (by simpa using hZ) hZsub (fun _ => 0) (by simp)
  simpa using h

end Analytic
end Zeta23

end
end

open _root_.Complex MeasureTheory Filter Topology Finset

private noncomputable def etaTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((2 * n + 1 : ℕ) : ℂ) ^ (-s) - ((2 * n + 2 : ℕ) : ℂ) ^ (-s)

private noncomputable def etaFun (s : ℂ) : ℂ :=
  ∑' n : ℕ, etaTerm n s

private lemma hasDerivAt_ofReal_cpow_neg {s : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)) t := by
  have heq : (fun x : ℝ => (x : ℂ) ^ (-s)) =ᶠ[𝓝 t]
      fun x : ℝ => Complex.exp ((-s) * (Real.log x : ℂ)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.ofReal_log hx.le, mul_comm]
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) (t⁻¹ : ℂ) t := by
    have h1 := (Real.hasDerivAt_log ht.ne').ofReal_comp
    exact h1.congr_deriv (by simp)
  have hmul : HasDerivAt (fun x : ℝ => (-s) * (Real.log x : ℂ)) ((-s) * (t⁻¹ : ℂ)) t :=
    hlog.const_mul (-s)
  have hexp := hmul.cexp
  have hval : Complex.exp ((-s) * (Real.log t : ℂ)) = (t : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      Complex.ofReal_log ht.le, mul_comm]
  rw [hval] at hexp
  exact (hexp.congr_of_eventuallyEq heq).congr_deriv (by ring)

private lemma norm_etaTerm_le {δ R : ℝ} (hδ : 0 < δ) {s : ℂ} (hs_re : δ < s.re)
    (hs_norm : ‖s‖ < R) (n : ℕ) :
    ‖etaTerm n s‖ ≤ R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹ := by
  have hR : 0 ≤ R := (norm_nonneg s).trans hs_norm.le
  set a : ℝ := ((2 * n + 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * n + 2 : ℕ) : ℝ)
  have ha_pos : (0 : ℝ) < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact_mod_cast (show 2 * n + 1 ≤ 2 * n + 2 by omega)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    push_cast
    ring
  have hbound : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)) (Set.Icc a b) t ∧
      ‖(-s) * (t : ℂ) ^ (-s) * (t⁻¹ : ℂ)‖ ≤ R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    refine ⟨(hasDerivAt_ofReal_cpow_neg ht_pos).hasDerivWithinAt, ?_⟩
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
      Complex.neg_re, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hpow : t ^ (-s.re) * t⁻¹ = (t ^ (s.re + 1))⁻¹ := by
      rw [← Real.rpow_neg ht_pos.le, show -(s.re + 1) = -s.re + -1 by ring,
        Real.rpow_add ht_pos, Real.rpow_neg_one]
    rw [mul_assoc, hpow]
    have ht1 : (n + 1 : ℝ) ≤ t := by
      have h1 : (n + 1 : ℝ) ≤ a := by
        dsimp only [a]
        push_cast
        linarith
      exact h1.trans ht.1
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : (n + 1 : ℝ) ^ (δ + 1) ≤ (n + 1 : ℝ) ^ (s.re + 1) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hle2 : (n + 1 : ℝ) ^ (s.re + 1) ≤ t ^ (s.re + 1) :=
      Real.rpow_le_rpow (by positivity) ht1 (by linarith)
    have hinv : (t ^ (s.re + 1))⁻¹ ≤ ((n + 1 : ℝ) ^ (δ + 1))⁻¹ :=
      inv_anti₀ (by positivity) (hle1.trans hle2)
    exact mul_le_mul hs_norm.le hinv (by positivity) hR
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => (x : ℂ) ^ (-s)) (s := Set.Icc a b)
    (fun t ht => (hbound t ht).1) (fun t ht => (hbound t ht).2) (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (by linarith), hba, mul_one, norm_sub_rev] at hmvt
  simpa only [etaTerm, a, b, Complex.ofReal_natCast] using hmvt

private lemma differentiableOn_etaTerm (n : ℕ) (U : Set ℂ) :
    DifferentiableOn ℂ (etaTerm n) U := by
  have h1 : Differentiable ℂ (fun s : ℂ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp (Complex.log ((2 * n + 1 : ℕ) : ℂ) * (-s)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    rw [heq]
    exact (differentiable_id.neg.const_mul _).cexp
  have h2 : Differentiable ℂ (fun s : ℂ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    have heq : (fun s : ℂ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp (Complex.log ((2 * n + 2 : ℕ) : ℂ) * (-s)) := by
      funext s
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
    rw [heq]
    exact (differentiable_id.neg.const_mul _).cexp
  exact (h1.sub h2).differentiableOn

private lemma differentiableOn_etaFun : DifferentiableOn ℂ etaFun {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hδ : 0 < s₀.re / 2 := by linarith
  set δ : ℝ := s₀.re / 2
  set R : ℝ := ‖s₀‖ + 1
  let V : Set ℂ := {s : ℂ | δ < s.re} ∩ Metric.ball 0 R
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs₀V : s₀ ∈ V := by
    refine ⟨by change δ < s₀.re; dsimp only [δ]; linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith
  have hu : Summable (fun n : ℕ => R * ((n + 1 : ℝ) ^ (δ + 1))⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (δ + 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (δ + 1))⁻¹) :=
      (hbase.comp_injective Nat.succ_injective).congr fun n => by
        simp [Nat.succ_eq_add_one]
    exact hshift.mul_left R
  have hdiffV : DifferentiableOn ℂ etaFun V :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun n => differentiableOn_etaTerm n V) hV_open
      fun n w hw => norm_etaTerm_le hδ hw.1 (by simpa [Metric.mem_ball, dist_zero_right] using hw.2) n
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

private lemma etaFun_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaFun s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hsum_all : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) := by
    have h1 : Summable (fun k : ℕ => 1 / ((k : ℂ) ^ s)) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    have h2 : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℂ) ^ s)) :=
      h1.comp_injective Nat.succ_injective
    refine h2.congr fun k => ?_
    rw [one_div, Complex.cpow_neg]
  have hsum_odd : Summable (fun n : ℕ => ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp only at h; omega
    simpa only [Function.comp_def] using hsum_all.comp_injective hinj
  have hsum_even : Summable (fun n : ℕ => ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp only at h; omega
    simpa only [Function.comp_def] using hsum_all.comp_injective hinj
  have hzeta : riemannZeta s = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine tsum_congr fun k => ?_
    rw [one_div, Complex.cpow_neg, Nat.cast_add, Nat.cast_one]
  have hsum_even' : Summable (fun n : ℕ => (((2 * n + 1) + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum_even.congr fun n => by
      have : 2 * n + 2 = 2 * n + 1 + 1 := by omega
      rw [this]
  have hsplit : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) =
      (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) + (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    exact (tsum_even_add_odd (f := fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) hsum_odd hsum_even').symm
  have heven : ∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [hzeta, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hmul : (2 * n + 2 : ℕ) = 2 * (n + 1) := by omega
    rw [hmul, Nat.cast_mul, ← Complex.ofReal_natCast 2, ← Complex.ofReal_natCast (n + 1),
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg (n + 1)),
      Complex.ofReal_natCast, Complex.ofReal_natCast, Nat.cast_ofNat]
  have heta : etaFun s =
      (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) - (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_odd.tsum_sub hsum_even
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add 1 (-s) (by norm_num), Complex.cpow_one]
  rw [heta, h2pow]
  have hsub : (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-s)) =
      riemannZeta s - (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hzeta, hsplit]
    ring
  rw [hsub, heven]
  ring

private noncomputable def etaCont : ℂ → ℂ :=
  Function.update (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (Real.log 2 : ℂ)

private lemma differentiableOn_etaCont : DifferentiableOn ℂ etaCont {s : ℂ | 0 < s.re} := by
  intro s hs
  rcases ne_or_eq s 1 with hs1 | rfl
  · have hdiff1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s := by
      have heq : (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) =
          fun z : ℂ => 1 - Complex.exp (Complex.log (2 : ℂ) * (1 - z)) := by
        funext z
        rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      rw [heq]
      exact (differentiableAt_const 1).sub
        (((differentiableAt_const 1).sub differentiableAt_id).const_mul _).cexp
    have hdiff : DifferentiableAt ℂ etaCont s :=
      (hdiff1.mul (differentiableAt_riemannZeta hs1)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hs1] with z hz using Function.update_of_ne hz ..)
    exact hdiff.differentiableWithinAt
  · have hdiff_punct : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ etaCont z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hdiff1 : DifferentiableAt ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) z := by
        have heq : (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) =
            fun w : ℂ => 1 - Complex.exp (Complex.log (2 : ℂ) * (1 - w)) := by
          funext w
          rw [Complex.cpow_def_of_ne_zero (by norm_num)]
        rw [heq]
        exact (differentiableAt_const 1).sub
          (((differentiableAt_const 1).sub differentiableAt_id).const_mul _).cexp
      exact (hdiff1.mul (differentiableAt_riemannZeta hz)).congr_of_eventuallyEq
        (by filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw ..)
    have hcont : ContinuousAt etaCont 1 := by
      rw [etaCont, continuousAt_update_same]
      have hg_deriv : HasDerivAt (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) (Real.log 2 : ℂ) 1 := by
        have heq : (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) =
            fun z : ℂ => 1 - Complex.exp ((Real.log 2 : ℂ) * (1 - z)) := by
          funext z
          rw [Complex.cpow_def_of_ne_zero (by norm_num),
            show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
        rw [heq]
        have h1 : HasDerivAt (fun z : ℂ => (Real.log 2 : ℂ) * (1 - z)) (-(Real.log 2 : ℂ)) 1 := by
          have hd := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id 1)).const_mul
            (Real.log 2 : ℂ)
          exact hd.congr_deriv (by ring)
        have h2 : HasDerivAt (fun z : ℂ => Complex.exp ((Real.log 2 : ℂ) * (1 - z)))
            (-(Real.log 2 : ℂ)) 1 := by
          have hd := h1.cexp
          exact hd.congr_deriv (by simp)
        exact ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub h2).congr_deriv (by ring)
      have hslope : Tendsto (fun z : ℂ => (z - 1)⁻¹ * (1 - (2 : ℂ) ^ (1 - z)))
          (𝓝[≠] 1) (𝓝 (Real.log 2 : ℂ)) := by
        have hs' := hasDerivAt_iff_tendsto_slope.mp hg_deriv
        refine hs'.congr fun z => ?_
        simp [slope, vsub_eq_sub, smul_eq_mul]
      have hprod := hslope.mul riemannZeta_residue_one
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      calc
        (z - 1)⁻¹ * (1 - (2 : ℂ) ^ (1 - z)) * ((z - 1) * riemannZeta z)
            = ((z - 1)⁻¹ * (z - 1)) * ((1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) := by ring
        _ = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by rw [inv_mul_cancel₀ hsub, one_mul]
    exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_punct hcont
      |>.differentiableAt).differentiableWithinAt

private lemma etaFun_eq_etaCont {s : ℂ} (hs : 0 < s.re) : etaFun s = etaCont s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      rw [hb']
      nlinarith
    · nlinarith [mul_lt_mul_of_pos_left hx' ha', mul_le_mul_of_nonneg_left hy'.le hb]
  have hEq := (differentiableOn_etaFun.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (differentiableOn_etaCont.analyticOnNhd hopen) hconv.isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
    (by
      refine eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 1 < (2 : ℂ).re))
        fun z hz => ?_
      have hz' : 1 < z.re := hz
      have hz1 : z ≠ 1 := fun h => by
        rw [h, Complex.one_re] at hz'
        linarith
      rw [etaFun_eq_of_one_lt_re hz', etaCont, Function.update_of_ne hz1])
  exact hEq hs

private lemma riemannZeta_ne_zero_of_real_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have hx_ne : (x : ℂ) ≠ 1 := by
    intro h
    have : x = 1 := Complex.ofReal_injective h
    linarith
  have heq : etaFun (x : ℂ) = (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta (x : ℂ) := by
    rw [etaFun_eq_etaCont (by simpa using hx0), etaCont, Function.update_of_ne hx_ne]
  have hcast_term : ∀ n : ℕ, etaTerm n (x : ℂ) =
      (((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x) : ℝ) : ℂ) := by
    intro n
    rw [etaTerm, Complex.ofReal_sub,
      show ((2 * n + 1 : ℕ) : ℂ) = (((2 * n + 1 : ℝ) : ℂ)) by push_cast; rfl,
      show ((2 * n + 2 : ℕ) : ℂ) = (((2 * n + 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1),
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 2)]
  have hsum_real : Summable (fun n : ℕ => ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x))) := by
    have hnorm : Summable (fun n : ℕ => (‖(x : ℂ)‖ + 1) * ((n + 1 : ℝ) ^ (x / 2 + 1))⁻¹) := by
      have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (x / 2 + 1))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      have hshift : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (x / 2 + 1))⁻¹) :=
        (hbase.comp_injective Nat.succ_injective).congr fun n => by
          simp [Nat.succ_eq_add_one]
      exact hshift.mul_left (‖(x : ℂ)‖ + 1)
    refine hnorm.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
      have hpow : (2 * n + 2 : ℝ) ^ (-x) < (2 * n + 1 : ℝ) ^ (-x) :=
        Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)
      linarith
    · have hnonneg : 0 ≤ (2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x) := by
        have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
        have hpow : (2 * n + 2 : ℝ) ^ (-x) < (2 * n + 1 : ℝ) ^ (-x) :=
          Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)
        linarith
      have h1 := norm_etaTerm_le (δ := x / 2) (R := ‖(x : ℂ)‖ + 1) (s := (x : ℂ)) (by linarith)
        (by simp only [Complex.ofReal_re]; linarith) (by linarith) n
      rw [hcast_term n, Complex.norm_real, Real.norm_of_nonneg hnonneg] at h1
      exact h1
  have hpos : 0 < ∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x)) := by
    refine hsum_real.tsum_pos (fun n => ?_) 0 ?_
    · have hlt : (2 * n + 1 : ℝ) < (2 * n + 2 : ℝ) := by linarith
      exact sub_nonneg.mpr (Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith)).le
    · have hlt : (2 * (0 : ℕ) + 1 : ℝ) < (2 * (0 : ℕ) + 2 : ℝ) := by norm_num
      exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) hlt (by linarith))
  have heta_eq : etaFun (x : ℂ) =
      ((∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x)) : ℝ) : ℂ) := by
    rw [etaFun, Complex.ofReal_tsum]
    exact tsum_congr hcast_term
  intro hz
  rw [hz, mul_zero, heta_eq] at heq
  have hzero : (∑' n : ℕ, ((2 * n + 1 : ℝ) ^ (-x) - (2 * n + 2 : ℝ) ^ (-x))) = 0 :=
    Complex.ofReal_injective heq
  linarith

private noncomputable def invZeta : ℂ → ℂ :=
  Function.update (fun w : ℂ => (riemannZeta w)⁻¹) 1 0


open _root_.Set
open scoped Interval

noncomputable section

def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

private lemma completed_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hs]

private lemma xi_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) * Gammaℝ s) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [xi_mul_completed hs0 hs1, completed_mul_zeta hs]
  ring

private lemma xi_ne_zero_right {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s; simp [xi]
  · have hp : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := fun h => by simp [h] at hp
    rw [xi_mul_zeta hp hs1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos hp))
      (riemannZeta_ne_zero_of_one_le_re hs)

private lemma xi_zero_iff {s : ℂ} : xi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have hleft : s.re ≤ 0 → xi s ≠ 0 := by
    intro hs
    rw [← xi_one_sub]
    apply xi_ne_zero_right
    simp
    linarith
  constructor
  · intro hz
    have hs0 : 0 < s.re := lt_of_not_ge (fun h => hleft h hz)
    have hs1 : s.re < 1 := lt_of_not_ge (fun h => xi_ne_zero_right h hz)
    have hn0 : s ≠ 0 := fun h => by simp [h] at hs0
    have hn1 : s ≠ 1 := fun h => by simp [h] at hs1
    rw [xi_mul_zeta hs0 hn1, mul_eq_zero] at hz
    exact ⟨hz.resolve_left
      (mul_ne_zero (mul_ne_zero hn0 (sub_ne_zero.mpr hn1)) (Gammaℝ_ne_zero_of_re_pos hs0)),
      hs0, hs1⟩
  · rintro ⟨hz, hs0, hs1⟩
    rw [xi_mul_zeta hs0 (fun h => by simp [h] at hs1), hz, mul_zero]

private lemma xi_order {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderNatAt xi s = (analyticOrderAt riemannZeta s).toNat := by
  have hn0 : s ≠ 0 := fun h => by simp [h] at hs
  have hn1 : s ≠ 1 := fun h => by simp [h] at hs1
  let g (w : ℂ) := w * (w - 1) * Gammaℝ w
  have hG : AnalyticAt ℂ Gammaℝ s := by
    have hpow : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
      have hh : AnalyticAt ℂ (fun z : ℂ => -(z / 2)) s := by fun_prop
      have he : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) =
          fun z : ℂ => exp (log (Real.pi : ℂ) * -(z / 2)) := by
        funext z
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
        congr 1
        ring
      rw [he]
      exact (analyticAt_const.mul hh).cexp
    have hγ : AnalyticAt ℂ Gamma (s / 2) := by
      apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
      · intro w hw
        exact (Complex.differentiableAt_Gamma w (fun n hn => by
          have he := congrArg Complex.re hn
          simp at he
          have hre : 0 < w.re := hw
          linarith [Nat.cast_nonneg (α := ℝ) n])).differentiableWithinAt
      · apply (isOpen_lt continuous_const continuous_re).mem_nhds
        simpa using (show 0 < s.re / 2 by positivity)
    have ha : AnalyticAt ℂ (fun w : ℂ => Gamma (w / 2)) s :=
      hγ.comp (f := fun w : ℂ => w / 2) (by fun_prop)
    exact hpow.mul ha
  have hg : AnalyticAt ℂ g s := by
    exact ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG)
  have hg0 : analyticOrderAt g s = 0 := hg.analyticOrderAt_eq_zero.mpr
    (mul_ne_zero (mul_ne_zero hn0 (sub_ne_zero.mpr hn1)) (Gammaℝ_ne_zero_of_re_pos hs))
  have hev : xi =ᶠ[𝓝 s] fun w => g w * riemannZeta w := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show s ∈ {w : ℂ | 0 < w.re} from hs),
      eventually_ne_nhds hn1] with w hw h1
    exact xi_mul_zeta hw h1
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hev]
  change (analyticOrderAt (g * riemannZeta) s).toNat = _
  rw [analyticOrderAt_mul hg (analyticOn_riemannZeta s (by simpa using hn1)), hg0, zero_add]

private def zerosUp (t : ℝ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t}

private def zeroCount (t : ℝ) : ℝ :=
  ∑' ρ : ℂ, if 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ t then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

private lemma xi_not_zero_real {s : ℂ} (hi : s.im = 0) : xi s ≠ 0 := by
  intro he
  obtain ⟨hz, hs0, hs1⟩ := xi_zero_iff.mp he
  have hcast : (s.re : ℂ) = s := Complex.ext (by simp) (by simp [hi])
  exact riemannZeta_ne_zero_of_real_Ioo hs0 hs1 (hcast.symm ▸ hz)

private lemma zeroSupport {t : ℝ} {s : ℂ} (hn : s ∉ zerosUp t) :
    (if 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ t then
      ((analyticOrderAt riemannZeta s).toNat : ℝ) else 0) = 0 := by
  split
  · rename_i hs
    have hz : riemannZeta s ≠ 0 := fun hz => hn ⟨hz, hs⟩
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    have han := analyticOn_riemannZeta s (by simpa using hs1)
    rw [han.analyticOrderAt_eq_zero.mpr hz]
    simp
  · rfl

theorem upper_rectangle_count {t : ℝ} (ht : 0 < t)
    (hgood : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) :
    RectangleIntegral' (logDeriv xi) (-1) (2 + t * I) = (zeroCount t : ℂ) := by
  classical
  let z : ℂ := -1
  let w : ℂ := 2 + t * I
  have hzre : z.re = -1 := by simp [z]
  have hzim : z.im = 0 := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = t := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; exact ht.le
  have hmem (s : ℂ) : s ∈ Rectangle z w ↔ (-1 ≤ s.re ∧ s.re ≤ 2) ∧ (0 ≤ s.im ∧ s.im ≤ t) := by
    simp only [Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le (show (-1 : ℝ) ≤ 2 by norm_num), uIcc_of_le ht.le, _root_.Set.mem_Icc]
  have hc : IsCompact (Rectangle z w) := by
    unfold Rectangle
    exact isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : (zerosUp t).Finite :=
    hc.inter_riemannZetaZeros_finite.subset (by
      rintro ρ ⟨hz, hr0, hr1, hi0, hit⟩
      exact ⟨(hmem ρ).mpr ⟨⟨by linarith, by linarith⟩, hi0.le, hit⟩, hz⟩)
  let Z := hfin.toFinset
  have hZ : ∀ s ∈ Rectangle z w, xi s = 0 ↔ s ∈ Z := by
    intro s hs
    rw [show Z = hfin.toFinset from rfl, Set.Finite.mem_toFinset, xi_zero_iff]
    constructor
    · rintro ⟨hz, h0, h1⟩
      have hsi := (hmem s).mp hs
      have hpos : 0 < s.im := lt_of_le_of_ne hsi.2.1 (fun e =>
        xi_not_zero_real e.symm (xi_zero_iff.mpr ⟨hz, h0, h1⟩))
      exact ⟨hz, h0, h1, hpos, hsi.2.2⟩
    · rintro ⟨hz, h0, h1, -, -⟩
      exact ⟨hz, h0, h1⟩
  have hZsub : (Z : Set ℂ) ⊆ Rectangle z w := by
    intro s hs
    have hs' : s ∈ zerosUp t := hfin.mem_toFinset.mp hs
    obtain ⟨_, hr0, hr1, hi0, hit⟩ := hs'
    exact (hmem s).mpr ⟨⟨by linarith, by linarith⟩, hi0.le, hit⟩
  have hborder : ∀ s ∈ RectangleBorder z w, xi s ≠ 0 := by
    intro s hs hx
    obtain ⟨hz, h0, h1⟩ := xi_zero_iff.mp hx
    simp only [RectangleBorder, _root_.Set.mem_union, mem_reProdIm, _root_.Set.mem_singleton_iff,
      hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, e⟩ | ⟨e, _⟩) | ⟨_, e⟩) | ⟨e, _⟩
    · exact xi_not_zero_real e hx
    · linarith
    · exact hgood s hz e
    · linarith
  have hxA : AnalyticOnNhd ℂ xi (Rectangle z w) := fun s _ =>
    differentiable_xi.analyticAt s
  have key := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv hre him hxA
    (g := fun _ => (1 : ℂ)) (fun _ _ => analyticAt_const) hborder Z hZ hZsub
  simp only [one_mul, mul_one] at key
  change RectangleIntegral' (logDeriv xi) z w = (zeroCount t : ℂ)
  rw [key, zeroCount, tsum_eq_sum (s := Z) (fun s hs => zeroSupport (by simpa [Z] using hs)),
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨_, hr0, hr1, hi0, hit⟩ := (hfin.mem_toFinset.mp hs : s ∈ zerosUp t)
  rw [if_pos ⟨hr0, hr1, hi0, hit⟩, xi_order hr0 hr1]
  norm_cast


end

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

theorem omaChildProof0 : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro t ht hgood
  exact OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1.upper_rectangle_count (by linarith) hgood

end

section

/-! Summing the gamma phase correction over unit intervals. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

open Complex Filter Set MeasureTheory
open scoped Topology Interval

noncomputable section

private def gammaPoint (t : ℝ) : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I

private def eulerPhase (t : ℝ) (n : ℕ) : ℝ :=
  (gammaPoint t * (Real.log n : ℂ) -
    ∑ j ∈ Finset.range (n + 1), Complex.log (gammaPoint t + j)).im

private def kernel (x : ℝ) : ℝ :=
  let r := Int.fract x
  r * (1 - r) * (2 * r - 1) / 12

private def remainderIntegrand (b x : ℝ) : ℝ :=
  let y := x + 1 / 4
  kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / (y ^ 2 + b ^ 2) ^ 3)

private def gammaError (t : ℝ) : ℝ :=
  let b := t / 2
  let a : ℝ := 1 / 4
  b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4
    - b / (12 * (a ^ 2 + b ^ 2)) + ∫ x in Ioi (0 : ℝ), remainderIntegrand b x

private def correction (w : ℂ) : ℂ :=
  (w + 1 / 2) * (Complex.log (w + 1) - Complex.log w) - 1

private def H2 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (correction (gammaPoint t + k)).im) atTop
      (𝓝 (let b := t / 2;
        - b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
          ∫ x in Ioi (0 : ℝ), remainderIntegrand b x))


open intervalIntegral

-- The polynomial antiderivative follows the Gudermann calculation in
-- DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.

private def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

private def hT (w : ℂ) : ℂ := correction w - (1 / (12 * w) - 1 / (12 * (w + 1)))

private lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw

private lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 :=
  slitPlane_ne_zero (slit hw u)

private def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

private lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

private lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop

private lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, correction, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

private lemma correction_im {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (hT (gammaPoint t + k)).im =
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), remainderIntegrand (t / 2) x := by
  let w := gammaPoint t + k
  have hwr : w.re = (k : ℝ) + 1 / 4 := by
    norm_num [w, gammaPoint, Complex.div_re, Complex.normSq_apply] <;> ring
  have hwi : w.im = t / 2 := by
    norm_num [w, gammaPoint, Complex.div_im, Complex.normSq_apply]
  have hw : w.im ≠ 0 := by rw [hwi]; positivity
  change (hT w).im = _
  rw [hT_eq_integral hw]
  have hscalar : (-(1 / 3) : ℂ) = ((-(1 / 3) : ℝ) : ℂ) := by push_cast; ring
  rw [hscalar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have himIntegral :
      (∫ u in (0 : ℝ)..1, ((B3 u : ℂ) / (w + (u : ℂ)) ^ 3).im) =
        (∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + (u : ℂ)) ^ 3).im :=
    Complex.imCLM.intervalIntegral_comp_comm
      ((continuous_integrand hw).intervalIntegrable (μ := volume) (0 : ℝ) 1)
  rw [← himIntegral, ← intervalIntegral.integral_const_mul]
  have htranslate :
      (∫ u in (0 : ℝ)..1, remainderIntegrand (t / 2) (u + (k : ℝ))) =
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), remainderIntegrand (t / 2) x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    push_cast
    rw [add_comm (1 : ℝ)]
  rw [← htranslate]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  change -(1 / 3) * ((B3 u : ℂ) / (w + (u : ℂ)) ^ 3).im = _
  have hfract : Int.fract (u + (k : ℝ)) = u := by
    rw [Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
  have hden : normSq ((w + (u : ℂ)) ^ 3) = (((u + k + 1 / 4) ^ 2 + (t / 2) ^ 2) ^ 3) := by
    rw [map_pow, normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero, hwr, hwi]
    ring
  rw [Complex.div_im, hden]
  simp only [remainderIntegrand, kernel, hfract, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, pow_succ, pow_zero, one_mul, mul_im, mul_re, add_re, add_im,
    add_zero, hwr, hwi, B3]
  ring

-- Integrability uses the split at b from the sibling gamma bound proof.
private lemma measurable_kernel : Measurable kernel := by
  have h : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  unfold kernel
  fun_prop

private lemma measurable_remainder :
    Measurable (fun p : ℝ × ℝ => remainderIntegrand p.1 p.2) := by
  have h := measurable_kernel
  unfold remainderIntegrand
  fun_prop

private lemma kernel_le_one (x : ℝ) : |kernel x| ≤ 1 := by
  let r := Int.fract x
  have h0 : 0 ≤ r := Int.fract_nonneg x
  have h1 : r ≤ 1 := (Int.fract_lt_one x).le
  have h2 : |2 * r - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |r * (1 - r) * (2 * r - 1) / 12| ≤ 1
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    r * (1 - r) * |2 * r - 1| ≤ 1 * 1 * 1 := by
      gcongr
      linarith
    _ ≤ 1 * 12 := by norm_num

private lemma remainder_bound (b : ℝ) (hb : 0 < b) (x : ℝ) :
    |remainderIntegrand b x| ≤ 6 * b / ((x + 1 / 4) ^ 2 + b ^ 2) ^ 2 := by
  let y := x + 1 / 4
  let q := y ^ 2 + b ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have h : |b ^ 2 - 3 * y ^ 2| ≤ 3 * q := abs_le.mpr
    ⟨by dsimp [q]; nlinarith [sq_nonneg b], by dsimp [q]; nlinarith [sq_nonneg y, sq_nonneg b]⟩
  change |kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / q ^ 3)| ≤ 6 * b / q ^ 2
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b),
    abs_of_nonneg (by positivity : 0 ≤ q ^ 3)]
  calc
    |kernel x| * (2 * b * |b ^ 2 - 3 * y ^ 2| / q ^ 3)
        ≤ 1 * (2 * b * (3 * q) / q ^ 3) := by gcongr; exact kernel_le_one x
    _ = 6 * b / q ^ 2 := by
      field_simp
      norm_num

private lemma remainder_integrable {b : ℝ} (hb : 0 < b) :
    IntegrableOn (remainderIntegrand b) (Ioi (0 : ℝ)) := by
  let f := remainderIntegrand b
  let g (x : ℝ) := 6 * b * x ^ (-(4 : ℝ))
  have hm : Measurable f := measurable_remainder.comp
    (measurable_const.prodMk measurable_id)
  have hdom {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ}
      (hg : IntegrableOn g s) (hle : ∀ x ∈ s, |f x| ≤ g x) :
      IntegrableOn f s := by
    have hae := (ae_restrict_mem (μ := volume) hs).mono hle
    have hf : IntegrableOn f s := hg.mono' hm.aestronglyMeasurable (by simpa using hae)
    exact hf
  have hleft := hdom (s := Ioc 0 b) measurableSet_Ioc
    (g := fun _ => 6 / b ^ 3) (integrableOn_const (by simp)) (fun x _ => by
      refine (remainder_bound b hb x).trans ?_
      calc
        _ ≤ 6 * b / (b ^ 2) ^ 2 := by
          gcongr
          linarith [sq_nonneg (x + 1 / 4)]
        _ = _ := by field_simp)
  have hright := hdom (s := Ioi b) measurableSet_Ioi (g := g)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hb).const_mul (6 * b))
    (fun x hx => by
      have hx' : 0 < x := hb.trans hx
      refine (remainder_bound b hb x).trans ?_
      calc
        _ ≤ 6 * b / (x ^ 2) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg b]
        _ = g x := by
          dsimp [g]
          rw [Real.rpow_neg hx'.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring)
  have hu : Ioc (0 : ℝ) b ∪ Ioi b = Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hb.trans h
    · intro hx
      rcases le_or_gt x b with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  rw [← hu]
  exact hleft.union hright

private lemma first_term {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (1 / (12 * (gammaPoint t + n))).im) atTop (𝓝 0) := by
  let z := gammaPoint t
  have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)
  have hz := ((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)
  have hh := ((h.mul hz).div_const 12)
  simp only [zero_add, inv_one, zero_mul, zero_div] at hh
  apply Tendsto.congr' (f₁ := fun n : ℕ => (((1 / (n : ℂ)) * (z / n + 1)⁻¹) / 12).im)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hzn : z + n ≠ 0 := by
      intro he
      have he' := congrArg Complex.im he
      norm_num [z, gammaPoint, Complex.div_im, Complex.normSq_apply] at he'
      linarith
    have hf : z + n = (n : ℂ) * (z / n + 1) := by field_simp
    rw [show gammaPoint t = z by rfl, hf]
    congr 1
    simp [mul_inv_rev, div_eq_mul_inv] <;> ring
  · simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp hh

private theorem correction_limit : H2 := by
  intro t ht
  have ht0 : 0 < t := by linarith
  let z := gammaPoint t
  let b := t / 2
  let f := remainderIntegrand b
  have hb : 0 < b := by dsimp [b]; positivity
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := remainder_integrable hb
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hf
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hs : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (hT (z + k)).im) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
    apply hlim.congr
    intro n
    simpa only [z, f, b, correction_im ht0, Nat.cast_zero] using
      (sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) (n := n) (f := f)
        (fun k _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)).mpr
          (hf.mono_set fun x hx => lt_of_le_of_lt (Nat.cast_nonneg k) hx.1))).symm
  have hstart : (1 / (12 * z)).im = -b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) := by
    have h1 : (1 / (12 * z) : ℂ) = z⁻¹ / 12 := by ring
    rw [h1, Complex.div_ofNat_im, Complex.inv_im, normSq_apply]
    have hpos : 0 < (1 / 4 : ℝ) ^ 2 + b ^ 2 := by positivity
    have hre : z.re = 1 / 4 := by norm_num [z, gammaPoint]
    have him : z.im = b := by norm_num [z, gammaPoint, b]
    rw [hre, him, ← pow_two, ← pow_two]
    field_simp
  have h := ((first_term ht0).const_sub (1 / (12 * z)).im).add hs
  rw [sub_zero] at h
  change Tendsto _ _ (𝓝 (-b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
    ∫ x in Ioi (0 : ℝ), f x))
  rw [← hstart]
  apply h.congr
  intro n
  have htel : ∑ k ∈ Finset.range n,
      ((1 / (12 * (z + k))).im - (1 / (12 * (z + (k + 1 : ℕ)))).im) =
        (1 / (12 * z)).im - (1 / (12 * (z + n))).im := by
    rw [Finset.sum_range_sub']
    simp
  change (1 / (12 * z)).im - (1 / (12 * (z + n))).im +
    (∑ k ∈ Finset.range n, (hT (z + k)).im) =
      ∑ k ∈ Finset.range n, (correction (z + k)).im
  rw [← htel, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [hT, Complex.sub_im, Nat.cast_add, Nat.cast_one, ← add_assoc]
  ring

end

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

theorem omaChildProof1 : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2.correction_limit

end

section

/-! The upper rectangle for the pole-free completed zeta function. -/

-- Credit: @bigdegenenergy
-- Rectangle integral lemmas adapted from riemannZeta.distinct_prop_lt.R2.H1.
-- Those lemmas come from Zeta23, Copyright 2026 Anthropic, PBC, Apache 2.0.

namespace FiroozbakhtContour

open _root_.Complex _root_.Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * (Real.pi : ℂ) * I)) • RectangleIntegral f z w

def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

private lemma completed_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hs]

private lemma xi_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) * Gammaℝ s) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [xi_mul_completed hs0 hs1, completed_mul_zeta hs]
  ring

private lemma xi_ne_zero_right {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s; simp [xi]
  · have hp : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := fun h => by simp [h] at hp
    rw [xi_mul_zeta hp hs1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos hp))
      (riemannZeta_ne_zero_of_one_le_re hs)

private lemma xi_zero_iff {s : ℂ} : xi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have hleft : s.re ≤ 0 → xi s ≠ 0 := by
    intro hs
    rw [← xi_one_sub]
    apply xi_ne_zero_right
    simp
    linarith
  constructor
  · intro hz
    have hs0 : 0 < s.re := lt_of_not_ge (fun h => hleft h hz)
    have hs1 : s.re < 1 := lt_of_not_ge (fun h => xi_ne_zero_right h hz)
    have hn0 : s ≠ 0 := fun h => by simp [h] at hs0
    have hn1 : s ≠ 1 := fun h => by simp [h] at hs1
    rw [xi_mul_zeta hs0 hn1, mul_eq_zero] at hz
    exact ⟨hz.resolve_left
      (mul_ne_zero (mul_ne_zero hn0 (sub_ne_zero.mpr hn1)) (Gammaℝ_ne_zero_of_re_pos hs0)),
      hs0, hs1⟩
  · rintro ⟨hz, hs0, hs1⟩
    rw [xi_mul_zeta hs0 (fun h => by simp [h] at hs1), hz, mul_zero]

open intervalIntegral

private lemma cpow_ofReal_conj {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((x : ℂ) ^ w) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← Complex.exp_conj, map_mul,
    ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

private lemma Gammaℝ_conj (s : ℂ) :
    Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  have h1 : -(starRingEnd ℂ s) / 2 = starRingEnd ℂ (-s / 2) := by
    simp [map_div₀, map_neg, map_ofNat]
  have h2 : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by
    simp [map_div₀, map_ofNat]
  rw [Gammaℝ_def, Gammaℝ_def, h1, h2, cpow_ofReal_conj Real.pi_pos, Gamma_conj, map_mul]

private lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  have han1 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (xi (starRingEnd ℂ w))) Set.univ :=
    (show Differentiable ℂ (fun w => starRingEnd ℂ (xi (starRingEnd ℂ w))) from
      fun w => by simpa [Function.comp_def] using
        (differentiable_xi (starRingEnd ℂ w)).conj_conj).differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ xi Set.univ :=
    differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ
  have hev : (fun w => starRingEnd ℂ (xi (starRingEnd ℂ w))) =ᶠ[𝓝 (2 : ℂ)] xi := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by norm_num)] with w hw
    have hw' : 1 < w.re := hw
    have hc : 0 < (starRingEnd ℂ w).re := by simp; linarith
    have h1 : w ≠ 1 := fun h => by simp [h] at hw'
    have h1c : starRingEnd ℂ w ≠ 1 := fun h => h1 (by
      simpa using congrArg (starRingEnd ℂ) h)
    rw [xi_mul_zeta hc h1c, xi_mul_zeta (by linarith : 0 < w.re) h1, riemannZeta_conj,
      Gammaℝ_conj]
    simp
  have he := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ
    (Set.mem_univ 2) hev (Set.mem_univ s)
  simpa using congrArg (starRingEnd ℂ) he

private lemma xi_deriv_conj (s : ℂ) :
    deriv xi (starRingEnd ℂ s) = starRingEnd ℂ (deriv xi s) := by
  have h : (⇑(starRingEnd ℂ) ∘ xi ∘ ⇑(starRingEnd ℂ)) = xi := by
    funext z
    simp [Function.comp_def, xi_conj]
  have hd := (differentiable_xi s).hasDerivAt.conj_conj
  rw [h] at hd
  exact hd.deriv

private lemma xi_logDeriv_conj (s : ℂ) :
    logDeriv xi (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv xi s) := by
  rw [logDeriv_apply, logDeriv_apply, xi_deriv_conj, xi_conj, ← map_div₀]

private lemma xi_logDeriv_one_sub (s : ℂ) : logDeriv xi (1 - s) = -logDeriv xi s := by
  have hD : HasDerivAt (fun w : ℂ => 1 - w) (-1) s :=
    (hasDerivAt_id s).const_sub 1
  have he : xi ∘ (fun w : ℂ => 1 - w) = xi := funext xi_one_sub
  have key := logDeriv_comp (differentiable_xi (1 - s)) hD.differentiableAt
  rw [he, hD.deriv] at key
  simpa using (congrArg Neg.neg key).symm

private lemma xi_logDeriv_reflect (x y : ℝ) :
    logDeriv xi (1 - (x : ℂ) + y * I) =
      -starRingEnd ℂ (logDeriv xi (x + y * I)) := by
  have he : (1 : ℂ) - starRingEnd ℂ (x + (y : ℂ) * I) = 1 - (x : ℂ) + y * I := by
    simp [Complex.ext_iff]
  rw [← he, xi_logDeriv_one_sub, xi_logDeriv_conj]

private lemma xi_horizontal_fold {t : ℝ} (hgood : ∀ x : ℝ, xi (x + t * I) ≠ 0) :
    (∫ x in (-1 : ℝ)..2, logDeriv xi (x + t * I)) =
      2 * I * ((∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + t * I)).im : ℂ) := by
  let F := logDeriv xi
  have hcont : Continuous fun x : ℝ => F (x + t * I) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ha := differentiable_xi.analyticAt ((x : ℂ) + (t : ℂ) * I)
    exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (t : ℂ) * I)
      (ha.deriv.continuousAt.div ha.continuousAt (hgood x)) (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 2)]
  have hleft : (∫ x in (-1 : ℝ)..(1 / 2), F (x + t * I)) =
      -starRingEnd ℂ (∫ x in (1 / 2 : ℝ)..2, F (x + t * I)) := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => F (x + t * I))
      (a := (1 / 2 : ℝ)) (b := 2) (1 : ℝ)
    norm_num at hsub
    rw [← hsub, ← intervalIntegral_conj, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    exact xi_logDeriv_reflect x t
  rw [hleft, neg_add_eq_sub, Complex.sub_conj]
  push_cast
  ring

private lemma xi_vertical_fold (t : ℝ) :
    (∫ y in (0 : ℝ)..t, logDeriv xi (-1 + y * I)) =
      -starRingEnd ℂ (∫ y in (0 : ℝ)..t, logDeriv xi (2 + y * I)) := by
  rw [← intervalIntegral_conj, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro y hy
  have h := xi_logDeriv_reflect 2 y
  norm_num at h
  exact h

private lemma xi_real_integral :
    (∫ x in (-1 : ℝ)..2, logDeriv xi (x : ℂ)) = 0 := by
  let f (x : ℝ) := logDeriv xi (x : ℂ)
  have hsym : (∫ x in (-1 : ℝ)..2, f (1 - x)) = ∫ x in (-1 : ℝ)..2, f x := by
    rw [integral_comp_sub_left] <;> norm_num
  have hneg : (∫ x in (-1 : ℝ)..2, f (1 - x)) = -(∫ x in (-1 : ℝ)..2, f x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [f]
    push_cast
    exact xi_logDeriv_one_sub _
  change (∫ x in (-1 : ℝ)..2, f x) = 0
  have hh := hsym.symm.trans hneg
  linear_combination hh / 2

theorem upper_rectangle_fold {t : ℝ}
    (hgood : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) :
    RectangleIntegral' (logDeriv xi) (-1) (2 + t * I) =
      (((∫ y in (0 : ℝ)..t, logDeriv xi (2 + y * I)).re -
        (∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + t * I)).im) / Real.pi : ℝ) := by
  have hh (x : ℝ) : xi (x + t * I) ≠ 0 := fun h =>
    hgood _ (xi_zero_iff.mp h).1 (by simp)
  simp only [RectangleIntegral, HIntegral, VIntegral, neg_re, one_re, neg_im, one_im,
    neg_zero, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    zero_mul, zero_add, add_zero, sub_zero, mul_one, re_ofNat, im_ofNat, ofReal_neg,
    ofReal_one, ofReal_ofNat, smul_eq_mul]
  simp only [ofReal_zero, zero_mul, add_zero]
  rw [xi_real_integral, xi_horizontal_fold hh, xi_vertical_fold]
  let A := ∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + t * I)
  let B := ∫ y in (0 : ℝ)..t, logDeriv xi (2 + y * I)
  change 1 / (2 * (Real.pi : ℂ) * I) *
    (0 - 2 * I * (A.im : ℂ) + I * B - I * -starRingEnd ℂ B) =
      (((B.re - A.im) / Real.pi : ℝ) : ℂ)
  have he : 0 - 2 * I * (A.im : ℂ) + I * B - I * -starRingEnd ℂ B =
      I * (B + starRingEnd ℂ B) - 2 * I * (A.im : ℂ) := by ring
  rw [he, Complex.add_conj]
  push_cast
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

end

end FiroozbakhtContour

/-! A continuous logarithm of gamma on the right half-plane. -/

-- Credit: @bigdegenenergy
-- Gudermann sums and Stirling limits adapted from DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.

namespace FiroozbakhtGammaGlobal

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

noncomputable section

private def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

private lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]

private def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1
private def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))

private lemma slit {w : ℂ} (hw : 0 < w.re) {u : ℝ} (hu : 0 ≤ u) : w + (u : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  simpa using add_pos_of_pos_of_nonneg hw hu

private lemma ne0 {w : ℂ} (hw : 0 < w.re) {u : ℝ} (hu : 0 ≤ u) : w + (u : ℂ) ≠ 0 :=
  slitPlane_ne_zero (slit hw hu)

private def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

private lemma hasDerivAt_prim {w : ℂ} (hw : 0 < w.re) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw hu
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw hu)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

private lemma hT_eq_integral {w : ℂ} (hw : 0 < w.re) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  have hc : ContinuousOn (fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3) (uIcc 0 1) := by
    refine ContinuousOn.div (by unfold B3; push_cast; fun_prop) (by fun_prop) ?_
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact pow_ne_zero 3 (ne0 hw hu.1)
  rw [integral_eq_sub_of_hasDerivAt (fun u hu => hasDerivAt_prim hw
    ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu).1)) (ContinuousOn.intervalIntegrable hc)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw (le_refl (0 : ℝ))
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

private lemma hT_bound {w : ℂ} (hw : 0 < w.re) :
    ‖hT w‖ ≤ 1 / w.re ^ 3 := by
  rw [hT_eq_integral hw, norm_mul]
  have hI : ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / w.re ^ 3 := by
    have hh : ∀ u ∈ uIcc (0 : ℝ) 1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / w.re ^ 3 := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hB := abs_B3_le hu.1 hu.2
      have hx : w.re ≤ ‖w + (u : ℂ)‖ := by
        have hR := Complex.re_le_norm (w + (u : ℂ))
        simp only [add_re, ofReal_re] at hR
        linarith [hu.1]
      gcongr
      linarith
    have h := norm_integral_le_of_norm_le_const (fun u hu => hh u (uIoc_subset_uIcc hu))
    simpa using h
  have hscale : ‖(-(1/3) : ℂ)‖ ≤ 1 := by
    norm_num [norm_div]
  exact (mul_le_mul hscale hI (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma hT_continuousAt {z : ℂ} (hz : 0 < z.re) : ContinuousAt hT z := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz (le_refl (0 : ℝ))
  have hz1 : z + 1 ≠ 0 := by simpa using ne0 hz (zero_le_one : (0 : ℝ) ≤ 1)
  have c0 := (Complex.hasDerivAt_log
    (show z ∈ slitPlane by simpa using slit hz (le_refl (0 : ℝ)))).continuousAt
  have c1 := (Complex.hasDerivAt_log
    (show z + 1 ∈ slitPlane by simpa using slit hz (zero_le_one : (0 : ℝ) ≤ 1))).continuousAt.comp
    (f := fun w : ℂ => w + 1) (by fun_prop)
  have ht0 : ContinuousAt (fun w : ℂ => 1 / (12 * w)) z :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hz0)
  have ht1 : ContinuousAt (fun w : ℂ => 1 / (12 * (w + 1))) z :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hz1)
  unfold hT gT
  exact (((continuousAt_id.add continuousAt_const).mul (c1.sub c0)).sub
    continuousAt_const).sub (ht0.sub ht1)

private lemma hT_dom {a : ℝ} (ha : 0 < a) :
    ∃ bound : ℕ → ℝ, Summable bound ∧
      ∀ (n : ℕ) (z : ℂ), a ≤ z.re → ‖hT (z + n)‖ ≤ bound n := by
  let d := min a 1
  have hd : 0 < d := lt_min ha zero_lt_one
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
    have hh := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 by norm_num))
    simpa [Real.rpow_natCast, one_div, Nat.cast_succ, Function.comp_def] using
      (hh.comp_injective Nat.succ_injective)
  refine ⟨fun n => (1 / d ^ 3) * (1 / ((n : ℝ) + 1) ^ 3), hsum.mul_left _, ?_⟩
  intro n z hz
  have hk : d * ((n : ℝ) + 1) ≤ (z + n).re := by
    simp only [add_re, natCast_re]
    nlinarith [min_le_left a (1 : ℝ), min_le_right a (1 : ℝ),
      mul_nonneg (sub_nonneg.mpr (min_le_right a (1 : ℝ))) (Nat.cast_nonneg (α := ℝ) n)]
  have hp : 0 < (z + n).re := (by positivity : 0 < d * ((n : ℝ) + 1)).trans_le hk
  refine (hT_bound hp).trans ?_
  calc
    _ ≤ 1 / (d * ((n : ℝ) + 1)) ^ 3 := by gcongr
    _ = _ := by dsimp; rw [mul_pow, one_div_mul_one_div]

private lemma summable_hT {z : ℂ} (hz : 0 < z.re) :
    Summable fun n : ℕ => hT (z + n) := by
  obtain ⟨b, hb, hdom⟩ := hT_dom hz
  exact (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hdom n z le_rfl) hb).of_norm

private def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)

private lemma continuousAt_theta {z : ℂ} (hz : 0 < z.re) : ContinuousAt theta z := by
  let a : ℝ := z.re / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let S : Set ℂ := {w | a ≤ w.re}
  obtain ⟨b, hb, hdom⟩ := hT_dom ha
  have hc : ContinuousOn (fun w : ℂ => ∑' n : ℕ, hT (w + n)) S := by
    apply continuousOn_tsum _ hb hdom
    intro n w hw
    have hw' : a ≤ w.re := hw
    exact ((hT_continuousAt (show 0 < (w + (n : ℂ)).re by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])).comp
        (f := fun w : ℂ => w + n) (by fun_prop)).continuousWithinAt
  have hS : S ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show z ∈ {w : ℂ | a < w.re} from by dsimp [a]; linarith)) (fun w hw => (show a < w.re from hw).le)
  have hz0 : z ≠ 0 := by simpa using ne0 hz (le_refl (0 : ℝ))
  unfold theta
  exact (continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hz0)).add
    ((hc z (mem_of_mem_nhds hS)).continuousAt hS)

lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

lemma GammaSeq_eq_exp {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (Nat.factorial n) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz (Nat.cast_nonneg (α := ℝ) j)
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm

lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (Nat.factorial n) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * Real.pi) / 2)) := by
  have h := ((Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √Real.pi + 1 / 2 * Real.log 2 = Real.log (2 * Real.pi) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma tendsto_log_shift {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz (le_refl (0 : ℝ))
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul
      (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz (Nat.cast_nonneg (α := ℝ) n)
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

lemma tendsto_sum_gT {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz (Nat.cast_nonneg (α := ℝ) j)
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop
        (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := (hf.const_sub (1 / (12 * z))).add hS
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ)))
      - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ)))) + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm

/-- Stirling's formula with Gudermann remainder, valid for every `z` off the real axis. -/
theorem Gamma_eq_exp {z : ℂ} (hz : 0 < z.re) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (Nat.factorial n) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring


def gammaLog (z : ℂ) : ℂ :=
  (z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + theta z

theorem gammaLog_exp {z : ℂ} (hz : 0 < z.re) :
    exp (gammaLog z) = Gamma z := (Gamma_eq_exp hz).symm

theorem continuousAt_gammaLog {z : ℂ} (hz : 0 < z.re) : ContinuousAt gammaLog z := by
  have hlog := (Complex.hasDerivAt_log
    (show z ∈ slitPlane by simpa using slit hz (le_refl (0 : ℝ)))).continuousAt
  unfold gammaLog
  exact (((((continuousAt_id.sub continuousAt_const).mul hlog).sub continuousAt_id).add
    continuousAt_const).add (continuousAt_theta hz))

theorem eulerLog_im_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ =>
      (z * (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), log (z + j)).im)
      atTop (𝓝 (gammaLog z).im) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (Nat.factorial n) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have he :
      (z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z =
        gammaLog z := by unfold gammaLog; ring
  rw [he] at hE
  refine ((continuous_im.tendsto _).comp hE).congr (fun n => ?_)
  simp only [Function.comp_def, sum_log_eq, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    Complex.natCast_im, Complex.im_sum, Complex.mul_im]
  simp [Complex.log_re, Complex.norm_natCast] <;> ring

theorem gammaLog_one_im : (gammaLog 1).im = 0 := by
  have hsum := summable_hT (z := 1) (by norm_num)
  unfold gammaLog theta
  simp only [Complex.add_im]
  rw [Complex.im_tsum hsum]
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.log_one, mul_zero,
    Complex.zero_im, Complex.one_im, Complex.div_ofNat_im, zero_div, sub_zero, zero_add]
  have hh (n : ℕ) : (hT (1 + (n : ℂ))).im = 0 := by
    have hcast : 1 + (n : ℂ) = ((1 + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    unfold hT gT
    rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity)]
    simp [Complex.div_im]
  simp [hh]

end

end FiroozbakhtGammaGlobal

/-! The phase of Euler's finite gamma products and of their limit. -/

-- Credit: @bigdegenenergy

namespace FiroozbakhtGamma

open Complex Set Filter
open scoped Topology

noncomputable section

theorem hasDerivAt_log_lift {g L : ℂ → ℂ} {s g' : ℂ}
    (hL : ContinuousAt L s) (hg : HasDerivAt g g' s)
    (h : (Complex.exp ∘ L) =ᶠ[𝓝 s] g) :
    HasDerivAt L (g' / g s) s := by
  have hs : Complex.exp (L s) = g s := h.self_of_nhds
  have hg0 : g s ≠ 0 := hs ▸ exp_ne_zero _
  let F (w : ℂ) := g w / g s
  have hF : F s = 1 := div_self hg0
  have hslit : F s ∈ slitPlane := by rw [hF]; simp
  have hd := ((hg.div_const (g s)).clog hslit).const_add (L s)
  have he : (fun w => L s + Complex.log (F w)) =ᶠ[𝓝 s] L := by
    have hcl : ContinuousAt (fun w => (L w - L s).im) s :=
      Complex.continuous_im.continuousAt.comp (hL.sub continuousAt_const)
    have hsmall : ∀ᶠ w in 𝓝 s, (L w - L s).im ∈ Ioo (-Real.pi) Real.pi := by
      apply hcl.eventually
      apply isOpen_Ioo.mem_nhds
      simp [Real.pi_pos]
    filter_upwards [h, hsmall] with w hw hs'
    dsimp [Function.comp_def] at hw
    have hEq : F w = Complex.exp (L w - L s) := by
      unfold F
      rw [Complex.exp_sub, hs, hw]
    rw [hEq, Complex.log_exp hs'.1 hs'.2.le]
    ring
  have hd' : HasDerivAt (fun w => L s + Complex.log (F w))
      (g' / g s / F s) s := hd
  rw [hF, div_one] at hd'
  exact hd'.congr_of_eventuallyEq he.symm

end

end FiroozbakhtGamma

/-! The logarithmic derivative on the right side of the zeta contour. -/

-- Credit: @bigdegenenergy
-- Bounds adapted from the two sibling proofs for joint integrability and the log-zeta tail.

namespace FiroozbakhtZetaRight

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval ArithmeticFunction

noncomputable section

def zetaLog : ℂ → ℂ := LSeries (fun (n : ℕ) => (Λ n / Real.log n : ℂ))

private lemma norm_logDeriv_zeta_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖logDeriv riemannZeta s‖ ≤ C * Real.exp ((2 - s.re) * Real.log 2) := by
  let g (n : ℕ) := Λ (n + 2) * ((n : ℝ) + 2) ^ (-(2 : ℝ))
  let C := ∑' n, g n
  have hg : Summable g := by
    have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    have hsn := hs.norm.comp_injective (show Function.Injective (fun n : ℕ => n + 2) from
      fun _ _ h => Nat.add_right_cancel h)
    apply hsn.congr
    intro n
    simp only [Function.comp_apply, LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0)]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Complex.cpow_two, norm_pow, Complex.norm_natCast]
    simp [g, Nat.cast_add, div_eq_mul_inv]
  refine ⟨C, tsum_nonneg (fun _ => by dsimp [g]; positivity), ?_⟩
  intro s hs
  let c := Real.exp ((2 - s.re) * Real.log 2)
  let f (n : ℕ) : ℂ := (Λ (n + 2) : ℂ) / ((n : ℂ) + 2) ^ s
  have h1 : 1 < s.re := by linarith
  have hsg := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  rw [neg_div, ← logDeriv_apply] at hsg
  rw [← norm_neg, ← hsg, LSeries_def₀ (by simp)]
  have hS : Summable (fun n : ℕ => (Λ n : ℂ) / (n : ℂ) ^ s) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt h1
    exact h.congr (by intro n; by_cases h0 : n = 0 <;> simp [h0, LSeries.term_of_ne_zero])
  have hF : Summable f := by
    simpa [f, Nat.cast_add] using (summable_nat_add_iff 2).mpr hS
  rw [hS.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hS).tsum_eq_zero_add]
  have hz : (Λ 0 : ℝ) = 0 := by simp
  simp only [hz, ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_div,
    zero_add, show ∀ n : ℕ, n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
  change ‖∑' n, f n‖ ≤ C * c
  have hle (n : ℕ) : ‖f n‖ ≤ c * g n := by
    let x : ℝ := n + 2
    have hx : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx0 : 0 < x := by linarith
    have hb : x ^ (2 - s.re) ≤ c := by
      dsimp [c]
      rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
      simpa only [mul_comm (Real.log 2)] using
        mul_le_mul_of_nonpos_right (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx) (by linarith : 2 - s.re ≤ 0)
    have hz : ((n : ℂ) + 2) = (x : ℂ) := by simp [x]
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hz,
      norm_cpow_eq_rpow_re_of_nonneg hx0.le (by linarith)]
    calc
      _ = x ^ (2 - s.re) * g n := by
        change Λ (n + 2) / x ^ s.re = x ^ (2 - s.re) * (Λ (n + 2) * x ^ (-(2 : ℝ)))
        rw [mul_left_comm, ← Real.rpow_add hx0, show 2 - s.re + -(2 : ℝ) = -s.re by ring,
          Real.rpow_neg hx0.le, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by dsimp [g]; positivity)
  have hcg := hg.mul_left c
  have hfnorm : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hle hcg
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' n, c * g n := hfnorm.tsum_le_tsum hle hcg
    _ = _ := by rw [tsum_mul_left, mul_comm c C]

private lemma sum_inverse_square :
    (∑' n : ℕ, ((n : ℝ) + 2) ^ (-(2 : ℝ))) ≤ 2 / 3 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 : ℕ)) := by
    have h' := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective
      (f := fun n : ℕ => 1 / (n : ℂ) ^ (2 : ℂ)) Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ, Complex.cpow_two] using h'
  have h : (Real.pi : ℂ) ^ (2 : ℕ) / 6 =
      ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (2 : ℕ) := by
    simpa only [riemannZeta_two, Complex.cpow_two] using zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hshift := (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add] at h
  have hreal := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_tsum hshift] at hreal
  have hn (n : ℕ) :
      (1 / (↑(n + 1) + 1 : ℂ) ^ (2 : ℕ)).re = ((n : ℝ) + 2) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    push_cast
    rw [add_assoc]
    have hc : (n : ℂ) + (1 + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re,
      one_div]
  simp_rw [hn] at hreal
  norm_num [← Complex.ofReal_pow, ← Complex.ofReal_div] at hreal
  have heq : (∑' n : ℕ, ((n : ℝ) + 2) ^ (-(2 : ℝ))) = Real.pi ^ 2 / 6 - 1 := by
    have hterm (n : ℕ) : ((n : ℝ) + 2) ^ (-(2 : ℝ)) = (((n : ℝ) + 2)^2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    simp_rw [hterm]
    linarith only [hreal]
  rw [heq]
  nlinarith [Real.pi_pos, Real.pi_lt_d2,
    mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_lt_d2.le)]

private lemma norm_zetaLog {s : ℂ} (hs : 2 ≤ s.re) :
    ‖zetaLog s‖ ≤ (2 / 3) * Real.exp ((2 - s.re) * Real.log 2) := by
  have h1 : 1 < s.re := by linarith
  rw [zetaLog, LSeries_def₀ (by simp)]
  let f (n : ℕ) : ℂ := (Λ (n + 2) / Real.log (n + 2) : ℂ) / ((n : ℂ) + 2) ^ s
  let g (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ (-(2 : ℝ))
  let c : ℝ := Real.exp ((2 - s.re) * Real.log 2)
  have hg : Summable g := by
    have hh := (Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).comp_injective
      (f := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) (show Function.Injective (fun n : ℕ => n + 2) from fun _ _ h => Nat.add_right_cancel h)
    simpa [g, Function.comp_def, Nat.cast_add] using hh
  have hb (n : ℕ) : ‖f n‖ ≤ c * g n := by
    let x : ℝ := (n : ℝ) + 2
    have hx : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hxp : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hvm : Λ (n + 2) ≤ Real.log x := by
      simpa [x, Nat.cast_add] using (ArithmeticFunction.vonMangoldt_le_log (n := n + 2))
    have hg0 : 0 ≤ g n := by dsimp [g]; positivity
    have hpow : x ^ (2 - s.re) ≤ c := by
      dsimp [c]
      rw [Real.rpow_def_of_pos hxp, Real.exp_le_exp]
      simpa only [mul_comm (Real.log 2)] using
        mul_le_mul_of_nonpos_right (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx) (by linarith : 2 - s.re ≤ 0)
    have hm : ‖(Λ (n + 2) / Real.log (n + 2) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact (div_le_one hlog).mpr hvm
    have hden : ‖((n : ℂ) + 2) ^ s‖ = x ^ s.re := by
      rw [show (n : ℂ) + 2 = (x : ℂ) by simp [x],
        Complex.norm_cpow_eq_rpow_re_of_nonneg hxp.le (by linarith)]
    calc
      ‖f n‖ ≤ 1 / x ^ s.re := by
        dsimp [f]
        rw [norm_div, hden]
        exact div_le_div_of_nonneg_right hm (by positivity)
      _ = x ^ (2 - s.re) * g n := by
        change 1 / x ^ s.re = x ^ (2 - s.re) * x ^ (-(2 : ℝ))
        rw [← Real.rpow_add hxp, show 2 - s.re + -(2 : ℝ) = -s.re by ring,
          Real.rpow_neg hxp.le, one_div]
      _ ≤ c * g n := mul_le_mul_of_nonneg_right hpow hg0
  have hcg : Summable (fun n => c * g n) := hg.mul_left c
  have hfnorm : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hb hcg
  have hf := hfnorm.of_norm
  have hfull : Summable (fun n : ℕ => (Λ n / Real.log n : ℂ) / (n : ℂ) ^ s) := by
    apply (summable_nat_add_iff 2).mp
    simpa [f, Nat.cast_add] using hf
  rw [hfull.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hfull).tsum_eq_zero_add]
  have hz : (Λ 0 : ℝ) = 0 := by simp
  have ho : (Λ 1 : ℝ) = 0 := by simp
  simp only [hz, ho, Complex.ofReal_zero, zero_div, zero_add]
  simp only [show ∀ n : ℕ, n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
  change ‖∑' n, f n‖ ≤ (2 / 3) * c
  calc
    ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' n, c * g n := hfnorm.tsum_le_tsum hb hcg
    _ = c * ∑' n, g n := tsum_mul_left
    _ ≤ (2 / 3) * c := by
      rw [mul_comm (2 / 3 : ℝ) c]
      exact mul_le_mul_of_nonneg_left sum_inverse_square (Real.exp_pos _).le


private lemma abscissa_zetaLog :
    LSeries.abscissaOfAbsConv (fun (n : ℕ) => (Λ n / Real.log n : ℂ)) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_le_const
  refine ⟨1, fun n hn => ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  have hn2 : 1 < n := by omega
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact (div_le_one (Real.log_pos (by exact_mod_cast hn2))).mpr
    ArithmeticFunction.vonMangoldt_le_log

private lemma hasDerivAt_zetaLog {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt zetaLog (logDeriv riemannZeta s) s := by
  have hlt : LSeries.abscissaOfAbsConv (fun (n : ℕ) => (Λ n / Real.log n : ℂ)) < s.re :=
    abscissa_zetaLog.trans_lt (by exact_mod_cast hs)
  have hd : DifferentiableAt ℂ zetaLog s := (LSeries_hasDerivAt hlt).differentiableAt
  have he : (fun w => exp (zetaLog w)) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 1 < w.re} from hs)] with w hw
    exact riemannZeta_eq_exp_LSeries hw
  have hdζ := hd.hasDerivAt.cexp.congr_of_eventuallyEq he.symm
  have hz0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have ht : deriv riemannZeta s = riemannZeta s * deriv zetaLog s := by
    rw [hdζ.deriv, show exp (zetaLog s) = riemannZeta s from riemannZeta_eq_exp_LSeries hs]
  rw [logDeriv_apply, ht, mul_comm (riemannZeta s), mul_div_cancel_right₀ _ hz0]
  exact hd.hasDerivAt

private lemma zetaLog_two_im : (zetaLog 2).im = 0 := by
  have h := norm_zetaLog (s := 2) (by norm_num)
  norm_num at h
  have him := Complex.abs_im_le_norm (zetaLog 2)
  obtain ⟨hl, hu⟩ := abs_le.mp (him.trans h)
  have hl' : -Real.pi < (zetaLog 2).im := by linarith [Real.pi_gt_three]
  have hu' : (zetaLog 2).im ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hexp : exp (zetaLog 2) = riemannZeta 2 :=
    riemannZeta_eq_exp_LSeries (by norm_num : 1 < (2 : ℂ).re)
  rw [← Complex.log_exp hl' hu', hexp,
    riemannZeta_two, Complex.log_im, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, Complex.arg_ofReal_of_nonneg (by positivity)]

private lemma zetaLog_vertical (t : ℝ) :
    (∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (2 + (y : ℂ) * I)).re) =
      (zetaLog (2 + (t : ℂ) * I)).im := by
  have hd (y : ℝ) :
      HasDerivAt (fun v : ℝ => (zetaLog (2 + (v : ℂ) * I)).im)
        (logDeriv riemannZeta (2 + (y : ℂ) * I)).re y := by
    have hp : HasDerivAt (fun u : ℂ => 2 + u * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (2 : ℂ)
    have h := (hasDerivAt_zetaLog (s := 2 + (y : ℂ) * I) (by norm_num)).comp (h := fun u : ℂ => 2 + u * I) (y : ℂ) hp
    simpa only [Complex.imCLM_apply, Complex.mul_I_im, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h.comp_ofReal
  have hc : Continuous (fun y : ℝ => (logDeriv riemannZeta (2 + (y : ℂ) * I)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let s : ℂ := 2 + (y : ℂ) * I
    have han := analyticOn_riemannZeta s (by
      intro he
      have he' := congrArg Complex.re he
      norm_num [s] at he')
    have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num [s])
    exact continuous_re.continuousAt.comp (ContinuousAt.comp
      (f := fun y : ℝ => 2 + (y : ℂ) * I)
      (han.deriv.continuousAt.div han.continuousAt hne) (by fun_prop))
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable 0 t)]
  simp [zetaLog_two_im]

private lemma exp_major_integrable (C : ℝ) :
    IntegrableOn (fun x : ℝ => C * Real.exp ((2-x) * Real.log 2)) (Ioi 2) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -Real.log 2)
    (neg_lt_zero.mpr (Real.log_pos (by norm_num))) 2).const_mul
    (C * Real.exp (2 * Real.log 2))
  have he : (fun x : ℝ => C * Real.exp ((2-x) * Real.log 2)) =
      fun x => (C * Real.exp (2 * Real.log 2)) * Real.exp (-Real.log 2 * x) := by
    funext x
    rw [show (2-x) * Real.log 2 = 2 * Real.log 2 + -Real.log 2 * x by ring,
      Real.exp_add]
    ring
  rw [he]
  exact hi

private lemma exp_major_tendsto (C : ℝ) :
    Tendsto (fun x : ℝ => C * Real.exp ((2-x) * Real.log 2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x - 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hm := ht.const_mul_atTop_of_neg (show -Real.log (2 : ℝ) < 0 from neg_lt_zero.mpr (Real.log_pos (by norm_num)))
  have hh := (Real.tendsto_exp_atBot.comp hm).const_mul C
  simpa only [mul_zero, Function.comp_def,
    show ∀ x : ℝ, -Real.log 2 * (x - 2) = (2-x) * Real.log 2 by intro x; ring] using hh

private lemma zetaLog_horizontal (t : ℝ) :
    (∫ x in Ioi (2 : ℝ), -(logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).im) =
      (zetaLog (2 + (t : ℂ) * I)).im := by
  let F (x : ℝ) := (zetaLog ((x : ℂ) + (t : ℂ) * I)).im
  let g (x : ℝ) := (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).im
  have hd (x : ℝ) (hx : x ∈ Ici 2) : HasDerivAt F (g x) x := by
    have hxp : 1 < x := by have := hx.out; linarith
    have hp : HasDerivAt (fun u : ℂ => u + (t : ℂ) * I) 1 (x : ℂ) :=
      (hasDerivAt_id _).add_const _
    have h := (hasDerivAt_zetaLog (s := (x : ℂ) + t * I) (by simpa using hxp)).comp (h := fun u : ℂ => u + (t : ℂ) * I) (x : ℂ) hp
    simpa only [F, g, Complex.imCLM_apply, mul_one, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal
  have hζ : Measurable riemannZeta := by
    apply measurable_of_measurable_on_compl_singleton (a := 1)
    exact (continuousOn_iff_continuous_domRestrict.mp
      differentiableOn_riemannZeta.continuousOn).measurable
  have hlog : Measurable (logDeriv riemannZeta) :=
    (measurable_deriv riemannZeta).div hζ
  have hm : Measurable g := Complex.continuous_im.measurable.comp (hlog.comp
    (by fun_prop : Measurable fun x : ℝ => (x : ℂ) + (t : ℂ) * I))
  obtain ⟨C, hC, hbound⟩ := norm_logDeriv_zeta_tail
  have hi : IntegrableOn g (Ioi (2 : ℝ)) := by
    apply (exp_major_integrable C).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2 : ℝ)))] with x hx
    have h := hbound ((x : ℂ) + (t : ℂ) * I) (by simpa using hx.le)
    exact (Complex.abs_im_le_norm _).trans (by simpa using h)
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (exp_major_tendsto (2 / 3))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h := norm_zetaLog (s := (x : ℂ) + (t : ℂ) * I) (by simpa using hx)
    exact (Complex.abs_im_le_norm _).trans (by simpa using h)
  change (∫ x in Ioi (2 : ℝ), -g x) = F 2
  rw [MeasureTheory.integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim, zero_sub, neg_neg]

theorem zeta_right (t : ℝ) :
    (∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (2 + (y : ℂ) * I)).re) =
      ∫ x in Ioi (2 : ℝ), -(logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).im :=
  (zetaLog_vertical t).trans (zetaLog_horizontal t).symm

end

end FiroozbakhtZetaRight

namespace FiroozbakhtContour

open _root_.Complex _root_.Set Filter MeasureTheory intervalIntegral
open scoped Interval Topology

noncomputable section

private def polyGamma (s : ℂ) : ℂ := s * (s - 1) * Gammaℝ s

private def polyGammaLog (s : ℂ) : ℂ :=
  log s + log (s - 1) + FiroozbakhtGammaGlobal.gammaLog (s / 2) -
    (s / 2) * (Real.log Real.pi : ℂ)

private lemma polyGamma_ne_zero {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    polyGamma s ≠ 0 := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos hs)

private lemma polyGamma_analyticAt {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ polyGamma s := by
  have hG : AnalyticAt ℂ Gammaℝ s := by
    have hpow : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
      have hh : AnalyticAt ℂ (fun z : ℂ => -(z / 2)) s := by fun_prop
      have he : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) =
          fun z : ℂ => exp (log (Real.pi : ℂ) * -(z / 2)) := by
        funext z
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
        congr 1
        ring
      rw [he]
      exact (analyticAt_const.mul hh).cexp
    have hγ : AnalyticAt ℂ Gamma (s / 2) := by
      apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
      · intro w hw
        exact (Complex.differentiableAt_Gamma w (fun n hn => by
          have he := congrArg Complex.re hn
          simp at he
          have h : 0 < w.re := hw
          linarith [Nat.cast_nonneg (α := ℝ) n])).differentiableWithinAt
      · apply (isOpen_lt continuous_const continuous_re).mem_nhds
        simpa using (show 0 < s.re / 2 by positivity)
    exact hpow.mul (hγ.comp (f := fun w : ℂ => w / 2) (by fun_prop))
  exact (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG

private lemma polyGammaLog_exp {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    exp (polyGammaLog s) = polyGamma s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hr : 0 < (s / 2).re := by simp; positivity
  have hp : (Real.pi : ℂ) ^ (-s / 2) = (exp (s / 2 * (Real.log Real.pi : ℂ)))⁻¹ := by
    rw [← exp_neg, cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le]
    congr 1
    ring
  rw [polyGammaLog, exp_sub, exp_add, exp_add, exp_log h0, exp_log (sub_ne_zero.mpr hs1),
    FiroozbakhtGammaGlobal.gammaLog_exp hr, polyGamma, Gammaℝ_def, hp, div_eq_mul_inv]
  ring

private lemma polyGammaLog_deriv {s : ℂ} (hs : 0 < s.re) (hslit : s - 1 ∈ slitPlane) :
    HasDerivAt polyGammaLog (logDeriv polyGamma s) s := by
  have hs1 : s ≠ 1 := fun h => slitPlane_ne_zero hslit (sub_eq_zero.mpr h)
  have h0 : s ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hs)
  have hr : 0 < (s / 2).re := by simp; positivity
  have hc : ContinuousAt polyGammaLog s := by
    unfold polyGammaLog
    exact (((Complex.hasDerivAt_log h0).continuousAt.add ((Complex.hasDerivAt_log hslit).continuousAt.comp
      (f := fun s : ℂ => s - 1) (by fun_prop))).add
        ((FiroozbakhtGammaGlobal.continuousAt_gammaLog hr).comp
          (f := fun w : ℂ => w / 2) (by fun_prop))).sub (by fun_prop)
  have hev : (exp ∘ polyGammaLog) =ᶠ[𝓝 s] polyGamma := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 0 < w.re} from hs), eventually_ne_nhds hs1] with w hw h1
    exact polyGammaLog_exp hw h1
  exact FiroozbakhtGamma.hasDerivAt_log_lift hc
    (polyGamma_analyticAt hs).differentiableAt.hasDerivAt hev

private lemma polyGammaLog_two : (polyGammaLog 2).im = 0 := by
  have hlog : (log (2 : ℂ)).im = 0 := by
    rw [log_im, ← Complex.ofReal_ofNat, Complex.arg_ofReal_of_nonneg (by norm_num)]
  norm_num [polyGammaLog, hlog, FiroozbakhtGammaGlobal.gammaLog_one_im]

private lemma polyGammaLog_top {t : ℝ} (ht : 0 < t) :
    (polyGammaLog (1 / 2 + (t : ℂ) * I)).im =
      Real.pi + (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
        t / 2 * Real.log Real.pi := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  have him : s.im = t := by simp [s]
  have hsc : s - 1 = -starRingEnd ℂ s := by
    apply Complex.ext <;> norm_num [s]
  have hnot : s.arg ≠ Real.pi := by
    intro he
    have h := Complex.sin_arg s
    rw [he, Real.sin_pi, him] at h
    have hne : s ≠ 0 := fun h => by simp [h] at him; linarith
    exact (div_ne_zero ht.ne' (norm_ne_zero_iff.mpr hne)) h.symm
  have hh : (s - 1).arg = -s.arg + Real.pi := by
    rw [hsc, Complex.arg_neg_eq_arg_add_pi_of_im_neg
      (by rw [Complex.conj_im, him]; linarith), Complex.arg_conj, if_neg hnot]
  change (polyGammaLog s).im = _
  have he : s / 2 = 1 / 4 + ((t / 2 : ℝ) : ℂ) * I := by
    dsimp [s]
    push_cast
    ring
  have hpi : (s / 2 * (Real.log Real.pi : ℂ)).im = t / 2 * Real.log Real.pi := by
    simp [Complex.mul_im, him]
  simp only [polyGammaLog, Complex.sub_im, Complex.add_im, Complex.log_im, hh, hpi]
  rw [he]
  ring

private lemma logDeriv_xi_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv xi s = logDeriv polyGamma s + logDeriv riemannZeta s := by
  have he : xi =ᶠ[𝓝 s] polyGamma * riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 0 < w.re} from hs), eventually_ne_nhds hs1] with w hw h1
    exact xi_mul_zeta hw h1
  rw [(logDeriv_congr_nhds he).self_of_nhds]
  change logDeriv (fun w => polyGamma w * riemannZeta w) s = _
  exact logDeriv_mul _ (polyGamma_ne_zero hs hs1) hζ
    (polyGamma_analyticAt hs).differentiableAt (differentiableAt_riemannZeta hs1)

private lemma zeta_tail_integrable (t : ℝ) :
    IntegrableOn (fun x : ℝ => -(logDeriv riemannZeta ((x : ℂ) + t * I)).im) (Ioi 2) := by
  have hζ : Measurable riemannZeta := by
    apply measurable_of_measurable_on_compl_singleton (a := 1)
    exact (continuousOn_iff_continuous_domRestrict.mp
      differentiableOn_riemannZeta.continuousOn).measurable
  have hlog : Measurable (logDeriv riemannZeta) := (measurable_deriv riemannZeta).div hζ
  have hm : Measurable (fun x : ℝ => -(logDeriv riemannZeta ((x : ℂ) + t * I)).im) :=
    (Complex.continuous_im.measurable.comp (hlog.comp
      (by fun_prop : Measurable fun x : ℝ => (x : ℂ) + (t : ℂ) * I))).neg
  obtain ⟨C, _, hbound⟩ := FiroozbakhtZetaRight.norm_logDeriv_zeta_tail
  apply (FiroozbakhtZetaRight.exp_major_integrable C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2 : ℝ)))] with x hx
  have h := hbound ((x : ℂ) + (t : ℂ) * I) (by simpa using hx.le)
  simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm _).trans h

private lemma integral_contour_zeta {t : ℝ} (ht : 0 < t)
    (hgood : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) :
    RectangleIntegral' (logDeriv xi) (-1) (2 + t * I) =
      ((1 + ((∫ x in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta ((x : ℂ) + t * I)).im) +
        (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
        t / 2 * Real.log Real.pi) / Real.pi : ℝ) : ℂ) := by
  let X (x : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I
  let Y (y : ℝ) : ℂ := 2 + (y : ℂ) * I
  let A := uIcc (1 / 2 : ℝ) 2
  let B := uIcc (0 : ℝ) t
  have hA (x : ℝ) (hx : x ∈ A) : 0 < (X x).re ∧ X x - 1 ∈ slitPlane ∧
      riemannZeta (X x) ≠ 0 := by
    have hx' : x ∈ uIcc (1 / 2 : ℝ) 2 := hx
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx'
    have hx1 := hx'.1
    exact ⟨by simp [X]; linarith, mem_slitPlane_iff.mpr (Or.inr (by simpa [X] using ht.ne')),
      fun hz => hgood (X x) hz (by simp [X])⟩
  have hB (y : ℝ) : 0 < (Y y).re ∧ Y y - 1 ∈ slitPlane ∧ riemannZeta (Y y) ≠ 0 := by
    exact ⟨by simp [Y], mem_slitPlane_iff.mpr (Or.inl (by simp [Y])),
      riemannZeta_ne_zero_of_one_le_re (by simp [Y])⟩
  have hXA : ∀ x ∈ A, X x ≠ 1 := fun x hx h => slitPlane_ne_zero (hA x hx).2.1 (sub_eq_zero.mpr h)
  have hYB : ∀ y : ℝ, Y y ≠ 1 := fun y h => slitPlane_ne_zero (hB y).2.1 (sub_eq_zero.mpr h)
  have hpolyA : ContinuousOn (fun x : ℝ => (logDeriv polyGamma (X x)).im) A := by
    intro x hx
    have ha := polyGamma_analyticAt (hA x hx).1
    exact (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (f := X)
      (ha.deriv.continuousAt.div ha.continuousAt (polyGamma_ne_zero (hA x hx).1 (hXA x hx)))
      (by unfold X; fun_prop))).continuousWithinAt
  have hpolyB : Continuous (fun y : ℝ => (logDeriv polyGamma (Y y)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ha := polyGamma_analyticAt (hB y).1
    exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := Y)
      (ha.deriv.continuousAt.div ha.continuousAt (polyGamma_ne_zero (hB y).1 (hYB y)))
      (by unfold Y; fun_prop))
  have hzetaA : ContinuousOn (fun x : ℝ => (logDeriv riemannZeta (X x)).im) A := by
    intro x hx
    have ha := analyticOn_riemannZeta (X x) (by simpa using hXA x hx)
    exact (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (f := X)
      (ha.deriv.continuousAt.div ha.continuousAt (hA x hx).2.2)
      (by unfold X; fun_prop))).continuousWithinAt
  have hzetaB : Continuous (fun y : ℝ => (logDeriv riemannZeta (Y y)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ha := analyticOn_riemannZeta (Y y) (by simpa using hYB y)
    exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := Y)
      (ha.deriv.continuousAt.div ha.continuousAt (hB y).2.2)
      (by unfold Y; fun_prop))
  have hAtop :
      (∫ x in (1 / 2 : ℝ)..2, (logDeriv xi (X x)).im) =
        (∫ x in (1 / 2 : ℝ)..2, (logDeriv polyGamma (X x)).im) +
        ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (X x)).im := by
    rw [← intervalIntegral.integral_add hpolyA.intervalIntegrable hzetaA.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [logDeriv_xi_eq (hA x hx).1 (hXA x hx) (hA x hx).2.2, Complex.add_im]
  have hBr :
      (∫ y in (0 : ℝ)..t, (logDeriv xi (Y y)).re) =
        (∫ y in (0 : ℝ)..t, (logDeriv polyGamma (Y y)).re) +
        ∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (Y y)).re := by
    rw [← intervalIntegral.integral_add (hpolyB.intervalIntegrable 0 t) (hzetaB.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [logDeriv_xi_eq (hB y).1 (hYB y) (hB y).2.2, Complex.add_re]
  have hAtopPoly :
      (∫ x in (1 / 2 : ℝ)..2, (logDeriv polyGamma (X x)).im) =
        (polyGammaLog (X 2)).im - (polyGammaLog (X (1 / 2))).im := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x => (polyGammaLog (X x)).im)
      (fun x hx => ?_) hpolyA.intervalIntegrable
    have hh : HasDerivAt (fun u : ℂ => u + (t : ℂ) * I) 1 (x : ℂ) :=
      (hasDerivAt_id _).add_const _
    have h := (polyGammaLog_deriv (hA x hx).1 (hA x hx).2.1).comp
      (h := fun u : ℂ => u + (t : ℂ) * I) (x : ℂ) hh
    simpa [X, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal
  have hBrPoly :
      (∫ y in (0 : ℝ)..t, (logDeriv polyGamma (Y y)).re) =
        (polyGammaLog (Y t)).im - (polyGammaLog (Y 0)).im := by
    refine integral_eq_sub_of_hasDerivAt (f := fun y => (polyGammaLog (Y y)).im)
      (fun y _ => ?_) (hpolyB.intervalIntegrable 0 t)
    have hh : HasDerivAt (fun u : ℂ => 2 + u * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (2 : ℂ)
    have h := (polyGammaLog_deriv (hB y).1 (hB y).2.1).comp
      (h := fun u : ℂ => 2 + u * I) (y : ℂ) hh
    simpa only [Y, Complex.imCLM_apply, Complex.mul_I_im, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h.comp_ofReal
  have hzetatail :
      (∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (Y y)).re) -
        (∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (X x)).im) =
        ∫ x in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta (X x)).im := by
    have he : Ioc (1 / 2 : ℝ) 2 ∪ Ioi 2 = Ioi (1 / 2 : ℝ) := by
      ext x
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (h | h)
        · exact h.1
        · linarith
      · intro hx
        exact (le_or_gt x 2).imp (fun h => ⟨hx, h⟩) id
    have hd : Disjoint (Ioc (1 / 2 : ℝ) 2) (Ioi 2) :=
      disjoint_left.mpr (fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂)
    have hi : IntegrableOn (fun x => -(logDeriv riemannZeta (X x)).im) (Ioc (1 / 2 : ℝ) 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hzetaA.intervalIntegrable.neg
    have ht' : IntegrableOn (fun x => -(logDeriv riemannZeta (X x)).im) (Ioi 2) :=
      zeta_tail_integrable t
    rw [← he, setIntegral_union hd measurableSet_Ioi hi ht', MeasureTheory.integral_neg,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    rw [FiroozbakhtZetaRight.zeta_right t]
    ring
  rw [upper_rectangle_fold hgood]
  have hAint : IntervalIntegrable (fun x => logDeriv xi (X x)) volume (1 / 2) 2 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have ha := differentiable_xi.analyticAt (X x)
    have hne : xi (X x) ≠ 0 := fun h => (hA x hx).2.2 (xi_zero_iff.mp h).1
    exact (ContinuousAt.comp (f := X) (ha.deriv.continuousAt.div ha.continuousAt hne)
      (by unfold X; fun_prop)).continuousWithinAt
  have hBint : IntervalIntegrable (fun y => logDeriv xi (Y y)) volume 0 t := by
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro y
    have ha := differentiable_xi.analyticAt (Y y)
    have hne : xi (Y y) ≠ 0 := fun h => (hB y).2.2 (xi_zero_iff.mp h).1
    exact ContinuousAt.comp (f := Y) (ha.deriv.continuousAt.div ha.continuousAt hne)
      (by unfold Y; fun_prop)
  have hre : (∫ y in (0 : ℝ)..t, logDeriv xi (Y y)).re =
      ∫ y in (0 : ℝ)..t, (logDeriv xi (Y y)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hBint).symm
  have him : (∫ x in (1 / 2 : ℝ)..2, logDeriv xi (X x)).im =
      ∫ x in (1 / 2 : ℝ)..2, (logDeriv xi (X x)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hAint).symm
  change ((((∫ y in (0 : ℝ)..t, logDeriv xi (Y y)).re -
        (∫ x in (1 / 2 : ℝ)..2, logDeriv xi (X x)).im) / Real.pi : ℝ) : ℂ) = _
  rw [hre, him, hBr, hAtop, hBrPoly, hAtopPoly]
  have he : Y t = X 2 := rfl
  have hzero : Y 0 = (2 : ℂ) := by simp [Y]
  rw [he, hzero, polyGammaLog_two]
  have htop : (polyGammaLog (X (1 / 2))).im =
      Real.pi + (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
        t / 2 * Real.log Real.pi := by
    have he' : X (1 / 2) = 1 / 2 + (t : ℂ) * I := by unfold X; push_cast <;> rfl
    rw [he', polyGammaLog_top ht]
  rw [htop]
  change _ = ((1 + ((∫ x in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta (X x)).im) +
    (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
    t / 2 * Real.log Real.pi) / Real.pi : ℝ) : ℂ)
  apply congrArg Complex.ofReal
  field_simp [Real.pi_ne_zero]
  linarith only [hzetatail]

end

end FiroozbakhtContour

open Filter

theorem omaChildProof2 : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro t ht hgood phase hphase
  have ht0 : 0 < t := by linarith
  let z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
  have hz : 0 < z.re := by norm_num [z]
  change Filter.Tendsto (fun n : ℕ =>
    (z * (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), Complex.log (z + j)).im)
      Filter.atTop (nhds phase) at hphase
  have hp := tendsto_nhds_unique hphase (FiroozbakhtGammaGlobal.eulerLog_im_limit hz)
  subst phase
  exact FiroozbakhtContour.integral_contour_zeta ht0 hgood


end

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
