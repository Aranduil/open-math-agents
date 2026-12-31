import OMAStatements.S_mo_309309

/-
Crux. Let f₊ and f₋ have constant coefficients 1 and -1, respectively.
For every s : unitInterval, z : ℂ and v : Fin 1 → ℝ, put
  w = exp ((s : ℝ) * π * I) * (z.im + v 0 * I)
and set Tₛ(z, v) = (z.re + w.re * I, fun _ => w.im).
For every t : ℝ, let Aₛ(z, t, v) apply Tₛ to (z, v) and preserve t.
Extend Aₛ and Tₛ to the one-point compactifications by fixing infinity.
Then H(s, x) = Tₛ(collapse 1 f₊ (Aₛ x)) is continuous on
unitInterval × OnePoint (Ambient 1). For every x : OnePoint (Ambient 1),
H(0, x) = collapse 1 f₊ x and H(1, x) = collapse 1 f₋ x.
For every s : unitInterval, H(s, OnePoint.infty) = OnePoint.infty.
-/

noncomputable section

open Topology OnePoint
open OMA.S_mo_309309

-- Properness makes the preimage of a compact set away from infinity compact.
private theorem continuous_extend {D X Y : Type*}
    [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {j : D → X} {f : D → Y} (hj : IsOpenEmbedding j) (hf : IsProperMap f) :
    Continuous (Function.extend j (fun d => (f d : OnePoint Y)) fun _ => ∞) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ d, j d = x
  · obtain ⟨d, rfl⟩ := hx
    rw [← hj.continuousAt_iff, Function.extend_comp hj.injective]
    exact (continuous_coe.comp hf.continuous).continuousAt
  · rw [ContinuousAt, Function.extend_apply' _ _ _ hx]
    refine hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    filter_upwards [((hf.isCompact_preimage hK.2).image hj.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨d, _, h⟩ => hx ⟨d, h⟩] with y hy
    by_cases h : ∃ d, j d = y
    · obtain ⟨d, rfl⟩ := h
      rw [hj.injective.extend_apply]
      exact .inl ⟨f d, fun h => hy ⟨d, h, rfl⟩, rfl⟩
    · exact .inr (Function.extend_apply' _ _ _ h)

private theorem continuous_family {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {f : ℝ → X → X} (hf : Continuous fun x : ℝ × X => f x.1 x.2)
    (h : ∀ a x, f (-a) (f a x) = x) :
    Continuous fun x : unitInterval × OnePoint X => OnePoint.map (f (x.1 * Real.pi)) x.2 := by
  let e : unitInterval × X ≃ₜ unitInterval × X :=
    { toFun := fun x => (x.1, f (x.1 * Real.pi) x.2)
      invFun := fun x => (x.1, f (-(x.1 * Real.pi)) x.2)
      left_inv := fun x => by simp [h]
      right_inv := fun x => by simpa using congrArg (Prod.mk x.1) (h (-(x.1 * Real.pi)) x.2)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hj : IsOpenEmbedding (Prod.map (id : unitInterval → _) ((↑) : X → OnePoint X)) :=
    IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
  convert continuous_extend hj (isProperMap_snd_of_compactSpace.comp e.isProperMap) using 1
  funext ⟨p, x⟩
  induction x using OnePoint.rec with
  | infty =>
    refine Eq.symm (Function.extend_apply' _ _ _ ?_)
    rintro ⟨_, h⟩
    exact coe_ne_infty _ (congrArg Prod.snd h)
  | coe x => exact (hj.injective.extend_apply (fun d => ((e d).2 : OnePoint X)) _ (p, x)).symm

private def positiveFrame : TangentFraming := ⟨fun _ => 1, contMDiff_const, fun _ => one_ne_zero⟩

-- On the punctured ambient space the positive collapse is projection off a circle.
private def collapseHomeo : {x : Ambient 1 // x.1 ≠ 0} ≃ₜ Circle × NormalCoordinates 1 where
  toFun x := (radialProjection _ x.2,
    (Real.log ‖x.1.1‖ + x.1.2.1 * Complex.I) * radialProjection _ x.2, x.1.2.2)
  invFun x := ⟨(Real.exp (x.2.1 / x.1).re * x.1, (x.2.1 / x.1).im, x.2.2), by simp⟩
  left_inv := by
    rintro ⟨⟨z, t, v⟩, hz⟩
    have := Circle.coe_ne_zero (radialProjection z hz)
    simp [mul_div_cancel_right₀ _ this, -Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz)]
    simp [radialProjection, mul_div_cancel₀, hz]
  right_inv := by
    rintro ⟨p, w, v⟩
    have hp : radialProjection (Real.exp (w / p).re * p) (by simp) = p := by
      ext
      simp [radialProjection, Circle.norm_coe]
    simp [-Complex.ofReal_exp, hp, Circle.norm_coe, Complex.re_add_im]
  continuous_toFun := by
    have hr : Continuous fun x : {x : Ambient 1 // x.1 ≠ 0} => radialProjection _ x.2 :=
      (Continuous.div (by fun_prop) (by fun_prop) fun x => by simpa using x.2).subtype_mk _
    have hl : Continuous fun x : {x : Ambient 1 // x.1 ≠ 0} => Real.log ‖x.1.1‖ :=
      Continuous.log (by fun_prop) fun x => by simpa using x.2
    exact hr.prodMk ((((Complex.continuous_ofReal.comp hl).add (by fun_prop)).mul
      (continuous_subtype_val.comp hr)).prodMk (by fun_prop))
  continuous_invFun := by
    have : Continuous fun x : Circle × NormalCoordinates 1 => x.2.1 / (x.1 : ℂ) :=
      Continuous.div (by fun_prop) (by fun_prop) fun x => Circle.coe_ne_zero _
    fun_prop

private theorem continuous_collapse : Continuous (collapse 1 positiveFrame) := by
  have hj : IsOpenEmbedding fun x : {x : Ambient 1 // x.1 ≠ 0} => (x.1 : OnePoint (Ambient 1)) :=
    isOpenEmbedding_coe.comp (isOpen_ne.preimage continuous_fst).isOpenEmbedding_subtypeVal
  convert continuous_extend hj
    (isProperMap_snd_of_compactSpace.comp collapseHomeo.isProperMap) using 1
  funext x
  by_cases h : ∃ y : {x : Ambient 1 // x.1 ≠ 0}, (y.1 : OnePoint (Ambient 1)) = x
  · obtain ⟨⟨⟨z, t, v⟩, hz⟩, rfl⟩ := h
    rw [hj.injective.extend_apply]
    simp [collapse, collapseHomeo, positiveFrame, hz, add_mul, mul_assoc]
  · rw [Function.extend_apply' _ _ _ h]
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x => exact dif_neg fun hz => h ⟨⟨x, hz⟩, rfl⟩

private def spin (a : ℝ) (x : NormalCoordinates 1) : NormalCoordinates 1 :=
  let w := Complex.exp (a * Complex.I) * ⟨x.1.im, x.2 0⟩
  (⟨x.1.re, w.re⟩, fun _ => w.im)

private theorem continuous_spin : Continuous fun x : ℝ × NormalCoordinates 1 => spin x.1 x.2 := by
  unfold spin
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem spin_add (a b : ℝ) (x : NormalCoordinates 1) :
    spin a (spin b x) = spin (a + b) x := by
  simp only [spin, Complex.eta, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

private theorem spin_zero : spin 0 = id := funext fun x => by
  simp only [spin, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  exact Prod.ext rfl (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

private theorem spin_neg (a : ℝ) (x : NormalCoordinates 1) : spin (-a) (spin a x) = x := by
  rw [spin_add, neg_add_cancel, spin_zero]; rfl

private theorem spin_pi : spin Real.pi = fun x => (star x.1, -x.2) := funext fun x => by
  simp only [spin, Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re, Complex.neg_im]
  exact Prod.ext rfl (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

-- The spin of the ambient space leaves the tangent coordinate alone.
private def ambientSpin (a : ℝ) (x : Ambient 1) : Ambient 1 :=
  ((spin a (x.1, x.2.2)).1, x.2.1, (spin a (x.1, x.2.2)).2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309309.main) := by
  intro h
  apply h positiveFrame ⟨fun _ => -1, contMDiff_const, fun _ => by norm_num⟩
    (fun _ => by norm_num [positiveFrame])
  have ha : Continuous fun x : ℝ × Ambient 1 => ambientSpin x.1 x.2 := by
    have := continuous_spin.comp (by fun_prop :
      Continuous fun x : ℝ × Ambient 1 => (x.1, x.2.1, x.2.2.2))
    unfold ambientSpin
    exact this.fst.prodMk ((by fun_prop : Continuous _).prodMk this.snd)
  refine ⟨1, ⟨fun x => OnePoint.map (spin (x.1 * Real.pi))
      (collapse 1 positiveFrame (OnePoint.map (ambientSpin (x.1 * Real.pi)) x.2)),
    (continuous_family continuous_spin spin_neg).comp (continuous_fst.prodMk
      (continuous_collapse.comp (continuous_family ha fun a x => by
        simp [ambientSpin, spin_neg])))⟩, fun x => ?_, fun x => ?_, fun _ => rfl⟩
  · have : ambientSpin 0 = id := by
      ext1 x
      simp [ambientSpin, spin_zero]
    simp [this, spin_zero]
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      obtain ⟨z, t, v⟩ := x
      by_cases hz : z = 0 <;>
        simp [hz, ambientSpin, spin_pi, collapse, positiveFrame, radialProjection]

end
