import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1_H2_R1
import Mathlib

-- Proof of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2
-- Credit: @vince-gonzalez

/-!
The lattice observables are taken constant. Riemann sums over the periodic boxes converge, so the
unselected correlations are constants. The second phase is the reflection of the first one about
these constants, and two channels at dimension 0 repair the product expansion of the constant state.
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology ENNReal
/-! Constant lattice observables converge to constant correlations. -/
noncomputable section
namespace OMA.YMPhase

/-! ### Riemann sums on configurations of points -/
abbrev Ix (n : ℕ) := (_ : Fin n) × Axis

def coords (n : ℕ) (x : Points n) : Ix n → ℝ := fun i => x i.1 i.2
def uncoords (n : ℕ) (z : Ix n → ℝ) : Points n := WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => z ⟨i, a⟩
lemma un_coords (n : ℕ) (x : Points n) : uncoords n (coords n x) = x := rfl
lemma uncoords_cont (n : ℕ) : Continuous (uncoords n) := by unfold uncoords; fun_prop
lemma coords_cont (n : ℕ) : Continuous (coords n) := by unfold coords; fun_prop

lemma coords_mp (n : ℕ) : MeasurePreserving (coords n) := by
  let b : OrthonormalBasis (Ix n) ℝ (Points n) := Pi.orthonormalBasis fun _ : Fin n => EuclideanSpace.basisFun Axis ℝ
  have h := (PiLp.volume_preserving_ofLp (Ix n)).comp b.measurePreserving_repr
  convert h using 1
  · first
      | rfl
      | exact (inferInstanceAs (BorelSpace (PiLp 2 fun _ : Fin n => Spacetime))).measurable_eq
      | exact (inferInstanceAs (BorelSpace (PiLp 2 fun _ : Fin n => Spacetime))).measurable_eq.trans (inferInstanceAs (BorelSpace (Points n))).measurable_eq.symm
  · funext x i
    change x i.1 i.2 = b.repr x i
    rw [show b.repr x i = (EuclideanSpace.basisFun Axis ℝ).repr (x i.1) i.2 from Pi.orthonormalBasis_repr _ _ _]
    rfl

def cube (n : ℕ) (R : ℝ) : Set (Ix n → ℝ) := Set.pi univ fun _ => Ioo (-R) R

/-- Sums over the lattice `ℤ/D` in all coordinates converge to the integral. -/
lemma riemann_int {n : ℕ} {F : (Ix n → ℝ) → ℝ} (hF : Continuous F) {R : ℝ} (h0 : ∀ z, z ∉ cube n R → F z = 0) :
    Tendsto (fun D : ℕ => (∑' k : Ix n → ℤ, F (fun i => (D:ℝ)⁻¹ * k i)) / (D:ℝ) ^ (Fintype.card (Ix n))) atTop
      (𝓝 (∫ z, F z)) := by
  have hb : Bornology.IsBounded (cube n R) := Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _
  have hm : MeasurableSet (cube n R) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hf : volume (frontier (cube n R)) = 0 :=
    (convex_pi fun _ _ => convex_Ioo _ _).addHaar_frontier volume
  have h := tendsto_tsum_div_pow_atTop_integral (cube n R) F hF hb hm hf
  have hI : ∫ z in cube n R, F z = ∫ z, F z := setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h0 z hz
  rw [hI] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  haveI : NeZero D := ⟨hD.ne'⟩
  have hD0 : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  congr 1
  rw [tsum_subtype (cube n R ∩ _) F]
  let φ : (Ix n → ℤ) → (Ix n → ℝ) := fun k i => (D:ℝ)⁻¹ * k i
  have hφ : Function.Injective φ := by
    intro k l hkl; funext i
    have := congrFun hkl i
    exact_mod_cast mul_left_cancel₀ (inv_ne_zero hD0) this
  rw [← hφ.tsum_eq]
  · refine tsum_congr fun k => ?_
    by_cases hk : φ k ∈ cube n R
    · rw [indicator_of_mem]
      refine ⟨hk, BoxIntegral.unitPartition.mem_smul_span_iff.2 fun i => ⟨k i, ?_⟩⟩
      simp only [φ, eq_intCast]; rw [mul_inv_cancel_left₀ hD0]
    · rw [indicator_of_notMem (fun h => hk h.1)]; exact (h0 _ hk).symm
  · intro z hz
    have hz' := mem_of_indicator_ne_zero hz
    have h2 := BoxIntegral.unitPartition.mem_smul_span_iff.1 hz'.2
    choose k hk using h2
    refine ⟨k, funext fun i => ?_⟩
    have := hk i
    simp only [eq_intCast] at this
    simp only [φ]; rw [this, inv_mul_cancel_left₀ hD0]

/-- The sum over a periodic box is the sum over the whole lattice, for functions living inside the box. -/
lemma box_sum {n : ℕ} {F : (Ix n → ℝ) → ℝ} {p D : ℕ+} (h0 : ∀ z, z ∉ cube n ((p:ℕ)/2 : ℝ) → F z = 0) :
    ∑ x : Fin n → Site (p * D), F (fun i => ((D:ℕ):ℝ)⁻¹ * (ZMod.valMinAbs (x i.1 i.2) : ℝ)) =
      ∑' k : Ix n → ℤ, F (fun i => ((D:ℕ):ℝ)⁻¹ * k i) := by
  have hD : (0:ℝ) < ((D:ℕ):ℝ) := by exact_mod_cast D.pos
  let ψ : (Fin n → Site (p * D)) → (Ix n → ℤ) := fun x i => ZMod.valMinAbs (x i.1 i.2)
  have hψ : Function.Injective ψ := by
    intro x y hxy; funext i a
    exact ZMod.injective_valMinAbs (congrFun hxy ⟨i, a⟩)
  rw [← hψ.tsum_eq (f := fun k : Ix n → ℤ => F (fun i => ((D:ℕ):ℝ)⁻¹ * k i)), tsum_fintype]
  intro k hk
  have hc : (fun i => ((D:ℕ):ℝ)⁻¹ * (k i : ℝ)) ∈ cube n ((p:ℕ)/2 : ℝ) := by
    by_contra h; exact hk (h0 _ h)
  refine ⟨fun i a => ((k ⟨i, a⟩ : ℤ) : ZMod (p * D : ℕ+).val), funext fun i => ?_⟩
  have h1 := hc i (mem_univ i)
  have h2 : -((p:ℕ):ℝ) * (D:ℕ) < k i * 2 ∧ (k i : ℝ) * 2 < (p:ℕ) * (D:ℕ) := by
    have e : (k i : ℝ) = (D:ℕ) * (((D:ℕ):ℝ)⁻¹ * k i) := by rw [mul_inv_cancel_left₀ hD.ne']
    constructor
    · rw [e]; nlinarith [mul_lt_mul_of_pos_left h1.1 hD]
    · rw [e]; nlinarith [mul_lt_mul_of_pos_left h1.2 hD]
  apply (ZMod.valMinAbs_spec _ _).2
  refine ⟨rfl, ?_, ?_⟩
  · have : (-(((p * D : ℕ+) : ℕ) : ℤ) : ℝ) < ((k i * 2 : ℤ) : ℝ) := by push_cast; linarith [h2.1]
    exact_mod_cast this
  · have : ((k i * 2 : ℤ) : ℝ) ≤ ((((p * D : ℕ+) : ℕ) : ℤ) : ℝ) := by push_cast; linarith [h2.2]
    exact_mod_cast this

/-! ### The lattice law -/
lemma energy_cont (g : GaugeGroup) (l : ℕ+) : Continuous (wilsonEnergy : Configuration g l → ℝ) := by
  unfold wilsonEnergy plaquette
  refine continuous_finsetSum _ fun q _ => (continuous_const.sub (Continuous.div_const ?_ _))
  refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  refine continuous_subtype_val.comp (continuous_subtype_val.comp ?_)
  fun_prop

lemma trace_le {m : ℕ} (u : UnitaryRepresentation m) : |(u.val.trace).re| ≤ ((m+1 : ℕ) : ℝ) := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖u.val.diag i‖ ≤ ∑ _i : Fin (m+1), (1:ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary u.2 i i
    _ = _ := by simp

lemma energy_le (g : GaugeGroup) (l : ℕ+) (U : Configuration g l) :
    |wilsonEnergy U| ≤ 2 * Fintype.card (Site l × Directions) := by
  unfold wilsonEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _p : Site l × Directions, (2:ℝ) := Finset.sum_le_sum fun q _ => by
        have h := trace_le (plaquette U q.1 q.2.val.1 q.2.val.2).val
        have hp : (0:ℝ) < ((g.n+1 : ℕ) : ℝ) := by positivity
        have h2 : |((plaquette U q.1 q.2.val.1 q.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hp, div_le_one hp]; exact h
        have h3 := abs_le.1 h2
        rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
    _ = _ := by simp [mul_comm]

lemma law_mass (g : GaugeGroup) (l : ℕ+) (b : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    (wilsonLaw g l b haar).real univ = 1 := by
  haveI h0 : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  haveI h1 : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI h2 : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  let d : Configuration g l → ℝ := fun U => Real.exp (-b * wilsonEnergy U)
  have hdc : Continuous d := Real.continuous_exp.comp (continuous_const.mul (energy_cont g l))
  have hi : Integrable d prior := by
    refine Integrable.of_bound hdc.aestronglyMeasurable (Real.exp (|b| * (2 * Fintype.card (Site l × Directions))))
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.2
    calc -b * wilsonEnergy U ≤ |-b * wilsonEnergy U| := le_abs_self _
      _ = |b| * |wilsonEnergy U| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (energy_le g l U) (abs_nonneg _)
  have hZ : 0 < ∫ U, d U ∂prior := integral_exp_pos hi
  have e : wilsonLaw g l b haar univ = 1 := by
    change (prior.withDensity fun U => ENNReal.ofReal (d U / ∫ V, d V ∂prior)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
        (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le hZ.le), integral_div, div_self hZ.ne', ENNReal.ofReal_one]
  rw [Measure.real, e, ENNReal.toReal_one]

/-- The same lattice with constant observables. -/
def constFamily {g : GaugeGroup} (C : WilsonFamily g) (Tok : Type) (c : Tok → ℂ) : WilsonFamily g :=
  { C with Token := Tok, insertion := fun _ _ v _ _ => c v }

lemma const_regular {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C) (Tok : Type) (c : Tok → ℂ) :
    WilsonRegularity (constFamily C Tok c) where
  running := h.running
  continuous _ _ _ _ := continuous_const
  invariant _ _ _ _ _ _ := rfl
  localSupport _ := ⟨∅, fun _ _ _ _ _ _ => rfl⟩

lemma coord_le {n : ℕ} (x : Points n) (i : Fin n) (a : Axis) : |x i a| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (x i) a).trans (PiLp.norm_apply_le x i)

theorem const_converges {g : GaugeGroup} (C : WilsonFamily g) (Tok : Type) (c : Tok → ℂ) :
    (constFamily C Tok c).Converges id (fun v _ => ∏ i, c (v i)) := by
  intro n v t
  have hper : Tendsto (fun k => (((C.period k).val : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  obtain ⟨B, hB⟩ := t.hasCompactSupport.isCompact.isBounded.exists_norm_le
  refine ⟨?_, fun _ => ∫ x, t x * ∏ i, c (v i), fun p hp => ?_, tendsto_const_nhds⟩
  · filter_upwards [hper.eventually_gt_atTop (2 * B)] with k hk x hx i a
    have h3 := abs_le.1 ((coord_le x i a).trans (hB x hx))
    change -(((C.period k).val : ℝ) / 2) < x i a ∧ x i a < ((C.period k).val : ℝ) / 2
    constructor <;> linarith [h3.1, h3.2]
  let G : (Ix n → ℝ) → ℂ := fun z => t (uncoords n z)
  have hGc : Continuous G := t.contDiff.continuous.comp (uncoords_cont n)
  have hG0 : ∀ z, z ∉ cube n (((C.period p : ℕ) : ℝ) / 2) → G z = 0 := by
    intro z hz
    by_contra h
    have h1 := hp (subset_tsupport _ h)
    exact hz fun i _ => h1 i.1 i.2
  have hden : Tendsto (fun N => (C.denominator N).val) atTop atTop := C.denominatorStrict.tendsto_atTop
  have hre := (riemann_int (F := fun z => (G z).re) (Complex.continuous_re.comp hGc) (fun z hz => by rw [hG0 z hz]; rfl)).comp hden
  have him := (riemann_int (F := fun z => (G z).im) (Complex.continuous_im.comp hGc) (fun z hz => by rw [hG0 z hz]; rfl)).comp hden
  have hsum : ∀ N, (constFamily C Tok c).smear N p v t =
      ((((∑' k : Ix n → ℤ, (G (fun i => (((C.denominator N).val:ℕ):ℝ)⁻¹ * k i)).re) / (((C.denominator N).val:ℕ):ℝ) ^ (Fintype.card (Ix n)) : ℝ) : ℂ) +
      (((∑' k : Ix n → ℤ, (G (fun i => (((C.denominator N).val:ℕ):ℝ)⁻¹ * k i)).im) / (((C.denominator N).val:ℕ):ℝ) ^ (Fintype.card (Ix n)) : ℝ) : ℂ) * Complex.I)
        * ∏ i, c (v i) := by
    intro N
    haveI := C.probability
    have hm : ∀ x, (constFamily C Tok c).finiteMoment N p v x = ∏ i, c (v i) := by
      intro x
      change ∫ U, ∏ i, c (v i) ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar = _
      rw [integral_const, law_mass, one_smul]
    have hcard : Fintype.card (Ix n) = 4 * n := by simp [Ix, mul_comm]
    have s1 := box_sum (n := n) (F := fun z => (G z).re) (p := C.period p) (D := C.denominator N) (fun z hz => by rw [hG0 z hz]; rfl)
    have s2 := box_sum (n := n) (F := fun z => (G z).im) (p := C.period p) (D := C.denominator N) (fun z hz => by rw [hG0 z hz]; rfl)
    simp only [WilsonFamily.smear, hm]
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    change ((((C.denominator N).val : ℝ)⁻¹ : ℝ) : ℂ) ^ (4*n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
      G (fun i => (((C.denominator N).val:ℕ):ℝ)⁻¹ * (ZMod.valMinAbs (x i.1 i.2) : ℝ)) = _
    erw [← s1, ← s2]
    rw [hcard]
    have hdec : ∑ x : Fin n → Site (C.period p * C.denominator N), G (fun i => (((C.denominator N).val:ℕ):ℝ)⁻¹ * (ZMod.valMinAbs (x i.1 i.2) : ℝ)) =
      ((∑ x : Fin n → Site (C.period p * C.denominator N), (G (fun i => (((C.denominator N).val:ℕ):ℝ)⁻¹ * (ZMod.valMinAbs (x i.1 i.2) : ℝ))).re : ℝ) : ℂ) +
      ((∑ x : Fin n → Site (C.period p * C.denominator N), (G (fun i => (((C.denominator N).val:ℕ):ℝ)⁻¹ * (ZMod.valMinAbs (x i.1 i.2) : ℝ))).im : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => (Complex.re_add_im _).symm
    rw [hdec]; push_cast; rw [inv_pow]; ring
  have hint : ∫ x, t x * ∏ i, c (v i) = (((∫ z, (G z).re : ℝ) : ℂ) + ((∫ z, (G z).im : ℝ) : ℂ) * Complex.I) * ∏ i, c (v i) := by
    have hGs : HasCompactSupport G := by
      refine HasCompactSupport.intro (K := Set.pi univ fun _ => Icc (-(((C.period p : ℕ) : ℝ) / 2)) (((C.period p : ℕ) : ℝ) / 2))
        (isCompact_univ_pi fun _ => isCompact_Icc) fun z hz => hG0 z fun h => hz fun i hi => Ioo_subset_Icc_self (h i hi)
    have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGs
    have e1 : ∫ x, t x = ∫ z, G z := by
      have := (coords_mp n).integral_comp (MeasurableEquiv.measurableEmbedding
        ({ toFun := coords n, invFun := uncoords n, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
           measurable_toFun := (coords_cont n).measurable, measurable_invFun := (uncoords_cont n).measurable } : Points n ≃ᵐ (Ix n → ℝ))) G
      exact this
    rw [integral_mul_const, e1]
    congr 1
    have h1 := integral_re hGi
    have h2 := integral_im hGi
    simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h1 h2
    rw [h1, h2]; exact (Complex.re_add_im _).symm
  rw [hint]
  simp only [hsum]
  exact ((((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)).mul_const _)

end OMA.YMPhase

open Function
open scoped ContDiff InnerProductSpace
namespace OMA.YMPhase

section Build
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (u : T.Field 0)

open Classical in
/-- The constant value of a field in the unselected state: 1 for twice the unit, 0 for all others. -/
def cu (t : T.Tag) : ℂ := if t = ⟨0, (2:ℂ) • u⟩ then 1 else 0

def Two : Type := (({0, 1} : Set ℝ) : Type)
instance : MetricSpace Two := inferInstanceAs (MetricSpace (({0, 1} : Set ℝ) : Type))
instance : MeasurableSpace Two := inferInstanceAs (MeasurableSpace (({0, 1} : Set ℝ) : Type))
instance : BorelSpace Two := inferInstanceAs (BorelSpace (({0, 1} : Set ℝ) : Type))
instance : Finite Two := inferInstanceAs (Finite (({0, 1} : Set ℝ) : Type))
instance : CompactSpace Two := Finite.compactSpace
def two0 : Two := ⟨0, by simp⟩
def two1 : Two := ⟨1, by simp⟩
lemma two_ne : two1 ≠ two0 := fun h => one_ne_zero (congrArg (fun z : (({0, 1} : Set ℝ) : Type) => (z : ℝ)) h)
lemma two_cases (s : Two) : s = two0 ∨ s = two1 := by
  obtain ⟨z, hz⟩ := s
  rcases hz with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

def half : Measure Two := (2⁻¹ : ENNReal) • (Measure.dirac two0 + Measure.dirac two1)

open Classical in
/-- The correlations: constants when no phase is selected, those of `T` in one phase, the reflected ones in the other. -/
def corr {n : ℕ} (s : Option Two) (a : Fin n → T.Tag) (x : Points n) : ℂ :=
  match s with
  | none => ∏ i, cu T u (a i)
  | some s => if s = two0 then T.correlation (some T.selected) a x
      else 2 * ∏ i, cu T u (a i) - T.correlation (some T.selected) a x

def Chan : ℕ → Type
  | 0 => T.Channel 0 ⊕ Bool
  | j+1 => T.Channel (j+1)
instance (j : ℕ) : Fintype (Chan T j) := match j with
  | 0 => inferInstanceAs (Fintype (T.Channel 0 ⊕ Bool))
  | j+1 => inferInstanceAs (Fintype (T.Channel (j+1)))
def act : (j : ℕ) → Chan T j → T.Field j
  | 0 => Sum.elim (T.actor 0) (fun b => if b then (2:ℂ) • u else u)
  | j+1 => T.actor (j+1)

variable {I : Type} [Fintype I]
/-- What the constant state still needs in its product expansion. -/
def defect (a : I → T.Tag) (x : I → Spacetime) (o : Spacetime) : ℂ :=
  ∏ i, cu T u (a i) - ∑ i : T.Channel 0, T.coefficient a 0 i x o * cu T u ⟨0, T.actor 0 i⟩
def coef (a : I → T.Tag) : (j : ℕ) → Chan T j → (I → Spacetime) → Spacetime → ℂ
  | 0 => Sum.elim (T.coefficient a 0) (fun b x o => if b then defect T u a x o else -2 * defect T u a x o)
  | j+1 => T.coefficient a (j+1)

def build : Hierarchy (constFamily C T.Tag (cu T u)) where
  H := T.H
  labels := T.labels
  theory := T.theory
  Field := T.Field
  fieldAdd := T.fieldAdd
  fieldSpace := T.fieldSpace
  fieldFinite := T.fieldFinite
  toLabel := T.toLabel
  project := fun t => t
  Character := Two
  phaseMeasure := half
  selected := two0
  correlation := corr T u
  continuation := T.continuation
  Channel := Chan T
  finiteChannels := inferInstance
  actor := act T u
  coefficient := fun a j => coef T u a j
  centeredTrace := T.centeredTrace

variable {J : Type} [Fintype J]
lemma grouped_none (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) :
    (build T u).grouped none a x b y = (∏ i, cu T u (a i)) * ∏ k, cu T u (b k) := by
  have h := Fintype.prod_equiv (Fintype.equivFin (I ⊕ J)).symm (fun i => cu T u (((Sum.elim a b) ∘ (Fintype.equivFin (I ⊕ J)).symm) i))
    (fun s => cu T u (Sum.elim a b s)) (fun _ => rfl)
  exact h.trans (Fintype.prod_sum_type _)
lemma grouped_zero (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) :
    (build T u).grouped (some two0) a x b y = T.grouped (some T.selected) a x b y := if_pos rfl
lemma grouped_one (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) :
    (build T u).grouped (some two1) a x b y =
      2 * ((∏ i, cu T u (a i)) * ∏ k, cu T u (b k)) - T.grouped (some T.selected) a x b y := by
  rw [← grouped_none T u a x b y]; exact if_neg two_ne

lemma chan_sum (a : I → T.Tag) (x : I → Spacetime) (o : Spacetime) (G : (j : ℕ) → T.Field j → ℂ) (D : ℕ) :
    ∑ j : Fin (D+1), ∑ i : Chan T j.val, coef T u a j.val i x o * G j.val (act T u j.val i) =
      ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o * G j.val (T.actor j.val i) +
        defect T u a x o * (G 0 ((2:ℂ) • u) - 2 * G 0 u) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j : Fin (D+1) => ∑ i : T.Channel j.val, T.coefficient a j.val i x o * G j.val (T.actor j.val i))]
  have h0 : ∑ i : Chan T 0, coef T u a 0 i x o * G 0 (act T u 0 i) =
      ∑ i : T.Channel 0, T.coefficient a 0 i x o * G 0 (T.actor 0 i) + defect T u a x o * (G 0 ((2:ℂ) • u) - 2 * G 0 u) := by
    refine (Fintype.sum_sum_type (α₁ := T.Channel 0) (α₂ := Bool) (fun i => coef T u a 0 i x o * G 0 (act T u 0 i))).trans ?_
    congr 1
    rw [Fintype.sum_bool]
    simp only [coef, act, Sum.elim_inr, if_true, Bool.false_eq_true, if_false]
    ring
  have h1 : ∀ j : Fin D, ∑ i : Chan T (j.succ).val, coef T u a (j.succ).val i x o * G (j.succ).val (act T u (j.succ).val i) =
      ∑ i : T.Channel (j.succ).val, T.coefficient a (j.succ).val i x o * G (j.succ).val (T.actor (j.succ).val i) := fun j => rfl
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  change (∑ i : Chan T 0, coef T u a 0 i x o * G 0 (act T u 0 i)) + _ = _
  rw [h0]
  change _ = (∑ i : T.Channel 0, T.coefficient a 0 i x o * G 0 (T.actor 0 i)) + _ + _
  ring

lemma cu_pos (j : ℕ) (w : T.Field (j+1)) : cu T u ⟨j+1, w⟩ = 0 := by
  rw [cu, if_neg]; intro h; exact absurd (congrArg Sigma.fst h) (Nat.succ_ne_zero j)
lemma cu_norm (t : T.Tag) : ‖cu T u t‖ ≤ 1 := by unfold cu; split_ifs <;> simp
lemma cu_prod (a : I → T.Tag) : ‖∏ i, cu T u (a i)‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => cu_norm T u _

/-- The product expansion of the constant state has no remainder. -/
lemma const_exact (hu : u ≠ 0) (a : I → T.Tag) (x : I → Spacetime) (o : Spacetime) (B : ℂ) (D : ℕ) :
    ∑ j : Fin (D+1), ∑ i : Chan T j.val, coef T u a j.val i x o * (cu T u ⟨j.val, act T u j.val i⟩ * B) =
      (∏ i, cu T u (a i)) * B := by
  rw [chan_sum T u a x o (fun j w => cu T u ⟨j, w⟩ * B) D, Fin.sum_univ_succ]
  have h1 : ∀ j : Fin D, ∑ i : T.Channel (j.succ).val, T.coefficient a (j.succ).val i x o * (cu T u ⟨(j.succ).val, T.actor (j.succ).val i⟩ * B) = 0 :=
    fun j => Finset.sum_eq_zero fun i _ => by
      have : cu T u ⟨(j.succ).val, T.actor (j.succ).val i⟩ = 0 := cu_pos T u j.val _
      rw [this, zero_mul, mul_zero]
  rw [Finset.sum_eq_zero fun j _ => h1 j]
  have c2 : cu T u ⟨0, (2:ℂ) • u⟩ = 1 := if_pos rfl
  have c1 : cu T u ⟨0, u⟩ = 0 := by
    rw [cu, if_neg]; intro h
    have h2 : u = (2:ℂ) • u := eq_of_heq (Sigma.mk.inj h).2
    rw [two_smul] at h2
    exact hu (by simpa using h2)
  rw [c1, c2]
  change (∑ i : T.Channel 0, T.coefficient a 0 i x o * (cu T u ⟨0, T.actor 0 i⟩ * B)) + 0 + _ = _
  have e : ∑ i : T.Channel 0, T.coefficient a 0 i x o * (cu T u ⟨0, T.actor 0 i⟩ * B) =
      (∑ i : T.Channel 0, T.coefficient a 0 i x o * cu T u ⟨0, T.actor 0 i⟩) * B := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [e, defect]; ring
/-- The correlations of `build`, with the types of `T`. -/
def gr {I J : Type} [Fintype I] [Fintype J] (s : Option Two) (a : I → T.Tag) (x : I → Spacetime) (b : J → T.Tag) (y : J → Spacetime) : ℂ :=
  (build T u).grouped s a x b y

lemma remainder {I J : Type} [Fintype I] [Fintype J] (hu : u ≠ 0) (a : I → T.Tag) (b : J → T.Tag) (x : I → Spacetime) (o : Spacetime)
    (y : J → Spacetime)
    (h2 : T.grouped (some T.selected) (fun _ : Unit => ⟨0, (2:ℂ) • u⟩) (fun _ => o) b y =
      2 * T.grouped (some T.selected) (fun _ : Unit => ⟨0, u⟩) (fun _ => o) b y)
    {D : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hb : ‖T.grouped (some T.selected) a x b y - ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
      T.grouped (some T.selected) (fun _ : Unit => ⟨j.val, T.actor j.val i⟩) (fun _ => o) b y‖ ≤ R) (s : Option Two) :
    ‖gr T u s a x b y - ∑ j : Fin (D+1), ∑ i : Chan T j.val, coef T u a j.val i x o *
      gr T u s (fun _ : Unit => (⟨j.val, act T u j.val i⟩ : T.Tag)) (fun _ => o) b y‖ ≤ R := by
  let B : ℂ := ∏ k, cu T u (b k)
  let N : ℂ := ∏ i, cu T u (a i)
  have e1 : ∀ t : T.Tag, gr T u none (fun _ : Unit => t) (fun _ => o) b y = cu T u t * B := fun t =>
    (grouped_none T u (fun _ : Unit => t) (fun _ => o) b y).trans (congrArg (· * B) (Fintype.prod_unique _))
  have e2 : ∀ t : T.Tag, gr T u (some two0) (fun _ : Unit => t) (fun _ => o) b y = T.grouped (some T.selected) (fun _ : Unit => t) (fun _ => o) b y :=
    fun t => grouped_zero T u _ _ _ _
  have e3 : ∀ t : T.Tag, gr T u (some two1) (fun _ : Unit => t) (fun _ => o) b y =
      2 * (cu T u t * B) - T.grouped (some T.selected) (fun _ : Unit => t) (fun _ => o) b y := fun t =>
    (grouped_one T u (fun _ : Unit => t) (fun _ => o) b y).trans
      (congrArg (fun z : ℂ => 2 * (z * B) - T.grouped (some T.selected) (fun _ : Unit => t) (fun _ => o) b y) (Fintype.prod_unique _))
  have hN := const_exact T u hu a x o B D
  have hS := chan_sum T u a x o (fun j w => T.grouped (some T.selected) (fun _ : Unit => (⟨j, w⟩ : T.Tag)) (fun _ => o) b y) D
  rw [h2, sub_self, mul_zero, add_zero] at hS
  match s with
  | none =>
    simp only [e1]
    rw [hN, show gr T u none a x b y = N * B from grouped_none T u a x b y, sub_self, norm_zero]; exact hR
  | some s =>
    rcases two_cases s with rfl | rfl
    · simp only [e2]
      rw [hS, show gr T u (some two0) a x b y = _ from grouped_zero T u a x b y]; exact hb
    · simp only [e3, mul_sub, Finset.sum_sub_distrib]
      have hN2 : ∑ j : Fin (D+1), ∑ i : Chan T j.val, coef T u a j.val i x o * (2 * (cu T u ⟨j.val, act T u j.val i⟩ * B)) = 2 * (N * B) := by
        rw [← hN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hN2, hS, show gr T u (some two1) a x b y = 2 * (N * B) - T.grouped (some T.selected) a x b y from grouped_one T u a x b y, ← norm_neg]
      have h9 : ∀ p q r : ℂ, -(2*p - q - (2*p - r)) = q - r := fun _ _ _ => by ring
      rw [h9]; exact hb
end Build

lemma clear_ne {J : Type} {o : Spacetime} {y : J → Spacetime} {c : ℝ} (hc : 0 < c) (h : Hierarchy.Clear o y c) :
    (∀ i, o ≠ y i) ∧ Injective y := by
  refine ⟨fun i he => ?_, fun i k he => ?_⟩
  · have := h.1 i; rw [he, sub_self, norm_zero] at this; linarith
  · by_contra hik
    have := h.2 i k hik; rw [he, sub_self, norm_zero] at this; linarith

lemma half_int (f : Two → ℂ) : ∫ s, f s ∂half = 2⁻¹ * (f two0 + f two1) := by
  have hi : ∀ s, Integrable f (Measure.dirac s) := fun s => integrable_dirac (by simp)
  rw [half, integral_smul_measure, integral_add_measure (hi _) (hi _), integral_dirac, integral_dirac]
  simp
  try ring

lemma half_open (U : Set Two) (hU : IsOpen U) (hne : U.Nonempty) : half U ≠ 0 := by
  intro h0
  rw [half, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero, add_eq_zero] at h0
  have h1 := h0.resolve_left (by norm_num)
  obtain ⟨s, hs⟩ := hne
  rcases two_cases s with rfl | rfl
  · have := h1.1; rw [Measure.dirac_apply' _ hU.measurableSet, indicator_of_mem hs] at this; simp at this
  · have := h1.2; rw [Measure.dirac_apply' _ hU.measurableSet, indicator_of_mem hs] at this; simp at this

theorem step : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1_H2_R1.H2 := by
  classical
  intro g _ _ ⟨C, T, u, hreg, hu, h2u, hR, hO, hcen, hlim⟩
  refine ⟨constFamily C T.Tag (cu T u), const_regular hreg _ _, id, strictMono_id, build T u, ?_, ?_, ?_, hcen, ?_⟩
  · exact const_converges C T.Tag (cu T u)
  · refine
      { wightman := hR.wightman, faithful := hR.faithful, injective := hR.injective, acts := hR.acts, covers := hR.covers
        represents := fun t => ⟨t, rfl⟩
        normalized := ?_, fullSupport := ?_, permutation := ?_, smooth := ?_, characterContinuity := ?_, mixture := ?_
        analytic := fun v X => hR.analytic v X, root := fun v x h => (hR.root v x h).trans (if_pos rfl).symm
        boundary := fun v ht h tests => hR.boundary v ht h tests }
    · constructor
      change half univ = 1
      rw [half, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    · exact ⟨fun U hU hne => half_open U hU hne⟩
    · intro s n a x hx π
      have hp : ∏ i, cu T u ((a ∘ π) i) = ∏ i, cu T u (a i) := Equiv.prod_comp π fun i => cu T u (a i)
      match s with
      | none => exact hp
      | some s =>
        exact congrArg₂ (fun A B : ℂ => if s = two0 then B else 2 * A - B) hp (hR.permutation (some T.selected) a x hx π)
    · intro s n a
      match s with
      | none => exact contDiffOn_const
      | some s =>
        change ContDiffOn ℝ ∞ (corr T u (some s) a) _
        by_cases h : s = two0
        · have e : corr T u (some s) a = T.correlation (some T.selected) a := by funext x; exact if_pos h
          rw [e]; exact hR.smooth (some T.selected) a
        · have e : corr T u (some s) a = fun x => 2 * ∏ i, cu T u (a i) - T.correlation (some T.selected) a x := by
            funext x; exact if_neg h
          rw [e]; exact contDiffOn_const.sub (hR.smooth (some T.selected) a)
    · intro n a x _; exact continuous_of_discreteTopology (α := Two)
    · intro n a x _
      change ∫ s, corr T u (some s) a x ∂half = ∏ i, cu T u (a i)
      rw [half_int]
      have e0 : corr T u (some two0) a x = T.correlation (some T.selected) a x := if_pos rfl
      have e1 : corr T u (some two1) a x = 2 * ∏ i, cu T u (a i) - T.correlation (some T.selected) a x := if_neg two_ne
      rw [e0, e1]; ring
  · constructor
    · intro I _ a M η ε hM hη hε j
      match j with
      | j+1 => exact hO.coefficients a M η ε hM hη hε (j+1)
      | 0 =>
        intro i
        rcases i with i | b
        · exact hO.coefficients a M η ε hM hη hε 0 i
        · have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : T.Channel 0, ∀ x o, Hierarchy.Within r M η x o →
              ‖T.coefficient a 0 i x o‖ ≤ r ^ (((0:ℕ):ℝ) - T.weight a - ε/2) :=
            eventually_all.2 fun i => hO.coefficients a M η (ε/2) hM hη (half_pos hε) 0 i
          let K : ℝ := Fintype.card (T.Channel 0)
          have hw : 0 ≤ T.weight a := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
          have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ (ε/2) * (2 * (1 + K)) ≤ 1 := by
            have h1 : Tendsto (fun r : ℝ => r ^ (ε/2) * (2 * (1 + K))) (𝓝[>] 0) (𝓝 0) := by
              have := ((Real.continuousAt_rpow_const 0 (ε/2) (Or.inr (half_pos hε).le)).tendsto.mono_left
                (nhdsWithin_le_nhds (s := Ioi 0))).mul_const (2 * (1 + K))
              rwa [Real.zero_rpow (half_pos hε).ne', zero_mul] at this
            exact h1.eventually_le_const one_pos
          filter_upwards [hall, hsmall, self_mem_nhdsWithin, Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with r h1 h2 h3 h4 x o hxo
          have hr : 0 < r := h3
          let q := r ^ (((0:ℕ):ℝ) - T.weight a - ε/2)
          have hq1 : 1 ≤ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h4.2.le (by push_cast; linarith)
          have hdef : ‖defect T u a x o‖ ≤ (1 + K) * q := by
            unfold defect
            refine (norm_sub_le _ _).trans ?_
            have s1 : ‖∑ i : T.Channel 0, T.coefficient a 0 i x o * cu T u ⟨0, T.actor 0 i⟩‖ ≤ K * q := by
              refine (norm_sum_le _ _).trans ?_
              calc _ ≤ ∑ _i : T.Channel 0, q := Finset.sum_le_sum fun i _ => by
                    rw [norm_mul]
                    exact (mul_le_of_le_one_right (norm_nonneg _) (cu_norm T u _)).trans (h1 i x o hxo)
                _ = K * q := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
            linarith [cu_prod T u a]
          have hq0 : 0 ≤ q := by linarith
          have hK : 0 ≤ K := Nat.cast_nonneg _
          have hfin : 2 * ((1 + K) * q) ≤ r ^ (((0:ℕ):ℝ) - T.weight a - ε) := by
            have e : q = r ^ (ε/2) * r ^ (((0:ℕ):ℝ) - T.weight a - ε) := by
              change r ^ (((0:ℕ):ℝ) - T.weight a - ε/2) = _
              rw [← Real.rpow_add hr]; congr 1; ring
            have hz : 0 ≤ r ^ (((0:ℕ):ℝ) - T.weight a - ε) := Real.rpow_nonneg hr.le _
            calc 2 * ((1 + K) * q) = (r ^ (ε/2) * (2 * (1 + K))) * r ^ (((0:ℕ):ℝ) - T.weight a - ε) := by rw [e]; ring
              _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h2 hz
              _ = _ := one_mul _
          change ‖(if b then defect T u a x o else -2 * defect T u a x o)‖ ≤ r ^ (((0:ℕ):ℝ) - T.weight a - ε)
          have hd0 := norm_nonneg (defect T u a x o)
          cases b
          · simp only [Bool.false_eq_true, if_false]; rw [norm_mul, show ‖(-2:ℂ)‖ = 2 by simp]; linarith
          · simp only [if_true]; linarith
    · intro I J _ _ a b M η c ε hM hη hc hε D
      filter_upwards [hO.remainder a b M η c ε hM hη hc hε D, self_mem_nhdsWithin] with r h1 hr x o y hxo hoy s
      have hr0 : 0 < r := hr
      obtain ⟨hne, hyi⟩ := clear_ne hc hoy
      exact remainder T u hu a b x o y (h2u J b o y hne hyi) (Real.rpow_nonneg hr0.le _) (h1 x o y hxo hoy (some T.selected)) s
  · refine hlim.congr fun r => ?_
    congr 1; exact (if_pos rfl).symm

end OMA.YMPhase

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1_H2_R1.H2 := OMA.YMPhase.step
