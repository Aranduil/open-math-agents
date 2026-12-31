import OMAStatements.S_mo_492172
import Mathlib

/-!
# A coefficient obstruction to approximate identities
The question is Eymard's condition (H) (1964), in the single-coefficient formulation.
The SL(3) path and compact rotation comparisons are inspired by Haagerup–de Laat
(2013), Lemmas 5.3–5.7. We compute their bounds by comparing angular integrals.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped Matrix RealInnerProductSpace
open OMA.S_mo_492172

namespace Eymard
universe u

abbrev B := Matrix.SpecialLinearGroup (Fin 3) ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Q := Fin 3 → UnitAddCircle
abbrev P := Multiplicative (ℕ → Q)
abbrev H := B × P

local instance : SecondCountableTopology Mat :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
local instance : LocallyCompactSpace Mat :=
  inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℝ))
local instance : T2Space B :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.t2Space
local instance : SecondCountableTopology B :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
local instance : LocallyCompactSpace B :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
local instance : MeasurableSpace B := borel B
local instance : BorelSpace B := ⟨rfl⟩
local instance : T2Space P := inferInstanceAs (T2Space (ℕ → Q))
local instance : SecondCountableTopology P :=
  inferInstanceAs (SecondCountableTopology (ℕ → Q))
local instance : SecondCountableTopology (ULift.{u} H) :=
  Topology.IsEmbedding.uliftDown.secondCountableTopology
local instance : LocallyCompactSpace (ULift.{u} H) :=
  Topology.IsClosedEmbedding.uliftDown.locallyCompactSpace
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

abbrev μ : Measure H := Measure.haar

def liftH : H ≃ₜ* ULift.{u} H where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_uliftUp
  continuous_invFun := continuous_uliftDown

theorem lift_mp : MeasurePreserving liftH.{u} μ (μ.map liftH) :=
  ⟨liftH.continuous.measurable, rfl⟩

/-- Pull back actual coefficient vectors. The exceptional set can depend on g. -/
theorem pull_coeff {G K : Type*} [Group G] [Group K] [MeasurableSpace G]
    [MeasurableSpace K] [MeasurableMul G] {ν : Measure G} [ν.IsMulLeftInvariant]
    {ρ : Measure K} (e : G →* K) (he : MeasurePreserving e ν ρ)
    (hi : MeasurableEmbedding e) (a b : Lp ℂ 2 ρ) (g : G) :
    coefficient ν (Lp.compMeasurePreserving e he a) (Lp.compMeasurePreserving e he b) g =
      coefficient ρ a b (e g) := by
  unfold coefficient
  rw [← he.integral_comp hi (fun x => a ((e g)⁻¹ * x) * star (b x))]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving a he), Lp.coeFn_compMeasurePreserving b he] with x ha hb
  simp only [Function.comp_apply, map_mul, map_inv] at ha hb
  rw [ha, hb]

/-- The only use of the proposed approximate identity, in any universe. -/
theorem test_root (h : type_of% @OMA.S_mo_492172.main.{u}) (a b : Lp ℂ 2 μ) :
    ∃ U : H → ℂ, InFourierAlgebra μ U ∧
      FourierNormLt μ (fun g => U g * coefficient μ a b g - coefficient μ a b g) 1 := by
  let e := liftH.{u}
  let ν := μ.map e
  have he : MeasurePreserving e μ ν := lift_mp
  have hi : MeasurePreserving e.symm ν μ := by
    refine ⟨e.symm.continuous.measurable, ?_⟩
    unfold ν
    rw [Measure.map_map (g := ⇑e.symm) (f := ⇑e) e.symm.continuous.measurable
      e.continuous.measurable, show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]
  let A := Lp.compMeasurePreserving e.symm hi a
  let B' := Lp.compMeasurePreserving e.symm hi b
  have hx (g : H) : coefficient ν A B' (e g) = coefficient μ a b g := by
    have hp := pull_coeff e.symm.toMulEquiv.toMonoidHom hi e.symm.toHomeomorph.measurableEmbedding a b (e g)
    exact hp.trans (congrArg (coefficient μ a b) (e.symm_apply_apply g))
  obtain ⟨U, ⟨c,d,rfl⟩, herr⟩ :=
    h (ULift.{u} H) ν (by unfold ν; infer_instance) (Measure.Regular.map e.toHomeomorph)
      1 (fun _ => coefficient ν A B') (fun _ => ⟨_,_,rfl⟩) 1 one_pos
  obtain ⟨x,y,heq,hn⟩ := herr 0
  have hp := pull_coeff e.toMulEquiv.toMonoidHom he e.toHomeomorph.measurableEmbedding
  refine ⟨fun g => coefficient ν c d (e g), ⟨_,_,funext fun g => (hp c d g).symm⟩,
    Lp.compMeasurePreserving e he x, Lp.compMeasurePreserving e he y, ?_, ?_⟩
  · funext g
    refine Eq.trans ?_ (hp x y g).symm
    simpa only [hx] using! congrFun heq (e g)
  · simpa only [Lp.norm_compMeasurePreserving] using hn

/-! The two-dimensional calculation and its embedding in SL(3). -/

def d (s t : ℝ) : B :=
  ⟨!![exp ((2*s+t)/3),0,0; 0,exp ((t-s)/3),0; 0,0,exp (-(s+2*t)/3)], by
    simp [Matrix.det_fin_three, ← exp_add]
    ring_nf⟩

def SO (g : B) : Prop := (g.val : Mat) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem SO_iff (g : B) : SO g ↔ g.val * g.valᵀ = 1 := by
  rw [SO, Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  simp [g.property]

def rot (c s : ℝ) (h : c^2 + s^2 = 1) : B :=
  ⟨!![c,-s,0;s,c,0;0,0,1], by simp [Matrix.det_fin_three]; nlinarith⟩

theorem SO_rot (c s : ℝ) (h : c^2 + s^2 = 1) : SO (rot c s h) := by
  rw [SO_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

def rev3 : B :=
  ⟨!![0,0,1;0,-1,0;1,0,0], by norm_num [Matrix.det_fin_three]; exact one_mul _⟩

theorem rev3_transpose : rev3.valᵀ = rev3.val := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem SO_rev3 : SO rev3 := by
  rw [SO_iff, rev3_transpose]
  simp [rev3, Matrix.one_fin_three]

theorem rev3_sq : rev3 * rev3 = 1 := by
  apply Subtype.ext
  have h := (SO_iff _).mp SO_rev3
  rw [rev3_transpose] at h
  exact h

theorem rev3_flip (s t : ℝ) : rev3 * (d t s)⁻¹ * rev3 = d s t := by
  rw [← eq_mul_inv_iff_mul_eq, show rev3⁻¹ = rev3 from inv_eq_of_mul_eq_one_right rev3_sq,
    mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change rev3.val = (d s t).val * rev3.val * (d t s).val
  simp [rev3, d, ← exp_add]
  ring_nf
  simp

def ratio (r q : ℝ) := sinh q / sinh r

theorem ratio_bounds {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) :
    0 ≤ ratio r q ∧ ratio r q ≤ exp (q-r) ∧ ratio r q ≤ 1 := by
  have hp := sinh_pos_iff.mpr hr
  refine ⟨div_nonneg (sinh_nonneg_iff.mpr hq) hp.le, ?_,
    (div_le_one hp).mpr (sinh_le_sinh.mpr hqr)⟩
  rw [ratio, div_le_iff₀ hp, sinh_eq, sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add,
    show q-r+r=q by ring]
  have := exp_le_exp.mpr (show q-r + -r ≤ -q by linarith)
  linarith

def halfCos (u : ℝ) := √((1+u)/2)
def halfSin (u : ℝ) := √((1-u)/2)
def tilt (r q : ℝ) := ratio r q * cosh r / cosh q
def wing (z : ℝ) := √(1-z^2)

theorem tilt_data {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) :
    let z := ratio r q
    let c := halfCos (tilt r q)
    let s := halfSin (tilt r q)
    c^2 + s^2 = 1 ∧ (c^2-s^2)*cosh q = z*cosh r ∧
      2*c*s*cosh q = wing z ∧ z^2+(wing z)^2 = 1 := by
  obtain ⟨hz,_,hz'⟩ := ratio_bounds hr hq hqr
  have he : ratio r q * sinh r = sinh q := div_mul_cancel₀ _ (sinh_pos_iff.mpr hr).ne'
  have hu : tilt r q * cosh q = ratio r q * cosh r :=
    div_mul_cancel₀ _ (cosh_pos q).ne'
  have h0 : 0 ≤ tilt r q := div_nonneg (mul_nonneg hz (cosh_pos _).le) (cosh_pos _).le
  have h1 : tilt r q ≤ 1 := by
    rw [tilt, div_le_iff₀ (cosh_pos _), one_mul]
    apply le_of_mul_le_mul_right _ (sinh_pos_iff.mpr hr)
    have := sinh_nonneg_iff.mpr (sub_nonneg.mpr hqr)
    rw [sinh_sub] at this
    rw [mul_right_comm, he]
    nlinarith
  have hc : halfCos (tilt r q) ^ 2 = (1+tilt r q)/2 := sq_sqrt (by linarith)
  have hs : halfSin (tilt r q) ^ 2 = (1-tilt r q)/2 := sq_sqrt (by linarith)
  have hw : wing (ratio r q)^2 = 1-ratio r q^2 := sq_sqrt (by nlinarith)
  dsimp only
  refine ⟨by linarith, by rw [hc,hs]; linarith, ?_, by linarith⟩
  apply (sq_eq_sq₀ (by unfold halfCos halfSin; have := cosh_pos q; positivity)
    (show 0 ≤ wing (ratio r q) from sqrt_nonneg _)).mp
  rw [hw, mul_pow, mul_pow, mul_pow, hc, hs]
  linear_combination (cosh_sq_sub_sinh_sq q) - (ratio r q)^2 * (cosh_sq_sub_sinh_sq r)
    - (congrArg (· ^ 2) hu) - (congrArg (· ^ 2) he)

theorem block_entries {r q c s z w : ℝ}
    (h : c^2+s^2=1) (h₁ : (c^2-s^2)*cosh q=z*cosh r)
    (h₂ : 2*c*s*cosh q=w) (h₃ : z*sinh r=sinh q) :
    c*exp q*c-s*exp (-q)*s = z*exp r ∧
    c*exp q*s+s*exp (-q)*c = w ∧
    -s*exp q*s+c*exp (-q)*c = z*exp (-r) := by
  rw [← cosh_add_sinh, ← cosh_sub_sinh, ← cosh_add_sinh r, ← cosh_sub_sinh r]
  refine ⟨?_,?_,?_⟩
  · linear_combination h₁ - h₃ + sinh q * h
  · linear_combination h₂
  · linear_combination h₁ + h₃ - sinh q * h

theorem block_rotation {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) :
    let z := ratio r q
    let c := halfCos (tilt r q)
    let s := halfSin (tilt r q)
    !![c,-s;s,c] * !![exp q,0;0,exp (-q)] * !![c,-s;s,c] =
      !![z*exp r,-wing z;wing z,z*exp (-r)] := by
  obtain ⟨h,h₁,h₂,_⟩ := tilt_data hr hq hqr
  obtain ⟨ha,hb,hc⟩ := block_entries h h₁ h₂ (div_mul_cancel₀ _ (sinh_pos_iff.mpr hr).ne')
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

set_option maxHeartbeats 800000 in
theorem path_rotation {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) :
    ∃ k R : B, SO k ∧ SO R ∧ k.val 0 0 = ratio r q ∧
      d r 0 * k * d r 0 = R * d (2*q) (r-q) * R := by
  obtain ⟨h,h₁,h₂,h₄⟩ := tilt_data hr hq hqr
  obtain ⟨ha,hb,hc⟩ := block_entries h h₁ h₂ (div_mul_cancel₀ _ (sinh_pos_iff.mpr hr).ne')
  refine ⟨rot _ _ h₄,rot _ _ h,SO_rot ..,SO_rot ..,rfl,?_⟩
  have e₁ : exp ((2*(2*q)+(r-q))/3) = exp (r/3)*exp q := by rw [← exp_add]; ring_nf
  have e₂ : exp (((r-q)-2*q)/3) = exp (r/3)*exp (-q) := by rw [← exp_add]; ring_nf
  have e₃ : exp (-(2*q+2*(r-q))/3) = exp (-r/3)*exp (-r/3) := by rw [← exp_add]; ring_nf
  have e₄ : exp (2*r/3)*exp (2*r/3) = exp (r/3)*exp r := by rw [← exp_add, ← exp_add]; ring_nf
  have e₅ : exp (2*r/3)*exp (-r/3) = exp (r/3) := by rw [← exp_add]; ring_nf
  have e₆ : exp (-r/3)*exp (-r/3) = exp (r/3)*exp (-r) := by rw [← exp_add, ← exp_add]; ring_nf
  apply Subtype.ext
  change (d r 0).val * (rot _ _ h₄).val * (d r 0).val =
    (rot _ _ h).val * (d (2*q) (r-q)).val * (rot _ _ h).val
  simp only [d, rot, Matrix.mul_fin_three,
    e₁,e₂,e₃, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, zero_sub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination ratio r q * e₄ - exp (r/3) * ha
  · linear_combination -wing (ratio r q) * e₅ + exp (r/3) * hb
  · linear_combination wing (ratio r q) * e₅ - exp (r/3) * hb
  · linear_combination ratio r q * e₆ - exp (r/3) * hc

def weight (n : ℕ) : ℝ := 2 * √6 * exp (-((n : ℝ)+1)/2)

theorem weight_sum : HasSum (fun n => 2 * weight n) (4 * √6 / (exp (1/2)-1)) := by
  have hg := hasSum_geometric_of_lt_one (exp_pos (-(1/2))).le
    (exp_lt_one_iff.mpr (by norm_num))
  convert! hg.mul_left (4 * √6 * exp (-(1/2))) using 1
  · funext n
    rw [weight, ← exp_nat_mul,
      show -((n : ℝ)+1)/2 = -(1/2) + n * (-(1/2)) by ring, exp_add]
    ring
  · have hn : exp (1/2) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_exp_iff.mpr (by norm_num)))
    rw [exp_neg, show (1 - (exp (1/2))⁻¹) = (exp (1/2) - 1) / exp (1/2) by
      field_simp]
    field_simp

def diagPath (n : ℕ) := d (n+2) (n+2)

theorem diagPath_escape : Tendsto diagPath atTop (cocompact B) := by
  have hc : Continuous (fun g : B => g.val 0 0) := by
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  have ht : Tendsto (fun n : ℕ => (diagPath n).val 0 0) atTop atTop := by
    have he (n : ℕ) : (diagPath n).val 0 0 = exp (n+2) := by
      simp [diagPath,d]; ring_nf
    simp_rw [he]
    exact tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  intro s hs
  obtain ⟨K,hK,hKs⟩ := mem_cocompact.mp hs
  obtain ⟨b,hb⟩ := (hK.image hc).bddAbove
  change ∀ᶠ n in atTop, diagPath n ∈ s
  filter_upwards [ht.eventually (eventually_gt_atTop b)] with n hn
  exact hKs (fun hmem => (not_le.mpr hn) (hb (mem_image_of_mem _ hmem)))

def Comparison (p : B → ℂ) (r M : ℝ) :=
  ∀ q : ℝ, 0 ≤ q → q ≤ r →
    ‖p (d (2*q) (r-q)) - p (d 0 r)‖ ≤ √6 * exp (-(r-q)/2) * M

theorem path_step (p : B → ℂ) (hflip : ∀ s t, p ((d s t)⁻¹) = p (d t s))
    (n : ℕ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hp : Comparison p (3*(n+2)/2) X)
    (hm : Comparison (fun g => p g⁻¹) (3*(n+3)/2) Y) :
    ‖p (diagPath n) - p (diagPath (n+1))‖ ≤ weight n * (X+Y) := by
  let a : ℝ := n+2
  have ha : 2 ≤ a := by dsimp [a]; simp
  have aux (g : B → ℂ) (r M q : ℝ) (hM : 0 ≤ M) (hg : Comparison g r M)
      (hq : 0 ≤ q) (hr : a-1 ≤ r-q) :
      ‖g (d (2*q) (r-q)) - g (d 0 r)‖ ≤ √6 * exp (-(a-1)/2) * M :=
    (hg q hq (by linarith)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)) hM)
  have h₁ := aux _ _ _ (a/2) hX hp (by linarith) (by dsimp [a]; linarith)
  have h₂ := aux _ _ _ ((a+2)/2) hX hp (by linarith) (by dsimp [a]; linarith)
  have h₃ := aux _ _ _ ((a-1)/2) hY hm (by linarith) (by dsimp [a]; linarith)
  have h₄ := aux _ _ _ ((a+1)/2) hY hm (by linarith) (by dsimp [a]; linarith)
  change ‖p (d a a) - p (d ((↑(n+1 : ℕ) : ℝ)+2) (↑(n+1 : ℕ)+2))‖ ≤ _
  have ea : (↑(n+1 : ℕ) : ℝ)+2 = a+1 := by push_cast; dsimp [a]; ring
  rw [ea, weight, show (n : ℝ)+1=a-1 by dsimp [a]; ring]
  rw [show 2*(a/2)=a by ring, show 3*((n : ℝ)+2)/2-a/2=a by dsimp [a]; ring] at h₁
  rw [show 2*((a+2)/2)=a+2 by ring,
    show 3*((n : ℝ)+2)/2-(a+2)/2=a-1 by dsimp [a]; ring] at h₂
  simp only [hflip] at h₃ h₄
  rw [show 2*((a-1)/2)=a-1 by ring,
    show 3*((n : ℝ)+3)/2-(a-1)/2=a+2 by dsimp [a]; ring] at h₃
  rw [show 2*((a+1)/2)=a+1 by ring,
    show 3*((n : ℝ)+3)/2-(a+1)/2=a+1 by dsimp [a]; ring] at h₄
  have triangle (x y z : ℂ) : ‖x-y‖ ≤ ‖x-z‖ + ‖y-z‖ := by
    simpa [dist_eq_norm] using dist_triangle_right x y z
  refine (triangle _ _ (p (d (a+2) (a-1)))).trans ?_
  rw [norm_sub_rev (p (d (a+1) (a+1)))]
  linarith [triangle (p (d a a)) (p (d (a+2) (a-1))) (p (d 0 (3*(n+2)/2))),
    triangle (p (d (a+2) (a-1))) (p (d (a+1) (a+1))) (p (d (3*(n+3)/2) 0))]

theorem path_telescope (p : B → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (p (diagPath n) - p (diagPath (n+1))) =
      p (d 2 2) - p (diagPath N) := by
  rw [Finset.sum_range_sub' (fun n => p (diagPath n))]
  simp [diagPath]

/-! Periodic quadratic, using circle coordinates in turns. -/

def turn (x : ℝ) : UnitAddCircle := ↑(x / (2*π))
def shift : UnitAddCircle := ↑((1/2 : ℝ))
def base (n : ℤ) : ℂ := 2 * (1 / (n : ℂ)^2) * fourier n shift
def v (x : UnitAddCircle) : ℂ :=
  (π : ℂ)^2/3 + ∑' n : ℤ, base n * fourier n x

theorem turn_add (x y : ℝ) : turn (x+y) = turn x + turn y := by
  unfold turn
  rw [add_div, QuotientAddGroup.mk_add]

theorem fourier_plus (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem base_sum : Summable (fun n : ℤ => ‖base n‖) := by
  have h : Summable (fun n : ℤ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  simpa [base, norm_mul, norm_div, norm_pow, Circle.norm_coe] using h.abs.mul_left 2

theorem v_sum (x y : UnitAddCircle) :
    HasSum (fun n : ℤ => (base n * fourier n y) * fourier n x)
      (v (x+y) - (π : ℂ)^2/3) := by
  rw [v, add_sub_cancel_left]
  have h : Summable (fun n : ℤ => base n * fourier n (x+y)) :=
    Summable.of_norm (by simpa [norm_mul, Circle.norm_coe] using base_sum)
  convert! h.hasSum using 1
  funext n
  rw [fourier_plus]; ring

theorem v_sq {t : ℝ} (ht : |t| ≤ π) : v (turn t) = (t : ℂ)^2 := by
  have hp := pi_pos
  have h : t/(2*π)+1/2 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    constructor <;> field_simp <;> linarith
  have hs := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2)
    (by decide) h).mul_left 2
  rw [bernoulliFun_two, QuotientAddGroup.mk_add] at hs
  have hr : HasSum (fun n : ℤ => base n * fourier n (turn t))
      ((t : ℂ)^2 - (π : ℂ)^2/3) := by
    convert! hs using 1
    · funext n
      rw [fourier_plus]; unfold base turn shift; ring
    · push_cast
      norm_num [mul_pow, Complex.I_sq]
      have : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      ring
  rw [v, hr.tsum_eq]; ring

def bump (x : UnitAddCircle) :=
  2 * v x - v (x+turn (1/2)) - v (x+turn (-(1/2))) + 1/2

theorem bump_zero {t : ℝ} (ht : |t| ≤ 5/2) : bump (turn t) = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have hp := pi_gt_three
  rw [bump, ← turn_add, ← turn_add, v_sq (by exact ht.trans (by linarith)),
    v_sq (by rw [abs_le]; constructor <;> linarith),
    v_sq (by rw [abs_le]; constructor <;> linarith)]
  push_cast; ring

def adjust (i : Fin 3) : ℂ := if i = 0 then ((π:ℂ)^2-4)/2 else 0
def part (i : Fin 3) (x : UnitAddCircle) :=
  (v x - (π:ℂ)^2/3)/4 - adjust i * (bump x - 1/2)
def h (x : Q) := ∑ i, part i (x i)
def coeff (i : Fin 3) (n : ℤ) : ℂ :=
  base n / 4 - adjust i * (2*base n - base n * fourier n (turn (1/2)) -
    base n * fourier n (turn (-(1/2))))

theorem part_sum (i : Fin 3) (x : UnitAddCircle) :
    HasSum (fun n => coeff i n * fourier n x) (part i x) := by
  have hv : HasSum (fun n => base n * fourier n x) (v x - (π:ℂ)^2/3) := by
    simpa only [fourier_eval_zero,mul_one,add_zero] using v_sum x 0
  convert! (hv.div_const 4).sub ((((hv.mul_left 2).sub (v_sum x (turn (1/2)))).sub
    (v_sum x (turn (-(1/2))))).mul_left (adjust i)) using 1
  · funext n; unfold coeff; ring
  · unfold part bump; ring

theorem coeff_sum (i : Fin 3) : Summable (fun n => ‖coeff i n‖) := by
  simpa only [fourier_eval_zero, mul_one] using (part_sum i 0).summable.norm

theorem coeff_zero (i : Fin 3) : coeff i 0 = 0 := by simp [coeff,base]

theorem h_formula (x : Q) :
    h x = ((∑ i, v (x i))-4)/4 - ((π:ℂ)^2-4)/2 * bump (x 0) := by
  simp [h,part,adjust,Fin.sum_univ_three]
  ring

theorem h_mean (ν : Measure Q) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] :
    ∫ x, h x ∂ν = 0 := by
  have hs (i : Fin 3) := hasSum_integral_of_dominated_convergence (μ := ν)
    (F := fun n (x : Q) => coeff i n * fourier n (x i))
    (f := fun x => part i (x i)) (fun n _ => ‖coeff i n‖)
    (fun n => (show Continuous (fun x : Q => coeff i n * fourier n (x i)) by
      fun_prop).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => by simp [Circle.norm_coe])
    (ae_of_all _ fun _ => coeff_sum i) (integrable_const _)
    (ae_of_all _ fun x => part_sum i (x i))
  have hi (i : Fin 3) : Integrable (fun x : Q => part i (x i)) ν := by
    have hc : Continuous (part i) := by
      rw [show part i = fun x => ∑' n, coeff i n * fourier n x from
        funext fun x => (part_sum i x).tsum_eq.symm]
      exact continuous_tsum (fun n => by fun_prop) (coeff_sum i)
        (fun n x => by simp [Circle.norm_coe])
    exact (hc.comp (continuous_apply i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold h
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [← (hs i).tsum_eq]
  suffices he : ∀ n : ℤ, (∫ x : Q, coeff i n * fourier n (x i) ∂ν) = 0 by
    simp_rw [he,tsum_zero]
  intro n
  by_cases hn : n = 0
  · simp [hn,coeff_zero]
  rw [integral_const_mul]
  have ht := integral_add_left_eq_self (μ := ν) (fun x : Q => fourier n (x i))
    (fun _ => (↑((1:ℝ)/2/n) : UnitAddCircle) : Q)
  simp only [Pi.add_apply, add_comm (↑((1:ℝ)/2/n) : UnitAddCircle),
    fourier_add_half_inv_index hn one_pos, integral_neg] at ht
  have hz : (∫ x : Q, fourier n (x i) ∂ν) = 0 := by
    exact CharZero.neg_eq_self_iff.mp ht
  rw [hz,mul_zero]

/-! Normalized area on the two-sphere. Compute the height law by reflections. -/

open scoped Pointwise
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Ω := Metric.sphere (0 : V) 1
abbrev area : Measure Ω := (volume : Measure V).toSphere
def σ : Measure Ω := ProbabilityTheory.cond area univ
instance : IsProbabilityMeasure σ :=
  ProbabilityTheory.cond_isProbabilityMeasure (by
    exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero volume))

theorem unit (x : Ω) : ‖x.val‖ = 1 := by simp

def onSphere (e : V ≃ₗᵢ[ℝ] V) : Ω ≃ₜ Ω where
  toFun x := ⟨e x.val, by simp⟩
  invFun x := ⟨e.symm x.val, by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem area_preserving (e : V ≃ₗᵢ[ℝ] V) : MeasurePreserving (onSphere e) σ σ := by
  have hm := (onSphere e).continuous.measurable
  refine ⟨hm, ?_⟩
  unfold σ ProbabilityTheory.cond
  rw [Measure.restrict_univ, Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply hm hs, area, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (Ioo (0:ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext y
  constructor
  · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨onSphere e x,hx,rfl⟩,(map_smul e r x.val).symm⟩
  · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,hy⟩
    refine ⟨r,hr,_,⟨(onSphere e).symm x,?_,rfl⟩,?_⟩
    · simpa using hx
    · apply e.injective
      exact (map_smul e r _).trans (by change r • e (e.symm x.val) = e y; rwa [e.apply_symm_apply])

def coord (i : Fin 3) (x : Ω) : ℝ := x.val i
theorem cont_coord (i : Fin 3) : Continuous (coord i) := by unfold coord; fun_prop

def axis (i : Fin 3) : V := EuclideanSpace.single i 1
theorem axis_inner (i : Fin 3) (x : V) : ⟪axis i,x⟫ = x i := by
  simp [axis, EuclideanSpace.inner_single_left]

theorem orth_moment (u v : V) (huv : ⟪u,v⟫ = 0) (n : ℕ) :
    ∫ x : Ω, ⟪u,x.val⟫ ^ n * ⟪v,x.val⟫ ∂σ = 0 := by
  let e := (ℝ ∙ v)ᗮ.reflection
  have he : e u = u := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr huv)
  have hv : e v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hr (x : Ω) : ⟪u,(onSphere e x).val⟫ = ⟪u,x.val⟫ := by
    simpa only [he] using! e.inner_map_map u x.val
  have hs (x : Ω) : ⟪v,(onSphere e x).val⟫ = -⟪v,x.val⟫ := by
    have h := e.inner_map_map v x.val
    rw [hv,inner_neg_left] at h
    exact by change ⟪v,e x.val⟫ = _; linarith
  have hi := (area_preserving e).integral_comp (onSphere e).measurableEmbedding
    (fun x : Ω => ⟪u,x.val⟫ ^ n * ⟪v,x.val⟫)
  simp only [hr,hs,mul_neg,integral_neg] at hi
  linarith

theorem mixed_zero (i : Fin 3) (hi : i ≠ 0) (n : ℕ) (t : ℝ) :
    ∫ x, (coord 0 x + t*coord i x)^n * (coord i x - t*coord 0 x) ∂σ = 0 := by
  have hv : ⟪axis 0 + t • axis i, axis i - t • axis 0⟫ = 0 := by
    simp [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      axis, EuclideanSpace.inner_single_left, hi, Ne.symm hi]
  simpa only [inner_add_left,inner_sub_left,real_inner_smul_left,axis_inner,coord]
    using orth_moment _ _ hv n

theorem compact_diff (f g : ℝ → Ω → ℝ) (hf : ∀ t, Continuous (f t))
    (hg : Continuous (Function.uncurry g)) (hd : ∀ t x, HasDerivAt (f · x) (g t x) t) :
    HasDerivAt (fun t => ∫ x, f t x ∂σ) (∫ x, g 0 x ∂σ) 0 := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
    (isCompact_univ (X := Ω))).exists_bound_of_continuousOn hg.continuousOn
  have h0 : Continuous (g 0) := hg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => C) (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    ((hf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    h0.aestronglyMeasurable (ae_of_all _ fun x t ht => hC (t,x) ⟨ht,mem_univ x⟩)
    (integrable_const _) (ae_of_all _ fun x t _ => hd t x)).2

def moment (n : ℕ) := ∫ x, coord 0 x ^ n ∂σ

theorem mixed (i : Fin 3) (hi : i ≠ 0) (n : ℕ) :
    ((n:ℝ)+1) * (∫ x, coord 0 x ^ n * coord i x ^ 2 ∂σ) = moment (n+2) := by
  let f := fun (t : ℝ) x => (coord 0 x + t*coord i x)^(n+1) * (coord i x - t*coord 0 x)
  let g := fun (t : ℝ) x => ((n:ℝ)+1)*(coord 0 x + t*coord i x)^n * coord i x *
    (coord i x - t*coord 0 x) - (coord 0 x + t*coord i x)^(n+1)*coord 0 x
  have hd (t : ℝ) (x : Ω) : HasDerivAt (f · x) (g t x) t := by
    have h₁ := ((hasDerivAt_id' t).mul_const (coord i x)).const_add (coord 0 x)
    have h₂ := ((hasDerivAt_id' t).mul_const (coord 0 x)).const_sub (coord i x)
    simpa [f,g, sub_eq_add_neg] using! (h₁.pow (n+1)).mul h₂
  have h := compact_diff f g (by unfold f coord; intros; fun_prop)
    (by unfold Function.uncurry g coord; fun_prop) hd
  have hzero : (fun t => ∫ x, f t x ∂σ) = fun _ => (0:ℝ) := funext (mixed_zero i hi (n+1))
  rw [hzero] at h
  have he := h.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hg : g 0 = fun x => ((n:ℝ)+1)*(coord 0 x^n * coord i x^2) - coord 0 x^(n+2) := by
    funext x; dsimp [g]; ring
  rw [hg, integral_sub, integral_const_mul] at he
  · exact sub_eq_zero.mp he
  all_goals apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  all_goals unfold coord; fun_prop

theorem moment_step (n : ℕ) :
    ((n:ℝ)+3)*moment (n+2) = ((n:ℝ)+1)*moment n := by
  have h (x : Ω) : coord 0 x^n = coord 0 x^(n+2) +
      coord 0 x^n * coord 1 x^2 + coord 0 x^n * coord 2 x^2 := by
    have hh := EuclideanSpace.real_norm_sq_eq x.val
    rw [unit, Fin.sum_univ_three, one_pow] at hh
    unfold coord
    linear_combination (x.val 0)^n * hh
  have hh : moment n = moment (n+2) + (∫ x, coord 0 x^n * coord 1 x^2 ∂σ)
      + ∫ x, coord 0 x^n * coord 2 x^2 ∂σ := by
    unfold moment
    rw [← integral_add, ← integral_add]
    · exact integral_congr_ae (ae_of_all _ h)
    all_goals apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    all_goals unfold coord; fun_prop
  rw [hh]
  linear_combination -mixed 1 (by decide) n - mixed 2 (by decide) n

theorem moment_value (n : ℕ) :
    2*((n:ℝ)+1)*moment n = 1-(-1:ℝ)^(n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [moment]
  | one =>
    have h : moment 1 = 0 := by
      simpa [moment,coord,axis_inner] using orth_moment 0 (axis 0) (by simp) 0
    norm_num [h]
  | more n ih _ =>
    rw [show n+2+1 = n+1+2 by omega, pow_add (-1:ℝ) _ 2]
    push_cast
    linear_combination 2 * moment_step n + ih

theorem sum_exp (z : ℂ) : HasSum (fun n : ℕ => z^n / n.factorial) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem height_exp (z : ℂ) :
    2*z * (∫ x, Complex.exp (z * coord 0 x) ∂σ) = Complex.exp z - Complex.exp (-z) := by
  have hs := hasSum_integral_of_dominated_convergence (μ := σ)
    (F := fun (n : ℕ) x => (z * (coord 0 x : ℂ))^n / n.factorial)
    (f := fun x => Complex.exp (z * coord 0 x)) (fun n _ => ‖z^n / (n.factorial:ℂ)‖)
    (fun n => (show Continuous (fun x => (z * (coord 0 x : ℂ))^n / n.factorial) by
      unfold coord; fun_prop).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => by
      have hx : ‖(coord 0 x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real]; exact (PiLp.norm_apply_le x.val 0).trans (unit x).le
      rw [norm_div, norm_div, norm_pow, norm_pow, norm_mul]
      gcongr; exact mul_le_of_le_one_right (norm_nonneg _) hx)
    (ae_of_all _ fun _ => (sum_exp z).summable.norm)
    (integrable_const _) (ae_of_all _ fun x => sum_exp _)
  have ht := (hasSum_nat_add_iff' 1).mpr ((sum_exp z).sub (sum_exp (-z)))
  simp only [Finset.sum_range_one,pow_zero,sub_self,sub_zero] at ht
  apply (hs.mul_left (2*z)).unique
  convert! ht using 1
  funext n
  have hv : 2*((n:ℂ)+1)*(moment n:ℂ) = 1-(-1:ℂ)^(n+1) := by exact_mod_cast moment_value n
  simp only [mul_pow, ← Complex.ofReal_pow, integral_div, integral_const_mul,
    integral_complex_ofReal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  change 2*z * (z^n * (moment n:ℂ) / _) = _
  rw [neg_eq_neg_one_mul z, mul_pow]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  linear_combination z^(n+1) * hv

def shell (r : ℝ) (x : Ω) : Q := fun i => turn (r * coord i x)

theorem shell_cont : Continuous (Function.uncurry shell) := by
  unfold Function.uncurry shell turn coord; fun_prop

theorem shell_h {r : ℝ} (hr : |r| ≤ 5/2) (x : Ω) :
    h (shell r x) = ((r:ℂ)^2 - 4)/4 := by
  have hb (i : Fin 3) : |r * coord i x| ≤ 5/2 := by
    have hi : |coord i x| ≤ 1 := (PiLp.norm_apply_le x.val i).trans (unit x).le
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans hr
  have he (i : Fin 3) : v (shell r x i) = ((r * coord i x : ℝ) : ℂ)^2 :=
    v_sq ((hb i).trans (by linarith [pi_gt_three]))
  rw [h_formula,show bump (shell r x 0) = 0 from bump_zero (hb 0)]
  simp_rw [he,Complex.ofReal_mul,mul_pow,← Finset.mul_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, coord, ← EuclideanSpace.real_norm_sq_eq, unit]
  simp

abbrev Freq := Fin 3 → ℤ
abbrev Γ := ℕ →₀ Freq
def wave (m : Freq) : V := WithLp.toLp 2 (fun i => (m i : ℝ))

theorem wave_ge {m : Freq} (hm : m ≠ 0) : 1 ≤ ‖wave m‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  apply le_trans _ (PiLp.norm_apply_le (wave m) i)
  change 1 ≤ ‖(m i : ℝ)‖
  rw [Real.norm_eq_abs, ← Int.cast_abs]
  change m i ≠ 0 at hi
  exact_mod_cast (show (1:ℤ) ≤ |m i| by have := abs_pos.mpr hi; omega)

open UnitAddTorus
theorem character_shell (m : Freq) (r : ℝ) (x : Ω) :
    mFourier m (shell r x) = Complex.exp ((r:ℂ)*Complex.I * (⟪wave m,x.val⟫:ℝ)) := by
  have he (i : Fin 3) :
      fourier (m i) (shell r x i) =
        Complex.exp ((r:ℂ)*Complex.I * (⟪wave m i,x.val i⟫:ℝ)) := by
    rw [shell,turn,fourier_coe_apply]
    simp only [Real.inner_apply, wave, WithLp.ofLp_toLp, coord]
    push_cast
    congr 1
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    field_simp
  change ∏ i, fourier (m i) (shell r x i) = _
  simp_rw [he, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, PiLp.inner_apply]

def S (r : ℝ) (b : Q → ℂ) := ∫ x, b (shell r x) ∂σ
def D (t : ℝ) (b : Q → ℂ) := (S (2+t) b - S 2 b) / t

theorem sphere_fourier (m : Freq) (r : ℝ) : S r (mFourier m) = sinc (r*‖wave m‖) := by
  let a := ‖wave m‖ • axis 0
  let e := (ℝ ∙ (a - wave m))ᗮ.reflection
  have he : e a = wave m := Submodule.reflection_sub (by simp [a,axis,norm_smul])
  have hx (x : Ω) : ⟪wave m,(onSphere e x).val⟫ = ‖wave m‖ * coord 0 x := by
    change ⟪wave m,e x.val⟫ = _
    have hh := e.inner_map_map a x.val
    rw [he] at hh
    exact hh.trans (by rw [show a = ‖wave m‖ • axis 0 from rfl,real_inner_smul_left,axis_inner]; rfl)
  have hh (x : Ω) : mFourier m (shell r (onSphere e x)) =
      Complex.exp (((r*‖wave m‖:ℝ):ℂ)*Complex.I * coord 0 x) := by
    rw [character_shell,hx]
    push_cast; congr 1; ring
  unfold S
  rw [← (area_preserving e).integral_comp (onSphere e).measurableEmbedding
    (fun x => mFourier m (shell r x))]
  simp_rw [hh]
  generalize r * ‖wave m‖ = y
  by_cases hy : y = 0
  · simp [hy]
  have hcy : (y:ℂ) ≠ 0 := by exact_mod_cast hy
  apply mul_left_cancel₀ (show 2*((y:ℂ)*Complex.I) ≠ 0 by simp [hcy])
  rw [height_exp, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, sinc_of_ne_zero hy, Complex.ofReal_div,Complex.ofReal_sin]
  field_simp; ring

theorem sphere_bound {m : Freq} (hm : m ≠ 0) : ‖S 2 (mFourier m)‖ ≤ 1/2 := by
  have hw := wave_ge hm
  rw [sphere_fourier,Complex.norm_real,Real.norm_eq_abs,sinc_of_ne_zero (by linarith),
    abs_div, abs_of_pos (show 0 < 2*‖wave m‖ by linarith),div_le_iff₀ (by linarith)]
  linarith [abs_sin_le_one (2*‖wave m‖)]

theorem sinc_rate {w r : ℝ} (hw : 1 ≤ w) (hr : 2 ≤ r) :
    HasDerivAt (fun s => sin (s*w)/(s*w))
      (cos (r*w)/r - sin (r*w)/(r^2*w)) r ∧
    ‖cos (r*w)/r - sin (r*w)/(r^2*w)‖ ≤ 3/4 := by
  have hp : 0 < r := by linarith
  have hq : 0 < w := by linarith
  constructor
  · have h := (hasDerivAt_id' r).mul_const w
    convert! h.sin.div h (by positivity) using 1
    field_simp
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos hp,
    abs_of_pos (by positivity : 0 < r^2*w)]
  have h₁ : |cos (r*w)|/r ≤ 1/2 := by
    rw [div_le_iff₀ hp]; linarith [abs_cos_le_one (r*w)]
  have h₂ : |sin (r*w)|/(r^2*w) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_sin_le_one (r*w),mul_le_mul_of_nonneg_left hw (sq_nonneg r)]
  linarith

theorem diff_bound {m : Freq} (hm : m ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖D t (mFourier m)‖ ≤ 3/4 := by
  have hw := wave_ge hm
  have hp : 0 < ‖wave m‖ := by linarith
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 2) (b := 2+t) (f := fun s => sin (s*‖wave m‖)/(s*‖wave m‖))
    (f' := fun r => cos (r*‖wave m‖)/r - sin (r*‖wave m‖)/(r^2*‖wave m‖))
    (fun r hr => (sinc_rate hw hr.1).1.hasDerivWithinAt)
    (fun r hr => (sinc_rate hw hr.1).2) (2+t) ⟨by linarith, le_rfl⟩
  rw [D,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ ht,
    sphere_fourier,sphere_fourier,← Complex.ofReal_sub,Complex.norm_real,
    sinc_of_ne_zero (by positivity),sinc_of_ne_zero (by positivity)]
  simpa using hb

/-! A common angular probability for all the tests, including the shifted ones. -/

abbrev Angles := ℕ → Ω
abbrev angular : Measure Angles := Measure.infinitePi (fun _ : ℕ => σ)
def sample (r : ℕ → ℝ) (x : Angles) : P :=
  Multiplicative.ofAdd (fun i => shell (r i) (x i))
def E (r : ℕ → ℝ) (b : P → ℂ) := ∫ x, b (sample r x) ∂angular
def radii (j : ℕ) (t : ℝ) (i : ℕ) := if i = j then 2+t else 2
def R (j : ℕ) (t : ℝ) (b : P → ℂ) := (E (radii j t) b - E (fun _ => 2) b) / t
def charP (γ : Γ) (p : P) : ℂ := ∏ i ∈ γ.support, mFourier (γ i) (p.toAdd i)

theorem product_integral (s : Finset ℕ) (f : ℕ → Ω → ℂ) (hf : ∀ i, Continuous (f i)) :
    (∫ x : Angles, ∏ i ∈ s, f i (x i) ∂angular) = ∏ i ∈ s, ∫ y, f i y ∂σ := by
  let F := fun x : (s → Ω) => ∏ i : s, f i (x i)
  have hF : Continuous F := by unfold F; fun_prop
  have h₁ := integral_restrict_infinitePi (fun _ : ℕ => σ) (s := s)
    (f := F) hF.aestronglyMeasurable
  have h₂ := integral_fintype_prod_eq_prod (fun (i : s) => f i)
    (μ := fun _ => σ)
  have lhs (x : Angles) : (∏ i ∈ s, f i (x i)) = F (s.restrict x) :=
    (s.prod_coe_sort (fun i => f i (x i))).symm
  simp_rw [lhs]
  exact (h₁.trans h₂).trans (s.prod_coe_sort (fun i => ∫ y, f i y ∂σ))

theorem E_char (γ : Γ) (r : ℕ → ℝ) :
    E r (charP γ) = ∏ i ∈ γ.support, S (r i) (mFourier (γ i)) := by
  apply product_integral γ.support (fun i x => mFourier (γ i) (shell (r i) x))
  intro i
  exact (mFourier (γ i)).continuous.comp
    (shell_cont.comp (continuous_const.prodMk continuous_id))

theorem R_char (γ : Γ) (j : ℕ) (t : ℝ) :
    R j t (charP γ) = if j ∈ γ.support then
      D t (mFourier (γ j)) * ∏ i ∈ γ.support.erase j, S 2 (mFourier (γ i)) else 0 := by
  rw [R,E_char,E_char]
  split_ifs with hj
  · rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ (fun i =>
      S 2 (mFourier (γ i))) hj]
    have he : (∏ i ∈ γ.support.erase j, S (radii j t i) (mFourier (γ i))) =
        ∏ i ∈ γ.support.erase j, S 2 (mFourier (γ i)) := by
      exact Finset.prod_congr rfl fun i hi => by rw [radii,if_neg (Finset.mem_erase.mp hi).1]
    rw [he, radii, if_pos rfl, D]
    ring
  · have he : (∏ i ∈ γ.support, S (radii j t i) (mFourier (γ i))) =
        ∏ i ∈ γ.support, S 2 (mFourier (γ i)) :=
      Finset.prod_congr rfl fun i hi => by
        rw [radii, if_neg (show i ≠ j by rintro rfl; contradiction)]
    rw [he,sub_self,zero_div]

theorem count_bound (k : ℕ) : (k:ℝ) * (1/2:ℝ)^(k-1) ≤ 1 := by
  cases k with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,one_div,inv_pow, ← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)

theorem joint_bound (γ : Γ) {t : ℝ} (ht : 0 < t) :
    ∑' j, ‖R j t (charP γ)‖ ≤ 3/4 := by
  rw [tsum_eq_sum (s := γ.support) (fun j hj => by simp [R_char,hj])]
  refine (Finset.sum_le_sum (g := fun _ => 3/4 * (1/2:ℝ)^(γ.support.card-1)) ?_).trans ?_
  · intro j hj
    rw [R_char, if_pos hj,norm_mul,norm_prod]
    refine mul_le_mul (diff_bound (Finsupp.mem_support_iff.mp hj) ht) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    rw [← Finset.card_erase_of_mem hj, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i hi => sphere_bound (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hi).2))
  · rw [Finset.sum_const,nsmul_eq_mul]
    nlinarith [count_bound γ.support.card]

theorem h_select (i j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (x : Angles) :
    h ((sample (radii j t) x).toAdd i) = if i = j then (t:ℂ)*(1+t/4) else 0 := by
  change h (shell (radii j t i) (x i)) = _
  unfold radii
  split_ifs <;> rw [shell_h (by rw [abs_le]; constructor <;> linarith)] <;> push_cast <;> ring

theorem joint_finite (γ : Γ) {t : ℝ} (ht : 0 < t) (s : Finset ℕ) :
    ∑ j ∈ s, ‖R j t (charP γ)‖ ≤ 3/4 := by
  have hf : Summable (fun j => ‖R j t (charP γ)‖) := by
    apply summable_of_hasFiniteSupport
    apply γ.support.finite_toSet.subset
    intro j hj
    by_contra hn
    exact hj (by simp [R_char,show j ∉ γ.support from hn])
  exact (hf.sum_le_tsum s fun _ _ => norm_nonneg _).trans (joint_bound γ ht)

/-- A difference quotient only samples a single summand of F. -/
theorem extract (U : P → ℂ) (f : ℕ → ℂ) (j : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hU : Integrable (fun x => U (sample (radii j t) x)) angular) :
    let F := fun p : P => ∑' i, f i * h (p.toAdd i)
    R j t (fun p => U p * F p - F p) =
      (1+(t:ℂ)/4) * (E (radii j t) U - 1) * f j := by
  intro F
  have ha (x : Angles) : F (sample (radii j t) x) = f j * ((t:ℂ)*(1+t/4)) := by
    unfold F
    rw [tsum_eq_single j]
    · rw [h_select _ _ ht.le ht',if_pos rfl]
    · intro i hi; rw [h_select _ _ ht.le ht',if_neg hi,mul_zero]
  have hb (x : Angles) : F (sample (fun _ => 2) x) = 0 := by
    unfold F
    suffices he : ∀ i, f i * h ((sample (fun _ => 2) x).toAdd i) = 0 by simp_rw [he,tsum_zero]
    intro i
    change f i * h (shell 2 (x i)) = 0
    rw [shell_h (by norm_num)]
    norm_num
  unfold R E
  simp_rw [ha,hb,mul_zero,sub_zero,integral_zero,sub_zero]
  rw [integral_sub (hU.mul_const _) (integrable_const _),integral_mul_const,integral_const]
  simp only [probReal_univ,one_smul]
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-! SO(3) and a compactly supported C × P invariant vector on H itself. -/

def C : Subgroup B where
  carrier := {g | g.valᵀ = (g⁻¹).val}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change x.valᵀ = (x⁻¹).val at hx
    change y.valᵀ = (y⁻¹).val at hy
    change (x*y).valᵀ = ((x*y)⁻¹).val
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.transpose_mul,hx,hy,mul_inv_rev,
      Matrix.SpecialLinearGroup.coe_mul]
  inv_mem' := by
    intro x hx
    change x.valᵀ = (x⁻¹).val at hx
    change (x⁻¹).valᵀ = ((x⁻¹)⁻¹).val
    rw [inv_inv,← hx,Matrix.transpose_transpose]

theorem mem_C (g : B) : g ∈ C ↔ SO g := by
  rw [SO_iff]
  change g.valᵀ = (g⁻¹).val ↔ _
  constructor
  · intro h
    rw [h,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one]
  · intro h
    have ht := congrArg (fun A : Mat => (g⁻¹).val * A) h
    simpa only [← mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one,one_mul,mul_one] using ht

theorem compact_C : IsCompact (C : Set B) := by
  let : SeminormedAddCommGroup Mat := Matrix.seminormedAddCommGroup
  let : ProperSpace Mat := pi_properSpace
  have hc : Continuous (fun x : B => x.val) := continuous_subtype_val
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
    (isCompact_closedBall (0:Mat) 1)).of_isClosed_subset
    (isClosed_eq hc.matrix_transpose (hc.comp (show Continuous (fun g : B => g⁻¹) by fun_prop))) ?_
  intro g hg
  change g.val ∈ Metric.closedBall (0:Mat) 1
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  intro i j
  have hr := congrArg (fun A : Mat => A i i) ((SO_iff g).mp ((mem_C g).mp hg))
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at hr
  have h : g.val i j ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun k => g.val i k ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq hr
  rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith

abbrev Hilbert := Lp ℂ 2 μ
def translate (g : H) : Hilbert →ₗᵢ[ℂ] Hilbert :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹)

theorem invariant_vector : ∃ ξ : Hilbert, ‖ξ‖ = 1 ∧
    ∀ k : B, SO k → ∀ p : P, translate (k,p) ξ = ξ := by
  let K : Subgroup H := C.prod ⊤
  have hK : IsCompact (K : Set H) := compact_C.prod (isCompact_univ (X := P))
  obtain ⟨s,hs,hs'⟩ := exists_compact_mem_nhds (1:H)
  let A := (K : Set H) * s
  have hA : IsCompact A := hK.mul hs
  have hmem : A ∈ 𝓝 (1:H) := mem_of_superset hs' fun x hx =>
    ⟨1,K.one_mem,x,hx,one_mul _⟩
  have hpos : 0 < μ.real A := ENNReal.toReal_pos
    (μ.measure_pos_of_mem_nhds hmem).ne' hA.measure_lt_top.ne
  let v : Hilbert := indicatorConstLp 2 hA.measurableSet hA.measure_lt_top.ne (1:ℂ)
  have hv : v ≠ 0 := by
    apply norm_pos_iff.mp
    unfold v
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one]
    positivity
  refine ⟨(‖v‖⁻¹:ℂ) • v,norm_smul_inv_norm hv,?_⟩
  intro k hk p
  have hg : (k,p) ∈ K := ⟨(mem_C k).mpr hk,Subgroup.mem_top _⟩
  have hmul {g x : H} (h : g ∈ K) (hx : x ∈ A) : g*x ∈ A := by
    obtain ⟨y,hy,z,hz,rfl⟩ := hx
    exact ⟨g*y,K.mul_mem h hy,z,hz,mul_assoc ..⟩
  have he (x : H) : (k,p)⁻¹*x ∈ A ↔ x ∈ A := by
    refine ⟨fun hx => ?_,hmul (K.inv_mem hg)⟩
    simpa only [mul_inv_cancel_left] using hmul hg hx
  rw [map_smul]
  congr 1
  apply Lp.ext
  have hm := measurePreserving_mul_left μ (k,p)⁻¹
  have hcoe : ⇑v =ᵐ[μ] A.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_compMeasurePreserving v hm,
    hm.quasiMeasurePreserving.ae hcoe,hcoe] with x hu hw hx
  change Lp.compMeasurePreserving _ hm v x = v x
  rw [hu, Function.comp_apply,hw,hx]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem ((he x).mpr h),Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt (he x).mp h),Set.indicator_of_notMem h]

/-! Character subspaces of the regular representation. -/

theorem translate_mul (g k : H) (a : Hilbert) :
    translate (g*k) a = translate g (translate k a) := by
  have hc := Lp.compMeasurePreserving_comp_apply a (measurePreserving_mul_left μ k⁻¹)
    (measurePreserving_mul_left μ g⁻¹)
  change Lp.compMeasurePreserving _ (measurePreserving_mul_left μ (g*k)⁻¹) a =
    Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹)
      (Lp.compMeasurePreserving _ (measurePreserving_mul_left μ k⁻¹) a)
  rw [← hc]
  simp only [mul_inv_rev,mul_assoc,Function.comp_def]

theorem translate_one (a : Hilbert) : translate 1 a = a := by
  have ht := translate_mul 1 1 a
  rw [one_mul] at ht
  exact ((translate 1).injective ht).symm

theorem translate_cont (a : Hilbert) : Continuous (fun g => translate g a) := by
  let f := fun g : H => (⟨fun x => g⁻¹ * x,by fun_prop⟩ : C(H,H))
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun x : H × H => x.1⁻¹ * x.2)
    fun_prop)
  exact (continuous_const (y := a)).compMeasurePreservingLp hf
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num)

theorem charP_cont (γ : Γ) : Continuous (charP γ) := by
  apply continuous_finsetProd
  intro i _
  exact (mFourier _).continuous.comp ((continuous_apply _).comp continuous_toAdd)

def χ (γ : Γ) : C(P,ℂ) := ⟨charP γ,charP_cont γ⟩

theorem charP_prod (γ : Γ) (p : P) {s : Finset ℕ} (hs : γ.support ⊆ s) :
    charP γ p = ∏ i ∈ s, mFourier (γ i) (p.toAdd i) := by
  apply Finset.prod_subset hs
  intro i _ hi
  have hi : γ i = 0 := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)
  rw [hi,mFourier_zero]; rfl

theorem χ_add (γ δ : Γ) : χ (γ+δ) = χ γ * χ δ := by
  ext1 p
  change charP _ _ = charP _ _ * charP _ _
  rw [charP_prod _ _ (Finsupp.support_add), charP_prod γ p (show γ.support ⊆ γ.support ∪ δ.support from Finset.subset_union_left),
    charP_prod δ p (show δ.support ⊆ γ.support ∪ δ.support from Finset.subset_union_right)]
  simp only [Finsupp.add_apply,mFourier_add,Finset.prod_mul_distrib]

theorem χ_neg (γ : Γ) : χ (-γ) = star (χ γ) := by
  ext1 p
  simp only [χ,ContinuousMap.coe_mk,charP,Finsupp.support_neg,Finsupp.neg_apply,
    mFourier_neg,ContinuousMap.star_apply, star_prod,starRingEnd_apply]

theorem χ_mul (γ : Γ) (p q : P) : χ γ (p*q) = χ γ p * χ γ q := by
  simp only [χ,charP,ContinuousMap.coe_mk,mFourier,show (p*q).toAdd = p.toAdd + q.toAdd from rfl,
    Pi.add_apply,fourier_plus,Finset.prod_mul_distrib]

theorem χ_single (j : ℕ) (m : Freq) (p : P) :
    χ (Finsupp.single j m) p = mFourier m (p.toAdd j) := by
  change charP _ _ = _
  rw [charP_prod _ _ Finsupp.support_single_subset, Finset.prod_singleton,Finsupp.single_eq_same]

open Algebra Submodule in
theorem dense_characters : (span ℂ (range χ)).topologicalClosure = ⊤ := by
  let A : StarSubalgebra ℂ C(P,ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range χ)
      star_mem' := by
        change Algebra.adjoin ℂ (range χ) ≤ star (Algebra.adjoin ℂ (range χ))
        refine adjoin_le ?_
        rintro _ ⟨γ,rfl⟩
        exact subset_adjoin ⟨-γ,χ_neg γ⟩ }
  have hs : A.toSubalgebra.toSubmodule = span ℂ (range χ) := by
    apply adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0,?_⟩ ?_ hx
    · ext1 p; simp [χ,charP]
    · rintro _ _ _ _ ⟨γ,rfl⟩ ⟨δ,rfl⟩
      exact ⟨γ+δ,χ_add γ δ⟩
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : x.toAdd ≠ y.toAdd := fun h => hxy (congrArg Multiplicative.ofAdd h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
    let γ : Γ := Finsupp.single i (Pi.single j 1)
    refine ⟨_, ⟨χ γ, subset_adjoin ⟨γ,rfl⟩, rfl⟩, ?_⟩
    change χ γ x ≠ χ γ y
    unfold γ
    rw [χ_single,χ_single,mFourier_single,mFourier_single,fourier_one,fourier_one,
      Ne]
    exact fun he => hj (AddCircle.injective_toCircle one_ne_zero (Subtype.ext he))
  rw [← hs]
  exact congrArg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep)

def Eigen (γ : Γ) (a : Hilbert) : Prop := ∀ p : P, translate (1,p) a = χ γ p • a

theorem eig_orth {γ δ : Γ} {a b : Hilbert} (ha : Eigen γ a) (hb : Eigen δ b)
    (hne : χ γ ≠ χ δ) : inner ℂ a b = 0 := by
  obtain ⟨p,hp⟩ : ∃ p, χ γ p ≠ χ δ p := by
    by_contra! he; exact hne (ContinuousMap.ext he)
  have hu : star (χ γ p) * χ γ p = 1 := by
    rw [← ContinuousMap.star_apply,← χ_neg,← ContinuousMap.mul_apply,← χ_add,neg_add_cancel]
    simp [χ,charP]
  have h := (translate (1,p)).inner_map_map a b
  rw [ha p,hb p,inner_smul_left,inner_smul_right,starRingEnd_apply] at h
  by_contra hn
  apply hp
  apply mul_left_cancel₀ (show star (χ γ p) ≠ 0 from left_ne_zero_of_mul_eq_one hu)
  apply mul_right_cancel₀ hn
  rw [hu,one_mul,mul_assoc,h]

abbrev νP : Measure P := Measure.haar

def average (γ : Γ) (a : Hilbert) : Hilbert :=
  ∫ p : P, star (χ γ p) • translate (1,p) a ∂νP

theorem eigen_average (γ : Γ) (a : Hilbert) : Eigen γ (average γ a) := by
  intro q
  unfold average
  rw [← LinearIsometry.integral_comp_comm, ← integral_smul]
  conv_rhs =>
    rw [← integral_mul_left_eq_self (μ := νP)
      (fun p => χ γ q • star (χ γ p) • translate (1,p) a) q]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [map_smul,← translate_mul,show ((1:B),q)*((1:B),p) = ((1:B),q*p) by simp,
    χ_mul,star_mul',smul_smul, ← mul_assoc]
  have hq : χ γ q * star (χ γ q) = 1 := by
    rw [← ContinuousMap.star_apply,← χ_neg,← ContinuousMap.mul_apply,← χ_add,add_neg_cancel]
    simp [χ,charP]
  rw [hq,one_mul]

theorem dense_eigen :
    (Submodule.span ℂ {a : Hilbert | ∃ γ, Eigen γ a}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro a ha
  have hc : Continuous (fun p : P => translate (1,p) a) :=
    (translate_cont a).comp (continuous_const.prodMk continuous_id)
  let F : C(P,ℂ) := ⟨fun p => inner ℂ a (translate (1,p) a), continuous_const.inner hc⟩
  let T : C(P,ℂ) →L[ℂ] Lp ℂ 2 νP := ContinuousMap.toLp 2 νP ℂ
  let L := (innerSL ℂ (T F)).comp T
  have hk : Submodule.span ℂ (range χ) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨γ,rfl⟩
    change inner ℂ (T F) (T (χ γ)) = 0
    apply inner_eq_zero_symm.mp
    rw [MeasureTheory.L2.inner_def]
    have hm := Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span (show average γ a ∈ {v : Hilbert | ∃ δ, Eigen δ v}
        from ⟨γ,eigen_average γ a⟩)) ha
    have hi : Integrable (fun p : P => star (χ γ p) • translate (1,p) a) νP :=
      ((χ γ).continuous.star.smul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold average at hm
    rw [← integral_inner hi] at hm
    refine Eq.trans (integral_congr_ae ?_) hm
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) νP (χ γ),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) νP F] with p h₁ h₂
    change inner ℂ (T (χ γ) p) (T F p) = _
    rw [show T (χ γ) p = χ γ p from h₁,show T F p = F p from h₂,
      inner_smul_right,RCLike.inner_apply',starRingEnd_apply]
    rfl
  have hcl := Submodule.topologicalClosure_minimal _ hk L.isClosed_ker
  rw [dense_characters] at hcl
  have hz : inner ℂ (T F) (T F) = 0 := hcl Submodule.mem_top
  have hF : F = 0 := ContinuousMap.toLp_injective νP
    ((inner_self_eq_zero.mp hz).trans (map_zero T).symm)
  have h0 : inner ℂ a (translate (1,1) a) = 0 := congrArg (fun f : C(P,ℂ) => f 1) hF
  rw [show ((1:B),(1:P)) = (1:H) from rfl,translate_one] at h0
  exact inner_self_eq_zero.mp h0

theorem χ_injective : Function.Injective χ := by
  intro γ δ he
  by_contra hne
  let α := γ - δ
  have hn : α ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i,hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra! h
    exact hn (Finsupp.ext h)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  change α i k ≠ 0 at hk
  let t := (↑((1:ℝ)/2/(α i k)) : UnitAddCircle)
  let p : P := Multiplicative.ofAdd (Pi.single i (Pi.single k t))
  have hα : χ α = 1 := by
    rw [show α = γ + -δ from sub_eq_add_neg _ _,χ_add,he,← χ_add,add_neg_cancel]
    ext1 x; simp [χ,charP]
  have hh : charP α p = -1 := by
    rw [charP,Finset.prod_eq_single_of_mem i (Finsupp.mem_support_iff.mpr hi)]
    · change (∏ j, fourier (α i j) ((Pi.single i (Pi.single k t) : ℕ → Q) i j)) = _
      rw [Pi.single_eq_same,Finset.prod_eq_single_of_mem k (Finset.mem_univ k)]
      · rw [Pi.single_eq_same]
        simpa only [zero_add,fourier_eval_zero] using
          fourier_add_half_inv_index hk one_pos (0:UnitAddCircle)
      · intro j _ hj; rw [Pi.single_eq_of_ne hj,fourier_eval_zero]
    · intro j _ hj
      change mFourier (α j) ((Pi.single i (Pi.single k t) : ℕ → Q) j) = _
      rw [Pi.single_eq_of_ne hj]
      simp only [mFourier,ContinuousMap.coe_mk,Pi.zero_apply,fourier_eval_zero,
        Finset.prod_const_one]
  change χ α p = -1 at hh
  rw [hα,ContinuousMap.one_apply] at hh
  norm_num at hh

theorem translate_coeff (a b : Hilbert) (g : H) :
    coefficient μ a b g = inner ℂ b (translate g a) := by
  rw [MeasureTheory.L2.inner_def,coefficient]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving a (measurePreserving_mul_left μ g⁻¹)]
    with x hx
  change a (g⁻¹*x) * star (b x) = inner ℂ (b x)
    (Lp.compMeasurePreserving _ (measurePreserving_mul_left μ g⁻¹) a x)
  rw [hx,RCLike.inner_apply,starRingEnd_apply]
  rfl

theorem path_lower (p : B → ℂ) (hp : Tendsto p (cocompact B) (𝓝 0))
    {A : ℝ} (cost : ℕ → ℝ)
    (hc : ∀ n, ‖p (diagPath n) - p (diagPath (n+1))‖ ≤ cost n)
    (hA : ∀ N, ‖1-p (d 2 2)‖ + ∑ n ∈ Finset.range N, cost n ≤ A) :
    1 ≤ A := by
  have hlim : Tendsto (fun n => ‖1-p (diagPath n)‖) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℂ))).sub (hp.comp diagPath_escape)).norm
  apply le_of_tendsto hlim
  filter_upwards with N
  have ht := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (p (d 2 2)) (p (diagPath N))
  refine ht.trans (le_trans (add_le_add le_rfl ?_) (hA N))
  rw [← path_telescope p N]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hc n))

theorem sqrt_ratio {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) :
    √(6*ratio r q) ≤ √6 * exp (-(r-q)/2) := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 6)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  rw [sqrt_le_iff,← exp_nat_mul]
  exact ⟨(exp_pos _).le,(ratio_bounds hr hq hqr).2.1.trans_eq
    (congrArg exp (by push_cast; ring))⟩

/-- The scalar Fourier expansion ready for use in the coefficient pair. -/
def freq (j : ℕ) (i : Fin 3) (n : ℤ) : Γ := Finsupp.single j (Pi.single i n)

theorem χ_freq (j : ℕ) (i : Fin 3) (n : ℤ) (p : P) :
    χ (freq j i n) p = fourier n (p.toAdd j i) := by
  rw [freq,χ_single]
  change ∏ k, fourier ((Pi.single i n : Freq) k) (p.toAdd j k) = _
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same]
  · intro k _ hk; rw [Pi.single_eq_of_ne hk,fourier_zero]

theorem h_expansion (j : ℕ) (p : P) :
    h (p.toAdd j) = ∑ i, ∑' n, coeff i n * χ (freq j i n) p := by
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [χ_freq]
  exact (part_sum i _).tsum_eq.symm

theorem rev3_matrix (s t : ℝ) :
    rev3.val * ((d t s)⁻¹).val * rev3.valᵀ = (d s t).val := by
  rw [rev3_transpose]
  exact congrArg (fun g : B => g.val) (rev3_flip s t)

theorem flip_biinvariant (p : B → ℂ)
    (h : ∀ l g m : B, SO l → SO m → p (l*g*m) = p g) (s t : ℝ) :
    p ((d s t)⁻¹) = p (d t s) := by
  rw [← rev3_flip t s, h _ _ _ SO_rev3 SO_rev3]

theorem S_zero (r : ℝ) : S r (mFourier (0 : Freq)) = 1 := by
  rw [mFourier_zero]
  simp [S]

theorem D_zero (t : ℝ) : D t (mFourier (0 : Freq)) = 0 := by
  rw [D,S_zero,S_zero,sub_self,zero_div]

theorem D_bound (m : Freq) {t : ℝ} (ht : 0 < t) : ‖D t (mFourier m)‖ ≤ 3/4 := by
  by_cases hm : m = 0
  · rw [hm,D_zero,norm_zero]; norm_num
  exact diff_bound hm ht

theorem R_bound (γ : Γ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖R j t (charP γ)‖ ≤ 3/4 := by simpa using joint_finite γ ht {j}

/-! The angular form of the arcsine comparison. Only an interior derivative is
needed. The two end intervals account for the entire loss of mass. -/

def arc (a b : ℝ) (F : ℝ → ℝ) := (∫ t in (0:ℝ)..π, F (a+b*cos t)) / π

theorem angular_speed {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (ht : t ∈ Ioo 0 π) :
    ∃ d : ℝ, d ≤ 1 ∧ HasDerivAt (fun s => arccos (a+b*cos s)) d t := by
  rcases hb.eq_or_lt with h|h
  · subst b; exact ⟨0,zero_le_one,by simpa using hasDerivAt_const t (arccos a)⟩
  have hc : -1 < cos t := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
  have hd : cos t < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  have h₁ : -1 < a+b*cos t := by nlinarith
  have h₂ : a+b*cos t < 1 := by nlinarith
  have hp : 0 < 1-(a+b*cos t)^2 := by nlinarith
  have hs : b*sin t ≤ √(1-(a+b*cos t)^2) := by
    apply le_sqrt_of_sq_le
    have hm : 2*a*b*cos t ≤ 2*a*b := mul_le_of_le_one_right (by positivity) hd.le
    have hu : (a+b)^2 ≤ 1 := by nlinarith
    nlinarith [congrArg (fun y => b^2*y) (sin_sq_add_cos_sq t)]
  have hder := (hasDerivAt_arccos h₁.ne' h₂.ne).comp t
    (((hasDerivAt_cos t).const_mul b).const_add a)
  refine ⟨_,?_,hder⟩
  convert! (div_le_one (sqrt_pos.mpr hp)).mpr hs using 1
  ring

theorem primitive_deriv (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem arc_lower {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    {F : ℝ → ℝ} (hc : Continuous F) (hF : ∀ x, |F x| ≤ M) :
    arc 0 1 F - arc a b F ≤ 2*M*(π-arccos (a-b)+arccos (a+b))/π := by
  let u := fun t => arccos (a+b*cos t)
  let f := fun t => F (a+b*cos t)
  let g := fun t => F (cos t)
  let A := fun t => ∫ s in (0:ℝ)..t, f s
  let G := fun t => ∫ s in (0:ℝ)..t, g s
  let W := fun t => A t - G (u t) + M*(t-u t)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hA : Continuous A := (intervalIntegral.differentiable_integral_of_continuous hf).continuous
  have hG : Continuous G := (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have hder (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) π)) :
      ∃ d : ℝ, HasDerivAt W d t ∧ 0 ≤ d := by
    rw [interior_Icc] at ht
    obtain ⟨d,hd,hdu⟩ := angular_speed ha hb hab ht
    have he : g (u t) = f t := by
      unfold g u f
      rw [cos_arccos (by nlinarith [neg_one_le_cos t]) (by nlinarith [cos_le_one t])]
    refine ⟨_, ((primitive_deriv f hf t).sub ((primitive_deriv g hg (u t)).comp t hdu)).add
      (((hasDerivAt_id' t).sub hdu).const_mul M), ?_⟩
    rw [he]
    have hn : 0 ≤ f t + M := by
      unfold f
      linarith [(abs_le.mp (hF (a+b*cos t))).1]
    nlinarith
  have hW : MonotoneOn W (Icc 0 π) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold W; fun_prop)
      (fun t ht => (hder t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨d,hd,hn⟩ := hder t ht
        rwa [hd.deriv])
  have hw := hW (left_mem_Icc.mpr pi_pos.le) (right_mem_Icc.mpr pi_pos.le) pi_pos.le
  have h₀ : |G (u 0)| ≤ M*u 0 := by
    simpa only [sub_zero,abs_of_nonneg (show 0 ≤ u 0 from arccos_nonneg _),Real.norm_eq_abs]
      using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u 0) (f := g)
        (C := M) (fun x _ => by rw [Real.norm_eq_abs]; exact hF _)
  have hπ : |G π - G (u π)| ≤ M*(π-u π) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := u π) (b := π)
      (f := g) (C := M) (fun x _ => by rw [Real.norm_eq_abs]; exact hF _)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ π-u π from sub_nonneg.mpr (arccos_le_pi _))] at hh
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 (u π)) (hg.intervalIntegrable (u π) π)
    unfold G; rw [← he,add_sub_cancel_left]; exact hh
  have h0 : A 0 = 0 := by simp [A]
  have hu0 : u 0 = arccos (a+b) := by simp [u]
  have huπ : u π = arccos (a-b) := by simp [u,sub_eq_add_neg]
  have hb0 : arc 0 1 F = G π / π := by simp [arc,G,g]
  rw [hb0,← hu0,← huπ]
  change G π / π - A π / π ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  unfold W at hw
  linarith [(abs_le.mp hπ).2,(abs_le.mp h₀).2]

theorem arc_variation {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    {F : ℝ → ℝ} (hc : Continuous F) (hF : ∀ x, |F x| ≤ M) :
    |arc a b F - arc 0 1 F| ≤ 2*M*(π-arccos (a-b)+arccos (a+b))/π := by
  have hn := arc_lower ha hb hab hc.neg (M := M) (fun x => by simpa using hF x)
  have he (s t : ℝ) : arc s t (-F) = -arc s t F := by
    simp [arc,intervalIntegral.integral_neg,neg_div]
  rw [he,he] at hn
  exact abs_le.mpr ⟨by linarith [arc_lower ha hb hab hc hF], by linarith⟩

theorem arc_chord {z : ℝ} (hz : |z| ≤ 1) : 4 * arcsin |z| / π ≤ 2*|z| := by
  have h := mul_le_sin (arcsin_nonneg.mpr (abs_nonneg z)) (arcsin_le_pi_div_two |z|)
  rw [sin_arcsin (by linarith [abs_nonneg z]) hz] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at h
  rw [div_le_iff₀ pi_pos]; linarith

theorem wing_sq {z : ℝ} (hz : |z| ≤ 1) : wing z ^ 2 = 1-z^2 := by
  apply sq_sqrt
  nlinarith [sq_abs z,abs_nonneg z]

theorem wing_bounds {z : ℝ} (hz : |z| ≤ 1) : 0 ≤ wing z ∧ wing z ≤ 1 := by
  have h : 0 ≤ wing z := sqrt_nonneg _
  exact ⟨h,by nlinarith [wing_sq hz]⟩

theorem arc_same {z M : ℝ} (hz : |z| ≤ 1)
    {F : ℝ → ℝ} (hc : Continuous F) (hF : ∀ x, |F x| ≤ M) :
    |arc (z*z) (wing z * wing z) F - arc 0 1 F| ≤ 4*arcsin |z|/π * M := by
  have he : z*z + wing z*wing z = 1 := by nlinarith [wing_sq hz]
  have h0 := arcsin_nonneg.mpr (abs_nonneg z)
  have h1 := arcsin_le_pi_div_two |z|
  have h : arccos (z*z-wing z*wing z) = π-2*arcsin |z| := by
    have heq : z*z-wing z*wing z = cos (π-2*arcsin |z|) := by
      rw [cos_pi_sub,cos_two_mul_eq_one_sub,sin_arcsin (by linarith [abs_nonneg z]) hz]
      nlinarith [sq_abs z]
    rw [heq,arccos_cos (by linarith) (by linarith)]
  refine (arc_variation (mul_self_nonneg z) (mul_self_nonneg _) he.le hc hF).trans_eq ?_
  rw [h,he,arccos_one]; ring

theorem arc_cross {z M : ℝ} (hz : |z| ≤ 1)
    {F : ℝ → ℝ} (hc : Continuous F) (hF : ∀ x, |F x| ≤ M) :
    |arc 0 (wing z) F - arc 0 1 F| ≤ 4*arcsin |z|/π * M := by
  obtain ⟨hw,hw'⟩ := wing_bounds hz
  have h : arccos (wing z) = arcsin |z| := by
    rw [arccos_eq_arcsin hw,wing_sq hz,sub_sub_cancel, sqrt_sq_eq_abs]
  refine (arc_variation le_rfl hw (by linarith) hc hF).trans_eq ?_
  rw [zero_sub,zero_add,arccos_neg,h]; ring

/-! The stabilizer of the first axis. -/
local instance : CompactSpace C := isCompact_iff_compactSpace.mp compact_C

def entry (g : B) : ℝ := g.val 0 0

theorem entry_cont : Continuous entry :=
  (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

theorem inv_mat {g : B} (hg : g ∈ C) : (g⁻¹).val = g.valᵀ := Eq.symm hg

theorem entry_inv {g : B} (hg : g ∈ C) : entry g⁻¹ = entry g := by
  rw [entry, inv_mat hg]; rfl

theorem col_sq {g : B} (hg : g ∈ C) (j : Fin 3) :
    g.val 0 j ^ 2 + g.val 1 j ^ 2 + g.val 2 j ^ 2 = 1 := by
  have h : g.valᵀ * g.val = 1 := by
    rw [← inv_mat hg,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hh := congrArg (fun A : Mat => A j j) h
  simpa [Matrix.mul_apply,Fin.sum_univ_three,sq,add_assoc] using hh

theorem entry_le {g : B} (hg : g ∈ C) : |entry g| ≤ 1 := by
  have h := col_sq hg 0
  unfold entry
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (g.val 1 0),sq_nonneg (g.val 2 0)]

theorem transverse_zero {g : B} (hg : g ∈ C) (h : entry g = 1) :
    g.val 1 0 = 0 ∧ g.val 2 0 = 0 := by
  have hh := col_sq hg 0
  unfold entry at h
  rw [h] at hh
  constructor <;> nlinarith [sq_nonneg (g.val 1 0),sq_nonneg (g.val 2 0)]

def K : Subgroup B where
  carrier := {g | g ∈ C ∧ entry g = 1}
  one_mem' := ⟨C.one_mem,by simp [entry]⟩
  mul_mem' := by
    rintro g k ⟨hg,hg'⟩ ⟨hk,hk'⟩
    refine ⟨C.mul_mem hg hk,?_⟩
    obtain ⟨h₁,h₂⟩ := transverse_zero hk hk'
    unfold entry at *
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,Fin.sum_univ_three,h₁,h₂,hg',hk']
    ring
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    exact ⟨C.inv_mem hg,(entry_inv hg).trans hg'⟩

theorem K_sub : K ≤ C := fun _ h => h.1
theorem K_entry (k : K) : entry k.val = 1 := k.property.2

theorem compact_K : IsCompact (K : Set B) :=
  compact_C.inter_right (isClosed_eq entry_cont continuous_const)

local instance : CompactSpace K := isCompact_iff_compactSpace.mp compact_K

theorem K_row (k : K) : k.val.val 0 1 = 0 ∧ k.val.val 0 2 = 0 := by
  have h := transverse_zero (K_sub (k⁻¹).property) (K_entry k⁻¹)
  rw [Subgroup.coe_inv,inv_mat (K_sub k.property)] at h
  exact h

theorem K_col (k : K) : k.val.val 1 0 = 0 ∧ k.val.val 2 0 = 0 :=
  transverse_zero (K_sub k.property) (K_entry k)

theorem entry_left (k : K) (g : B) : entry (k.val*g) = entry g := by
  obtain ⟨h₁,h₂⟩ := K_row k
  have h := K_entry k
  unfold entry at *
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_three,h₁,h₂,h]
  ring

theorem entry_right (g : B) (k : K) : entry (g*k.val) = entry g := by
  obtain ⟨h₁,h₂⟩ := K_col k
  have h := K_entry k
  unfold entry at *
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_three,h₁,h₂,h]
  ring

theorem K_comm (k : K) (r : ℝ) : k.val * d r 0 = d r 0 * k.val := by
  obtain ⟨h₁,h₂⟩ := K_row k
  obtain ⟨h₃,h₄⟩ := K_col k
  apply Subtype.ext
  change k.val.val * (d r 0).val = (d r 0).val * k.val.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d,Matrix.mul_apply,Fin.sum_univ_three,h₁,h₂,h₃,h₄] <;> ring

def J (t : ℝ) : B :=
  ⟨!![1,0,0;0,cos t,-sin t;0,sin t,cos t],by
    simp [Matrix.det_fin_three]; nlinarith [sin_sq_add_cos_sq t]⟩

theorem J_mem (t : ℝ) : J t ∈ K := by
  refine ⟨(mem_C _).mpr ((SO_iff _).mpr ?_),rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,Matrix.mul_apply,Fin.sum_univ_three] <;> nlinarith [sin_sq_add_cos_sq t]

def jRot (t : ℝ) : K := ⟨J t,J_mem t⟩
theorem jRot_cont : Continuous jRot := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem polar {x y r : ℝ} (hr : 0 ≤ r) (h : x^2+y^2=r^2) :
    ∃ t, x = r*cos t ∧ y = r*sin t := by
  let z : ℂ := ⟨x,y⟩
  have he : ‖z‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simpa only [sq] using h
  exact ⟨z.arg,he ▸ (Complex.norm_mul_cos_arg z).symm,he ▸ (Complex.norm_mul_sin_arg z).symm⟩

theorem latitude {g : B} (hg : g ∈ C) :
    ∃ t, g.val 1 0 = wing (entry g) * cos t ∧ g.val 2 0 = wing (entry g) * sin t := by
  apply polar (r := wing (entry g)) (sqrt_nonneg _)
  rw [wing_sq (entry_le hg)]
  unfold entry
  linarith [col_sq hg 0]

theorem double_coset {g h : B} (hg : g ∈ C) (hh : h ∈ C) (he : entry g = entry h) :
    ∃ l m : K, g = l.val * h * m.val := by
  obtain ⟨t,h₁,h₂⟩ := latitude hg
  obtain ⟨s,h₃,h₄⟩ := latitude hh
  let l := jRot (t-s)
  have hl : l.val*h ∈ C := C.mul_mem (K_sub l.property) hh
  have hc (i : Fin 3) : (l.val*h).val i 0 = g.val i 0 := by
    rw [he] at h₁ h₂
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i
    · simpa [l,jRot,J] using (show h.val 0 0 = g.val 0 0 from he.symm)
    · simp [l,jRot,J,h₁,h₃,h₄,cos_sub,sin_sub]
      linear_combination wing (entry h)*cos t*(sin_sq_add_cos_sq s)
    · simp [l,jRot,J,h₂,h₃,h₄,cos_sub,sin_sub]
      linear_combination wing (entry h)*sin t*(sin_sq_add_cos_sq s)
  have hm : (l.val*h)⁻¹*g ∈ K := by
    refine ⟨C.mul_mem (C.inv_mem hl) hg,?_⟩
    rw [entry,Matrix.SpecialLinearGroup.coe_mul,inv_mat hl,Matrix.mul_apply,Fin.sum_univ_three]
    simpa only [Matrix.transpose_apply,hc,sq,add_assoc] using
      (show g.val 0 0*g.val 0 0 + (g.val 1 0*g.val 1 0+g.val 2 0*g.val 2 0) = 1 by
        simpa [sq,add_assoc] using col_sq hg 0)
  exact ⟨l,⟨_,hm⟩,(mul_inv_cancel_left (l.val*h) g).symm⟩

def sectionRot (z : ℝ) := rot (cos (arccos z)) (sin (arccos z))
  (by linarith [sin_sq_add_cos_sq (arccos z)])

theorem sectionRot_mem (z : ℝ) : sectionRot z ∈ C := (mem_C _).mpr (SO_rot ..)

theorem sectionRot_entry {z : ℝ} (hz : |z| ≤ 1) : entry (sectionRot z) = z :=
  cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2

theorem sectionRot_cont : Continuous sectionRot := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-! Normalized Haar probabilities on C and K. -/
abbrev probHaar (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts G)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem probHaar_prob : IsProbabilityMeasure (probHaar G) :=
  ⟨Measure.haarMeasure_self⟩

theorem probHaar_right : (probHaar G).IsMulRightInvariant := by
  let : IsProbabilityMeasure (probHaar G) := probHaar_prob
  constructor
  intro g
  have : IsProbabilityMeasure ((probHaar G).map (· * g)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end

local instance : SecondCountableTopology C :=
  (Topology.IsEmbedding.subtypeVal (p := fun g : B => g ∈ C)).secondCountableTopology
local instance : SecondCountableTopology K :=
  (Topology.IsEmbedding.subtypeVal (p := fun g : B => g ∈ K)).secondCountableTopology

abbrev κ : Measure K := probHaar K
abbrev cHaar : Measure C := probHaar C
local instance : IsProbabilityMeasure κ := probHaar_prob
local instance : IsProbabilityMeasure cHaar := probHaar_prob
local instance : κ.IsMulRightInvariant := probHaar_right
local instance : cHaar.IsMulRightInvariant := probHaar_right

def kIn (k : K) : C := ⟨k.val,K_sub k.property⟩
theorem kIn_cont : Continuous kIn := continuous_subtype_val.subtype_mk _

def representative (z : ℝ) : C := ⟨sectionRot z,sectionRot_mem z⟩
def orbit (g : C) (k : K × K) : C := kIn k.1 * g * kIn k.2
theorem orbit_cont (g : C) : Continuous (orbit g) := by
  exact ((kIn_cont.comp continuous_fst).mul continuous_const).mul (kIn_cont.comp continuous_snd)

abbrev κ₂ := κ.prod κ
def μz (z : ℝ) : Measure C := κ₂.map (orbit (representative z))
instance μz_prob (z : ℝ) : IsProbabilityMeasure (μz z) :=
  Measure.isProbabilityMeasure_map (orbit_cont _).aemeasurable

theorem μz_level {z : ℝ} (hz : |z| ≤ 1) : ∀ᵐ g ∂μz z, entry g.val = z := by
  apply ae_map_iff (orbit_cont _).aemeasurable
    ((isClosed_eq (entry_cont.comp continuous_subtype_val) continuous_const).measurableSet) |>.mpr
  apply ae_of_all; intro k
  change entry (k.1.val * sectionRot z * k.2.val) = z
  rw [entry_right,entry_left,sectionRot_entry hz]

theorem μz_left (z : ℝ) (l : K) : (μz z).map (kIn l * ·) = μz z := by
  let f := orbit (representative z)
  have hf := (orbit_cont (representative z)).measurable
  rw [μz, Measure.map_map (by fun_prop) hf]
  have he : (kIn l * ·) ∘ f = f ∘ ((l,(1:K)) * ·) := by
    funext k
    change kIn l * (kIn k.1 * representative z * kIn k.2) =
      kIn (l*k.1) * representative z * kIn (1*k.2)
    rw [one_mul,show kIn (l*k.1) = kIn l * kIn k.1 from rfl]
    simp only [mul_assoc]
  change κ₂.map ((kIn l * ·) ∘ f) = κ₂.map f
  rw [he,← Measure.map_map hf (by fun_prop),map_mul_left_eq_self]

theorem μz_right (z : ℝ) (l : K) : (μz z).map (· * kIn l) = μz z := by
  let f := orbit (representative z)
  have hf := (orbit_cont (representative z)).measurable
  rw [μz, Measure.map_map (by fun_prop) hf]
  have he : (· * kIn l) ∘ f = f ∘ (· * ((1:K),l)) := by
    funext k
    change (kIn k.1 * representative z * kIn k.2) * kIn l =
      kIn (k.1*1) * representative z * kIn (k.2*l)
    rw [mul_one,show kIn (k.2*l) = kIn k.2 * kIn l from rfl]
    simp only [mul_assoc]
  change κ₂.map ((· * kIn l) ∘ f) = κ₂.map f
  rw [he,← Measure.map_map hf (by fun_prop),map_mul_right_eq_self]

theorem shifted_arc {F : ℝ → ℝ} (hc : Continuous F) (a b s : ℝ) :
    (∫ t in (0:ℝ)..2*π, F (a+b*cos (t+s))) = 2*π*arc a b F := by
  let f := fun t => F (a+b*cos t)
  have hp : Function.Periodic f (2*π) := by
    intro t; simp [f,cos_add_two_pi]
  have h : Continuous f := by unfold f; fun_prop
  have he : (∫ t in -π..0, f t) = ∫ t in (0:ℝ)..π, f t := by
    have hn : (fun t => f (-t)) = f := by funext t; simp [f]
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
    rw [hn,neg_zero] at hneg
    exact hneg.symm
  change (∫ t in (0:ℝ)..2*π, f (t+s)) = 2*π*((∫ t in (0:ℝ)..π, f t)/π)
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
    hp.intervalIntegral_add_eq s (-π),show -π+2*π=π by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (-π) 0)
      (h.intervalIntegrable 0 π),he]
  field_simp
  ring

theorem rotated_entry {g h : B} (hg : g ∈ C) (hh : h ∈ C) :
    ∃ s : ℝ, ∀ t : ℝ, entry (g⁻¹ * (J t * h)) =
      entry g * entry h + wing (entry g)*wing (entry h)*cos (t+s) := by
  obtain ⟨u,h₁,h₂⟩ := latitude hg
  obtain ⟨v,h₃,h₄⟩ := latitude hh
  refine ⟨v-u,fun t => ?_⟩
  change (g⁻¹ * (J t*h)).val 0 0 = _
  rw [Matrix.SpecialLinearGroup.coe_mul,inv_mat hg,Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply,h₁,h₂,h₃,h₄]
  simp [J,entry,cos_add,cos_sub,sin_sub]
  ring

theorem convolution_law {F : ℝ → ℝ} (hc : Continuous F) {g h : B}
    (hg : g ∈ C) (hh : h ∈ C) :
    (∫ k : K, F (entry (g⁻¹*(k.val*h))) ∂κ) =
      arc (entry g*entry h) (wing (entry g)*wing (entry h)) F := by
  let f := fun k : K => F (entry (g⁻¹*(k.val*h)))
  let A := arc (entry g*entry h) (wing (entry g)*wing (entry h)) F
  have hf : Continuous f := hc.comp (entry_cont.comp (by fun_prop :
    Continuous (fun k : K => g⁻¹*(k.val*h))))
  have hl (t : ℝ) : (∫ k : K, f (jRot t*k) ∂κ) = ∫ k, f k ∂κ :=
    integral_mul_left_eq_self f _
  have hr (k : K) : (∫ t in (0:ℝ)..2*π, f (jRot t*k)) = 2*π*A := by
    obtain ⟨s,hs⟩ := rotated_entry hg (C.mul_mem (K_sub k.property) hh)
    rw [entry_left] at hs
    have he (t : ℝ) : f (jRot t*k) =
        F (entry g*entry h + wing (entry g)*wing (entry h)*cos (t+s)) := by
      change F (entry (g⁻¹*(J t*k.val*h))) = _
      rw [mul_assoc (J t),hs]
    simp_rw [he]
    exact shifted_arc hc _ _ _
  have hi : Integrable (Function.uncurry (fun t k => f (jRot t*k)))
      ((volume.restrict (uIoc 0 (2*π))).prod κ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    have he : Continuous (Function.uncurry (fun t k => f (jRot t*k))) := by
      exact hf.comp ((jRot_cont.comp continuous_fst).mul continuous_snd)
    exact (he.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_univ)).mono_set (Set.prod_mono uIoc_subset_uIcc Subset.rfl)
  have he := intervalIntegral_integral_swap (f := fun t k => f (jRot t*k)) hi
  simp_rw [hl,hr] at he
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,integral_const,
    probReal_univ,one_mul] at he
  exact mul_left_cancel₀ (show 2*π ≠ 0 by positivity) he

/-! The compact operator estimate. The projections keep the proof inside L²(H). -/

def ρ (g : B) := translate (g,(1:P))

theorem ρ_mul (g h : B) (a : Hilbert) : ρ (g*h) a = ρ g (ρ h a) := by
  unfold ρ
  rw [← translate_mul, Prod.mk_mul_mk,one_mul]

@[simp] theorem ρ_one (a : Hilbert) : ρ 1 a = a := translate_one a

theorem ρ_cont (a : Hilbert) : Continuous (fun g => ρ g a) :=
  (translate_cont a).comp (continuous_id.prodMk continuous_const)

theorem ρ_move (g : B) (a b : Hilbert) :
    inner ℂ b (ρ g a) = inner ℂ (ρ g⁻¹ b) a := by
  rw [← (ρ g).inner_map_map (ρ g⁻¹ b) a,← ρ_mul,mul_inv_cancel,ρ_one]

theorem prob_bound {X E : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {M : ℝ}
    (h : ∀ x, ‖f x‖ ≤ M) : ‖∫ x, f x ∂ν‖ ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ h)

def projK (a : Hilbert) : Hilbert := ∫ k : K, ρ k.val a ∂κ

theorem proj_bound (a : Hilbert) : ‖projK a‖ ≤ ‖a‖ :=
  prob_bound fun _ => (LinearIsometry.norm_map _ _).le

theorem proj_fixed (a : Hilbert) (k : K) : ρ k.val (projK a) = projK a := by
  unfold projK
  rw [← LinearIsometry.integral_comp_comm]
  simp_rw [← ρ_mul]
  exact integral_mul_left_eq_self (μ := κ) (fun l : K => ρ l.val a) k

def T (z : ℝ) (a : Hilbert) := ∫ g : C, ρ g.val a ∂μz z

theorem T_eq (z : ℝ) (a : Hilbert) :
    T z a = projK (ρ (sectionRot z) (projK a)) := by
  have hc : Continuous (fun g : C => ρ g.val a) := (ρ_cont a).comp continuous_subtype_val
  rw [T, μz, integral_map (orbit_cont _).aemeasurable hc.aestronglyMeasurable,
    κ₂, integral_prod _ (by
      exact (hc.comp (orbit_cont (representative z))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  unfold projK
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [← LinearIsometry.integral_comp_comm,← LinearIsometry.integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  change ρ (k.val * sectionRot z * l.val) a = _
  rw [ρ_mul,ρ_mul]

theorem ρ_move_real (g : B) (a b : Hilbert) :
    ⟪b,ρ g a⟫ = ⟪ρ g⁻¹ b,a⟫ := by
  let L : Hilbert →ₗᵢ[ℝ] Hilbert :=
    ⟨(ρ g).toLinearMap.restrictScalars ℝ, fun x => (ρ g).norm_map x⟩
  rw [← L.inner_map_map (ρ g⁻¹ b) a]
  change _ = ⟪ρ g (ρ g⁻¹ b),ρ g a⟫
  rw [← ρ_mul,mul_inv_cancel,ρ_one]

theorem proj_inner (a b : Hilbert) : ⟪projK a,projK b⟫ = ⟪a,projK b⟫ := by
  rw [real_inner_comm,real_inner_comm (projK b) a]
  have hi : Integrable (fun k : K => ρ k.val a) κ :=
    (show Continuous (fun k : K => ρ k.val a) from
      (ρ_cont a).comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold projK
  rw [← integral_inner hi]
  change (∫ k : K, ⟪projK b,ρ k.val a⟫ ∂κ) = ⟪projK b,a⟫
  simp_rw [ρ_move_real,show ∀ k : K, ρ k.val⁻¹ (projK b) = projK b from
    fun k => proj_fixed b k⁻¹]
  simp

def zonal (a : Hilbert) (x : ℝ) := ⟪a,ρ (sectionRot x) a⟫

theorem zonal_eq {g : B} (hg : g ∈ C) (a : Hilbert) :
    zonal (projK a) (entry g) = ⟪projK a,ρ g (projK a)⟫ := by
  obtain ⟨l,m,he⟩ := double_coset hg (sectionRot_mem (entry g))
    (sectionRot_entry (entry_le hg)).symm
  conv_rhs => rw [he,ρ_mul,proj_fixed,ρ_mul,ρ_move_real,show
    ρ l.val⁻¹ (projK a) = projK a from proj_fixed a l⁻¹]
  rfl

theorem T_inner (a : Hilbert) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ⟪T x a,T y a⟫ = arc (x*y) (wing x * wing y) (zonal (projK a)) := by
  let g := sectionRot x
  let h := sectionRot y
  have hg := sectionRot_mem x
  have hh := sectionRot_mem y
  have hc : Continuous (zonal (projK a)) :=
    continuous_const.inner ((ρ_cont (projK a)).comp sectionRot_cont)
  have he := convolution_law hc hg hh
  rw [sectionRot_entry hx,sectionRot_entry hy] at he
  rw [T_eq,T_eq,proj_inner,← he]
  have hi : Integrable (fun k : K => ρ k.val (ρ h (projK a))) κ :=
    (show Continuous (fun k : K => ρ k.val (ρ h (projK a))) from
      (ρ_cont _).comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ⟪ρ g (projK a),∫ k : K, ρ k.val (ρ h (projK a)) ∂κ⟫ = _
  rw [← integral_inner hi]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  conv_rhs => rw [zonal_eq (C.mul_mem (C.inv_mem hg) (C.mul_mem (K_sub k.property) hh)),
    ρ_mul,ρ_move_real,inv_inv,ρ_mul]

theorem T_diff (a : Hilbert) {z : ℝ} (hz : |z| ≤ 1) :
    ‖T z a - T 0 a‖ ≤ √(6*|z|) * ‖a‖ := by
  have h0 : |(0:ℝ)| ≤ 1 := by norm_num
  have hc : Continuous (zonal (projK a)) :=
    continuous_const.inner ((ρ_cont (projK a)).comp sectionRot_cont)
  have hb (x : ℝ) : |zonal (projK a) x| ≤ ‖a‖^2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (proj_bound a) 2
  have h₁ := (arc_same hz hc hb).trans (mul_le_mul_of_nonneg_right (arc_chord hz) (sq_nonneg _))
  have h₂ := (arc_cross hz hc hb).trans (mul_le_mul_of_nonneg_right (arc_chord hz) (sq_nonneg _))
  have hw : wing 0 = 1 := by simp [wing]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    T_inner a hz hz,T_inner a hz h0,T_inner a h0 h0,hw,mul_one,mul_zero,mul_zero,mul_one,
    mul_pow,sq_sqrt (by positivity)]
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

/-! Fixed scalar tests. The second test is evaluated on a translate of the
rotations. Its bound is uniform in both translating factors. -/
def bc (a b : Hilbert) (g : B) := inner ℂ b (ρ g a)

theorem bc_cont (a b : Hilbert) : Continuous (bc a b) :=
  continuous_const.inner (ρ_cont a)

theorem bc_bound (a b : Hilbert) (g : B) : ‖bc a b g‖ ≤ ‖a‖ * ‖b‖ := by
  exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map,mul_comm])

def probe (x y : B) (z : ℝ) (f : B → ℂ) := ∫ k : C, f (x*k.val*y) ∂μz z

def Control (f : B → ℂ) (M : ℝ) : Prop :=
  (∀ g, ‖f g‖ ≤ M) ∧ ∀ x y z, |z| ≤ 1 →
    ‖probe x y z f - probe x y 0 f‖ ≤ √(6*|z|) * M

theorem probe_bc (x y : B) (z : ℝ) (a b : Hilbert) :
    probe x y z (bc a b) = inner ℂ (ρ x⁻¹ b) (T z (ρ y a)) := by
  have hi : Integrable (fun k : C => ρ k.val (ρ y a)) (μz z) :=
    (show Continuous (fun k : C => ρ k.val (ρ y a)) from
      (ρ_cont _).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [probe,T,← integral_inner hi]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [bc,ρ_mul,ρ_mul,ρ_move]

theorem control_bc (a b : Hilbert) : Control (bc a b) (‖a‖*‖b‖) := by
  refine ⟨bc_bound a b,fun x y z hz => ?_⟩
  rw [probe_bc,probe_bc,← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (T_diff _ hz) (norm_nonneg _)).trans_eq ?_)
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]; ring

theorem control_scale {f : B → ℂ} {M : ℝ} (hf : Control f M) (c : ℂ) :
    Control (fun g => c*f g) (‖c‖*M) := by
  refine ⟨fun g => ?_,fun x y z hz => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.1 g) (norm_nonneg _)
  · simp only [probe,integral_const_mul,← mul_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf.2 x y z hz) (norm_nonneg c)).trans_eq (by ring)

/-! Local coefficient cutoffs. Nested compact sets make the cutoff identically
one on an open neighborhood. This allows a finite partition at each step. -/
def Fixed (a : Hilbert) : Prop := ∀ p : P, translate (1,p) a = a

theorem fixed_ρ {a : Hilbert} (ha : Fixed a) (g : B) : Fixed (ρ g a) := by
  intro p
  unfold ρ
  rw [← translate_mul,show ((1:B),p)*(g,1) = (g,1)*(1,p) by simp,translate_mul,ha p]

theorem fixed_smul {a : Hilbert} (ha : Fixed a) (z : ℂ) : Fixed (z • a) := by
  intro p; rw [map_smul,ha p]

def cyl (s : Set B) : Set H := s ×ˢ univ

theorem cyl_compact {s : Set B} (hs : IsCompact s) : IsCompact (cyl s) :=
  hs.prod isCompact_univ

def vec {s : Set B} (hs : IsCompact s) : Hilbert :=
  indicatorConstLp 2 (cyl_compact hs).measurableSet (cyl_compact hs).measure_lt_top.ne (1:ℂ)

theorem vec_ae {s : Set B} (hs : IsCompact s) :
    ⇑(vec hs) =ᵐ[μ] (cyl s).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn

theorem fixed_vec {s : Set B} (hs : IsCompact s) : Fixed (vec hs) := by
  intro p
  apply Lp.ext
  have hm := measurePreserving_mul_left μ ((1:B),p)⁻¹
  filter_upwards [Lp.coeFn_compMeasurePreserving (vec hs) hm,
    hm.quasiMeasurePreserving.ae (vec_ae hs),vec_ae hs] with x h₁ h₂ h₃
  change Lp.compMeasurePreserving _ hm (vec hs) x = vec hs x
  rw [h₁,Function.comp_apply,h₂,h₃]
  by_cases h : x.1 ∈ s <;> simp [cyl,Set.indicator,h]

theorem vec_plateau {s t : Set B} (hs : IsCompact s) (ht : IsCompact t)
    {g : B} (hg : g ∈ t) : bc (vec hs) (vec (ht.mul hs)) g = (μ.real (cyl s) : ℂ) := by
  let G : H := (g,1)
  have hm := measurePreserving_mul_left μ G
  change inner ℂ (vec (ht.mul hs)) (translate G (vec hs)) = _
  rw [← translate_coeff,coefficient,← integral_mul_left_eq_self _ G]
  have hc := integral_indicator_const (μ := μ) (1:ℂ) (cyl_compact hs).measurableSet
  rw [Complex.real_smul,mul_one] at hc
  rw [← hc]
  apply integral_congr_ae
  filter_upwards [vec_ae hs,hm.quasiMeasurePreserving.ae (vec_ae (ht.mul hs))] with x h₁ h₂
  rw [inv_mul_cancel_left,h₁,h₂]
  by_cases hx : x ∈ cyl s
  · have hu : G*x ∈ cyl (t*s) := ⟨⟨g,hg,x.1,hx.1,rfl⟩,mem_univ _⟩
    simp [Set.indicator_of_mem hx,Set.indicator_of_mem hu]
  · simp [Set.indicator_of_notMem hx]

structure Pair where
  a : Hilbert
  b : Hilbert
  fa : Fixed a
  fb : Fixed b

def Pair.f (v : Pair) := bc v.a v.b
def Pair.cost (v : Pair) := ‖v.a‖*‖v.b‖
theorem Pair.nonneg (v : Pair) : 0 ≤ v.cost := mul_nonneg (norm_nonneg _) (norm_nonneg _)
theorem Pair.cont (v : Pair) : Continuous v.f := bc_cont _ _

def Pair.shift (v : Pair) (x y : B) : Pair :=
  ⟨ρ y⁻¹ v.a,ρ x v.b,fixed_ρ v.fa _,fixed_ρ v.fb _⟩

theorem Pair.shift_eq (v : Pair) (x y g : B) :
    (v.shift x y).f g = v.f (x⁻¹*g*y⁻¹) := by
  simp only [Pair.f,Pair.shift,bc,ρ_mul,ρ_move x⁻¹,inv_inv]

theorem Pair.shift_cost (v : Pair) (x y : B) : (v.shift x y).cost = v.cost := by
  simp [Pair.cost,Pair.shift]

def Pair.scale (v : Pair) (c : ℝ) : Pair :=
  ⟨(c:ℂ) • v.a,v.b,fixed_smul v.fa _,v.fb⟩

theorem Pair.scale_eq (v : Pair) (c : ℝ) (g : B) : (v.scale c).f g = c * v.f g := by
  simp only [Pair.f,Pair.scale,bc,map_smul,inner_smul_right]

theorem Pair.scale_cost (v : Pair) {c : ℝ} (hc : 0 ≤ c) : (v.scale c).cost = c*v.cost := by
  simp only [Pair.cost,Pair.scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_assoc]

theorem plateau : ∃ v : Pair, ∃ U : Set B, IsOpen U ∧ (C : Set B) ⊆ U ∧ ∀ g ∈ U, v.f g = 1 := by
  obtain ⟨s,hs,hs'⟩ := exists_compact_mem_nhds (1:B)
  obtain ⟨t,ht,hCt⟩ := exists_compact_superset compact_C
  have hm : cyl s ∈ 𝓝 (1:H) := prod_mem_nhds hs' univ_mem
  have hp : 0 < μ.real (cyl s) := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hm).ne'
    (cyl_compact hs).measure_lt_top.ne
  let v : Pair := ⟨vec hs,vec (ht.mul hs),fixed_vec _,fixed_vec _⟩
  refine ⟨v.scale (μ.real (cyl s))⁻¹,interior t,isOpen_interior,hCt,fun g hg => ?_⟩
  rw [Pair.scale_eq,Complex.ofReal_inv]
  change _ * bc (vec hs) (vec (ht.mul hs)) g = 1
  rw [vec_plateau hs ht (interior_subset hg),inv_mul_cancel₀ (by exact_mod_cast hp.ne')]

abbrev L := C × C
abbrev ν := cHaar.prod cHaar
def act (l : L) (g : B) := l.1.val*g*l.2.val⁻¹

theorem act_cont : Continuous (Function.uncurry act) := by
  unfold Function.uncurry act; fun_prop

def avg (u : B → ℂ) (g : B) := ∫ l : L, u (act l g) ∂ν

theorem avg_inv (u : B → ℂ) (x g y : B) (hx : SO x) (hy : SO y) :
    avg u (x*g*y) = avg u g := by
  let k : L := (⟨x,(mem_C _).mpr hx⟩,⟨y⁻¹,C.inv_mem ((mem_C _).mpr hy)⟩)
  unfold avg
  conv_rhs => rw [← integral_mul_right_eq_self _ k]
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  change u (l.1.val*(x*g*y)*l.2.val⁻¹) = u (l.1.val*x*g*(l.2.val*y⁻¹)⁻¹)
  simp only [mul_inv_rev,inv_inv,mul_assoc]

def localPair (v : Pair) (x y : B) (l : L) : Pair :=
  v.shift (l.1.val*x) (y*l.2.val⁻¹)

set_option maxHeartbeats 650000 in
theorem patches (v : Pair) {U : Set B} (ho : IsOpen U) (hC : (C : Set B) ⊆ U)
    (hv : ∀ g ∈ U, v.f g = 1) (x y : B) :
    ∃ s : Finset L, ∃ φ : PartitionOfUnity s L univ,
      ∀ i : s, ∀ l, φ i l ≠ 0 → ∀ k : C, (localPair v x y i.val).f (act l (x*k.val*y)) = 1 := by
  classical
  have h (i : L) : ∃ V : Set L, IsOpen V ∧ i ∈ V ∧
      ∀ l ∈ V, ∀ k : C, (localPair v x y i).f (act l (x*k.val*y)) = 1 := by
    let F := fun q : L × C =>
      (i.1.val*x)⁻¹ * act q.1 (x*q.2.val*y) * (y*i.2.val⁻¹)⁻¹
    have hc : Continuous F := by unfold F act; fun_prop
    have hsub : {i} ×ˢ (univ : Set C) ⊆ F ⁻¹' U := by
      rintro ⟨l,k⟩ ⟨hl,_⟩
      change l = i at hl
      subst l
      have he : F (i,k) = k.val := by unfold F act; dsimp; group
      exact show F (i,k) ∈ U from (by rw [he]; exact hC k.property)
    obtain ⟨V,W,hV,_,hi,hw,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
      (ho.preimage hc) hsub
    refine ⟨V,hV,hi (mem_singleton i),fun l hl k => ?_⟩
    rw [localPair,Pair.shift_eq]
    exact hv (F (l,k)) (hs (show (l,k) ∈ V ×ˢ W from ⟨hl,hw (mem_univ _)⟩))
  choose V ho' hi hhit using h
  have hu : univ ⊆ ⋃ i, V i := fun l _ => mem_iUnion.mpr ⟨l,hi l⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho' hu
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s => V i.val) (fun i => ho' i.val) (by simpa only [iUnion_subtype] using hs)
  exact ⟨s,φ,fun i l hl => hhit _ _ (hφ i (subset_closure hl))⟩

structure Cover (v : Pair) (x y : B) where
  s : Finset L
  φ : PartitionOfUnity s L univ
  hit : ∀ i : s, ∀ l, φ i l ≠ 0 → ∀ k : C, (localPair v x y i.val).f (act l (x*k.val*y)) = 1

namespace Cover
variable {v : Pair} {x y : B} (w : Cover v x y)

def mass (i : w.s) := ∫ l, w.φ i l ∂ν
def size (i : w.s) := w.mass i + 1 / ((Fintype.card w.s:ℝ)+1)

theorem mass_pos (i : w.s) : 0 ≤ w.mass i := integral_nonneg (w.φ.nonneg i)
theorem size_pos (i : w.s) : 0 < w.size i := add_pos_of_nonneg_of_pos (w.mass_pos i) (by positivity)

theorem part (l : L) : ∑ i, w.φ i l = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using w.φ.sum_eq_one (mem_univ l)

theorem integrable (i : w.s) : Integrable (w.φ i) ν :=
  (w.φ i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem total : ∑ i, w.size i ≤ 2 := by
  have h : ∑ i, w.mass i = 1 := by
    unfold mass
    rw [← integral_finsetSum _ (fun i _ => w.integrable i)]
    simp only [w.part,integral_const,probReal_univ,one_smul]
  simp only [size,Finset.sum_add_distrib,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  linarith

def cost (b : w.s → ℝ) := ∑ i, w.mass i * b i

theorem cost_nonneg {b : w.s → ℝ} (hb : ∀ i, 0 ≤ b i) : 0 ≤ w.cost b :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.mass_pos i) (hb i)

theorem bound (f : L → ℂ) (b : w.s → ℝ) (A : ℝ)
    (hf : ∀ i l, w.φ i l ≠ 0 → ‖f l‖ ≤ A * b i) : ‖∫ l, f l ∂ν‖ ≤ A * w.cost b := by
  have hi (i : w.s) : Integrable (fun l => w.φ i l * (A*b i)) ν :=
    (w.integrable i).mul_const _
  have he : (∫ l, ∑ i, w.φ i l * (A*b i) ∂ν) = A * w.cost b := by
    rw [integral_finsetSum _ (fun i _ => hi i),cost,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const,mass]; ring
  rw [← he]
  refine norm_integral_le_of_norm_le (integrable_finsetSum _ (fun i _ => hi i))
    (ae_of_all _ fun l => ?_)
  calc
    ‖f l‖ = ∑ i, w.φ i l * ‖f l‖ := by rw [← Finset.sum_mul,w.part,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      by_cases h : w.φ i l = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hf i l h) (w.φ.nonneg i l)

end Cover

def err (u : B → ℂ) (v : Pair) (g : B) := (u g - 1) * v.f g

theorem start_bound {v : Pair} (w : Cover v (d 2 2) 1) {u : B → ℂ} (hu : Continuous u)
    {b : w.s → ℝ} (hb : ∀ i, Control (err u (localPair v (d 2 2) 1 i.val)) (b i)) :
    ‖1-avg u (d 2 2)‖ ≤ w.cost b := by
  have hi : Integrable (fun l => u (act l (d 2 2))) ν :=
    (show Continuous (fun l => u (act l (d 2 2))) by unfold act; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := w.bound (fun l => u (act l (d 2 2)) - 1) b 1 (by
    intro i l hl
    have he := w.hit i l hl 1
    simp only [Subgroup.coe_one,mul_one] at he
    simpa only [err,he,mul_one,one_mul] using (hb i).1 (act l (d 2 2)))
  rw [norm_sub_rev]
  simpa only [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    one_mul,avg] using h

def moving (x y : B) (u : B → ℂ) (z : ℝ) (l : L) :=
  probe (l.1.val*x) (y*l.2.val⁻¹) z u

theorem moving_eq (x y : B) (u : B → ℂ) (z : ℝ) (l : L) :
    moving x y u z l = ∫ k : C, u (act l (x*k.val*y)) ∂μz z := by
  simp only [moving,probe,act,mul_assoc]

theorem interchange (x y : B) {u : B → ℂ} (hu : Continuous u) (z : ℝ) :
    Integrable (moving x y u z) ν ∧ probe x y z (avg u) = ∫ l, moving x y u z l ∂ν := by
  let F := fun (l : L) (k : C) => u (act l (x*k.val*y))
  have hi : Integrable (Function.uncurry F) (ν.prod (μz z)) :=
    (show Continuous (Function.uncurry F) by unfold Function.uncurry F act; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show moving x y u z = fun l => ∫ k, F l k ∂μz z from funext (moving_eq x y u z)]
  exact ⟨hi.integral_prod_left,(integral_integral_swap hi).symm⟩

theorem probe_bound {v : Pair} {x y : B} (w : Cover v x y) {u : B → ℂ} (hu : Continuous u)
    {b : w.s → ℝ} (hb : ∀ i, Control (err u (localPair v x y i.val)) (b i))
    {z : ℝ} (hz : |z| ≤ 1) :
    ‖probe x y z (avg u) - probe x y 0 (avg u)‖ ≤ √(6*|z|)*w.cost b := by
  obtain ⟨hi,he⟩ := interchange x y hu z
  obtain ⟨hj,hf⟩ := interchange x y hu 0
  rw [he,hf,← integral_sub hi hj]
  refine w.bound _ b _ ?_
  intro i l hl
  have heq (t : ℝ) : moving x y (err u (localPair v x y i.val)) t l = moving x y u t l - 1 := by
    have hi : Integrable (fun k : C => u (act l (x*k.val*y))) (μz t) :=
      (show Continuous (fun k : C => u (act l (x*k.val*y))) by unfold act; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [moving_eq,moving_eq]
    simp only [err,w.hit i l hl,mul_one,integral_sub hi (integrable_const _),integral_const,
      probReal_univ,one_smul]
  have h := (hb i).2 (l.1.val*x) (y*l.2.val⁻¹) z hz
  change ‖moving x y _ z l - moving x y _ 0 l‖ ≤ _ at h
  rwa [heq,heq,sub_sub_sub_cancel_right] at h

theorem probe_const (p : B → ℂ) (hp : ∀ l g m, SO l → SO m → p (l*g*m) = p g)
    {x : B} (hx : ∀ l : K, Commute l.val x) {k : B} (hk : k ∈ C) :
    probe x x (entry k) p = p (x*k*x) := by
  unfold probe
  have he : (fun g : C => p (x*g.val*x)) =ᵐ[μz (entry k)] fun _ => p (x*k*x) := by
    filter_upwards [μz_level (entry_le hk)] with g hg
    obtain ⟨l,m,hm⟩ := double_coset g.property hk hg
    have h : x*g.val*x = l.val*(x*k*x)*m.val := by
      rw [hm,← mul_assoc x,← mul_assoc x,← (hx l).eq]
      simp only [mul_assoc,(hx m).eq]
    rw [h,hp _ _ _ ((mem_C _).mp (K_sub l.property)) ((mem_C _).mp (K_sub m.property))]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

theorem path_probe (u : B → ℂ) {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) :
    probe (d r 0) (d r 0) (ratio r q) (avg u) = avg u (d (2*q) (r-q)) ∧
    probe (d r 0)⁻¹ (d r 0)⁻¹ (ratio r q) (avg u) = avg u (d (2*q) (r-q))⁻¹ := by
  obtain ⟨k,R,hk,hR,he,hd⟩ := path_rotation hr hq hqr
  have hm := (mem_C _).mpr hk
  have hi := (mem_C _).mp (C.inv_mem ((mem_C _).mpr hR))
  have hcomm (l : K) : Commute l.val (d r 0) := K_comm l r
  change entry k = _ at he
  constructor
  · rw [← he,probe_const _ (avg_inv u) hcomm hm,hd,avg_inv _ _ _ _ hR hR]
  · have hinv : (d r 0)⁻¹*k⁻¹*(d r 0)⁻¹ = R⁻¹*(d (2*q) (r-q))⁻¹*R⁻¹ := by
      simpa only [mul_inv_rev,mul_assoc] using congrArg Inv.inv hd
    rw [← he,← entry_inv hm,probe_const _ (avg_inv u) (fun l => (hcomm l).inv_right)
      (C.inv_mem hm),hinv,avg_inv _ _ _ _ hi hi]

theorem local_test {v : Pair} {r : ℝ} (hr : 0 < r) {u : B → ℂ} (hu : Continuous u)
    {x : B} (w : Cover v x x) {b : w.s → ℝ} (hn : ∀ i, 0 ≤ b i)
    (hb : ∀ i, Control (err u (localPair v x x i.val)) (b i))
    (p : B → ℂ) (he : ∀ q, 0 ≤ q → q ≤ r →
      probe x x (ratio r q) (avg u) = p (d (2*q) (r-q))) :
    Comparison p r (w.cost b) := by
  intro q hq hqr
  have h0 := he 0 le_rfl hr.le
  simp only [ratio,sinh_zero,zero_div,mul_zero,sub_zero] at h0
  obtain ⟨hz,_,hz'⟩ := ratio_bounds hr hq hqr
  rw [← he q hq hqr,← h0]
  refine (probe_bound w hu hb (show |ratio r q| ≤ 1 by rwa [abs_of_nonneg hz])).trans ?_
  rw [abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_right (sqrt_ratio hr hq hqr) (w.cost_nonneg hn)

/-! Concatenate the weighted finite tests into one sequence. -/

abbrev Row := ℕ × Bool
def rowWeight : ℕ → ℝ
  | 0 => 1
  | n+1 => weight n
def leftAt : Row → B
  | (0,_) => d 2 2
  | (n+1,true) => d (3*(n+2)/2) 0
  | (n+1,false) => (d (3*(n+3)/2) 0)⁻¹
def rightAt : Row → B
  | (0,_) => 1
  | (n+1,b) => leftAt (n+1,b)

theorem row_pos (n : ℕ) : 0 < rowWeight n := by
  cases n <;> simp only [rowWeight,weight] <;> positivity

theorem row_sum : Summable (fun r : Row => rowWeight r.1) := by
  refine (summable_prod_of_nonneg (fun r => (row_pos r.1).le)).mpr
    ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  rw [← summable_nat_add_iff 1]
  simpa only [tsum_fintype,Fintype.sum_bool,rowWeight,← two_mul] using weight_sum.summable

theorem unscale {v : Pair} {u : B → ℂ} {c M : ℝ} (hc : 0 < c)
    (h : Control (err u (v.scale c)) M) : Control (err u v) (M/c) := by
  have he : (fun g => (c:ℂ)⁻¹ * err u (v.scale c) g) = err u v := by
    funext g
    rw [err,err,Pair.scale_eq]
    have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
  have h' := control_scale h (c:ℂ)⁻¹
  rwa [he,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_comm,← div_eq_mul_inv] at h'

section Rows

variable {v : Pair} (w : ∀ r : Row, Cover v (leftAt r) (rightAt r))
abbrev Index := Σ r : Row, (w r).s

def listPair (i : Index w) :=
  (localPair v (leftAt i.1) (rightAt i.1) i.2.val).scale (rowWeight i.1.1 * (w i.1).size i.2)

theorem list_sum : Summable (fun i => (listPair w i).cost) := by
  refine (summable_sigma_of_nonneg (fun i => (listPair w i).nonneg)).mpr
    ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => Pair.nonneg _) ?_
    (row_sum.mul_right (2*v.cost))
  intro r
  rw [tsum_fintype]
  calc
    _ = rowWeight r.1 * (∑ i, (w r).size i) * v.cost := by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [listPair,Pair.scale_cost _ (mul_pos (row_pos r.1) ((w r).size_pos i)).le,localPair,Pair.shift_cost]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w r).total v.nonneg) (row_pos _).le

def splitCost (b : Index w → ℝ) (r : Row) (i : (w r).s) :=
  b ⟨r,i⟩ / (rowWeight r.1 * (w r).size i)

theorem split_le {b : Index w → ℝ} (hn : ∀ i, 0 ≤ b i) (r : Row) :
    rowWeight r.1 * (w r).cost (splitCost w b r) ≤ ∑' i, b ⟨r,i⟩ := by
  rw [Cover.cost,Finset.mul_sum,tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  have h := row_pos r.1
  have hp := (w r).size_pos i
  rw [splitCost,← mul_assoc,← mul_div_assoc,div_le_iff₀ (mul_pos h hp),mul_comm (b _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show (w r).mass i ≤ (w r).size i from le_add_of_nonneg_right (by positivity)) h.le) (hn _)

theorem list_lower {u : B → ℂ} (hu : Continuous u) (hd : Tendsto (avg u) (cocompact B) (𝓝 0))
    {b : Index w → ℝ} (hn : ∀ i, 0 ≤ b i) (hs : Summable b)
    (hb : ∀ i, Control (err u (listPair w i)) (b i)) : 1 ≤ ∑' i, b i := by
  let a := fun n : ℕ => ∑' e : Bool, ∑' i, b ⟨(n,e),i⟩
  have ha : Summable a := hs.sigma.prod
  have hap (n : ℕ) : 0 ≤ a n := tsum_nonneg fun _ => tsum_nonneg fun _ => hn _
  have he (r : Row) (i : (w r).s) :
      Control (err u (localPair v (leftAt r) (rightAt r) i.val)) (splitCost w b r i) :=
    unscale (mul_pos (row_pos _) ((w r).size_pos i)) (hb ⟨r,i⟩)
  have hnn (r : Row) (i : (w r).s) : 0 ≤ splitCost w b r i :=
    div_nonneg (hn _) (mul_pos (row_pos _) ((w r).size_pos i)).le
  have h₀ : ‖1-avg u (d 2 2)‖ ≤ a 0 := by
    have h := split_le w hn (0,true)
    rw [rowWeight,one_mul] at h
    unfold a
    rw [tsum_fintype,Fintype.sum_bool]
    exact (start_bound (w (0,true)) hu (he _)).trans
      (h.trans (le_add_of_nonneg_right (tsum_nonneg fun _ => hn _)))
  have hstep (n : ℕ) : ‖avg u (diagPath n) - avg u (diagPath (n+1))‖ ≤ a (n+1) := by
    have hp := local_test (r := 3*(n+2)/2) (by positivity) hu (x := d (3*(n+2)/2) 0)
      (w (n+1,true)) (hnn _) (he _) (avg u) (fun _ hq hqr => (path_probe u (by positivity) hq hqr).1)
    have hm := local_test (r := 3*(n+3)/2) (by positivity) hu (x := (d (3*(n+3)/2) 0)⁻¹)
      (w (n+1,false)) (hnn _) (he _) (fun g => avg u g⁻¹)
      (fun _ hq hqr => (path_probe u (by positivity) hq hqr).2)
    refine (path_step _ (flip_biinvariant _ (avg_inv u)) n
      ((w (n+1,true)).cost_nonneg (hnn _)) ((w (n+1,false)).cost_nonneg (hnn _)) hp hm).trans ?_
    unfold a
    rw [mul_add,tsum_fintype,Fintype.sum_bool]
    exact add_le_add (split_le w hn (n+1,true)) (split_le w hn (n+1,false))
  rw [hs.tsum_sigma,hs.sigma.tsum_prod]
  change 1 ≤ ∑' n, a n
  refine path_lower _ hd _ hstep fun N => ?_
  rw [ha.tsum_eq_zero_add]
  exact add_le_add h₀ (((summable_nat_add_iff 1).mpr ha).sum_le_tsum _ (fun _ _ => hap _))

end Rows

theorem obstruction : ∃ f : ℕ → Pair, Summable (fun j => (f j).cost) ∧
    ∀ (u : B → ℂ), Continuous u → Tendsto (avg u) (cocompact B) (𝓝 0) →
      ∀ b : ℕ → ℝ, (∀ j, 0 ≤ b j) → Summable b →
        (∀ j, Control (err u (f j)) (b j)) → 1 ≤ ∑' j, b j := by
  classical
  obtain ⟨v,U,ho,hC,hv⟩ := plateau
  have hex (r : Row) : Nonempty (Cover v (leftAt r) (rightAt r)) := by
    obtain ⟨s,φ,hφ⟩ := patches v ho hC hv (leftAt r) (rightAt r)
    exact ⟨⟨s,φ,hφ⟩⟩
  let w := fun r => Classical.choice (hex r)
  have hinf : Infinite (Index w) := by
    apply Infinite.of_surjective (fun i : Index w => i.1)
    intro r
    obtain ⟨i,_⟩ := (w r).φ.exists_pos (mem_univ 1)
    exact ⟨⟨r,i⟩,rfl⟩
  let e : ℕ ≃ Index w := Classical.choice inferInstance
  refine ⟨fun j => listPair w (e j),e.summable_iff.mpr (list_sum w),?_⟩
  intro u hu hd b hn hs hb
  rw [← e.symm.tsum_eq b]
  refine list_lower w hu hd (fun i => hn _) (e.symm.summable_iff.mpr hs) (fun i => ?_)
  simpa only [e.apply_symm_apply] using hb (e.symm i)

/-! Vanishing at infinity, including both compact averages. -/
theorem approx (a : Hilbert) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Hilbert, ‖a-b‖ ≤ δ ∧ ∃ s : Set H, IsCompact s ∧ ∀ᵐ x ∂μ, b x ≠ 0 → x ∈ s := by
  obtain ⟨f,hf,he,_,hm⟩ := (Lp.memLp a).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨hm.toLp f,?_,tsupport f,hf,?_⟩
  · rw [← dist_eq_norm,Lp.dist_def,eLpNorm_congr_ae
      (EventuallyEq.rfl.sub hm.coeFn_toLp)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hδ.le)
  · filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    exact fun h => subset_closure h

theorem coeff_bound (a b : Hilbert) (g : H) :
    ‖coefficient μ a b g‖ ≤ ‖a‖ * ‖b‖ := by
  rw [translate_coeff]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map,mul_comm])

theorem coeff_cont (a b : Hilbert) : Continuous (coefficient μ a b) := by
  simp_rw [show coefficient μ a b = fun g => inner ℂ b (translate g a) from funext (translate_coeff a b)]
  exact continuous_const.inner (translate_cont a)

theorem coeff_decay (a b : Hilbert) : Tendsto (coefficient μ a b) (cocompact H) (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨a',ha,s,hs,hsa⟩ := approx a (show 0 < ε/2/(‖b‖+1) by positivity)
  obtain ⟨b',hb,t,ht,htb⟩ := approx b (show 0 < ε/2/(‖a'‖+1) by positivity)
  filter_upwards [(ht.mul hs.inv).compl_mem_cocompact] with g hg
  have hz : coefficient μ a' b' g = 0 := by
    rw [coefficient]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [htb,(measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae hsa] with x hx hy
    by_cases h : b' x = 0
    · simp [h]
    have he : a' (g⁻¹*x) = 0 := by
      by_contra h'
      exact hg ⟨x,hx h,(g⁻¹*x)⁻¹,inv_mem_inv.mpr (hy h'),by group⟩
    simp [he]
  have he : coefficient μ a b g = coefficient μ (a-a') b g + coefficient μ a' (b-b') g := by
    rw [translate_coeff] at hz
    simp only [translate_coeff,map_sub,inner_sub_right,inner_sub_left,hz]
    abel
  rw [he]
  refine (norm_add_le _ _).trans_lt ((add_le_add (coeff_bound ..) (coeff_bound ..)).trans_lt ?_)
  rw [le_div_iff₀ (by positivity)] at ha hb
  have h₁ : ‖a-a'‖*‖b‖ < ε/2 := by
    rcases (norm_nonneg (a-a')).eq_or_lt with h|h
    · rw [← h,zero_mul]; positivity
    · nlinarith
  have h₂ : ‖a'‖*‖b-b'‖ < ε/2 := by
    rcases (norm_nonneg (b-b')).eq_or_lt with h|h
    · rw [← h,mul_zero]; positivity
    · nlinarith
  linarith

def baseAvg (U : H → ℂ) (g : B) := E (fun _ => 2) (fun p => U (g,p))

theorem avg_decay {U : H → ℂ} (hd : Tendsto U (cocompact H) (𝓝 0)) :
    Tendsto (avg (baseAvg U)) (cocompact B) (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero] at hd ⊢
  intro ε hε
  obtain ⟨s,hs,hsub⟩ := mem_cocompact.mp (hd (ε/2) (by positivity))
  have ht := (compact_C.mul (hs.image continuous_fst)).mul compact_C
  filter_upwards [ht.compl_mem_cocompact] with g hg
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine prob_bound fun l => prob_bound fun x => ?_
  refine (hsub (show (act l g,sample (fun _ => 2) x) ∉ s from ?_)).le
  intro h
  apply hg
  exact ⟨l.1.val⁻¹*act l g,⟨_,C.inv_mem l.1.property,_,mem_image_of_mem _ h,rfl⟩,
    l.2.val,l.2.property,by unfold act; group⟩

/-! Orthogonal decomposition in the original regular representation. -/
def space (γ : Γ) : Submodule ℂ Hilbert where
  carrier := {a | Eigen γ a}
  zero_mem' p := by simp
  add_mem' {a b} ha hb p := by rw [map_add,ha p,hb p,smul_add]
  smul_mem' c a ha p := by rw [map_smul,ha p,smul_comm]

theorem space_closed (γ : Γ) : IsClosed (space γ : Set Hilbert) := by
  change IsClosed {a : Hilbert | ∀ p : P, translate (1,p) a = χ γ p • a}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (LinearIsometry.continuous _) (by fun_prop)

theorem orth {I : Type} {φ : I → Γ} (hi : Function.Injective φ) :
    OrthogonalFamily ℂ (fun i => ↥(space (φ i))) (fun i => (space (φ i)).subtypeₗᵢ) :=
  fun _ _ h a b => eig_orth a.property b.property (χ_injective.ne (hi.ne h))

theorem decompose (a b : Hilbert) : ∃ A B' : Γ → Hilbert,
    (∀ γ, Eigen γ (A γ)) ∧ (∀ γ, Eigen γ (B' γ)) ∧ HasSum A a ∧ HasSum B' b ∧
    Summable (fun γ => ‖A γ‖*‖B' γ‖) ∧ (∑' γ, ‖A γ‖*‖B' γ‖) ≤ ‖a‖*‖b‖ := by
  let : ∀ γ, CompleteSpace ↥(space γ) := fun γ => (space_closed γ).completeSpace_coe
  have ht : ⊤ ≤ (⨆ γ, space γ).topologicalClosure := by
    rw [← dense_eigen]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro x ⟨γ,hγ⟩
    exact Submodule.mem_iSup_of_mem γ hγ
  have hd := IsHilbertSum.mkInternal space (orth (Function.injective_id (α := Γ))) ht
  let e := hd.linearIsometryEquiv
  have he (x : Hilbert) : HasSum (fun γ => (e x γ).val) x := by
    have hx := hd.hasSum_linearIsometryEquiv_symm (e x)
    rw [show hd.linearIsometryEquiv.symm (e x) = x from e.symm_apply_apply x] at hx
    exact hx
  have h := lp.tsum_mul_le_mul_norm (by rw [Real.holderConjugate_iff]; norm_num) (e a) (e b)
  rw [e.norm_map,e.norm_map] at h
  exact ⟨_,_,fun γ => (e a γ).property,fun γ => (e b γ).property,he a,he b,h⟩

theorem eigen_sum {I : Type} {φ : I → Γ} (hi : Function.Injective φ)
    {A : I → Hilbert} (ha : ∀ i, Eigen (φ i) (A i)) (hs : Summable (fun i => ‖A i‖^2)) :
    Summable A :=
  ((orth hi).summable_iff_norm_sq_summable (fun i => ⟨A i,ha i⟩)).mpr hs

theorem eigen_ρ {γ : Γ} {a : Hilbert} (ha : Eigen γ a) (g : B) : Eigen γ (ρ g a) := by
  intro p
  unfold ρ
  rw [← translate_mul,show ((1:B),p)*(g,1) = (g,1)*(1,p) by simp,translate_mul,ha p,map_smul]

theorem diagonal_sum {I : Type} {φ : I → Γ} (hi : Function.Injective φ)
    {A B' : I → Hilbert} {a b : Hilbert} (hA : HasSum A a) (hB : HasSum B' b)
    (ha : ∀ i, Eigen (φ i) (A i)) (hb : ∀ i, Eigen (φ i) (B' i)) (g : B) (p : P) :
    HasSum (fun i => bc (A i) (B' i) g * χ (φ i) p) (coefficient μ a b (g,p)) := by
  classical
  rw [translate_coeff]
  have h := Tendsto.inner (𝕜 := ℂ) hB (((translate (g,p)).continuous.tendsto a).comp hA)
  refine h.congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : translate (g,p) (A j) = χ (φ j) p • ρ g (A j) := by
    rw [show (g,p) = (g,(1:P))*((1:B),p) by simp,translate_mul,ha j p,map_smul]
    rfl
  rw [he,inner_smul_right,sum_inner,Finset.sum_eq_single_of_mem j hj,mul_comm]
  · rfl
  intro i _ hij
  exact eig_orth (hb i) (eigen_ρ (ha j) g) (χ_injective.ne (hi.ne hij))

theorem χ_unit (γ : Γ) (p : P) : star (χ γ p) * χ γ p = 1 := by
  rw [← ContinuousMap.star_apply,← χ_neg,← ContinuousMap.mul_apply,← χ_add,neg_add_cancel]
  simp [χ,charP]

theorem χ_norm (γ : Γ) (p : P) : ‖χ γ p‖ = 1 := by
  have h := congrArg norm (χ_unit γ p)
  rw [norm_mul,norm_star,norm_one] at h
  nlinarith [norm_nonneg (χ γ p)]

theorem χ_inv (γ : Γ) (p : P) : star (χ γ p⁻¹) = χ γ p := by
  have h : χ γ p⁻¹ * χ γ p = 1 := by
    rw [← χ_mul,inv_mul_cancel]
    simp [χ,charP,mFourier]
  exact mul_left_cancel₀ (show χ γ p⁻¹ ≠ 0 from left_ne_zero_of_mul_eq_one h)
    (by rw [h,mul_comm,χ_unit])

theorem twist_mem (γ : Γ) (a : Hilbert) :
    MemLp (fun x : H => star (χ γ x.2) * a x) 2 μ :=
  (Lp.memLp a).congr_norm (((χ γ).continuous.comp continuous_snd).star.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable a)) (ae_of_all _ fun x => by rw [norm_mul,norm_star,χ_norm,one_mul])

def twist (γ : Γ) (a : Hilbert) : Hilbert := (twist_mem γ a).toLp _

theorem twist_norm (γ : Γ) (a : Hilbert) : ‖twist γ a‖ = ‖a‖ := by
  rw [twist,Lp.norm_toLp,Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (ae_of_all _ fun x => by rw [norm_mul,norm_star,χ_norm,one_mul])

theorem twist_eigen (γ : Γ) {a : Hilbert} (ha : Fixed a) : Eigen γ (twist γ a) := by
  intro p
  have hm := measurePreserving_mul_left μ ((1:B),p)⁻¹
  apply Lp.ext
  have ht := (twist_mem γ a).coeFn_toLp
  have hap : ∀ᵐ x ∂μ, a (((1:B),p)⁻¹*x) = a x := by
    have hh := Lp.coeFn_compMeasurePreserving a hm
    change ⇑(translate (1,p) a) =ᵐ[μ] _ at hh
    rw [ha p] at hh
    exact hh.symm
  filter_upwards [Lp.coeFn_compMeasurePreserving (twist γ a) hm,
    hm.quasiMeasurePreserving.ae ht,Lp.coeFn_smul (χ γ p) (twist γ a),ht,hap]
    with x h₁ h₂ h₃ h₄ h₅
  change Lp.compMeasurePreserving _ hm (twist γ a) x = _
  rw [h₁,Function.comp_apply,h₃,Pi.smul_apply,smul_eq_mul]
  unfold twist
  rw [h₂,h₄,h₅,Prod.snd_mul,Prod.snd_inv,χ_mul,star_mul,χ_inv]
  ring

theorem twist_bc (γ : Γ) (a b : Hilbert) (g : B) :
    bc (twist γ a) (twist γ b) g = bc a b g := by
  change inner ℂ _ (translate (g,1) _) = inner ℂ _ (translate (g,1) _)
  rw [← translate_coeff,← translate_coeff,coefficient,coefficient]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_mul_left μ (g,(1:P))⁻¹).quasiMeasurePreserving.ae
    (twist_mem γ a).coeFn_toLp,(twist_mem γ b).coeFn_toLp] with x h₁ h₂
  unfold twist
  rw [h₁,h₂,Prod.snd_mul,Prod.snd_inv,inv_one,one_mul,star_mul,star_star]
  linear_combination (a ((g,(1:P))⁻¹*x)*star (b x)) * χ_unit γ x.2

/-! A square-summable coefficient pair for the obstruction. -/
theorem balanced (v : Pair) : ∃ w : Pair, w.f = v.f ∧ ‖w.a‖^2 = v.cost ∧ ‖w.b‖^2 = v.cost := by
  rcases v.nonneg.eq_or_lt with h|h
  · have hz : Fixed 0 := fun _ => map_zero _
    refine ⟨⟨0,0,hz,hz⟩,?_,by simp [← h],by simp [← h]⟩
    funext g
    have he : v.f g = 0 := norm_le_zero_iff.mp ((bc_bound v.a v.b g).trans_eq h.symm)
    rw [he]
    simp [Pair.f,bc]
  have ha : 0 < ‖v.a‖ := pos_of_mul_pos_left h (norm_nonneg _)
  let c := √v.cost / ‖v.a‖
  have hc : 0 < c := by unfold c; positivity
  let w : Pair := ⟨(c:ℂ) • v.a,(c:ℂ)⁻¹ • v.b,fixed_smul v.fa _,fixed_smul v.fb _⟩
  have he : ‖w.a‖ = √v.cost := by
    simp only [w,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact div_mul_cancel₀ _ ha.ne'
  have hf : ‖w.b‖ = √v.cost := by
    simp only [w,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    apply mul_left_cancel₀ hc.ne'
    rw [mul_inv_cancel_left₀ hc.ne',show c = √v.cost / ‖v.a‖ from rfl,
      div_mul_eq_mul_div,← sq,sq_sqrt h.le,eq_div_iff ha.ne',Pair.cost,mul_comm]
  refine ⟨w,?_,by rw [he,sq_sqrt h.le],by rw [hf,sq_sqrt h.le]⟩
  funext g
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [w,Pair.f,bc,map_smul,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
    mul_inv_cancel_left₀ hn]

theorem term_pair (v : Pair) (z : ℂ) (γ : Γ) :
    ∃ a b : Hilbert, Eigen γ a ∧ Eigen γ b ∧ ‖a‖^2 = ‖z‖*v.cost ∧ ‖b‖^2 = ‖z‖*v.cost ∧
      ∀ g, bc a b g = z*v.f g := by
  let V : Pair := ⟨z • v.a,v.b,fixed_smul v.fa z,v.fb⟩
  have hc : V.cost = ‖z‖*v.cost := by simp only [V,Pair.cost,norm_smul,mul_assoc]
  obtain ⟨w,he,ha,hb⟩ := balanced V
  refine ⟨_,_,twist_eigen γ w.fa,twist_eigen γ w.fb,?_,?_,fun g => ?_⟩
  · rw [twist_norm,ha,hc]
  · rw [twist_norm,hb,hc]
  · rw [twist_bc]
    change w.f g = _
    rw [he]
    simp only [V,Pair.f,bc,map_smul,inner_smul_right]

abbrev Note := {n : ℤ // n ≠ 0}
abbrev Band := ℕ × Fin 3 × Note

def key (i : Band) := freq i.1 i.2.1 i.2.2.val
def scalar (i : Band) := coeff i.2.1 i.2.2.val

theorem key_inj : Function.Injective key := by
  rintro ⟨j,i,n⟩ ⟨k,l,m⟩ h
  have he := congrArg (fun γ : Γ => γ j i) h
  change freq j i n.val j i = freq k l m.val j i at he
  rw [freq,freq,Finsupp.single_eq_same,Pi.single_eq_same] at he
  by_cases hj : k = j
  · subst k
    rw [Finsupp.single_eq_same] at he
    by_cases hi : i = l
    · subst l
      rw [Pi.single_eq_same] at he
      rw [Subtype.ext he]
    · rw [Pi.single_eq_of_ne hi] at he
      exact (n.property he).elim
  · rw [Finsupp.single_eq_of_ne (Ne.symm hj)] at he
    exact (n.property he).elim

theorem band_sum {f : ℕ → Pair} (hs : Summable (fun j => (f j).cost)) :
    Summable (fun i : Band => ‖scalar i‖*(f i.1).cost) := by
  have h : Summable (fun i : Fin 3 × Note => ‖coeff i.1 i.2.val‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun i => (coeff_sum i).subtype _,(hasSum_fintype _).summable⟩
  refine (summable_prod_of_nonneg (fun i => mul_nonneg (norm_nonneg _) (f i.1).nonneg)).mpr
    ⟨fun j => h.mul_right (f j).cost,?_⟩
  simp only [scalar,tsum_mul_right]
  exact hs.mul_left _

theorem assemble {f : ℕ → Pair} (hs : Summable (fun j => (f j).cost)) :
    ∃ a b : Hilbert, ∀ g : B, ∀ p : P,
      coefficient μ a b (g,p) = ∑' j, (f j).f g * h (p.toAdd j) := by
  choose A B' ha hb h₁ h₂ he using fun i : Band => term_pair (f i.1) (scalar i) (key i)
  have hA := eigen_sum key_inj ha (by simp_rw [h₁]; exact band_sum hs)
  have hB := eigen_sum key_inj hb (by simp_rw [h₂]; exact band_sum hs)
  refine ⟨∑' i, A i,∑' i, B' i,fun g p => ?_⟩
  have hr := diagonal_sum key_inj hA.hasSum hB.hasSum ha hb g p
  simp_rw [he] at hr
  rw [← hr.tsum_eq,hr.summable.tsum_prod]
  apply tsum_congr
  intro j
  rw [(hr.summable.prod_factor j).tsum_prod,tsum_fintype,h_expansion,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← tsum_mul_left]
  have hsub : Function.support (fun n : ℤ => (f j).f g * (coeff i n * χ (freq j i n) p)) ⊆
      {n | n ≠ 0} := by
    intro n hn
    exact fun h => hn (by simp [h,coeff_zero])
  rw [← tsum_subtype_eq_of_support_subset hsub]
  exact tsum_congr fun n => by simp only [scalar,key]; ring

/-! A summable majorant independent of the radius increment. -/
def charge (γ : Γ) (j : ℕ) := if j ∈ γ.support then
  (3/4:ℝ) * (1/2:ℝ)^(γ.support.card-1) else 0

theorem charge_pos (γ : Γ) (j : ℕ) : 0 ≤ charge γ j := by
  unfold charge; split <;> positivity

theorem charge_sum (γ : Γ) : Summable (charge γ) ∧ (∑' j, charge γ j) ≤ 3/4 := by
  have h (j : ℕ) (hj : j ∉ γ.support) : charge γ j = 0 := if_neg hj
  refine ⟨summable_of_ne_finset_zero (s := γ.support) h,?_⟩
  rw [tsum_eq_sum h,Finset.sum_congr rfl (fun j hj => show charge γ j = _ from if_pos hj),
    Finset.sum_const,nsmul_eq_mul]
  nlinarith [count_bound γ.support.card]

theorem charge_bound (γ : Γ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖R j t (charP γ)‖ ≤ charge γ j := by
  rw [charge,R_char]
  split_ifs with hj
  · rw [norm_mul,norm_prod]
    refine mul_le_mul (diff_bound (Finsupp.mem_support_iff.mp hj) ht) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    rw [← Finset.card_erase_of_mem hj,← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i hi => sphere_bound (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hi).2))
  · simp

theorem transpose_bound {I : Type} (F : I → ℕ → ℝ) (M : I → ℝ)
    (hn : ∀ i j, 0 ≤ F i j) (hs : ∀ i, Summable (F i)) (hM : Summable M)
    (hle : ∀ i, ∑' j, F i j ≤ M i) :
    (∀ j, Summable fun i => F i j) ∧ Summable (fun j => ∑' i, F i j) ∧
    (∑' j, ∑' i, F i j) ≤ ∑' i, M i := by
  have H : Summable (fun i => ∑' j, F i j) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg (hn i)) hle hM
  have h : Summable (Function.uncurry F) :=
    (summable_prod_of_nonneg (f := Function.uncurry F) (fun p => hn p.1 p.2)).2 ⟨hs,H⟩
  have h' : Summable (fun p : ℕ × I => F p.2 p.1) := h.prod_symm
  exact ⟨fun j => h'.prod_factor j,h'.prod,h.tsum_comm.le.trans (H.tsum_le_tsum hle hM)⟩

theorem charge_total {m : Γ → ℝ} (hm : ∀ γ, 0 ≤ m γ) (hs : Summable m) :
    (∀ j, Summable fun γ => charge γ j * m γ) ∧
    Summable (fun j => ∑' γ, charge γ j * m γ) ∧
    (∑' j, ∑' γ, charge γ j * m γ) ≤ 3/4 * ∑' γ, m γ := by
  have hle (γ : Γ) : ∑' j, charge γ j * m γ ≤ 3/4 * m γ := by
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (charge_sum γ).2 (hm γ)
  have ht := transpose_bound (fun γ j => charge γ j * m γ) (fun γ => 3/4 * m γ)
    (fun γ j => mul_nonneg (charge_pos γ j) (hm γ))
    (fun γ => (charge_sum γ).1.mul_right (m γ)) (hs.mul_left (3/4)) hle
  exact ⟨ht.1,ht.2.1,ht.2.2.trans_eq (tsum_mul_left (a := (3/4:ℝ)) (f := m))⟩

theorem control_sum {F : Γ → B → ℂ} {m : Γ → ℝ} {f : B → ℂ}
    (hc : ∀ γ, Continuous (F γ)) (hf : ∀ γ, Control (F γ) (m γ))
    (hs : Summable m) (he : ∀ g, HasSum (fun γ => F γ g) (f g)) :
    Control f (∑' γ, m γ) := by
  refine ⟨fun g => (he g).norm_le_of_bounded hs.hasSum (fun γ => (hf γ).1 _),fun x y z hz => ?_⟩
  have H (t : ℝ) : HasSum (fun γ => probe x y t (F γ)) (probe x y t f) :=
    hasSum_integral_of_dominated_convergence (μ := μz t)
      (F := fun γ (k : C) => F γ (x*k.val*y)) (f := fun k => f (x*k.val*y))
      (fun γ _ => m γ) (fun γ => ((hc γ).comp (by fun_prop :
        Continuous (fun k : C => x*k.val*y))).aestronglyMeasurable)
      (fun γ => ae_of_all _ fun _ => (hf γ).1 _) (ae_of_all _ fun _ => hs) (integrable_const _)
      (ae_of_all _ fun _ => he _)
  exact ((H z).sub (H 0)).norm_le_of_bounded (hs.hasSum.mul_left _) fun γ => (hf γ).2 _ _ _ hz

theorem sample_cont (r : ℕ → ℝ) : Continuous (sample r) :=
  continuous_ofAdd.comp (continuous_pi fun i =>
    shell_cont.comp (continuous_const.prodMk (continuous_apply i)))

theorem sample_var (j : ℕ) (x : Angles) : Continuous (fun t => sample (radii j t) x) := by
  apply continuous_ofAdd.comp
  apply continuous_pi
  intro i
  have hc : Continuous (fun t => radii j t i) := by
    unfold radii; split_ifs <;> fun_prop
  exact shell_cont.comp (hc.prodMk continuous_const)

theorem E_cont (a b : Hilbert) (r : ℕ → ℝ) :
    Continuous (fun g : B => E r (fun p => coefficient μ a b (g,p))) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  exact tendsto_integral_filter_of_norm_le_const (μ := angular)
    (F := fun (h : B) (x : Angles) => coefficient μ a b (h,sample r x))
    (f := fun x => coefficient μ a b (g,sample r x))
    (Eventually.of_forall fun h => ((coeff_cont a b).comp
      (continuous_const.prodMk (sample_cont r))).aestronglyMeasurable)
    ⟨_,Eventually.of_forall fun _ => ae_of_all _ fun _ => coeff_bound a b _⟩
    (ae_of_all _ fun x => ((coeff_cont a b).comp
      (continuous_id.prodMk (continuous_const (y := sample r x)))).tendsto g)

theorem E_lim (a b : Hilbert) (g : B) (j : ℕ) :
    Tendsto (fun t => E (radii j t) (fun p => coefficient μ a b (g,p))) (𝓝[>] (0:ℝ))
      (𝓝 (baseAvg (coefficient μ a b) g)) := by
  refine tendsto_integral_filter_of_norm_le_const (μ := angular)
    (F := fun t x => coefficient μ a b (g,sample (radii j t) x))
    (f := fun x => coefficient μ a b (g,sample (fun _ => 2) x))
    (Eventually.of_forall fun t => ((coeff_cont a b).comp
      (continuous_const.prodMk (sample_cont (radii j t)))).aestronglyMeasurable)
    ⟨_,Eventually.of_forall fun _ => ae_of_all _ fun _ => coeff_bound a b _⟩
    (ae_of_all _ fun x => ?_)
  have he : radii j 0 = fun _ => 2 := by funext i; simp [radii]
  have h := ((coeff_cont a b).comp
    ((continuous_const (y := g)).prodMk (sample_var j x))).tendsto 0
  simp only [Function.comp_apply,he] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem control_limit {F : ℝ → B → ℂ} {f : B → ℂ} {M : ℝ}
    (hc : ∀ t, Continuous (F t)) (hb : ∀ t, 0 < t → Control (F t) M)
    (he : ∀ g, Tendsto (fun t => F t g) (𝓝[>] 0) (𝓝 (f g))) :
    Control f M := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine ⟨fun g => le_of_tendsto (he g).norm (hpos.mono fun t ht => (hb t ht).1 g),
    fun x y z hz => ?_⟩
  have hp (s : ℝ) : Tendsto (fun t => probe x y s (F t)) (𝓝[>] 0) (𝓝 (probe x y s f)) :=
    tendsto_integral_filter_of_norm_le_const (μ := μz s)
      (F := fun t (k : C) => F t (x*k.val*y)) (f := fun k => f (x*k.val*y))
      (Eventually.of_forall fun t => ((hc t).comp (by fun_prop :
        Continuous (fun k : C => x*k.val*y))).aestronglyMeasurable)
      ⟨M,hpos.mono fun t ht => ae_of_all _ fun _ => (hb t ht).1 _⟩ (ae_of_all _ fun _ => he _)
  exact le_of_tendsto ((hp z).sub (hp 0)).norm (hpos.mono fun t ht => (hb t ht).2 x y z hz)

def diff (j : ℕ) (t : ℝ) (W : H → ℂ) (g : B) := R j t (fun p => W (g,p))

theorem diff_series {a b : Hilbert} {A B' : Γ → Hilbert} (ha : ∀ γ, Eigen γ (A γ))
    (hb : ∀ γ, Eigen γ (B' γ)) (hA : HasSum A a) (hB : HasSum B' b)
    (hs : Summable fun γ => ‖A γ‖*‖B' γ‖) (j : ℕ) (t : ℝ) (g : B) :
    HasSum (fun γ => R j t (charP γ) * bc (A γ) (B' γ) g) (diff j t (coefficient μ a b) g) := by
  have he (r : ℕ → ℝ) :
      HasSum (fun γ => bc (A γ) (B' γ) g * E r (charP γ))
        (E r (fun p => coefficient μ a b (g,p))) := by
    have H := hasSum_integral_of_dominated_convergence (μ := angular)
      (F := fun γ x => bc (A γ) (B' γ) g * χ γ (sample r x))
      (f := fun x => coefficient μ a b (g,sample r x)) (fun γ _ => ‖A γ‖*‖B' γ‖)
      (fun γ => (continuous_const.mul ((χ γ).continuous.comp (sample_cont r))).aestronglyMeasurable)
      (fun γ => ae_of_all _ fun x => by rw [norm_mul,χ_norm,mul_one]; exact bc_bound ..)
      (ae_of_all _ fun _ => hs) (integrable_const _)
      (ae_of_all _ fun x => diagonal_sum Function.injective_id hA hB ha hb g (sample r x))
    simp only [integral_const_mul] at H
    exact H
  convert! ((he (radii j t)).sub (he (fun _ => 2))).div_const (t:ℂ) using 1
  funext γ
  unfold R
  ring

theorem control_mono {f : B → ℂ} {a b : ℝ} (h : Control f a) (hle : a ≤ b) : Control f b :=
  ⟨fun g => (h.1 g).trans hle,fun x y z hz =>
    (h.2 x y z hz).trans (mul_le_mul_of_nonneg_left hle (sqrt_nonneg _))⟩

theorem diff_control (a b : Hilbert) :
    ∃ m : ℕ → ℝ, (∀ j, 0 ≤ m j) ∧ Summable m ∧ (∑' j, m j) ≤ 3/4 * (‖a‖*‖b‖) ∧
      ∀ j t, 0 < t → Control (diff j t (coefficient μ a b)) (m j) := by
  obtain ⟨A,B',ha,hb,hA,hB,hs,hle⟩ := decompose a b
  have hn (γ : Γ) := mul_nonneg (norm_nonneg (A γ)) (norm_nonneg (B' γ))
  obtain ⟨hi,hj,hk⟩ := charge_total hn hs
  refine ⟨_,fun j => tsum_nonneg fun γ => mul_nonneg (charge_pos γ j) (hn γ),hj,
    hk.trans (mul_le_mul_of_nonneg_left hle (by norm_num)),fun j t ht => ?_⟩
  refine control_sum (F := fun γ g => R j t (charP γ) * bc (A γ) (B' γ) g)
    (fun γ => continuous_const.mul (bc_cont _ _)) (fun γ => ?_) (hi j)
    (diff_series ha hb hA hB hs j t)
  exact control_mono (control_scale (control_bc _ _) _) (mul_le_mul_of_nonneg_right
    (charge_bound γ j ht) (hn γ))

theorem diff_limit {a b c d' : Hilbert} {f : ℕ → Pair}
    (he : ∀ g : B, ∀ p : P, coefficient μ a b (g,p) = ∑' j, (f j).f g * h (p.toAdd j))
    {W : H → ℂ} (hw : (fun g => coefficient μ c d' g * coefficient μ a b g - coefficient μ a b g) = W)
    (j : ℕ) (g : B) :
    Tendsto (fun t => diff j t W g) (𝓝[>] 0) (𝓝 (err (baseAvg (coefficient μ c d')) (f j) g)) := by
  let U := fun p => coefficient μ c d' (g,p)
  have h₁ : Tendsto (fun t : ℝ => 1 + (t:ℂ)/4) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Continuous (fun t : ℝ => 1 + (t:ℂ)/4) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)).tendsto
  have H := (h₁.mul ((E_lim c d' g j).sub (tendsto_const_nhds (x := (1:ℂ))))).mul
    (tendsto_const_nhds (x := (f j).f g))
  rw [one_mul] at H
  refine H.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have hi : Integrable (fun x => U (sample (radii j t) x)) angular :=
    ((coeff_cont c d').comp ((continuous_const (y := g)).prodMk
      (sample_cont (radii j t)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hw,diff]
  simp_rw [he]
  exact (extract U (fun i => (f i).f g) j ht.1 ht.2 hi).symm

theorem obstruction_bound {a b c d' η ζ : Hilbert} {f : ℕ → Pair}
    (he : ∀ g : B, ∀ p : P, coefficient μ a b (g,p) = ∑' j, (f j).f g * h (p.toAdd j))
    (hl : ∀ (u : B → ℂ), Continuous u → Tendsto (avg u) (cocompact B) (𝓝 0) →
      ∀ b : ℕ → ℝ, (∀ j, 0 ≤ b j) → Summable b →
        (∀ j, Control (err u (f j)) (b j)) → 1 ≤ ∑' j, b j)
    (hw : (fun g => coefficient μ c d' g * coefficient μ a b g - coefficient μ a b g) =
      coefficient μ η ζ) :
    1 ≤ 3/4 * (‖η‖ * ‖ζ‖) := by
  obtain ⟨m,hn,hs,hb,hc⟩ := diff_control η ζ
  refine le_trans (hl _ (E_cont c d' (fun _ => 2)) (avg_decay (coeff_decay c d')) m hn hs
    (fun j => ?_)) hb
  refine control_limit (F := fun t => diff j t (coefficient μ η ζ)) (fun t => ?_)
    (hc j) (diff_limit he hw j)
  exact ((E_cont η ζ (radii j t)).sub (E_cont η ζ (fun _ => 2))).div_const (t:ℂ)

theorem refute : ¬ (type_of% @OMA.S_mo_492172.main) := by
  intro hmain
  obtain ⟨f,hs,hl⟩ := obstruction
  obtain ⟨a,b,he⟩ := assemble hs
  obtain ⟨U,⟨c,d',rfl⟩,η,ζ,hw,hlt⟩ := test_root hmain a b
  linarith [obstruction_bound he hl hw]

end Eymard

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492172.main) := by
  exact Eymard.refute
