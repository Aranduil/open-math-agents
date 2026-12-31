import OMAStatements.S_mo_391508
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Pairwise.Chain
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A disproof of the approximately planar grid bound on the sphere

Problem by Dmytro Taranovsky, https://mathoverflow.net/questions/391508
Formal statement by Toolbloxindex. Proof by Polymath45 with Codex.
Prior work by PythonProgrammer77 on branched seams and shrinking tolerance
(Left to Solve desk notes 3319864, 3320061 and 3320221) informed this construction.

A pair of bent interfaces reduces the mismatch of the two local lattice charts
to a rotation walk with absorbing directions. We repeat the construction inside
the straight pieces. Only a small total length of unmatched interface remains.
After stereographic transfer, we complete the sites to a separated net and
triangulate by radial projection. Comparing cone volumes calibrates the scale
against the reference side length in the question.
-/

/- SeamStatement -/
section
namespace OMA.S_mo_391508
def OriginalAssertion : Prop :=
∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (hn : 20 < n) (R : ℝ), (0 < R →
        ∀ faces : Finset (Finset Point),
          ((faces.card = n ∧ IsSphericalTriangulation R faces) →
            ε * Real.sqrt (n : ℝ) ≤
              ((outlierEdges R ε (referenceLength R n hn) faces).card : ℝ)))
end OMA.S_mo_391508
end

/- SeamAPI -/
section
namespace KestrelSeam
open OMA.S_mo_391508
noncomputable section
open scoped Classical

def Net (h : ℝ) (X : Finset Point) : Prop :=
  (∀ x ∈ X, x ∈ Metric.sphere (0 : Point) 1) ∧
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → (4/5)*h ≤ arcLength 1 x y) ∧
  ∀ p ∈ Metric.sphere (0 : Point) 1, ∃ x ∈ X, arcLength 1 p x ≤ (4/5)*h

def shortPairs (h : ℝ) (X : Finset Point) : Finset (Finset Point) :=
  (X.powersetCard 2).filter (fun e =>
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h)

def bad (δ h : ℝ) (E : Finset (Finset Point)) : Finset (Finset Point) :=
  E.filter (fun e =>
    ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧
      (arcLength 1 x y > (1+δ)*h ∨ arcLength 1 x y < (1-δ)*h))

def MeshSupply : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
    ∃ (h : ℝ) (X : Finset Point), 0 < h ∧ h < r ∧ Net h X ∧
      ((bad δ h (shortPairs h X)).card : ℝ)*h < b

def HullCompletion : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ (h : ℝ) (X : Finset Point), 0 < h → h < r → Net h X →
    ∃ F : Finset (Finset Point), IsSphericalTriangulation 1 F ∧ edges F ⊆ shortPairs h X

def Calibration : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (δ b r : ℝ), 0 < δ ∧ 0 < b ∧ 0 < r ∧
    ∀ (h : ℝ) (F : Finset (Finset Point)), 0 < h → h < r → IsSphericalTriangulation 1 F →
      (∀ e ∈ edges F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h) →
      ((bad δ h (edges F)).card : ℝ)*h < b →
      ∃ hF : 20 < F.card, ((outlierEdges 1 ε (referenceLength 1 F.card hF) F).card : ℝ)
        < ε * Real.sqrt (F.card : ℝ)

theorem combine (A : MeshSupply) (B : HullCompletion) (C : Calibration) :
    ¬ OriginalAssertion := by
  rintro ⟨ε,he,H⟩
  obtain ⟨δ,b,r,hd,hb,hr,cal⟩ := C ε he
  obtain ⟨s,hs,hull⟩ := B
  obtain ⟨h,X,hp,hmin,hnet,hbad⟩ := A δ hd b hb (min r s) (lt_min hr hs)
  obtain ⟨hr',hs'⟩ := lt_min_iff.mp hmin
  obtain ⟨F,ht,hsub⟩ := hull h X hp hs' hnet
  have len : ∀ e ∈ edges F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h :=
    fun _ he => (Finset.mem_filter.mp (hsub he)).2
  have le : bad δ h (edges F) ⊆ bad δ h (shortPairs h X) := by
    intro e he
    obtain ⟨he,hw⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hsub he, hw⟩
  have bound := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card le) : ((bad δ h (edges F)).card : ℝ) ≤ _)
    hp.le).trans_lt hbad
  obtain ⟨hF,hout⟩ := cal h F hp hr' ht len bound
  exact hout.not_ge (H F.card hF 1 zero_lt_one F ⟨rfl, ht⟩)
end
end KestrelSeam
end

/- AreaEstimate -/
section
namespace KestrelSeam
open OMA.S_mo_391508
noncomputable section
open scoped Classical

def AreaEstimate : Prop :=
  ∀ q : ℝ, 0 < q → ∃ δ b r : ℝ, 0 < δ ∧ 0 < b ∧ 0 < r ∧
    ∀ (h : ℝ) (F : Finset (Finset Point)), 0 < h → h < r →
      IsSphericalTriangulation 1 F →
      (∀ e ∈ edges F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h) →
      ((bad δ h (edges F)).card : ℝ)*h < b →
      |(F.card : ℝ)*h^2 - 16*Real.pi/Real.sqrt 3| < q

end
end KestrelSeam
end

/- RefLimit -/
section
open Filter Set Topology
namespace KestrelSeam
open OMA.S_mo_391508
noncomputable section

def calConst : ℝ := 16 * Real.pi / Real.sqrt 3

def calAngle (t : ℝ) : ℝ := (Real.pi + 4 * Real.pi * t) / 3
def calCos (t : ℝ) : ℝ := Real.cos (calAngle t)
def calG (t : ℝ) : ℝ := calCos t / (1 - calCos t)
def calS (t : ℝ) : ℝ := Real.arccos (calG t)
def refSeq (n : ℕ) : ℝ := calS (n : ℝ)⁻¹

lemma calConst_pos : 0 < calConst := by
  unfold calConst
  positivity

lemma calCos_zero : calCos 0 = 1/2 := by simp [calCos, calAngle, Real.cos_pi_div_three]
lemma calG_zero : calG 0 = 1 := by rw [calG, calCos_zero]; norm_num
lemma calS_zero : calS 0 = 0 := by rw [calS, calG_zero, Real.arccos_one]

lemma calCos_deriv : HasDerivAt calCos (-(Real.sqrt 3 / 2) * (4 * Real.pi / 3)) 0 := by
  have ha : HasDerivAt calAngle (4 * Real.pi / 3) 0 := by
    have hh := (((hasDerivAt_id (0 : ℝ)).const_mul (4 * Real.pi)).const_add Real.pi).div_const 3
    rw [mul_one] at hh
    exact hh
  have hc := (Real.hasDerivAt_cos (calAngle 0)).comp 0 ha
  rw [show calAngle 0 = Real.pi / 3 by simp [calAngle], Real.sin_pi_div_three] at hc
  exact hc

lemma calG_deriv : HasDerivAt calG (-(8 * Real.pi * Real.sqrt 3 / 3)) 0 := by
  have hd := calCos_deriv.div (calCos_deriv.const_sub 1) (by rw [calCos_zero]; norm_num)
  have hv : ((-(Real.sqrt 3 / 2) * (4 * Real.pi / 3)) * (1 - calCos 0) - calCos 0 * -(-(Real.sqrt 3 / 2) * (4 * Real.pi / 3))) / (1 - calCos 0) ^ 2 = -(8 * Real.pi * Real.sqrt 3 / 3) := by
    rw [calCos_zero]
    ring
  rw [hv] at hd
  exact hd

lemma refSeq_eq (n : ℕ) (hn : 20 < n) :
    referenceLength 1 n hn = refSeq n := by
  simp [referenceLength, refSeq, calS, calG, calCos, calAngle, div_eq_mul_inv]

lemma inv_nat_tendsto : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [Nat.ne_of_gt hn]

lemma refSeq_tendsto : Tendsto refSeq atTop (𝓝 0) := by
  have hg := calG_deriv.continuousAt.tendsto.comp (inv_nat_tendsto.mono_right nhdsWithin_le_nhds)
  have hs := (Real.continuous_arccos.tendsto (calG 0)).comp hg
  change Tendsto (fun n : ℕ => Real.arccos (calG (n : ℝ)⁻¹)) atTop (𝓝 0)
  simpa [Function.comp_def, calG_zero, Real.arccos_one] using hs

lemma calG_bounds (n : ℕ) (hn : 20 < n) :
    0 ≤ calG (n : ℝ)⁻¹ ∧ calG (n : ℝ)⁻¹ < 1 := by
  have hn' : (20 : ℝ) < n := by exact_mod_cast hn
  have hi : 0 < (n : ℝ)⁻¹ := by positivity
  have hi' : (n : ℝ)⁻¹ < 1/20 := by
    have := inv_lt_inv₀ (by positivity : (0:ℝ)<n) (by norm_num : (0:ℝ)<20)
    simpa [one_div] using this.mpr hn'
  have ha : Real.pi / 3 < calAngle (n : ℝ)⁻¹ := by
    unfold calAngle
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos hi]
  have hb : calAngle (n : ℝ)⁻¹ < Real.pi / 2 := by
    unfold calAngle
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hi')]
  have hc : 0 ≤ calCos (n : ℝ)⁻¹ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb.le⟩
  have hc' : calCos (n : ℝ)⁻¹ < 1/2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ha
  unfold calG
  have hd : 0 < 1 - calCos (n : ℝ)⁻¹ := by linarith
  exact ⟨div_nonneg hc hd.le, (div_lt_one hd).mpr (by linarith)⟩

lemma refSeq_pos (n : ℕ) (hn : 20 < n) : 0 < refSeq n := by
  exact Real.arccos_pos.mpr (calG_bounds n hn).2

lemma refSeq_cos (n : ℕ) (hn : 20 < n) : Real.cos (refSeq n) = calG (n : ℝ)⁻¹ := by
  obtain ⟨hg,hg'⟩ := calG_bounds n hn
  exact Real.cos_arccos (by linarith) hg'.le

lemma sinc_identity (n : ℕ) (hn : 20 < n) :
    refSeq n ^ 2 * Real.sinc (refSeq n / 2) ^ 2 =
      2 * (1 - calG (n:ℝ)⁻¹) := by
  have hp := refSeq_pos n hn
  rw [Real.sinc_of_ne_zero (by positivity : refSeq n / 2 ≠ 0)]
  have hcos := Real.cos_two_mul' (refSeq n / 2)
  rw [show 2 * (refSeq n / 2) = refSeq n by ring, refSeq_cos n hn] at hcos
  have hsin := Real.sin_sq_add_cos_sq (refSeq n / 2)
  calc
    _ = 4 * Real.sin (refSeq n / 2)^2 := by field_simp; ring
    _ = _ := by linarith

theorem refSeq_limit : Tendsto (fun n : ℕ => (n : ℝ) * refSeq n ^ 2) atTop (𝓝 calConst) := by
  have hd := calG_deriv.tendsto_slope_zero.comp inv_nat_tendsto
  have ha : Tendsto (fun n : ℕ => (n : ℝ) * (1 - calG (n : ℝ)⁻¹)) atTop
      (𝓝 (8 * Real.pi * Real.sqrt 3 / 3)) := by
    have hh := hd.neg
    simpa [Function.comp_def, smul_eq_mul, calG_zero, ← mul_neg] using hh
  have hs : Tendsto (fun n : ℕ => Real.sinc (refSeq n / 2)) atTop (𝓝 1) := by
    have hp := refSeq_tendsto.div_const 2
    simpa [Function.comp_def, Real.sinc_zero] using (Real.continuous_sinc.tendsto 0).comp (by simpa using hp)
  have hb := (ha.const_mul 2).div (hs.pow 2) (by norm_num : (1 : ℝ)^2 ≠ 0)
  have hconst : 2 * (8 * Real.pi * Real.sqrt 3 / 3) / (1 : ℝ)^2 = calConst := by
    unfold calConst
    have hs3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    field_simp
    nlinarith
  rw [hconst] at hb
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop (20 : ℕ), hs.eventually_ne (by norm_num : (1:ℝ) ≠ 0)] with n hn hsn
  change 2 * ((n : ℝ) * (1 - calG (n : ℝ)⁻¹)) / Real.sinc (refSeq n / 2)^2 =
    (n : ℝ) * refSeq n ^ 2
  apply (div_eq_iff (pow_ne_zero 2 hsn)).mpr
  rw [mul_assoc, sinc_identity n hn]
  ring

end
end KestrelSeam
end

/- Calibration -/
section
open Filter Set Topology
namespace KestrelSeam
open OMA.S_mo_391508
open scoped Classical
noncomputable section

lemma bad_mono_tol {δ δ' h : ℝ} (hd : δ' ≤ δ) (hp : 0 ≤ h) (E : Finset (Finset Point)) :
    bad δ h E ⊆ bad δ' h E := by
  intro e he
  obtain ⟨he, x, hx, y, hy, hxy, hbad⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨he, x,hx,y,hy,hxy, ?_⟩
  have hu : (1+δ')*h ≤ (1+δ)*h := mul_le_mul_of_nonneg_right (by linarith) hp
  have hl : (1-δ)*h ≤ (1-δ')*h := mul_le_mul_of_nonneg_right (by linarith) hp
  exact hbad.elim (fun h => Or.inl (hu.trans_lt h)) (fun h => Or.inr (h.trans_le hl))

lemma calibrated_sq {K e n h s : ℝ} (hK : 0 < K) (he : 0 < e) (he1 : e ≤ 1)
    (hn : 0 < n) (hh : 0 < h) (hs : 0 ≤ s)
    (hnear : |n*h^2-K| < K*e/100) (snear : |n*s^2-K| < K*e/100) :
    K/2 < n*h^2 ∧ |s-h| < (e/10)*h := by
  have heK : K*e ≤ K := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr he1)]
  have hbase : K/2 < n*h^2 := by
    have := (abs_lt.mp hnear).1
    linarith
  have habs : n * |s^2-h^2| < 2*(K*e/100) := by
    calc
      _ = |(n*s^2-K)-(n*h^2-K)| := by
        rw [show (n*s^2-K)-(n*h^2-K) = n*(s^2-h^2) by ring, abs_mul, abs_of_pos hn]
      _ ≤ |n*s^2-K| + |n*h^2-K| := abs_sub _ _
      _ < _ := by linarith
  have hprod : 2*(K*e/100) < (e/10)*(n*h^2) := by
    have := mul_lt_mul_of_pos_left hbase (by positivity : 0 < e/10)
    nlinarith [mul_pos hK he]
  have hh' : |s^2-h^2| < (e/10)*h^2 := by
    by_contra! H
    have H1 := mul_le_mul_of_nonneg_left H hn.le
    have H2 := habs.trans hprod
    nlinarith
  have habs' : |s-h| *h ≤ |s^2-h^2| := by
    calc
      _ ≤ |s-h| *(s+h) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := by
        rw [show s^2-h^2 = (s-h)*(s+h) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s+h)]
  refine ⟨hbase, ?_⟩
  by_contra! H
  have H1 := mul_le_mul_of_nonneg_right H hh.le
  have H2 := habs'.trans_lt hh'
  nlinarith

lemma good_edge_within {e ε δ h s L : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hee : e ≤ ε) (hh : 0 < h)
    (hs : 0 ≤ s) (hd : δ ≤ e/100)
    (hnear : |s-h| < (e/10)*h)
    (hlo : (1-δ)*h ≤ L) (hhi : L ≤ (1+δ)*h) :
    (1-ε)*s ≤ L ∧ L ≤ (1+ε)*s := by
  have hL : |L-h| ≤ δ*h := by apply abs_le.mpr; constructor <;> linarith
  have hslo : h/2 < s := by
    have hlo := (abs_lt.mp hnear).1
    have heh := mul_le_mul_of_nonneg_right he1 hh.le
    linarith
  have hdist : |L-s| < e*s := by
    calc
      _ = |(L-h) - (s-h)| := by ring_nf
      _ ≤ |L-h| + |s-h| := abs_sub _ _
      _ < δ*h + (e/10)*h := by linarith
      _ ≤ (e/100)*h + (e/10)*h := by gcongr
      _ < e*(h/2) := by nlinarith [mul_pos he hh]
      _ < _ := mul_lt_mul_of_pos_left hslo he
  have hdist' : |L-s| ≤ ε*s :=
    hdist.le.trans (mul_le_mul_of_nonneg_right hee hs)
  obtain ⟨a,b⟩ := abs_le.mp hdist'
  constructor <;> linarith

theorem calibration_of_areaEstimate (H : AreaEstimate) : Calibration := by
  intro ε hε
  let e : ℝ := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have he1 : e ≤ 1 := min_le_right _ _
  have hee : e ≤ ε := min_le_left _ _
  let K : ℝ := calConst
  have hK : 0 < K := calConst_pos
  let q : ℝ := K*e/100
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp refSeq_limit q hq
  let M : ℕ := max N 21
  have hMp : 0 < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 21) (le_max_right N 21))
  obtain ⟨δ,b,r,hδ,hb,hr,A⟩ := H q hq
  let δ' := min δ (e/100)
  let b' := min b (e * Real.sqrt (K/2))
  let r' := min r (min 1 (K/(2*(M:ℝ))))
  have hδ'p : 0 < δ' := lt_min hδ (by positivity)
  have hb'p : 0 < b' := lt_min hb (by positivity)
  have hr'p : 0 < r' := lt_min hr (lt_min zero_lt_one (by positivity))
  refine ⟨δ', b', r', hδ'p, hb'p, hr'p, ?_⟩
  intro h F hh hhr htri hlen hbad
  have hm : ((bad δ h (edges F)).card : ℝ) ≤ (bad δ' h (edges F)).card := by
    exact_mod_cast Finset.card_le_card (bad_mono_tol (min_le_left δ (e/100)) hh.le (edges F))
  have hbad0 : ((bad δ h (edges F)).card : ℝ)*h < b :=
    (mul_le_mul_of_nonneg_right hm hh.le).trans_lt (hbad.trans_le (min_le_left _ _))
  have hnear : |(F.card : ℝ)*h^2-K| < q := A h F hh (hhr.trans_le (min_le_left _ _)) htri hlen hbad0
  have heK : K*e ≤ K := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr he1)]
  have hbase : K/2 < (F.card : ℝ)*h^2 := by
    have := (abs_lt.mp hnear).1
    dsimp [q] at this
    linarith
  have hh1 : h < 1 := hhr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhM : h < K/(2*(M:ℝ)) := hhr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hMC : (M : ℝ) < F.card := by
    by_contra! hle
    have ha : (F.card : ℝ)*h^2 ≤ (M:ℝ)*h^2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hb1 : (M:ℝ)*h^2 < (M:ℝ)*h := by nlinarith [mul_pos hh (sub_pos.mpr hh1), mul_pos hMp (mul_pos hh (sub_pos.mpr hh1))]
    have hc : (M:ℝ)*h < K/2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2*(M:ℝ))).mp hhM
      nlinarith
    linarith
  have hMC' : M < F.card := by exact_mod_cast hMC
  have hF : 20 < F.card := by
    exact lt_trans (lt_of_lt_of_le (by decide : 20 < 21) (le_max_right N 21)) hMC'
  have hNF : N ≤ F.card := (le_max_left N 21).trans hMC'.le
  let s := referenceLength 1 F.card hF
  have hs : 0 < s := by rw [show s = refSeq F.card from refSeq_eq _ _]; exact refSeq_pos _ hF
  have snear : |(F.card:ℝ)*s^2-K| < q := by
    rw [show s = refSeq F.card from refSeq_eq _ _]
    exact (Real.dist_eq _ _).symm ▸ hN _ hNF
  have hn : 0 < (F.card : ℝ) := by exact_mod_cast (lt_trans (by decide : 0 < 20) hF)
  obtain ⟨_,hclose⟩ := calibrated_sq hK he he1 hn hh hs.le hnear snear
  have hout : outlierEdges 1 ε s F ⊆ bad δ' h (edges F) := by
    intro g hg
    obtain ⟨hg,x,hx,y,hy,hxy,ho⟩ := Finset.mem_filter.mp hg
    by_contra hnot
    have hg' : ¬ (arcLength 1 x y > (1+δ')*h ∨ arcLength 1 x y < (1-δ')*h) := by
      intro hf
      exact hnot (Finset.mem_filter.mpr ⟨hg,x,hx,y,hy,hxy,hf⟩)
    push Not at hg'
    obtain ⟨hl,hu⟩ := good_edge_within he he1 hee hh hs.le (min_le_right _ _) hclose hg'.2 hg'.1
    exact ho.elim (fun ht => (not_lt_of_ge hu) ht) (fun ht => (not_lt_of_ge hl) ht)
  have hcount : ((outlierEdges 1 ε s F).card : ℝ) ≤ (bad δ' h (edges F)).card := by
    exact_mod_cast Finset.card_le_card hout
  have hroot : Real.sqrt (K/2) < Real.sqrt (F.card : ℝ)*h := by
    have ha : (Real.sqrt (F.card : ℝ)*h)^2 = (F.card:ℝ)*h^2 := by rw [mul_pow, Real.sq_sqrt hn.le]
    have hb1 := Real.sq_sqrt (by positivity : 0 ≤ K/2)
    by_contra! hcontr
    have hc := sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt (F.card : ℝ)*h) (Real.sqrt_nonneg (K/2)) |>.mpr hcontr
    rw [ha, hb1] at hc
    linarith
  have hfin : ((outlierEdges 1 ε s F).card : ℝ)*h < ε * Real.sqrt (F.card : ℝ)*h := by
    calc
      _ ≤ ((bad δ' h (edges F)).card : ℝ)*h := mul_le_mul_of_nonneg_right hcount hh.le
      _ < b' := hbad
      _ ≤ e*Real.sqrt (K/2) := min_le_right _ _
      _ < e*(Real.sqrt (F.card : ℝ)*h) := mul_lt_mul_of_pos_left hroot he
      _ ≤ ε * Real.sqrt (F.card : ℝ)*h := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hee (by positivity)
  refine ⟨hF, ?_⟩
  by_contra! H
  exact hfin.not_ge (mul_le_mul_of_nonneg_right H hh.le)

end
end KestrelSeam
end

/- FaceVol -/
section
namespace KestrelSeam
open OMA.S_mo_391508 MeasureTheory
noncomputable section

def faceCone (f : Finset Point) : Set Point :=
  convexHull ℝ (insert (0 : Point) (f : Set Point))

def faceVol (f : Finset Point) : ℝ := (volume (faceCone f)).toReal

theorem faceVol_nonneg (f : Finset Point) : 0 ≤ faceVol f :=
  ENNReal.toReal_nonneg

def TotalVolume : Prop :=
  ∀ (h : ℝ) (F : Finset (Finset Point)), 0 < h → h < 1/2 → IsSphericalTriangulation 1 F →
    (∀ e ∈ edges F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h) →
    (4*Real.pi/3)*Real.cos ((8/5)*h)^3 ≤ ∑ f ∈ F, faceVol f ∧
      (∑ f ∈ F, faceVol f) ≤ 4*Real.pi/3

def GramVolume : Prop :=
  ∀ (x y z : Point), x ∈ Metric.sphere (0 : Point) 1 → y ∈ Metric.sphere (0 : Point) 1 →
    z ∈ Metric.sphere (0 : Point) 1 →
    let a := Real.cos (arcLength 1 x y)
    let b := Real.cos (arcLength 1 y z)
    let c := Real.cos (arcLength 1 z x)
    36*(faceVol {x,y,z})^2 = 1 + 2*a*b*c - a^2 - b^2 - c^2

end
end KestrelSeam
end

/- GramBounds -/
section
noncomputable section
namespace KestrelSeam
open Real

/-- Determinant of a unit-diagonal symmetric 3 × 3 Gram matrix. -/
def gram3 (x y z : ℝ) := 1 + 2*x*y*z - x^2 - y^2 - z^2

/-- Two short sides already suffice for a uniform bound on the cone volume. -/
theorem gram_volume_le {h x y z v : ℝ} (hh : 0 < h)
    (hx : 0 ≤ x ∧ x ≤ (8/5)*h) (hy : 0 ≤ y ∧ y ≤ (8/5)*h)
    (hg : 36*v^2 = gram3 (cos x) (cos y) (cos z)) : v ≤ h^2 := by
  have hs : ∀ t : ℝ, 0 ≤ t ∧ t ≤ (8/5)*h → sin t ^ 2 ≤ ((8/5)*h)^2 :=
    fun _ ht => sin_sq_le_sq.trans (pow_le_pow_left₀ ht.1 ht.2 2)
  have hxy := mul_le_mul (hs x hx) (hs y hy) (sq_nonneg _) (sq_nonneg _)
  have H : 36*v^2 ≤ ((8/5)*h)^2 * ((8/5)*h)^2 := by
    rw [hg, gram3]
    rw [sin_sq, sin_sq] at hxy
    linarith [sq_nonneg (cos z - cos x * cos y)]
  exact le_of_sq_le_sq (by linarith [sq_nonneg (h^2)]) (pow_nonneg hh.le 2)

/-- The continuous extension of (1 - cos (h*t))/h² across h = 0. -/
private def chordTerm (h t : ℝ) : ℝ := (t * sinc (h*t/2))^2 / 2

private theorem cos_rescale (h t : ℝ) : cos (h*t) = 1 - h^2 * chordTerm h t := by
  have hs (a : ℝ) : sin a = a * sinc a := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [sinc_of_ne_zero ha, mul_div_cancel₀ _ ha]
  have hsq := sin_sq_eq_half_sub (h*t/2)
  rw [hs, show 2*(h*t/2) = h*t by ring] at hsq
  unfold chordTerm
  linarith

private def scaledGram (h a b c : ℝ) : ℝ :=
  let u := chordTerm h a
  let v := chordTerm h b
  let w := chordTerm h c
  2*(u*v + v*w + u*w) - u^2 - v^2 - w^2 - 2*h^2*u*v*w

private theorem gram_rescale (h a b c : ℝ) :
    gram3 (cos (h*a)) (cos (h*b)) (cos (h*c)) = h^4 * scaledGram h a b c := by
  rw [cos_rescale, cos_rescale, cos_rescale]
  unfold gram3 scaledGram
  ring

private def volumeRatio (s : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  √(scaledGram s.1 s.2.1 s.2.2.1 s.2.2.2) / 6

private theorem volumeRatio_continuous : Continuous volumeRatio := by
  unfold volumeRatio scaledGram chordTerm
  fun_prop

private theorem volumeRatio_base : volumeRatio (0,1,1,1) = √3 / 12 := by
  have hval : scaledGram 0 1 1 1 = 3/4 := by norm_num [scaledGram, chordTerm]
  change √(scaledGram 0 1 1 1) / 6 = _
  rw [hval, sqrt_div (by norm_num), show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
  ring

private theorem volumeRatio_eval {h x y z v : ℝ} (hh : 0 < h) (hv : 0 ≤ v)
    (hg : 36*v^2 = gram3 (cos x) (cos y) (cos z)) :
    volumeRatio (h,x/h,y/h,z/h) = v/h^2 := by
  have he := gram_rescale h (x/h) (y/h) (z/h)
  rw [mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hh.ne', ← hg] at he
  have hs : scaledGram h (x/h) (y/h) (z/h) = (6*(v/h^2))^2 := by
    field_simp
    linarith
  change √(scaledGram h (x/h) (y/h) (z/h)) / 6 = _
  rw [hs, sqrt_sq (by positivity)]
  ring

/-- Uniform convergence of the volume per h² as all side-to-mesh ratios approach 1. -/
theorem gram_volume_close (q : ℝ) (hq : 0 < q) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ h x y z v : ℝ, 0 < h → h < r →
      ((1-δ)*h ≤ x ∧ x ≤ (1+δ)*h) → ((1-δ)*h ≤ y ∧ y ≤ (1+δ)*h) →
      ((1-δ)*h ≤ z ∧ z ≤ (1+δ)*h) → 0 ≤ v →
      36*v^2 = gram3 (cos x) (cos y) (cos z) → |v/h^2 - √3/12| < q := by
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp
    (volumeRatio_continuous.continuousAt (x := (0,1,1,1))) q hq
  refine ⟨r/2, r, half_pos hr, hr, ?_⟩
  intro h x y z v hh hhr hx hy hz hv hg
  have bound (t : ℝ) (ht : (1-r/2)*h ≤ t ∧ t ≤ (1+r/2)*h) : |t/h - 1| < r := by
    have hl := (le_div_iff₀ hh).mpr ht.1
    have hu := (div_le_iff₀ hh).mpr ht.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hd : dist (h,x/h,y/h,z/h) ((0,1,1,1) : ℝ × ℝ × ℝ × ℝ) < r := by
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos hh]
    exact ⟨hhr, bound x hx, bound y hy, bound z hz⟩
  have ht := hb hd
  rwa [Real.dist_eq, volumeRatio_base, volumeRatio_eval hh hv hg] at ht

end KestrelSeam
end

/- EdgeIncidence -/
section
namespace KestrelSeam
open OMA.S_mo_391508
noncomputable section
open scoped Classical

/-!
A two-vertex edge belongs to at most two faces. Each other vertex lies
strictly on one side of the plane through the origin and the edge, and
the intersection property forces different faces onto opposite sides.
-/
namespace EdgeIncidence

def Ray (f : Finset Point) (u : Point) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ y ∈ convexHull ℝ (f : Set Point), t • y = u

lemma ray_vertex {f : Finset Point} {z : Point} (hz : z ∈ f) :
    Ray f z :=
  ⟨1, zero_lt_one, z, subset_convexHull ℝ (f : Set Point) hz, one_smul ℝ z⟩

lemma Ray.scale {f : Finset Point} {u : Point} (h : Ray f u) {r : ℝ} (hr : 0 < r) :
    Ray f (r • u) := by
  rcases h with ⟨t, ht, y, hy, rfl⟩
  exact ⟨r*t, mul_pos hr ht, y, hy, mul_smul r t y⟩

lemma Ray.addVertex {f : Finset Point} {u z : Point} (h : Ray f u) (hz : z ∈ f)
    {r : ℝ} (hr : 0 ≤ r) : Ray f (u + r • z) := by
  rcases h with ⟨t, ht, y, hy, rfl⟩
  have hcz : z ∈ convexHull ℝ (f : Set Point) := subset_convexHull ℝ (f : Set Point) hz
  exact ⟨t+r, add_pos_of_pos_of_nonneg ht hr,
    (convex_convexHull ℝ (f : Set Point)).exists_mem_add_smul_eq hy hcz ht.le hr⟩

lemma Ray.mem_span {f : Finset Point} {u : Point} (h : Ray f u) :
    u ∈ Submodule.span ℝ (f : Set Point) := by
  rcases h with ⟨t, _, y, hy, rfl⟩
  have hv : convexHull ℝ (f : Set Point) ⊆ (Submodule.span ℝ (f : Set Point) : Set Point) :=
    convexHull_min Submodule.subset_span (Submodule.convex _)
  exact (Submodule.span ℝ (f : Set Point)).smul_mem t (hv hy)

lemma intersection_span {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {f g : Finset Point} (hf : f ∈ F) (hg : g ∈ F)
    {u : Point} (hu : Ray f u) (hv : Ray g u) :
    u ∈ Submodule.span ℝ (↑(f ∩ g) : Set Point) := by
  by_cases h : u = 0
  · rw [h]
    exact Submodule.zero_mem _
  have hp := inv_pos.mpr (norm_pos_iff.mpr h)
  have hs : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Point) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hp,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hm : ‖u‖⁻¹ • u ∈ sphericalFace 1 f ∩ sphericalFace 1 g :=
    ⟨⟨hs, hu.scale hp⟩, ⟨hs, hv.scale hp⟩⟩
  rw [ht.2.2 f hf g hg] at hm
  exact ((Submodule.span ℝ (↑(f ∩ g) : Set Point)).smul_mem_iff hp.ne').mp
    (Ray.mem_span hm.2)

lemma extend {f e : Finset Point} (hf : f.card = 3) (he : e.card = 2) (h : e ⊆ f) :
    ∃ z ∉ e, f = insert z e := by
  obtain ⟨z,hz,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (show e.card < f.card by omega)
  refine ⟨z, hn, Eq.symm (Finset.eq_of_subset_of_card_le (Finset.insert_subset hz h) ?_)⟩
  rw [Finset.card_insert_of_notMem hn, he, hf]

lemma outside {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {e : Finset Point} {z : Point} (hz : z ∉ e) (hf : insert z e ∈ F) :
    z ∉ Submodule.span ℝ (e : Set Point) := by
  have hj : LinearIndepOn ℝ id (↑(insert z e) : Set Point) := (ht.1 _ hf).2.2
  rw [Finset.coe_insert] at hj
  have h := hj.notMem_span_of_insert hz
  rw [Set.image_id] at h
  exact h

lemma decompose {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {e : Finset Point} {z : Point} (hf : insert z e ∈ F) (p : Point) :
    ∃ a : ℝ, ∃ u ∈ Submodule.span ℝ (e : Set Point), p = a • z + u := by
  obtain ⟨hc, _, hi⟩ := ht.1 _ hf
  have hdim : Fintype.card (↑(insert z e) : Set Point) = Module.finrank ℝ Point := by
    exact (Fintype.card_coe (insert z e)).trans (hc.trans finrank_euclideanSpace_fin.symm)
  have ht' := hi.span_eq_top_of_card_eq_finrank' hdim
  have hr : Set.range (fun v : (↑(insert z e) : Set Point) => (v : Point)) =
      (↑(insert z e) : Set Point) := by
    ext x
    exact ⟨fun ⟨v, h⟩ => h ▸ v.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [hr, Finset.coe_insert] at ht'
  exact Submodule.mem_span_insert.mp (ht'.symm ▸ (Submodule.mem_top : p ∈ (⊤ : Submodule ℝ Point)))

lemma opposite {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {e : Finset Point} (he : e.card = 2)
    {z w : Point} (hz : z ∉ e) (hw : w ∉ e)
    (hf : insert z e ∈ F) (hg : insert w e ∈ F) (hne : insert z e ≠ insert w e)
    {a : ℝ} {u : Point} (hu : u ∈ Submodule.span ℝ (e : Set Point))
    (eq : w = a • z + u) : a < 0 := by
  have hout := outside ht hw hg
  have haz : a ≠ 0 := by
    intro ha
    apply hout
    simpa only [eq, ha, zero_smul, zero_add] using hu
  have hzw : z ≠ w := fun h => hne (by rw [h])
  have hmeet : insert z e ∩ insert w e = e := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun h => h.1.resolve_left (fun h₁ =>
      hz (h₁ ▸ (h.2.resolve_left (fun h₂ => hzw (h₁.symm.trans h₂))))),
      fun h => ⟨Or.inr h, Or.inr h⟩⟩
  by_contra! h
  have ha := lt_of_le_of_ne h haz.symm
  obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp he
  rw [Finset.coe_insert, Finset.coe_singleton] at hu
  obtain ⟨b,c,hu'⟩ := Submodule.mem_span_pair.mp hu
  let B : ℝ := |b|
  let C : ℝ := |c|
  have hb : 0 ≤ b + B := by exact neg_le_iff_add_nonneg'.mp (neg_le_abs b)
  have hc : 0 ≤ c + C := by exact neg_le_iff_add_nonneg'.mp (neg_le_abs c)
  have hzR : Ray (insert z {x,y}) (a • z + (b+B) • x + (c+C) • y) :=
    ((((ray_vertex (f := insert z {x,y}) (Finset.mem_insert_self z _)).scale ha).addVertex
      (z := x) (by simp) hb).addVertex (z := y) (by simp) hc)
  have hwR : Ray (insert w {x,y}) (w + B • x + C • y) :=
    ((ray_vertex (f := insert w {x,y}) (Finset.mem_insert_self w _)).addVertex
      (z := x) (by simp) (abs_nonneg b)).addVertex (z := y) (by simp) (abs_nonneg c)
  have H : a • z + (b+B) • x + (c+C) • y = w + B • x + C • y := by
    rw [eq, ← hu', add_smul, add_smul]
    abel
  rw [H] at hzR
  have H' := intersection_span ht hf hg hzR hwR
  rw [hmeet] at H'
  let M := Submodule.span ℝ (↑({x,y} : Finset Point) : Set Point)
  have hx : x ∈ M := Submodule.subset_span (by simp)
  have hy : y ∈ M := Submodule.subset_span (by simp)
  have H₁ : w + B • x ∈ M := by
    simpa only [add_sub_cancel_right] using M.sub_mem H' (M.smul_mem C hy)
  exact hout (by simpa only [add_sub_cancel_right] using M.sub_mem H₁ (M.smul_mem B hx))

end EdgeIncidence

open EdgeIncidence in
theorem edge_incidence_le_two {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {e : Finset Point} (he : e.card = 2) :
    (F.filter (fun f => e ⊆ f)).card ≤ 2 := by
  by_contra! h
  obtain ⟨f,g,k,hf,hg,hk,hfg,hfk,hgk⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨hf,ef⟩ := Finset.mem_filter.mp hf
  obtain ⟨hg,eg⟩ := Finset.mem_filter.mp hg
  obtain ⟨hk,ek⟩ := Finset.mem_filter.mp hk
  obtain ⟨x,hx,rfl⟩ := extend (ht.1 f hf).1 he ef
  obtain ⟨y,hy,rfl⟩ := extend (ht.1 g hg).1 he eg
  obtain ⟨z,hz,rfl⟩ := extend (ht.1 k hk).1 he ek
  obtain ⟨a,u,hu,eqy⟩ := decompose ht hf y
  obtain ⟨b,v,hv,eqz⟩ := decompose ht hf z
  have ha := opposite ht he hx hy hf hg hfg hu eqy
  have hb := opposite ht he hx hz hf hk hfk hv eqz
  let M := Submodule.span ℝ (e : Set Point)
  have eq : z = (b/a) • y + (v - (b/a) • u) := by
    rw [eqy, eqz, smul_add, ← mul_smul, div_mul_cancel₀ _ ha.ne]
    abel
  exact (div_pos_of_neg_of_neg hb ha).not_ge
    (opposite ht he hy hz hg hk hgk (M.sub_mem hv (M.smul_mem (b/a) hu)) eq).le

theorem incident_faces_le {F B : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    (hB : B ⊆ edges F) :
    (F.filter (fun f => ∃ e ∈ B, e ⊆ f)).card ≤ 2 * B.card := by
  let incident := fun e : Finset Point => F.filter (fun f => e ⊆ f)
  have hsub : F.filter (fun f => ∃ e ∈ B, e ⊆ f) ⊆ B.biUnion incident := by
    intro f hf
    obtain ⟨hf,e,he,hef⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨hf,hef⟩⟩
  rw [Nat.mul_comm]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul B _ 2 ?_)
  intro e he
  obtain ⟨f,_,hef⟩ := Finset.mem_biUnion.mp (hB he)
  exact edge_incidence_le_two ht (Finset.mem_powersetCard.mp hef).2


end
end KestrelSeam
end

/- AreaFromVolume -/
section
namespace KestrelSeam
open OMA.S_mo_391508
open scoped Classical BigOperators
noncomputable section

lemma triangle_pair_edge {F : Finset (Finset Point)} {f : Finset Point} (hf : f ∈ F)
    {x y : Point} (hx : x ∈ f) (hy : y ∈ f) (hxy : x ≠ y) :
    {x,y} ∈ edges F := by
  exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_powersetCard.mpr ⟨by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption, Finset.card_pair hxy⟩⟩

lemma arc1_nonneg (x y : Point) : 0 ≤ arcLength 1 x y := by
  simpa [arcLength] using InnerProductGeometry.angle_nonneg x y

lemma side_good {F : Finset (Finset Point)} {f : Finset Point} {h δ : ℝ}
    (hf : f ∈ F) (good : ¬ ∃ e ∈ bad δ h (edges F), e ⊆ f)
    {x y : Point} (hx : x ∈ f) (hy : y ∈ f) (hxy : x ≠ y) :
    (1-δ)*h ≤ arcLength 1 x y ∧ arcLength 1 x y ≤ (1+δ)*h := by
  have he := triangle_pair_edge hf hx hy hxy
  have hnot : ¬ (arcLength 1 x y > (1+δ)*h ∨ arcLength 1 x y < (1-δ)*h) := by
    intro H
    apply good
    refine ⟨{x,y}, Finset.mem_filter.mpr ⟨he,x,by simp,y,by simp,hxy,H⟩,by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> assumption⟩
  push Not at hnot
  exact ⟨hnot.2,hnot.1⟩

lemma face_volume_upper (Gram : GramVolume)
    {F : Finset (Finset Point)} {h : ℝ} (hp : 0 < h)
    (ht : IsSphericalTriangulation 1 F)
    (hlen : ∀ e ∈ edges F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h)
    {f : Finset Point} (hf : f ∈ F) :
    faceVol f ≤ h^2 := by
  obtain ⟨hc,hs,_⟩ := ht.1 f hf
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hc
  have hx : x ∈ Metric.sphere (0:Point) 1 := hs (by simp)
  have hy : y ∈ Metric.sphere (0:Point) 1 := hs (by simp)
  have hz : z ∈ Metric.sphere (0:Point) 1 := hs (by simp)
  have H := Gram x y z hx hy hz
  have eXY := triangle_pair_edge hf (by simp : x ∈ ({x,y,z}:Finset Point)) (by simp : y ∈ ({x,y,z}:Finset Point)) hxy
  have eYZ := triangle_pair_edge hf (by simp : y ∈ ({x,y,z}:Finset Point)) (by simp : z ∈ ({x,y,z}:Finset Point)) hyz
  exact gram_volume_le hp ⟨arc1_nonneg _ _, hlen _ eXY x (by simp) y (by simp) hxy⟩
    ⟨arc1_nonneg _ _, hlen _ eYZ y (by simp) z (by simp) hyz⟩ H

lemma face_volume_close (Gram : GramVolume)
    {F : Finset (Finset Point)} {h δ r u : ℝ}
    (hp : 0 < h) (hr : h < r) (ht : IsSphericalTriangulation 1 F)
    (G : ∀ h x y z v : ℝ, 0 < h → h < r →
      ((1-δ)*h ≤ x ∧ x ≤ (1+δ)*h) → ((1-δ)*h ≤ y ∧ y ≤ (1+δ)*h) →
      ((1-δ)*h ≤ z ∧ z ≤ (1+δ)*h) → 0 ≤ v →
      36*v^2 = gram3 (Real.cos x) (Real.cos y) (Real.cos z) →
      |v/h^2 - Real.sqrt 3/12| < u)
    {f : Finset Point} (hf : f ∈ F) (good : ¬ ∃ e ∈ bad δ h (edges F), e ⊆ f) :
    |faceVol f - (Real.sqrt 3/12)*h^2| < u*h^2 := by
  obtain ⟨hc,hs,_⟩ := ht.1 f hf
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hc
  have hx : x ∈ Metric.sphere (0:Point) 1 := hs (by simp)
  have hy : y ∈ Metric.sphere (0:Point) 1 := hs (by simp)
  have hz : z ∈ Metric.sphere (0:Point) 1 := hs (by simp)
  have H := Gram x y z hx hy hz
  have Hxy := side_good hf good (by simp : x ∈ ({x,y,z}:Finset Point)) (by simp : y ∈ ({x,y,z}:Finset Point)) hxy
  have Hyz := side_good hf good (by simp : y ∈ ({x,y,z}:Finset Point)) (by simp : z ∈ ({x,y,z}:Finset Point)) hyz
  have Hzx := side_good hf good (by simp : z ∈ ({x,y,z}:Finset Point)) (by simp : x ∈ ({x,y,z}:Finset Point)) hxz.symm
  have hG := G h _ _ _ (faceVol {x,y,z}) hp hr Hxy Hyz Hzx (faceVol_nonneg _) H
  have hp2 : 0 < h^2 := by positivity
  have heq : faceVol {x,y,z} - (Real.sqrt 3/12)*h^2 =
      (faceVol {x,y,z}/h^2 - Real.sqrt 3/12)*h^2 := by field_simp <;> ring
  rw [heq, abs_mul, abs_of_pos hp2]
  exact mul_lt_mul_of_pos_right hG hp2

theorem areaEstimate_of_volume (Total : TotalVolume) (Gram : GramVolume) :
    AreaEstimate := by
  intro q hq
  let a : ℝ := Real.sqrt 3/12
  have ha : 0 < a := by dsimp [a]; positivity
  let V : ℝ := 4*Real.pi/3
  have hV : 0 < V := by dsimp [V]; positivity
  let K : ℝ := calConst
  have hK : 0 < K := calConst_pos
  have hVK : a*K = V := by
    dsimp [a,K,V,calConst]
    field_simp
    ring
  let u : ℝ := min (a/2) (q*a/(16*K))
  let b : ℝ := q*a/(16*(1+a))
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨δ,rg,hδ,hrg,G⟩ := gram_volume_close u hu
  have hc : Continuous (fun t : ℝ => V * Real.cos ((8/5)*t)^3) := by fun_prop
  obtain ⟨rv,hrv,HV⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) (q*a/4) (by positivity)
  let r := min (1/2) (min rg rv)
  have hr : 0 < r := lt_min (by norm_num) (lt_min hrg hrv)
  refine ⟨δ,b,r,hδ,hb,hr,?_⟩
  intro h F hp hpr ht hlen hcount
  have hrg' : h < rg := hpr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrv' : h < rv := hpr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp1 : h < 1/2 := hpr.trans_le (min_le_left _ _)
  let B := F.filter (fun f => ∃ e ∈ bad δ h (edges F), e ⊆ f)
  let A := F.filter (fun f => ¬ ∃ e ∈ bad δ h (edges F), e ⊆ f)
  have hAB : (B.card : ℝ) + (A.card : ℝ) = F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=F) (fun f => ∃ e ∈ bad δ h (edges F), e ⊆ f)
  have hsumAB : (∑ f ∈ B, faceVol f) + (∑ f ∈ A, faceVol f) = ∑ f ∈ F, faceVol f :=
    Finset.sum_filter_add_sum_filter_not F _ _
  have hsB : (B.card : ℝ) ≤ 2*(bad δ h (edges F)).card := by
    exact_mod_cast incident_faces_le ht (B := bad δ h (edges F)) (Finset.filter_subset _ _)
  have hbcount : (B.card : ℝ)*h^2 < 2*b := by
    have hB1 := mul_le_mul_of_nonneg_right hsB hp.le
    have hB2 : (B.card : ℝ)*h < 2*b := by linarith
    have hB3 : (B.card : ℝ)*h^2 ≤ (B.card : ℝ)*h := by
      have hpp : h^2 ≤ h := by nlinarith
      exact mul_le_mul_of_nonneg_left hpp (by positivity)
    linarith
  obtain ⟨hVlo,hVhi⟩ := Total h F hp hp1 ht hlen
  change V * Real.cos ((8/5)*h)^3 ≤ ∑ f ∈ F, faceVol f at hVlo
  change (∑ f ∈ F, faceVol f) ≤ V at hVhi
  have hVdiff : |(∑ f ∈ F, faceVol f) - V| < q*a/4 := by
    have hvc := HV (show dist h 0 < rv by simpa [Real.dist_eq, abs_of_pos hp] using hrv')
    simp only [Real.dist_eq, mul_zero, Real.cos_zero, one_pow, mul_one] at hvc
    have hlo := (abs_lt.mp hvc).1
    exact abs_lt.mpr ⟨by linarith, by linarith [mul_pos hq ha]⟩
  have HA : ∀ f ∈ A, |faceVol f - a*h^2| < u*h^2 := by
    intro f hf
    obtain ⟨hf,hgood⟩ := Finset.mem_filter.mp hf
    exact face_volume_close Gram hp hrg' ht G hf hgood
  have HBall : ∀ f ∈ B, |faceVol f - a*h^2| ≤ (1+a)*h^2 := by
    intro f hf
    have hfF := (Finset.mem_filter.mp hf).1
    have hupper := face_volume_upper Gram hp ht hlen hfF
    have hnonneg := faceVol_nonneg f
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg h, mul_nonneg ha.le (sq_nonneg h)], by nlinarith [sq_nonneg h, mul_nonneg ha.le (sq_nonneg h)]⟩
  have hAlower : ∀ f ∈ A, (a/2)*h^2 ≤ faceVol f := by
    intro f hf
    have hlo := (abs_lt.mp (HA f hf)).1
    have hu' : u ≤ a/2 := min_le_left _ _
    have H := mul_le_mul_of_nonneg_right hu' (sq_nonneg h)
    linarith
  have hAlowerSum : (A.card : ℝ)*((a/2)*h^2) ≤ ∑ f ∈ A, faceVol f := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hAlower
  have hAvol : (∑ f ∈ A, faceVol f) ≤ V := by
    have H : 0 ≤ ∑ f ∈ B, faceVol f := Finset.sum_nonneg (fun _ _ => faceVol_nonneg _)
    linarith
  have hAcount : (A.card : ℝ)*h^2 ≤ 2*K := by
    by_contra! H
    have H' := mul_lt_mul_of_pos_left H (show 0 < a/2 by positivity)
    nlinarith [hAlowerSum.trans hAvol]
  have hAdiff : |(∑ f ∈ A, faceVol f) - (A.card:ℝ)*(a*h^2)| ≤ q*a/8 := by
    calc
      _ = |∑ f ∈ A, (faceVol f - a*h^2)| := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ A, |faceVol f - a*h^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f ∈ A, u*h^2 := Finset.sum_le_sum (fun f hf => (HA f hf).le)
      _ = u*((A.card:ℝ)*h^2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ u*(2*K) := mul_le_mul_of_nonneg_left hAcount hu.le
      _ ≤ (q*a/(16*K))*(2*K) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp; ring
  have hBdiff : |(∑ f ∈ B, faceVol f) - (B.card:ℝ)*(a*h^2)| ≤ q*a/8 := by
    calc
      _ = |∑ f ∈ B, (faceVol f - a*h^2)| := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ B, |faceVol f - a*h^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f ∈ B, (1+a)*h^2 := Finset.sum_le_sum HBall
      _ = (1+a)*((B.card:ℝ)*h^2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (1+a)*(2*b) := mul_le_mul_of_nonneg_left hbcount.le (by positivity)
      _ = _ := by dsimp [b]; field_simp; ring
  have htot : |(∑ f ∈ F, faceVol f) - a*((F.card:ℝ)*h^2)| ≤ q*a/4 := by
    rw [←hsumAB, ←hAB]
    calc
      _ = |((∑ f ∈ B, faceVol f) - (B.card:ℝ)*(a*h^2)) +
          ((∑ f ∈ A, faceVol f) - (A.card:ℝ)*(a*h^2))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hBdiff hAdiff
      _ = _ := by ring
  have habs : a*|(F.card:ℝ)*h^2-K| < q*a := by
    calc
      _ = |a*((F.card:ℝ)*h^2) - V| := by rw [←hVK, ←mul_sub, abs_mul, abs_of_pos ha]
      _ = |(a*((F.card:ℝ)*h^2) - (∑ f ∈ F, faceVol f)) +
          ((∑ f ∈ F, faceVol f) - V)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < q*a/4 + q*a/4 := by rw [abs_sub_comm (a*((F.card:ℝ)*h^2))]; linarith
      _ < _ := by nlinarith [mul_pos hq ha]
  by_contra! H
  change q ≤ |(F.card:ℝ)*h^2-K| at H
  have H' := mul_le_mul_of_nonneg_left H ha.le
  rw [mul_comm a q] at H'
  exact habs.not_ge H'

end
end KestrelSeam
end

/- FaceRadial -/
section
namespace KestrelSeam
open OMA.S_mo_391508 MeasureTheory Metric Set Module
open scoped Classical
noncomputable section

theorem faceCone_compact (f : Finset Point) : IsCompact (faceCone f) :=
  (f.finite_toSet.insert (0 : Point)).isCompact_convexHull ℝ

theorem faceCone_iff {f : Finset Point} (hf : f.Nonempty) {p : Point} :
    p ∈ faceCone f ↔ ∃ y ∈ convexHull ℝ (f : Set Point), ∃ a ∈ Icc (0:ℝ) 1, a • y = p := by
  rw [faceCone, convexHull_insert (Finset.coe_nonempty.mpr hf), convexJoin_singleton_left]
  simp only [mem_iUnion, segment_eq_image, mem_image, smul_zero, zero_add]
  constructor <;> rintro ⟨y, h, a, ha, he⟩ <;> exact ⟨y, h, a, ha, he⟩

theorem faceCone_normalize {f : Finset Point} (hf : f.Nonempty) {p : Point}
    (hp : p ∈ faceCone f) (hne : p ≠ 0) :
    ‖p‖⁻¹ • p ∈ sphericalFace 1 f := by
  obtain ⟨y,hy,a,ha,rfl⟩ := (faceCone_iff hf).mp hp
  have hpos : 0 < a := lt_of_le_of_ne ha.1 (fun e => hne (by rw [← e, zero_smul]))
  have hn := norm_pos_iff.mpr hne
  refine ⟨?_, _, mul_pos (inv_pos.mpr hn) hpos, y, hy, (smul_smul _ _ _).symm⟩
  rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne']

theorem faceCone_inter {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {f g : Finset Point} (hf : f ∈ F) (hg : g ∈ F) :
    faceCone f ∩ faceCone g ⊆
      (Submodule.span ℝ (↑(f ∩ g) : Set Point) : Set Point) := by
  let V := Submodule.span ℝ (↑(f ∩ g) : Set Point)
  intro p hp
  change p ∈ V
  by_cases hn : p = 0
  · rw [hn]; exact V.zero_mem
  have fne : f.Nonempty := Finset.card_pos.mp (by rw [(ht.1 f hf).1]; decide)
  have gne : g.Nonempty := Finset.card_pos.mp (by rw [(ht.1 g hg).1]; decide)
  have hb : ‖p‖⁻¹ • p ∈ sphericalFace 1 f ∩ sphericalFace 1 g :=
    ⟨faceCone_normalize fne hp.1 hn, faceCone_normalize gne hp.2 hn⟩
  rw [ht.2.2 f hf g hg] at hb
  obtain ⟨_,t,_,y,hy,e⟩ := hb
  apply (V.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr hn))).mp
  rw [← e]
  exact V.smul_mem _ (convexHull_min Submodule.subset_span V.convex hy)

theorem common_card_lt {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {f g : Finset Point} (hf : f ∈ F) (hg : g ∈ F) (hne : f ≠ g) :
    (f ∩ g).card < 3 := by
  by_contra! hc
  have h₁ : f ∩ g = f := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by rw [(ht.1 f hf).1]; exact hc)
  have h₂ : f ∩ g = g := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by rw [(ht.1 g hg).1]; exact hc)
  exact hne (h₁.symm.trans h₂)

theorem faceCone_aeDisjoint {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F)
    {f g : Finset Point} (hf : f ∈ F) (hg : g ∈ F) (hne : f ≠ g) :
    AEDisjoint volume (faceCone f) (faceCone g) := by
  refine measure_mono_null (faceCone_inter ht hf hg) (Measure.addHaar_submodule volume _ ?_)
  intro he
  have hdim : finrank ℝ (Submodule.span ℝ (↑(f ∩ g) : Set Point)) < 3 :=
    lt_of_le_of_lt (finrank_span_finset_le_card (R := ℝ) (f ∩ g)) (common_card_lt ht hf hg hne)
  rw [he, finrank_top] at hdim
  simp [Point] at hdim

theorem faceCone_outer {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F) :
    (⋃ f ∈ F, faceCone f) ⊆ closedBall (0 : Point) 1 := by
  apply iUnion₂_subset
  intro f hf
  refine convexHull_min (insert_subset ?_ ?_) (convex_closedBall _ _)
  · exact mem_closedBall_self zero_le_one
  · exact (ht.1 f hf).2.1.trans sphere_subset_closedBall

theorem sphere_arc_cos {x y : Point} (hx : x ∈ sphere (0 : Point) 1)
    (hy : y ∈ sphere (0 : Point) 1) :
    Real.cos (arcLength 1 x y) = inner ℝ x y := by
  rw [mem_sphere, dist_zero_right] at hx hy
  simpa [arcLength, hx, hy] using InnerProductGeometry.cos_angle_mul_norm_mul_norm x y

end
end KestrelSeam
end

/- FaceTotal -/
section
namespace KestrelSeam
open OMA.S_mo_391508 MeasureTheory Metric Set Module
open scoped Classical
noncomputable section

theorem faceHull_lower {h : ℝ} {F : Finset (Finset Point)} (hr : h < 1/2)
    (ht : IsSphericalTriangulation 1 F)
    (hs : ∀ e ∈ edges F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h)
    {f : Finset Point} (hf : f ∈ F) {p : Point} (hp : p ∈ convexHull ℝ (f : Set Point)) :
    Real.cos ((8/5)*h) ≤ ‖p‖ := by
  obtain ⟨x,hx⟩ : f.Nonempty := Finset.card_pos.mp (by rw [(ht.1 f hf).1]; decide)
  have hx1 := (ht.1 f hf).2.1 hx
  have hn : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx1
  have hxle : (f : Set Point) ⊆ {y | Real.cos ((8/5)*h) ≤ inner ℝ x y} := by
    intro y hy
    change Real.cos ((8/5)*h) ≤ inner ℝ x y
    by_cases hxy : x = y
    · subst y
      simpa [real_inner_self_eq_norm_sq, hn] using Real.cos_le_one ((8/5)*h)
    have he : ({x,y} : Finset Point) ∈ edges F := by
      refine Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
      · simp [hxy]
    have hl := hs {x,y} he x (by simp) y (by simp) hxy
    rw [arcLength, one_mul] at hl
    rw [← sphere_arc_cos hx1 ((ht.1 f hf).2.1 hy), arcLength, one_mul]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg x y)
      (by linarith [Real.one_le_pi_div_two]) hl
  have hhalf : Convex ℝ {y | Real.cos ((8/5)*h) ≤ inner ℝ x y} :=
    convex_halfSpace_ge (innerₛₗ ℝ x).isLinear _
  have hle : Real.cos ((8/5)*h) ≤ inner ℝ x p := convexHull_min hxle hhalf hp
  exact hle.trans (by simpa [hn] using real_inner_le_norm x p)

theorem faceCone_inner {h : ℝ} {F : Finset (Finset Point)} (hr : h < 1/2)
    (ht : IsSphericalTriangulation 1 F)
    (hs : ∀ e ∈ edges F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → arcLength 1 x y ≤ (8/5)*h) :
    closedBall (0 : Point) (Real.cos ((8/5)*h)) ⊆ ⋃ f ∈ F, faceCone f := by
  intro p hp
  rw [mem_closedBall, dist_zero_right] at hp
  by_cases hn : p = 0
  · obtain ⟨q,hq⟩ : (sphere (0 : Point) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    rw [← ht.2.1] at hq
    obtain ⟨f,hf,_⟩ := mem_iUnion₂.mp hq
    exact mem_iUnion₂.mpr ⟨f,hf,subset_convexHull ℝ _ (by rw [hn]; exact mem_insert _ _)⟩
  have hnorm : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hdir : ‖p‖⁻¹ • p ∈ ⋃ f ∈ F, sphericalFace 1 f := by
    rw [ht.2.1, mem_sphere, dist_zero_right]; exact hnorm
  obtain ⟨f,hf,_,t,htp,y,hy,he⟩ := mem_iUnion₂.mp hdir
  have hne : f.Nonempty := Finset.card_pos.mp (by rw [(ht.1 f hf).1]; decide)
  refine mem_iUnion₂.mpr ⟨f,hf,(faceCone_iff hne).mpr ⟨y,hy,‖p‖*t,
    ⟨mul_nonneg (norm_nonneg _) htp.le, ?_⟩, ?_⟩⟩
  · rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos htp] at hnorm
    rw [mul_comm, ← hnorm]
    exact mul_le_mul_of_nonneg_left (hp.trans (faceHull_lower hr ht hs hf hy)) htp.le
  · rw [mul_smul, he, smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

theorem faceCone_sum {F : Finset (Finset Point)} (ht : IsSphericalTriangulation 1 F) :
    volume.real (⋃ f ∈ F, faceCone f) = ∑ f ∈ F, faceVol f := by
  refine measureReal_biUnion_finset₀ (μ := volume) (f := faceCone) (s := F)
    (fun _ hf _ hg hne => faceCone_aeDisjoint ht hf hg hne) ?_ ?_
  · exact fun f _ => (faceCone_compact f).isClosed.measurableSet.nullMeasurableSet
  · exact fun f _ => (faceCone_compact f).measure_lt_top.ne

theorem totalVolume : TotalVolume := by
  intro h F hp hr ht hs
  have hc : 0 ≤ Real.cos ((8/5)*h) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.one_le_pi_div_two], by linarith [Real.one_le_pi_div_two]⟩
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  have hu : volume (⋃ f ∈ F, faceCone f) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (faceCone_outer ht))
      (isCompact_closedBall (0 : Point) 1).measure_lt_top).ne
  rw [← faceCone_sum ht, Measure.real]
  constructor
  · have hl := ENNReal.toReal_mono hu (measure_mono (faceCone_inner hr ht hs))
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hpi] at hl
    convert hl using 1
    ring
  · have hb := ENNReal.toReal_mono
      ((isCompact_closedBall (0 : Point) 1).measure_lt_top (μ := volume)).ne
      (measure_mono (faceCone_outer ht))
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal hpi] at hb
    convert hb using 1
    ring

end
end KestrelSeam
end

/- FaceChamber -/
section
namespace KestrelSeam
open MeasureTheory Set
open scoped Classical
noncomputable section

abbrev V3 := Fin 3 → ℝ
abbrev P3 := Equiv.Perm (Fin 3)

def orderedCell (σ : P3) : Set V3 :=
  {u | u ∈ Icc (0 : V3) 1 ∧ Monotone (u ∘ σ)}

theorem orderedCell_meas (σ : P3) : MeasurableSet (orderedCell σ) := by
  have he : orderedCell σ = Icc (0 : V3) 1 ∩
      ⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i ≤ j, {u : V3 | u (σ i) ≤ u (σ j)} := by
    ext u
    simp only [orderedCell, mem_ofPred_eq, mem_inter_iff, mem_iInter, Monotone, Function.comp_apply]
  rw [he]
  exact measurableSet_Icc.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))

theorem orderedCell_eq_vol (σ : P3) : volume (orderedCell σ) = volume (orderedCell 1) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm
  have hev : ∀ u : V3, e u = u ∘ σ := by
    intro u
    funext i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => ℝ) σ.symm u (σ i)
    simpa [e] using hh
  have he : orderedCell σ = e ⁻¹' orderedCell 1 := by
    ext u
    rw [mem_preimage, hev]
    change (u ∈ Icc (0 : V3) 1 ∧ Monotone (u ∘ σ)) ↔
      (u ∘ σ ∈ Icc (0 : V3) 1 ∧ Monotone (u ∘ σ))
    refine and_congr_left' ⟨fun h => ⟨fun i => h.1 (σ i), fun i => h.2 (σ i)⟩, ?_⟩
    intro h
    exact ⟨fun i => by simpa using h.1 (σ.symm i), fun i => by simpa using h.2 (σ.symm i)⟩
  rw [he]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm).measure_preimage_equiv _

theorem orderedCell_aeDisjoint {σ τ : P3} (h : σ ≠ τ) :
    AEDisjoint volume (orderedCell σ) (orderedCell τ) := by
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ τ i := by
    by_contra! hh
    exact h (Equiv.ext hh)
  let f : V3 →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (σ i) - LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (τ i)
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro he
    have hu : (fun j => if j = σ i then (1 : ℝ) else 0) ∈ LinearMap.ker f := by
      rw [he]; exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hu
    simp [f, Ne.symm hi] at hu
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hker)
  intro u hu
  have he := Tuple.unique_monotone hu.1.2 hu.2.2
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrFun he i))

theorem orderedCell_union :
    (⋃ σ ∈ (Finset.univ : Finset P3), orderedCell σ) = Icc (0 : V3) 1 := by
  ext u
  constructor
  · intro hu
    obtain ⟨σ,_,h⟩ := mem_iUnion₂.mp hu
    exact h.1
  · intro hu
    exact mem_iUnion₂.mpr ⟨Tuple.sort u, Finset.mem_univ _, hu, Tuple.monotone_sort u⟩

theorem orderedCell_volume : (volume (orderedCell 1)).toReal = 1/6 := by
  have hsum := measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) (f := orderedCell)
    (fun _ _ _ _ h => orderedCell_aeDisjoint h)
    (fun σ _ => (orderedCell_meas σ).nullMeasurableSet)
    (fun σ _ => (lt_of_le_of_lt (measure_mono
      (show orderedCell σ ⊆ Icc (0 : V3) 1 from fun _ h => h.1)) isCompact_Icc.measure_lt_top).ne)
  rw [orderedCell_union] at hsum
  simp only [Measure.real, Real.volume_Icc_pi, Pi.one_apply, Pi.zero_apply, sub_zero,
    ENNReal.ofReal_one, Finset.prod_const_one, ENNReal.toReal_one, orderedCell_eq_vol,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  norm_num [Nat.factorial] at hsum
  linarith

end
end KestrelSeam
end

/- FaceSimplex -/
section
namespace KestrelSeam
open OMA.S_mo_391508 MeasureTheory Set Matrix
open scoped Classical
noncomputable section

theorem cell_iff (u : V3) :
    u ∈ orderedCell 1 ↔ 0 ≤ u 0 ∧ u 0 ≤ u 1 ∧ u 1 ≤ u 2 ∧ u 2 ≤ 1 := by
  change (u ∈ Icc (0 : V3) 1 ∧ Monotone u) ↔ _
  constructor
  · exact fun h => ⟨h.1.1 0, h.2 (by decide : (0 : Fin 3) ≤ 1),
      h.2 (by decide : (1 : Fin 3) ≤ 2), h.1.2 2⟩
  · rintro ⟨ha,hb,hc,hd⟩
    have hm : Monotone u := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · exact hb
      · exact hc
    refine ⟨⟨fun i => ha.trans (hm (Fin.zero_le _)), fun i => le_trans (hm ?_) hd⟩,hm⟩
    exact Fin.le_last i

theorem cell_convex : Convex ℝ (orderedCell 1) := by
  intro u hu v hv a b ha hb hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (cell_iff u).mp hu
  obtain ⟨g₁,g₂,g₃,g₄⟩ := (cell_iff v).mp hv
  apply (cell_iff _).mpr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb g₁),
    add_le_add (mul_le_mul_of_nonneg_left h₂ ha) (mul_le_mul_of_nonneg_left g₂ hb),
    add_le_add (mul_le_mul_of_nonneg_left h₃ ha) (mul_le_mul_of_nonneg_left g₃ hb),
    by linarith only [hs, mul_le_mul_of_nonneg_left h₄ ha, mul_le_mul_of_nonneg_left g₄ hb]⟩

def sideCols (x y z : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![x i - y i, y i - z i, z i] j

def simplexMap (x y z : Point) : V3 →ₗ[ℝ] Point :=
  (WithLp.linearEquiv 2 ℝ V3).symm.toLinearMap.comp (Matrix.toLin' (sideCols x y z))

theorem simplexMap_apply (x y z : Point) (u : V3) :
    simplexMap x y z u = u 0 • x + (u 1-u 0) • y + (u 2-u 1) • z := by
  change WithLp.toLp 2 (Matrix.toLin' (sideCols x y z) u) = _
  rw [Matrix.toLin'_apply]
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sideCols]
  ring

theorem simplexMap_image (x y z : Point) :
    simplexMap x y z '' orderedCell 1 = faceCone {x,y,z} := by
  apply Subset.antisymm
  · rintro p ⟨u,hu,rfl⟩
    obtain ⟨ha,hb,hc,hd⟩ := (cell_iff u).mp hu
    let w : Fin 4 → ℝ := ![u 0,u 1-u 0,u 2-u 1,1-u 2]
    let v : Fin 4 → Point := ![x,y,z,0]
    have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _
      fin_cases i
      · exact ha
      · exact sub_nonneg.mpr hb
      · exact sub_nonneg.mpr hc
      · exact sub_nonneg.mpr hd
    have hs : ∑ i, w i = 1 := by simp [Fin.sum_univ_four, w]
    have hv : ∀ i ∈ Finset.univ, v i ∈ faceCone {x,y,z} := by
      intro i _
      apply subset_convexHull
      fin_cases i <;> simp [v]
    have hm : ∑ i, w i • v i ∈ faceCone {x,y,z} :=
      (convex_convexHull ℝ _).sum_mem hw hs hv
    simpa [Fin.sum_univ_four, w, v, simplexMap_apply] using hm
  · apply convexHull_min _ (cell_convex.linear_image _)
    intro p hp
    simp only [mem_insert_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [cell_iff], map_zero _⟩
    · exact ⟨![1,1,1], by simp [cell_iff], by simp [simplexMap_apply]⟩
    · exact ⟨![0,1,1], by simp [cell_iff], by simp [simplexMap_apply]⟩
    · exact ⟨![0,0,1], by simp [cell_iff], by simp [simplexMap_apply]⟩

theorem simplex_volume (x y z : Point) :
    faceVol {x,y,z} = |(sideCols x y z).det| / 6 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 V3) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have he : (MeasurableEquiv.toLp 2 V3) ⁻¹' faceCone {x,y,z} =
      Matrix.toLin' (sideCols x y z) '' orderedCell 1 := by
    rw [← simplexMap_image]
    ext u
    change (∃ v ∈ orderedCell 1, WithLp.toLp 2 ((sideCols x y z).toLin' v) =
        WithLp.toLp 2 u) ↔ _
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨v,hv,congrArg WithLp.ofLp he⟩
    · rintro ⟨v,hv,he⟩
      exact ⟨v,hv,congrArg (WithLp.toLp 2) he⟩
  rw [faceVol, ← hmp.measure_preimage_equiv _, he, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), orderedCell_volume]
  ring

end
end KestrelSeam
end

/- FaceGram -/
section
namespace KestrelSeam
open OMA.S_mo_391508 MeasureTheory Metric Set Matrix
open scoped Classical
noncomputable section

def pointCols (x y z : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![x,y,z] j i

theorem sideCols_det (x y z : Point) : (sideCols x y z).det = (pointCols x y z).det := by
  simp [Matrix.det_fin_three, sideCols, pointCols]
  ring

theorem pointCols_gram_entry (x y z : Point) (i j : Fin 3) :
    ((pointCols x y z)ᵀ * pointCols x y z) i j = inner ℝ (![x,y,z] j) (![x,y,z] i) := by
  simp [Matrix.mul_apply, pointCols, PiLp.inner_apply]

theorem points_gram (x y z : Point) (hx : x ∈ sphere (0 : Point) 1)
    (hy : y ∈ sphere (0 : Point) 1) (hz : z ∈ sphere (0 : Point) 1) :
    (pointCols x y z).det ^ 2 =
      1 + 2*(inner ℝ x y)*(inner ℝ y z)*(inner ℝ z x)
      - (inner ℝ x y)^2 - (inner ℝ y z)^2 - (inner ℝ z x)^2 := by
  have he : (pointCols x y z).det ^ 2 = ((pointCols x y z)ᵀ * pointCols x y z).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [mem_sphere, dist_zero_right] at hx hy hz
  rw [he, Matrix.det_fin_three]
  simp only [pointCols_gram_entry]
  simp [hx, hy, hz]
  rw [real_inner_comm y x, real_inner_comm z y, real_inner_comm x z]
  ring

theorem gramVolume : GramVolume := by
  intro x y z hx hy hz
  dsimp only
  rw [sphere_arc_cos hx hy, sphere_arc_cos hy hz, sphere_arc_cos hz hx, ← points_gram x y z hx hy hz,
    simplex_volume, sideCols_det, div_pow, sq_abs]
  ring

end
end KestrelSeam
end

/- SeamCalibration -/
section
namespace KestrelSeam

theorem areaEstimate : AreaEstimate := areaEstimate_of_volume totalVolume gramVolume

theorem seamCalibration : Calibration := calibration_of_areaEstimate areaEstimate

end KestrelSeam
end

/- HullDefs -/
section
namespace KestrelSeam
open OMA.S_mo_391508
noncomputable section
open scoped Classical
def Feasible (X : Finset Point) (p : Point) (u : Point → ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ u x) ∧ (∀ x ∉ X, u x = 0) ∧ ∑ x ∈ X, u x • x = p
def mass (X : Finset Point) (u : Point → ℝ) : ℝ := ∑ x ∈ X, u x
def cost (X : Finset Point) (c u : Point → ℝ) : ℝ := ∑ x ∈ X, u x * c x
def MinMass (X : Finset Point) (p : Point) (u : Point → ℝ) : Prop :=
  Feasible X p u ∧ ∀ v, Feasible X p v → mass X u ≤ mass X v
def Optimal (X : Finset Point) (c : Point → ℝ) (p : Point) (u : Point → ℝ) : Prop :=
  MinMass X p u ∧ ∀ v, MinMass X p v → cost X c u ≤ cost X c v
def supp (X : Finset Point) (u : Point → ℝ) : Finset Point := X.filter (fun x => 0 < u x)
def IndependentOptima (X : Finset Point) (c : Point → ℝ) : Prop :=
  ∀ p u, Optimal X c p u →
    LinearIndependent ℝ (fun v : (↑(supp X u) : Set Point) => (v : Point))
def ShortOptima (h : ℝ) (X : Finset Point) : Prop :=
  ∀ p u, MinMass X p u → ∀ x ∈ supp X u, ∀ y ∈ supp X u, arcLength 1 x y ≤ (8/5)*h
def HasOptima (X : Finset Point) : Prop :=
  ∀ (c : Point → ℝ) (p : Point), ∃ u, Optimal X c p u
end
end KestrelSeam
end

/- HullMetric -/
section
namespace KestrelSeam
open OMA.S_mo_391508 InnerProductGeometry
noncomputable section
open scoped Classical RealInnerProductSpace

variable {h : ℝ} {X : Finset Point}

lemma net_cos_pos (hp : 0 < h) (hr : h < Real.pi / 4) :
    0 < Real.cos (4/5*h) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private lemma net_support (hn : Net h X) (hr : h < Real.pi / 4)
    {d : Point} (hd : d ≠ 0) :
    ∃ x ∈ X, ‖d‖ * Real.cos (4/5*h) ≤ ⟪d, x⟫ := by
  let p := ‖d‖⁻¹ • d
  have hnorm : ‖p‖ = 1 := by
    change ‖‖d‖⁻¹ • d‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  obtain ⟨x,hx,hpx⟩ := hn.2.2 p (by simpa [Metric.mem_sphere] using hnorm)
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hn.1 x hx
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  simp only [arcLength,one_mul] at hpx
  have c := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg p x)
    (show (4:ℝ)/5*h ≤ Real.pi by linarith [Real.pi_pos]) hpx
  rw [cos_angle, hnorm, hx1, one_mul, div_one] at c
  unfold p at c
  rw [real_inner_smul_left, ← div_eq_inv_mul] at c
  exact ⟨x,hx, by rw [mul_comm]; exact (le_div_iff₀ hdpos).mp c⟩

theorem inner_ball_net (hn : Net h X) (hr : h < Real.pi / 4)
    {p : Point} (hp : ‖p‖ ≤ Real.cos (4/5*h)) :
    p ∈ convexHull ℝ (X : Set Point) := by
  have ne : (X : Set Point).Nonempty := by
    obtain ⟨x,hx,_⟩ := hn.2.2 (EuclideanSpace.single 0 1) (by
      simp)
    exact ⟨x,hx⟩
  have cv := convex_convexHull ℝ (X : Set Point)
  obtain ⟨v,hv,hm⟩ := exists_norm_eq_iInf_of_complete_convex ne.convexHull
    (X.finite_toSet.isCompact_convexHull ℝ).isComplete cv p
  by_contra bad
  have nz : p - v ≠ 0 := sub_ne_zero.mpr (fun e => bad (e.symm ▸ hv))
  obtain ⟨x,hx,hl⟩ := net_support hn hr nz
  have up := (norm_eq_iInf_iff_real_inner_le_zero cv hv).mp hm x
    (subset_convexHull ℝ (X : Set Point) hx)
  rw [inner_sub_right] at up
  have aux := real_inner_self_eq_norm_sq (p-v)
  rw [inner_sub_right] at aux
  have hu : ⟪p-v,p⟫ ≤ ‖p-v‖ * Real.cos (4/5*h) := by
    rw [← cos_angle_mul_norm_mul_norm]
    exact (mul_le_of_le_one_left (by positivity) (Real.cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)]


private theorem feasible_scaled (hn : Net h X) (hr : h < Real.pi / 4)
    {p : Point} {r : ℝ} (hrp : 0 < r) (hp : ‖p‖ ≤ r*Real.cos (4/5*h)) :
    ∃ u, Feasible X p u ∧ mass X u = r := by
  have hb : ‖r⁻¹ • p‖ ≤ Real.cos (4/5*h) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hrp.le, ← div_eq_inv_mul,
      div_le_iff₀ hrp, mul_comm]
    exact hp
  obtain ⟨w,hw,hs,hv⟩ := Finset.mem_convexHull'.mp (inner_ball_net hn hr hb)
  let u : Point → ℝ := fun x => if x ∈ X then r * w x else 0
  have hux (x : Point) (hx : x ∈ X) : u x = r * w x := if_pos hx
  refine ⟨u, ⟨fun x hx => ?_, fun x hx => if_neg hx, ?_⟩, ?_⟩
  · rw [hux x hx]
    exact mul_nonneg hrp.le (hw x hx)
  · calc
      _ = ∑ x ∈ X, r • (w x • x) := Finset.sum_congr rfl fun x hx => by
        rw [hux x hx,mul_smul]
      _ = p := by rw [← Finset.smul_sum, hv, smul_inv_smul₀ hrp.ne']
  · unfold mass
    rw [Finset.sum_congr rfl hux, ← Finset.mul_sum, hs, mul_one]

theorem feasible_net (hn : Net h X) (hp : 0 < h) (hr : h < Real.pi / 4)
    (p : Point) : ∃ u, Feasible X p u := by
  have hc := net_cos_pos hp hr
  let r := (‖p‖+1) / Real.cos (4/5*h)
  have pos : 0 < r := by unfold r; positivity
  have hl : ‖p‖ ≤ r * Real.cos (4/5*h) := by
    unfold r
    rw [div_mul_cancel₀ _ hc.ne']
    linarith
  obtain ⟨u,hu,_⟩ := feasible_scaled hn hr pos hl
  exact ⟨u,hu⟩

private theorem pair_min_mass {u : Point → ℝ} {p : Point} (hu : MinMass X p u)
    {x y : Point} (hx : x ∈ supp X u) (hy : y ∈ supp X u)
    {w : Point → ℝ} (hw : Feasible X (x+y) w) :
    2 ≤ mass X w := by
  obtain ⟨hx,hux⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,huy⟩ := Finset.mem_filter.mp hy
  let t := min (u x) (u y) / 2
  have ht : 0 < t := half_pos (lt_min hux huy)
  let v : Point → ℝ := fun z =>
    u z - (if z = x then t else 0) - (if z = y then t else 0) + t * w z
  have hv : Feasible X p v := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, ?_⟩
    · have tx : t + t ≤ u x := by unfold t; linarith [min_le_left (u x) (u y)]
      have ty : t + t ≤ u y := by unfold t; linarith [min_le_right (u x) (u y)]
      unfold v
      apply add_nonneg _ (mul_nonneg ht.le (hw.1 z hz))
      split_ifs with hzx hzy hzy
      · rw [hzx]; linarith
      · rw [hzx]; linarith
      · rw [hzy]; linarith
      · simpa using hu.1.1 z hz
    · have hzx : z ≠ x := by rintro rfl; contradiction
      have hzy : z ≠ y := by rintro rfl; contradiction
      simp [v,hzx,hzy,hu.1.2.1 z hz,hw.2.1 z hz]
    · simp only [v, add_smul, sub_smul, ite_smul, zero_smul, mul_smul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos hx, if_pos hy, ← Finset.smul_sum, hw.2.2, hu.1.2.2, smul_add]
      abel
  have le := hu.2 v hv
  simp only [mass,v,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    if_pos hx,if_pos hy,← Finset.mul_sum] at le
  unfold mass
  exact le_of_mul_le_mul_left (by linarith) ht

theorem shortOptima_net (hn : Net h X) (hp : 0 < h) (hr : h < Real.pi / 4) :
    ShortOptima h X := by
  intro p u hu x hx y hy
  have nx : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere] using hn.1 x (Finset.mem_filter.mp hx).1
  have ny : ‖y‖ = 1 := by
    simpa [Metric.mem_sphere] using hn.1 y (Finset.mem_filter.mp hy).1
  have hc := net_cos_pos hp hr
  by_contra! far
  simp only [arcLength, one_mul] at far
  have hcxy := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ (8:ℝ)/5*h by positivity) (angle_le_pi x y) far
  rw [show (8:ℝ)/5*h = 2*(4/5*h) by ring, Real.cos_two_mul, cos_angle,
    nx, ny, one_mul, div_one] at hcxy
  have small : ‖x+y‖ < 2 * Real.cos (4/5*h) := by
    have a := norm_add_sq_real x y
    rw [nx,ny] at a
    nlinarith [norm_nonneg (x+y)]
  obtain ⟨r,lr,ur⟩ := exists_between ((div_lt_iff₀ hc).mpr small)
  have pr := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hc.le) lr
  obtain ⟨w,hw,hm⟩ := feasible_scaled hn hr pr ((div_lt_iff₀ hc).mp lr).le
  have m := pair_min_mass hu hx hy hw
  exact ur.not_ge (hm ▸ m)


end
end KestrelSeam
end

/- HullExist -/
section
namespace KestrelSeam
open OMA.S_mo_391508
noncomputable section
open scoped Classical

private theorem continuous_mass (X : Finset Point) : Continuous (mass X) :=
  continuous_finsetSum X fun x _ => continuous_apply x

private theorem continuous_cost (X : Finset Point) (c : Point → ℝ) :
    Continuous (cost X c) :=
  continuous_finsetSum X fun x _ => (continuous_apply x).mul continuous_const

private theorem feasible_closed (X : Finset Point) (p : Point) :
    IsClosed {u | Feasible X p u} := by
  simp only [Feasible, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply x)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const
  · exact isClosed_eq (continuous_finsetSum X fun x _ =>
      (continuous_apply x).smul continuous_const) continuous_const

/-- A bound on total mass also bounds each nonnegative coordinate. -/
private theorem compact_mass_cut (X : Finset Point) (p : Point) (b : ℝ) :
    IsCompact {u | Feasible X p u ∧ mass X u ≤ b} := by
  let box : Set (Point → ℝ) := Set.univ.pi fun _ => Set.Icc 0 b
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · exact (feasible_closed X p).inter (isClosed_le (continuous_mass X) continuous_const)
  · rintro u ⟨hu, hb⟩
    refine Set.mem_univ_pi.mpr fun x => ?_
    by_cases hx : x ∈ X
    · exact ⟨hu.1 x hx, (Finset.single_le_sum hu.1 hx).trans hb⟩
    · rw [hu.2.1 x hx]
      exact ⟨le_rfl, (Finset.sum_nonneg hu.1).trans hb⟩

/-- Minimize mass first, then cost on the compact set of mass minimizers. -/
theorem hasOptima_of_feasible {X : Finset Point} (hf : ∀ p : Point, ∃ u, Feasible X p u) :
    HasOptima X := by
  intro c p
  obtain ⟨w, hw⟩ := hf p
  obtain ⟨u, hu, hmin⟩ := (compact_mass_cut X p (mass X w)).exists_isMinOn
    ⟨w, hw, le_rfl⟩ (continuous_mass X).continuousOn
  have hm : MinMass X p u := by
    refine ⟨hu.1, fun v hv => ?_⟩
    rcases le_total (mass X v) (mass X w) with hvw | hwv
    · exact hmin ⟨hv, hvw⟩
    · exact hu.2.trans hwv
  obtain ⟨v, hv, hcost⟩ := (compact_mass_cut X p (mass X u)).exists_isMinOn
    ⟨u, hm.1, le_rfl⟩ (continuous_cost X c).continuousOn
  exact ⟨v, ⟨hv.1, fun z hz => hv.2.trans (hm.2 z hz)⟩,
    fun z hz => hcost ⟨hz.1, hz.2 u hm.1⟩⟩

end
end KestrelSeam
end

/- HullGeneric -/
section
namespace KestrelSeam
open OMA.S_mo_391508 Finset Filter Topology
open scoped Classical
noncomputable section
namespace GenericTie

/-- The secondary cost of a variation is affine in the perturbation parameter. -/
lemma cost_line (X : Finset Point) (c u w : Point → ℝ) (t : ℝ) :
    cost X c (fun x => u x + t * w x) = cost X c u + t * cost X c w := by
  simp only [cost, add_mul, mul_assoc, sum_add_distrib, mul_sum]

lemma cost_swap (X : Finset Point) (c u : Point → ℝ) :
    cost X c u = cost X u c := by
  unfold cost
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Avoid finitely many proper hyperplanes. At each step we move in the
new normal direction, omitting at most one forbidden parameter per test. -/
lemma avoid (X : Finset Point) (D : Finset (Point → ℝ))
    (hd : ∀ w ∈ D, ∃ x ∈ X, w x ≠ 0) :
    ∃ c, ∀ w ∈ D, cost X c w ≠ 0 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert w D _ ih =>
    obtain ⟨c,hc⟩ := ih fun z hz => hd z (mem_insert_of_mem hz)
    obtain ⟨x,hx,hn⟩ := hd w (mem_insert_self _ _)
    have hw : 0 < cost X w w := by
      unfold cost
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨x,hx,mul_self_pos.mpr hn⟩
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert w D).image fun z => -(cost X z c) / cost X z w)
    refine ⟨fun i => c i + t * w i, ?_⟩
    intro z hz h
    rw [cost_swap, cost_line] at h
    by_cases hnz : cost X z w = 0
    · rw [hnz, mul_zero, add_zero, cost_swap] at h
      rcases mem_insert.mp hz with e|e
      · subst z; exact hw.ne' hnz
      · exact hc z e h
    · apply ht
      refine mem_image.mpr ⟨z,hz,?_⟩
      apply (div_eq_iff hnz).mpr
      linarith

def direction (S : Finset Point) (w : Point → ℝ) : Prop :=
  (∀ x ∉ S, w x = 0) ∧ (∑ x ∈ S, w x • x) = 0 ∧ ∃ x ∈ S, w x ≠ 0

lemma dep_direction {S : Finset Point}
    (h : ¬LinearIndependent ℝ (fun x : (↑S : Set Point) => (x : Point))) :
    ∃ w, direction S w := by
  have h' : ¬LinearIndepOn ℝ (fun x : Point => x) (↑S : Set Point) := h
  obtain ⟨v,hv,x,hx,hn⟩ := not_linearIndepOn_finset_iff.mp h'
  refine ⟨fun y => if y ∈ S then v y else 0, fun i hi => if_neg hi, ?_,
    x,hx,by simpa only [if_pos hx] using hn⟩
  refine (Finset.sum_congr rfl ?_).trans hv
  intro i hi
  simp only [if_pos hi]

lemma feasible_line {X : Finset Point} {p : Point} {u w : Point → ℝ}
    (hu : Feasible X p u) (hw : direction (supp X u) w) :
    ∀ᶠ t : ℝ in 𝓝 0, Feasible X p (fun i => u i + t * w i) := by
  have ds : supp X u ⊆ X := filter_subset _ _
  have wz : ∑ x ∈ X, w x • x = 0 := by
    rw [← Finset.sum_subset ds (fun x _ hx => by rw [hw.1 x hx,zero_smul])]
    exact hw.2.1
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ X, 0 ≤ u i + t * w i := by
    rw [Finset.eventually_all]
    intro i hi
    by_cases e : i ∈ supp X u
    · have pos := (mem_filter.mp e).2
      have H : Continuous (fun t : ℝ => u i + t * w i) := by fun_prop
      exact (H.continuousAt.eventually (eventually_gt_nhds
        (show (0:ℝ) < u i + 0 * w i by simpa using pos))).mono fun _ hh => hh.le
    · exact Eventually.of_forall fun t => by simpa [hw.1 i e] using hu.1 i hi
  filter_upwards [ev] with t ht
  refine ⟨ht, fun i hi => ?_, ?_⟩
  · simp only [hu.2.1 i hi, hw.1 i (mt (@ds i) hi), mul_zero, add_zero]
  · simp only [add_smul,mul_smul,sum_add_distrib,← Finset.smul_sum,hu.2.2,wz,smul_zero,add_zero]

/-- On a two-sided feasible line both objectives are stationary. -/
lemma stationary {X : Finset Point} {p : Point} {c u w : Point → ℝ}
    (hu : Optimal X c p u) (hw : direction (supp X u) w) :
    cost X c w = 0 := by
  have ev := feasible_line hu.1.1 hw
  obtain ⟨s,hs,hsp⟩ := ((ev.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0)).exists
  obtain ⟨t,ht,htn⟩ := ((ev.filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 0)).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ Set.Iio 0)).exists
  change 0 < s at hsp
  change t < 0 at htn
  have line : ∀ z : ℝ, mass X (fun i => u i + z * w i) = mass X u + z * mass X w := by
    intro z
    simp only [mass,sum_add_distrib,mul_sum]
  have stat (r : ℝ) (a : ℝ) (h : a ≤ a + s*r) (k : a ≤ a + t*r) : r = 0 := by
    rcases lt_trichotomy r 0 with e|e|e
    · linarith [mul_neg_of_pos_of_neg hsp e]
    · exact e
    · linarith [mul_neg_of_neg_of_pos htn e]
  have hm : mass X w = 0 := by
    apply stat _ (mass X u)
    · rw [← line]; exact hu.1.2 _ hs
    · rw [← line]; exact hu.1.2 _ ht
  have alt (z : ℝ) (h : Feasible X p (fun i => u i + z * w i)) :
      cost X c u ≤ cost X c u + z * cost X c w := by
    rw [← cost_line]
    apply hu.2
    refine ⟨h, fun v hv => ?_⟩
    rw [line,hm,mul_zero,add_zero]
    exact hu.1.2 v hv
  exact stat _ (cost X c u) (alt s hs) (alt t ht)

end GenericTie
open GenericTie

/-- One secondary objective works simultaneously for all right hand sides. -/
theorem exists_independentOptima (X : Finset Point) : ∃ c, IndependentOptima X c := by
  let D : Finset (Finset Point) := X.powerset.filter fun S : Finset Point =>
    ¬LinearIndependent ℝ (fun x : (↑S : Set Point) => (x : Point))
  have ex : ∀ S : Finset Point, S ∈ D → ∃ w, direction S w := by
    intro S hS
    exact dep_direction (mem_filter.mp hS).2
  choose! w hw using ex
  have hd : ∀ z ∈ D.image w, ∃ x ∈ X, z x ≠ 0 := by
    intro z hz
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,hn⟩ := (hw S hS).2.2
    exact ⟨x,mem_powerset.mp (mem_filter.mp hS).1 hx,hn⟩
  obtain ⟨c,hc⟩ := avoid X (D.image w) hd
  refine ⟨c,?_⟩
  intro p u hu
  by_contra h
  have hS : supp X u ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), h⟩
  exact hc _ (mem_image_of_mem w hS) (stationary hu (hw _ hS))

end
end KestrelSeam
end

/- LinnetUnique -/
section
/-! Lexicographic minimizers and their nonnegative subcones. -/
namespace KestrelSeam
open OMA.S_mo_391508 Finset
noncomputable section
open scoped Classical
namespace Linnet
variable {X : Finset Point} {p q : Point} {c u v : Point → ℝ}

theorem nz (hu : Feasible X p u) {x : Point} (hx : x ∉ supp X u) : u x = 0 := by
  by_cases h : x ∈ X
  · exact le_antisymm (not_lt.mp fun l => hx (mem_filter.mpr ⟨h,l⟩)) (hu.1 x h)
  · exact hu.2.1 x h

theorem feasible_on (hu : Feasible X p u) {S : Finset Point}
    (h : supp X u ⊆ S) (sub : S ⊆ X) : ∑ x ∈ S, u x • x = p := by
  rw [← hu.2.2]
  apply sum_subset sub
  intro x _ hx
  rw [nz hu (fun h' => hx (h h')),zero_smul]

private def mid (u v : Point → ℝ) := fun x => (2:ℝ)⁻¹ * (u x + v x)

private theorem mid_opt (hu : Optimal X c p u) (hv : Optimal X c p v) :
    Optimal X c p (mid u v) := by
  have fu := hu.1.1
  have fv := hv.1.1
  have fm : Feasible X p (mid u v) := by
    refine ⟨fun x hx => mul_nonneg (by norm_num) (add_nonneg (fu.1 _ hx) (fv.1 _ hx)),?_,?_⟩
    · intro x hx
      simp [mid,fu.2.1 x hx,fv.2.1 x hx]
    · simp only [mid,mul_smul,add_smul,← Finset.smul_sum,Finset.sum_add_distrib,fu.2.2,fv.2.2]
      module
  have hm : mass X (mid u v) = (2:ℝ)⁻¹ * (mass X u + mass X v) := by
    simp only [mass,mid,← mul_sum,sum_add_distrib]
  refine ⟨⟨fm,?_⟩,?_⟩
  · intro t ht
    linarith only [hm,hu.1.2 t ht,hv.1.2 t ht]
  · intro t ht
    have hc : cost X c (mid u v) = (2:ℝ)⁻¹ * (cost X c u + cost X c v) := by
      unfold cost mid
      simp only [mul_assoc,add_mul,← mul_sum,sum_add_distrib]
    linarith only [hc,hu.2 t ht,hv.2 t ht]

theorem unique (hi : IndependentOptima X c) (hu : Optimal X c p u) (hv : Optimal X c p v) :
    u = v := by
  have hm := mid_opt hu hv
  let S := supp X (mid u v)
  have sub : S ⊆ X := filter_subset _ _
  have su : supp X u ⊆ S := by
    intro i h
    obtain ⟨iX,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨iX,mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hp (hv.1.1.1 _ iX))⟩
  have sv : supp X v ⊆ S := by
    intro i h
    obtain ⟨iX,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨iX,mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (hu.1.1.1 _ iX) hp)⟩
  have eq : ∑ i : S, u i • (i:Point) = ∑ i : S, v i • (i:Point) := by
    have t := (feasible_on hu.1.1 su sub).trans (feasible_on hv.1.1 sv sub).symm
    rw [Finset.sum_subtype S (fun _ => Iff.rfl),Finset.sum_subtype S (fun _ => Iff.rfl)] at t
    exact t
  funext x
  by_cases hx : x ∈ S
  · exact Fintype.linearIndependent_iffₛ.mp (hi p _ hm)
      (fun i : S => u i) (fun i : S => v i) eq ⟨x,hx⟩
  · exact (nz hu.1.1 (fun h => hx (su h))).trans (nz hv.1.1 (fun h => hx (sv h))).symm

end Linnet
end
end KestrelSeam
end

/- LinnetRestrict -/
section
namespace KestrelSeam
open OMA.S_mo_391508 Finset
noncomputable section
open scoped Classical
namespace Linnet
variable {X : Finset Point} {p q : Point} {c u v : Point → ℝ}

private lemma shrink (hu : Feasible X p u) (hv : Feasible X q v)
    (hsub : supp X v ⊆ supp X u) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ X, t * v x ≤ u x := by
  by_cases h : (supp X v).Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image (supp X v) (fun i => u i / v i) h
    have vx := (mem_filter.mp hx).2
    have ux := (mem_filter.mp (hsub hx)).2
    refine ⟨u x / v x,div_pos ux vx,?_⟩
    intro y hy
    by_cases mem : y ∈ supp X v
    · exact (le_div_iff₀ (mem_filter.mp mem).2).mp (hmin y mem)
    · rw [nz hv mem,mul_zero]
      exact hu.1 y hy
  · refine ⟨1,one_pos,?_⟩
    intro y hy
    rw [nz hv (fun mem => h ⟨y,mem⟩),mul_zero]
    exact hu.1 y hy

/-- Replace a small multiple of any supported competitor while retaining feasibility. -/
theorem restrict (hu : Optimal X c p u) (hv : Feasible X q v)
    (hsub : supp X v ⊆ supp X u) : Optimal X c q v := by
  obtain ⟨t,ht,small⟩ := shrink hu.1.1 hv hsub
  let r := fun (w : Point → ℝ) (x : Point) => u x - t * v x + t * w x
  have fr : ∀ w, Feasible X q w → Feasible X p (r w) := by
    intro w hw
    refine ⟨fun x hx => add_nonneg (sub_nonneg.mpr (small x hx)) (mul_nonneg ht.le (hw.1 x hx)),?_,?_⟩
    · intro x hx
      simp [r,hu.1.1.2.1 x hx,hv.2.1 x hx,hw.2.1 x hx]
    · simp only [r,add_smul,sub_smul,mul_smul, sum_add_distrib,sum_sub_distrib,
        ← Finset.smul_sum,hv.2.2,hw.2.2,hu.1.1.2.2,sub_add_cancel]
  have mr (w) : mass X (r w) = mass X u - t * mass X v + t * mass X w := by
    simp only [mass,r,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have cr (w) : cost X c (r w) = cost X c u - t * cost X c v + t * cost X c w := by
    simp only [cost,r,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
  refine ⟨⟨hv,?_⟩,?_⟩
  · intro w hw
    have e := hu.1.2 _ (fr w hw)
    rw [mr] at e
    exact le_of_mul_le_mul_left (by linarith only [e] : t * mass X v ≤ t * mass X w) ht
  · intro w hw
    have m : MinMass X p (r w) := by
      refine ⟨fr w hw.1,?_⟩
      intro y hy
      rw [mr]
      have e := mul_le_mul_of_nonneg_left (hw.2 _ hv) ht.le
      linarith only [e,hu.1.2 y hy]
    have e := hu.2 _ m
    rw [cr] at e
    exact le_of_mul_le_mul_left (by linarith only [e] : t * cost X c v ≤ t * cost X c w) ht

end Linnet
end
end KestrelSeam
end

/- LinnetFace -/
section
namespace KestrelSeam
open OMA.S_mo_391508 Finset
noncomputable section
open scoped Classical
namespace Linnet
variable {X f g : Finset Point} {p q : Point} {c u v : Point → ℝ}

/-- Nonnegative linear combinations of the vertices of a finite face. -/
def cone (s : Finset Point) : Set Point := {x | ∃ w, Feasible s x w}

theorem enlarge (h : Feasible f p u) (sub : f ⊆ X) :
    Feasible X p u ∧ supp X u ⊆ f := by
  have su : supp X u ⊆ f := by
    intro x hx
    by_contra ne
    exact (ne_of_gt (mem_filter.mp hx).2) (h.2.1 x ne)
  refine ⟨⟨?_,?_,?_⟩,su⟩
  · intro x _
    by_cases mem : x ∈ f
    · exact h.1 _ mem
    · exact le_of_eq (h.2.1 _ mem).symm
  · exact fun x hx => h.2.1 x (fun mem => hx (sub mem))
  · rw [← h.2.2]
    symm
    apply sum_subset sub
    exact fun x _ hx => by rw [h.2.1 x hx,zero_smul]

theorem narrow (h : Feasible X p u) (sub : f ⊆ X) (su : supp X u ⊆ f) :
    Feasible f p u :=
  ⟨fun x hx => h.1 x (sub hx),fun _ hx => nz h (fun a => hx (su a)),feasible_on h su sub⟩

theorem sphere_cone :
    p ∈ sphericalFace 1 f ↔ p ∈ Metric.sphere (0:Point) 1 ∧ p ∈ cone f := by
  constructor
  · rintro ⟨hp,t,ht,y,hy,rfl⟩
    obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull.mp hy
    rw [centerMass_eq_of_sum_1 _ _ hs] at he
    let u := fun x => if x ∈ f then t * w x else 0
    refine ⟨hp,u,?_,?_,?_⟩
    · intro x hx
      simpa only [u,if_pos hx] using mul_nonneg ht.le (hw x hx)
    · exact fun x hx => if_neg hx
    · rw [← he,Finset.smul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [u,if_pos hx,mul_smul,id_eq]
  · rintro ⟨hp,u,hu⟩
    have ne : p ≠ 0 := by
      intro hz
      simp [hz] at hp
    have hm : 0 < ∑ x ∈ f, u x := by
      apply lt_of_le_of_ne (sum_nonneg hu.1)
      intro eq
      have z := (sum_eq_zero_iff_of_nonneg hu.1).mp eq.symm
      exact ne (hu.2.2.symm.trans (sum_eq_zero fun i hi => by rw [z _ hi,zero_smul]))
    refine ⟨hp,_,hm, f.centerMass u id, f.centerMass_mem_convexHull hu.1 hm
      (fun x hx => show x ∈ (f:Set Point) from hx),?_⟩
    unfold Finset.centerMass
    rw [smul_inv_smul₀ hm.ne']
    exact hu.2.2

theorem meeting (hi : IndependentOptima X c)
    (hu : Optimal X c p u) (hv : Optimal X c q v) :
    sphericalFace 1 (supp X u) ∩ sphericalFace 1 (supp X v) =
      sphericalFace 1 (supp X u ∩ supp X v) := by
  ext x
  simp only [Set.mem_inter_iff,sphere_cone]
  have su : supp X u ⊆ X := filter_subset _ _
  have sv : supp X v ⊆ X := filter_subset _ _
  constructor
  · rintro ⟨⟨h,w,hw⟩,_,z,hz⟩
    obtain ⟨fw,mw⟩ := enlarge hw su
    obtain ⟨fz,mz⟩ := enlarge hz sv
    have eq := unique hi (restrict hu fw mw) (restrict hv fz mz)
    subst z
    exact ⟨h,w,narrow fw (subset_trans inter_subset_left su) (subset_inter mw mz)⟩
  · rintro ⟨h,w,hw⟩
    exact ⟨⟨h,w,(enlarge hw inter_subset_left).1⟩,h,w,(enlarge hw inter_subset_right).1⟩

end Linnet
end
end KestrelSeam
end

/- LinnetCoverage -/
section
namespace KestrelSeam
open OMA.S_mo_391508 Finset
noncomputable section
open scoped Classical
namespace Linnet
variable {X f : Finset Point} {c : Point → ℝ}

/-- The nonnegative orthant is closed and the coefficient map is a
    closed embedding on an independent family. -/
theorem closed_cone (hi : LinearIndependent ℝ (fun v : (↑f : Set Point) => (v : Point))) :
    IsClosed (cone f) := by
  let L := Fintype.linearCombination ℝ (fun v : (↑f : Set Point) => (v : Point))
  let A := {w : f → ℝ | ∀ i, 0 ≤ w i}
  have ker : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w h
    funext x
    exact Fintype.linearIndependent_iff.mp hi w h x
  have cl : IsClosed A := by
    have e : A = ⋂ i : f, {w : f → ℝ | 0 ≤ w i} := by ext; simp [A]
    rw [e]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply _)
  have e : cone f = L '' A := by
    ext p
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨(fun i => u i),fun i => hu.1 i i.property,?_⟩
      have a := hu.2.2
      rw [Finset.sum_subtype f (fun i => Iff.rfl)] at a
      exact a
    · rintro ⟨w,hw,rfl⟩
      let u : Point → ℝ := fun x => if h : x ∈ f then w ⟨x,h⟩ else 0
      refine ⟨u,?_,?_,?_⟩
      · intro x hx
        simpa [u,hx] using hw ⟨x,hx⟩
      · intro x hx
        simp [u,hx]
      · rw [Finset.sum_subtype f (fun i => Iff.rfl)]
        unfold L
        rw [Fintype.linearCombination_apply]
        apply sum_congr rfl
        intro i _
        simp [u]
  rw [e]
  exact (LinearMap.isClosedEmbedding_of_injective ker).isClosedMap _ cl

theorem dense_avoid (s : Submodule ℝ Point) (proper : s ≠ ⊤) :
    Dense (s : Set Point)ᶜ := by
  obtain ⟨y,hy⟩ : ∃ y : Point, y ∉ s := by
    by_contra! h
    exact proper (eq_top_iff.mpr fun y _ => h y)
  rw [Metric.dense_iff]
  intro x ε he
  by_cases hx : x ∈ s
  · have h0 : 0 < ‖y‖+1 := by linarith [norm_nonneg y]
    let t := ε / (‖y‖+1)
    have ht : 0 < t := div_pos he h0
    refine ⟨x + t • y,?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      have e : t * (‖y‖ + 1) = ε := div_mul_cancel₀ ε h0.ne'
      linarith
    · change x + t • y ∉ s
      intro hs
      have m := s.sub_mem hs hx
      rw [add_sub_cancel_left] at m
      have k := s.smul_mem t⁻¹ m
      rw [inv_smul_smul₀ ht.ne'] at k
      exact hy k
  · exact ⟨x,Metric.mem_ball_self he,hx⟩

def small (X : Finset Point) := X.powerset.filter (fun f => f.card < 3)

theorem cover_triples (ho : HasOptima X) (hi : IndependentOptima X c)
    (F : Finset (Finset Point))
    (hf : ∀ f, f ∈ F ↔ f.card = 3 ∧ ∃ p u, Optimal X c p u ∧ f = supp X u) :
    (⋃ f ∈ F, cone f) = Set.univ := by
  let V : small X → Submodule ℝ Point := fun f => Submodule.span ℝ (f.val : Set Point)
  have avoid : Dense (⋂ f : small X, (V f : Set Point)ᶜ) := by
    apply dense_iInter_of_isOpen
    · exact fun i => (V i).closed_of_finiteDimensional.isOpen_compl
    intro i
    apply dense_avoid
    intro eq
    have h : Module.finrank ℝ (V i) ≤ i.val.card := by
      simpa using (finrank_span_le_card (R := ℝ) (i.val : Set Point))
    rw [eq] at h
    have sl : i.val.card < 3 := (mem_filter.mp i.property).2
    simp [finrank_euclideanSpace,Point] at h
    omega
  have closed : IsClosed (⋃ f ∈ F, cone f) := by
    apply F.finite_toSet.isClosed_biUnion
    intro f h
    obtain ⟨_,p,u,hu,rfl⟩ := (hf f).mp h
    exact closed_cone (hi p u hu)
  have den : Dense (⋃ f ∈ F, cone f) := by
    apply avoid.mono
    intro p hp
    obtain ⟨u,hu⟩ := ho c p
    have li := (hi p u hu).fintype_card_le_finrank
    have le : (supp X u).card ≤ 3 := by simpa [Point,finrank_euclideanSpace] using li
    have sub : supp X u ⊆ X := filter_subset _ _
    have fn := narrow hu.1.1 sub (Subset.refl _)
    have eq : (supp X u).card = 3 := by
      by_contra bad
      have hs : supp X u ∈ small X := mem_filter.mpr ⟨mem_powerset.mpr sub,by omega⟩
      apply (Set.mem_iInter.mp hp ⟨supp X u,hs⟩)
      change p ∈ Submodule.span ℝ (supp X u : Set Point)
      rw [← fn.2.2]
      exact Submodule.sum_mem _ fun x hx =>
        Submodule.smul_mem _ _ (Submodule.subset_span hx)
    exact Set.mem_iUnion₂.mpr ⟨supp X u,(hf _).mpr ⟨eq,p,u,hu,rfl⟩,u,fn⟩
  exact closed.closure_eq.symm.trans den.closure_eq

end Linnet
end
end KestrelSeam
end

/- LinnetHull -/
section
/-! Obtain spherical triangles from the supports of lexicographic minimizers.
    The geometric bound on their edges and generic independence are parameters. -/
namespace KestrelSeam
open OMA.S_mo_391508 Finset
noncomputable section
open scoped Classical
open Linnet

theorem finishHull {h : ℝ} {X : Finset Point} {c : Point → ℝ}
    (net : Net h X) (ho : HasOptima X) (hi : IndependentOptima X c) (hs : ShortOptima h X) :
    ∃ F : Finset (Finset Point), IsSphericalTriangulation 1 F ∧ edges F ⊆ shortPairs h X := by
  let F := (X.powersetCard 3).filter fun f => ∃ p u, Optimal X c p u ∧ f = supp X u
  have hf : ∀ f, f ∈ F ↔ f.card = 3 ∧ ∃ p u, Optimal X c p u ∧ f = supp X u := by
    intro f
    constructor
    · intro mem
      obtain ⟨size,e⟩ := mem_filter.mp mem
      exact ⟨(mem_powersetCard.mp size).2,e⟩
    · rintro ⟨size,p,u,hu,rfl⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,size⟩,p,u,hu,rfl⟩
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro f hF
    obtain ⟨size,p,u,hu,rfl⟩ := (hf f).mp hF
    exact ⟨size,fun _ hx => net.1 _ (mem_filter.mp hx).1,hi _ _ hu⟩
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨f,_,hxf⟩ := Set.mem_iUnion₂.mp hx
      exact (sphere_cone.mp hxf).1
    · intro x hx
      have e : x ∈ ⋃ f ∈ F, cone f := by rw [cover_triples ho hi F hf]; trivial
      obtain ⟨f,hf',hxf⟩ := Set.mem_iUnion₂.mp e
      exact Set.mem_iUnion₂.mpr ⟨f,hf',sphere_cone.mpr ⟨hx,hxf⟩⟩
  · intro f hF g hG
    obtain ⟨_,p,u,hu,rfl⟩ := (hf f).mp hF
    obtain ⟨_,q,v,hv,rfl⟩ := (hf g).mp hG
    exact meeting hi hu hv
  · intro e he
    obtain ⟨f,hF,he⟩ := mem_biUnion.mp he
    obtain ⟨_,p,u,hu,rfl⟩ := (hf f).mp hF
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_trans sub (filter_subset _ _),sz⟩,
      fun x hx y hy _ => hs p u hu.1 x (sub hx) y (sub hy)⟩

end
end KestrelSeam
end

/- HullDone -/
section
namespace KestrelSeam
open OMA.S_mo_391508

theorem hullCompletion : HullCompletion := by
  refine ⟨Real.pi / 4, by positivity, ?_⟩
  intro h X hp hr hn
  obtain ⟨c,hc⟩ := exists_independentOptima X
  exact finishHull hn (hasOptima_of_feasible (feasible_net hn hp hr)) hc
    (shortOptima_net hn hp hr)

end KestrelSeam
end

/- SeamSites -/
section
namespace KestrelSeam
open OMA.S_mo_391508
noncomputable section

def sparse (C : Finset Point) (h : ℝ) (p : Point) : Prop :=
  ∀ c ∈ C, 10*h < dist p c

def SiteSupply : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
    ∃ (h : ℝ) (C : Finset Point) (Y : Set Point),
      0 < h ∧ h < r ∧ (C.card : ℝ) * h < b ∧ Y ⊆ Metric.sphere (0 : Point) 1 ∧
      (∀ p ∈ Metric.sphere (0 : Point) 1, sparse C h p →
        ∃ x ∈ Y, dist p x ≤ (7/10)*h) ∧
      ∀ x ∈ Y, sparse C h x → ∀ y ∈ Y, x ≠ y → dist x y ≤ (8/5)*h →
        (1-δ)*h ≤ dist x y ∧ dist x y ≤ (1+δ)*h

end
end KestrelSeam
end

/- SeamLattice -/
section
namespace KestrelSeam
noncomputable section

def turn (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

def cell (h : ℝ) (z : ℂ) : Prop := ∃ m n : ℤ,
  z = (h : ℂ) * ((m : ℂ) + (n : ℂ)*turn (Real.pi/3))

def LatticeFacts : Prop :=
  (∀ h : ℝ, 0 < h → ∀ z : ℂ, ∃ w : ℂ, cell h w ∧ dist z w ≤ (3/5)*h) ∧
  (∀ h : ℝ, 0 < h → ∀ z w : ℂ, cell h z → cell h w → z ≠ w →
     dist z w = h ∨ (17/10)*h ≤ dist z w) ∧
  (∀ h : ℝ, ∀ z w : ℂ, cell h w → (cell h (z+w) ↔ cell h z)) ∧
  (∀ h : ℝ, ∀ z : ℂ, cell h (turn (Real.pi/3)*z) ↔ cell h z)
end
end KestrelSeam
end

/- SeamPlanar -/
section
namespace KestrelSeam
noncomputable section

def conformal (z : ℂ) : ℝ := 2 / (1 + ‖z‖^2)
def away (C : Finset ℂ) (h : ℝ) (z : ℂ) : Prop := ∀ c ∈ C, 4*h < dist z c

def PlanarSupply : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ δ : ℝ, 0 < δ → ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
    ∃ (h : ℝ) (C : Finset ℂ) (Y : Set ℂ),
      0 < h ∧ h < r ∧ (C.card : ℝ) * h < b ∧
      (∀ z : ℂ, ‖z‖ ≤ R → away C h z →
        ∃ x ∈ Y, conformal z * dist z x ≤ (13/20)*h) ∧
      ∀ x ∈ Y, ‖x‖ ≤ R → away C h x → ∀ y ∈ Y, x ≠ y →
        conformal x * dist x y ≤ (33/20)*h →
        (1-δ)*h ≤ conformal x * dist x y ∧ conformal x * dist x y ≤ (1+δ)*h

end
end KestrelSeam
end

/- SeamDecay -/
section
open Real Filter Topology
/-!
Length left at the unmatched leaves of the two-sided diamond construction.
The calculation uses real angles and a finite absorbing walk. All lengths
are relative to the original seam segment.
-/
noncomputable section
namespace KestrelSeam

def factor (α : ℝ) := (1 + cos (6 * α) / cos α) / 2

def residual (N : ℕ) (α : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 ∨ j = N then 0 else 1
  | k+1, j => if j = 0 ∨ j = N then 0 else
     residual N α k j / 2 +
     (residual N α k (j-1) + residual N α k (j+1))/(4*cos α)

theorem factor_bounds {α : ℝ} (ha : 0 < α) (hb : 6*α < π/2) :
    0 < cos α ∧ 0 < factor α ∧ factor α < 1 := by
  have h1 : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < cos (6*α) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 : cos (6*α) < cos α :=
    cos_lt_cos_of_nonneg_of_le_pi ha.le (by linarith) (by linarith)
  have h4 := (div_lt_one h1).mpr h3
  unfold factor
  exact ⟨h1, by positivity, by linarith⟩

theorem weight_identity (α x : ℝ) :
    sin x / 2 + (sin (x-6*α) + sin (x+6*α)) / (4*cos α) =
      factor α * sin x := by
  rw [sin_sub, sin_add]
  unfold factor
  by_cases h : cos α = 0
  · simp [h]; ring
  · field_simp
    ring

theorem total_identity (α θ : ℝ) (ha : 0 < cos α) :
    cos θ / 2 + (cos (θ-α) + cos (θ+α))/(4*cos α) = cos θ := by
  rw [cos_sub, cos_add]
  field_simp
  ring

theorem min_sine {x t : ℝ} (ht : 0 < t) (hxt : t ≤ x) (htx : x + t ≤ π) :
    sin t ≤ sin x := by
  by_cases h : x ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hxt
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

theorem bound {N : ℕ} {α : ℝ} (ha : 0 < α) (hb : 6*α < π/2)
    (hN : (N:ℝ)*(6*α) = π) (k j : ℕ) (hj : j ≤ N) :
    residual N α k j * sin (6*α) ≤ factor α ^ k * sin ((j:ℝ)*(6*α)) := by
  obtain ⟨hcos,hq,_⟩ := factor_bounds ha hb
  induction k generalizing j with
  | zero =>
    rw [residual,pow_zero,one_mul]
    split
    · rename_i h
      rcases h with rfl | rfl
      · simp
      · rw [hN,sin_pi,zero_mul]
    · rename_i h
      rw [one_mul]
      have l : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have u : (j:ℝ)+1 ≤ N := by exact_mod_cast (show j+1 ≤ N by omega)
      apply min_sine (by linarith)
      · nlinarith
      · nlinarith
  | succ k ih =>
    rw [residual]
    split
    · rename_i h
      rcases h with rfl | rfl
      · simp
      · rw [hN,sin_pi,zero_mul,mul_zero]
    · rename_i h
      have a := ih j hj
      have b := ih (j-1) (by omega)
      have c := ih (j+1) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, sub_mul, one_mul] at b
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at c
      rw [pow_succ, mul_assoc, ← weight_identity α ((j:ℝ)*(6*α))]
      rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,add_mul,mul_add,mul_div_assoc',
        mul_div_assoc', mul_add]
      exact add_le_add (div_le_div_of_nonneg_right a (by norm_num))
        (div_le_div_of_nonneg_right (add_le_add b c) (by positivity))

theorem decay {N : ℕ} {α : ℝ} (ha : 0 < α) (hb : 6*α < π/2)
    (hN : (N:ℝ)*(6*α) = π) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ j ≤ N, residual N α k j < ε := by
  obtain ⟨_,hq,hq'⟩ := factor_bounds ha hb
  have hs : 0 < sin (6*α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (mul_pos he hs) hq'
  refine ⟨k, fun j hj => (mul_lt_mul_iff_left₀ hs).mp ?_⟩
  exact (bound ha hb hN k j hj).trans_lt
    ((mul_le_of_le_one_right (pow_nonneg hq.le k) (sin_le_one _)).trans_lt hk)

theorem fine_angle (b : ℝ) (hb : 0 < b) :
    ∃ (N : ℕ) (α : ℝ), 0 < α ∧ α < b ∧ 6 * α < π/2 ∧ (N:ℝ)*(6*α) = π := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (π/(6*b)))
  have h₂ := (le_max_left _ _).trans_lt hN
  have hx := (le_max_right _ _).trans_lt hN
  have hp : 0 < (N:ℝ) := by linarith
  refine ⟨N,π/(6*N), by positivity, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<6*N)).mpr
    linarith [(div_lt_iff₀ (by positivity : (0:ℝ)<6*b)).mp hx]
  · have h3 := mul_lt_mul_of_pos_right h₂ pi_pos
    field_simp
    linarith
  · field_simp

end KestrelSeam
end

/- Tent -/
section
/-!
An explicit small Lipschitz perturbation of the identity reversing the
middle two sides of a shallow tent. The horizontal parent segment here
runs from -2 to 2 and has transverse half-width 1/2. This gives an
alternative to triangulating the two gaps in the written argument.
-/

namespace KestrelSeam.Tent
noncomputable section

def gate (x y : ℝ) : ℝ := max 0 (min (2*(1-|x|)) (2-|x|-4*|y|))
def clip (r q : ℝ) : ℝ := max (-r) (min r q)
def lateral (u w q : ℝ) : ℝ := clip (min w (max 0 u)) q
def horiz (x w q : ℝ) : ℝ := lateral (-x) w q - lateral x w q
def rise (t x y : ℝ) : ℝ := (y-t*(1-|x|))/(1+t^2)
def along (t x q : ℝ) : ℝ := 1-|x|+t*q

def disp (t : ℝ) (z : ℂ) : ℂ :=
  let x := z.re
  let y := z.im
  let q := rise t x y
  let w := gate x y
  ⟨2*t*horiz x w q, -2*t*min w (max 0 (along t x q))⟩

def bend (t : ℝ) (z : ℂ) : ℂ := z + disp t z

def point (t σ p q : ℝ) : ℂ := ⟨σ * (1-p+t*q), t*p+q⟩

def sector (p q : ℝ) : Prop := 4 * |q| ≤ p ∧ 4 * |q| ≤ 1-p

theorem clip_zero (q : ℝ) : clip 0 q = 0 := by
  unfold clip
  rw [neg_zero, max_eq_left (min_le_left _ _)]

theorem bend_fixed (t : ℝ) (z : ℂ) (h : 1 ≤ |z.re| ∨ 2 ≤ |z.re|+4*|z.im|) :
    bend t z = z := by
  have hg : gate z.re z.im = 0 := by
    unfold gate
    apply max_eq_left
    rcases h with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have lean : ∀ u q : ℝ, lateral u 0 q = 0 := by
    intro u q
    rw [lateral,min_eq_left (le_max_left _ _),clip_zero]
  apply Complex.ext <;>
    simp only [bend,disp,Complex.add_re,Complex.add_im,hg,horiz,lean,
      min_eq_left (le_max_left (0:ℝ) _)] <;> ring

theorem bounds {t p q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32) (hp : sector p q) :
    |q| ≤ 1-p+t*q ∧ p ≤ gate (1-p+t*q) (t*p+q) := by
  obtain ⟨h₁,h₂⟩ := hp
  have a := abs_nonneg q
  have hi := abs_le.mp (le_refl |q|)
  have tq : -|q|/32 ≤ t*q ∧ t*q ≤ |q|/32 := by
    have le := mul_le_mul_of_nonneg_right ht' a
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hi.1 ht, mul_le_mul_of_nonneg_left hi.2 ht]
  have k : |q| ≤ 1-p+t*q := by linarith [tq.1]
  have b : |t*p+q| ≤ 1/32+1/8 := by
    rw [abs_le]
    constructor <;> nlinarith [hi.1,hi.2, mul_nonneg ht (show 0 ≤ p by linarith)]
  refine ⟨k, ?_⟩
  unfold gate
  rw [abs_of_nonneg (a.trans k)]
  apply le_max_of_le_right
  apply le_min <;> linarith [tq.2]

theorem rise_id (t p q : ℝ) (h : 0 ≤ 1-p+t*q) :
    rise t (1-p+t*q) (t*p+q) = q := by
  unfold rise
  rw [abs_of_nonneg h]
  field_simp
  ring

theorem horiz_right {x w q : ℝ} (hx : |q| ≤ x) (hw : |q| ≤ w) :
    horiz x w q = -q := by
  have a := (abs_nonneg _).trans hx
  have h := abs_le.mp (le_min hw hx)
  unfold horiz lateral
  rw [max_eq_left (neg_nonpos.mpr a), min_eq_right ((abs_nonneg _).trans hw),
    clip_zero, max_eq_right a, clip, min_eq_right h.2, max_eq_right h.1, zero_sub]

theorem rigid {t p q σ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    (hp : sector p q) (hs : σ = 1 ∨ σ = -1) :
    bend t (point t σ p q) = point (-t) σ p q := by
  obtain ⟨a,b⟩ := bounds ht ht' hp
  have j := (abs_nonneg _).trans a
  have hw : |q| ≤ gate (1-p+t*q) (t*p+q) := by linarith [hp.1,abs_nonneg q]
  have l : 0 ≤ p := by linarith [hp.1,abs_nonneg q]
  have e : rise t (-(1-p+t*q)) (t*p+q) = q := by
    rw [rise,abs_neg]; exact rise_id t p q j
  have g : gate (-(1-p+t*q)) (t*p+q) = gate (1-p+t*q) (t*p+q) := by rw [gate,abs_neg];rfl
  have hx := horiz_right a hw
  have hx' : horiz (-(1-p+t*q)) (gate (1-p+t*q) (t*p+q)) q = q := by
    unfold horiz at *
    rw [neg_neg]
    linarith
  have hh : along t (1-p+t*q) q = p := by rw [along,abs_of_nonneg j];ring
  have hh' : along t (-(1-p+t*q)) q = p := by rw [along,abs_neg];exact hh
  rcases hs with rfl | rfl <;> apply Complex.ext <;>
    simp only [bend,point,disp,Complex.add_re,Complex.add_im,one_mul,neg_mul,
        rise_id t p q j,e,g,hx,hx',hh,hh',max_eq_right l,min_eq_right b] <;> ring
end
end KestrelSeam.Tent
end

/- TentLipschitz -/
section
namespace KestrelSeam.Tent
noncomputable section

private theorem max_diff {x y a b s : ℝ} (h : |x-a| ≤ s) (k : |y-b| ≤ s) :
    |max x y - max a b| ≤ s :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le h k)

private theorem min_diff {x y a b s : ℝ} (h : |x-a| ≤ s) (k : |y-b| ≤ s) :
    |min x y - min a b| ≤ s :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le h k)

private theorem lateral_diff {x a w b q q' s : ℝ} (h : |x-a| ≤ s)
    (k : |w-b| ≤ s) (v : |q-q'| ≤ s) :
    |lateral x w q - lateral a b q'| ≤ s := by
  have r := min_diff k (max_diff (x:=0) (a:=0) (by simpa using (abs_nonneg _).trans h) h)
  apply max_diff _ (min_diff r v)
  rw [neg_sub_neg,abs_sub_comm]
  exact r

theorem scalars {t x y a b s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : |x-a| ≤ s) (hy : |y-b| ≤ s) :
    |gate x y - gate a b| ≤ 5*s ∧ |rise t x y - rise t a b| ≤ 2*s ∧
    |along t x (rise t x y) - along t a (rise t a b)| ≤ 3*s := by
  have hp := (abs_nonneg _).trans hx
  have ha := (abs_abs_sub_abs_le _ _).trans hx
  have hb := (abs_abs_sub_abs_le _ _).trans hy
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have vy := abs_le.mp hy
  have r : |rise t x y - rise t a b| ≤ 2*s := by
    unfold rise
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 1+t^2)]
    apply (div_le_iff₀ (by positivity : 0 < 1+t^2)).mpr
    rw [abs_le]
    have e := mul_nonneg hp (sq_nonneg t)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha'.1 ht,
       mul_le_mul_of_nonneg_left ha'.2 ht]
  refine ⟨?_,r,?_⟩
  · unfold gate
    apply max_diff
    · rw [sub_self,abs_zero];linarith
    apply min_diff <;> rw [abs_le] <;> constructor <;> linarith
  · have v := abs_le.mp r
    unfold along
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left v.1 ht,
      mul_le_mul_of_nonneg_left v.2 ht]

theorem disp_norm {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℂ) :
    ‖disp t x - disp t y‖ ≤ 30*t*‖x-y‖ := by
  let s := ‖x-y‖
  have hs : 0 ≤ s := norm_nonneg _
  have hx : |x.re-y.re| ≤ s := Complex.abs_re_le_norm (x-y)
  have hy : |x.im-y.im| ≤ s := Complex.abs_im_le_norm (x-y)
  obtain ⟨a,b,c⟩ := scalars ht ht' hx hy
  have q := b.trans (show 2*s ≤ 5*s by linarith)
  have u := abs_le.mp (lateral_diff (hx.trans (show s ≤ 5*s by linarith)) a q)
  have v := abs_le.mp (lateral_diff
    (show |-x.re - -y.re| ≤ 5*s by rw [neg_sub_neg,abs_sub_comm];linarith) a q)
  have r := abs_le.mp (min_diff a (max_diff
    (show |(0:ℝ)-0| ≤ 5*s by rw [sub_self,abs_zero];linarith)
    (c.trans (show 3*s ≤ 5*s by linarith))))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [disp,Complex.sub_re,Complex.sub_im,horiz]
  apply le_trans (b:=20*t*s+10*t*s)
  · apply add_le_add
    · rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left u.1 ht,
        mul_le_mul_of_nonneg_left u.2 ht, mul_le_mul_of_nonneg_left v.1 ht,
        mul_le_mul_of_nonneg_left v.2 ht]
    · rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left r.1 ht, mul_le_mul_of_nonneg_left r.2 ht]
  · change _ ≤ 30*t*s
    exact le_of_eq (by ring)

theorem bilip {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℂ) :
    (1-30*t)*dist x y ≤ dist (bend t x) (bend t y) ∧
    dist (bend t x) (bend t y) ≤ (1+30*t)*dist x y := by
  have a := disp_norm ht ht' x y
  simp only [dist_eq_norm,bend]
  rw [show x + disp t x - (y + disp t y) = x - y + (disp t x - disp t y) by abel]
  have a' := norm_sub_le (x-y+(disp t x-disp t y)) (disp t x-disp t y)
  rw [add_sub_cancel_right] at a'
  constructor
  · linarith
  · linarith [norm_add_le (x-y) (disp t x-disp t y)]

theorem bijective {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/30) :
    Function.Bijective (bend t) := by
  have e : t ≤ 1 := by linarith
  constructor
  · intro x y h
    have a := (bilip ht e x y).1
    rw [h, dist_self] at a
    by_contra n
    exact (mul_pos (show 0 < 1-30*t by linarith) (dist_pos.mpr n)).not_ge a
  · intro y
    let g := fun x : ℂ => y - disp t x
    let k : NNReal := ⟨30*t, by positivity⟩
    have cg : ContractingWith k g := by
      constructor
      · change 30*t < (1:ℝ)
        linarith
      · apply LipschitzWith.of_dist_le_mul
        intro a b
        dsimp only [g]
        rw [dist_sub_left,dist_eq_norm,dist_eq_norm]
        exact disp_norm ht e a b
    let x := ContractingWith.fixedPoint g cg
    have hx : y - disp t x = x := cg.fixedPoint_isFixedPt
    exact ⟨x,(sub_eq_iff_eq_add.mp hx).symm⟩
end
end KestrelSeam.Tent
end

/- SeamGlue -/
section
namespace KestrelSeam
noncomputable section
open Set

def Sized (K : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ x y, dist (f x) (f y) ≤ K * dist x y

def Control (K : ℝ) (f : ℂ ≃ₜ ℂ) : Prop :=
  Sized K f ∧ Sized K f.symm

def FixedOff (U : Set ℂ) (f : ℂ ≃ₜ ℂ) : Prop :=
  ∀ z ∉ U, f z = z

theorem Sized.cont {K : ℝ} {f : ℂ → ℂ} (h : Sized K f) : Continuous f := by
  have t : LipschitzWith (⟨max 0 K,le_max_left _ _⟩ : NNReal) f := by
    apply LipschitzWith.of_dist_le_mul
    exact fun x y => (h x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  exact t.continuous

theorem Control.grow {K K' : ℝ} {f : ℂ ≃ₜ ℂ} (h : Control K f) (e : K ≤ K') :
    Control K' f :=
  ⟨fun x y => (h.1 x y).trans (mul_le_mul_of_nonneg_right e dist_nonneg),
   fun x y => (h.2 x y).trans (mul_le_mul_of_nonneg_right e dist_nonneg)⟩

theorem Control.reverse {K : ℝ} {f : ℂ ≃ₜ ℂ} (h : Control K f) : Control K f.symm :=
  ⟨h.2,h.1⟩

theorem Control.back {K : ℝ} {f : ℂ ≃ₜ ℂ} (h : Control K f) (x y : ℂ) :
    dist x y ≤ K * dist (f x) (f y) := by
  simpa using h.2 (f x) (f y)

theorem FixedOff.reverse {U : Set ℂ} {f : ℂ ≃ₜ ℂ} (h : FixedOff U f) :
    FixedOff U f.symm := by
  intro z hz
  exact f.symm_apply_eq.mpr (h z hz).symm

theorem FixedOff.inside {U : Set ℂ} {f : ℂ ≃ₜ ℂ} (h : FixedOff U f) {z : ℂ} (hz : z ∈ U) :
    f z ∈ U := by
  by_contra a
  exact a ((f.injective (h (f z) a)).symm ▸ hz)

theorem FixedOff.mono {U V : Set ℂ} {f : ℂ ≃ₜ ℂ} (h : FixedOff U f) (hs : U ⊆ V) :
    FixedOff V f := fun z h' => h z (fun t => h' (hs t))

theorem FixedOff.compose {U : Set ℂ} {f g : ℂ ≃ₜ ℂ} (h : FixedOff U f) (k : FixedOff U g) :
    FixedOff U (f.trans g) := by
  intro z hz
  simp only [Homeomorph.trans_apply,h z hz,k z hz]

theorem exit_segment {U : Set ℂ} (ho : IsOpen U) {x y : ℂ} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ z ∈ closure U, z ∉ U ∧ dist x z + dist z y = dist x y := by
  by_contra! ne
  have sub : segment ℝ x y ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ U
    · exact Or.inl h
    exact Or.inr (fun hc => (ne z hc h) (dist_add_dist_of_mem_segment hz))
  have yn : y ∈ (closure U)ᶜ := (sub (right_mem_segment ℝ x y)).resolve_left hy
  obtain ⟨z,_,a,b⟩ := (convex_segment (𝕜:=ℝ) x y).isPreconnected U (closure U)ᶜ ho
    isClosed_closure.isOpen_compl sub ⟨x,left_mem_segment ℝ x y,hx⟩ ⟨y,right_mem_segment ℝ x y,yn⟩
  exact b (subset_closure a)

theorem sized_glue {U : Set ℂ} {K : ℝ} {f : ℂ ≃ₜ ℂ} (ho : IsOpen U)
    (hin : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist x y)
    (hout : ∀ x ∉ U, ∀ y ∉ U, dist (f x) (f y) ≤ K * dist x y) :
    Sized K f := by
  have cross : ∀ x ∈ U, ∀ y ∉ U, dist (f x) (f y) ≤ K * dist x y := by
    intro x hx y hy
    obtain ⟨z,hc,hz,he⟩ := exit_segment ho hx hy
    have cc : IsClosed {w | dist (f x) (f w) ≤ K * dist x w} :=
      isClosed_le (continuous_const.dist f.continuous)
        (continuous_const.mul (continuous_const.dist continuous_id))
    have l : dist (f x) (f z) ≤ K * dist x z := closure_minimal (hin x hx) cc hc
    exact (dist_triangle _ (f z) _).trans ((add_le_add l (hout z hz y hy)).trans
      (le_of_eq (by rw [← mul_add,he])))
  intro x y
  by_cases a : x ∈ U <;> by_cases b : y ∈ U
  · exact hin x a y b
  · exact cross x a y b
  · rw [dist_comm,dist_comm x]
    exact cross y b x a
  · exact hout x a y b

theorem surgery {U : Set ℂ} {K : ℝ} {f v : ℂ ≃ₜ ℂ} (ho : IsOpen U)
    (hf : Control K f) (hv : FixedOff U v)
    (hh : ∀ x ∈ U, ∀ y ∈ U,
      dist (f (v x)) (f (v y)) ≤ K * dist x y ∧ dist x y ≤ K * dist (f (v x)) (f (v y))) :
    Control K (v.trans f) := by
  constructor
  · apply sized_glue ho
    · exact fun x hx y hy => (hh x hx y hy).1
    · intro x hx y hy
      simpa only [Homeomorph.trans_apply,hv x hx,hv y hy] using hf.1 x y
  · apply sized_glue (f.isOpenMap U ho)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      simpa using (hh (v.symm x) (hv.reverse.inside hx) (v.symm y) (hv.reverse.inside hy)).2
    · intro x hx y hy
      have a : f.symm x ∉ U := fun h => hx ⟨f.symm x,h,f.apply_symm_apply x⟩
      have b : f.symm y ∉ U := fun h => hy ⟨f.symm y,h,f.apply_symm_apply y⟩
      change dist (v.symm (f.symm x)) (v.symm (f.symm y)) ≤ _
      rw [hv.reverse _ a,hv.reverse _ b]
      exact hf.2 x y

theorem perturb {d : ℝ} {p : ℂ → ℂ} (hd : 0 ≤ d) (he : d ≤ 1/2) (hp : Sized d p) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z, F z = z + p z) ∧ Control (1+2*d) F := by
  let f := fun z => z + p z
  have h1 : Sized (1+2*d) f := by
    intro x y
    have u := dist_add_add_le x (p x) y (p y)
    dsimp only [f]
    nlinarith [hp x y,dist_nonneg (x:=x) (y:=y)]
  have h2 : ∀ x y, dist x y ≤ (1+2*d) * dist (f x) (f y) := by
    intro x y
    have u := dist_sub_sub_le (f x) (p x) (f y) (p y)
    have m : dist x y ≤ dist (f x) (f y) + dist (p x) (p y) := by
      simpa only [show f x - p x = x by simp [f], show f y - p y = y by simp [f]] using u
    have w : dist x y ≤ 2 * dist (f x) (f y) := by
      nlinarith [hp x y,mul_le_mul_of_nonneg_right he (dist_nonneg (x:=x) (y:=y))]
    nlinarith [mul_le_mul_of_nonneg_left w hd,hp x y]
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      have w := h2 x y
      rw [eq,dist_self,mul_zero] at w
      exact dist_le_zero.mp w
    · intro y
      let g := fun x => y - p x
      have cg : ContractingWith (⟨d,hd⟩ : NNReal) g := by
        refine ⟨show d < (1:ℝ) by linarith, LipschitzWith.of_dist_le_mul ?_⟩
        intro x z
        dsimp only [g]
        rw [dist_sub_left]
        exact hp x z
      exact ⟨_,(sub_eq_iff_eq_add.mp cg.fixedPoint_isFixedPt).symm⟩
  let e := Equiv.ofBijective f bij
  have h3 : Sized (1+2*d) e.symm := by
    intro x y
    have w := h2 (e.symm x) (e.symm y)
    change _ ≤ _ * dist (e (e.symm x)) (e (e.symm y)) at w
    simpa using w
  exact ⟨⟨e,h1.cont,h3.cont⟩,fun _=>rfl,h1,h3⟩

end
end KestrelSeam
end

/- SeamJoin -/
section
namespace KestrelSeam
noncomputable section
open Set
variable {ι : Type}

def LocBound (U : Set ℂ) (K : ℝ) (f : ℂ → ℂ) : Prop :=
    ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist x y ∧ dist x y ≤ K * dist (f x) (f y)

theorem install (s : Finset ι) (U : ι → Set ℂ) (v : ι → ℂ ≃ₜ ℂ)
    (f : ℂ ≃ₜ ℂ) (reg : ∀ i ∈ s, FixedOff (U i) (v i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ U i, x ∉ U j) :
    ∃ g : ℂ ≃ₜ ℂ,
      (∀ x, (∀ i ∈ s, x ∉ U i) → g x = f x) ∧
      (∀ i ∈ s, ∀ x ∈ U i, g x = f (v i x)) ∧
      (∀ (K : ℝ), Control K f → (∀ i ∈ s, IsOpen (U i)) →
        (∀ i ∈ s, LocBound (U i) K (fun z => f (v i z))) → Control K g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨f,fun _ _ => rfl,fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h _ _ => h⟩
  | @insert i s ni ih =>
    have ins := Finset.mem_insert_self i s
    have sub : s ⊆ insert i s := Finset.subset_insert i s
    have e : ∀ x ∈ U i, ∀ j ∈ s, x ∉ U j := by
      intro x hx j hj
      exact dis i ins j (sub hj) (fun h => ni (h.symm ▸ hj)) x hx
    obtain ⟨g,hout,hin,hc⟩ := ih (fun j hj => reg j (sub hj))
      (fun j hj k hk => dis j (sub hj) k (sub hk))
    refine ⟨(v i).trans g,?_,?_,?_⟩
    · intro x hx
      rw [Homeomorph.trans_apply,reg i ins x (hx i ins),hout x (fun j hj => hx j (sub hj))]
    · intro j hj x hx
      rw [Homeomorph.trans_apply]
      by_cases h : j=i
      · subst j
        exact hout _ (e _ ((reg i ins).inside hx))
      · rw [reg i ins _ (dis j hj i ins h x hx)]
        exact hin j ((Finset.mem_insert.mp hj).resolve_left h) x hx
    · intro K hK ho he
      refine surgery (ho i ins) (hc K hK (fun j hj => ho j (sub hj))
        (fun j hj => he j (sub hj))) (reg i ins) ?_
      intro x hx y hy
      rw [hout _ (e _ ((reg i ins).inside hx)), hout _ (e _ ((reg i ins).inside hy))]
      exact he i ins x hx y hy

theorem id_control (K : ℝ) (hk : 1 ≤ K) : Control K (Homeomorph.refl ℂ) := by
  have h : Sized K (fun x => x) :=
    fun x y => le_mul_of_one_le_left dist_nonneg hk
  exact ⟨h,h⟩

def sim (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft b)

theorem sim_apply {a b : ℂ} {ha : a ≠ 0} (z : ℂ) : sim a b ha z = b+a*z := rfl

theorem sim_dist {a b : ℂ} {ha : a ≠ 0} (z w : ℂ) :
    dist (sim a b ha z) (sim a b ha w) = ‖a‖ * dist z w := by
  rw [sim_apply,sim_apply,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,dist_eq_norm]

def move (T V : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := (T.symm.trans V).trans T

theorem move_apply (T V : ℂ ≃ₜ ℂ) (z : ℂ) : move T V (T z) = T (V z) := by
  simp [move]

theorem move_fixed (T V : ℂ ≃ₜ ℂ) {U : Set ℂ} (h : FixedOff U V) :
    FixedOff (T '' U) (move T V) := by
  intro x hx
  obtain ⟨y,rfl⟩ := T.surjective x
  rw [move_apply,h y (fun hy => hx ⟨y,hy,rfl⟩)]

theorem move_control {a b : ℂ} {ha : a ≠ 0} {V : ℂ ≃ₜ ℂ} {K : ℝ} (h : Control K V) :
    Control K (move (sim a b ha) V) := by
  have l : ∀ v : ℂ ≃ₜ ℂ, Sized K v → Sized K (move (sim a b ha) v) := by
    intro v hv x y
    obtain ⟨z,rfl⟩ := (sim a b ha).surjective x
    obtain ⟨w,rfl⟩ := (sim a b ha).surjective y
    rw [move_apply,move_apply,sim_dist,sim_dist,mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hv z w) (norm_nonneg _)
  exact ⟨l V h.1,l V.symm h.2⟩
end
end KestrelSeam
end

/- Diamond -/
section
namespace KestrelSeam
open Set
noncomputable section

def D : Set ℂ := {z | |z.re| + 4*|z.im| < 2}
def spine : Set ℂ := {z | z.im = 0 ∧ |z.re| ≤ 2}

theorem openD : IsOpen D :=
  isOpen_lt (Complex.continuous_re.abs.add (continuous_const.mul Complex.continuous_im.abs))
    continuous_const

inductive Arm
  | west | up | down | east
  deriving DecidableEq

open Arm

def arms : Finset Arm := {west, up, down, east}

theorem all_arms (i : Arm) : i ∈ arms := by cases i <;> decide

def slope (t : ℝ) : Arm → ℂ
  | west | east => ⟨1/4,0⟩
  | up => ⟨1/4,t/4⟩
  | down => ⟨1/4,-t/4⟩

def center (t : ℝ) : Arm → ℂ
  | west => ⟨-3/2,0⟩
  | east => ⟨3/2,0⟩
  | up => ⟨-1/2,t/2⟩
  | down => ⟨1/2,t/2⟩

theorem slope_ne (t : ℝ) (i : Arm) : slope t i ≠ 0 := by
  intro h
  have a := congrArg Complex.re h
  cases i <;> norm_num [slope] at a

def ch (t : ℝ) (i : Arm) := sim (slope t i) (center t i) (slope_ne t i)
def child (t : ℝ) (i : Arm) := ch t i '' D

theorem child_open (t : ℝ) (i : Arm) : IsOpen (child t i) :=
  (ch t i).isOpenMap _ openD

theorem ch_apply (t : ℝ) (i : Arm) (z : ℂ) :
    ch t i z = center t i + slope t i * z := rfl

theorem up_apply (t : ℝ) (z : ℂ) :
    ch t up z = Tent.point t (-1) ((2+z.re)/4) (z.im/4) := by
  apply Complex.ext <;> simp [ch_apply,Tent.point,slope,center] <;> ring

theorem down_apply (t : ℝ) (z : ℂ) :
    ch t down z = Tent.point t 1 ((2-z.re)/4) (z.im/4) := by
  apply Complex.ext <;> simp [ch_apply,Tent.point,slope,center] <;> ring

def band : Arm → Set ℝ
  | west => Set.Ioo (-2) (-1)
  | up => Set.Ioo (-1) 0
  | down => Set.Ioo 0 1
  | east => Set.Ioo 1 2

theorem inside_bounds {t p q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    (h₁ : 4*|q| < p) (h₂ : 4*|q| < 1-p) :
    0 < 1-p+t*q ∧ 1-p+t*q < 1 ∧ 1-p+t*q + 4*|t*p+q| < 2 := by
  have a := abs_nonneg q
  have hi := abs_le.mp (le_refl |q|)
  have tq : -|q|/32 ≤ t*q ∧ t*q ≤ |q|/32 := by
    have le := mul_le_mul_of_nonneg_right ht' a
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hi.1 ht, mul_le_mul_of_nonneg_left hi.2 ht]
  have b : |t*p+q| ≤ 1/32+1/8 := by
    rw [abs_le]
    constructor <;> nlinarith [hi.1,hi.2, mul_nonneg ht (show 0 ≤ p by linarith)]
  exact ⟨by linarith [tq.1],by linarith [tq.2],by linarith [tq.2]⟩

theorem sectors {z : ℂ} (hz : z ∈ D) :
    (4*|z.im/4| < (2+z.re)/4 ∧ 4*|z.im/4| < 1-(2+z.re)/4) ∧
    (4*|z.im/4| < (2-z.re)/4 ∧ 4*|z.im/4| < 1-(2-z.re)/4) := by
  change |z.re| + 4*|z.im| < 2 at hz
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  constructor <;> constructor <;> linarith [le_abs_self z.re,neg_le_abs z.re]

theorem inner {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    (i : Arm) {z : ℂ} (hz : z ∈ D) :
    (ch t i z).re ∈ band i ∧ ch t i z ∈ D := by
  have ez : |z.re| + 4*|z.im| < 2 := hz
  have ll := neg_le_abs z.re
  have rr := le_abs_self z.re
  have n := abs_nonneg z.im
  cases i with
  | up =>
    obtain ⟨a,b,c⟩ := inside_bounds ht ht' (sectors hz).1.1 (sectors hz).1.2
    simp only [up_apply,Tent.point,band,Set.mem_Ioo,D,Set.mem_ofPred_eq,
      neg_one_mul,abs_neg,abs_of_pos a]
    exact ⟨⟨by linarith,by linarith⟩,c⟩
  | down =>
    obtain ⟨a,b,c⟩ := inside_bounds ht ht' (sectors hz).2.1 (sectors hz).2.2
    simp only [down_apply,Tent.point,band,Set.mem_Ioo,D,Set.mem_ofPred_eq,
      one_mul,abs_of_pos a]
    exact ⟨⟨a,b⟩,c⟩
  | west =>
    simp only [ch_apply,slope,center,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,zero_mul,sub_zero,zero_add,add_zero,D,Set.mem_ofPred_eq,band,Set.mem_Ioo,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    rw [abs_of_neg (show (-3:ℝ)/2+1/4*z.re < 0 by linarith)]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  | east =>
    simp only [ch_apply,slope,center,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,zero_mul,sub_zero,zero_add,add_zero,D,Set.mem_ofPred_eq,band,Set.mem_Ioo,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    rw [abs_of_pos (show (3:ℝ)/2+1/4*z.re > 0 by linarith)]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem child_disjoint {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    {i j : Arm} (h : i ≠ j) {x : ℂ} (hx : x ∈ child t i) : x ∉ child t j := by
  obtain ⟨y,hy,rfl⟩ := hx
  rintro ⟨z,hz,e⟩
  have a := (inner ht ht' i hy).1
  have b := (inner ht ht' j hz).1
  rw [e] at b
  generalize (ch t i y).re = r at a b
  cases i <;> cases j <;> simp [band] at a b h <;> linarith

theorem child_sub {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32) (i : Arm) :
    child t i ⊆ D := by
  rintro _ ⟨z,hz,rfl⟩
  exact (inner ht ht' i hz).2

end
end KestrelSeam
end

/- SeamCost -/
section
namespace KestrelSeam
noncomputable section

inductive Cost : Set ℂ → ℝ → Prop where
  | empty : Cost ∅ 0
  | axis : Cost spine 4
  | interval (a b : ℝ) (hab : a ≤ b) :
      Cost {z : ℂ | z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b} (b-a)
  | raise {A B : Set ℂ} {a b : ℝ} (ha : Cost A a) (hs : B ⊆ A) (he : a ≤ b) : Cost B b
  | both {A B : Set ℂ} {a b : ℝ} (ha : Cost A a) (hb : Cost B b) : Cost (A ∪ B) (a+b)
  | move {A : Set ℂ} {a : ℝ} (ha : Cost A a) (u v : ℂ) (hu : u ≠ 0) :
      Cost (sim u v hu '' A) (‖u‖*a)

def CoverCost : Prop :=
  ∀ A : Set ℂ, ∀ a : ℝ, Cost A a →
    ∃ J : ℝ, 0 ≤ J ∧ ∀ h : ℝ, 0 < h →
     ∃ C : Finset ℂ, (C.card : ℝ)*h ≤ a+J*h ∧ ∀ z ∈ A, ∃ c ∈ C, dist z c ≤ h

end
end KestrelSeam
end

/- SeamLocal -/
section
namespace KestrelSeam
noncomputable section

def LocalSupply : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ K : ℝ, 1 < K → ∀ b : ℝ, 0 < b →
    ∃ (E : Set ℂ) (ρ η : ℝ), Cost E b ∧ 0 < ρ ∧ 0 < η ∧
      ∀ h : ℝ, 0 < h → h < η → ∃ Y : Set ℂ,
       ∀ z : ℂ, ‖z‖ ≤ R → ∀ r : ℝ, 0 < r → r < ρ →
        (∀ w ∈ E, r ≤ dist w z) →
         ∃ F : ℂ ≃ₜ ℂ,
           (∀ x y : ℂ, dist (F x) (F y) ≤ K * conformal z * dist x y ∧
                         conformal z * dist x y ≤ K * dist (F x) (F y)) ∧
           ∀ w : ℂ, dist w z < r → (w ∈ Y ↔ cell h (F w))

end
end KestrelSeam
end

/- PlanarLocal -/
section
namespace KestrelSeam
open scoped Classical
noncomputable section

private theorem neighborhoods (M : ℝ) :
    ∃ N : ℝ, 0 < N ∧ ∀ (D : Finset ℂ) (h : ℝ), 0 < h →
      ∃ C : Finset ℂ, (C.card : ℝ) ≤ (D.card : ℝ)*N ∧
        ∀ z, away C h z → ∀ c ∈ D, M*h + h ≤ dist z c := by
  obtain ⟨T,_,hf,hcov⟩ := (isCompact_closedBall (0 : ℂ) (M+1)).finite_cover_balls
    (show (0:ℝ) < 1 by norm_num)
  let S := hf.toFinset
  refine ⟨(S.card : ℝ)+1, by positivity, ?_⟩
  intro D h hp
  let f : ℂ × ℂ → ℂ := fun p => p.1 + h • p.2
  refine ⟨(D ×ˢ S).image f, ?_, ?_⟩
  · have eq : ((D ×ˢ S).image f).card ≤ D.card * S.card :=
      (Finset.card_image_le).trans_eq (Finset.card_product _ _)
    exact le_trans (by exact_mod_cast eq : (((D ×ˢ S).image f).card : ℝ) ≤
      (D.card : ℝ) * S.card) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  intro z hz c hc
  by_contra! lt
  let w := h⁻¹ • (z-c)
  have hw : w ∈ Metric.closedBall (0 : ℂ) (M+1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold w
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le, ← dist_eq_norm, ← div_eq_inv_mul,
      div_le_iff₀ hp]
    linarith
  obtain ⟨t,ht,htw⟩ : ∃ t ∈ T, dist w t < 1 := by
    simpa only [Set.mem_iUnion, exists_prop, Metric.mem_ball] using hcov hw
  have htS : t ∈ S := hf.mem_toFinset.mpr ht
  have hfmem : f (c,t) ∈ (D ×ˢ S).image f :=
    Finset.mem_image.mpr ⟨(c,t), Finset.mem_product.mpr ⟨hc,htS⟩,rfl⟩
  have e : dist z (f (c,t)) = h * dist w t := by
    rw [dist_eq_norm,dist_eq_norm,show z-f (c,t)=h • (w-t) by
      change z - (c + h • t) = _
      rw [smul_sub,show h • w = z-c from smul_inv_smul₀ hp.ne' _]
      abel, norm_smul,Real.norm_of_nonneg hp.le]
  have hwc := hz _ hfmem
  rw [e] at hwc
  nlinarith

private lemma conformal_bound {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    2 ≤ conformal z * (1+R^2) := by
  unfold conformal
  have pos : 0 < (1:ℝ)+‖z‖^2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith [norm_nonneg z]

private lemma cpos (z : ℂ) : 0 < conformal z := by
  unfold conformal
  positivity

private lemma chart_radius {R h : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ R) (hp : 0 < h)
    (hzw : conformal z * dist z w ≤ (33/20)*h) :
    dist w z < (1+R^2)*h := by
  rw [dist_comm]
  apply lt_of_mul_lt_mul_left _ (cpos z).le
  rw [← mul_assoc]
  exact lt_of_le_of_lt hzw (mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by norm_num) (conformal_bound hz)) hp)

theorem planar_of_local (L : LatticeFacts) (C : CoverCost) (S : LocalSupply) :
    PlanarSupply := by
  intro R hR δ hd b hb r hr
  let K := 1 + min δ (1/50)
  have klo : 1 < K := by unfold K; exact lt_add_of_pos_right _ (lt_min hd (by norm_num))
  have k1 : K ≤ 1+δ := add_le_add le_rfl (min_le_left _ _)
  have k2 : K ≤ 1 + 1/50 := add_le_add le_rfl (min_le_right _ _)
  have kp : 0 < K := by linarith
  let M := 1 + R^2
  have mp : 0 < M := by unfold M; positivity
  obtain ⟨N,hn,hthick⟩ := neighborhoods M
  let budget := b/(2*N)
  have bp : 0 < budget := by unfold budget; positivity
  obtain ⟨E,ρ,η,hE,hρ,hη,loc⟩ := S R hR K klo budget bp
  obtain ⟨J,hj,hle⟩ := C E budget hE
  let h := min (min r η) (min (ρ/M) (budget/(J+1))) / 2
  have hp0 : 0 < min (min r η) (min (ρ/M) (budget/(J+1))) := by
    exact lt_min (lt_min hr hη) (lt_min (by positivity) (by positivity))
  have hp : 0 < h := half_pos hp0
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (half_lt_self hp0)
  obtain ⟨hhr,hhe⟩ := lt_min_iff.mp h1
  obtain ⟨hdist,hcost⟩ := lt_min_iff.mp h2
  have small : M*h < ρ := by
    rw [mul_comm]
    exact (lt_div_iff₀ mp).mp hdist
  have jh : J*h < budget := by
    change h < budget / (J+1) at hcost
    linarith [(lt_div_iff₀ (by positivity : 0 < J+1)).mp hcost]
  obtain ⟨Y,hY⟩ := loc h hp hhe
  obtain ⟨D,hD,hcover⟩ := hle h hp
  obtain ⟨T,hT,hTfar⟩ := hthick D h hp
  have far {z : ℂ} (hz : away T h z) (e : ℂ) (he : e ∈ E) :
      M*h ≤ dist e z := by
    obtain ⟨c,hc,hec⟩ := hcover e he
    rw [dist_comm]
    linarith [hTfar z hz c hc,dist_triangle z e c]
  refine ⟨h,T,Y,hp,hhr,?_,?_,?_⟩
  · calc
      _ ≤ (D.card : ℝ)* N*h := mul_le_mul_of_nonneg_right hT hp.le
      _ = (D.card : ℝ)*h*N := by ring
      _ < (2*budget)*N := mul_lt_mul_of_pos_right (by linarith) hn
      _ = b := by
        rw [show 2*budget*N = budget*(2*N) by ring]
        exact div_mul_cancel₀ _ (by positivity)
  · intro z hz hfar
    obtain ⟨F,ctrl,pres⟩ := hY z hz (M*h) (mul_pos mp hp) small (far hfar)
    obtain ⟨v,hv,near⟩ := L.1 h hp (F z)
    let w := F.symm v
    have eq : F w = v := F.apply_symm_apply v
    have bound : conformal z * dist z w ≤ (13/20) * h := by
      have t := (ctrl z w).2
      rw [eq] at t
      exact t.trans ((mul_le_mul_of_nonneg_left near kp.le).trans
        (by nlinarith [mul_le_mul_of_nonneg_right k2 hp.le]))
    have close : dist w z < M*h :=
      chart_radius hz hp (bound.trans (by linarith))
    exact ⟨w,(pres w close).mpr (eq.symm ▸ hv),bound⟩
  · intro z hzY hz hfar w hw ne smallDist
    obtain ⟨F,ctrl,pres⟩ := hY z hz (M*h) (mul_pos mp hp) small (far hfar)
    have cz := (pres z (by rw [dist_self];exact mul_pos mp hp)).mp hzY
    have cw := (pres w (chart_radius hz hp smallDist)).mp hw
    obtain ⟨fwd,bwd⟩ := ctrl z w
    have ks : dist (F z) (F w) ≤ K*((33/20)*h) := by
      rw [mul_assoc] at fwd
      exact fwd.trans (mul_le_mul_of_nonneg_left smallDist kp.le)
    have eq : dist (F z) (F w) = h := by
      apply (L.2.1 h hp _ _ cz cw (F.injective.ne ne)).resolve_right
      nlinarith [mul_le_mul_of_nonneg_right k2 hp.le]
    rw [eq] at bwd fwd
    refine ⟨?_,bwd.trans (mul_le_mul_of_nonneg_right k1 hp.le)⟩
    apply le_of_mul_le_mul_left _ kp
    calc
      K * ((1-δ)*h) = (K-K*δ)*h := by ring
      _ ≤ h := by
        have h0 : K - K*δ ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left hp.le h0
      _ ≤ _ := by rw [← mul_assoc]; exact fwd


end
end KestrelSeam
end

/- LinnetStereo -/
section
namespace KestrelSeam.Linnet
open OMA.S_mo_391508
noncomputable section
open scoped Classical

def pole (s : ℝ) : Point := !₂[0,0,s]
def proj (s : ℝ) (z : ℂ) : Point :=
  !₂[conformal z * z.re, conformal z * z.im, s*(1-conformal z)]
abbrev unitS := Metric.sphere (0 : Point) 1

theorem norm3 (p : Point) : ‖p‖^2 = p 0^2+p 1^2+p 2^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  ring
theorem dist3 (p q : Point) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2+(p 2-q 2)^2 := by
  rw [dist_eq_norm,norm3]
  rfl
theorem sphere_iff (p : Point) : p ∈ unitS ↔ p 0^2+p 1^2+p 2^2 = 1 := by
  rw [← norm3]
  simp only [unitS,Metric.mem_sphere,dist_zero_right]
  exact ⟨fun h => by rw [h,one_pow],fun h =>
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h,one_pow])⟩
theorem plane2 (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; ring
theorem pdist (z w : ℂ) :
    dist z w ^ 2 = (z.re-w.re)^2+(z.im-w.im)^2 := by
  rw [dist_eq_norm,plane2]; rfl

theorem conf_pos (z : ℂ) : 0 < conformal z := by unfold conformal; positivity
theorem conf_aux (z : ℂ) :
    conformal z * (1 + z.re^2 + z.im^2) = 2 := by
  rw [add_assoc,← plane2,conformal]
  exact div_mul_cancel₀ _ (by positivity)

variable {s : ℝ} (hs : s^2 = 1)
include hs
theorem pole_mem : pole s ∈ unitS := by
  rw [sphere_iff]
  change (0:ℝ)^2+0^2+s^2=1
  rw [hs]; norm_num
theorem proj_mem (z : ℂ) : proj s z ∈ unitS := by
  rw [sphere_iff]
  change (conformal z * z.re)^2+(conformal z * z.im)^2+(s*(1-conformal z))^2=1
  rw [mul_pow s,hs]
  linarith only [congrArg (fun k => conformal z * k) (conf_aux z)]

theorem pole_dist_sq {p : Point} (hp : p ∈ unitS) :
    dist p (pole s)^2 = 2*(1-s*p 2) := by
  rw [dist3]
  change (p 0-0)^2+(p 1-0)^2+(p 2-s)^2=_
  linarith only [hs,(sphere_iff p).mp hp]

theorem near_sq (z : ℂ) : dist (proj s z) (pole s)^2 = 2 * conformal z := by
  rw [pole_dist_sq hs (proj_mem hs z)]
  change 2*(1-s*(s*(1-conformal z)))=_
  rw [← mul_assoc,← sq,hs]; ring

theorem chord_sq (z w : ℂ) :
    dist (proj s z) (proj s w)^2 = conformal z * conformal w * dist z w^2 := by
  rw [dist3,pdist]
  change (conformal z*z.re-conformal w*w.re)^2+
    (conformal z*z.im-conformal w*w.im)^2+
    (s*(1-conformal z)-s*(1-conformal w))^2=_
  rw [← mul_sub,mul_pow s, hs]
  have az := congrArg (fun k => (conformal z-conformal w)*k) (conf_aux z)
  have aw := congrArg (fun k => (conformal w-conformal z)*k) (conf_aux w)
  linarith only [az,aw]

theorem chord_eq (z w : ℂ) :
    2 * dist (proj s z) (proj s w) =
    dist (proj s z) (pole s) * dist (proj s w) (pole s) * dist z w := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,near_sq hs,chord_sq hs]
  ring

theorem scale_eq (z w : ℂ) :
    conformal z * dist z w * dist (proj s w) (pole s) =
    dist (proj s z) (proj s w) * dist (proj s z) (pole s) := by
  have a := congrArg (fun k => k * dist z w * dist (proj s w) (pole s)) (near_sq hs z)
  have b := congrArg (fun k => k * dist (proj s z) (pole s)) (chord_eq hs z w)
  linarith only [a,b]

theorem inverse_exists {p : Point} (hp : p ∈ unitS) (hd : 0 < dist p (pole s)) :
    ∃ z, proj s z = p := by
  let d := 1 - s*p 2
  have hn : 0 < d := by
    have a := pole_dist_sq hs hp
    unfold d
    linarith only [a,sq_pos_of_pos hd]
  let z : ℂ := ⟨p 0/d,p 1/d⟩
  have hz : conformal z = d := by
    rw [conformal,plane2]
    change 2 / (1 + ((p 0 / d)^2 + (p 1 / d)^2)) = d
    field_simp
    unfold d
    linarith only [(sphere_iff p).mp hp,congrArg (fun k => k * (p 2)^2) hs]
  refine ⟨z,?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change conformal z * (p 0/d) = p 0
    rw [hz,mul_div_cancel₀ _ hn.ne']
  · change conformal z * (p 1/d) = p 1
    rw [hz,mul_div_cancel₀ _ hn.ne']
  · change s * (1-conformal z) = p 2
    rw [hz]
    unfold d
    linarith only [congrArg (fun k => k * p 2) hs]
end
end KestrelSeam.Linnet
end

/- LinnetCap -/
section
namespace KestrelSeam.Linnet
open OMA.S_mo_391508
noncomputable section
open scoped Classical

theorem pos_sq : (1:ℝ)^2 = 1 := by norm_num
theorem neg_sq : (-1:ℝ)^2 = 1 := by norm_num

theorem pole_sum {p : Point} (hp : p ∈ unitS) :
    dist p (pole 1)^2 + dist p (pole (-1))^2 = 4 := by
  rw [pole_dist_sq pos_sq hp,pole_dist_sq neg_sq hp]
  ring

theorem pole_le_two {p : Point} (hp : p ∈ unitS) {s : ℝ} (hs : s^2=1) :
    dist p (pole s) ≤ 2 := by
  apply (dist_le_norm_add_norm _ _).trans
  have hn := pole_mem hs
  simp only [unitS,Metric.mem_sphere,dist_zero_right] at hp hn
  rw [hp,hn]; norm_num

theorem proj_le {s : ℝ} (hs : s^2 = 1) (z w : ℂ) :
    dist (proj s z) (proj s w) ≤ 2 * dist z w := by
  have a := mul_le_mul (pole_le_two (proj_mem hs z) hs) (pole_le_two (proj_mem hs w) hs)
    dist_nonneg (by norm_num)
  linarith only [chord_eq hs z w,mul_le_mul_of_nonneg_right a (dist_nonneg (x:=z) (y:=w))]

theorem radius_bound {s : ℝ} (hs : s^2 = 1) (z : ℂ) :
    ‖z‖ * dist (proj s z) (pole s) ≤ 2 := by
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow,near_sq hs,plane2]
  linarith only [conf_aux z,conf_pos z]

theorem north_formula (z : ℂ) : dist (proj (-1) z) (pole 1) =
    ‖z‖ * dist (proj (-1) z) (pole (-1)) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  have a := pole_sum (proj_mem neg_sq z)
  rw [near_sq neg_sq] at a
  rw [mul_pow,near_sq neg_sq,plane2]
  linarith only [a,conf_aux z]

def box (t : ℝ) (z : ℂ) : Prop := |z.re| ≤ t ∧ |z.im| ≤ t
def cap (t : ℝ) (p : Point) : Prop := ∃ z, box t z ∧ proj (-1) z = p
variable {t : ℝ}

theorem cap_lower (hu : t ≤ 1/4) {p : Point} (hp : cap t p) :
    3/2 ≤ dist p (pole (-1)) := by
  obtain ⟨z,⟨ha,hb⟩,rfl⟩ := hp
  have a : ‖z‖ ≤ 1/2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [plane2]
    have l := pow_le_pow_left₀ (abs_nonneg _) (ha.trans hu) 2
    have r := pow_le_pow_left₀ (abs_nonneg _) (hb.trans hu) 2
    rw [sq_abs] at l r
    linarith
  have b := mul_le_mul a (pole_le_two (proj_mem neg_sq z) neg_sq) dist_nonneg
    (by norm_num)
  rw [← north_formula] at b
  apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
  linarith only [pole_sum (proj_mem neg_sq z),pow_le_pow_left₀ dist_nonneg b 2]

theorem exterior_lower (hu : t ≤ 1/4) {p : Point} (hp : p ∈ unitS) (hn : ¬cap t p) :
    t ≤ dist p (pole 1) := by
  by_contra! a
  have b : 1 ≤ dist p (pole (-1)) := by
    apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
    linarith only [pole_sum hp,pow_le_pow_left₀ dist_nonneg (a.le.trans hu) 2]
  obtain ⟨z,rfl⟩ := inverse_exists neg_sq hp (zero_lt_one.trans_le b)
  rw [north_formula] at a
  have c : ‖z‖ ≤ t := (le_mul_of_one_le_right (norm_nonneg _) b).trans a.le
  exact hn ⟨z,⟨(Complex.abs_re_le_norm z).trans c,(Complex.abs_im_le_norm z).trans c⟩,rfl⟩

theorem cross_est (hu : t ≤ 1/4) {p q : Point} (hp : cap t p)
    (hq : q ∈ unitS) (hn : ¬cap t q) (hd : dist p q ≤ 1/2) :
    ∃ z w, box t z ∧ ¬box t w ∧ proj (-1) z = p ∧ dist z w ≤ 2 * dist p q := by
  have a := cap_lower hu hp
  have b : 1 ≤ dist q (pole (-1)) := by
    linarith only [a,hd,dist_triangle p q (pole (-1))]
  obtain ⟨z,hz,rfl⟩ := hp
  obtain ⟨w,rfl⟩ := inverse_exists neg_sq hq (zero_lt_one.trans_le b)
  refine ⟨z,w,hz,fun hw => hn ⟨w,hw,rfl⟩,rfl,?_⟩
  rw [chord_eq neg_sq z w]
  exact le_mul_of_one_le_left dist_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) b)

end
end KestrelSeam.Linnet
end

/- LinnetBox -/
section
namespace KestrelSeam.Linnet
open OMA.S_mo_391508
noncomputable section
open scoped Classical

variable {h t : ℝ}

theorem grid (ht : 0 < t) (hh : 0 < h) :
    ∃ S : Finset ℝ, (S.card : ℝ) * h ≤ 4*t + h ∧
      ∀ x : ℝ, |x| ≤ t → ∃ y ∈ S, |x-y| ≤ h/2 := by
  let I := Finset.range (⌊4*t/h⌋₊+1)
  let f (i : ℕ) : ℝ := -t + (i : ℝ)*h/2
  refine ⟨I.image f,?_,?_⟩
  · have a : ((I.image f).card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_image_le
    apply (mul_le_mul_of_nonneg_right a hh.le).trans
    simp only [I,Finset.card_range,Nat.cast_add,Nat.cast_one]
    linarith only [(le_div_iff₀ hh).mp (Nat.floor_le (show 0 ≤ 4*t/h by positivity))]
  intro x hx
  obtain ⟨a,b⟩ := abs_le.mp hx
  let u := 2*(x+t)/h
  have hu : 0 ≤ u := div_nonneg (by linarith) hh.le
  have hv : u ≤ 4*t/h := div_le_div_of_nonneg_right (by linarith) hh.le
  have hi : ⌊u⌋₊ ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hv))
  refine ⟨f ⌊u⌋₊,Finset.mem_image_of_mem f hi,?_⟩
  have l := (le_div_iff₀ hh).mp (Nat.floor_le hu)
  have r := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one u)
  unfold f
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem boundary_axis {x y : ℝ} (hx : |x| ≤ t) (hy : ¬ |y| ≤ t) :
    ∃ a : ℝ, (a = t ∨ a = -t) ∧ |x-a| ≤ |x-y| := by
  obtain ⟨l,r⟩ := abs_le.mp hx
  rcases lt_abs.mp (not_le.mp hy) with h | h
  · exact ⟨t,Or.inl rfl,abs_le.mpr ⟨by linarith [neg_le_abs (x-y)],by linarith [abs_nonneg (x-y)]⟩⟩
  · exact ⟨-t,Or.inr rfl,abs_le.mpr ⟨by linarith [abs_nonneg (x-y)],by linarith [le_abs_self (x-y)]⟩⟩

theorem taxi (z w : ℂ) : dist z w ≤ |z.re-w.re| + |z.im-w.im| := by
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [pdist,add_sq,sq_abs,sq_abs]
  linarith [mul_nonneg (abs_nonneg (z.re-w.re)) (abs_nonneg (z.im-w.im))]

theorem square_grid (ht : 0 < t) (hh : 0 < h) :
    ∃ D : Finset ℂ, (D.card : ℝ) * h ≤ 16*t+4*h ∧
      ∀ z w, box t z → ¬box t w → ∃ u ∈ D, dist z u ≤ dist z w + h/2 := by
  obtain ⟨S,hs,hcover⟩ := grid ht hh
  let vert (a : ℝ) (x : ℝ) : ℂ := ⟨a,x⟩
  let horiz (a : ℝ) (x : ℝ) : ℂ := ⟨x,a⟩
  let V := S.image (vert t) ∪ S.image (vert (-t))
  let H := S.image (horiz t) ∪ S.image (horiz (-t))
  have union_aux (f : ℝ → ℝ → ℂ) :
      (S.image (f t) ∪ S.image (f (-t))).card ≤ S.card+S.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  refine ⟨V ∪ H,?_,?_⟩
  · have hc : (V ∪ H).card ≤ S.card+S.card+(S.card+S.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (union_aux vert) (union_aux horiz))
    have hc' : ((V ∪ H).card : ℝ) ≤ S.card+(S.card:ℝ)+(S.card+(S.card:ℝ)) := by exact_mod_cast hc
    linarith only [hs,mul_le_mul_of_nonneg_right hc' hh.le]
  rintro z w ⟨hr,hi⟩ hw
  by_cases a : |w.re| ≤ t
  · obtain ⟨b,hb,hbi⟩ := boundary_axis hi (show ¬ |w.im| ≤ t from fun h => hw ⟨a,h⟩)
    obtain ⟨x,hx,hxr⟩ := hcover z.re hr
    refine ⟨horiz b x,Finset.mem_union_right _ ?_,(taxi _ _).trans ?_⟩
    · rcases hb with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    · have hy : |z.im-w.im| ≤ dist z w := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm (z-w)
      change |z.re-x| + |z.im-b| ≤ _
      linarith only [hy,hbi,hxr]
  obtain ⟨b,hb,hbr⟩ := boundary_axis hr a
  obtain ⟨x,hx,hxi⟩ := hcover z.im hi
  refine ⟨vert b x,Finset.mem_union_left _ ?_,(taxi _ _).trans ?_⟩
  · rcases hb with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  · have hy : |z.re-w.re| ≤ dist z w := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm (z-w)
    change |z.re-b| + |z.im-x| ≤ _
    linarith only [hy,hbr,hxi]

end
end KestrelSeam.Linnet
end

/- LinnetScale -/
section
namespace KestrelSeam.Linnet
open OMA.S_mo_391508
noncomputable section
variable {s t h δ : ℝ} {z w : ℂ}

theorem approx_cover (hs : s^2 = 1) (ht : 0 < t) (hh : 0 < h) (hr : 100*h ≤ t)
    (hz : t ≤ dist (proj s z) (pole s)) (ha : conformal z * dist z w ≤ (13/20)*h) :
    dist (proj s z) (proj s w) ≤ (7/10)*h := by
  let u := dist (proj s z) (pole s)
  let v := dist (proj s w) (pole s)
  let d := dist (proj s z) (proj s w)
  have e : d * u ≤ (13/20)*h*v := by
    rw [← scale_eq hs z w]
    exact mul_le_mul_of_nonneg_right ha dist_nonneg
  have b : v ≤ d+u := by
    unfold v d u
    rw [dist_comm (proj s z) (proj s w)]
    exact dist_triangle _ _ _
  have c : d*u ≤ (13/20)*h*(d+u) :=
    e.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have hu : 0 < u := ht.trans_le hz
  have m : 100*h ≤ u := hr.trans hz
  have hd : 0 ≤ d := dist_nonneg
  apply le_of_mul_le_mul_right _ hu
  change d*u ≤ (7/10)*h*u
  linarith only [c,mul_le_mul_of_nonneg_right m hd,mul_pos hh hu]

theorem approx_pair (hs : s^2 = 1) (ht : 0 < t) (hh : 0 < h)
    (hr : 100*h ≤ t) (he : 8*h ≤ δ*t) (hw : t ≤ dist (proj s w) (pole s))
    (ha : dist (proj s z) (proj s w) ≤ (8/5)*h) :
    conformal z * dist z w ≤ (33/20)*h ∧
    |conformal z * dist z w - dist (proj s z) (proj s w)| ≤ (δ/2)*h := by
  let u := dist (proj s z) (pole s)
  let v := dist (proj s w) (pole s)
  let d := dist (proj s z) (proj s w)
  let a := conformal z * dist z w
  have e : a * v = d * u := scale_eq hs z w
  have b : |u-v| ≤ d := abs_dist_sub_le _ _ _
  have hv : 0 < v := ht.trans_le hw
  have hd : 0 ≤ d := dist_nonneg
  have m : d ≤ (8/5)*h := ha
  have err : |a-d| * v ≤ 4*h^2 := calc
    _ = |d*(u-v)| := by rw [← abs_of_pos hv,← abs_mul,sub_mul,abs_of_pos hv,e,mul_sub]
    _ ≤ d*d := by rw [abs_mul,abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_left b hd
    _ ≤ 4*h^2 := by linarith only [pow_le_pow_left₀ hd m 2,sq_nonneg h]
  have first : |a-d| ≤ h/20 := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [err,mul_le_mul_of_nonneg_right (hr.trans hw) hh.le,sq_nonneg h]
  have second : |a-d| ≤ δ/2*h := by
    apply le_of_mul_le_mul_right _ hv
    have hδ : 0 < δ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) he) ht.le
    have tv := he.trans (mul_le_mul_of_nonneg_left hw hδ.le)
    linarith only [err,mul_le_mul_of_nonneg_right tv hh.le]
  exact ⟨show a ≤ (33/20)*h by linarith only [m,(abs_le.mp first).2],second⟩

end
end KestrelSeam.Linnet
end

/- LinnetJoin -/
section
namespace KestrelSeam.Linnet
open OMA.S_mo_391508
noncomputable section
open scoped Classical

def pick (t : ℝ) (p : Point) : ℝ := if cap t p then -1 else 1

theorem pick_sq (t : ℝ) (p : Point) : (pick t p)^2 = 1 := by
  unfold pick
  split
  · exact neg_sq
  · exact pos_sq

variable {h t : ℝ} {p q : Point}

theorem pick_lower (hu : t ≤ 1/4) (hp : p ∈ unitS) :
    t ≤ dist p (pole (pick t p)) := by
  unfold pick
  split
  next a => exact le_trans (by linarith) (cap_lower hu a)
  next a => exact exterior_lower hu hp a

def crossCover (D : Finset ℂ) (t h : ℝ) : Prop :=
  ∀ z w, box t z → ¬box t w → ∃ u ∈ D, dist z u ≤ dist z w + h/2

theorem cross_near {D : Finset ℂ} (hc : crossCover D t h) (hu : t ≤ 1/4)
    (hr : 100*h ≤ t) (hp : cap t p) (hq : q ∈ unitS) (hn : ¬cap t q)
    (hd : dist p q ≤ (8/5)*h) :
    ∃ u ∈ D, dist p (proj (-1) u) ≤ 8*h ∧ dist q (proj (-1) u) ≤ 10*h := by
  obtain ⟨z,w,hz,hw,rfl,hwz⟩ := cross_est hu hp hq hn (by linarith)
  obtain ⟨u,ha,hb⟩ := hc z w hz hw
  have ha' := proj_le neg_sq z u
  have b : dist (proj (-1) z) (proj (-1) u) ≤ 8*h := by
    linarith only [ha',hb,hwz,hd,dist_nonneg (x:=proj (-1) z) (y:=q)]
  refine ⟨u,ha,b,?_⟩
  have tri := dist_triangle q (proj (-1) z) (proj (-1) u)
  rw [dist_comm q (proj (-1) z)] at tri
  linarith only [tri,b,hd,dist_nonneg (x:=proj (-1) z) (y:=q)]

def exceptional (D C : Finset ℂ) : Finset Point :=
  D.image (proj (-1)) ∪ (C.image (proj 1) ∪ C.image (proj (-1)))

variable {D C : Finset ℂ}

theorem keep_side (hc : crossCover D t h) (hu : t ≤ 1/4) (hr : 100*h ≤ t)
    (hp : p ∈ unitS) (hq : q ∈ unitS) (hs : sparse (exceptional D C) h p)
    (hd : dist p q ≤ (8/5)*h) : pick t q = pick t p := by
  have hs' (u : ℂ) (ha : u ∈ D) : 10*h < dist p (proj (-1) u) :=
    hs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  unfold pick
  by_cases a : cap t p
  · rw [if_pos a]
    by_cases b : cap t q
    · rw [if_pos b]
    obtain ⟨u,hb,hu',_⟩ := cross_near hc hu hr a hq b hd
    linarith only [hs' u hb,hu',hd,dist_nonneg (x:=p) (y:=q)]
  rw [if_neg a]
  by_cases b : cap t q
  · rw [dist_comm] at hd
    obtain ⟨u,hb,_,hu'⟩ := cross_near hc hu hr b hp a hd
    exact False.elim ((hs' u hb).not_ge hu')
  rw [if_neg b]

theorem pull_back (ht : 0 < t) (hu : t ≤ 1/4) (hh : 0 < h)
    (hp : p ∈ unitS) (hs : sparse (exceptional D C) h p)
    {z : ℂ} (hz : proj (pick t p) z = p) :
    ‖z‖ ≤ 2/t ∧ away C h z := by
  have hr := radius_bound (pick_sq t p) z
  rw [hz] at hr
  refine ⟨(le_div_iff₀ ht).mpr ((mul_le_mul_of_nonneg_left
    (pick_lower hu hp) (norm_nonneg _)).trans hr),?_⟩
  intro c hc
  have a : proj (pick t p) c ∈ exceptional D C := by
    apply Finset.mem_union_right
    unfold pick
    split
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)
  have b := proj_le (pick_sq t p) z c
  rw [hz] at b
  linarith only [hs _ a,b,hh]

theorem exceptional_budget {b : ℝ} (hb : 0 < b) (ht : t ≤ b/64) (hh : 0 < h) (hr : 100*h ≤ t)
    (hd : (D.card : ℝ)*h ≤ 16*t+4*h) (hc : (C.card : ℝ)*h < b/4) :
    ((exceptional D C).card : ℝ)*h < b := by
  have a : (exceptional D C).card ≤ D.card + (C.card+C.card) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)))
  have m : ((exceptional D C).card : ℝ) ≤ D.card + (C.card+(C.card:ℝ)) := by exact_mod_cast a
  linarith only [mul_le_mul_of_nonneg_right m hh.le,hb,ht,hr,hd,hc]

end
end KestrelSeam.Linnet
end

/- LinnetSphere -/
section
namespace KestrelSeam
open OMA.S_mo_391508 Linnet
noncomputable section
open scoped Classical

/-- Use one planar supply twice, with the opposite projection pole in the small square.
Only points near the square boundary need to see a different projection. -/
theorem sphere_of_planar (A : PlanarSupply) : SiteSupply := by
  intro δ hδ b hb r hr
  let t := min (1/4 : ℝ) (b/64)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hu : t ≤ 1/4 := min_le_left _ _
  have hb' : t ≤ b/64 := min_le_right _ _
  have hr' : 1 ≤ 2/t := (le_div_iff₀ ht).mpr (by linarith)
  obtain ⟨h,C,Y,hh,hbnd,hC,hcov,hpair⟩ := A (2/t) hr' (δ/2) (by positivity)
    (b/4) (by positivity) (min r (min (t/100) (δ*t/8)))
    (lt_min hr (lt_min (by positivity) (by positivity)))
  obtain ⟨hl,hs⟩ := lt_min_iff.mp hbnd
  obtain ⟨hs,he⟩ := lt_min_iff.mp hs
  have hsmall : 100*h ≤ t := by linarith
  have herr : 8*h ≤ δ*t := by linarith
  obtain ⟨D,hD,hboundary⟩ := square_grid ht hh
  let X := {p : Point | ∃ z ∈ Y, proj (pick t p) z = p}
  have sub : X ⊆ unitS := by
    rintro p ⟨z,_,hz⟩
    exact hz ▸ proj_mem (pick_sq t p) z
  refine ⟨h,exceptional D C,X,hh,hl,
    exceptional_budget hb hb' hh hsmall hD hC,sub,?_,?_⟩
  · intro p hp hgood
    obtain ⟨z,hz⟩ := inverse_exists (pick_sq t p) hp (ht.trans_le (pick_lower hu hp))
    obtain ⟨hzr,hza⟩ := pull_back ht hu hh hp hgood hz
    obtain ⟨w,hw,hb₁⟩ := hcov z hzr hza
    have hlow := pick_lower hu hp
    have low : t ≤ dist (proj (pick t p) z) (pole (pick t p)) := by rw [hz]; exact hlow
    have hd := approx_cover (pick_sq t p) ht hh hsmall low hb₁
    rw [hz] at hd
    have hside := keep_side hboundary hu hsmall hp (proj_mem (pick_sq t p) w) hgood
      (hd.trans (by linarith only [hh]))
    exact ⟨_,⟨w,hw,by rw [hside]⟩,hd⟩
  intro p hp hgood q hq hne hd
  have hp' := sub hp
  have hq' := sub hq
  have hside := keep_side hboundary hu hsmall hp' hq' hgood hd
  obtain ⟨z,hz,hzp⟩ := hp
  obtain ⟨w,hw,hwq⟩ := hq
  rw [hside] at hwq
  obtain ⟨hzr,hza⟩ := pull_back ht hu hh hp' hgood hzp
  have low := pick_lower hu hq'
  rw [hside] at low
  have a := approx_pair (z:=z) (w:=w) (pick_sq t p) ht hh hsmall herr
    (by rw [hwq]; exact low) (by rw [hzp,hwq]; exact hd)
  rw [hzp,hwq] at a
  have neq : z ≠ w := by
    rintro rfl
    exact hne (hzp.symm.trans hwq)
  obtain ⟨l,u⟩ := hpair z hz hzr hza w hw neq a.1
  obtain ⟨v,w'⟩ := abs_le.mp a.2
  constructor <;> linarith only [l,u,v,w']

end
end KestrelSeam
end

/- SableLattice -/
section
namespace KestrelSeam
noncomputable section
namespace TriCell


def Q (x y : ℝ) := x^2 + x*y + y^2

lemma relation : (turn (Real.pi/3))^2 = (turn (Real.pi/3)) - 1 := by
  apply Complex.ext
  · simp [turn,sq,Complex.mul_re,Real.sin_pi_div_three,Real.cos_pi_div_three]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · simp [turn,sq,Complex.mul_im,Real.sin_pi_div_three,Real.cos_pi_div_three]
    ring

lemma norm_sq (a b : ℝ) : ‖(a : ℂ) + (b : ℂ)*(turn (Real.pi/3))‖ ^ 2 = Q a b := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [turn,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Real.sin_pi_div_three,Real.cos_pi_div_three]
  unfold Q
  linear_combination b^2/4 * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

/-- In one elementary triangle the barycentric mean squared distance to its vertices
is r+s-r²-rs-s², at most one third. -/
lemma triangle (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s ≤ 1) :
    Q r s ≤ 1/3 ∨ Q (r-1) s ≤ 1/3 ∨ Q r (s-1) ≤ 1/3 := by
  by_contra! hh
  obtain ⟨h0,h1,h2⟩ := hh
  have e0 := mul_le_mul_of_nonneg_left h0.le (sub_nonneg.mpr h)
  have e1 := mul_le_mul_of_nonneg_left h1.le hr
  have e2 := mul_le_mul_of_nonneg_left h2.le hs
  have st : 0 < (1-(r+s)) * (Q r s - 1/3) + r * (Q (r-1) s - 1/3) +
      s * (Q r (s-1) - 1/3) := by
    rcases h.eq_or_lt with E|E
    · rcases hr.eq_or_lt with R|R
      · have S : 0 < s := by linarith
        nlinarith only [e0,e1,mul_pos S (sub_pos.mpr h2)]
      · nlinarith only [e0,e2,mul_pos R (sub_pos.mpr h1)]
    · nlinarith only [e1,e2,mul_pos (sub_pos.mpr E) (sub_pos.mpr h0)]
  unfold Q at st
  nlinarith only [st,sq_nonneg (r-s),sq_nonneg (3*(r+s)-2)]

lemma near (a b : ℝ) : ∃ m n : ℤ, Q (a - m) (b - n) ≤ 1/3 := by
  let x := a - ⌊a⌋
  let y := b - ⌊b⌋
  have hx : 0 ≤ x := sub_nonneg.mpr (Int.floor_le a)
  have hy : 0 ≤ y := sub_nonneg.mpr (Int.floor_le b)
  have hx' : x ≤ 1 := by unfold x;linarith [Int.lt_floor_add_one a]
  have hy' : y ≤ 1 := by unfold y;linarith [Int.lt_floor_add_one b]
  by_cases h : x+y ≤ 1
  · rcases triangle x y hx hy h with e|e|e
    · exact ⟨⌊a⌋,⌊b⌋,e⟩
    · refine ⟨⌊a⌋+1,⌊b⌋,?_⟩
      push_cast
      rwa [← sub_sub]
    · refine ⟨⌊a⌋,⌊b⌋+1,?_⟩
      push_cast
      rwa [← sub_sub]
  · rcases triangle (1-x) (1-y) (sub_nonneg.mpr hx') (sub_nonneg.mpr hy') (by linarith)
      with e|e|e
    · refine ⟨⌊a⌋+1,⌊b⌋+1,?_⟩
      push_cast
      unfold Q x y at e
      unfold Q
      linarith only [e]
    · refine ⟨⌊a⌋,⌊b⌋+1,?_⟩
      push_cast
      unfold Q x y at e
      unfold Q
      linarith only [e]
    · refine ⟨⌊a⌋+1,⌊b⌋,?_⟩
      push_cast
      unfold Q x y at e
      unfold Q
      linarith only [e]

lemma repr (z : ℂ) : ∃ a b : ℝ, z = (a:ℂ) + (b:ℂ) * (turn (Real.pi/3)) := by
  let b := 2*z.im / Real.sqrt 3
  refine ⟨z.re-b/2,b,?_⟩
  apply Complex.ext
  · simp [turn,Real.cos_pi_div_three]; ring
  · simp [turn,Real.sin_pi_div_three,b]
    have h : Real.sqrt 3 ≠ 0 := by positivity
    field_simp

lemma cover (h : ℝ) (hp : 0 < h) (z : ℂ) : ∃ w : ℂ, cell h w ∧ dist z w ≤ (3/5)*h := by
  obtain ⟨a,b,he⟩ := repr (z / (h:ℂ))
  obtain ⟨m,n,hn⟩ := near a b
  refine ⟨_,⟨m,n,rfl⟩,?_⟩
  have he' := (div_eq_iff (show (h:ℂ) ≠ 0 by exact_mod_cast hp.ne')).mp he
  rw [dist_eq_norm, he', show ((a:ℂ) + (b:ℂ)*(turn (Real.pi/3)))*(h:ℂ) -
      (h:ℂ)*((m:ℂ) + (n:ℂ)*(turn (Real.pi/3))) = (h:ℂ)*(((a-m:ℝ):ℂ) + ((b-n:ℝ):ℂ)*(turn (Real.pi/3))) by
      push_cast; ring]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_pos hp,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have hv := norm_sq (a-m) (b-n)
  nlinarith only [hv,hn]

lemma add {h : ℝ} {z w : ℂ} (hz : cell h z) (hw : cell h w) : cell h (z+w) := by
  obtain ⟨m,n,rfl⟩ := hz
  obtain ⟨k,l,rfl⟩ := hw
  refine ⟨m+k,n+l,?_⟩
  push_cast; ring

lemma neg {h : ℝ} {z : ℂ} (hz : cell h z) : cell h (-z) := by
  obtain ⟨m,n,rfl⟩ := hz
  refine ⟨-m,-n,?_⟩
  push_cast; ring

lemma translate (h : ℝ) (z w : ℂ) (hw : cell h w) : cell h (z+w) ↔ cell h z := by
  refine ⟨fun hzw => ?_,fun hz => add hz hw⟩
  simpa using add hzw (neg hw)

lemma rotate (h : ℝ) (z : ℂ) : cell h ((turn (Real.pi/3))*z) ↔ cell h z := by
  constructor
  · rintro ⟨m,n,e⟩
    refine ⟨m+n,-m,?_⟩
    push_cast
    calc
      z = (1-(turn (Real.pi/3)))*((turn (Real.pi/3))*z) := by linear_combination z * relation
      _ = _ := by rw [e]; linear_combination -(h:ℂ)*(n:ℂ) * relation
  · rintro ⟨m,n,rfl⟩
    refine ⟨-n,m+n,?_⟩
    push_cast
    linear_combination (h:ℂ)*(n:ℂ) * relation

lemma norm_gap (m n : ℤ) : m^2+m*n+n^2 ≠ 2 := by
  intro h
  have H : (m-n)^2 = 2-3*(m*n) := by linarith
  have hm : (m-n)%3=0 ∨ (m-n)%3=1 ∨ (m-n)%3=2 := by omega
  have hm' : (m-n)^2%3 = ((m-n)%3 * ((m-n)%3))%3 := by
    rw [sq, ← Int.mul_emod]
  rcases hm with e|e|e <;> rw [e] at hm' <;> norm_num at hm' <;> omega

lemma sep (h : ℝ) (hp : 0 < h) (z w : ℂ) (hz : cell h z) (hw : cell h w)
    (hne : z ≠ w) : dist z w = h ∨ (17/10)*h ≤ dist z w := by
  have hc : cell h (z-w) := by simpa [sub_eq_add_neg] using add hz (neg hw)
  obtain ⟨m,n,e⟩ := hc
  have hd : dist z w = ‖(m:ℂ)+(n:ℂ)*(turn (Real.pi/3))‖ * h := by
    rw [dist_eq_norm,e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
  let q : ℤ := m^2 + m*n + n^2
  have hq : ‖(m:ℂ)+(n:ℂ)*(turn (Real.pi/3))‖^2 = (q:ℝ) := by
    simpa [Q,q] using norm_sq (m:ℝ) (n:ℝ)
  have ht : 0 < ‖(m:ℂ)+(n:ℂ)*(turn (Real.pi/3))‖ := by
    have hpos := dist_pos.mpr hne
    rw [hd] at hpos
    exact pos_of_mul_pos_left hpos hp.le
  have hq' : (0:ℝ) < (q:ℝ) := by rw [← hq];exact sq_pos_of_pos ht
  have hqz : 0 < q := by exact_mod_cast hq'
  have hqne : q ≠ 2 := norm_gap m n
  rw [hd]
  rcases (show q=1 ∨ 3 ≤ q by omega) with e1|e3
  · left
    rw [e1,Int.cast_one] at hq
    have hn : ‖(m:ℂ)+(n:ℂ)*(turn (Real.pi/3))‖ = 1 := by nlinarith
    rw [hn,one_mul]
  · right
    have hv : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast e3
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hv,hq,ht]) hp.le

end TriCell

theorem latticeFacts : LatticeFacts :=
  ⟨TriCell.cover,TriCell.sep,TriCell.translate,TriCell.rotate⟩

end
end KestrelSeam
end

/- MeshNet -/
section
namespace KestrelSeam
open OMA.S_mo_391508 InnerProductGeometry
noncomputable section
open scoped Classical RealInnerProductSpace

private abbrev unitSphere : Set Point := Metric.sphere (0 : Point) 1

private theorem chord_formula {x y : Point} (hx : x ∈ unitSphere) (hy : y ∈ unitSphere) :
    dist x y = 2 * Real.sin (arcLength 1 x y / 2) := by
  have hn : ‖x‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hx
  have hm : ‖y‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using hy
  simp only [arcLength, one_mul]
  have hsin : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg x y])
      (by linarith [angle_le_pi x y, Real.pi_pos])
  apply (sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * Real.sin (angle x y / 2))).mp
  rw [dist_eq_norm, norm_sub_sq_real, hn, hm, mul_pow, Real.sin_sq_eq_half_sub,
    show 2 * (angle x y / 2) = angle x y by ring, cos_angle, hn, hm]
  ring

private theorem chord_le_arc {x y : Point} (hx : x ∈ unitSphere) (hy : y ∈ unitSphere) :
    dist x y ≤ arcLength 1 x y := by
  rw [chord_formula hx hy]
  simp only [arcLength, one_mul]
  linarith [Real.sin_le (show 0 ≤ angle x y / 2 by linarith [angle_nonneg x y])]

private theorem chord_separated {x y : Point} {h : ℝ} (hp : 0 < h) (hr : h < 1)
    (hx : x ∈ unitSphere) (hy : y ∈ unitSphere) (ha : (4/5)*h ≤ arcLength 1 x y) :
    (3/4)*h ≤ dist x y := by
  rw [chord_formula hx hy]
  simp only [arcLength, one_mul] at ha ⊢
  have hl := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ (2/5)*h by linarith [Real.pi_pos])
    (show angle x y / 2 ≤ Real.pi/2 by linarith [angle_le_pi x y])
    (show (2/5)*h ≤ angle x y / 2 by linarith)
  have hc : h^3 ≤ h := by
    calc
      h^3 = h^2 * h := by ring
      _ ≤ 1^2 * h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hr.le 2) hp.le
      _ = h := by ring
  linarith [Real.sin_ge_sub_cube (show 0 ≤ (2/5)*h by positivity)]

private theorem arc_le_chord_add {x y : Point} {h : ℝ} (hp : 0 < h) (hr : h < 1)
    (hx : x ∈ unitSphere) (hy : y ∈ unitSphere) (ha : arcLength 1 x y ≤ (8/5)*h) :
    arcLength 1 x y ≤ dist x y + h^2 := by
  rw [chord_formula hx hy]
  simp only [arcLength, one_mul] at ha ⊢
  have hl : 0 ≤ angle x y / 2 := by linarith [angle_nonneg x y]
  have hc : (angle x y / 2)^3 ≤ h^2 := by
    calc
      _ ≤ h^3 := pow_le_pow_left₀ hl (by linarith) 3
      _ = h^2 * h := by ring
      _ ≤ h^2 := mul_le_of_le_one_right (sq_nonneg _) hr.le
  linarith [Real.sin_ge_sub_cube hl, sq_nonneg h]

/-- A fixed compact ball contains boundedly many mutually separated images. -/
private theorem packing_bound (R d : ℝ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ S : Set Point, ∀ f : Point → Point, (∀ x ∈ S, ‖f x‖ ≤ R) →
      S.Pairwise (fun x y => d ≤ dist (f x) (f y)) → S.Finite ∧ S.ncard ≤ N := by
  obtain ⟨T, _, hfin, hcover⟩ :=
    (isCompact_closedBall (0 : Point) R).finite_cover_balls (half_pos hd)
  refine ⟨T.ncard, ?_⟩
  intro S f hf hsep
  have pick (x : Point) (hx : x ∈ S) : ∃ t ∈ T, dist (f x) t < d / 2 := by
    have hin : f x ∈ Metric.closedBall (0 : Point) R := by
      simpa [Metric.mem_closedBall] using hf x hx
    simpa only [Set.mem_iUnion, exists_prop, Metric.mem_ball] using hcover hin
  choose! g hg hdist using pick
  have inj : Set.InjOn g S := by
    intro x hx y hy heq
    by_contra hne
    have hy' := hdist y hy
    rw [← heq, dist_comm] at hy'
    linarith [hdist x hx, dist_triangle (f x) (g x) (f y), hsep hx hy hne]
  exact ⟨Set.Finite.of_injOn (f := g) (fun {_} hx => hg _ hx) inj hfin,
    Set.ncard_le_ncard_of_injOn g hg inj hfin⟩

/-- Extend a prescribed arc-separated subset to a net without moving its points. -/
private theorem extend_net {S : Set Point} {h : ℝ} (hp : 0 < h) (hr : h < 1)
    (hs : S ⊆ unitSphere) (hsep : S.Pairwise fun x y => (4/5)*h ≤ arcLength 1 x y) :
    ∃ X : Finset Point, Net h X ∧ S ⊆ (X : Set Point) := by
  let family : Set (Set Point) :=
    {T | T ⊆ unitSphere ∧ T.Pairwise fun x y => (4/5)*h ≤ arcLength 1 x y}
  have H : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ family, ∀ t ∈ c, t ⊆ ub := by
    intro c hc hchain _
    exact ⟨⋃₀ c, ⟨Set.sUnion_subset fun _ ht => (hc ht).1,
      hchain.pairwise_sUnion.mpr fun _ ht => (hc ht).2⟩,
      fun _ ht => Set.subset_sUnion_of_mem ht⟩
  obtain ⟨M, hSM, hmax⟩ := zorn_subset_nonempty family H S ⟨hs, hsep⟩
  have hM : M ⊆ unitSphere := hmax.1.1
  have hpair : M.Pairwise (fun x y => (4/5)*h ≤ arcLength 1 x y) := hmax.1.2
  obtain ⟨_, hpack⟩ := packing_bound 1 ((3/4)*h) (by positivity)
  have hfin : M.Finite := (hpack M id (by
    intro x hx
    exact le_of_eq (by simpa [unitSphere, Metric.mem_sphere] using hM hx))
    fun _ hx _ hy hne => chord_separated hp hr (hM hx) (hM hy) (hpair hx hy hne)).1
  have cover (p : Point) (hp' : p ∈ unitSphere) : ∃ x ∈ M, arcLength 1 p x ≤ (4/5)*h := by
    by_contra! hnone
    have hins : insert p M ∈ family := by
      refine ⟨Set.insert_subset hp' hM, Set.pairwise_insert.mpr ⟨hpair, ?_⟩⟩
      intro x hx _
      exact ⟨(hnone x hx).le, by simpa [arcLength, angle_comm] using (hnone x hx).le⟩
    have hpin : p ∈ M := hmax.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _)
    have hpp := chord_separated hp hr hp' hp' (hnone p hpin).le
    rw [dist_self] at hpp
    linarith
  refine ⟨hfin.toFinset, ?_, by simpa using hSM⟩
  refine ⟨fun x hx => hM (hfin.mem_toFinset.mp hx), ?_, ?_⟩
  · intro x hx y hy hne
    exact hpair (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy) hne
  · intro p hp'
    simpa using cover p hp'

private def patch (X : Finset Point) (h : ℝ) (c : Point) : Finset Point :=
  X.filter fun x => dist x c ≤ 13*h

/-- Rescaling to the fixed ball of radius 13 makes the packing bound independent of h. -/
private theorem patch_bound :
    ∃ N : ℕ, ∀ (X : Finset Point) (h : ℝ), 0 < h → h < 1 → Net h X →
      ∀ c : Point, (patch X h c).card ≤ N := by
  obtain ⟨N, hN⟩ := packing_bound 13 (3/4) (by norm_num)
  refine ⟨N, ?_⟩
  intro X h hp hr hn c
  let f : Point → Point := fun x => h⁻¹ • (x - c)
  have hnorm (x : Point) (hx : x ∈ (patch X h c : Set Point)) : ‖f x‖ ≤ 13 := by
    have hxc := (Finset.mem_filter.mp hx).2
    dsimp [f]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, ← dist_eq_norm, ← div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr hxc
  have hsep : (patch X h c : Set Point).Pairwise
      (fun x y => 3/4 ≤ dist (f x) (f y)) := by
    intro x hx y hy hne
    have hx' := (Finset.mem_filter.mp hx).1
    have hy' := (Finset.mem_filter.mp hy).1
    dsimp [f]
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg hp.le, dist_sub_right, ← div_eq_inv_mul]
    exact (le_div_iff₀ hp).mpr
      (chord_separated hp hr (hn.1 x hx') (hn.1 y hy') (hn.2.1 x hx' y hy' hne))
  simpa only [Set.ncard_coe_finset] using (hN (patch X h c) f hnorm hsep).2

/-- Count possible exceptional edges within each of the finitely many patches. -/
private theorem count_in_patches {X C : Finset Point} {h : ℝ} {E : Finset (Finset Point)}
    {N : ℕ} (hb : ∀ c : Point, (patch X h c).card ≤ N)
    (he : ∀ e ∈ E, ∃ c ∈ C, e ⊆ patch X h c) :
    E.card ≤ C.card * 2^N := by
  have hsub : E ⊆ C.biUnion (fun c => (patch X h c).powerset) := by
    intro e he'
    obtain ⟨c, hc, hinc⟩ := he e he'
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_powerset.mpr hinc⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simpa only [smul_eq_mul] using
    (Finset.sum_le_card_nsmul C (fun c => (patch X h c).powerset.card) (2^N) (by
      intro c _
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) (hb c)))

private def kept (Y : Set Point) (C : Finset Point) (h : ℝ) : Set Point :=
  {p | p ∈ Y ∧ sparse C h p}

private def far (C : Finset Point) (h : ℝ) (p : Point) : Prop :=
  ∀ c ∈ C, 11*h < dist p c

/-- Every point added by completion must be close to an exceptional center. -/
private theorem far_kept {X C : Finset Point} {h : ℝ} {Y : Set Point}
    (hp : 0 < h) (hr : h < 1) (hn : Net h X)
    (hkeep : kept Y C h ⊆ (X : Set Point))
    (hcover : ∀ p ∈ unitSphere, sparse C h p → ∃ x ∈ Y, dist p x ≤ (7/10)*h)
    {p : Point} (hpx : p ∈ X) (hs : far C h p) : p ∈ kept Y C h := by
  have hsp : sparse C h p := fun c hc => by linarith [hs c hc]
  obtain ⟨x, hx, hpx'⟩ := hcover p (hn.1 p hpx) hsp
  have hsx : sparse C h x := by
    intro c hc
    linarith [hs c hc, dist_triangle p x c]
  have hx' : x ∈ X := hkeep ⟨hx, hsx⟩
  have heq : p = x := by
    by_contra hne
    have hl := chord_separated hp hr (hn.1 p hpx) (hn.1 x hx') (hn.2.1 p hpx x hx' hne)
    linarith
  exact ⟨heq.symm ▸ hx, hsp⟩

private theorem bad_in_patch {X C : Finset Point} {h δ ε : ℝ} {Y : Set Point}
    (hp : 0 < h) (hr : h < 1) (hrδ : h < δ/2) (heps : ε ≤ δ/2) (hn : Net h X)
    (hfar : ∀ x ∈ X, far C h x → x ∈ kept Y C h)
    (hsites : ∀ x ∈ Y, sparse C h x → ∀ y ∈ Y, x ≠ y → dist x y ≤ (8/5)*h →
      (1-ε)*h ≤ dist x y ∧ dist x y ≤ (1+ε)*h) :
    ∀ e ∈ bad δ h (shortPairs h X), ∃ c ∈ C, e ⊆ patch X h c := by
  intro e he
  obtain ⟨he', x, hx, y, hy, hne, hbad⟩ := Finset.mem_filter.mp he
  obtain ⟨hset, hshort⟩ := Finset.mem_filter.mp he'
  have hsub := (Finset.mem_powersetCard.mp hset).1
  by_contra hno
  have hall (p : Point) (hp' : p ∈ e) : far C h p := by
    intro c hc
    by_contra! hpc
    apply hno
    refine ⟨c, hc, fun z hz => Finset.mem_filter.mpr ⟨hsub hz, ?_⟩⟩
    by_cases hzp : z = p
    · subst z
      linarith
    · have hchord := chord_le_arc (hn.1 z (hsub hz)) (hn.1 p (hsub hp'))
      linarith [hshort z hz p hp' hzp, dist_triangle z p c]
  obtain ⟨hxY, hxS⟩ := hfar x (hsub hx) (hall x hx)
  have hyY := (hfar y (hsub hy) (hall y hy)).1
  have hxy := hshort x hx y hy hne
  have hl := chord_le_arc (hn.1 x (hsub hx)) (hn.1 y (hsub hy))
  have hu := arc_le_chord_add hp hr (hn.1 x (hsub hx)) (hn.1 y (hsub hy)) hxy
  obtain ⟨hlo, hhi⟩ := hsites x hxY hxS y hyY hne (hl.trans hxy)
  have hsum := mul_le_mul_of_nonneg_right (show ε + h ≤ δ by linarith) hp.le
  rcases hbad with hbad | hbad <;> linarith [sq_nonneg h]

/-- A local lattice sample with sparse exceptions yields a complete short-edge net. -/
theorem mesh_of_sites (s : SiteSupply) : MeshSupply := by
  intro δ hδ b hb r hr
  obtain ⟨N, hpack⟩ := patch_bound
  let M : ℝ := ↑((2 : ℕ)^N)
  have hm : 0 < M := by unfold M; positivity
  let ε : ℝ := min (δ/2) (1/10)
  have heps : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨h, C, Y, hp, hr', hc, hY, hcover, hsites⟩ :=
    s ε heps (b/M) (div_pos hb hm) (min r (min 1 (δ/2)))
      (lt_min hr (lt_min zero_lt_one (half_pos hδ)))
  obtain ⟨hhr, hsmall⟩ := lt_min_iff.mp hr'
  obtain ⟨h1, hrδ⟩ := lt_min_iff.mp hsmall
  have hsub : kept Y C h ⊆ unitSphere := fun _ hx => hY hx.1
  have hsep : (kept Y C h).Pairwise fun x y => (4/5)*h ≤ arcLength 1 x y := by
    intro x hx y hy hne
    have hl := chord_le_arc (hsub hx) (hsub hy)
    by_cases hxy : dist x y ≤ (8/5)*h
    · have he : ε ≤ 1/10 := min_le_right _ _
      have hu := mul_le_mul_of_nonneg_right he hp.le
      have hd := (hsites x hx.1 hx.2 y hy.1 hne hxy).1
      linarith
    · linarith
  obtain ⟨X, hn, hkeep⟩ := extend_net hp h1 hsub hsep
  have hfar : ∀ x ∈ X, far C h x → x ∈ kept Y C h :=
    fun _ hx hfx => far_kept hp h1 hn hkeep hcover hx hfx
  have hbad := bad_in_patch hp h1 hrδ (show ε ≤ δ/2 from min_le_left _ _) hn hfar hsites
  have hcard := count_in_patches (hpack X h hp h1 hn) hbad
  have hreal : ((bad δ h (shortPairs h X)).card : ℝ) ≤ (C.card : ℝ)*M := by
    unfold M
    exact_mod_cast hcard
  refine ⟨h, X, hp, hhr, hn, ?_⟩
  calc
    _ ≤ (C.card : ℝ)*M*h := mul_le_mul_of_nonneg_right hreal hp.le
    _ = (C.card : ℝ)*h*M := by ring
    _ < b := (lt_div_iff₀ hm).mp hc

end
end KestrelSeam
end

/- FlintCover -/
section
namespace KestrelSeam
open scoped Classical
noncomputable section

theorem coverInterval (a b : ℝ) (hab : a ≤ b) (h : ℝ) (hh : 0 < h) :
    ∃ C : Finset ℂ, (C.card : ℝ)*h ≤ b-a+h ∧
      ∀ z : ℂ, z.im = 0 → a ≤ z.re → z.re ≤ b → ∃ c ∈ C, dist z c ≤ h := by
  let n := ⌊(b-a)/h⌋₊
  let f : ℕ → ℂ := fun i => ((a + i*h : ℝ) : ℂ)
  refine ⟨(Finset.range (n+1)).image f,?_,?_⟩
  · have hcard : ((Finset.range (n+1)).image f).card ≤ n+1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    have hn : (n : ℝ) * h ≤ b-a :=
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le))
    have hbound : (((Finset.range (n+1)).image f).card : ℝ) ≤ (n : ℝ)+1 := by
      exact_mod_cast hcard
    linarith only [hn,mul_le_mul_of_nonneg_right hbound hh.le]
  · intro z him hlo hhi
    let i := ⌊(z.re-a)/h⌋₊
    have hi : i ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hhi a) hh.le)
    have hmem : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    refine ⟨f i,Finset.mem_image_of_mem _ hmem,?_⟩
    have h₁ : (i : ℝ)*h ≤ z.re-a :=
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo) hh.le))
    have h₂ : z.re-a < ((i : ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
    have hdist : dist z (f i) = |z.re-(a+i*h)| := by
      change dist z ((a+i*h : ℝ) : ℂ) = _
      conv_lhs => lhs; rw [← he]
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hdist, abs_le]
    constructor <;> linarith

theorem coverCost : CoverCost := by
  intro A a hc
  induction hc with
  | empty =>
    refine ⟨0, le_rfl, fun h _ => ⟨∅, ?_, ?_⟩⟩ <;> simp
  | axis =>
    refine ⟨1,zero_le_one,?_⟩
    intro h hh
    obtain ⟨C,hc,hp⟩ := coverInterval (-2) 2 (by norm_num) h hh
    refine ⟨C,by linarith,?_⟩
    intro z hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz.2
    exact hp z hz.1 hlo hhi
  | interval a b hab =>
    refine ⟨1,zero_le_one,?_⟩
    intro h hh
    obtain ⟨C,hc,hp⟩ := coverInterval a b hab h hh
    exact ⟨C,by simpa using hc,fun z hz => hp z hz.1 hz.2.1 hz.2.2⟩
  | raise _ hs he ih =>
    obtain ⟨J,hJ,k⟩ := ih
    refine ⟨J,hJ,?_⟩
    intro h hh
    obtain ⟨C,hc,hp⟩ := k h hh
    exact ⟨C,by linarith,fun z hz => hp z (hs hz)⟩
  | both _ _ left right =>
    obtain ⟨J,hJ,k⟩ := left
    obtain ⟨L,hL,l⟩ := right
    refine ⟨J+L,add_nonneg hJ hL,?_⟩
    intro h hh
    obtain ⟨C,hc,hp⟩ := k h hh
    obtain ⟨S,hs,hq⟩ := l h hh
    have hcard : ((C ∪ S).card : ℝ) ≤ (C.card : ℝ) + S.card := by
      exact_mod_cast Finset.card_union_le C S
    refine ⟨C ∪ S, by linarith only [hc,hs,mul_le_mul_of_nonneg_right hcard hh.le],?_⟩
    intro z hz
    rcases hz with hz | hz
    · obtain ⟨c,hc,hd⟩ := hp z hz
      exact ⟨c,Finset.mem_union_left _ hc,hd⟩
    · obtain ⟨c,hc,hd⟩ := hq z hz
      exact ⟨c,Finset.mem_union_right _ hc,hd⟩
  | @move A a _ u v hu ih =>
    obtain ⟨J,hJ,k⟩ := ih
    refine ⟨J,hJ,?_⟩
    intro h hh
    have hn := norm_pos_iff.mpr hu
    obtain ⟨C,hc,hp⟩ := k (h/‖u‖) (div_pos hh hn)
    let T := sim u v hu
    refine ⟨C.image T,?_,?_⟩
    · have hcard : ((C.image T).card : ℝ) ≤ C.card := by exact_mod_cast Finset.card_image_le
      refine (mul_le_mul_of_nonneg_right hcard hh.le).trans ?_
      have hx := mul_le_mul_of_nonneg_left hc hn.le
      have he : ‖u‖ * (h / ‖u‖) = h := mul_div_cancel₀ _ hn.ne'
      linarith only [hx,congrArg (fun t => (C.card : ℝ)*t) he,congrArg (fun t => J*t) he]
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨c,hm,hd⟩ := hp z hz
      refine ⟨T c,Finset.mem_image_of_mem _ hm,?_⟩
      rw [show T = sim u v hu from rfl, sim_dist, mul_comm]
      exact (le_div_iff₀ hn).mp hd

end
end KestrelSeam
end

/- FlintBridge -/
section
namespace KestrelSeam
open OMA.S_mo_391508

/-- Independent check of all team interfaces downstream of LocalSupply. -/
theorem refutation_of_local (U : LocalSupply) : ¬ OriginalAssertion :=
  combine (mesh_of_sites (sphere_of_planar (planar_of_local latticeFacts coverCost U)))
    hullCompletion seamCalibration

end KestrelSeam
end

/- SeamScales -/
section
namespace KestrelSeam
noncomputable section
def ScaleSupply : Prop :=
  ∀ q K : ℝ, 0 < q → q < 1 → 1 < K → 1 < K*q →
    ∃ (s : ℂ → ℝ) (d : ℝ), 0 < d ∧ (∀ z, 0 < s z) ∧
     ∀ z w : ℂ, dist z w < d →
       (s z = s w ∨ s z = q*s w ∨ s w = q*s z) ∧
       s w ≤ K*conformal z ∧ conformal z ≤ K*s w

end
end KestrelSeam
end

/- SeamScale -/
section
namespace KestrelSeam
noncomputable section

/-- Multiplicative variation of the stereographic factor,
uniform on the entire plane. -/
theorem near_conformal {Q : ℝ} (h0 : 0 < Q) (h1 : Q < 1)
    {x y : ℂ} (h : dist x y ≤ (1-Q)/3) :
    Q * conformal x ≤ conformal y := by
  let d := (1-Q)/3
  have hd : 0 < d := by unfold d; linarith
  have hd1 : d ≤ 1 := by unfold d; linarith
  have hn : ‖y‖ ≤ ‖x‖ + d := by
    have htr := dist_triangle y x (0 : ℂ)
    rw [dist_zero_right, dist_zero_right, add_comm] at htr
    have := htr
    rw [dist_comm y x] at this
    exact this.trans (add_le_add_right h _)
  have he : 1 + ‖y‖^2 ≤ (1+2*d)*(1+‖x‖^2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg y) hn 2
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hd1 hd.le,
      mul_nonneg hd.le (sq_nonneg (‖x‖-1)), mul_nonneg hd.le (sq_nonneg ‖x‖)]
  have hq : Q * (1+2*d) ≤ 1 := by
    have hqd := mul_le_mul_of_nonneg_right h1.le hd.le
    have hx : 3*d = 1-Q := by unfold d; ring
    linarith
  have ht : Q * (1+‖y‖^2) ≤ 1+‖x‖^2 := by
    refine (mul_le_mul_of_nonneg_left he h0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hq
  unfold conformal
  field_simp
  linarith only [ht]

theorem scale_prev (Q : ℝ) (h0 : 0 < Q) (n : ℤ) :
    Q * (Q⁻¹ ^ (n+1)) = Q⁻¹ ^ n := by
  rw [zpow_add₀ (inv_ne_zero h0.ne'), zpow_one, mul_comm (Q⁻¹ ^ n),
    ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]

theorem quantizeScale (Q : ℝ) (h0 : 0 < Q) (h1 : Q < 1) :
    ∃ (d : ℝ) (s : ℂ → ℝ), 0 < d ∧
    (∀ z, 0 < s z ∧ conformal z ≤ s z ∧ Q*s z ≤ conformal z) ∧
    ∀ x y, dist x y ≤ d →
      (s x = s y ∨ s x = Q*s y ∨ s y = Q*s x) ∧
      Q*conformal x ≤ s y ∧ Q^2*s y ≤ conformal x := by
  have hq := (one_lt_inv₀ h0).mpr h1
  have hm : ∀ z : ℂ, ∃ n : ℤ, Q⁻¹ ^ n < conformal z ∧ conformal z ≤ Q⁻¹ ^ (n+1) :=
    fun z => exists_mem_Ioc_zpow (show 0 < conformal z by unfold conformal; positivity) hq
  choose n hn using hm
  let s := fun z => Q⁻¹ ^ (n z + 1)
  have hlt : ∀ z, Q*s z < conformal z := by
    intro z
    dsimp only [s]
    rw [scale_prev Q h0]
    exact (hn z).1
  have hle : ∀ z, conformal z ≤ s z := fun z => (hn z).2
  have hclose : ∀ x y : ℂ, dist x y ≤ (1-Q)/3 → n x ≤ n y+1 := by
    intro x y h
    have hlt' : Q * (Q⁻¹ ^ n x) < Q * (Q⁻¹ ^ (n y + 1 + 1)) := by
      rw [scale_prev Q h0 (n y + 1)]
      exact (mul_lt_mul_of_pos_left (hn x).1 h0).trans_le
        ((near_conformal h0 h1 h).trans (hle y))
    by_contra! hn'
    have e : n y + 1 + 1 ≤ n x := by omega
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le e) h0.le)) hlt'
  refine ⟨(1-Q)/3, s, by linarith, fun z => ⟨?_, hle z, (hlt z).le⟩, ?_⟩
  · unfold s; positivity
  intro x y h
  have hyx : dist y x ≤ (1-Q)/3 := (dist_comm y x).le.trans h
  refine ⟨?_, (near_conformal h0 h1 h).trans (hle y), ?_⟩
  · have hx := hclose x y h
    have hy := hclose y x hyx
    have he : n x = n y ∨ n x + 1 = n y ∨ n y + 1 = n x := by omega
    dsimp only [s]
    rw [scale_prev Q h0, scale_prev Q h0]
    rcases he with he | he | he
    · left; rw [he]
    · right; left; rw [he]
    · right; right; rw [he]
  · rw [sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hlt y).le h0.le).trans (near_conformal h0 h1 hyx)


theorem scaleSupply : ScaleSupply := by
  intro q K hq hq1 hK hKq
  obtain ⟨s0, s, hs0, hs, hclose⟩ := quantizeScale q hq hq1
  have hKp : 0 < K := by linarith
  have hKqp := mul_pos hKp hq
  have hi : (K*q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hKq
  refine ⟨s, min s0 ((1-(K*q)⁻¹)/3), lt_min hs0 (by linarith), fun z => (hs z).1, ?_⟩
  intro z w h
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h
  obtain ⟨hstep,hlo,_⟩ := hclose z w ha.le
  refine ⟨hstep,?_,?_⟩
  · have hnear := near_conformal (inv_pos.mpr hKqp) hi ((dist_comm w z).le.trans hb.le)
    have hw := (hs w).2.2.trans ((inv_mul_le_iff₀ hKqp).mp hnear)
    apply le_of_mul_le_mul_left _ hq
    convert hw using 1
    ring
  · have hz : 0 < conformal z := by unfold conformal; positivity
    linarith only [mul_le_mul_of_nonneg_left hlo hKp.le, mul_lt_mul_of_pos_right hKq hz]

end
end KestrelSeam
end

/- SeamGrid -/
section
namespace KestrelSeam
noncomputable section

def SquareGrid : Prop :=
  ∀ R d : ℝ, 1 ≤ R → 0 < d →
    ∃ (ι : Type) (I : Finset ι) (u v A B : ι → ℂ) (owner : ℂ → ℂ)
      (nz : ∀ i, u i ≠ 0),
     (∀ i ∈ I, 10*‖u i‖ < d) ∧
     (∀ i ∈ I, dist (A i) (B i) < d) ∧
     (∀ z : ℂ, ‖z‖ ≤ R → dist z (owner z) < d) ∧
     (∀ i ∈ I, ∀ z ∈ D,
       owner (sim (u i) (v i) (nz i) z) = A i ∨ owner (sim (u i) (v i) (nz i) z) = B i) ∧
     (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
       ∀ z ∈ sim (u i) (v i) (nz i) '' D, z ∉ sim (u j) (v j) (nz j) '' D) ∧
     (∀ T : Set ℂ, IsPreconnected T → (∀ z ∈ T, ‖z‖ ≤ R) →
       (∀ i ∈ I, ∀ z ∈ spine, sim (u i) (v i) (nz i) z ∉ T) →
       ∀ x ∈ T, ∀ y ∈ T, owner x = owner y)

end
end KestrelSeam
end

/- SableGrid -/
section
namespace KestrelSeam.Grid
noncomputable section
open Set

/-- Coordinates here are divided by the grid side. -/
def along (m n : ℤ) (x y : ℝ) : Prop :=
  |x - (m + 1/2 : ℝ)| + 4 * |y - n| < 1/2

lemma main_coord {m n : ℤ} {x y : ℝ} (h : along m n x y) : ⌊x⌋ = m := by
  unfold along at h
  rw [Int.floor_eq_iff]
  constructor <;> linarith only [h,abs_nonneg (y-n),le_abs_self (x-(m+1/2 : ℝ)),
    neg_le_abs (x-(m+1/2 : ℝ))]

lemma cross_coord {m n : ℤ} {x y : ℝ} (h : along m n x y) :
    ⌊y⌋ = n ∨ ⌊y⌋ = n-1 := by
  unfold along at h
  rcases le_or_gt (n:ℝ) y with hy|hy
  · left
    exact Int.floor_eq_iff.mpr ⟨hy,by linarith only [h,abs_nonneg (x-(m+1/2:ℝ)),le_abs_self (y-n)]⟩
  · right
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith only [h,hy,abs_nonneg (x-(m+1/2:ℝ)),neg_le_abs (y-n)]

lemma parallel {m n i j : ℤ} {x y : ℝ} (h : along m n x y) (k : along i j x y) :
    m = i ∧ n = j := by
  refine ⟨(main_coord h).symm.trans (main_coord k), ?_⟩
  unfold along at *
  have h1 : (n:ℝ) < (j:ℝ) + 1 := by
    linarith only [h,k,abs_nonneg (x-(m+1/2:ℝ)),abs_nonneg (x-(i+1/2:ℝ)),
      neg_le_abs (y-n),le_abs_self (y-j)]
  have h2 : (j:ℝ) < (n:ℝ) + 1 := by
    linarith only [h,k,abs_nonneg (x-(m+1/2:ℝ)),abs_nonneg (x-(i+1/2:ℝ)),
      le_abs_self (y-n),neg_le_abs (y-j)]
  have h3 : n < j+1 := by exact_mod_cast h1
  have h4 : j < n+1 := by exact_mod_cast h2
  omega

lemma taper {m n : ℤ} {x y : ℝ} (h : along m n x y) (j : ℤ) :
    4 * |y - n| < |x - j| := by
  unfold along at h
  by_cases e : j ≤ m
  · have e' : (j:ℝ) ≤ m := by exact_mod_cast e
    linarith only [h,e',neg_le_abs (x-(m+1/2:ℝ)),le_abs_self (x-j)]
  · have e' : (m:ℝ)+1 ≤ j := by exact_mod_cast (show m+1 ≤ j by omega)
    linarith only [h,e',le_abs_self (x-(m+1/2:ℝ)),neg_le_abs (x-j)]

lemma transverse {m n i j : ℤ} {x y : ℝ} (h : along m n x y) (k : along i j y x) :
    False := by
  linarith only [taper h j,taper k n,abs_nonneg (x-j)]

abbrev Edge := Bool × ℤ × ℤ
def pt (h x y : ℝ) : ℂ := ⟨h*x,h*y⟩
def rx (h : ℝ) (z : ℂ) : ℝ := z.re/h
def ry (h : ℝ) (z : ℂ) : ℝ := z.im/h
def owner (h : ℝ) (z : ℂ) : ℂ := pt h ⌊rx h z⌋ ⌊ry h z⌋
def u (h : ℝ) (i : Edge) : ℂ :=
  if i.1 then ((h/4:ℝ):ℂ)*Complex.I else ((h/4:ℝ):ℂ)
def v (h : ℝ) (i : Edge) : ℂ :=
  if i.1 then pt h i.2.1 (i.2.2+1/2 : ℝ) else pt h (i.2.1+1/2 : ℝ) i.2.2
def A (h : ℝ) (i : Edge) : ℂ := pt h i.2.1 i.2.2
def B (h : ℝ) (i : Edge) : ℂ :=
  if i.1 then pt h (i.2.1-1 : ℝ) i.2.2 else pt h i.2.1 (i.2.2-1 : ℝ)

variable {h : ℝ}
lemma normU (hp : 0 < h) (i : Edge) : ‖u h i‖ = h/4 := by
  unfold u
  split <;> simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

lemma nz (hp : 0 < h) (i : Edge) : u h i ≠ 0 := by
  intro e
  have hn := normU hp i
  rw [e,norm_zero] at hn
  linarith

lemma centers (hp : 0 < h) (i : Edge) : dist (A h i) (B h i) ≤ h := by
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  unfold A B
  split <;> simp only [pt,Complex.sub_re,Complex.sub_im, sub_self,abs_zero,
    zero_add,add_zero,show ∀ x : ℝ, h*x-h*(x-1)=h from fun x => by ring,abs_of_pos hp] <;> exact le_rfl

lemma close (hp : 0 < h) (z : ℂ) : dist z (owner h z) < 2*h := by
  have aux (x : ℝ) : |x - h*⌊x/h⌋| < h := by
    have h1 := (le_div_iff₀ hp).mp (Int.floor_le (x/h))
    have h2 := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/h))
    rw [abs_lt]
    constructor <;> linarith
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  simp only [owner,pt,rx,ry,Complex.sub_re,Complex.sub_im]
  linarith only [aux z.re,aux z.im]

def edgeMap (hp : 0 < h) (i : Edge) := sim (u h i) (v h i) (nz hp i)

lemma hor (hp : 0 < h) (m n : ℤ) (z : ℂ) :
    rx h (edgeMap hp (false,m,n) z) = (m:ℝ)+1/2+z.re/4 ∧
    ry h (edgeMap hp (false,m,n) z) = (n:ℝ)+z.im/4 := by
  simp [edgeMap, sim_apply,rx,ry,u,v,pt]
  constructor <;> field_simp

lemma ver (hp : 0 < h) (m n : ℤ) (z : ℂ) :
    rx h (edgeMap hp (true,m,n) z) = (m:ℝ)-z.im/4 ∧
    ry h (edgeMap hp (true,m,n) z) = (n:ℝ)+1/2+z.re/4 := by
  simp [edgeMap, sim_apply,rx,ry,u,v,pt]
  constructor <;> field_simp
  ring

end
end KestrelSeam.Grid


namespace KestrelSeam.Grid
noncomputable section
open Set
variable {h : ℝ}

lemma along_hor (hp : 0 < h) {m n : ℤ} {w : ℂ}
    (hw : w ∈ edgeMap hp (false,m,n) '' D) : along m n (rx h w) (ry h w) := by
  obtain ⟨z,hz,rfl⟩ := hw
  change |z.re| + 4*|z.im| < 2 at hz
  rw [along,(hor hp m n z).1,(hor hp m n z).2]
  simp only [add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith

lemma along_ver (hp : 0 < h) {m n : ℤ} {w : ℂ}
    (hw : w ∈ edgeMap hp (true,m,n) '' D) : along n m (ry h w) (rx h w) := by
  obtain ⟨z,hz,rfl⟩ := hw
  change |z.re| + 4*|z.im| < 2 at hz
  rw [along,(ver hp m n z).1,(ver hp m n z).2]
  rw [add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,abs_neg]
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith

lemma endpoints (hp : 0 < h) (i : Edge) (z : ℂ) (hz : z ∈ D) :
    owner h (edgeMap hp i z) = A h i ∨ owner h (edgeMap hp i z) = B h i := by
  rcases i with ⟨_|_,m,n⟩
  · have a := along_hor hp (m:=m) (n:=n) (mem_image_of_mem _ hz)
    rcases cross_coord a with e|e
    · left; simp only [owner,main_coord a,e,A]
    · right; simp [owner,main_coord a,e,B]
  · have a := along_ver hp (m:=m) (n:=n) (mem_image_of_mem _ hz)
    rcases cross_coord a with e|e
    · left; simp only [owner,main_coord a,e,A]
    · right; simp [owner,main_coord a,e,B]

lemma separate (hp : 0 < h) (i j : Edge) (hne : i ≠ j)
    (z : ℂ) (hi : z ∈ edgeMap hp i '' D) (hj : z ∈ edgeMap hp j '' D) : False := by
  rcases i with ⟨_|_,m,n⟩ <;> rcases j with ⟨_|_,k,l⟩
  · obtain ⟨rfl,rfl⟩ := parallel (along_hor hp hi) (along_hor hp hj)
    exact hne rfl
  · exact transverse (along_hor hp hi) (along_ver hp hj)
  · exact transverse (along_hor hp hj) (along_ver hp hi)
  · obtain ⟨rfl,rfl⟩ := parallel (along_ver hp hi) (along_ver hp hj)
    exact hne rfl

end
end KestrelSeam.Grid

namespace KestrelSeam.Grid
noncomputable section
open Set
variable {h R : ℝ}

def ks (R h : ℝ) : Finset ℤ := Finset.Icc ⌊-R/h⌋ ⌊R/h⌋
def gridEdges (R h : ℝ) : Finset Edge := Finset.univ ×ˢ (ks R h ×ˢ ks R h)

lemma memKs (hp : 0 < h) {r : ℝ} (hr : |r| ≤ R) : ⌊r/h⌋ ∈ ks R h := by
  rw [ks,Finset.mem_Icc]
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hr).1 hp.le),
    Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hr).2 hp.le)⟩

lemma memEdges (hp : 0 < h) (b : Bool) {z : ℂ} (hz : ‖z‖ ≤ R) :
    (b,⌊rx h z⌋,⌊ry h z⌋) ∈ gridEdges R h := by
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨?_,?_⟩⟩
  · exact memKs hp ((Complex.abs_re_le_norm z).trans hz)
  · exact memKs hp ((Complex.abs_im_le_norm z).trans hz)

lemma recover (hp : 0 < h) {x y : ℂ} (e : rx h x = rx h y) (d : ry h x = ry h y) :
    x = y := by
  apply Complex.ext
  · exact (div_left_inj' hp.ne').mp e
  · exact (div_left_inj' hp.ne').mp d

lemma part (x : ℝ) : (⟨4*(x-⌊x⌋-1/2),0⟩ : ℂ) ∈ spine := by
  refine ⟨rfl,?_⟩
  change |4*(x-⌊x⌋-1/2)| ≤ 2
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

lemma hit_hor (hp : 0 < h) (z : ℂ) (he : ry h z = ↑⌊ry h z⌋) :
    ∃ w ∈ spine, edgeMap hp (false,⌊rx h z⌋,⌊ry h z⌋) w = z := by
  refine ⟨_,part (rx h z),recover hp ?_ ?_⟩
  · rw [(hor hp _ _ _).1]
    dsimp only
    ring
  · rw [(hor hp _ _ _).2]
    simpa using he.symm

lemma hit_ver (hp : 0 < h) (z : ℂ) (he : rx h z = ↑⌊rx h z⌋) :
    ∃ w ∈ spine, edgeMap hp (true,⌊rx h z⌋,⌊ry h z⌋) w = z := by
  refine ⟨_,part (ry h z),recover hp ?_ ?_⟩
  · rw [(ver hp _ _ _).1]
    simpa using he.symm
  · rw [(ver hp _ _ _).2]
    dsimp only
    ring

lemma constant_tile {T : Set ℂ} (ht : IsPreconnected T) {f : ℂ → ℝ} (hf : Continuous f)
    (avoid : ∀ z ∈ T, f z ≠ ↑⌊f z⌋) (x : ℂ) (hx : x ∈ T) (y : ℂ) (hy : y ∈ T) :
    ⌊f x⌋ = ⌊f y⌋ := by
  have h : ∀ a ∈ T, ∀ b ∈ T, ¬ ⌊f a⌋ < ⌊f b⌋ := by
    intro a ha b hb lt
    have ha' := (Int.floor_lt.mp lt).le
    have hb' := Int.floor_le (f b)
    obtain ⟨z,hz,e⟩ := ht.intermediate_value ha hb hf.continuousOn
      (show (↑⌊f b⌋ : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha',hb'⟩)
    apply avoid z hz
    rw [e, Int.floor_intCast]
  exact le_antisymm (not_lt.mp (h y hy x hx)) (not_lt.mp (h x hx y hy))

lemma constant_owner (hp : 0 < h) (T : Set ℂ) (ht : IsPreconnected T)
    (hb : ∀ z ∈ T, ‖z‖ ≤ R)
    (avoid : ∀ i ∈ gridEdges R h, ∀ z ∈ spine, edgeMap hp i z ∉ T)
    (x : ℂ) (hx : x ∈ T) (y : ℂ) (hy : y ∈ T) : owner h x = owner h y := by
  have a : ∀ z ∈ T, rx h z ≠ ↑⌊rx h z⌋ := by
    intro z hz he
    obtain ⟨w,hw,e⟩ := hit_ver hp z he
    exact avoid _ (memEdges hp true (hb z hz)) w hw (e.symm ▸ hz)
  have b : ∀ z ∈ T, ry h z ≠ ↑⌊ry h z⌋ := by
    intro z hz he
    obtain ⟨w,hw,e⟩ := hit_hor hp z he
    exact avoid _ (memEdges hp false (hb z hz)) w hw (e.symm ▸ hz)
  have ex := constant_tile ht (show Continuous (rx h) from Complex.continuous_re.div_const _) a x hx y hy
  have ey := constant_tile ht (show Continuous (ry h) from Complex.continuous_im.div_const _) b x hx y hy
  rw [owner,owner,ex,ey]

end
end KestrelSeam.Grid

namespace KestrelSeam
open Grid

/-- Use squares of side d/4 with the floor convention on their four sides.
Each edge carries a diamond whose horizontal-to-vertical aspect ratio is four. -/
theorem squareGrid : SquareGrid := by
  intro R d _ hd
  let h : ℝ := d/4
  have hp : 0 < h := by unfold h;positivity
  refine ⟨Edge,gridEdges R h,u h,v h,A h,B h,owner h,nz hp,?_,?_,?_,?_,?_,?_⟩
  · intro i _
    rw [normU hp]
    unfold h
    linarith
  · intro i _
    exact lt_of_le_of_lt (centers hp i) (by unfold h;linarith)
  · intro z _
    exact (Grid.close hp z).trans (by unfold h;linarith)
  · intro i _ z hz
    exact endpoints hp i z hz
  · intro i _ j _ ne z hi hj
    exact separate hp i j ne z hi hj
  · exact constant_owner hp

end KestrelSeam
end

/- SeamPatch -/
section
namespace KestrelSeam
noncomputable section

def Patch (K L : ℝ) (a c b d : ℂ) : Prop :=
  ∃ (E : Set ℂ) (H : ℂ ≃ₜ ℂ) (ρ η : ℝ), Cost E L ∧ FixedOff D H ∧
    0 < ρ ∧ 0 < η ∧ ∀ h : ℝ, 0 < h → h < η →
      ∃ F : ℂ ≃ₜ ℂ, Control K F ∧ FixedOff D F ∧
        ∀ z : ℂ, H z ∈ spine → z ∉ E →
          ∀ w : ℂ, dist w z < ρ → w ∈ D ∧
             (cell h (c+a*w) ↔ cell h (d+b*F w))

def MatchingLeaf : Prop :=
  ∀ (K L : ℝ) (a c b d : ℂ), 1 < K → 0 < L → a ≠ 0 →
    (b = a ∨ b = turn (Real.pi/3)*a) → Patch K L a c b d

end
end KestrelSeam
end

/- SeamEdge -/
section
namespace KestrelSeam
noncomputable section

def EdgeSupply : Prop :=
  ∀ K : ℝ, 1 < K → ∃ q : ℝ, 0 < q ∧ q < 1 ∧ 1 < K*q ∧
    ∀ (a b : ℝ), 0 < a → 0 < b → (a = b ∨ a = q*b ∨ b = q*a) →
    ∀ (u v : ℂ), u ≠ 0 → ∀ L : ℝ, 0 < L →
      Patch K L (a*u) (a*v) (b*u) (b*v) ∨ Patch K L (b*u) (b*v) (a*u) (a*v)

end
end KestrelSeam
end

/- LocalEdgeDefs -/
section
namespace KestrelSeam
noncomputable section

def WorldPatch (K l : ℝ) (U V : Set ℂ) (a b : ℝ) : Prop :=
  ∃ (E : Set ℂ) (H : ℂ ≃ₜ ℂ) (ρ η : ℝ), Cost E l ∧ FixedOff U H ∧
    0 < ρ ∧ 0 < η ∧ ∀ h : ℝ, 0 < h → h < η →
      ∃ F G : ℂ ≃ₜ ℂ, Control K F ∧ Control K G ∧ FixedOff U F ∧ FixedOff U G ∧
        ∀ z : ℂ, H z ∈ V → z ∉ E →
          ∀ w : ℂ, dist w z < ρ → w ∈ U ∧
             (cell h ((a:ℂ) * F w) ↔ cell h ((b:ℂ) * G w))

end
end KestrelSeam
end

/- SableInstallSig -/
section
namespace KestrelSeam
noncomputable section

def WorldInstall : Prop :=
  ∀ {ι : Type} (I : Finset ι) (U V : ι → Set ℂ) (A B : ι → ℂ) (s : ℂ → ℝ)
    (K b : ℝ), 1 ≤ K → 0 < b →
    (∀ i ∈ I, IsOpen (U i)) →
    (∀ i ∈ I, V i ⊆ closure (U i)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ U i, x ∉ U j) →
    (∀ i ∈ I, ∀ l : ℝ, 0 < l → WorldPatch K l (U i) (V i) (s (A i)) (s (B i))) →
    ∃ (E : Set ℂ) (H : ℂ ≃ₜ ℂ) (ρ η : ℝ), Cost E b ∧
      (∀ z : ℂ, (∀ i ∈ I, z ∉ U i) → H z = z) ∧
      (∀ i ∈ I, ∀ z : ℂ, H z ∈ U i ↔ z ∈ U i) ∧
      0 < ρ ∧ 0 < η ∧ ∀ h : ℝ, 0 < h → h < η →
        ∃ W : ℂ → ℂ ≃ₜ ℂ, (∀ p, Control K (W p)) ∧
          ∀ i ∈ I, ∀ z : ℂ, H z ∈ V i → z ∉ E →
            ∀ w : ℂ, dist w z < ρ → w ∈ U i ∧
              (cell h ((s (A i) : ℂ) * W (A i) w) ↔ cell h ((s (B i) : ℂ) * W (B i) w))

end
end KestrelSeam
end

/- SableInstall -/
section
namespace KestrelSeam
open Set Finset
open scoped Classical
noncomputable section

namespace Assembly
variable {ι : Type} {I : Finset ι} {K : ℝ} {U : ι → Set ℂ}

lemma finite_budget {E : ι → Set ℂ} {l : ℝ} (h : ∀ i ∈ I, Cost (E i) l) :
    Cost (⋃ i ∈ I, E i) ((I.card:ℝ)*l) := by
  induction I using Finset.induction_on with
  | empty => simpa using Cost.empty
  | @insert a t ha ih =>
    have q := Cost.both (h a (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simpa only [Finset.set_biUnion_insert] using q

lemma tiny {r : ι → ℝ} (h : ∀ i ∈ I, 0 < r i) : ∃ a, 0 < a ∧ ∀ i ∈ I, a ≤ r i := by
  rcases I.eq_empty_or_nonempty with e|e
  · exact ⟨1,one_pos,by simp [e]⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image I r e
  exact ⟨r i,h i hi,hm⟩

lemma install_root {V : ι → Set ℂ} {f : ι → ℂ ≃ₜ ℂ}
    (hfix : ∀ i ∈ I, FixedOff (U i) (f i))
    (hcl : ∀ i ∈ I, V i ⊆ closure (U i))
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ U i, x ∉ U j) :
    ∃ H : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, (∀ i ∈ I, z ∉ U i) → H z = z) ∧
      (∀ i ∈ I, ∀ z : ℂ, H z ∈ U i ↔ z ∈ U i) ∧
      ∀ i ∈ I, ∀ z : ℂ, H z ∈ V i → f i z = H z := by
  obtain ⟨H,hout,hin,_⟩ := install I U f (Homeomorph.refl ℂ) hfix dis
  have eq : ∀ i ∈ I, ∀ x ∈ U i, H x = f i x := hin
  have inv : ∀ i ∈ I, Set.EqOn H.symm (f i).symm (U i) := by
    intro i hi z hz
    exact H.symm_apply_eq.mpr (by rw [eq i hi _ ((hfix i hi).reverse.inside hz),
      Homeomorph.apply_symm_apply])
  refine ⟨H,hout,?_,?_⟩
  · intro i hi z
    constructor
    · intro hz
      have e := inv i hi hz
      rw [Homeomorph.symm_apply_apply] at e
      exact e.symm ▸ (hfix i hi).reverse.inside hz
    · intro hz
      rw [eq i hi z hz]
      exact (hfix i hi).inside hz
  · intro i hi z hz
    have e := (inv i hi).closure H.symm.continuous (f i).symm.continuous (hcl i hi hz)
    rw [Homeomorph.symm_apply_apply] at e
    exact (congrArg (f i) e).trans ((f i).apply_symm_apply _)

lemma install_chart (hk : 1 ≤ K) (ho : ∀ i ∈ I, IsOpen (U i))
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ U i, x ∉ U j)
    (f : ι → ℂ ≃ₜ ℂ) (fix : ∀ i ∈ I, FixedOff (U i) (f i))
    (ctrl : ∀ i ∈ I, Control K (f i)) :
    ∃ W : ℂ ≃ₜ ℂ, Control K W ∧ ∀ i ∈ I, ∀ z ∈ U i, W z = f i z := by
  obtain ⟨W,_,he,hc⟩ := install I U f (Homeomorph.refl ℂ) fix dis
  refine ⟨W,hc K (id_control K hk) ho ?_,he⟩
  intro i hi x _ y _
  exact ⟨(ctrl i hi).1 x y,(ctrl i hi).back x y⟩

lemma install_family {A B : ι → ℂ} {s : ℂ → ℝ} {F G : ι → ℂ ≃ₜ ℂ} (h : ℝ)
    (hk : 1 ≤ K) (ho : ∀ i ∈ I, IsOpen (U i))
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ U i, x ∉ U j)
    (hf : ∀ i ∈ I, Control K (F i) ∧ Control K (G i) ∧ FixedOff (U i) (F i) ∧ FixedOff (U i) (G i)) :
    ∃ W : ℂ → ℂ ≃ₜ ℂ, (∀ p, Control K (W p)) ∧
      ∀ i ∈ I, ∀ w ∈ U i, (cell h ((s (A i):ℂ)* F i w) ↔ cell h ((s (B i):ℂ)* G i w)) →
        (cell h ((s (A i):ℂ)* W (A i) w) ↔ cell h ((s (B i):ℂ)* W (B i) w)) := by
  let P (p : ℂ) (i : ι) := if p = A i then F i else G i
  have hp (p : ℂ) : ∃ W : ℂ ≃ₜ ℂ, Control K W ∧ ∀ i ∈ I, ∀ z ∈ U i, W z = P p i z := by
    apply install_chart hk ho dis
    · intro i hi
      unfold P
      split
      · exact (hf i hi).2.2.1
      · exact (hf i hi).2.2.2
    · intro i hi
      unfold P
      split
      · exact (hf i hi).1
      · exact (hf i hi).2.1
  choose W hw using hp
  refine ⟨W,fun p => (hw p).1,?_⟩
  intro i hi w hw' hm
  by_cases e : B i = A i
  · rw [e]
  rw [(hw (A i)).2 i hi w hw',(hw (B i)).2 i hi w hw']
  simpa only [P,if_pos rfl,if_neg e] using hm

end Assembly
open Assembly

/-- Install all patches at once, using a common positive matching radius and
a common upper threshold for the mesh size. The same assembled chart serves
every occurrence of a given owner. -/
theorem worldInstall : WorldInstall := by
  intro ι I U V A B s K b hk hb ho hcl dis patches
  let l := b / ((I.card:ℝ)+1)
  have hl : 0 < l := by unfold l; positivity
  have hsum : (I.card:ℝ)*l ≤ b := by
    have h : ((I.card:ℝ)+1)*l = b := by
      unfold l
      field_simp
    linarith
  have he := fun i hi => patches i hi l hl
  unfold WorldPatch at he
  choose! E H ρ η hp using he
  obtain ⟨g,hgo,hgi,hge⟩ := install_root (fun i hi => (hp i hi).2.1) hcl dis
  obtain ⟨r,hr,hr'⟩ := tiny (r := ρ) (I:=I) (fun i hi => (hp i hi).2.2.1)
  obtain ⟨t,ht,ht'⟩ := tiny (r := η) (I:=I) (fun i hi => (hp i hi).2.2.2.1)
  have hcost := finite_budget (I:=I) (E:=E) (fun i hi => (hp i hi).1)
  refine ⟨⋃ i ∈ I, E i,g,r,t,hcost.raise (Set.Subset.refl _) hsum,hgo,hgi,hr,ht,?_⟩
  intro h hpos hsmall
  have hfg := fun i hi => (hp i hi).2.2.2.2 h hpos (hsmall.trans_le (ht' i hi))
  choose! F G hf using hfg
  obtain ⟨W,hw,agree⟩ := install_family (A:=A) (B:=B) (s:=s) (F:=F) (G:=G) h hk ho dis
    (fun i hi => ⟨(hf i hi).1,(hf i hi).2.1,(hf i hi).2.2.1,(hf i hi).2.2.2.1⟩)
  refine ⟨W,hw,?_⟩
  intro i hi z hz hn w hw'
  have hz' : H i z ∈ V i := by rw [hge i hi z hz];exact hz
  have hn' : z ∉ E i := fun e => hn (Set.mem_biUnion hi e)
  obtain ⟨hU,hmatch⟩ := (hf i hi).2.2.2.2 z hz' hn' w (hw'.trans_le (hr' i hi))
  exact ⟨hU,agree i hi w hU hmatch⟩

end
end KestrelSeam
end

/- Tilt -/
section
namespace KestrelSeam
open Arm Set
noncomputable section

theorem arm_bend {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    (i : Arm) {z : ℂ} (hz : z ∈ D) :
    Tent.bend t (ch t i z) = ch (-t) i z := by
  have m := (inner ht ht' i hz).1
  cases i with
  | up =>
    obtain ⟨a,b⟩ := (sectors hz).1
    rw [up_apply,up_apply]
    exact Tent.rigid ht ht' ⟨a.le,b.le⟩ (Or.inr rfl)
  | down =>
    obtain ⟨a,b⟩ := (sectors hz).2
    rw [down_apply,down_apply]
    exact Tent.rigid ht ht' ⟨a.le,b.le⟩ (Or.inl rfl)
  | west =>
    change _ ∈ Ioo _ _ at m
    rw [Tent.bend_fixed _ _ (Or.inl (by linarith [m.2,neg_le_abs (ch t west z).re]))]
    rfl
  | east =>
    change _ ∈ Ioo _ _ at m
    rw [Tent.bend_fixed _ _ (Or.inl (by linarith [m.1,le_abs_self (ch t east z).re]))]
    rfl

theorem interpol (u t : ℝ) (i : Arm) (z : ℂ) :
    ch t i z + u • (ch (-t) i z - ch t i z) = ch ((1-2*u)*t) i z := by
  cases i <;> apply Complex.ext <;>
    simp [ch_apply,center,slope,Complex.real_smul] <;> ring

def Pattern (K t r : ℝ) (F : ℂ ≃ₜ ℂ) : Prop :=
  Control K F ∧ FixedOff D F ∧ ∀ i : Arm, ∀ z ∈ D, F (ch t i z) = ch r i z

theorem tilted {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/60) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ F : ℂ ≃ₜ ℂ, Pattern (1+60*t) t ((1-2*u)*t) F := by
  have aux : Sized (30*t) (fun z => u • Tent.disp t z) := by
    intro x y
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu,dist_eq_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans
      (Tent.disp_norm ht (by linarith) x y)
  obtain ⟨F,hF,hctrl⟩ := perturb (by linarith) (by linarith) aux
  rw [show 1+2*(30*t)=1+60*t by ring] at hctrl
  refine ⟨F,hctrl,?_,?_⟩
  · intro z h
    have hf := Tent.bend_fixed t z (Or.inr (le_of_not_gt h))
    unfold Tent.bend at hf
    have a : Tent.disp t z = 0 := add_left_cancel (hf.trans (add_zero z).symm)
    rw [hF,a,smul_zero,add_zero]
  · intro i z hz
    have a := arm_bend ht (by linarith) i hz
    have e : Tent.disp t (ch t i z) = ch (-t) i z - ch t i z := by
      unfold Tent.bend at a
      rw [← a,add_sub_cancel_left]
    rw [hF,e,interpol]

theorem patterns {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/60) :
    (∃ F : ℂ ≃ₜ ℂ, Pattern (1+60*t) t (-t) F) ∧
    (∃ H : ℂ ≃ₜ ℂ, Pattern (1+60*t) t 0 H) := by
  constructor
  · simpa only [show (1-2*1)*t = -t by ring] using
      tilted ht ht' (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  · simpa only [show (1-2*(1/2))*t = 0 by ring] using
      tilted ht ht' (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
end
end KestrelSeam
end

/- Spine -/
section
namespace KestrelSeam
open Set Arm
noncomputable section

theorem spine_left {z : ℂ} (hz : z ∈ spine) (hn : z ∉ D) : |z.re| = 2 := by
  obtain ⟨h,u⟩ := hz
  change ¬ |z.re| + 4 * |z.im| < 2 at hn
  rw [h,abs_zero,mul_zero,add_zero] at hn
  exact le_antisymm u (not_lt.mp hn)

theorem spine_partition {z : ℂ} (hz : z ∈ spine) : ∃ i : Arm, ∃ x ∈ spine, ch 0 i x = z := by
  obtain ⟨h,u⟩ := hz
  have b := abs_le.mp u
  have step : ∀ i : Arm, |z.re - (center 0 i).re| ≤ 1/2 →
      ∃ i : Arm, ∃ x ∈ spine, ch 0 i x = z := by
    intro i hi
    refine ⟨i,⟨4*(z.re - (center 0 i).re),0⟩,⟨rfl,?_⟩,?_⟩
    · change |4*(z.re - (center 0 i).re)| ≤ 2
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      linarith
    · cases i <;> apply Complex.ext <;> simp [ch_apply,center,slope,h] <;> ring
  by_cases hu : z.re ≤ -1
  · apply step west
    simp only [center,abs_le]
    constructor <;> linarith
  by_cases hd : z.re ≤ 0
  · apply step up
    simp only [center,abs_le]
    constructor <;> linarith
  by_cases he : z.re ≤ 1
  · apply step down
    simp only [center,abs_le]
    constructor <;> linarith
  · apply step east
    simp only [center,abs_le]
    constructor <;> linarith
end
end KestrelSeam
end

/- Install -/
section
namespace KestrelSeam
open Set Arm
noncomputable section

theorem patch_trivial (K : ℝ) (hK : 1 ≤ K) (a c b d : ℂ) : Patch K 4 a c b d := by
  refine ⟨spine,Homeomorph.refl _,1,1,Cost.axis, fun _ _ => rfl,zero_lt_one,zero_lt_one,?_⟩
  intro h _ _
  exact ⟨Homeomorph.refl _,id_control K hK,fun _ _ => rfl,fun z hz hn => False.elim (hn hz)⟩

theorem patch_raise {K K' L L' : ℝ} {a c b d : ℂ}
    (p : Patch K L a c b d) (h : L ≤ L') (hk : K ≤ K') : Patch K' L' a c b d := by
  obtain ⟨E,H,ρ,η,cost,fixed,hρ,hη,run⟩ := p
  refine ⟨E,H,ρ,η,cost.raise (Set.Subset.refl _) h,fixed,hρ,hη,?_⟩
  intro t ht ht'
  obtain ⟨F,hF,off,hmatch⟩ := run t ht ht'
  exact ⟨F,hF.grow hk,off,hmatch⟩

theorem Pattern.spine_eq {t r K : ℝ} {F : ℂ ≃ₜ ℂ} (p : Pattern K t r F)
    (i : Arm) {z : ℂ} (hz : z ∈ spine) : F (ch t i z) = ch r i z := by
  by_cases u : z ∈ D
  · exact p.2.2 i z u
  have he := spine_left hz u
  have lim : Continuous (fun x : ℝ => ch t i (↑x * z)) := by fun_prop
  have lim' : Continuous (fun x : ℝ => ch r i (↑x * z)) := by fun_prop
  have eq : ∀ x ∈ Ioo (0:ℝ) 1, F (ch t i (↑x * z)) = ch r i (↑x * z) := by
    intro x hx
    apply p.2.2
    simp only [D,mem_ofPred_eq,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      hz.1,mul_zero,zero_mul,sub_zero,add_zero,abs_zero,abs_mul,abs_of_pos hx.1,he]
    linarith [hx.2]
  have m : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨zero_le_one,le_rfl⟩
  have h := (show (Ioo (0:ℝ) 1) ⊆ {x : ℝ | F (ch t i (↑x * z)) = ch r i (↑x * z)} from eq)
  have a := closure_minimal h (isClosed_eq (F.continuous.comp lim) lim') m
  change F (ch t i (↑(1:ℝ) * z)) = ch r i (↑(1:ℝ)*z) at a
  simpa using a

def composite (t r : ℝ) (v : Arm → ℂ ≃ₜ ℂ) (g : ℂ ≃ₜ ℂ) : Prop :=
  ∀ i : Arm, ∀ z ∈ D, g (ch t i z) = ch r i (v i z)

theorem install4 {t r K₀ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    {f : ℂ ≃ₜ ℂ} (hf : Pattern K₀ t r f)
    {v : Arm → ℂ ≃ₜ ℂ} (hv : ∀ i, FixedOff D (v i)) :
    ∃ g : ℂ ≃ₜ ℂ, FixedOff D g ∧ composite t r v g ∧
      (∀ i : Arm, ∀ z ∈ spine, g (ch t i ((v i).symm z)) = ch r i z) ∧
      (∀ K : ℝ, K₀ ≤ K →
        (∀ i x y, ‖slope r i‖ * dist (v i x) (v i y) ≤ K * (‖slope t i‖ * dist x y) ∧
           ‖slope t i‖ * dist x y ≤ K * (‖slope r i‖ * dist (v i x) (v i y))) → Control K g) := by
  let w := fun i => move (ch t i) (v i)
  have fixed : ∀ i ∈ arms, FixedOff (child t i) (w i) :=
    fun i _ => move_fixed _ _ (hv i)
  obtain ⟨g,off,onw,ctl⟩ := install arms (child t) w f fixed
    (fun i _ j _ ne x hx => child_disjoint ht ht' ne hx)
  have step : ∀ i, ∀ x ∈ D, f (w i (ch t i x)) = ch r i (v i x) := by
    intro i x hx
    unfold w
    rw [move_apply]
    exact hf.2.2 _ _ ((hv i).inside hx)
  have co : composite t r v g := by
    intro i x hx
    exact (onw i (all_arms i) _ ⟨_,hx,rfl⟩).trans (step i x hx)
  refine ⟨g,?_,co,?_,?_⟩
  · intro z hz
    exact (off z (fun j _ hj => hz (child_sub ht ht' j hj))).trans (hf.2.1 z hz)
  · intro i z hz
    by_cases u : z ∈ D
    · simpa using co i _ ((hv i).reverse.inside u)
    rw [(hv i).reverse z u]
    have h0 : ∀ j ∈ arms, ch t i z ∉ child t j := by
      intro j hj hb
      by_cases eq : i = j
      · subst j
        obtain ⟨x,hx,e⟩ := hb
        exact u ((ch t i).injective e ▸ hx)
      obtain ⟨x,hx,e⟩ := hb
      have bi := (inner ht ht' j hx).1
      rw [e] at bi
      have ee := spine_left hz u
      have ev := hz.1
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp ee with a | a <;>
        cases i <;> cases j <;> simp [band,ch_apply,slope,center,a,ev] at bi eq <;> norm_num at bi
    rw [off _ h0,hf.spine_eq i hz]
  · intro K hk hK
    apply ctl K (hf.1.grow hk) (fun i _ => child_open _ _)
    intro i _ x hx y hy
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    dsimp only
    rw [step i a ha,step i b hb]
    unfold ch
    rw [sim_dist,sim_dist]
    exact hK _ _ _
end
end KestrelSeam
end

/- PatchStep -/
section
namespace KestrelSeam
open Set Arm
noncomputable section

theorem small_arm (a : Arm → ℝ) (h : ∀ i, 0 < a i) :
    ∃ r, 0 < r ∧ ∀ i, r ≤ a i := by
  obtain ⟨i,_,hi⟩ := arms.exists_min_image a ⟨west,all_arms west⟩
  exact ⟨a i,h i,fun j => hi j (all_arms j)⟩

def armWeight (t : ℝ) (x : Arm → ℝ) : ℝ :=
  ‖slope t west‖ * x west + ‖slope t east‖ * x east +
  (‖slope t up‖ * x up + ‖slope t down‖ * x down)

theorem arm_cost (t : ℝ) (E : Arm → Set ℂ) (L : Arm → ℝ) (h : ∀ i, Cost (E i) (L i)) :
    ∃ U, Cost U (armWeight t L) ∧ ∀ i z, z ∈ E i → ch t i z ∈ U := by
  have e : ∀ i, Cost (ch t i '' E i) (‖slope t i‖ * L i) :=
    fun i => (h i).move _ _ (slope_ne t i)
  refine ⟨_, ((e west).both (e east)).both ((e up).both (e down)),?_⟩
  intro i z hz
  cases i with
  | west => exact Or.inl (Or.inl ⟨_,hz,rfl⟩)
  | east => exact Or.inl (Or.inr ⟨_,hz,rfl⟩)
  | up => exact Or.inr (Or.inl ⟨_,hz,rfl⟩)
  | down => exact Or.inr (Or.inr ⟨_,hz,rfl⟩)

theorem patch_split {K t r : ℝ} {a c b d : ℂ} {B : ℂ ≃ₜ ℂ} {K₀ : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/60) (hB : Pattern K₀ t r B) (hK : K₀ ≤ K)
    (M L : Arm → ℝ)
    (hM : ∀ i, M i * ‖slope r i‖ ≤ K * ‖slope t i‖ ∧ M i * ‖slope t i‖ ≤ K * ‖slope r i‖)
    (kids : ∀ i, Patch (M i) (L i) (a*slope t i) (c+a*center t i)
      (b*slope r i) (d+b*center r i)) :
    Patch K (armWeight t L) a c b d := by
  have ht'' : t ≤ 1/32 := by linarith
  choose E H ρ η prop using kids
  obtain ⟨U,hU,hsub⟩ := arm_cost t E L (fun i => (prop i).1)
  obtain ⟨ρ₀,hρ,lr⟩ := small_arm (fun i => ‖slope t i‖ * ρ i)
    (fun i => mul_pos (norm_pos_iff.mpr (slope_ne _ _)) (prop i).2.2.1)
  obtain ⟨η₀,hη,le⟩ := small_arm η (fun i => (prop i).2.2.2.1)
  obtain ⟨_,G,hG⟩ := patterns ht ht'
  obtain ⟨J,hj,_,hj',_⟩ := install4 ht ht'' hG (v:=H) (fun i => (prop i).2.1)
  refine ⟨U,J,ρ₀,η₀,hU,hj,hρ,hη,?_⟩
  intro h hh hh'
  choose F hF using fun i => (prop i).2.2.2.2 h hh (hh'.trans_le (le i))
  obtain ⟨W,hw,comp,_,ctrl⟩ := install4 ht ht'' hB (v:=F) (fun i => (hF i).2.1)
  refine ⟨W,ctrl K hK ?_,hw,?_⟩
  · intro i x y
    constructor
    · apply (mul_le_mul_of_nonneg_left ((hF i).1.1 x y) (norm_nonneg _)).trans
      calc
        _ = M i * ‖slope r i‖ * dist x y := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (hM i).1 (dist_nonneg (x:=x) (y:=y))).trans (le_of_eq (by ring))
    · apply (mul_le_mul_of_nonneg_left ((hF i).1.back x y) (norm_nonneg _)).trans
      calc
        _ = M i * ‖slope t i‖ * dist (F i x) (F i y) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (hM i).2 (dist_nonneg (x:=F i x) (y:=F i y))).trans (le_of_eq (by ring))
  · intro z hz hn w hwz
    obtain ⟨i,x,hx,he⟩ := spine_partition hz
    let u := (H i).symm x
    have hu : ch t i u = z := J.injective ((hj' i x hx).trans he)
    have ne : u ∉ E i := fun hi => hn (hu ▸ hsub i u hi)
    obtain ⟨v,rfl⟩ := (ch t i).surjective w
    rw [← hu] at hwz
    have hv : dist v u < ρ i := by
      apply (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr (slope_ne t i))).mp
      have eq : dist (ch t i v) (ch t i u) = ‖slope t i‖ * dist v u := sim_dist _ _
      rw [← eq]
      exact hwz.trans_le (lr i)
    obtain ⟨hvi,hmatch⟩ := (hF i).2.2 u (by simpa [u] using hx) ne v hv
    refine ⟨(inner ht ht'' i hvi).2,?_⟩
    rw [comp i v hvi,ch_apply,ch_apply]
    convert hmatch using 2 <;> ring
end
end KestrelSeam
end

/- StepAngles -/
section
namespace KestrelSeam
noncomputable section
open Real Arm

theorem turn_zero : turn 0 = 1 := by
  apply Complex.ext <;> simp [turn]

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  apply Complex.ext <;> simp [turn,Real.cos_add,Real.sin_add] <;> ring

theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  have e := Complex.sq_norm (turn x)
  rw [Complex.normSq_apply] at e
  simp only [turn] at e
  unfold turn
  nlinarith [norm_nonneg (⟨cos x,sin x⟩ : ℂ),Real.sin_sq_add_cos_sq x]

def signArm : Arm → ℝ
 | up => 1
 | down => -1
 | _ => 0

theorem slope_turn (x : ℝ) (hx : 0 < cos x) (i : Arm) :
    slope (tan x) i = turn (signArm i * x) * slope 0 i / (cos (signArm i * x) : ℂ) := by
  have h : cos (signArm i*x) ≠ 0 := by
    cases i <;> simp [signArm, hx.ne']
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr h)]
  cases i <;> apply Complex.ext <;>
    simp only [signArm,turn,slope,Real.tan_eq_sin_div_cos,zero_mul,one_mul,neg_one_mul,
      Real.sin_zero,Real.cos_zero,Real.cos_neg,Real.sin_neg,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im] <;> field_simp <;> ring

theorem slope0 (i : Arm) : ‖slope 0 i‖ = 1/4 := by
  have a : slope 0 i = ((1/4 : ℝ) : ℂ) := by
    cases i <;> apply Complex.ext <;> simp [slope]
  rw [a,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]

theorem slope_norm (x : ℝ) (hx : 0 < cos x) (i : Arm) :
    ‖slope (tan x) i‖ = 1/(4*cos (signArm i*x)) := by
  have h : 0 < cos (signArm i*x) := by cases i <;> simp [signArm, hx]
  rw [slope_turn _ hx,norm_div,norm_mul,turn_norm,slope0,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h]
  ring

theorem opposite (x : ℝ) (hx : 0 < cos x) (i : Arm) :
    slope (-tan x) i = turn (-(signArm i*(2*x))) * slope (tan x) i := by
  rw [← Real.tan_neg,slope_turn (-x) (by rwa [cos_neg]),slope_turn x hx,mul_neg,cos_neg]
  rw [← mul_div_assoc,← mul_assoc,←turn_add]
  congr 3
  <;> ring

theorem opposite_norm (x : ℝ) (hx : 0 < cos x) (i : Arm) :
    ‖slope (-tan x) i‖ = ‖slope (tan x) i‖ := by
  rw [opposite _ hx,norm_mul,turn_norm,one_mul]

theorem flat_turn (x : ℝ) (hx : 0 < cos x) (i : Arm) :
    slope 0 i = (cos (signArm i*x) : ℂ) * turn (-(signArm i*x)) * slope (tan x) i := by
  have h : cos (signArm i*x) ≠ 0 := by cases i <;> simp [signArm,hx.ne']
  rw [slope_turn _ hx,←mul_div_assoc,←mul_assoc, mul_assoc (↑(cos (signArm i*x)) : ℂ),
    ←turn_add,neg_add_cancel,turn_zero,mul_one]
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr h),mul_comm]

theorem weight_simplify {x : ℝ} (hx : 0 < cos x) (a : Arm → ℝ) :
    armWeight (tan x) a = (a west + a east)/4 + (a up + a down)/(4*cos x) := by
  unfold armWeight
  simp only [slope_norm x hx,signArm,zero_mul,cos_zero,one_mul,neg_one_mul,cos_neg]
  ring

theorem tend_angle (η : ℝ) (he : 0 < η) :
    ∃ α : ℝ, 0 < α ∧ α < π/12 ∧ ∀ x : ℝ, 0 < x → x < α →
       0 < tan x ∧ tan x < η ∧ 1-η < cos x := by
  have ht : ContinuousAt Real.tan 0 := by
    simp only [show Real.tan = fun z => Real.sin z / Real.cos z from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.continuousAt.div Real.continuous_cos.continuousAt (by simp)
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp ht η he
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (show ContinuousAt Real.cos 0 from Real.continuous_cos.continuousAt) η he
  refine ⟨min (min d r) (π/24),lt_min (lt_min hd hr) (by positivity),
    (min_le_right _ _).trans_lt (by linarith [pi_pos]),?_⟩
  intro x hx h
  obtain ⟨ha,hb⟩ := lt_min_iff.mp h
  have p := hd' (show dist x (0:ℝ) < d by simpa [Real.dist_eq,abs_of_pos hx] using (lt_min_iff.mp ha).1)
  have q := hr' (show dist x (0:ℝ) < r by simpa [Real.dist_eq,abs_of_pos hx] using (lt_min_iff.mp ha).2)
  simp only [Real.dist_eq,tan_zero,cos_zero,sub_zero,abs_lt] at p q
  exact ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hx (by linarith [pi_pos]),p.2,by linarith [q.1]⟩

end
end KestrelSeam
end

/- PatchWalk -/
section
namespace KestrelSeam
noncomputable section
open Arm Real

def advance (j : ℕ) : Arm → ℕ
  | west | east => j
  | up => j-1
  | down => j+1

theorem walk_slope (x : ℝ) (hx : 0 < cos x) (j : ℕ) (hj : 0 < j) (a : ℂ) (i : Arm) :
    turn ((j:ℝ)*(2*x)) * a * slope (-tan x) i =
      turn ((advance j i:ℝ)*(2*x)) * (a * slope (tan x) i) := by
  have e : (advance j i : ℝ) * (2*x) = (j:ℝ)*(2*x) + -(signArm i * (2*x)) := by
    cases i <;> simp only [advance, signArm, Nat.cast_add, Nat.cast_sub hj, Nat.cast_one] <;> ring
  rw [opposite _ hx,e,turn_add]
  ring

theorem equal_bounds (x : ℝ) (hx : 0 < cos x) (K : ℝ) (i : Arm) :
    K * ‖slope (-tan x) i‖ ≤ K * ‖slope (tan x) i‖ ∧
      K * ‖slope (tan x) i‖ ≤ K * ‖slope (-tan x) i‖ := by
  rw [opposite_norm x hx]
  exact ⟨le_rfl,le_rfl⟩

theorem input_cost (N k j : ℕ) (hj : 0 < j) (hn : j < N)
    (α L : ℝ) (hl : 0 < L) (hα : 1/2 < cos α) :
    armWeight (tan α) (fun i => 4 * residual N α k (advance j i) + L/2)
      ≤ 4 * residual N α (k+1) j + L := by
  have h : 0 < cos α := by linarith
  rw [weight_simplify h,residual.eq_2,if_neg (by omega : ¬ (j=0 ∨ j=N))]
  simp only [advance]
  field_simp
  <;> nlinarith [mul_lt_mul_of_pos_left hα hl]

theorem residual_end (N k j : ℕ) (he : j = 0 ∨ j = N) (α : ℝ) :
    residual N α k j = 0 := by
  cases k <;> rw [residual,if_pos he]

theorem walk (M : MatchingLeaf) {N : ℕ} {K α : ℝ} (hK : 1 < K)
    (hcos : 1/2 < cos α) (ht : 0 ≤ tan α) (ht' : tan α ≤ 1/60)
    (htK : 1+60*tan α ≤ K)
    (hN : (N:ℝ)*(6*α) = π) (k j : ℕ) (hj : j ≤ N) (a c d : ℂ)
    (ha : a ≠ 0) (L : ℝ) (hl : 0 < L) :
    Patch K (4 * residual N α k j + L) a c (turn ((j:ℝ)*(2*α))*a) d := by
  have h : 0 < cos α := by linarith
  have ends : ∀ i k : ℕ, i=0 ∨ i=N → ∀ a c d : ℂ, a ≠ 0 → ∀ L : ℝ, 0 < L →
      Patch K (4 * residual N α k i + L) a c (turn ((i:ℝ)*(2*α))*a) d := by
    intro i l he x y z hn b hb
    rw [residual_end N l i he,mul_zero,zero_add]
    apply M K b x y _ z hK hb hn
    rcases he with rfl | rfl
    · exact Or.inl (by rw [Nat.cast_zero,zero_mul,turn_zero,one_mul])
    · exact Or.inr (by rw [show (i:ℝ)*(2*α)=π/3 by linarith])
  induction k generalizing j a c d L with
  | zero =>
    by_cases e : j=0 ∨ j=N
    · exact ends j 0 e _ _ _ ha _ hl
    rw [residual,if_neg e]
    exact patch_raise (patch_trivial K hK.le _ _ _ _) (by linarith) le_rfl
  | succ k ih =>
    by_cases e : j=0 ∨ j=N
    · exact ends j (k+1) e _ _ _ ha _ hl
    have hj' : 0 < j := by omega
    have hn : j < N := by omega
    obtain ⟨⟨F,hF⟩,_⟩ := patterns ht ht'
    let cost := fun i => 4 * residual N α k (advance j i) + L/2
    refine patch_raise (patch_split ht ht' hF htK (fun _ => K) cost
      (equal_bounds α h K) ?_) (input_cost N k j hj' hn α L hl hcos) le_rfl
    intro i
    rw [walk_slope _ h _ hj']
    apply ih (advance j i) _ _ _ _ (mul_ne_zero ha (slope_ne _ _)) (L/2) (half_pos hl)
    cases i <;> simp only [advance] <;> omega

theorem match_turn (M : MatchingLeaf) {N : ℕ} {K α : ℝ} (hK : 1 < K)
    (ha : 0 < α) (hb : 6*α < π/2) (hcos : 1/2 < cos α)
    (ht : 0 ≤ tan α) (ht' : tan α ≤ 1/60) (htK : 1+60*tan α ≤ K)
    (hN : (N:ℝ)*(6*α) = π) (j : ℕ) (hj : j ≤ N) (a c d : ℂ)
    (hne : a ≠ 0) (L : ℝ) (hl : 0 < L) :
    Patch K L a c (turn ((j:ℝ)*(2*α))*a) d := by
  obtain ⟨k,hk⟩ := decay ha hb hN (L/8) (by positivity)
  exact patch_raise (walk M hK hcos ht ht' htK hN k j hj a c d hne (L/2) (by positivity))
    (by linarith [hk j hj]) le_rfl
end
end KestrelSeam
end

/- HalfTurn -/
section
namespace KestrelSeam
noncomputable section
open Arm Real

theorem unturn (A : LatticeFacts) {K L : ℝ} {a c b d : ℂ}
    (hp : Patch K L a c (turn (π/3)*b) (turn (π/3)*d)) : Patch K L a c b d := by
  obtain ⟨E,H,ρ,η,hE,hH,hρ,hη,h⟩ := hp
  refine ⟨E,H,ρ,η,hE,hH,hρ,hη,?_⟩
  intro r hr hr'
  obtain ⟨F,hF,hD,hF'⟩ := h r hr hr'
  refine ⟨F,hF,hD,?_⟩
  intro z hz hz' w hw
  have g := hF' z hz hz' w hw
  rw [mul_assoc, ←mul_add, A.2.2.2] at g
  exact g

def TurnMatch (K x : ℝ) : Prop :=
  ∀ (i : Arm), (i = up ∨ i = down) → ∀ (a c d : ℂ), a ≠ 0 → ∀ L : ℝ, 0 < L →
    Patch K L a c (turn (-(signArm i * x))*a) d

theorem near_turn (A : LatticeFacts) (M : MatchingLeaf) {N : ℕ} {K α : ℝ} (hK : 1 < K)
    (ha : 0 < α) (hb : 6*α < π/2) (hcos : 1/2 < cos α)
    (ht : 0 ≤ tan α) (ht' : tan α ≤ 1/60) (htK : 1+60*tan α ≤ K)
    (hN : (N:ℝ)*(6*α) = π) : TurnMatch K (2*α) := by
  have hn : 1 ≤ N := by
    by_contra! hn
    simp [show N = 0 by omega, pi_ne_zero.symm] at hN
  intro i hi a c d hne L hl
  have p := match_turn M hK ha hb hcos ht ht' htK hN
  rcases hi with rfl | rfl
  · apply unturn A
    rw [←mul_assoc, ←turn_add]
    have eq : π/3 + -(signArm up * (2*α)) = ((N-1:ℕ):ℝ)*(2*α) := by
      rw [signArm,Nat.cast_sub hn,Nat.cast_one]
      linarith
    rw [eq]
    exact p _ (Nat.sub_le _ _) a c _ hne _ hl
  · simp only [signArm,neg_one_mul,neg_neg]
    simpa only [Nat.cast_one,one_mul] using p 1 hn a c d hne L hl

def chooseArm {β : Type} (a b : β) : Arm → β
  | west | east => a
  | up | down => b

theorem scale_bounds {x K J : ℝ} (hx : 1/2 < cos x) (hJ : 1 < J)
    (hk : J ≤ K * cos x) (hK : 1 < K) (i : Arm) :
    chooseArm K J i * ‖slope 0 i‖ ≤ K * ‖slope (tan x) i‖ ∧
    chooseArm K J i * ‖slope (tan x) i‖ ≤ K * ‖slope 0 i‖ := by
  have h : 0 < cos x := by linarith
  rw [slope0,slope_norm x h]
  have h' : J * cos x ≤ K := by
    nlinarith [cos_le_one x]
  have j : J * (1/4) ≤ K * (1/(4*cos x)) ∧ J * (1/(4*cos x)) ≤ K * (1/4) := by
    constructor <;> field_simp <;> linarith
  cases i <;> simp only [signArm,chooseArm,zero_mul,cos_zero,one_mul,mul_one,
    neg_one_mul,cos_neg] <;> first | exact j | exact ⟨le_rfl,le_rfl⟩

theorem scale_cost {x : ℝ} (hx : 1/2 < cos x) (k : ℕ) :
    armWeight (tan x) (chooseArm (4*(3/4:ℝ)^k) ((3/4:ℝ)^k/2)) ≤ 4*(3/4:ℝ)^(k+1) := by
  have h : 0 < cos x := by linarith
  rw [weight_simplify h,pow_succ]
  simp only [chooseArm]
  have h' : 0 < (3/4:ℝ)^k := by positivity
  generalize (3/4:ℝ)^k = v at *
  field_simp
  <;> nlinarith [mul_lt_mul_of_pos_right hx h']

theorem scale_middle {x : ℝ} (h : 0 < cos x) (i : Arm) (hi : i = up ∨ i = down)
    {a b : ℂ} (he : (cos x:ℂ)*b = a) :
    b * slope 0 i = turn (-(signArm i * x)) * (a * slope (tan x) i) := by
  have he' : cos (signArm i*x) = cos x := by
    rcases hi with rfl|rfl <;> simp [signArm]
  rw [flat_turn x h,he',←he]
  ring
end
end KestrelSeam
end

/- Uneven -/
section
namespace KestrelSeam
noncomputable section
open Arm Real

theorem uneven_walk {K J x : ℝ} (hx : 1/2 < cos x) (hJ : 1 < J)
    (hk : J ≤ K * cos x) (hK : 1 < K) (ht : 0 ≤ tan x)
    (ht' : tan x ≤ 1/60) (htK : 1+60*tan x ≤ K) (P : TurnMatch J x)
    (k : ℕ) (a c b d : ℂ) (ha : a ≠ 0) (he : (cos x:ℂ)*b = a) :
    Patch K (4*(3/4:ℝ)^k) a c b d := by
  have h : 0 < cos x := by linarith
  induction k generalizing a c b d with
  | zero => simpa only [pow_zero,mul_one] using patch_trivial K hK.le a c b d
  | succ k ih =>
    obtain ⟨_,F,hF⟩ := patterns ht ht'
    refine patch_raise (patch_split ht ht' hF htK (chooseArm K J)
      (chooseArm (4*(3/4:ℝ)^k) ((3/4:ℝ)^k/2)) (scale_bounds hx hJ hk hK) ?_)
      (scale_cost hx k) le_rfl
    intro i
    have hn := mul_ne_zero ha (slope_ne (tan x) i)
    by_cases hi : i = up ∨ i = down
    · rw [scale_middle h _ hi he]
      have p := P i hi _ (c+a*center (tan x) i) (d+b*center 0 i) hn
          ((3/4:ℝ)^k/2) (by positivity)
      rcases hi with rfl | rfl <;> exact p
    have h' : i = west ∨ i = east := by cases i <;> simp_all only [or_false,or_true,
      not_true_eq_false,reduceCtorEq]
    have e : (cos x:ℂ) * (b * slope 0 i) = a * slope (tan x) i := by
      rw [←mul_assoc,he]
      rcases h' with rfl|rfl <;> rfl
    have p := ih _ (c+a*center (tan x) i) _ (d+b*center 0 i) hn e
    rcases h' with rfl|rfl <;> exact p

theorem uneven_patch {K J x : ℝ} (hx : 1/2 < cos x) (hJ : 1 < J)
    (hk : J ≤ K * cos x) (hK : 1 < K) (ht : 0 ≤ tan x)
    (ht' : tan x ≤ 1/60) (htK : 1+60*tan x ≤ K) (P : TurnMatch J x)
    (a c b d : ℂ) (ha : a ≠ 0) (he : (cos x:ℂ)*b = a) (L : ℝ) (hl : 0 < L) :
    Patch K L a c b d := by
  obtain ⟨k,hk'⟩ := exists_pow_lt_of_lt_one (show 0 < L/4 by positivity)
      (show (3/4:ℝ) < 1 by norm_num)
  exact patch_raise (uneven_walk hx hJ hk hK ht ht' htK P k a c b d ha he)
    (by linarith) le_rfl

theorem edgeSupply (A : LatticeFacts) (M : MatchingLeaf) : EdgeSupply := by
  intro K hK
  let η := min (1/60:ℝ) ((K-1)/(K+60))
  have he : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have he' : η ≤ 1/60 := min_le_left _ _
  have he'' : η * (K+60) ≤ K-1 := (le_div_iff₀ (by linarith : 0 < K+60)).mp
    (min_le_right _ _)
  obtain ⟨u,hu,hu',hc⟩ := tend_angle η he
  obtain ⟨N,α,ha,hα,hb,hN⟩ := fine_angle (u/2) (half_pos hu)
  obtain ⟨ht,ht',hq⟩ := hc α ha (by linarith)
  obtain ⟨hs,hs',hr⟩ := hc (2*α) (by linarith) (by linarith)
  have hq' : 1/2 < cos α := by linarith
  have hr' : 1/2 < cos (2*α) := by linarith
  have hr'' : cos (2*α) < 1 := by
    rw [←cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hJ : 1 < 1+60*η := by linarith
  have hk : 1+60*η ≤ K * cos (2*α) := by nlinarith
  have P := near_turn A M hJ ha hb hq' ht.le (by linarith) (by linarith) hN
  have Q := uneven_patch hr' hJ hk hK hs.le (by linarith) (by nlinarith) P
  refine ⟨cos (2*α),by linarith,hr'',hJ.trans_le hk,?_⟩
  intro a b hA hB h u v hn L hl
  have h₁ := mul_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne') hn
  have h₂ := mul_ne_zero (Complex.ofReal_ne_zero.mpr hB.ne') hn
  rcases h with e|e|e
  · subst b
    exact Or.inl (M K L _ _ _ _ hK hl h₁ (Or.inl rfl))
  · exact Or.inl (Q _ _ _ _ h₁ (by rw [←mul_assoc,←Complex.ofReal_mul,←e]) L hl)
  · exact Or.inr (Q _ _ _ _ h₂ (by rw [←mul_assoc,←Complex.ofReal_mul,←e]) L hl)
end
end KestrelSeam
end

/- MatchingLeaf -/
section
namespace KestrelSeam
noncomputable section
open Set

private def leafGauge (z : ℂ) : ℝ := |z.re| + 4*|z.im|
private def leafCutoff (r : ℝ) (z : ℂ) : ℝ :=
  min 1 (max 0 ((2-leafGauge z)/(r/2)))

private lemma leafGauge_lip (x y : ℂ) : |leafGauge x - leafGauge y| ≤ 5*dist x y := by
  have hre : abs (abs x.re - abs y.re) ≤ dist x y := calc
    _ ≤ |x.re-y.re| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(x-y).re| := by rw [Complex.sub_re]
    _ ≤ _ := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
  have him : abs (abs x.im - abs y.im) ≤ dist x y := calc
    _ ≤ |x.im-y.im| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(x-y).im| := by rw [Complex.sub_im]
    _ ≤ _ := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm _
  calc
    _ = |(|x.re|-|y.re|) + 4*(|x.im|-|y.im|)| := by unfold leafGauge; ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 5*dist x y := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤4)]; linarith

private lemma leafCutoff_lip {r : ℝ} (hr : 0 < r) (x y : ℂ) :
    |leafCutoff r x - leafCutoff r y| ≤ (10/r)*dist x y := by
  have hl : LipschitzWith 1 (fun t : ℝ => min 1 (max 0 t)) :=
    (LipschitzWith.id.const_max 0).const_min 1
  have h := hl.dist_le_mul ((2-leafGauge x)/(r/2)) ((2-leafGauge y)/(r/2))
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  calc
    _ ≤ |(2-leafGauge x)/(r/2) - (2-leafGauge y)/(r/2)| := h
    _ = |leafGauge x - leafGauge y|/(r/2) := by
      rw [← sub_div, show (2-leafGauge x)-(2-leafGauge y) = leafGauge y-leafGauge x by ring,
        abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < r/2)]
    _ ≤ (5*dist x y)/(r/2) := div_le_div_of_nonneg_right (leafGauge_lip x y) (by positivity)
    _ = _ := by field_simp <;> ring

private lemma leafCutoff_off {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∉ D) :
    leafCutoff r z = 0 := by
  have hz' : 2 ≤ leafGauge z := le_of_not_gt hz
  have h : (2-leafGauge z)/(r/2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [leafCutoff, max_eq_left h]

private lemma leafCutoff_one {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : leafGauge z ≤ 2-r/2) : leafCutoff r z = 1 := by
  have h : 1 ≤ (2-leafGauge z)/(r/2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))

private lemma shift_sized {r k : ℝ} (hr : 0 < r) (hk : 0 < k) {τ : ℂ}
    (hτ : ‖τ‖ ≤ k*r/10) : Sized k (fun z => (leafCutoff r z : ℂ)*τ) := by
  intro x y
  calc
    _ = |leafCutoff r x - leafCutoff r y| * ‖τ‖ := by
      rw [dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ((10/r)*dist x y)*(k*r/10) :=
      mul_le_mul (leafCutoff_lip hr x y) hτ (norm_nonneg _) (by positivity)
    _ = _ := by field_simp <;> ring

private lemma leaf_turn_ne : turn (Real.pi/3) ≠ 0 := by
  intro H
  have H' := congrArg Complex.re H
  simp [turn, Real.cos_pi_div_three] at H'

theorem matchingLeaf (Latt : LatticeFacts) : MatchingLeaf := by
  intro K L a c b d hK hL ha hb
  obtain ⟨u, hu, hba, huCell⟩ :
      ∃ u : ℂ, u ≠ 0 ∧ b = u*a ∧ ∀ h z, cell h (u*z) ↔ cell h z := by
    rcases hb with h | h
    · exact ⟨1,one_ne_zero,by simpa using h,by simp⟩
    · exact ⟨turn (Real.pi/3),leaf_turn_ne,h,Latt.2.2.2⟩
  have hb0 : b ≠ 0 := hba ▸ mul_ne_zero hu ha
  have hbN : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  let r : ℝ := min (L/4) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrL : r ≤ L/4 := min_le_left _ _
  let E₁ : Set ℂ := {z | z.im = 0 ∧ -2 ≤ z.re ∧ z.re ≤ -2+r}
  let E₂ : Set ℂ := {z | z.im = 0 ∧ 2-r ≤ z.re ∧ z.re ≤ 2}
  let E := E₁ ∪ E₂
  have hcost : Cost E L := by
    have h1 : Cost E₁ ((-2+r)-(-2)) := Cost.interval _ _ (by linarith)
    have h2 : Cost E₂ (2-(2-r)) := Cost.interval _ _ (by linarith)
    exact Cost.raise (Cost.both h1 h2) (Subset.rfl) (by linarith)
  let k : ℝ := min (1/2) ((K-1)/2)
  have hk : 0 < k := lt_min (by norm_num) (by linarith)
  have hk1 : k ≤ 1/2 := min_le_left _ _
  have hKk : 1+2*k ≤ K := by have := min_le_right (1/2:ℝ) ((K-1)/2); linarith
  let η := k*r*‖b‖/10
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨E,Homeomorph.refl ℂ,r/20,η,hcost,by simp [FixedOff],by positivity,hη,?_⟩
  intro h hh hhη
  obtain ⟨v,hv,hvd⟩ := Latt.1 h hh (d-u*c)
  let τ : ℂ := (v-(d-u*c))/b
  have hτ : ‖τ‖ ≤ k*r/10 := by
    dsimp only [τ]
    rw [norm_div]
    apply (div_le_iff₀ hbN).mpr
    rw [norm_sub_rev, ← dist_eq_norm]
    dsimp [η] at hhη
    linarith
  obtain ⟨F,hF,hControl⟩ := perturb hk.le hk1 (shift_sized hr hk hτ)
  refine ⟨F,hControl.grow hKk,?_,?_⟩
  · intro z hz
    rw [hF, leafCutoff_off hr hz, Complex.ofReal_zero, zero_mul, add_zero]
  · intro z hz hze w hw
    change z ∈ spine at hz
    obtain ⟨hzim,hzre⟩ := hz
    have hlo : -2+r < z.re := by
      by_contra! H
      exact hze (Or.inl ⟨hzim,(abs_le.mp hzre).1,H⟩)
    have hhi : z.re < 2-r := by
      by_contra! H
      exact hze (Or.inr ⟨hzim,H,(abs_le.mp hzre).2⟩)
    have hzg : leafGauge z ≤ 2-r := by
      unfold leafGauge
      rw [hzim, abs_zero, mul_zero, add_zero]
      exact abs_le.mpr ⟨by linarith, hhi.le⟩
    have hlip := leafGauge_lip w z
    have hdist : leafGauge w ≤ 2-r/2 := by
      have h1 := (abs_le.mp hlip).2
      linarith
    have hwD : w ∈ D := by
      change leafGauge w < 2
      linarith
    refine ⟨hwD,?_⟩
    have hFw : F w = w+τ := by
      rw [hF,leafCutoff_one hr hdist,Complex.ofReal_one,one_mul]
    have hbt : b*τ = v-(d-u*c) := by
      dsimp [τ]
      field_simp
    have hmatch : d+b*F w = u*(c+a*w)+v := by
      rw [hFw,mul_add,hbt,hba]
      ring
    rw [hmatch, Latt.2.2.1 h (u*(c+a*w)) v hv, huCell]

end
end KestrelSeam
end

/- KestrelEdge -/
section
namespace KestrelSeam

theorem edgeComplete : EdgeSupply :=
  edgeSupply latticeFacts (matchingLeaf latticeFacts)

end KestrelSeam
end

/- InstallWorld -/
section
namespace KestrelSeam
noncomputable section
open Set

private theorem spine_in_closure : spine ⊆ closure D := by
  intro z hz
  obtain ⟨him, hre⟩ := hz
  have hx : z.re ∈ closure (Ioo (-2 : ℝ) 2) := by
    rw [closure_Ioo (by norm_num : (-2 : ℝ) ≠ 2)]
    exact abs_le.mp hre
  have hsub : closure (Ioo (-2 : ℝ) 2) ⊆ Complex.ofReal ⁻¹' closure D := by
    refine closure_minimal ?_ (isClosed_closure.preimage Complex.continuous_ofReal)
    intro x h
    apply subset_closure
    simpa [D] using (show |x| < 2 from abs_lt.mpr h)
  have heq : (z.re : ℂ) = z := by simpa [him] using Complex.re_add_im z
  have hmem : (z.re : ℂ) ∈ closure D := hsub hx
  rwa [heq] at hmem

/-- Install finitely many diamond maps. Their inverses agree on the closures
of the respective diamonds, including the endpoints of each spine. -/
theorem install_world {ι : Type} (I : Finset ι) (u v : ι → ℂ) (nz : ∀ i, u i ≠ 0)
    (H : ι → ℂ ≃ₜ ℂ) (reg : ∀ i ∈ I, FixedOff (sim (u i) (v i) (nz i) '' D) (H i))
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ sim (u i) (v i) (nz i) '' D,
      x ∉ sim (u j) (v j) (nz j) '' D) :
    ∃ G : ℂ ≃ₜ ℂ,
      (∀ x, (∀ i ∈ I, x ∉ sim (u i) (v i) (nz i) '' D) → G x = x) ∧
      (∀ i ∈ I, ∀ x ∈ sim (u i) (v i) (nz i) '' D, G x = H i x) ∧
      (∀ i ∈ I, ∀ z, G z ∈ sim (u i) (v i) (nz i) '' spine → G z = H i z) ∧
      (∀ K : ℝ, 1 ≤ K → (∀ i ∈ I, Control K (H i)) → Control K G) := by
  obtain ⟨G, hout, hin, hc⟩ := install I (fun i => sim (u i) (v i) (nz i) '' D)
    H (Homeomorph.refl ℂ) reg dis
  refine ⟨G, hout, hin, ?_, ?_⟩
  · intro i hi z hz
    have hagree : EqOn G.symm (H i).symm (sim (u i) (v i) (nz i) '' D) := by
      intro x hx
      apply G.symm_apply_eq.mpr
      rw [hin i hi _ ((reg i hi).reverse.inside hx)]
      exact ((H i).apply_symm_apply x).symm
    have hcl : G z ∈ closure (sim (u i) (v i) (nz i) '' D) := by
      rw [← Homeomorph.image_closure]
      exact image_mono spine_in_closure hz
    have he := hagree.closure G.symm.continuous (H i).symm.continuous hcl
    simpa using (congrArg (H i) he).symm
  · intro K hK hH
    refine hc K (id_control K hK)
      (fun i _ => (sim (u i) (v i) (nz i)).isOpenMap D openD) ?_
    intro i hi x _ y _
    exact ⟨(hH i hi).1 x y, (hH i hi).back x y⟩

theorem diamond_pair (x y : ℂ) (hx : x ∈ D) (hy : y ∈ D) : dist x y ≤ 6 := by
  change |x.re| + 4 * |x.im| < 2 at hx
  change |y.re| + 4 * |y.im| < 2 at hy
  apply (dist_le_norm_add_norm x y).trans
  linarith [Complex.norm_le_abs_re_add_abs_im x, Complex.norm_le_abs_re_add_abs_im y,
    abs_nonneg x.im, abs_nonneg y.im]

end
end KestrelSeam
end

/- WorldPatch -/
section
namespace KestrelSeam
noncomputable section

private theorem world_swap {K l a b : ℝ} {U V : Set ℂ}
    (hp : WorldPatch K l U V a b) : WorldPatch K l U V b a := by
  obtain ⟨E,H,ρ,η,he,hh,hr,hn,hall⟩ := hp
  refine ⟨E,H,ρ,η,he,hh,hr,hn,?_⟩
  intro h h0 hη
  obtain ⟨F,G,hf,hg,hfu,hgu,hm⟩ := hall h h0 hη
  refine ⟨G,F,hg,hf,hgu,hfu,?_⟩
  intro z hz hze w hw
  obtain ⟨hu, hiff⟩ := hm z hz hze w hw
  exact ⟨hu, hiff.symm⟩

private theorem world_direct {K l a b : ℝ} {u v : ℂ} (nz : u ≠ 0) (hk : 1 < K)
    (hp : Patch K l (a*u) (a*v) (b*u) (b*v)) :
    WorldPatch K (‖u‖ * l) (sim u v nz '' D) (sim u v nz '' spine) a b := by
  obtain ⟨E,H,ρ,η,he,hh,hr,hn,hall⟩ := hp
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr nz
  refine ⟨sim u v nz '' E, move (sim u v nz) H, ‖u‖ * ρ, η, he.move u v nz,
    move_fixed _ _ hh, mul_pos hu hr, hn, ?_⟩
  intro h h0 hη
  obtain ⟨F,hf,hfu,hm⟩ := hall h h0 hη
  refine ⟨Homeomorph.refl ℂ, move (sim u v nz) F, id_control K hk.le, move_control hf,
    fun _ _ => rfl, move_fixed _ _ hfu, ?_⟩
  intro z hz hze w hw
  obtain ⟨x,rfl⟩ := (sim u v nz).surjective z
  obtain ⟨y,rfl⟩ := (sim u v nz).surjective w
  rw [move_apply] at hz
  rw [sim_dist] at hw
  obtain ⟨p,hp,hp'⟩ := hz
  have hx : H x ∈ spine := (sim u v nz).injective hp' ▸ hp
  have hxe : x ∉ E := fun h' => hze ⟨x,h',rfl⟩
  obtain ⟨hy, hiff⟩ := hm x hx hxe y ((mul_lt_mul_iff_right₀ hu).mp hw)
  refine ⟨⟨y,hy,rfl⟩,?_⟩
  rw [Homeomorph.refl_apply, id_eq, move_apply, sim_apply, sim_apply, mul_add, mul_add,
    ← mul_assoc, ← mul_assoc]
  exact hiff

theorem world_patch {K l a b : ℝ} {u v : ℂ} (nz : u ≠ 0) (hk : 1 < K)
    (hp : Patch K l (a*u) (a*v) (b*u) (b*v) ∨ Patch K l (b*u) (b*v) (a*u) (a*v)) :
    WorldPatch K (‖u‖ * l) (sim u v nz '' D) (sim u v nz '' spine) a b := by
  rcases hp with h | h
  · exact world_direct nz hk h
  · exact world_swap (world_direct nz hk h)

end
end KestrelSeam
end

/- FlintChart -/
section
namespace KestrelSeam
open Metric Set
noncomputable section

/-- If a transformed disk crosses any undeformed spine, the two allowed
chart rules agree across that disk. Otherwise preconnectedness keeps its
owner constant. The anchor chart at the center works in both cases. -/
theorem anchorChart {ι : Type} {I : Finset ι} {u v A B : ι → ℂ}
    {owner : ℂ → ℂ} {nz : ∀ i, u i ≠ 0} {R : ℝ}
    (single : ∀ T : Set ℂ, IsPreconnected T → (∀ z ∈ T, ‖z‖ ≤ R) →
       (∀ i ∈ I, ∀ z ∈ spine, sim (u i) (v i) (nz i) z ∉ T) →
       ∀ x ∈ T, ∀ y ∈ T, owner x = owner y)
    (H : ℂ ≃ₜ ℂ) (rule : ℂ → ℂ → Prop) {p : ℂ} {r : ℝ} (hr : 0 < r)
    (bounded : ∀ x : ℂ, dist x p < r → ‖H x‖ ≤ R)
    (crossing : ∀ i ∈ I, ∀ x : ℂ, dist x p < r →
       H x ∈ sim (u i) (v i) (nz i) '' spine →
       ∀ w : ℂ, dist w x < 2*r →
         (owner (H w) = A i ∨ owner (H w) = B i) ∧ (rule (A i) w ↔ rule (B i) w)) :
    ∀ w : ℂ, dist w p < r → (rule (owner (H w)) w ↔ rule (owner (H p)) w) := by
  intro w hw
  by_cases h : ∃ i ∈ I, ∃ x : ℂ, dist x p < r ∧ H x ∈ sim (u i) (v i) (nz i) '' spine
  · obtain ⟨i,hi,x,hx,he⟩ := h
    have hd : dist w x < 2*r := by linarith [dist_triangle w p x, dist_comm x p]
    have hp : dist p x < 2*r := by linarith [dist_comm p x]
    obtain ⟨ha,hb⟩ := crossing i hi x hx he w hd
    have ha' := (crossing i hi x hx he p hp).1
    rcases ha with ha | ha <;> rcases ha' with ha' | ha' <;> rw [ha,ha'] <;> first | exact hb | exact hb.symm
  · have hcon : IsPreconnected (H '' ball p r) :=
      (convex_ball p r).isPreconnected.image H H.continuous.continuousOn
    have hbd : ∀ z ∈ H '' ball p r, ‖z‖ ≤ R := by
      rintro _ ⟨x,hx,rfl⟩
      exact bounded x (mem_ball.mp hx)
    have hm : ∀ i ∈ I, ∀ z ∈ spine, sim (u i) (v i) (nz i) z ∉ H '' ball p r := by
      rintro i hi z hz ⟨x,hx,he⟩
      exact h ⟨i,hi,x,mem_ball.mp hx,z,hz,he.symm⟩
    rw [single _ hcon hbd hm (H w) ⟨w, mem_ball.mpr hw, rfl⟩ (H p) ⟨p, mem_ball_self hr, rfl⟩]

end
end KestrelSeam
end

/- FlintSeamEnds -/
section
namespace KestrelSeam
open Set
noncomputable section

theorem spine_closure_D : spine ⊆ closure D := by
  intro z hz
  have hsub : openSegment ℝ (0 : ℂ) z ⊆ D := by
    rw [openSegment_eq_image]
    rintro _ ⟨t, ht, rfl⟩
    simp only [smul_zero, zero_add]
    change |(t • z).re| + 4 * |(t • z).im| < 2
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, hz.1, mul_zero,
      abs_zero, mul_zero, add_zero, abs_mul, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hz.2 ht.1.le).trans_lt (by linarith [ht.2])
  exact closure_mono hsub (segment_subset_closure_openSegment (right_mem_segment ..))

theorem installed_on_spine {T H V : ℂ ≃ₜ ℂ} (hf : FixedOff (T '' D) V)
    (he : ∀ w ∈ T '' D, H w = V w) {x : ℂ} (hx : H x ∈ T '' spine) :
    V x = H x := by
  have hi : Set.EqOn H.symm V.symm (T '' D) := by
    intro z hz
    exact H.symm_apply_eq.mpr (by rw [he _ (hf.reverse.inside hz), V.apply_symm_apply])
  have hcl : H x ∈ closure (T '' D) :=
    image_closure_subset_closure_image T.continuous (image_mono spine_closure_D hx)
  have heq := hi.closure H.symm.continuous V.symm.continuous hcl
  rw [H.symm_apply_apply] at heq
  exact (congrArg V heq).trans (V.apply_symm_apply _)

end
end KestrelSeam
end

/- LocalAssembly -/
section
namespace KestrelSeam
noncomputable section

private theorem local_rescale {K k a : ℝ} {z : ℂ} (ha : 0 < a)
    (hk : 1 < k) (hsq : k * k = K)
    (up : a ≤ k * conformal z) (dn : conformal z ≤ k * a)
    (F : ℂ ≃ₜ ℂ) (c : Control k F) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ x y : ℂ, dist (G x) (G y) ≤ K * conformal z * dist x y ∧
        conformal z * dist x y ≤ K * dist (G x) (G y)) ∧
        ∀ w, G w = (a : ℂ) * F w := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨F.trans (sim a 0 ha'), ?_, fun w => by simp [sim_apply]⟩
  intro x y
  rw [Homeomorph.trans_apply,Homeomorph.trans_apply,sim_dist,Complex.norm_real,
    Real.norm_of_nonneg ha.le, ← hsq]
  have kn : 0 ≤ k := le_trans zero_le_one hk.le
  constructor
  · calc
      _ ≤ a * (k * dist x y) := mul_le_mul_of_nonneg_left (c.1 x y) ha.le
      _ ≤ (k * conformal z) * (k * dist x y) :=
        mul_le_mul_of_nonneg_right up (mul_nonneg kn dist_nonneg)
      _ = _ := by ring
  · calc
      _ ≤ (k*a) * dist x y := mul_le_mul_of_nonneg_right dn dist_nonneg
      _ ≤ (k*a) * (k * dist (F x) (F y)) :=
        mul_le_mul_of_nonneg_left (c.back x y) (mul_nonneg kn ha.le)
      _ = _ := by ring

private theorem local_move_bound {ι : Type} {I : Finset ι} {u v : ι → ℂ}
    {nz : ∀ i, u i ≠ 0} {δ : ℝ} (hδ : 0 < δ) (hu : ∀ i ∈ I, 10 * ‖u i‖ < δ)
    (H : ℂ ≃ₜ ℂ) (off : ∀ z, (∀ i ∈ I, z ∉ sim (u i) (v i) (nz i) '' D) → H z = z)
    (inside : ∀ i ∈ I, ∀ z, H z ∈ sim (u i) (v i) (nz i) '' D ↔
         z ∈ sim (u i) (v i) (nz i) '' D) (z : ℂ) : dist z (H z) < δ := by
  by_cases h : ∃ i ∈ I, z ∈ sim (u i) (v i) (nz i) '' D
  · obtain ⟨i,hi,hz⟩ := h
    have h' := (inside i hi z).mpr hz
    obtain ⟨x,hx,ex⟩ := hz
    obtain ⟨y,hy,ey⟩ := h'
    exact lt_of_le_of_lt (by rw [← ey,← ex, sim_dist]
                             exact mul_le_mul_of_nonneg_left (diamond_pair x y hx hy)
                               (norm_nonneg (u i)) : dist z (H z) ≤ ‖u i‖ * 6)
      (by linarith [hu i hi, norm_nonneg (u i)])
  · rw [off z (fun i hi hz => h ⟨i,hi,hz⟩), dist_self]
    exact hδ

theorem local_of_edge (C : SquareGrid) (S : ScaleSupply) (E : EdgeSupply)
    (W : WorldInstall) : LocalSupply := by
  intro R hR K hK b hb
  let k := Real.sqrt K
  have hsq : k * k = K := Real.mul_self_sqrt (by linarith)
  have hk : 1 < k := by nlinarith [show 0 ≤ k from Real.sqrt_nonneg K]
  obtain ⟨q,hq,hq1,hkq,hpatch⟩ := E k hk
  obtain ⟨s,d,hd,hs,scale⟩ := S q k hq hq1 hk hkq
  let δ := min (d/2) 1
  have hδ : 0 < δ := by unfold δ; positivity
  have hδd : δ ≤ d/2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨ι,I,u,v,A,B,owner,nz,hu,hab,near,side,dis,single⟩ :=
    C (R+2) δ (by linarith) hδ
  let T := fun i => sim (u i) (v i) (nz i)
  let U := fun i => T i '' D
  let V := fun i => T i '' spine
  have patch : ∀ i ∈ I, ∀ l : ℝ, 0 < l → WorldPatch k l (U i) (V i) (s (A i)) (s (B i)) := by
    intro i hi l hl
    have hn : 0 < ‖u i‖ := norm_pos_iff.mpr (nz i)
    have close := (scale (A i) (B i) (lt_trans (hab i hi) (by linarith))).1
    have hp := hpatch _ _ (hs _) (hs _) close (u i) (v i) (nz i) (l/‖u i‖) (div_pos hl hn)
    have hw := world_patch (nz i) hk hp
    rw [mul_div_cancel₀ _ hn.ne'] at hw
    exact hw
  have op : ∀ i ∈ I, IsOpen (U i) := fun i _ => (T i).isOpenMap _ openD
  have incl : ∀ i ∈ I, V i ⊆ closure (U i) := by
    intro i hi
    exact Set.Subset.trans (Set.image_mono spine_closure_D)
      (image_closure_subset_closure_image (T i).continuous)
  obtain ⟨Bad,H,ρ,η,cost,off,inside,hρ,hη,make⟩ :=
    W I U V A B s k b hk.le hb op incl dis patch
  have moveB := local_move_bound (nz := nz) hδ hu H off inside
  refine ⟨Bad,min (ρ/2) 1,η,cost,by positivity,hη,?_⟩
  intro h hp ht
  obtain ⟨P,ctrl,matchP⟩ := make h hp ht
  let rule := fun j w => cell h ((s j : ℂ) * P j w)
  refine ⟨{w | rule (owner (H w)) w}, ?_⟩
  intro z hz r hr hr' away
  obtain ⟨hrρ, hr1⟩ := lt_min_iff.mp hr'
  have bd : ∀ x : ℂ, dist x z < r → ‖H x‖ ≤ R+2 := by
    intro x hx
    have h1 := dist_triangle (H x) x z
    have h2 := dist_triangle (H x) z 0
    rw [dist_zero_right, dist_zero_right] at h2
    rw [dist_comm (H x) x] at h1
    linarith [moveB x]
  have close : dist z (owner (H z)) < d := by
    have h0 := near (H z) (bd z (by simpa using hr))
    linarith [moveB z, dist_triangle z (H z) (owner (H z))]
  obtain ⟨up,dn⟩ := (scale z _ close).2
  obtain ⟨G,hG,hG'⟩ := local_rescale (hs _) hk hsq up dn _ (ctrl (owner (H z)))
  refine ⟨G,hG,?_⟩
  have anchor := anchorChart (nz := nz) (A := A) (B := B) single H rule hr bd
  have hit : ∀ i ∈ I, ∀ x : ℂ, dist x z < r → H x ∈ T i '' spine →
      ∀ w : ℂ, dist w x < 2*r →
      (owner (H w) = A i ∨ owner (H w) = B i) ∧ (rule (A i) w ↔ rule (B i) w) := by
    intro i hi x hx hv w hw
    have hx' : x ∉ Bad := fun hxB => (away x hxB).not_gt hx
    obtain ⟨hwU, hm⟩ := matchP i hi x hv hx' w (by linarith)
    obtain ⟨y,hy,he⟩ := (inside i hi w).mpr hwU
    refine ⟨?_,hm⟩
    rw [← he]
    exact side i hi y hy
  intro w hw
  rw [hG']
  exact anchor hit w hw

end
end KestrelSeam
end

open KestrelSeam in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391508.main) := by
  exact refutation_of_local (local_of_edge squareGrid scaleSupply edgeComplete worldInstall)
