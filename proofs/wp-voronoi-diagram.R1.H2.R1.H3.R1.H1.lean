import OMAReductions.R_wp_voronoi_diagram_R1_H2_R1_H3_R1
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-
# Venkov–McMullen Face-to-Face Lattice Tiling Theorem for Parallelohedra

Proves `OMA.R_wp_voronoi_diagram_R1_H2_R1_H3_R1.H1` (`wp-voronoi-diagram.R1.H2.R1.H3.R1.H1`):
every full-dimensional parallelohedron `P ⊆ ℝ^d` (`d > 0`, `d % 2 = 0`) is centrally symmetric
around an interior point `c ∈ interior P` and admits a lattice tiling `P + lattice b` in which
every nonempty intersection `P ∩ (P + v)` (`v ∈ lattice b \ {0}`) is an exposed face of `P`.

Author: Xavier Butler (with AI research assistance).
-/

namespace ParallelohedronFaceToFaceH1

private def lattice {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range b)

private def IsParallelohedron {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∃ S : Finset (EuclideanSpace ℝ (Fin d)), P = convexHull ℝ (S : Set _)) ∧
    (interior P).Nonempty ∧
    ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x, ∃ v ∈ lattice b, x - v ∈ P) ∧
      ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
        Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise

/- ### Section 1: Midpoint Brunn–Minkowski Inequality and Equality Characterization -/

/-- A bounded nonempty open convex subset of a real normed space. -/
def IsNice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set E) : Prop :=
  A.Nonempty ∧ IsOpen A ∧ Bornology.IsBounded A ∧ Convex ℝ A

/-- The midpoint average `(A + B) / 2` of two subsets. -/
def halfAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (A B : Set E) : Set E :=
  { z | ∃ x ∈ A, ∃ y ∈ B, z = (2⁻¹ : ℝ) • (x + y) }

lemma mem_halfAvg {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E} {z : E} :
    z ∈ halfAvg A B ↔ ∃ x ∈ A, ∃ y ∈ B, z = (2⁻¹ : ℝ) • (x + y) := Iff.rfl

lemma halfAvg_eq_smul_add {E : Type*} [AddCommGroup E] [Module ℝ E] (A B : Set E) :
    halfAvg A B = (2⁻¹ : ℝ) • (A + B) := by
  ext z
  simp only [halfAvg, Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

lemma IsNice.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : IsNice A) : IsNice (-A) := by
  rcases hA with ⟨⟨x, hx⟩, hopen, hbdd, hconv⟩
  refine ⟨⟨-x, by simpa using hx⟩, hopen.neg, hbdd.neg, hconv.neg⟩

lemma IsNice.add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : IsNice A) (t : E) : IsNice ((fun x => x + t) '' A) := by
  rcases hA with ⟨⟨x, hx⟩, hopen, hbdd, hconv⟩
  refine ⟨⟨x + t, x, hx, rfl⟩, (Homeomorph.addRight t).isOpenMap _ hopen, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R + ‖t‖)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    simpa [Metric.mem_closedBall, dist_zero_right] using (norm_add_le y t).trans (add_le_add hyR le_rfl)
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hconv hx₁ hx₂ ha hb hab, ?_⟩
    calc a • x₁ + b • x₂ + t = a • x₁ + b • x₂ + (a + b) • t := by rw [hab, one_smul]
      _ = a • (x₁ + t) + b • (x₂ + t) := by module

lemma IsNice.halfAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : IsNice A) (hB : IsNice B) : IsNice (halfAvg A B) := by
  rw [halfAvg_eq_smul_add]
  rcases hA with ⟨⟨x, hx⟩, hAo, hAb, hAc⟩
  rcases hB with ⟨⟨y, hy⟩, hBo, hBb, hBc⟩
  refine ⟨⟨(2⁻¹ : ℝ) • (x + y), x + y, ⟨x, hx, y, hy, rfl⟩, rfl⟩,
    (Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)).isOpenMap _ hAo.add_right, ?_,
    (hAc.add hBc).smul (2⁻¹ : ℝ)⟩
  obtain ⟨R, hR⟩ := (hAb.add hBb).subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 2⁻¹ * R)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  simpa [Metric.mem_closedBall, dist_zero_right, norm_smul] using
    mul_le_mul_of_nonneg_left hzR (by norm_num : (0 : ℝ) ≤ 2⁻¹)

lemma IsNice.image_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {A : Set E} (hA : IsNice A) :
    IsNice (e '' A) := by
  rcases hA with ⟨⟨x, hx⟩, hAo, hAb, hAc⟩
  refine ⟨⟨e x, x, hx, rfl⟩, e.toHomeomorph.isOpenMap _ hAo,
    e.isometry.lipschitz.isBounded_image hAb, hAc.linear_image e.toLinearMap⟩

lemma IsNice.measure_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsOpenPosMeasure (volume : Measure E)]
    {A : Set E} (hA : IsNice A) : 0 < volume A :=
  hA.2.1.measure_pos volume hA.1

lemma IsNice.measure_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {A : Set E} (hA : IsNice A) : volume A < ⊤ :=
  hA.2.2.1.measure_lt_top

lemma IsNice.volume_toReal_pos {d : ℕ} {A : Set (Fin d → ℝ)} (hA : IsNice A) :
    0 < (volume A).toReal :=
  ENNReal.toReal_pos (IsNice.measure_pos hA).ne' (IsNice.measure_lt_top hA).ne

lemma halfAvg_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    halfAvg A₁ B₁ ⊆ halfAvg A₂ B₂ := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hA hx, y, hB hy, rfl⟩

/-- Key 2-term Hölder / AM-GM inequality driving the Brunn–Minkowski inductive step and equality. -/
lemma holder_two_term_bm {d : ℕ} (hd : 0 < d) {a b VA VB : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hVA : 0 < VA) (hVB : 0 < VB) :
    ((VA ^ (1 / ((d + 1 : ℕ) : ℝ)) + VB ^ (1 / ((d + 1 : ℕ) : ℝ))) / 2) ^ (d + 1) ≤
      ((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ d * ((VA / a + VB / b) / 2) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1R : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  set p : ℝ := (d : ℝ) / ((d + 1 : ℕ) : ℝ)
  set q : ℝ := 1 / ((d + 1 : ℕ) : ℝ)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    rw [← add_div, Nat.cast_add, Nat.cast_one, div_self (ne_of_gt (by positivity : (0 : ℝ) < (d : ℝ) + 1))]
  set X : ℝ := (a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2
  set Y : ℝ := (VA / a + VB / b) / 2
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have h2pq : (2 : ℝ) ^ p * (2 : ℝ) ^ q = 2 := by
    rw [← Real.rpow_add two_pos, hpq, Real.rpow_one]
  have hterm : ∀ {u V : ℝ}, 0 < u → 0 < V →
      (V ^ q / 2) / (X ^ p * Y ^ q) ≤ p * ((u ^ (1 / (d : ℝ)) / 2) / X) + q * ((V / u / 2) / Y) := by
    intro u V hu hV
    have hu_pow : (u ^ (1 / (d : ℝ))) ^ p * (u⁻¹) ^ q = 1 := by
      rw [← Real.rpow_mul hu.le, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]
      have hexp : 1 / (d : ℝ) * p + -q = 0 := by
        dsimp only [p, q]; field_simp [ne_of_gt hdR, ne_of_gt hd1R]; ring
      rw [hexp, Real.rpow_zero]
    have hbase : (V ^ q / 2) / (X ^ p * Y ^ q) =
        ((u ^ (1 / (d : ℝ)) / 2) / X) ^ p * ((V / u / 2) / Y) ^ q := by
      have hXp : ((u ^ (1 / (d : ℝ)) / 2) / X) ^ p = (u ^ (1 / (d : ℝ))) ^ p / 2 ^ p / X ^ p := by
        rw [Real.div_rpow (by positivity) hX.le, Real.div_rpow (by positivity) (by norm_num)]
      have hYq : ((V / u / 2) / Y) ^ q = V ^ q / u ^ q / 2 ^ q / Y ^ q := by
        rw [Real.div_rpow (by positivity) hY.le, Real.div_rpow (by positivity) (by norm_num),
          Real.div_rpow hV.le hu.le]
      rw [hXp, hYq]
      have h1 : (u ^ (1 / (d : ℝ))) ^ p * (u ^ q)⁻¹ = 1 := by
        rwa [← Real.inv_rpow hu.le]
      calc (V ^ q / 2) / (X ^ p * Y ^ q)
          = (V ^ q / (2 ^ p * 2 ^ q)) / (X ^ p * Y ^ q) * ((u ^ (1 / (d : ℝ))) ^ p * (u ^ q)⁻¹) := by
            rw [h2pq, h1, mul_one]
        _ = (u ^ (1 / (d : ℝ))) ^ p / 2 ^ p / X ^ p * (V ^ q / u ^ q / 2 ^ q / Y ^ q) := by
            field_simp [ne_of_gt hX, ne_of_gt hY, (Real.rpow_pos_of_pos hu q).ne',
              (Real.rpow_pos_of_pos two_pos p).ne', (Real.rpow_pos_of_pos two_pos q).ne',
              (Real.rpow_pos_of_pos hX p).ne', (Real.rpow_pos_of_pos hY q).ne']
    rw [hbase]
    exact Real.geom_mean_le_arith_mean2_weighted hp.le hq.le (by positivity) (by positivity) hpq
  have h1 := hterm ha hVA
  have h2 := hterm hb hVB
  have hsum : ((VA ^ q + VB ^ q) / 2) / (X ^ p * Y ^ q) ≤ 1 := by
    have hadd := add_le_add h1 h2
    have hL : (VA ^ q / 2) / (X ^ p * Y ^ q) + (VB ^ q / 2) / (X ^ p * Y ^ q) =
        ((VA ^ q + VB ^ q) / 2) / (X ^ p * Y ^ q) := by ring
    have hR : (p * ((a ^ (1 / (d : ℝ)) / 2) / X) + q * ((VA / a / 2) / Y)) +
        (p * ((b ^ (1 / (d : ℝ)) / 2) / X) + q * ((VB / b / 2) / Y)) = 1 := by
      have hx_eq : (a ^ (1 / (d : ℝ)) / 2) / X + (b ^ (1 / (d : ℝ)) / 2) / X = 1 := by
        dsimp only [X]; field_simp [ne_of_gt hX]
      have hy_eq : (VA / a / 2) / Y + (VB / b / 2) / Y = 1 := by
        dsimp only [Y]; field_simp [ne_of_gt hY]
      calc _ = p * ((a ^ (1 / (d : ℝ)) / 2) / X + (b ^ (1 / (d : ℝ)) / 2) / X) +
              q * ((VA / a / 2) / Y + (VB / b / 2) / Y) := by ring
        _ = p * 1 + q * 1 := by rw [hx_eq, hy_eq]
        _ = 1 := by linarith
    linarith
  have hle : (VA ^ q + VB ^ q) / 2 ≤ X ^ p * Y ^ q :=
    (div_le_one (by positivity)).mp hsum
  have hpow := pow_le_pow_left₀ (by positivity) hle (d + 1)
  have hrhs : (X ^ p * Y ^ q) ^ (d + 1) = X ^ d * Y := by
    rw [mul_pow, ← Real.rpow_natCast (X ^ p), ← Real.rpow_natCast (Y ^ q),
      ← Real.rpow_mul hX.le, ← Real.rpow_mul hY.le]
    have hp1 : p * ((d + 1 : ℕ) : ℝ) = (d : ℝ) := by dsimp only [p]; exact div_mul_cancel₀ _ (ne_of_gt hd1R)
    have hq1 : q * ((d + 1 : ℕ) : ℝ) = 1 := by dsimp only [q]; exact one_div_mul_cancel (ne_of_gt hd1R)
    rw [hp1, hq1, Real.rpow_natCast, Real.rpow_one]
  simpa [hrhs] using hpow

/-- Equality case of `holder_two_term_bm` when `VA = VB = V`: forces `a = b`. -/
lemma holder_two_term_bm_eq {d : ℕ} (hd : 0 < d) {a b V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hV : 0 < V)
    (heq : ((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ d * ((V / a + V / b) / 2) ≤ V) :
    a = b := by
  by_contra hne
  have h1 : (a ^ (1 / (d : ℝ)) * b ^ (1 / (d : ℝ))) ^ d = a * b := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
    rw [one_div_mul_cancel hdR, Real.rpow_one, Real.rpow_one]
  have hstrict_am : a ^ (1 / (d : ℝ)) * b ^ (1 / (d : ℝ)) <
      ((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ 2 := by
    have hdiff : a ^ (1 / (d : ℝ)) ≠ b ^ (1 / (d : ℝ)) := by
      intro h
      have hpow := congr_arg (fun t : ℝ => t ^ d) h
      simp only [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le] at hpow
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
      rw [one_div_mul_cancel hdR, Real.rpow_one, Real.rpow_one] at hpow
      exact hne hpow
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)]
  have hgeo_lt : (a * b) ^ (1 / (2 : ℝ)) < ((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ d := by
    have hsq_pos : 0 < a ^ (1 / (d : ℝ)) * b ^ (1 / (d : ℝ)) := by positivity
    have h2 : (a ^ (1 / (d : ℝ)) * b ^ (1 / (d : ℝ))) ^ d <
        (((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ 2) ^ d :=
      pow_lt_pow_left₀ hstrict_am hsq_pos.le (ne_of_gt hd)
    rw [h1, ← pow_mul, mul_comm 2 d, pow_mul] at h2
    have hsqrt : Real.sqrt (a * b) < ((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ d := by
      rw [Real.sqrt_lt' (by positivity)]
      exact h2
    rwa [Real.sqrt_eq_rpow] at hsqrt
  have harm_ge : V / (a * b) ^ (1 / (2 : ℝ)) ≤ (V / a + V / b) / 2 := by
    have h2 : 2 * Real.sqrt (a * b) ≤ a + b := by
      have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0 := sq_nonneg _
      have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
      rw [hmul]
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    have hcomb : (V / a + V / b) / 2 = V * (a + b) / (2 * (a * b)) := by
      field_simp [ne_of_gt ha, ne_of_gt hb]; ring
    rw [hcomb, ← Real.sqrt_eq_rpow]
    have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
    rw [div_le_div_iff₀ hsqrt_pos (by positivity : 0 < 2 * (a * b))]
    have hsq : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b := Real.mul_self_sqrt (mul_pos ha hb).le
    have h3 : V * (2 * (a * b)) = (V * (2 * Real.sqrt (a * b))) * Real.sqrt (a * b) := by
      rw [mul_assoc, mul_assoc, hsq]
    have h4 : V * (2 * Real.sqrt (a * b)) ≤ V * (a + b) := mul_le_mul_of_nonneg_left h2 hV.le
    calc V * (2 * (a * b)) = (V * (2 * Real.sqrt (a * b))) * Real.sqrt (a * b) := h3
      _ ≤ (V * (a + b)) * Real.sqrt (a * b) := mul_le_mul_of_nonneg_right h4 hsqrt_pos.le
  have hprod : V < ((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ d * ((V / a + V / b) / 2) := by
    have hpos_r : 0 < (V / a + V / b) / 2 := by positivity
    have hpos_s : 0 < (a * b) ^ (1 / (2 : ℝ)) := by positivity
    calc V = (a * b) ^ (1 / (2 : ℝ)) * (V / (a * b) ^ (1 / (2 : ℝ))) := (mul_div_cancel₀ V hpos_s.ne').symm
      _ ≤ (a * b) ^ (1 / (2 : ℝ)) * ((V / a + V / b) / 2) := mul_le_mul_of_nonneg_left harm_ge hpos_s.le
      _ < ((a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ))) / 2) ^ d * ((V / a + V / b) / 2) :=
          mul_lt_mul_of_pos_right hgeo_lt hpos_r
  linarith

/-- Any bounded nonempty open convex subset of `ℝ` is an open interval `Ioo (sInf A) (sSup A)`. -/
lemma isNice_real_eq_Ioo {A : Set ℝ} (hA : IsNice A) :
    A = Ioo (sInf A) (sSup A) ∧ sInf A < sSup A := by
  rcases hA with ⟨⟨x₀, hx₀⟩, hopen, hbdd, hconv⟩
  have hbddA : BddAbove A := hbdd.bddAbove
  have hbddB : BddBelow A := hbdd.bddBelow
  have hlt : sInf A < sSup A := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    have hm1 : x₀ - ε / 2 ∈ A := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    have hm2 : x₀ + ε / 2 ∈ A := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    have h1 : sInf A ≤ x₀ - ε / 2 := csInf_le hbddB hm1
    have h2 : x₀ + ε / 2 ≤ sSup A := le_csSup hbddA hm2
    linarith
  refine ⟨Set.Subset.antisymm ?_ ?_, hlt⟩
  · intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    have hm1 : x - ε / 2 ∈ A := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    have hm2 : x + ε / 2 ∈ A := hball (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hbddB hm1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hbddA hm2)⟩
  · rintro x ⟨hx1, hx2⟩
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hx1
    obtain ⟨b, hb, hbx⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hx2
    exact hconv.ordConnected.out ha hb ⟨hax.le, hbx.le⟩

lemma halfAvg_Ioo {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    halfAvg (Ioo a₁ a₂) (Ioo b₁ b₂) = Ioo ((a₁ + b₁) / 2) ((a₂ + b₂) / 2) := by
  ext z
  simp only [mem_halfAvg, mem_Ioo, smul_eq_mul]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨hz1, hz2⟩
    set t : ℝ := (2 * z - (a₁ + b₁)) / ((a₂ - a₁) + (b₂ - b₁))
    have hden : 0 < (a₂ - a₁) + (b₂ - b₁) := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨a₁ + t * (a₂ - a₁), ⟨by nlinarith, by nlinarith⟩,
      b₁ + t * (b₂ - b₁), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hsum : (a₁ + t * (a₂ - a₁)) + (b₁ + t * (b₂ - b₁)) = 2 * z := by
      have h1 : t * ((a₂ - a₁) + (b₂ - b₁)) = 2 * z - (a₁ + b₁) := div_mul_cancel₀ _ hden.ne'
      linarith
    linarith

/-- The 1D linear isometry `(Fin 1 → ℝ) ≃ₗᵢ[ℝ] ℝ` given by evaluation at `0`. -/
def fin1EquivReal : (Fin 1 → ℝ) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r _ := r
  left_inv x := funext fun i => by fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton]
    rfl

lemma fin1EquivReal_measurePreserving : MeasurePreserving fin1EquivReal volume volume :=
  MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ

/-- The 1D Brunn–Minkowski exact equality on `Fin 1 → ℝ`. -/
lemma brunn_minkowski_half_one {A B : Set (Fin 1 → ℝ)} (hA : IsNice A) (hB : IsNice B) :
    ((volume A).toReal + (volume B).toReal) / 2 = (volume (halfAvg A B)).toReal := by
  have hmp := fin1EquivReal_measurePreserving
  have heA : IsNice (fin1EquivReal '' A) := hA.image_linearIsometryEquiv fin1EquivReal
  have heB : IsNice (fin1EquivReal '' B) := hB.image_linearIsometryEquiv fin1EquivReal
  have heAB : fin1EquivReal '' halfAvg A B = halfAvg (fin1EquivReal '' A) (fin1EquivReal '' B) := by
    ext r
    simp only [Set.mem_image, mem_halfAvg]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨fin1EquivReal x, ⟨x, hx, rfl⟩, fin1EquivReal y, ⟨y, hy, rfl⟩, by rw [map_smul, map_add]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(2⁻¹ : ℝ) • (x + y), ⟨x, hx, y, hy, rfl⟩, by rw [map_smul, map_add]⟩
  have hvol_eq : ∀ S : Set (Fin 1 → ℝ), volume (fin1EquivReal '' S) = volume S := fun S => by
    have hpre : fin1EquivReal ⁻¹' (fin1EquivReal '' S) = S := Set.preimage_image_eq S fin1EquivReal.injective
    have hm := hmp.measure_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fin1EquivReal '' S)
    simpa [hpre] using hm.symm
  obtain ⟨hA_eq, hA_lt⟩ := isNice_real_eq_Ioo heA
  obtain ⟨hB_eq, hB_lt⟩ := isNice_real_eq_Ioo heB
  rw [← hvol_eq A, ← hvol_eq B, ← hvol_eq (halfAvg A B), heAB, hA_eq, hB_eq,
    halfAvg_Ioo hA_lt hB_lt, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Coordinate-0 slice of a subset of `Fin (d + 1) → ℝ`. -/
def slice {d : ℕ} (A : Set (Fin (d + 1) → ℝ)) (s : ℝ) : Set (Fin d → ℝ) :=
  { y | Fin.cons s y ∈ A }

/-- Volume of the coordinate-0 slice at `s`. -/
noncomputable def sliceVol {d : ℕ} (A : Set (Fin (d + 1) → ℝ)) (s : ℝ) : ℝ :=
  (volume (slice A s)).toReal

/-- Coordinate-0 projection of a subset of `Fin (d + 1) → ℝ`. -/
def proj0 {d : ℕ} (A : Set (Fin (d + 1) → ℝ)) : Set ℝ :=
  (fun x : Fin (d + 1) → ℝ => x 0) '' A

lemma piFinSuccAbove_zero_symm_eq {d : ℕ} (p : ℝ × (Fin d → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p =
      Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) 0 p.1 p.2) 0 = p.1
    simp
  · change (Fin.insertNth (α := fun _ : Fin (d + 1) => ℝ) 0 p.1 p.2) j.succ = p.2 j
    simp

lemma continuous_fin_cons {d : ℕ} :
    Continuous (fun p : ℝ × (Fin d → ℝ) => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

lemma isNice_proj0 {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) : IsNice (proj0 A) := by
  rcases hA with ⟨⟨x₀, hx₀⟩, hopen, hbdd, hconv⟩
  refine ⟨⟨x₀ 0, x₀, hx₀, rfl⟩, (isOpenMap_eval (0 : Fin (d + 1))) A hopen, ?_,
    hconv.linear_image (LinearMap.proj (0 : Fin (d + 1)))⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  simpa [Metric.mem_closedBall, dist_zero_right] using (norm_le_pi_norm x 0).trans hxR

lemma isNice_slice {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) {s : ℝ}
    (hs : s ∈ proj0 A) : IsNice (slice A s) := by
  rcases hs with ⟨x₀, hx₀, rfl⟩
  rcases hA with ⟨_, hopen, hbdd, hconv⟩
  have hcons_cont : Continuous (fun y : Fin d → ℝ => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) (x₀ 0) y) :=
    continuous_fin_cons.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨Fin.tail x₀, ?_⟩, hopen.preimage hcons_cont, ?_, ?_⟩
  · change Fin.cons (x₀ 0) (Fin.tail x₀) ∈ A
    rwa [Fin.cons_self_tail]
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := R)).subset ?_
    intro y hy
    have hle : ‖Fin.cons (α := fun _ : Fin (d + 1) => ℝ) (x₀ 0) y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have hyR : ‖y‖ ≤ ‖Fin.cons (α := fun _ : Fin (d + 1) => ℝ) (x₀ 0) y‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      simpa using norm_le_pi_norm (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) (x₀ 0) y) j.succ
    simpa [Metric.mem_closedBall, dist_zero_right] using hyR.trans hle
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change Fin.cons (x₀ 0) (a • y₁ + b • y₂) ∈ A
    have hcomb : Fin.cons (x₀ 0) (a • y₁ + b • y₂) =
        a • Fin.cons (x₀ 0) y₁ + b • Fin.cons (x₀ 0) y₂ := by
      ext i; refine Fin.cases ?_ (fun j => by simp) i
      simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc x₀ 0 = (a + b) * x₀ 0 := by rw [hab, one_mul]
        _ = a * x₀ 0 + b * x₀ 0 := add_mul a b (x₀ 0)
    rw [hcomb]
    exact hconv hy₁ hy₂ ha hb hab

lemma slice_eq_empty_of_not_mem_proj0 {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} {s : ℝ}
    (hs : s ∉ proj0 A) : slice A s = ∅ := by
  ext y; simp only [slice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hy
  exact hs ⟨Fin.cons s y, hy, by simp⟩

lemma halfAvg_slice_subset {d : ℕ} {A B : Set (Fin (d + 1) → ℝ)} (s t : ℝ) :
    halfAvg (slice A s) (slice B t) ⊆ slice (halfAvg A B) ((s + t) / 2) := by
  rintro z ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  refine ⟨Fin.cons s y₁, hy₁, Fin.cons t y₂, hy₂, ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => by simp only [Fin.cons_succ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]) i
  simp only [Fin.cons_zero, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Key boundary-slice identity: for `s ∈ proj0 A` (`A` nice), `{y | Fin.cons s y ∈ closure A} = closure (slice A s)`. -/
lemma closure_slice_eq {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) {s : ℝ}
    (hs : s ∈ proj0 A) :
    { y : Fin d → ℝ | Fin.cons s y ∈ closure A } = closure (slice A s) := by
  have hcons_cont : Continuous (fun y : Fin d → ℝ => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s y) :=
    continuous_fin_cons.comp (continuous_const.prodMk continuous_id)
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨y₀, hy₀⟩ := (isNice_slice hA hs).1
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / (2 * (dist y₀ y + 1)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set y' : Fin d → ℝ := (1 - δ) • y + δ • y₀
    have hy'_mem : y' ∈ slice A s := by
      change Fin.cons s ((1 - δ) • y + δ • y₀) ∈ A
      have hcomb : Fin.cons s ((1 - δ) • y + δ • y₀) =
          (1 - δ) • Fin.cons s y + δ • Fin.cons s y₀ := by
        ext i; refine Fin.cases ?_ (fun j => by simp) i
        simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcomb]
      have hmem := hA.2.2.2.openSegment_closure_interior_subset_interior hy
        (by rw [hA.2.1.interior_eq]; exact hy₀)
      rw [hA.2.1.interior_eq] at hmem
      exact hmem ⟨1 - δ, δ, by linarith, hδ0, by ring, rfl⟩
    refine ⟨y', hy'_mem, ?_⟩
    have hdist : dist y y' = δ * dist y₀ y := by
      rw [dist_eq_norm, show y - y' = δ • (y - y₀) by dsimp only [y']; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, ← dist_eq_norm, dist_comm]
    rw [hdist]
    have hδ_le : δ ≤ ε / (2 * (dist y₀ y + 1)) := min_le_right _ _
    have h1 : δ * dist y₀ y ≤ (ε / (2 * (dist y₀ y + 1))) * (dist y₀ y + 1) :=
      mul_le_mul hδ_le (by linarith) dist_nonneg (by positivity)
    have h2 : (ε / (2 * (dist y₀ y + 1))) * (dist y₀ y + 1) = ε / 2 := by
      field_simp [ne_of_gt (by positivity : 0 < dist y₀ y + 1)]
    linarith
  · exact closure_minimal (fun y hy => subset_closure hy) (isClosed_closure.preimage hcons_cont)

/-- Continuity of `sliceVol A` on `proj0 A` via dominated convergence and `Convex.addHaar_frontier`. -/
lemma continuousOn_sliceVol {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) :
    ContinuousOn (sliceVol A) (proj0 A) := by
  have hproj_open : IsOpen (proj0 A) := (isNice_proj0 hA).2.1
  obtain ⟨R, hR⟩ := hA.2.2.1.subset_closedBall 0
  set B : Set (Fin d → ℝ) := Metric.closedBall 0 R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := Metric.isBounded_closedBall.measure_lt_top
  have hsub_B : ∀ s : ℝ, slice A s ⊆ B := fun s y hy => by
    have h1 : ‖Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have h2 : ‖y‖ ≤ ‖Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s y‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j; simpa using norm_le_pi_norm (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s y) j.succ
    simpa [B, Metric.mem_closedBall, dist_zero_right] using h2.trans h1
  intro s₀ hs₀
  rw [continuousWithinAt_iff_continuousAt (hproj_open.mem_nhds hs₀), Metric.continuousAt_iff']
  have htend : Tendsto (fun s : ℝ => ∫ y : Fin d → ℝ, (slice A s).indicator (1 : (Fin d → ℝ) → ℝ) y)
      (𝓝 s₀) (𝓝 (∫ y : Fin d → ℝ, (slice A s₀).indicator (1 : (Fin d → ℝ) → ℝ) y)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := B.indicator (1 : (Fin d → ℝ) → ℝ)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun s => ?_
      have hmeas : MeasurableSet (slice A s) := by
        by_cases hs : s ∈ proj0 A
        · exact (isNice_slice hA hs).2.1.measurableSet
        · rw [slice_eq_empty_of_not_mem_proj0 hs]; exact MeasurableSet.empty
      exact aestronglyMeasurable_const.indicator hmeas
    · refine Eventually.of_forall fun s => Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ slice A s
      · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub_B s hy)]
      · rw [Set.indicator_of_notMem hy, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
    · exact (integrableOn_const hB_fin.ne).integrable_indicator hB_meas
    · have hfr : volume (frontier (slice A s₀)) = 0 :=
        (isNice_slice hA hs₀).2.2.2.addHaar_frontier volume
      filter_upwards [compl_mem_ae_iff.mpr hfr] with y hy
      change y ∉ frontier (slice A s₀) at hy
      have hcont : Continuous (fun s : ℝ => Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s y) :=
        continuous_fin_cons.comp (continuous_id.prodMk continuous_const)
      by_cases hmem : y ∈ slice A s₀
      · have hev : ∀ᶠ s in 𝓝 s₀, y ∈ slice A s :=
          hcont.continuousAt.eventually (hA.2.1.mem_nhds hmem)
        refine tendsto_const_nhds.congr' (hev.mono fun s hs => ?_)
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
      · have hnot_cl : y ∉ closure (slice A s₀) := by
          intro hcl
          have hint : y ∉ interior (slice A s₀) := by rwa [(isNice_slice hA hs₀).2.1.interior_eq]
          exact hy ⟨hcl, hint⟩
        have hnot_clA : Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s₀ y ∉ closure A := by
          intro hclA
          exact hnot_cl (by rw [← closure_slice_eq hA hs₀]; exact hclA)
        have hev : ∀ᶠ s in 𝓝 s₀, y ∉ slice A s :=
          (hcont.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hnot_clA)).mono
            fun s hs hmem' => hs (subset_closure hmem')
        refine tendsto_const_nhds.congr' (hev.mono fun s hs => ?_)
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hs]
  have hrew : ∀ s : ℝ, (∫ y : Fin d → ℝ, (slice A s).indicator (1 : (Fin d → ℝ) → ℝ) y) = sliceVol A s := fun s => by
    have hmeas : MeasurableSet (slice A s) := by
      by_cases hs : s ∈ proj0 A
      · exact (isNice_slice hA hs).2.1.measurableSet
      · rw [slice_eq_empty_of_not_mem_proj0 hs]; exact MeasurableSet.empty
    rw [integral_indicator_one hmeas, Measure.real_def]; rfl
  simp_rw [hrew] at htend
  exact Metric.tendsto_nhds.mp htend

/-- Integrability of `sliceVol A` on `ℝ` for a nice set `A`. -/
lemma integrable_sliceVol {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) :
    Integrable (sliceVol A) volume := by
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have hintA : Integrable (A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ)) volume :=
    (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA.2.1.measurableSet
  have hint_prod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
      A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ) (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2))
      (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm.measurableEmbedding).mpr hintA
    rw [Measure.volume_eq_prod] at h
    exact h.congr (Eventually.of_forall fun p => by simp only [Function.comp_apply, piFinSuccAbove_zero_symm_eq])
  have h1 := hint_prod.integral_prod_left
  have hEq : (fun s : ℝ => ∫ y : Fin d → ℝ, A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ) (Fin.cons s y)) =
      sliceVol A := by
    ext s
    have hmeas : MeasurableSet (slice A s) := by
      by_cases hs : s ∈ proj0 A
      · exact (isNice_slice hA hs).2.1.measurableSet
      · rw [slice_eq_empty_of_not_mem_proj0 hs]; exact MeasurableSet.empty
    have h2 : (fun y : Fin d → ℝ => A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ) (Fin.cons s y)) =
        (slice A s).indicator (1 : (Fin d → ℝ) → ℝ) := by
      ext y; by_cases hy : Fin.cons s y ∈ A <;> simp [slice, hy]
    rw [h2, integral_indicator_one hmeas, Measure.real_def]; rfl
  rwa [hEq] at h1

/-- Fubini formula for `(volume A).toReal` via coordinate-0 slices. -/
lemma volume_eq_integral_sliceVol {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) :
    (volume A).toReal = ∫ s in sInf (proj0 A)..sSup (proj0 A), sliceVol A s := by
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have hA_meas : MeasurableSet A := hA.2.1.measurableSet
  have h1 : (volume A).toReal = ∫ x : Fin (d + 1) → ℝ, A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ) x := by
    rw [integral_indicator_one hA_meas, Measure.real_def]
  rw [h1, ← hmp.integral_comp']
  have hintA : Integrable (A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ)) volume :=
    (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA_meas
  have hint_prod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
      A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ) (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2))
      (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm.measurableEmbedding).mpr hintA
    rw [Measure.volume_eq_prod] at h
    exact h.congr (Eventually.of_forall fun p => by simp only [Function.comp_apply, piFinSuccAbove_zero_symm_eq])
  have h2 : (∫ p : ℝ × (Fin d → ℝ), A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p)) =
      ∫ s : ℝ, ∫ y : Fin d → ℝ, A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ)
        (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s y) := by
    simp_rw [piFinSuccAbove_zero_symm_eq]
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod _ hint_prod
  rw [h2]
  have hinner : ∀ s : ℝ,
      (∫ y : Fin d → ℝ, A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ) (Fin.cons s y)) = sliceVol A s := fun s => by
    have hmeas : MeasurableSet (slice A s) := by
      by_cases hs : s ∈ proj0 A
      · exact (isNice_slice hA hs).2.1.measurableSet
      · rw [slice_eq_empty_of_not_mem_proj0 hs]; exact MeasurableSet.empty
    have hEq : (fun y : Fin d → ℝ => A.indicator (1 : (Fin (d + 1) → ℝ) → ℝ) (Fin.cons s y)) =
        (slice A s).indicator (1 : (Fin d → ℝ) → ℝ) := by
      ext y; by_cases hy : Fin.cons s y ∈ A <;> simp [slice, hy]
    rw [hEq, integral_indicator_one hmeas, Measure.real_def]; rfl
  simp_rw [hinner]
  obtain ⟨hproj_eq, hproj_lt⟩ := isNice_real_eq_Ioo (isNice_proj0 hA)
  have hsupp : ∀ s : ℝ, s ∉ Ioc (sInf (proj0 A)) (sSup (proj0 A)) → sliceVol A s = 0 := fun s hs => by
    by_cases hs' : s ∈ proj0 A
    · exfalso; rw [hproj_eq] at hs'; exact hs ⟨hs'.1, hs'.2.le⟩
    · simp [sliceVol, slice_eq_empty_of_not_mem_proj0 hs']
  rw [intervalIntegral.integral_of_le hproj_lt.le]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm

/-- Integrability of `s ↦ s * sliceVol A s` and slice Fubini for `∫ x in A, x 0`. -/
lemma integrable_mul_sliceVol_and_coord0 {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) :
    Integrable (fun s : ℝ => s * sliceVol A s) volume ∧
      (∫ x in A, x 0) = ∫ s in sInf (proj0 A)..sSup (proj0 A), s * sliceVol A s := by
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have hA_meas : MeasurableSet A := hA.2.1.measurableSet
  obtain ⟨R, hR⟩ := hA.2.2.1.subset_closedBall 0
  have hint_x0 : Integrable (A.indicator (fun x : Fin (d + 1) → ℝ => x 0)) volume := by
    refine Integrable.mono'
      (((integrableOn_const (C := (1 : ℝ)) hA.measure_lt_top.ne).integrable_indicator hA_meas).const_mul R)
      ((continuous_apply 0).aestronglyMeasurable.indicator hA_meas) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, mul_one]
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
      exact (norm_le_pi_norm x 0).trans hxR
    · simp [Set.indicator_of_notMem hx]
  have hint_prod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
      A.indicator (fun x : Fin (d + 1) → ℝ => x 0) (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2))
      (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm.measurableEmbedding).mpr hint_x0
    rw [Measure.volume_eq_prod] at h
    exact h.congr (Eventually.of_forall fun p => by simp only [Function.comp_apply, piFinSuccAbove_zero_symm_eq])
  have hinner : ∀ s : ℝ,
      (∫ y : Fin d → ℝ, A.indicator (fun x : Fin (d + 1) → ℝ => x 0) (Fin.cons s y)) = s * sliceVol A s := fun s => by
    have hmeas : MeasurableSet (slice A s) := by
      by_cases hs : s ∈ proj0 A
      · exact (isNice_slice hA hs).2.1.measurableSet
      · rw [slice_eq_empty_of_not_mem_proj0 hs]; exact MeasurableSet.empty
    have hEq : (fun y : Fin d → ℝ => A.indicator (fun x : Fin (d + 1) → ℝ => x 0) (Fin.cons s y)) =
        fun y => s * (slice A s).indicator (1 : (Fin d → ℝ) → ℝ) y := by
      ext y; by_cases hy : Fin.cons s y ∈ A <;> simp [slice, hy]
    rw [hEq, integral_const_mul, integral_indicator_one hmeas, Measure.real_def]; rfl
  refine ⟨?_, ?_⟩
  · have h1 := hint_prod.integral_prod_left
    have hfun : (fun s : ℝ => ∫ y : Fin d → ℝ, A.indicator (fun x : Fin (d + 1) → ℝ => x 0) (Fin.cons s y)) =
        fun s => s * sliceVol A s := funext hinner
    rwa [hfun] at h1
  · rw [← integral_indicator hA_meas, ← hmp.integral_comp']
    have h2 : (∫ p : ℝ × (Fin d → ℝ), A.indicator (fun x : Fin (d + 1) → ℝ => x 0)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p)) =
        ∫ s : ℝ, ∫ y : Fin d → ℝ, A.indicator (fun x : Fin (d + 1) → ℝ => x 0)
          (Fin.cons (α := fun _ : Fin (d + 1) => ℝ) s y) := by
      simp_rw [piFinSuccAbove_zero_symm_eq]
      rw [Measure.volume_eq_prod]
      exact MeasureTheory.integral_prod _ hint_prod
    rw [h2]
    simp_rw [hinner]
    obtain ⟨hproj_eq, hproj_lt⟩ := isNice_real_eq_Ioo (isNice_proj0 hA)
    have hsupp : ∀ s : ℝ, s ∉ Ioc (sInf (proj0 A)) (sSup (proj0 A)) → s * sliceVol A s = 0 := fun s hs => by
      by_cases hs' : s ∈ proj0 A
      · exfalso; rw [hproj_eq] at hs'; exact hs ⟨hs'.1, hs'.2.le⟩
      · simp [sliceVol, slice_eq_empty_of_not_mem_proj0 hs']
    rw [intervalIntegral.integral_of_le hproj_lt.le]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm

/-- Elementary 1D FTC substitution `∫ u in a..b, g (z u) * z' u = ∫ t in z a..z b, g t`. -/
lemma intervalIntegral_comp_mul_deriv_ftc {a b c d : ℝ} {z z' g : ℝ → ℝ}
    (hab : a ≤ b) (hmaps : MapsTo z (Icc a b) (Ioo c d))
    (hz : ∀ u ∈ Icc a b, HasDerivAt z (z' u) u)
    (hz'_cont : ContinuousOn z' (Icc a b))
    (hg_cont : ContinuousOn g (Ioo c d)) :
    (∫ u in a..b, g (z u) * z' u) = ∫ t in z a..z b, g t := by
  have hz_cont : ContinuousOn z (Icc a b) := fun u hu => (hz u hu).continuousAt.continuousWithinAt
  have hza_mem : z a ∈ Ioo c d := hmaps (left_mem_Icc.mpr hab)
  set G : ℝ → ℝ := fun r => ∫ t in z a..r, g t
  have hG_deriv : ∀ r ∈ Ioo c d, HasDerivAt G (g r) r := fun r hr => by
    have hsub : Set.uIcc (z a) r ⊆ Ioo c d := fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hza_mem.1 h1, lt_of_le_of_lt h2 hr.2⟩
      · exact ⟨lt_of_lt_of_le hr.1 h1, lt_of_le_of_lt h2 hza_mem.2⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono hsub).intervalIntegrable)
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hcomp_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt (G ∘ z) (g (z u) * z' u) u := fun u hu => by
    rw [Set.uIcc_of_le hab] at hu
    exact (hG_deriv (z u) (hmaps hu)).comp u (hz u hu)
  have hint : IntervalIntegrable (fun u => g (z u) * z' u) volume a b :=
    ((hg_cont.comp hz_cont hmaps).mul hz'_cont).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint]
  simp [G]

/-- Cumulative slice-mass function and its smooth strictly increasing quantile inverse
`x_A : (0, 1) → (sInf (proj0 A), sSup (proj0 A))`. -/
lemma exists_quantile_slice {d : ℕ} {A : Set (Fin (d + 1) → ℝ)} (hA : IsNice A) :
    ∃ x : ℝ → ℝ,
      MapsTo x (Ioo 0 1) (Ioo (sInf (proj0 A)) (sSup (proj0 A))) ∧
      StrictMonoOn x (Ioo 0 1) ∧
      (∀ u ∈ Ioo 0 1, HasDerivAt x ((volume A).toReal / sliceVol A (x u)) u) ∧
      (∀ u ∈ Ioo 0 1, (∫ s in sInf (proj0 A)..x u, sliceVol A s) = u * (volume A).toReal) ∧
      Tendsto x (𝓝[>] 0) (𝓝 (sInf (proj0 A))) ∧
      Tendsto x (𝓝[<] 1) (𝓝 (sSup (proj0 A))) := by
  obtain ⟨hproj_eq, hlt⟩ := isNice_real_eq_Ioo (isNice_proj0 hA)
  set a₁ : ℝ := sInf (proj0 A)
  set a₂ : ℝ := sSup (proj0 A)
  set V : ℝ := (volume A).toReal
  have hV : 0 < V := hA.volume_toReal_pos
  have hsv_cont : ContinuousOn (sliceVol A) (Ioo a₁ a₂) := by
    rw [← hproj_eq]; exact continuousOn_sliceVol hA
  have hsv_pos : ∀ r ∈ Ioo a₁ a₂, 0 < sliceVol A r := fun r hr => by
    have hr' : r ∈ proj0 A := by rwa [hproj_eq]
    exact (isNice_slice hA hr').volume_toReal_pos
  have hsv_int_vol : Integrable (sliceVol A) volume := integrable_sliceVol hA
  set F : ℝ → ℝ := fun r => (∫ s in a₁..r, sliceVol A s) / V
  have hFa1 : F a₁ = 0 := by simp [F]
  have hFa2 : F a₂ = 1 := by
    dsimp only [F]
    rw [← volume_eq_integral_sliceVol hA, div_self hV.ne']
  have hF_deriv : ∀ r ∈ Ioo a₁ a₂, HasDerivAt F (sliceVol A r / V) r := fun r hr => by
    have h1 : HasDerivAt (fun t => ∫ s in a₁..t, sliceVol A s) (sliceVol A r) r :=
      intervalIntegral.integral_hasDerivAt_right hsv_int_vol.intervalIntegrable
        (hsv_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hsv_cont.continuousAt (isOpen_Ioo.mem_nhds hr))
    exact h1.div_const V
  have hF_cont : ContinuousOn F (Icc a₁ a₂) :=
    ((intervalIntegral.continuous_primitive (a := a₁) fun _ _ => hsv_int_vol.intervalIntegrable).div_const V).continuousOn
  have hF_strict : StrictMonoOn F (Icc a₁ a₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc a₁ a₂) hF_cont fun r hr => by
      rw [interior_Icc] at hr
      rw [(hF_deriv r hr).deriv]
      exact div_pos (hsv_pos r hr) hV
  have hF_surj : Ioo 0 1 ⊆ F '' Ioo a₁ a₂ := by
    intro u hu
    have himg := intermediate_value_Icc hlt.le hF_cont
    rw [hFa1, hFa2] at himg
    obtain ⟨r, hr, hFr⟩ := himg ⟨hu.1.le, hu.2.le⟩
    have hr1 : a₁ < r := by
      rcases eq_or_lt_of_le hr.1 with rfl | h
      · linarith [hFa1, hu.1]
      · exact h
    have hr2 : r < a₂ := by
      rcases eq_or_lt_of_le hr.2 with rfl | h
      · linarith [hFa2, hu.2]
      · exact h
    exact ⟨r, ⟨hr1, hr2⟩, hFr⟩
  classical
  let x : ℝ → ℝ := fun u => if h : u ∈ Ioo 0 1 then (hF_surj h).choose else a₁
  have hx_mem : MapsTo x (Ioo 0 1) (Ioo a₁ a₂) := fun u hu => by
    dsimp only [x]; rw [dif_pos hu]; exact (hF_surj hu).choose_spec.1
  have hFx : ∀ u ∈ Ioo 0 1, F (x u) = u := fun u hu => by
    dsimp only [x]; rw [dif_pos hu]; exact (hF_surj hu).choose_spec.2
  have hx_strict : StrictMonoOn x (Ioo 0 1) := by
    intro u hu v hv huv
    by_contra hle
    push Not at hle
    have h1 := hF_strict.monotoneOn ⟨(hx_mem hv).1.le, (hx_mem hv).2.le⟩
      ⟨(hx_mem hu).1.le, (hx_mem hu).2.le⟩ hle
    rw [hFx u hu, hFx v hv] at h1
    linarith
  have hx_inv : ∀ r ∈ Ioo a₁ a₂, x (F r) = r := fun r hr => by
    have hFr_mem : F r ∈ Ioo 0 1 := by
      rw [← hFa1, ← hFa2]
      exact ⟨hF_strict (left_mem_Icc.mpr hlt.le) ⟨hr.1.le, hr.2.le⟩ hr.1,
        hF_strict ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.mpr hlt.le) hr.2⟩
    exact hF_strict.injOn ⟨(hx_mem hFr_mem).1.le, (hx_mem hFr_mem).2.le⟩
      ⟨hr.1.le, hr.2.le⟩ (hFx _ hFr_mem)
  have hx_cont : ContinuousOn x (Ioo 0 1) := by
    intro u hu
    rw [continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds hu), Metric.continuousAt_iff]
    intro ε hε
    set r := x u
    have hr : r ∈ Ioo a₁ a₂ := hx_mem hu
    set r₁ : ℝ := max ((a₁ + r) / 2) (r - ε / 2)
    set r₂ : ℝ := min ((r + a₂) / 2) (r + ε / 2)
    have hr₁_mem : r₁ ∈ Ioo a₁ a₂ := ⟨lt_of_lt_of_le (by linarith [hr.1]) (le_max_left _ _),
      lt_trans (max_lt (by linarith [hr.1]) (by linarith)) hr.2⟩
    have hr₂_mem : r₂ ∈ Ioo a₁ a₂ := ⟨lt_trans hr.1 (lt_min (by linarith [hr.2]) (by linarith)),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hr.2])⟩
    have hu₁ : F r₁ < u := by
      rw [← hFx u hu]
      exact hF_strict ⟨hr₁_mem.1.le, hr₁_mem.2.le⟩ ⟨hr.1.le, hr.2.le⟩ (max_lt (by linarith [hr.1]) (by linarith))
    have hu₂ : u < F r₂ := by
      rw [← hFx u hu]
      exact hF_strict ⟨hr.1.le, hr.2.le⟩ ⟨hr₂_mem.1.le, hr₂_mem.2.le⟩ (lt_min (by linarith [hr.2]) (by linarith))
    set δ : ℝ := min (u - F r₁) (F r₂ - u)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨min δ (min u (1 - u)), lt_min hδ (lt_min hu.1 (by linarith [hu.2])), fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hv_lt : |v - u| < δ := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_mem : v ∈ Ioo 0 1 := by
      have hv2 : |v - u| < min u (1 - u) := lt_of_lt_of_le hv (min_le_right _ _)
      rw [abs_lt] at hv2
      exact ⟨by linarith [min_le_left u (1 - u)], by linarith [min_le_right u (1 - u)]⟩
    rw [abs_lt] at hv_lt
    have hv1 : F r₁ < v := by linarith [min_le_left (u - F r₁) (F r₂ - u)]
    have hv2 : v < F r₂ := by linarith [min_le_right (u - F r₁) (F r₂ - u)]
    have hFr₁_mem : F r₁ ∈ Ioo 0 1 := by
      rw [← hFa1, ← hFa2]
      exact ⟨hF_strict (left_mem_Icc.mpr hlt.le) ⟨hr₁_mem.1.le, hr₁_mem.2.le⟩ hr₁_mem.1,
        hF_strict ⟨hr₁_mem.1.le, hr₁_mem.2.le⟩ (right_mem_Icc.mpr hlt.le) hr₁_mem.2⟩
    have hFr₂_mem : F r₂ ∈ Ioo 0 1 := by
      rw [← hFa1, ← hFa2]
      exact ⟨hF_strict (left_mem_Icc.mpr hlt.le) ⟨hr₂_mem.1.le, hr₂_mem.2.le⟩ hr₂_mem.1,
        hF_strict ⟨hr₂_mem.1.le, hr₂_mem.2.le⟩ (right_mem_Icc.mpr hlt.le) hr₂_mem.2⟩
    have hxv1 : r₁ < x v := by rw [← hx_inv r₁ hr₁_mem]; exact hx_strict hFr₁_mem hv_mem hv1
    have hxv2 : x v < r₂ := by rw [← hx_inv r₂ hr₂_mem]; exact hx_strict hv_mem hFr₂_mem hv2
    rw [abs_lt]
    exact ⟨by linarith [le_max_right ((a₁ + r) / 2) (r - ε / 2)],
      by linarith [min_le_right ((r + a₂) / 2) (r + ε / 2)]⟩
  have hx_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt x (V / sliceVol A (x u)) u := fun u hu => by
    have hne : sliceVol A (x u) / V ≠ 0 := (div_pos (hsv_pos (x u) (hx_mem hu)) hV).ne'
    have hleft : ∀ᶠ v in 𝓝 u, F (x v) = v :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv => hFx v hv
    have hres := HasDerivAt.of_local_left_inverse (hx_cont.continuousAt (isOpen_Ioo.mem_nhds hu))
      (hF_deriv (x u) (hx_mem hu)) hne hleft
    simpa [inv_div] using hres
  have hx_int : ∀ u ∈ Ioo 0 1, (∫ s in a₁..x u, sliceVol A s) = u * V := fun u hu =>
    (div_eq_iff hV.ne').mp (hFx u hu)
  have htend0 : Tendsto x (𝓝[>] 0) (𝓝 a₁) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set r : ℝ := min ((a₁ + a₂) / 2) (a₁ + ε / 2)
    have hr : r ∈ Ioo a₁ a₂ := ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hFr : 0 < F r := by rw [← hFa1]; exact hF_strict (left_mem_Icc.mpr hlt.le) ⟨hr.1.le, hr.2.le⟩ hr.1
    have hFr1 : F r < 1 := by rw [← hFa2]; exact hF_strict ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.mpr hlt.le) hr.2
    filter_upwards [Ioo_mem_nhdsGT hFr] with u hu
    have hu_mem : u ∈ Ioo 0 1 := ⟨hu.1, lt_trans hu.2 hFr1⟩
    have hxu1 : a₁ < x u := (hx_mem hu_mem).1
    have hxu2 : x u < r := by rw [← hx_inv r hr]; exact hx_strict hu_mem ⟨hFr, hFr1⟩ hu.2
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_right ((a₁ + a₂) / 2) (a₁ + ε / 2)]
  have htend1 : Tendsto x (𝓝[<] 1) (𝓝 a₂) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set r : ℝ := max ((a₁ + a₂) / 2) (a₂ - ε / 2)
    have hr : r ∈ Ioo a₁ a₂ := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hFr : 0 < F r := by rw [← hFa1]; exact hF_strict (left_mem_Icc.mpr hlt.le) ⟨hr.1.le, hr.2.le⟩ hr.1
    have hFr1 : F r < 1 := by rw [← hFa2]; exact hF_strict ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.mpr hlt.le) hr.2
    filter_upwards [Ioo_mem_nhdsLT hFr1] with u hu
    have hu_mem : u ∈ Ioo 0 1 := ⟨lt_trans hFr hu.1, hu.2⟩
    have hxu1 : r < x u := by rw [← hx_inv r hr]; exact hx_strict ⟨hFr, hFr1⟩ hu_mem hu.1
    have hxu2 : x u < a₂ := (hx_mem hu_mem).2
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right ((a₁ + a₂) / 2) (a₂ - ε / 2)]
  exact ⟨x, hx_mem, hx_strict, hx_deriv, hx_int, htend0, htend1⟩

/-- Dimension-polymorphic midpoint Brunn–Minkowski inequality for bounded nonempty open convex
sets `A, B ⊆ Fin d → ℝ` (`d ≥ 1`). -/
theorem brunn_minkowski_half_le :
    ∀ (d : ℕ), 0 < d → ∀ {A B : Set (Fin d → ℝ)}, IsNice A → IsNice B →
      ((volume A).toReal ^ (1 / (d : ℝ)) + (volume B).toReal ^ (1 / (d : ℝ))) / 2 ≤
        (volume (halfAvg A B)).toReal ^ (1 / (d : ℝ))
  | 0, hd, _, _, _, _ => (Nat.lt_irrefl 0 hd).elim
  | 1, _, A, B, hA, hB => by
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      exact (brunn_minkowski_half_one hA hB).le
  | d + 2, _, A, B, hA, hB => by
      have hd1 : 0 < d + 1 := Nat.succ_pos d
      obtain ⟨xA, hxA_mem, _, hxA_deriv, _, _, _⟩ := exists_quantile_slice hA
      obtain ⟨xB, hxB_mem, _, hxB_deriv, _, _, _⟩ := exists_quantile_slice hB
      have hAB : IsNice (halfAvg A B) := hA.halfAvg hB
      obtain ⟨hprojA_eq, _⟩ := isNice_real_eq_Ioo (isNice_proj0 hA)
      obtain ⟨hprojB_eq, _⟩ := isNice_real_eq_Ioo (isNice_proj0 hB)
      obtain ⟨hprojAB_eq, hprojAB_lt⟩ := isNice_real_eq_Ioo (isNice_proj0 hAB)
      set VA : ℝ := (volume A).toReal
      set VB : ℝ := (volume B).toReal
      set VAB : ℝ := (volume (halfAvg A B)).toReal
      have hVA : 0 < VA := hA.volume_toReal_pos
      have hVB : 0 < VB := hB.volume_toReal_pos
      have hVAB : 0 < VAB := hAB.volume_toReal_pos
      set z : ℝ → ℝ := fun u => (xA u + xB u) / 2
      set z' : ℝ → ℝ := fun u => (VA / sliceVol A (xA u) + VB / sliceVol B (xB u)) / 2
      have hz_maps : MapsTo z (Ioo 0 1) (Ioo (sInf (proj0 (halfAvg A B))) (sSup (proj0 (halfAvg A B)))) := by
        intro u hu
        rw [← hprojAB_eq]
        obtain ⟨yA, hyA⟩ := (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem hu)).1
        obtain ⟨yB, hyB⟩ := (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem hu)).1
        refine ⟨(2⁻¹ : ℝ) • (Fin.cons (xA u) yA + Fin.cons (xB u) yB),
          ⟨Fin.cons (xA u) yA, hyA, Fin.cons (xB u) yB, hyB, rfl⟩, ?_⟩
        simp only [Pi.smul_apply, Pi.add_apply, Fin.cons_zero, smul_eq_mul, z]; ring
      have hz_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt z (z' u) u := fun u hu =>
        ((hxA_deriv u hu).add (hxB_deriv u hu)).div_const 2
      have hsvA_cont : ContinuousOn (sliceVol A) (Ioo (sInf (proj0 A)) (sSup (proj0 A))) := by
        rw [← hprojA_eq]; exact continuousOn_sliceVol hA
      have hsvB_cont : ContinuousOn (sliceVol B) (Ioo (sInf (proj0 B)) (sSup (proj0 B))) := by
        rw [← hprojB_eq]; exact continuousOn_sliceVol hB
      have hsvAB_cont : ContinuousOn (sliceVol (halfAvg A B))
          (Ioo (sInf (proj0 (halfAvg A B))) (sSup (proj0 (halfAvg A B)))) := by
        rw [← hprojAB_eq]; exact continuousOn_sliceVol hAB
      have hpt : ∀ u ∈ Ioo 0 1,
          ((VA ^ (1 / ((d + 2 : ℕ) : ℝ)) + VB ^ (1 / ((d + 2 : ℕ) : ℝ))) / 2) ^ (d + 2) ≤
            sliceVol (halfAvg A B) (z u) * z' u := by
        intro u hu
        have hAu : IsNice (slice A (xA u)) := isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem hu)
        have hBu : IsNice (slice B (xB u)) := isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem hu)
        have hih := brunn_minkowski_half_le (d + 1) hd1 hAu hBu
        have hmono : (volume (halfAvg (slice A (xA u)) (slice B (xB u)))).toReal ≤ sliceVol (halfAvg A B) (z u) :=
          ENNReal.toReal_mono (isNice_slice hAB (by rw [hprojAB_eq]; exact hz_maps hu)).measure_lt_top.ne
            (measure_mono (halfAvg_slice_subset (xA u) (xB u)))
        have hpow_le : (((sliceVol A (xA u)) ^ (1 / ((d + 1 : ℕ) : ℝ)) +
            (sliceVol B (xB u)) ^ (1 / ((d + 1 : ℕ) : ℝ))) / 2) ^ (d + 1) ≤ sliceVol (halfAvg A B) (z u) := by
          have h1 := pow_le_pow_left₀ (by positivity) hih (d + 1)
          have h2 : ((volume (halfAvg (slice A (xA u)) (slice B (xB u)))).toReal ^
              (1 / ((d + 1 : ℕ) : ℝ))) ^ (d + 1) =
              (volume (halfAvg (slice A (xA u)) (slice B (xB u)))).toReal := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
              one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
          rw [h2] at h1
          exact h1.trans hmono
        have hhold := holder_two_term_bm hd1 hAu.volume_toReal_pos hBu.volume_toReal_pos hVA hVB
        have hz'_pos : 0 < z' u := by
          dsimp only [z']
          have := hAu.volume_toReal_pos; have := hBu.volume_toReal_pos; positivity
        exact hhold.trans (mul_le_mul_of_nonneg_right hpow_le hz'_pos.le)
      set L : ℝ := ((VA ^ (1 / ((d + 2 : ℕ) : ℝ)) + VB ^ (1 / ((d + 2 : ℕ) : ℝ))) / 2) ^ (d + 2)
      have hL_le : L ≤ VAB := by
        by_contra hgt
        push Not at hgt
        have hL_pos : 0 < L := by positivity
        set δ : ℝ := min (1 / 4) ((L - VAB) / (4 * L))
        have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
        have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hIcc_sub : Icc δ (1 - δ) ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_lt_of_le hδ0 hu.1, by linarith [hu.2]⟩
        have hxA_cont : ContinuousOn xA (Icc δ (1 - δ)) :=
          fun u hu => (hxA_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hxB_cont : ContinuousOn xB (Icc δ (1 - δ)) :=
          fun u hu => (hxB_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hz'_cont : ContinuousOn z' (Icc δ (1 - δ)) :=
          ((continuousOn_const.div (hsvA_cont.comp hxA_cont fun u hu => hxA_mem (hIcc_sub hu))
            fun u hu => (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem (hIcc_sub hu))).volume_toReal_pos.ne').add
            (continuousOn_const.div (hsvB_cont.comp hxB_cont fun u hu => hxB_mem (hIcc_sub hu))
            fun u hu => (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem (hIcc_sub hu))).volume_toReal_pos.ne')).div_const 2
        have hsubst := intervalIntegral_comp_mul_deriv_ftc (by linarith : δ ≤ 1 - δ)
          (fun u hu => hz_maps (hIcc_sub hu)) (fun u hu => hz_deriv u (hIcc_sub hu)) hz'_cont hsvAB_cont
        have hz_cont : ContinuousOn z (Icc δ (1 - δ)) :=
          fun u hu => (hz_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hint_rhs : IntervalIntegrable (fun u => sliceVol (halfAvg A B) (z u) * z' u) volume δ (1 - δ) :=
          ((hsvAB_cont.comp hz_cont fun u hu => hz_maps (hIcc_sub hu)).mul hz'_cont).intervalIntegrable_of_Icc
            (by linarith)
        have h1 : (1 - 2 * δ) * L ≤ ∫ u in δ..(1 - δ), sliceVol (halfAvg A B) (z u) * z' u := by
          have hconst : (∫ _ in δ..(1 - δ), L) = (1 - 2 * δ) * L := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [← hconst]
          exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_rhs
            fun u hu => hpt u (hIcc_sub hu)
        have h2 : (∫ t in z δ..z (1 - δ), sliceVol (halfAvg A B) t) ≤ VAB := by
          have hza := hz_maps (hIcc_sub (left_mem_Icc.mpr (by linarith)))
          have hzb := hz_maps (hIcc_sub (right_mem_Icc.mpr (by linarith)))
          have hz_le : z δ ≤ z (1 - δ) := by
            have hmono := monotoneOn_of_deriv_nonneg (convex_Icc δ (1 - δ)) hz_cont
              (fun u hu => (hz_deriv u (hIcc_sub (interior_subset hu))).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hz_deriv u (hIcc_sub (interior_subset hu))).deriv]
                have := (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem (hIcc_sub (interior_subset hu)))).volume_toReal_pos
                have := (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem (hIcc_sub (interior_subset hu)))).volume_toReal_pos
                dsimp only [z']; positivity)
            exact hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
          dsimp only [VAB]
          rw [volume_eq_integral_sliceVol hAB,
            intervalIntegral.integral_of_le hz_le, intervalIntegral.integral_of_le hprojAB_lt.le]
          exact setIntegral_mono_set (integrable_sliceVol hAB).integrableOn
            (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
            (Eventually.of_forall (Set.Ioc_subset_Ioc hza.1.le hzb.2.le))
        rw [hsubst] at h1
        have hδ_bound : 2 * δ * L ≤ (L - VAB) / 2 := by
          have hle1 : δ ≤ (L - VAB) / (4 * L) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ 2 * L)
          have hcalc : (L - VAB) / (4 * L) * (2 * L) = (L - VAB) / 2 := by field_simp [hL_pos.ne']; ring
          linarith
        linarith
      have hr := Real.rpow_le_rpow (by positivity) hL_le (by positivity : 0 ≤ 1 / ((d + 2 : ℕ) : ℝ))
      have hL_pow : L ^ (1 / ((d + 2 : ℕ) : ℝ)) =
          (VA ^ (1 / ((d + 2 : ℕ) : ℝ)) + VB ^ (1 / ((d + 2 : ℕ) : ℝ))) / 2 := by
        dsimp only [L]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d + 1))), Real.rpow_one]
      rwa [hL_pow] at hr

/-- Coordinate-0 support-function equality under Brunn–Minkowski equality in dimension `d ≥ 1`. -/
lemma brunn_minkowski_half_eq_coord0 :
    ∀ (d : ℕ) (hd : 0 < d) {A B : Set (Fin d → ℝ)},
      IsNice A → IsNice B → volume A = volume B → volume (halfAvg A B) ≤ volume A →
      sSup ((fun x : Fin d → ℝ => x ⟨0, hd⟩) '' B) - sSup ((fun x : Fin d → ℝ => x ⟨0, hd⟩) '' A) =
        ((∫ x in B, x ⟨0, hd⟩) - (∫ x in A, x ⟨0, hd⟩)) / (volume A).toReal
  | 0, hd, _, _, _, _, _, _ => (Nat.lt_irrefl 0 hd).elim
  | 1, _, A, B, hA, hB, hvol, _ => by
      have hmp := fin1EquivReal_measurePreserving
      obtain ⟨hA_eq, hA_lt⟩ := isNice_real_eq_Ioo (hA.image_linearIsometryEquiv fin1EquivReal)
      obtain ⟨hB_eq, hB_lt⟩ := isNice_real_eq_Ioo (hB.image_linearIsometryEquiv fin1EquivReal)
      have hvol_eq : ∀ S : Set (Fin 1 → ℝ), volume (fin1EquivReal '' S) = volume S := fun S => by
        have hpre : fin1EquivReal ⁻¹' (fin1EquivReal '' S) = S := Set.preimage_image_eq S fin1EquivReal.injective
        have hm := hmp.measure_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (fin1EquivReal '' S)
        simpa [hpre] using hm.symm
      set a₁ : ℝ := sInf (fin1EquivReal '' A)
      set a₂ : ℝ := sSup (fin1EquivReal '' A)
      set b₁ : ℝ := sInf (fin1EquivReal '' B)
      set b₂ : ℝ := sSup (fin1EquivReal '' B)
      have hlen : a₂ - a₁ = b₂ - b₁ := by
        have h1 : (volume (fin1EquivReal '' A)).toReal = (volume (fin1EquivReal '' B)).toReal := by
          rw [hvol_eq, hvol_eq, hvol]
        rw [hA_eq, hB_eq, Real.volume_Ioo, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at h1
        exact h1
      have hint_eq : ∀ S : Set (Fin 1 → ℝ), IsNice S →
          (∫ x in S, x 0) = ((sSup (fin1EquivReal '' S)) ^ 2 - (sInf (fin1EquivReal '' S)) ^ 2) / 2 := fun S hS => by
        obtain ⟨hS_eq, hS_lt⟩ := isNice_real_eq_Ioo (hS.image_linearIsometryEquiv fin1EquivReal)
        set s₁ : ℝ := sInf (fin1EquivReal '' S)
        set s₂ : ℝ := sSup (fin1EquivReal '' S)
        have h1 : (∫ x in S, x 0) = ∫ r in fin1EquivReal '' S, r := by
          have hm := hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
            (fun r : ℝ => r) (fin1EquivReal '' S)
          rw [Set.preimage_image_eq S fin1EquivReal.injective] at hm
          exact hm
        rw [h1, hS_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS_lt.le]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s₁) (b := s₂)
          (f := fun r : ℝ => r * r / 2) (f' := fun r => r)
          (fun r _ => by
            have hd := ((hasDerivAt_id r).mul (hasDerivAt_id r)).div_const (2 : ℝ)
            simpa [two_mul] using hd)
          (continuous_id.intervalIntegrable s₁ s₂)
        nlinarith [hftc, sq s₁, sq s₂]
      have hVA_eq : (volume A).toReal = a₂ - a₁ := by
        rw [← hvol_eq A, hA_eq, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      change b₂ - a₂ = ((∫ x in B, x 0) - (∫ x in A, x 0)) / (volume A).toReal
      have hB_int : (∫ x in B, x 0) = (b₂ ^ 2 - b₁ ^ 2) / 2 := hint_eq B hB
      have hA_int : (∫ x in A, x 0) = (a₂ ^ 2 - a₁ ^ 2) / 2 := hint_eq A hA
      rw [hB_int, hA_int, hVA_eq]
      have hne : a₂ - a₁ ≠ 0 := by linarith
      rw [eq_div_iff hne]
      have hb1 : b₁ = b₂ - (a₂ - a₁) := by linarith
      rw [hb1]; ring
  | d + 2, _, A, B, hA, hB, hvol, hle => by
      have hd1 : 0 < d + 1 := Nat.succ_pos d
      obtain ⟨xA, hxA_mem, _, hxA_deriv, _, hxA_0, hxA_1⟩ := exists_quantile_slice hA
      obtain ⟨xB, hxB_mem, _, hxB_deriv, _, hxB_0, hxB_1⟩ := exists_quantile_slice hB
      have hAB : IsNice (halfAvg A B) := hA.halfAvg hB
      obtain ⟨hprojA_eq, _⟩ := isNice_real_eq_Ioo (isNice_proj0 hA)
      obtain ⟨hprojB_eq, _⟩ := isNice_real_eq_Ioo (isNice_proj0 hB)
      obtain ⟨hprojAB_eq, hprojAB_lt⟩ := isNice_real_eq_Ioo (isNice_proj0 hAB)
      set V : ℝ := (volume A).toReal
      have hV : 0 < V := hA.volume_toReal_pos
      have hVB_eq : (volume B).toReal = V := by rw [← hvol]
      have hVAB_le : (volume (halfAvg A B)).toReal ≤ V := ENNReal.toReal_mono hA.measure_lt_top.ne hle
      set z : ℝ → ℝ := fun u => (xA u + xB u) / 2
      set z' : ℝ → ℝ := fun u => (V / sliceVol A (xA u) + V / sliceVol B (xB u)) / 2
      have hz_maps : MapsTo z (Ioo 0 1) (Ioo (sInf (proj0 (halfAvg A B))) (sSup (proj0 (halfAvg A B)))) := by
        intro u hu
        rw [← hprojAB_eq]
        obtain ⟨yA, hyA⟩ := (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem hu)).1
        obtain ⟨yB, hyB⟩ := (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem hu)).1
        refine ⟨(2⁻¹ : ℝ) • (Fin.cons (xA u) yA + Fin.cons (xB u) yB),
          ⟨Fin.cons (xA u) yA, hyA, Fin.cons (xB u) yB, hyB, rfl⟩, ?_⟩
        simp only [Pi.smul_apply, Pi.add_apply, Fin.cons_zero, smul_eq_mul, z]; ring
      have hz_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt z (z' u) u := fun u hu => by
        have h2 := hxB_deriv u hu; rw [hVB_eq] at h2
        exact ((hxA_deriv u hu).add h2).div_const 2
      have hsvA_cont : ContinuousOn (sliceVol A) (Ioo (sInf (proj0 A)) (sSup (proj0 A))) := by
        rw [← hprojA_eq]; exact continuousOn_sliceVol hA
      have hsvB_cont : ContinuousOn (sliceVol B) (Ioo (sInf (proj0 B)) (sSup (proj0 B))) := by
        rw [← hprojB_eq]; exact continuousOn_sliceVol hB
      have hsvAB_cont : ContinuousOn (sliceVol (halfAvg A B))
          (Ioo (sInf (proj0 (halfAvg A B))) (sSup (proj0 (halfAvg A B)))) := by
        rw [← hprojAB_eq]; exact continuousOn_sliceVol hAB
      have hpow_slice : ∀ u ∈ Ioo 0 1,
          (((sliceVol A (xA u)) ^ (1 / ((d + 1 : ℕ) : ℝ)) +
            (sliceVol B (xB u)) ^ (1 / ((d + 1 : ℕ) : ℝ))) / 2) ^ (d + 1) ≤ sliceVol (halfAvg A B) (z u) := by
        intro u hu
        have hAu := isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem hu)
        have hBu := isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem hu)
        have hih := brunn_minkowski_half_le (d + 1) hd1 hAu hBu
        have hmono : (volume (halfAvg (slice A (xA u)) (slice B (xB u)))).toReal ≤ sliceVol (halfAvg A B) (z u) :=
          ENNReal.toReal_mono (isNice_slice hAB (by rw [hprojAB_eq]; exact hz_maps hu)).measure_lt_top.ne
            (measure_mono (halfAvg_slice_subset (xA u) (xB u)))
        have h1 := pow_le_pow_left₀ (by positivity) hih (d + 1)
        have h2 : ((volume (halfAvg (slice A (xA u)) (slice B (xB u)))).toReal ^
            (1 / ((d + 1 : ℕ) : ℝ))) ^ (d + 1) =
            (volume (halfAvg (slice A (xA u)) (slice B (xB u)))).toReal := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
            one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
        rw [h2] at h1; exact h1.trans hmono
      have hpt_ge : ∀ u ∈ Ioo 0 1, V ≤ sliceVol (halfAvg A B) (z u) * z' u := fun u hu => by
        have hAu := isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem hu)
        have hBu := isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem hu)
        have hhold := holder_two_term_bm hd1 hAu.volume_toReal_pos hBu.volume_toReal_pos hV hV
        have hL_eq : ((V ^ (1 / ((d + 2 : ℕ) : ℝ)) + V ^ (1 / ((d + 2 : ℕ) : ℝ))) / 2) ^ (d + 2) = V := by
          rw [show (V ^ (1 / ((d + 2 : ℕ) : ℝ)) + V ^ (1 / ((d + 2 : ℕ) : ℝ))) / 2 =
            V ^ (1 / ((d + 2 : ℕ) : ℝ)) by ring, ← Real.rpow_natCast, ← Real.rpow_mul hV.le,
            one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (d + 1))), Real.rpow_one]
        rw [hL_eq] at hhold
        have hz'_pos : 0 < z' u := by
          dsimp only [z']; have := hAu.volume_toReal_pos; have := hBu.volume_toReal_pos; positivity
        exact hhold.trans (mul_le_mul_of_nonneg_right (hpow_slice u hu) hz'_pos.le)
      have hslice_eq : ∀ u ∈ Ioo 0 1, sliceVol A (xA u) = sliceVol B (xB u) := by
        intro u₀ hu₀
        by_contra hne
        have hAu₀ := isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem hu₀)
        have hBu₀ := isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem hu₀)
        have hstrict_hold : V < (((sliceVol A (xA u₀)) ^ (1 / ((d + 1 : ℕ) : ℝ)) +
            (sliceVol B (xB u₀)) ^ (1 / ((d + 1 : ℕ) : ℝ))) / 2) ^ (d + 1) * z' u₀ := by
          by_contra hle'
          push Not at hle'
          exact hne (holder_two_term_bm_eq hd1 hAu₀.volume_toReal_pos hBu₀.volume_toReal_pos hV hle')
        have hz'_pos : 0 < z' u₀ := by
          dsimp only [z']; have := hAu₀.volume_toReal_pos; have := hBu₀.volume_toReal_pos; positivity
        have hstrict : V < sliceVol (halfAvg A B) (z u₀) * z' u₀ :=
          lt_of_lt_of_le hstrict_hold (mul_le_mul_of_nonneg_right (hpow_slice u₀ hu₀) hz'_pos.le)
        set η : ℝ := (sliceVol (halfAvg A B) (z u₀) * z' u₀ - V) / 2
        have hη : 0 < η := by dsimp only [η]; linarith
        have hcont_g : ContinuousAt (fun u => sliceVol (halfAvg A B) (z u) * z' u) u₀ := by
          have h1 := (hsvAB_cont.continuousAt (isOpen_Ioo.mem_nhds (hz_maps hu₀))).comp
            (hz_deriv u₀ hu₀).continuousAt
          have h2A := (hsvA_cont.continuousAt (isOpen_Ioo.mem_nhds (hxA_mem hu₀))).comp
            (hxA_deriv u₀ hu₀).continuousAt
          have h2B := (hsvB_cont.continuousAt (isOpen_Ioo.mem_nhds (hxB_mem hu₀))).comp
            (hxB_deriv u₀ hu₀).continuousAt
          have h2 : ContinuousAt z' u₀ :=
            ((continuousAt_const.div h2A hAu₀.volume_toReal_pos.ne').add
              (continuousAt_const.div h2B hBu₀.volume_toReal_pos.ne')).div_const 2
          exact h1.mul h2
        obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont_g η hη
        set r : ℝ := min (ρ / 2) (min (u₀ / 2) ((1 - u₀) / 2))
        have hr : 0 < r := lt_min (half_pos hρ) (lt_min (half_pos hu₀.1) (half_pos (by linarith [hu₀.2])))
        have hu₀_r1 : 0 < u₀ - r := by linarith [min_le_left (u₀ / 2) ((1 - u₀) / 2), min_le_right (ρ / 2) (min (u₀ / 2) ((1 - u₀) / 2))]
        have hu₀_r2 : u₀ + r < 1 := by linarith [min_le_right (u₀ / 2) ((1 - u₀) / 2), min_le_right (ρ / 2) (min (u₀ / 2) ((1 - u₀) / 2))]
        set δ : ℝ := min (u₀ - r) (min (1 - (u₀ + r)) (r * η / (4 * V)))
        have hδ0 : 0 < δ := lt_min hu₀_r1 (lt_min (by linarith) (div_pos (mul_pos hr hη) (by positivity)))
        have hδ_le1 : δ ≤ u₀ - r := min_le_left _ _
        have hδ_le2 : u₀ + r ≤ 1 - δ := by linarith [min_le_left (1 - (u₀ + r)) (r * η / (4 * V)), min_le_right (u₀ - r) (min (1 - (u₀ + r)) (r * η / (4 * V)))]
        have hIcc_sub : Icc δ (1 - δ) ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_lt_of_le hδ0 hu.1, by linarith [hu.2]⟩
        have hxA_cont : ContinuousOn xA (Icc δ (1 - δ)) :=
          fun u hu => (hxA_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hxB_cont : ContinuousOn xB (Icc δ (1 - δ)) :=
          fun u hu => (hxB_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hz'_cont : ContinuousOn z' (Icc δ (1 - δ)) :=
          ((continuousOn_const.div (hsvA_cont.comp hxA_cont fun u hu => hxA_mem (hIcc_sub hu))
            fun u hu => (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem (hIcc_sub hu))).volume_toReal_pos.ne').add
            (continuousOn_const.div (hsvB_cont.comp hxB_cont fun u hu => hxB_mem (hIcc_sub hu))
            fun u hu => (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem (hIcc_sub hu))).volume_toReal_pos.ne')).div_const 2
        have hz_cont : ContinuousOn z (Icc δ (1 - δ)) :=
          fun u hu => (hz_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hg_cont : ContinuousOn (fun u => sliceVol (halfAvg A B) (z u) * z' u) (Icc δ (1 - δ)) :=
          (hsvAB_cont.comp hz_cont fun u hu => hz_maps (hIcc_sub hu)).mul hz'_cont
        have hsubst := intervalIntegral_comp_mul_deriv_ftc (by linarith : δ ≤ 1 - δ)
          (fun u hu => hz_maps (hIcc_sub hu)) (fun u hu => hz_deriv u (hIcc_sub hu)) hz'_cont hsvAB_cont
        have hint1 : IntervalIntegrable (fun u => sliceVol (halfAvg A B) (z u) * z' u) volume δ (u₀ - r) :=
          (hg_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hδ_le1
        have hint2 : IntervalIntegrable (fun u => sliceVol (halfAvg A B) (z u) * z' u) volume (u₀ - r) (u₀ + r) :=
          (hg_cont.mono (Icc_subset_Icc hδ_le1 hδ_le2)).intervalIntegrable_of_Icc (by linarith)
        have hint3 : IntervalIntegrable (fun u => sliceVol (halfAvg A B) (z u) * z' u) volume (u₀ + r) (1 - δ) :=
          (hg_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hδ_le2
        have hsplit : (∫ u in δ..(1 - δ), sliceVol (halfAvg A B) (z u) * z' u) =
            (∫ u in δ..(u₀ - r), sliceVol (halfAvg A B) (z u) * z' u) +
            (∫ u in (u₀ - r)..(u₀ + r), sliceVol (halfAvg A B) (z u) * z' u) +
            (∫ u in (u₀ + r)..(1 - δ), sliceVol (halfAvg A B) (z u) * z' u) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
            ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have hb1 : (u₀ - r - δ) * V ≤ ∫ u in δ..(u₀ - r), sliceVol (halfAvg A B) (z u) * z' u := by
          have hc : (∫ _ in δ..(u₀ - r), V) = (u₀ - r - δ) * V := by rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hc]
          exact intervalIntegral.integral_mono_on hδ_le1 intervalIntegrable_const hint1
            fun u hu => hpt_ge u (hIcc_sub ⟨hu.1, hu.2.trans (by linarith)⟩)
        have hb2 : (2 * r) * (V + η) ≤ ∫ u in (u₀ - r)..(u₀ + r), sliceVol (halfAvg A B) (z u) * z' u := by
          have hc : (∫ _ in (u₀ - r)..(u₀ + r), (V + η)) = (2 * r) * (V + η) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [← hc]
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2 fun u hu => ?_
          have hdu : dist u u₀ < ρ := by
            rw [Real.dist_eq, abs_lt]
            have hr_le : r ≤ ρ / 2 := min_le_left _ _
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hb := hball hdu; rw [Real.dist_eq, abs_lt] at hb
          dsimp only [η] at hb ⊢; linarith
        have hb3 : (1 - δ - (u₀ + r)) * V ≤ ∫ u in (u₀ + r)..(1 - δ), sliceVol (halfAvg A B) (z u) * z' u := by
          have hc : (∫ _ in (u₀ + r)..(1 - δ), V) = (1 - δ - (u₀ + r)) * V := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hc]
          exact intervalIntegral.integral_mono_on hδ_le2 intervalIntegrable_const hint3
            fun u hu => hpt_ge u (hIcc_sub ⟨(by linarith : δ ≤ u₀ + r).trans hu.1, hu.2⟩)
        have htot_le : (∫ t in z δ..z (1 - δ), sliceVol (halfAvg A B) t) ≤ (volume (halfAvg A B)).toReal := by
          have hza := hz_maps (hIcc_sub (left_mem_Icc.mpr (by linarith)))
          have hzb := hz_maps (hIcc_sub (right_mem_Icc.mpr (by linarith)))
          have hz_le : z δ ≤ z (1 - δ) := by
            have hmono := monotoneOn_of_deriv_nonneg (convex_Icc δ (1 - δ)) hz_cont
              (fun u hu => (hz_deriv u (hIcc_sub (interior_subset hu))).differentiableAt.differentiableWithinAt)
              (fun u hu => by
                rw [(hz_deriv u (hIcc_sub (interior_subset hu))).deriv]
                have := (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem (hIcc_sub (interior_subset hu)))).volume_toReal_pos
                have := (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem (hIcc_sub (interior_subset hu)))).volume_toReal_pos
                dsimp only [z']; positivity)
            exact hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
          rw [volume_eq_integral_sliceVol hAB,
            intervalIntegral.integral_of_le hz_le, intervalIntegral.integral_of_le hprojAB_lt.le]
          exact setIntegral_mono_set (integrable_sliceVol hAB).integrableOn
            (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
            (Eventually.of_forall (Set.Ioc_subset_Ioc hza.1.le hzb.2.le))
        have hδ_V : 2 * δ * V ≤ r * η / 2 := by
          have h1 : δ ≤ r * η / (4 * V) := (min_le_right _ _).trans (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * V)
          have h3 : r * η / (4 * V) * (2 * V) = r * η / 2 := by field_simp [hV.ne']; ring
          linarith
        linarith [hsubst, hsplit, hb1, hb2, hb3, htot_le, hVAB_le, hδ_V, mul_pos hr hη]
      have hdiff_zero : ∀ u ∈ Ioo 0 1, HasDerivAt (fun t => xB t - xA t) 0 u := fun u hu => by
        have h1 := hxB_deriv u hu
        rw [hVB_eq, ← hslice_eq u hu] at h1
        have h2 := h1.sub (hxA_deriv u hu)
        rw [sub_self] at h2
        exact h2
      set c₀ : ℝ := xB (1 / 2) - xA (1 / 2)
      have hdiff_const : ∀ u ∈ Ioo 0 1, xB u - xA u = c₀ := fun u hu =>
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun t ht => (hdiff_zero t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => (hdiff_zero t ht).deriv) hu (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
      have hc₀_sup : c₀ = sSup (proj0 B) - sSup (proj0 A) := by
        have ht1 : Tendsto (fun u => xB u - xA u) (𝓝[<] 1) (𝓝 (sSup (proj0 B) - sSup (proj0 A))) :=
          hxB_1.sub hxA_1
        have ht2 : Tendsto (fun u => xB u - xA u) (𝓝[<] 1) (𝓝 c₀) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
            fun u hu => (hdiff_const u hu).symm)
        exact tendsto_nhds_unique ht2 ht1
      have hc₀_int : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
          (1 - 2 * δ) * c₀ =
            ((∫ r in xB δ..xB (1 - δ), r * sliceVol B r) -
             (∫ r in xA δ..xA (1 - δ), r * sliceVol A r)) / V := by
        intro δ hδ
        have hIcc_sub : Icc δ (1 - δ) ⊆ Ioo 0 1 := fun u hu =>
          ⟨lt_of_lt_of_le hδ.1 hu.1, by linarith [hu.2, hδ.1]⟩
        have hxA_cont : ContinuousOn xA (Icc δ (1 - δ)) :=
          fun u hu => (hxA_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hxB_cont : ContinuousOn xB (Icc δ (1 - δ)) :=
          fun u hu => (hxB_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
        have hsubA : (∫ u in δ..(1 - δ), xA u) = (∫ r in xA δ..xA (1 - δ), r * sliceVol A r) / V := by
          have hxA'_cont : ContinuousOn (fun u => V / sliceVol A (xA u)) (Icc δ (1 - δ)) :=
            continuousOn_const.div (hsvA_cont.comp hxA_cont fun u hu => hxA_mem (hIcc_sub hu))
              fun u hu => (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem (hIcc_sub hu))).volume_toReal_pos.ne'
          have hg_cont : ContinuousOn (fun r => r * sliceVol A r / V) (Ioo (sInf (proj0 A)) (sSup (proj0 A))) :=
            (continuousOn_id.mul hsvA_cont).div_const V
          have hsub := intervalIntegral_comp_mul_deriv_ftc (by linarith [hδ.2] : δ ≤ 1 - δ)
            (fun u hu => hxA_mem (hIcc_sub hu)) (fun u hu => hxA_deriv u (hIcc_sub hu)) hxA'_cont hg_cont
          have hcongr : (∫ u in δ..(1 - δ), xA u * sliceVol A (xA u) / V * (V / sliceVol A (xA u))) =
              ∫ u in δ..(1 - δ), xA u := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le (by linarith [hδ.2])] at hu
            have hsv : 0 < sliceVol A (xA u) :=
              (isNice_slice hA (by rw [hprojA_eq]; exact hxA_mem (hIcc_sub hu))).volume_toReal_pos
            field_simp [hV.ne', hsv.ne']
          rw [hcongr] at hsub
          rw [hsub, intervalIntegral.integral_div]
        have hsubB : (∫ u in δ..(1 - δ), xB u) = (∫ r in xB δ..xB (1 - δ), r * sliceVol B r) / V := by
          have hxB'_cont : ContinuousOn (fun u => V / sliceVol B (xB u)) (Icc δ (1 - δ)) :=
            continuousOn_const.div (hsvB_cont.comp hxB_cont fun u hu => hxB_mem (hIcc_sub hu))
              fun u hu => (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem (hIcc_sub hu))).volume_toReal_pos.ne'
          have hg_cont : ContinuousOn (fun r => r * sliceVol B r / V) (Ioo (sInf (proj0 B)) (sSup (proj0 B))) :=
            (continuousOn_id.mul hsvB_cont).div_const V
          have hxB_d' : ∀ u ∈ Icc δ (1 - δ), HasDerivAt xB (V / sliceVol B (xB u)) u := fun u hu => by
            have h := hxB_deriv u (hIcc_sub hu); rwa [hVB_eq] at h
          have hsub := intervalIntegral_comp_mul_deriv_ftc (by linarith [hδ.2] : δ ≤ 1 - δ)
            (fun u hu => hxB_mem (hIcc_sub hu)) hxB_d' hxB'_cont hg_cont
          have hcongr : (∫ u in δ..(1 - δ), xB u * sliceVol B (xB u) / V * (V / sliceVol B (xB u))) =
              ∫ u in δ..(1 - δ), xB u := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le (by linarith [hδ.2])] at hu
            have hsv : 0 < sliceVol B (xB u) :=
              (isNice_slice hB (by rw [hprojB_eq]; exact hxB_mem (hIcc_sub hu))).volume_toReal_pos
            field_simp [hV.ne', hsv.ne']
          rw [hcongr] at hsub
          rw [hsub, intervalIntegral.integral_div]
        have hxA_int : IntervalIntegrable xA volume δ (1 - δ) :=
          hxA_cont.intervalIntegrable_of_Icc (by linarith [hδ.2])
        have hxB_int : IntervalIntegrable xB volume δ (1 - δ) :=
          hxB_cont.intervalIntegrable_of_Icc (by linarith [hδ.2])
        have h1 : (1 - 2 * δ) * c₀ = ∫ u in δ..(1 - δ), (xB u - xA u) := by
          have hc : (∫ _ in δ..(1 - δ), c₀) = (1 - 2 * δ) * c₀ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [← hc]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (by linarith [hδ.2])] at hu
          exact (hdiff_const u (hIcc_sub hu)).symm
        rw [h1, intervalIntegral.integral_sub hxB_int hxA_int, hsubB, hsubA, sub_div]
      have htend_mom : ∀ {S : Set (Fin (d + 2) → ℝ)} (hS : IsNice S) (xS : ℝ → ℝ),
          Tendsto xS (𝓝[>] 0) (𝓝 (sInf (proj0 S))) →
          Tendsto xS (𝓝[<] 1) (𝓝 (sSup (proj0 S))) →
          Tendsto (fun δ : ℝ => ∫ r in xS δ..xS (1 - δ), r * sliceVol S r) (𝓝[>] 0)
            (𝓝 (∫ r in sInf (proj0 S)..sSup (proj0 S), r * sliceVol S r)) := by
        intro S hS xS hx0 hx1
        have hint_rsv := (integrable_mul_sliceVol_and_coord0 hS).1
        have hprim := intervalIntegral.continuous_primitive (a := sInf (proj0 S))
          (fun _ _ => hint_rsv.intervalIntegrable)
        have ht_1m : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] 0) (𝓝[<] 1) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont : Continuous (fun δ : ℝ => (1 : ℝ) - δ) := continuous_const.sub continuous_id
            simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); change 1 - δ < 1; linarith
        have h1 := hprim.continuousAt.tendsto.comp (hx1.comp ht_1m)
        have h2 := hprim.continuousAt.tendsto.comp hx0
        have hsub := h1.sub h2
        simp only [intervalIntegral.integral_same, sub_zero] at hsub
        refine hsub.congr' (Eventually.of_forall fun δ => ?_)
        simp only [Function.comp_apply]
        rw [intervalIntegral.integral_interval_sub_left hint_rsv.intervalIntegrable hint_rsv.intervalIntegrable]
      have ht_lhs : Tendsto (fun δ : ℝ => (1 - 2 * δ) * c₀) (𝓝[>] 0) (𝓝 c₀) := by
        have h : Continuous (fun δ : ℝ => (1 - 2 * δ) * c₀) :=
          (continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const
        simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have ht_rhs : Tendsto (fun δ : ℝ =>
          ((∫ r in xB δ..xB (1 - δ), r * sliceVol B r) -
           (∫ r in xA δ..xA (1 - δ), r * sliceVol A r)) / V) (𝓝[>] 0)
          (𝓝 (((∫ r in sInf (proj0 B)..sSup (proj0 B), r * sliceVol B r) -
               (∫ r in sInf (proj0 A)..sSup (proj0 A), r * sliceVol A r)) / V)) :=
        ((htend_mom hB xB hxB_0 hxB_1).sub (htend_mom hA xA hxA_0 hxA_1)).div_const V
      have hagree : (fun δ : ℝ => (1 - 2 * δ) * c₀) =ᶠ[𝓝[>] 0]
          fun δ : ℝ => ((∫ r in xB δ..xB (1 - δ), r * sliceVol B r) -
            (∫ r in xA δ..xA (1 - δ), r * sliceVol A r)) / V :=
        Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun δ hδ => hc₀_int δ hδ
      have hfinal := tendsto_nhds_unique ht_lhs (ht_rhs.congr' hagree.symm)
      rw [← (integrable_mul_sliceVol_and_coord0 hB).2,
        ← (integrable_mul_sliceVol_and_coord0 hA).2, hc₀_sup] at hfinal
      exact hfinal

/-- Centroid of a bounded nonempty open convex subset of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def centroid {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  ((volume A).toReal)⁻¹ • ∫ x in A, x

/-- Full Brunn–Minkowski equality characterization in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem brunn_minkowski_half_eq_euclid {d : ℕ} (hd : 0 < d)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsNice A) (hB : IsNice B)
    (hvol : volume A = volume B) (hle : volume (halfAvg A B) ≤ volume A) :
    B = (fun x => x + (centroid B - centroid A)) '' A := by
  set t : EuclideanSpace ℝ (Fin d) := centroid B - centroid A
  set A' : Set (EuclideanSpace ℝ (Fin d)) := (fun x => x + t) '' A
  have hA' : IsNice A' := hA.add_const t
  have hsup_eq : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 →
      sSup ((fun x => ⟪w, x⟫) '' B) = sSup ((fun x => ⟪w, x⟫) '' A') := by
    intro w hw
    have horth : Orthonormal ℝ
        (({⟨0, hd⟩} : Set (Fin d)).domRestrict (fun _ : Fin d => w)) := by
      rw [orthonormal_iff_ite]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      rw [Set.mem_singleton_iff] at hi hj; subst hi; subst hj
      simp [hw]
    obtain ⟨b', hb'⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have hb'0 : b' ⟨0, hd⟩ = w := hb' ⟨0, hd⟩ (Set.mem_singleton _)
    let R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b'.repr
    let toPiC : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
    have hmp_R : MeasurePreserving R volume volume := R.measurePreserving
    have hmp_pi : MeasurePreserving toPiC volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    let Φ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := R.toContinuousLinearEquiv.trans toPiC
    have hmp : MeasurePreserving Φ volume volume := by
      change MeasurePreserving (⇑toPiC ∘ ⇑R) volume volume
      exact hmp_pi.comp hmp_R
    have hΦ_apply : ∀ x : EuclideanSpace ℝ (Fin d), Φ x ⟨0, hd⟩ = ⟪w, x⟫ := fun x => by
      change (b'.repr x) ⟨0, hd⟩ = ⟪w, x⟫
      rw [b'.repr_apply_apply, hb'0]
    have hΦ_nice : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, IsNice S → IsNice (Φ '' S) := fun hS =>
      ⟨hS.1.image Φ, Φ.toHomeomorph.isOpenMap _ hS.2.1,
        Φ.lipschitz.isBounded_image hS.2.2.1, hS.2.2.2.linear_image Φ.toLinearMap⟩
    have hΦ_vol : ∀ S : Set (EuclideanSpace ℝ (Fin d)), volume (Φ '' S) = volume S := fun S => by
      have hpre : Φ ⁻¹' (Φ '' S) = S := Set.preimage_image_eq S Φ.injective
      have hm := hmp.measure_preimage_emb Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Φ '' S)
      simpa [hpre] using hm.symm
    have hΦ_half : Φ '' halfAvg A B = halfAvg (Φ '' A) (Φ '' B) := by
      ext y; simp only [Set.mem_image, mem_halfAvg]
      constructor
      · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
        exact ⟨Φ x₁, ⟨x₁, hx₁, rfl⟩, Φ x₂, ⟨x₂, hx₂, rfl⟩, by rw [map_smul, map_add]⟩
      · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
        exact ⟨(2⁻¹ : ℝ) • (x₁ + x₂), ⟨x₁, hx₁, x₂, hx₂, rfl⟩, by rw [map_smul, map_add]⟩
    have hcoord := brunn_minkowski_half_eq_coord0 d hd (hΦ_nice hA) (hΦ_nice hB)
      (by rw [hΦ_vol, hΦ_vol, hvol]) (by rw [← hΦ_half, hΦ_vol, hΦ_vol]; exact hle)
    have himg : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
        (fun y : Fin d → ℝ => y ⟨0, hd⟩) '' (Φ '' S) = (fun x => ⟪w, x⟫) '' S := fun S => by
      ext r; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hΦ_apply x).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, hΦ_apply x⟩
    have hint_S : ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsNice S →
        (∫ y in Φ '' S, y ⟨0, hd⟩) = ⟪w, ∫ x in S, x⟫ := fun S hS => by
      have hm := hmp.setIntegral_preimage_emb Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun y : Fin d → ℝ => y ⟨0, hd⟩) (Φ '' S)
      rw [Set.preimage_image_eq S Φ.injective] at hm
      rw [← hm]
      have h1 : (∫ x in S, Φ x ⟨0, hd⟩) = ∫ x in S, ⟪w, x⟫ :=
        setIntegral_congr_fun hS.2.1.measurableSet fun x _ => hΦ_apply x
      rw [h1]
      have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => x) S volume := by
        obtain ⟨M, hM⟩ := hS.2.2.1.subset_closedBall 0
        refine Integrable.mono' ((integrableOn_const (C := (1 : ℝ)) hS.measure_lt_top.ne).const_mul M)
          continuous_id.aestronglyMeasurable (ae_restrict_of_forall_mem hS.2.1.measurableSet fun x hx => ?_)
        simpa [Metric.mem_closedBall, dist_zero_right] using hM hx
      exact (innerSL ℝ w).integral_comp_comm hint_id
    rw [himg B, himg A, hint_S B hB, hint_S A hA, hΦ_vol A] at hcoord
    have hV_eq : (volume B).toReal = (volume A).toReal := by rw [hvol]
    have hwt : ⟪w, t⟫ = (⟪w, ∫ x in B, x⟫ - ⟪w, ∫ x in A, x⟫) / (volume A).toReal := by
      dsimp only [t, centroid]
      rw [hV_eq, inner_sub_right, inner_smul_right, inner_smul_right]
      ring
    have hsupA' : sSup ((fun x => ⟪w, x⟫) '' A') = sSup ((fun x => ⟪w, x⟫) '' A) + ⟪w, t⟫ := by
      have hset : (fun x => ⟪w, x⟫) '' A' = (fun r => r + ⟪w, t⟫) '' ((fun x => ⟪w, x⟫) '' A) := by
        ext r; simp only [Set.mem_image, A']
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟪w, x⟫, ⟨x, hx, rfl⟩, (inner_add_right w x t).symm⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x + t, ⟨x, hx, rfl⟩, inner_add_right w x t⟩
      rw [hset]
      have hne : ((fun x => ⟪w, x⟫) '' A).Nonempty := hA.1.image _
      have hbdd : BddAbove ((fun x => ⟪w, x⟫) '' A) := by
        obtain ⟨M, hM⟩ := hA.2.2.1.subset_closedBall 0
        refine ⟨M, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h1 := real_inner_le_norm w x; rw [hw, one_mul] at h1
        exact h1.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hx)
      have hadd := csSup_add hne hbdd (Set.singleton_nonempty ⟪w, t⟫) bddAbove_singleton
      have hset2 : ((fun x => ⟪w, x⟫) '' A) + ({⟪w, t⟫} : Set ℝ) =
          (fun r => r + ⟪w, t⟫) '' ((fun x => ⟪w, x⟫) '' A) := by
        ext r; simp
      rw [← hset2, hadd, csSup_singleton]
    linarith
  have hcl_sub : ∀ {X Y : Set (EuclideanSpace ℝ (Fin d))}, IsNice X → IsNice Y →
      (∀ w, ‖w‖ = 1 → sSup ((fun x => ⟪w, x⟫) '' X) = sSup ((fun x => ⟪w, x⟫) '' Y)) →
      closure X ⊆ closure Y := by
    intro X Y hX hY hsup x hx
    by_contra hnot
    obtain ⟨f, u, hY_lt, hfx⟩ := geometric_hahn_banach_closed_point hY.2.2.2.closure isClosed_closure hnot
    let w₀ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
    have hf_eq : ∀ y, f y = ⟪w₀, y⟫ := fun y => (InnerProductSpace.toDual_symm_apply).symm
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      obtain ⟨y₀, hy₀⟩ := hY.1
      have h1 := hY_lt y₀ (subset_closure hy₀)
      rw [hf_eq] at h1 hfx
      rw [h0, inner_zero_left] at h1 hfx
      linarith
    set w : EuclideanSpace ℝ (Fin d) := ‖w₀‖⁻¹ • w₀
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
    have hsupY_le : sSup ((fun y => ⟪w, y⟫) '' Y) ≤ ‖w₀‖⁻¹ * u := by
      refine csSup_le (hY.1.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := (hY_lt y (subset_closure hy)).le; rw [hf_eq] at h1
      change ⟪w, y⟫ ≤ ‖w₀‖⁻¹ * u
      rw [show ⟪w, y⟫ = ‖w₀‖⁻¹ * ⟪w₀, y⟫ by simp [w, real_inner_smul_left]]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg _))
    have hwx_gt : ‖w₀‖⁻¹ * u < ⟪w, x⟫ := by
      rw [hf_eq] at hfx
      rw [show ⟪w, x⟫ = ‖w₀‖⁻¹ * ⟪w₀, x⟫ by simp [w, real_inner_smul_left]]
      exact mul_lt_mul_of_pos_left hfx (inv_pos.mpr (norm_pos_iff.mpr hw₀_ne))
    have hwx_le : ⟪w, x⟫ ≤ sSup ((fun y => ⟪w, y⟫) '' X) := by
      have hbdd : BddAbove ((fun y => ⟪w, y⟫) '' X) := by
        obtain ⟨M, hM⟩ := hX.2.2.1.subset_closedBall 0
        refine ⟨M, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have h1 := real_inner_le_norm w y; rw [hw, one_mul] at h1
        exact h1.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hy)
      have hcl_sub' : closure X ⊆ { y | ⟪w, y⟫ ≤ sSup ((fun z => ⟪w, z⟫) '' X) } :=
        closure_minimal (fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩)
          (isClosed_le (innerSL ℝ w).continuous continuous_const)
      exact hcl_sub' hx
    linarith [hsup w hw]
  have hcl_eq : closure B = closure A' :=
    Set.Subset.antisymm (hcl_sub hB hA' hsup_eq) (hcl_sub hA' hB fun w hw => (hsup_eq w hw).symm)
  have hint_cl : ∀ {U : Set (EuclideanSpace ℝ (Fin d))}, IsNice U → interior (closure U) = U := fun {U} hU => by
    have h := hU.2.2.2.interior_closure_eq_interior_of_nonempty_interior
      (by rw [hU.2.1.interior_eq]; exact hU.1)
    rwa [hU.2.1.interior_eq] at h
  rw [← hint_cl hB, hcl_eq, hint_cl hA']

/- ### Section 2: Minkowski Central Symmetry of Parallelohedra -/

/-- Basic regularity of a parallelohedron. -/
lemma parallelohedron_nice {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsParallelohedron P) :
    IsCompact P ∧ IsClosed P ∧ Convex ℝ P ∧ closure (interior P) = P ∧
      IsNice (interior P) ∧ volume (interior P) = volume P := by
  rcases hP with ⟨⟨S, rfl⟩, hU_ne, _, _, _⟩
  have hcomp : IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    S.finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := hcomp.isClosed
  have hconv : Convex ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := convex_convexHull ℝ _
  have hcl : closure (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hU_ne, hclosed.closure_eq]
  have hnice : IsNice (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) :=
    ⟨hU_ne, isOpen_interior, hcomp.isBounded.subset interior_subset, hconv.interior⟩
  have hvol : volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) =
      volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hfr : volume (frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) = 0 :=
      hconv.addHaar_frontier volume
    have hunion : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) =
        interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∪
        frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
      calc convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
          = closure (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := hclosed.closure_eq.symm
        _ = interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∪
              frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
            closure_eq_interior_union_frontier _
    refine le_antisymm (measure_mono interior_subset) ?_
    have hveq : volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) =
        volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∪
          frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := congr_arg volume hunion
    calc volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
        = volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ∪
            frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := hveq
      _ ≤ volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) +
            volume (frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := measure_union_le _ _
      _ = volume (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))) := by rw [hfr, add_zero]
  exact ⟨hcomp, hclosed, hconv, hcl, hnice, hvol⟩

/-- Volume sandwich from a fundamental domain: packing ≤ covolume ≤ covering. -/
lemma fundamentalDomain_vol_sandwich {E : Type*} [MeasurableSpace E] [AddCommGroup E]
    {Γ : AddSubgroup E} [Countable Γ] [MeasurableConstVAdd Γ E]
    {μ : Measure E} [VAddInvariantMeasure Γ E μ]
    {F P K : Set E} (hFD : IsAddFundamentalDomain Γ F μ)
    (hcov : ∀ x : E, ∃ v ∈ Γ, x - v ∈ P)
    (hK_meas : NullMeasurableSet K μ)
    (hK_disj : ∀ g₁ g₂ : Γ, g₁ ≠ g₂ → Disjoint ((g₁ : E) +ᵥ K) ((g₂ : E) +ᵥ K)) :
    μ K ≤ μ P := by
  have h1 : μ F ≤ μ P := by
    have hsub : F ⊆ ⋃ g : Γ, ((g : E) +ᵥ P) ∩ F := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := hcov x
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ⟨⟨x - v, hxv, by simp⟩, hx⟩⟩
    calc μ F
        ≤ μ (⋃ g : Γ, ((g : E) +ᵥ P) ∩ F) := measure_mono hsub
      _ ≤ ∑' g : Γ, μ (((g : E) +ᵥ P) ∩ F) := measure_iUnion_le _
      _ = μ P := (hFD.measure_eq_tsum P).symm
  have h2 : μ K ≤ μ F := by
    have hpair : Pairwise (Function.onFun (AEDisjoint μ) fun g : Γ => ((g : E) +ᵥ K) ∩ F) :=
      Pairwise.aedisjoint fun g₁ g₂ hne =>
        (hK_disj g₁ g₂ hne).mono inter_subset_left inter_subset_left
    exact hFD.measure_le_of_pairwise_disjoint hK_meas hpair
  exact h2.trans h1

/-- Minkowski's 1897 central symmetry theorem for parallelohedra (`d > 0`). -/
theorem parallelohedron_centrally_symmetric {d : ℕ} (hd : 0 < d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsParallelohedron P) :
    ∃ c ∈ interior P, ∀ x ∈ P, c + c - x ∈ P := by
  obtain ⟨_, hclosed, _, hcl, hnice, hvol_int⟩ := parallelohedron_nice hP
  obtain ⟨b, hcov, hdisj⟩ := hP.2.2
  set U : Set (EuclideanSpace ℝ (Fin d)) := interior P
  set K : Set (EuclideanSpace ℝ (Fin d)) := halfAvg U (-U)
  have hUn : IsNice (-U) := hnice.neg
  have hKn : IsNice K := hnice.halfAvg hUn
  have hK_disj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' K) ((fun x => w + x) '' K) := by
    intro v hv w hw hne
    rw [Set.disjoint_left]
    rintro z ⟨_, ⟨x₁, hx₁, y₁, hy₁, rfl⟩, rfl⟩ ⟨_, ⟨x₂, hx₂, y₂, hy₂, rfl⟩, hz⟩
    have hy₁' : -y₁ ∈ U := by simpa using hy₁
    have hy₂' : -y₂ ∈ U := by simpa using hy₂
    have hm1 : (2⁻¹ : ℝ) • (x₁ + (-y₂)) ∈ U := by
      simpa [smul_add] using hnice.2.2.2 hx₁ hy₂' (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by norm_num)
    have hm2 : (2⁻¹ : ℝ) • (x₂ + (-y₁)) ∈ U := by
      simpa [smul_add] using hnice.2.2.2 hx₂ hy₁' (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by norm_num)
    have heq : v + (2⁻¹ : ℝ) • (x₁ + (-y₂)) = w + (2⁻¹ : ℝ) • (x₂ + (-y₁)) := by
      have hsub : v + (2⁻¹ : ℝ) • (x₁ + y₁) - (w + (2⁻¹ : ℝ) • (x₂ + y₂)) = 0 := sub_eq_zero.mpr hz.symm
      rw [← sub_eq_zero]
      calc v + (2⁻¹ : ℝ) • (x₁ + -y₂) - (w + (2⁻¹ : ℝ) • (x₂ + -y₁))
          = v + (2⁻¹ : ℝ) • (x₁ + y₁) - (w + (2⁻¹ : ℝ) • (x₂ + y₂)) := by module
        _ = 0 := hsub
    exact Set.disjoint_left.mp (hdisj v hv w hw hne) ⟨_, hm1, rfl⟩ ⟨_, hm2, heq.symm⟩
  let Γ : AddSubgroup (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hΓ_count : Countable Γ := by
    have hsurj : Function.Surjective (fun c : Fin d → ℤ => (⟨∑ i, c i • b i,
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : Γ)) := by
      rintro ⟨v, hv⟩
      change v ∈ Submodule.span ℤ (Set.range b) at hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, rfl⟩ := hv
      exact ⟨c, rfl⟩
    exact hsurj.countable
  have hFD : IsAddFundamentalDomain Γ (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain b volume
  have hvol_K_le_P : volume K ≤ volume P :=
    @fundamentalDomain_vol_sandwich _ _ _ Γ hΓ_count _ volume _ (ZSpan.fundamentalDomain b) P K hFD
      hcov hKn.2.1.nullMeasurableSet fun g₁ g₂ hne => by
        have hne' : (g₁ : EuclideanSpace ℝ (Fin d)) ≠ (g₂ : EuclideanSpace ℝ (Fin d)) :=
          fun h => hne (Subtype.ext h)
        exact hK_disj g₁.1 g₁.2 g₂.1 g₂.2 hne'
  have hvol_K_le_U : volume K ≤ volume U := hvol_K_le_P.trans_eq hvol_int.symm
  have hvol_U_neg : volume U = volume (-U) := by
    have hmp := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).measurePreserving
    have hpre : (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) ⁻¹' U = -U := by
      ext x; simp [Set.mem_neg]
    simpa [hpre] using (hmp.measure_preimage hnice.2.1.nullMeasurableSet).symm
  have htrans := brunn_minkowski_half_eq_euclid hd hnice hUn hvol_U_neg hvol_K_le_U
  set t : EuclideanSpace ℝ (Fin d) := centroid (-U) - centroid U
  set c : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • (-t)
  have hsym_U : ∀ x ∈ U, c + c - x ∈ U := by
    intro x hx
    have h1 : -x ∈ -U := by simpa using hx
    rw [htrans] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    have hEq : c + c - x = y := by
      have h2 : c + c = -t := by dsimp only [c]; module
      rw [h2]
      calc -t - x = -x - t := by abel
        _ = (y + t) - t := by rw [← hyx]
        _ = y := by abel
    rwa [hEq]
  have hc_mem : c ∈ U := by
    obtain ⟨x₀, hx₀⟩ := hnice.1
    have hx₁ : c + c - x₀ ∈ U := hsym_U x₀ hx₀
    have hmid : (2⁻¹ : ℝ) • x₀ + (2⁻¹ : ℝ) • (c + c - x₀) = c := by module
    rw [← hmid]
    exact hnice.2.2.2 hx₀ hx₁ (by norm_num) (by norm_num) (by norm_num)
  have hsym_P : ∀ x ∈ P, c + c - x ∈ P := by
    intro x hx
    rw [← hcl] at hx ⊢
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) => c + c - y) := continuous_const.sub continuous_id
    have hsub : (fun y => c + c - y) '' closure U ⊆ closure ((fun y => c + c - y) '' U) :=
      image_closure_subset_closure_image hcont
    exact (closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hsym_U y hy)) (hsub ⟨x, hx, rfl⟩)
  exact ⟨c, hc_mem, hsym_P⟩

/- ### Section 3: Irredundant H-Representation, Facets, and Exposed Faces of Polytopes -/

/-- A vector `u` is a facet normal of `conv S` (with `0 ∈ int(conv S)`) if `⟪u, s⟫ ≤ 1` for all
`s ∈ S` and the tight vertices `{s ∈ S | ⟪u, s⟫ = 1}` span the whole space. -/
def IsFacetNormal {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ s ∈ S, ⟪u, s⟫ ≤ 1) ∧
  Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪u, s⟫ = 1 } = ⊤

/-- A facet normal is uniquely determined by any subset of `S` spanning `⊤` on which it equals `1`. -/
lemma eq_of_inner_eq_one_on_span_top {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : Submodule.span ℝ T = ⊤) {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : ∀ s ∈ T, ⟪u₁, s⟫ = 1) (h2 : ∀ s ∈ T, ⟪u₂, s⟫ = 1) : u₁ = u₂ := by
  have horth : ∀ x ∈ Submodule.span ℝ T, ⟪u₁ - u₂, x⟫ = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro s hs; rw [inner_sub_left, h1 s hs, h2 s hs, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]
  have hself : ⟪u₁ - u₂, u₁ - u₂⟫ = 0 := horth (u₁ - u₂) (by rw [hT]; trivial)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- The set of facet normals of a finite point set `S` is finite. -/
lemma finite_isFacetNormal {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    { u | IsFacetNormal S u }.Finite := by
  classical
  let f : { u // IsFacetNormal S u } → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun u => S.filter (fun s => ⟪u.1, s⟫ = 1)
  have hinj : Function.Injective f := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    apply Subtype.ext
    have hT : Submodule.span ℝ ((f ⟨u₁, hu₁⟩ : Finset _) : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
      simpa [f, Finset.coe_filter] using hu₁.2
    refine eq_of_inner_eq_one_on_span_top hT ?_ ?_
    · intro s hs; exact (Finset.mem_filter.mp hs).2
    · intro s hs
      have hs2 : s ∈ f ⟨u₂, hu₂⟩ := hEq ▸ hs
      exact (Finset.mem_filter.mp hs2).2
  have hsub : Set.range f ⊆ (S.powerset : Set (Finset (EuclideanSpace ℝ (Fin d)))) := by
    rintro _ ⟨u, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ S)
  have hfin_img : (Set.range f).Finite := S.powerset.finite_toSet.subset hsub
  have hfin_sub : (Set.univ : Set { u // IsFacetNormal S u }).Finite :=
    Set.Finite.of_finite_image (by simpa [Set.image_univ] using hfin_img) hinj.injOn
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfin_sub)

/-- Finite set of irredundant facet normals of `conv S`. -/
noncomputable def facetNormals {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (finite_isFacetNormal S).toFinset

lemma mem_facetNormals {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ facetNormals S ↔ IsFacetNormal S u :=
  Set.Finite.mem_toFinset _

lemma facetNormal_ne_zero {d : ℕ} (hd : 0 < d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S) : u ≠ 0 := by
  intro h0
  have htop := (mem_facetNormals.mp hu).2
  have hne : ({ s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪u, s⟫ = 1 }).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty] at htop
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← finrank_top ℝ, ← htop, finrank_bot]
    rw [finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨s, _, hs⟩ := hne
  rw [h0, inner_zero_left] at hs
  norm_num at hs

lemma inner_le_one_of_mem_convexHull {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {w x : EuclideanSpace ℝ (Fin d)} (hw : ∀ s ∈ S, ⟪w, s⟫ ≤ 1)
    (hx : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) : ⟪w, x⟫ ≤ 1 := by
  have hconv : Convex ℝ { y : EuclideanSpace ℝ (Fin d) | ⟪w, y⟫ ≤ 1 } := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change ⟪w, y₁⟫ ≤ 1 at hy₁
    change ⟪w, y₂⟫ ≤ 1 at hy₂
    change ⟪w, a • y₁ + b • y₂⟫ ≤ 1
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  exact convexHull_min (fun s hs => hw s hs) hconv hx

/-- H-representation of a polytope `P = conv S` with `0 ∈ interior P`:
`x ∈ P ↔ ∀ u ∈ facetNormals S, ⟪u, x⟫ ≤ 1`. -/
theorem mem_convexHull_iff_facetNormals {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ u ∈ facetNormals S, ⟪u, x⟫ ≤ 1 := by
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed P := hcomp.isClosed
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  constructor
  · intro hx u hu
    exact inner_le_one_of_mem_convexHull (mem_facetNormals.mp hu).1 hx
  · intro hle
    by_contra hxP
    obtain ⟨f, c, hP_lt, hfx⟩ := geometric_hahn_banach_closed_point hconv hclosed hxP
    let w₀ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm f
    have hf_eq : ∀ y, f y = ⟪w₀, y⟫ := fun y => (InnerProductSpace.toDual_symm_apply).symm
    have h0P : (0 : EuclideanSpace ℝ (Fin d)) ∈ P := interior_subset h0
    have hc_pos : 0 < c := by simpa [hf_eq] using hP_lt 0 h0P
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0w; have := hfx; rw [hf_eq, h0w, inner_zero_left] at this; linarith
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
    have hex_pos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s ∈ S, 0 < ⟪v, s⟫ := by
      intro v hv
      set z : EuclideanSpace ℝ (Fin d) := (r / (2 * ‖v‖)) • v
      have hzP : z ∈ P := interior_subset (hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr (by positivity : 0 < 2 * ‖v‖))]
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        field_simp [hnv.ne']; linarith))
      have hvz : 0 < ⟪v, z⟫ := by
        dsimp only [z]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        positivity
      by_contra hno
      push Not at hno
      have hconv_le : Convex ℝ { y : EuclideanSpace ℝ (Fin d) | ⟪v, y⟫ ≤ 0 } := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        change ⟪v, y₁⟫ ≤ 0 at hy₁
        change ⟪v, y₂⟫ ≤ 0 at hy₂
        change ⟪v, a • y₁ + b • y₂⟫ ≤ 0
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        nlinarith
      have hz_le : ⟪v, z⟫ ≤ 0 := convexHull_min (fun s hs => hno s hs) hconv_le hzP
      linarith
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hs, _⟩ := hex_pos w₀ hw₀_ne
      exact ⟨s, hs⟩
    let M : ℝ := (S.image fun s => ⟪w₀, s⟫).max' (hS_ne.image _)
    have hM_pos : 0 < M := by
      obtain ⟨s, hs, hsp⟩ := hex_pos w₀ hw₀_ne
      exact lt_of_lt_of_le hsp (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs))
    have hM_lt_c : M < c := by
      obtain ⟨s, hs, hMs⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image fun s => ⟪w₀, s⟫) (hS_ne.image _))
      change (S.image fun s => ⟪w₀, s⟫).max' (hS_ne.image _) < c
      rw [← hMs, ← hf_eq]
      exact hP_lt s (subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) hs)
    set w_init : EuclideanSpace ℝ (Fin d) := M⁻¹ • w₀
    have hw_init_le : ∀ s ∈ S, ⟪w_init, s⟫ ≤ 1 := fun s hs => by
      dsimp only [w_init]
      rw [real_inner_smul_left]
      have hle_M : ⟪w₀, s⟫ ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs)
      calc M⁻¹ * ⟪w₀, s⟫ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hle_M (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    have hw_init_x : 1 < ⟪w_init, x⟫ := by
      dsimp only [w_init]
      rw [real_inner_smul_left]
      have hwx : c < ⟪w₀, x⟫ := by rwa [hf_eq] at hfx
      calc (1 : ℝ) = M⁻¹ * M := (inv_mul_cancel₀ hM_pos.ne').symm
        _ < M⁻¹ * ⟪w₀, x⟫ := mul_lt_mul_of_pos_left (lt_trans hM_lt_c hwx) (inv_pos.mpr hM_pos)
    let Q : ℕ → Prop := fun k =>
      ∃ w : EuclideanSpace ℝ (Fin d), (∀ s ∈ S, ⟪w, s⟫ ≤ 1) ∧ 1 < ⟪w, x⟫ ∧
        Module.finrank ℝ (Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1 }) = k
    have hQ_ex : ∃ k ≤ d, Q k := by
      refine ⟨Module.finrank ℝ (Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w_init, s⟫ = 1 }), ?_,
        w_init, hw_init_le, hw_init_x, rfl⟩
      calc Module.finrank ℝ (Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w_init, s⟫ = 1 })
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
        _ = d := finrank_euclideanSpace_fin
    classical
    let kmax := Nat.findGreatest Q d
    have hkmax_Q : Q kmax := by
      obtain ⟨k, hkd, hkQ⟩ := hQ_ex
      exact Nat.findGreatest_spec hkd hkQ
    obtain ⟨w, hw_le, hw_x, hw_rank⟩ := hkmax_Q
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w, s⟫ = 1 }
    by_cases hW : W = ⊤
    · have hw_mem : w ∈ facetNormals S := mem_facetNormals.mpr ⟨hw_le, hW⟩
      linarith [hle w hw_mem]
    · have hW_orth_ne : Wᗮ ≠ ⊥ := by
        intro hbot
        apply hW
        have := congr_arg Submodule.orthogonal hbot
        simpa using this
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
      let v : EuclideanSpace ℝ (Fin d) := if 0 ≤ ⟪v₀, x⟫ then v₀ else -v₀
      have hv_orth : v ∈ Wᗮ := by
        dsimp only [v]; split_ifs
        · exact hv₀_mem
        · exact Submodule.neg_mem _ hv₀_mem
      have hv_ne : v ≠ 0 := by
        dsimp only [v]; split_ifs
        · exact hv₀_ne
        · exact neg_ne_zero.mpr hv₀_ne
      have hv_x : 0 ≤ ⟪v, x⟫ := by
        dsimp only [v]; split_ifs with h
        · exact h
        · rw [inner_neg_left]; linarith
      let Tpos : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun s => 0 < ⟪v, s⟫)
      have hTpos_ne : Tpos.Nonempty := by
        obtain ⟨s, hs, hsp⟩ := hex_pos v hv_ne
        exact ⟨s, Finset.mem_filter.mpr ⟨hs, hsp⟩⟩
      obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image Tpos
        (fun s => (1 - ⟪w, s⟫) / ⟪v, s⟫) hTpos_ne
      have hs₀_S : s₀ ∈ S := (Finset.mem_filter.mp hs₀_mem).1
      have hs₀_vp : 0 < ⟪v, s₀⟫ := (Finset.mem_filter.mp hs₀_mem).2
      have hs₀_wlt : ⟪w, s₀⟫ < 1 := by
        refine lt_of_le_of_ne (hw_le s₀ hs₀_S) fun heq => ?_
        have hs₀_W : s₀ ∈ W := Submodule.subset_span ⟨hs₀_S, heq⟩
        have hzero : ⟪v, s₀⟫ = 0 := by
          rw [real_inner_comm]; exact hv_orth s₀ hs₀_W
        linarith
      set t₀ : ℝ := (1 - ⟪w, s₀⟫) / ⟪v, s₀⟫
      have ht₀_pos : 0 < t₀ := div_pos (by linarith) hs₀_vp
      set w' : EuclideanSpace ℝ (Fin d) := w + t₀ • v
      have hw'_le : ∀ s ∈ S, ⟪w', s⟫ ≤ 1 := fun s hs => by
        dsimp only [w']
        rw [inner_add_left, real_inner_smul_left]
        by_cases hvs : 0 < ⟪v, s⟫
        · have hs_T : s ∈ Tpos := Finset.mem_filter.mpr ⟨hs, hvs⟩
          have hle_t : t₀ ≤ (1 - ⟪w, s⟫) / ⟪v, s⟫ := hs₀_min s hs_T
          have hmul : t₀ * ⟪v, s⟫ ≤ 1 - ⟪w, s⟫ := (le_div_iff₀ hvs).mp hle_t
          linarith
        · push Not at hvs
          have hmul : t₀ * ⟪v, s⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hvs
          linarith [hw_le s hs]
      have hw'_x : 1 < ⟪w', x⟫ := by
        dsimp only [w']
        rw [inner_add_left, real_inner_smul_left]
        nlinarith [ht₀_pos, hv_x, hw_x]
      set W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪w', s⟫ = 1 }
      have hW_sub : W ≤ W' := by
        refine Submodule.span_mono ?_
        rintro s ⟨hsS, hws⟩
        refine ⟨hsS, ?_⟩
        dsimp only [w']
        rw [inner_add_left, real_inner_smul_left, hws]
        have hvs : ⟪v, s⟫ = 0 := by
          rw [real_inner_comm]; exact hv_orth s (Submodule.subset_span ⟨hsS, hws⟩)
        rw [hvs, mul_zero, add_zero]
      have hs₀_W' : s₀ ∈ W' := by
        refine Submodule.subset_span ⟨hs₀_S, ?_⟩
        dsimp only [w', t₀]
        rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hs₀_vp.ne']
        ring
      have hs₀_not_W : s₀ ∉ W := fun hmem => by
        have hzero : ⟪v, s₀⟫ = 0 := by rw [real_inner_comm]; exact hv_orth s₀ hmem
        linarith
      have hW_lt : W < W' := lt_of_le_of_ne hW_sub fun heq => hs₀_not_W (heq ▸ hs₀_W')
      have hrank_gt : kmax < Module.finrank ℝ W' := by
        rw [← hw_rank]
        exact Submodule.finrank_lt_finrank_of_lt hW_lt
      have hrank_le : Module.finrank ℝ W' ≤ d :=
        (Submodule.finrank_le W').trans_eq finrank_euclideanSpace_fin
      have hQ' : Q (Module.finrank ℝ W') := ⟨w', hw'_le, hw'_x, rfl⟩
      have hle_max := Nat.le_findGreatest hrank_le hQ'
      omega

/-- The facet of `P = conv S` with normal `u`. -/
def facet {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x ∈ P | ⟪u, x⟫ = 1 }

/-- The relative interior of `facet P u` with respect to `facetNormals S`. -/
def relintFacet {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) |
    ⟪u, x⟫ = 1 ∧ ∀ u' ∈ facetNormals S, u' ≠ u → ⟪u', x⟫ < 1 }

/-- A facet of `conv S` is the convex hull of its tight vertices `S.filter (⟪u, ·⟫ = 1)`. -/
lemma facet_eq_convexHull_tight {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ s ∈ S, ⟪u, s⟫ ≤ 1) :
    facet (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) u =
      convexHull ℝ ((S.filter (fun s => ⟪u, s⟫ = 1) : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hxP, hux⟩
    rw [Finset.convexHull_eq] at hxP ⊢
    obtain ⟨w, hw0, hw1, rfl⟩ := hxP
    have hsupp : ∀ s ∈ S, ⟪u, s⟫ < 1 → w s = 0 := by
      intro s hs hlt
      by_contra hne
      have hpos : 0 < w s := lt_of_le_of_ne (hw0 s hs) (Ne.symm hne)
      have hsum_lt : (∑ t ∈ S, w t * ⟪u, t⟫) < ∑ t ∈ S, w t := by
        refine Finset.sum_lt_sum (fun t ht => ?_) ⟨s, hs, ?_⟩
        · nlinarith [hw0 t ht, hu t ht]
        · nlinarith
      have hinner : ⟪u, S.centerMass w id⟫ = ∑ t ∈ S, w t * ⟪u, t⟫ := by
        rw [Finset.centerMass_eq_of_sum_1 S id hw1, inner_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [inner_smul_right]
      linarith
    have hw1' : ∑ s ∈ S.filter (fun s => ⟪u, s⟫ = 1), w s = 1 := by
      calc ∑ s ∈ S.filter (fun s => ⟪u, s⟫ = 1), w s
          = ∑ s ∈ S, w s := Finset.sum_subset (Finset.filter_subset _ S) fun s hs hnot => by
              have hne1 : ⟪u, s⟫ ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
              exact hsupp s hs (lt_of_le_of_ne (hu s hs) hne1)
        _ = 1 := hw1
    refine ⟨w, fun s hs => hw0 s (Finset.mem_filter.mp hs).1, hw1', ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1', Finset.centerMass_eq_of_sum_1 _ id hw1]
    exact Finset.sum_subset (Finset.filter_subset _ S) fun s hs hnot => by
      have hne1 : ⟪u, s⟫ ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
      rw [hsupp s hs (lt_of_le_of_ne (hu s hs) hne1), zero_smul]
  · refine convexHull_min ?_ ?_
    · intro s hs
      have hs' := Finset.mem_filter.mp hs
      exact ⟨subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) hs'.1, hs'.2⟩
    · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      refine ⟨(convex_convexHull ℝ _ ) hx₁.1 hx₂.1 ha hb hab, ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx₁.2, hx₂.2]
      linarith

/-- Every irredundant facet `u ∈ facetNormals S` has a nonempty relative interior. -/
lemma relintFacet_nonempty {d : ℕ} (hd : 0 < d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S) :
    (relintFacet S u).Nonempty := by
  classical
  let A : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun s => ⟪u, s⟫ = 1)
  have hA_span : Submodule.span ℝ (A : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    simpa [A, Finset.coe_filter] using (mem_facetNormals.mp hu).2
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, Submodule.span_empty] at hA_span
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [← finrank_top ℝ, ← hA_span, finrank_bot]
    rw [finrank_euclideanSpace_fin] at hdim; omega
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
  set x₀ : EuclideanSpace ℝ (Fin d) := (A.card : ℝ)⁻¹ • ∑ s ∈ A, s
  have hx₀_P : x₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Finset.convexHull_eq]
    refine ⟨fun s => if s ∈ A then (A.card : ℝ)⁻¹ else 0, fun s _ => ?_, ?_, ?_⟩
    · dsimp only; split_ifs <;> positivity
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ S),
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    · have h1 : ∑ s ∈ S, (if s ∈ A then (A.card : ℝ)⁻¹ else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ S),
          Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      rw [Finset.centerMass_eq_of_sum_1 _ id h1]
      dsimp only [x₀]
      rw [Finset.smul_sum]
      symm
      calc ∑ s ∈ A, (A.card : ℝ)⁻¹ • s
          = ∑ s ∈ A, (if s ∈ A then (A.card : ℝ)⁻¹ else 0) • s :=
            Finset.sum_congr rfl fun s hs => by simp [hs]
        _ = ∑ s ∈ S, (if s ∈ A then (A.card : ℝ)⁻¹ else 0) • s :=
            Finset.sum_subset (Finset.filter_subset _ S) fun s _ hnot => by simp [hnot]
  have hx₀_u : ⟪u, x₀⟫ = 1 := by
    dsimp only [x₀]
    rw [inner_smul_right, inner_sum]
    have hsum : (∑ s ∈ A, ⟪u, s⟫) = (A.card : ℝ) := by
      calc (∑ s ∈ A, ⟪u, s⟫) = ∑ _ ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2
        _ = (A.card : ℝ) := by simp
    rw [hsum, inv_mul_cancel₀ hcard_pos.ne']
  refine ⟨x₀, hx₀_P, hx₀_u, fun u' hu' hne => ?_⟩
  have hle : ⟪u', x₀⟫ ≤ 1 := inner_le_one_of_mem_convexHull (mem_facetNormals.mp hu').1 hx₀_P
  refine lt_of_le_of_ne hle fun heq => hne ?_
  have hall : ∀ s ∈ (A : Set (EuclideanSpace ℝ (Fin d))), ⟪u', s⟫ = 1 := by
    intro s hs
    have hsA : s ∈ A := hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hsA).1
    have hle_s : ⟪u', s⟫ ≤ 1 := (mem_facetNormals.mp hu').1 s hsS
    by_contra hne_s
    have hlt_s : ⟪u', s⟫ < 1 := lt_of_le_of_ne hle_s hne_s
    have hsum_lt : (∑ t ∈ A, ⟪u', t⟫) < (A.card : ℝ) := by
      calc (∑ t ∈ A, ⟪u', t⟫) < ∑ _ ∈ A, (1 : ℝ) :=
            Finset.sum_lt_sum (fun t ht => (mem_facetNormals.mp hu').1 t (Finset.mem_filter.mp ht).1)
              ⟨s, hsA, hlt_s⟩
        _ = (A.card : ℝ) := by simp
    have h1 : ⟪u', x₀⟫ = (A.card : ℝ)⁻¹ * ∑ t ∈ A, ⟪u', t⟫ := by
      dsimp only [x₀]; rw [inner_smul_right, inner_sum]
    have h2 : ⟪u', x₀⟫ < 1 := by
      rw [h1]
      calc (A.card : ℝ)⁻¹ * ∑ t ∈ A, ⟪u', t⟫ < (A.card : ℝ)⁻¹ * (A.card : ℝ) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
    linarith
  exact eq_of_inner_eq_one_on_span_top hA_span hall fun s hs => (Finset.mem_filter.mp hs).2

/-- Characterization of `interior (conv S)` via strict facet inequalities `∀ u ∈ facetNormals S, ⟪u, x⟫ < 1`. -/
lemma mem_interior_convexHull_iff_facetNormals {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∀ u ∈ facetNormals S, ⟪u, x⟫ < 1 := by
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  constructor
  · intro hx u hu
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hu_ne : u ≠ 0 := facetNormal_ne_zero hd hu
    set y : EuclideanSpace ℝ (Fin d) := x + (ε / (2 * ‖u‖)) • u
    have hyP : y ∈ P := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = (ε / (2 * ‖u‖)) • u by dsimp only [y]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (by positivity : 0 < 2 * ‖u‖))]
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      field_simp [hnu.ne']; linarith))
    have hy_le : ⟪u, y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 y).mp hyP u hu
    dsimp only [y] at hy_le
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hy_le
    have hpos : 0 < ε / (2 * ‖u‖) * ‖u‖ ^ 2 := by
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne; positivity
    linarith
  · intro hlt
    set U : Set (EuclideanSpace ℝ (Fin d)) := ⋂ u ∈ facetNormals S, { y | ⟪u, y⟫ < 1 }
    have hU_open : IsOpen U := isOpen_biInter_finset fun u _ =>
      isOpen_lt (innerSL ℝ u).continuous continuous_const
    have hU_sub : U ⊆ P := fun y hy => by
      rw [mem_convexHull_iff_facetNormals h0]
      intro u hu
      simp only [U, Set.mem_iInter] at hy
      exact le_of_lt (hy u hu)
    have hxU : x ∈ U := by simpa [U] using hlt
    exact interior_maximal hU_sub hU_open hxU

/-- Symmetry of `facetNormals` when `S` is negated-closed (`∀ s ∈ S, -s ∈ S`). -/
lemma neg_mem_facetNormals_of_symm {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ s ∈ S, -s ∈ S) {u : EuclideanSpace ℝ (Fin d)} :
    -u ∈ facetNormals S ↔ u ∈ facetNormals S := by
  have hdir : ∀ {v : EuclideanSpace ℝ (Fin d)}, v ∈ facetNormals S → -v ∈ facetNormals S := by
    intro v hv
    rw [mem_facetNormals] at hv ⊢
    refine ⟨fun s hs => by simpa [inner_neg_left, inner_neg_right] using hv.1 (-s) (hS s hs), ?_⟩
    rw [eq_top_iff]
    intro x _
    have hneg : -x ∈ Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪v, s⟫ = 1 } := by
      rw [hv.2]; trivial
    have hmem : ∀ y ∈ Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪v, s⟫ = 1 },
        -y ∈ Submodule.span ℝ { s : EuclideanSpace ℝ (Fin d) | s ∈ S ∧ ⟪-v, s⟫ = 1 } := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro s ⟨hsS, hvs⟩
        exact Submodule.subset_span ⟨hS s hsS, by simp [hvs]⟩
      · simp
      · intro a b _ _ ha hb; rw [neg_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [← smul_neg]; exact Submodule.smul_mem _ r ha
    simpa using hmem (-x) hneg
  exact ⟨fun h => by simpa using hdir h, hdir⟩

/-- Closure of `relintFacet S u` equals `facet (conv S) u`. -/
lemma closure_relintFacet_eq_facet {d : ℕ} (hd : 0 < d) {S : Finset (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S) :
    closure (relintFacet S u) = facet (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) u := by
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hF_closed : IsClosed (facet P u) :=
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed.inter
      (isClosed_eq (innerSL ℝ u).continuous continuous_const)
  refine Set.Subset.antisymm (closure_minimal (fun x hx => ⟨hx.1, hx.2.1⟩) hF_closed) ?_
  intro y hy
  obtain ⟨x₀, hx₀P, hx₀u, hx₀_lt⟩ := relintFacet_nonempty hd hu
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (2 * (dist x₀ y + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set z : EuclideanSpace ℝ (Fin d) := (1 - δ) • y + δ • x₀
  have hz_mem : z ∈ relintFacet S u := by
    refine ⟨(convex_convexHull ℝ _) hy.1 hx₀P (by linarith) hδ0.le (by ring), ?_, fun u' hu' hne => ?_⟩
    · dsimp only [z]; rw [inner_add_right, inner_smul_right, inner_smul_right, hy.2, hx₀u]; ring
    · dsimp only [z]; rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : ⟪u', y⟫ ≤ 1 := inner_le_one_of_mem_convexHull (mem_facetNormals.mp hu').1 hy.1
      have h2 : ⟪u', x₀⟫ < 1 := hx₀_lt u' hu' hne
      nlinarith
  refine ⟨z, hz_mem, ?_⟩
  have hdist : dist y z = δ * dist x₀ y := by
    rw [dist_eq_norm, show y - z = δ • (y - x₀) by dsimp only [z]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, ← dist_eq_norm, dist_comm]
  rw [hdist]
  have h1 : δ * dist x₀ y ≤ (ε / (2 * (dist x₀ y + 1))) * (dist x₀ y + 1) :=
    mul_le_mul (min_le_right _ _) (by linarith) dist_nonneg (by positivity)
  have h2 : (ε / (2 * (dist x₀ y + 1))) * (dist x₀ y + 1) = ε / 2 := by
    field_simp [ne_of_gt (by positivity : 0 < dist x₀ y + 1)]
  linarith

/-- Any nonempty subset `I ⊆ facetNormals S` having a common tight point `y₀ ∈ conv S`
defines an exposed face `{y ∈ conv S | ∀ u ∈ I, ⟪u, y⟫ = 1}`. -/
lemma exposed_face_of_active_normals {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {I : Finset (EuclideanSpace ℝ (Fin d))} (hI_sub : I ⊆ facetNormals S) (hI_ne : I.Nonempty)
    (hy₀ : ∃ y₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))), ∀ u ∈ I, ⟪u, y₀⟫ = 1) :
    ∃ (f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (t : ℝ), f ≠ 0 ∧
      ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        f z ≤ t ∧ (f z = t ↔ ∀ u ∈ I, ⟪u, z⟫ = 1) := by
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ (∑ u ∈ I, u)).toLinearMap
  set t : ℝ := (I.card : ℝ)
  have hf_apply : ∀ z, f z = ∑ u ∈ I, ⟪u, z⟫ := fun z => by
    change ⟪∑ u ∈ I, u, z⟫ = ∑ u ∈ I, ⟪u, z⟫
    rw [sum_inner]
  have hf_ne : f ≠ 0 := by
    intro hzero
    obtain ⟨y₀, _, hy₀I⟩ := hy₀
    have hcard_pos : (0 : ℝ) < t := Nat.cast_pos.mpr hI_ne.card_pos
    have h1 : f y₀ = 0 := by rw [hzero]; rfl
    have h2 : f y₀ = t := by
      rw [hf_apply]
      calc (∑ u ∈ I, ⟪u, y₀⟫) = ∑ _ ∈ I, (1 : ℝ) := Finset.sum_congr rfl fun u hu => hy₀I u hu
        _ = t := by simp [t]
    linarith
  refine ⟨f, t, hf_ne, fun z hz => ?_⟩
  have hle_u : ∀ u ∈ I, ⟪u, z⟫ ≤ 1 := fun u hu =>
    inner_le_one_of_mem_convexHull (mem_facetNormals.mp (hI_sub hu)).1 hz
  have hle : f z ≤ t := by
    rw [hf_apply]
    calc (∑ u ∈ I, ⟪u, z⟫) ≤ ∑ _ ∈ I, (1 : ℝ) := Finset.sum_le_sum hle_u
      _ = t := by simp [t]
  refine ⟨hle, ⟨fun heq u hu => ?_, fun hall => ?_⟩⟩
  · by_contra hne
    have hlt : ⟪u, z⟫ < 1 := lt_of_le_of_ne (hle_u u hu) hne
    have hsum_lt : (∑ u' ∈ I, ⟪u', z⟫) < ∑ _ ∈ I, (1 : ℝ) :=
      Finset.sum_lt_sum hle_u ⟨u, hu, hlt⟩
    rw [hf_apply] at heq
    have ht_eq : (∑ _ ∈ I, (1 : ℝ)) = t := by simp [t]
    linarith
  · rw [hf_apply]
    calc (∑ u ∈ I, ⟪u, z⟫) = ∑ _ ∈ I, (1 : ℝ) := Finset.sum_congr rfl hall
      _ = t := by simp [t]

/- ### Section 4: Central Symmetry of Every Facet of a Parallelohedron -/

/-- A lattice intersected with any closed ball is finite. -/
lemma finite_lattice_inter_closedBall {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    { v : EuclideanSpace ℝ (Fin d) | v ∈ lattice b ∧ ‖v‖ ≤ R }.Finite := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  obtain ⟨M, hM0, hM⟩ := L.bound
  set N : ℤ := ⌈M * max R 0⌉ + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N) N)
  have hsub : { v : EuclideanSpace ℝ (Fin d) | v ∈ lattice b ∧ ‖v‖ ≤ R } ⊆
      (box.image fun c : Fin d → ℤ => ∑ i : Fin d, c i • b i : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro v ⟨hvL, hvR⟩
    change v ∈ Submodule.span ℤ (Set.range b) at hvL
    rw [Submodule.mem_span_range_iff_exists_fun] at hvL
    obtain ⟨c, rfl⟩ := hvL
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, ?_, rfl⟩)
    rw [Fintype.mem_piFinset]
    intro i
    have hLi : L (∑ j : Fin d, c j • b j) i = (c i : ℝ) := by
      change b.equivFun (∑ j : Fin d, c j • b j) i = (c i : ℝ)
      have hsum : (∑ j : Fin d, c j • b j) = ∑ j : Fin d, (c j : ℝ) • b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Int.cast_smul_eq_zsmul ℝ (c j) (b j)).symm
      rw [hsum, map_sum]
      simp [Module.Basis.equivFun_apply, Finsupp.single_apply]
    have hnorm_i : |(c i : ℝ)| ≤ M * max R 0 := by
      calc |(c i : ℝ)| = ‖L (∑ j : Fin d, c j • b j) i‖ := by rw [hLi, Real.norm_eq_abs]
        _ ≤ ‖L (∑ j : Fin d, c j • b j)‖ := norm_le_pi_norm _ i
        _ ≤ M * ‖∑ j : Fin d, c j • b j‖ := hM _
        _ ≤ M * max R 0 := mul_le_mul_of_nonneg_left (hvR.trans (le_max_left R 0)) hM0.le
    have hceil : M * max R 0 ≤ (⌈M * max R 0⌉ : ℝ) := Int.le_ceil _
    rw [Finset.mem_Icc]
    have h1 : (c i : ℝ) ≤ (N : ℝ) := by
      have := (abs_le.mp hnorm_i).2
      have hN : (N : ℝ) = (⌈M * max R 0⌉ : ℝ) + 1 := by push_cast [N]; rfl
      linarith
    have h2 : (-(N : ℝ)) ≤ (c i : ℝ) := by
      have := (abs_le.mp hnorm_i).1
      have hN : (N : ℝ) = (⌈M * max R 0⌉ : ℝ) + 1 := by push_cast [N]; rfl
      linarith
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
  exact (box.image _).finite_toSet.subset hsub

/-- Finite Baire exclusion: a nonempty open set cannot be covered by finitely many closed sets
with empty interior. -/
lemma exists_mem_open_not_mem_finset_closed_empty_interior {E : Type*} [TopologicalSpace E]
    {U : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {ι : Type*} (I : Finset ι) (F : ι → Set E)
    (hclosed : ∀ i ∈ I, IsClosed (F i)) (hint : ∀ i ∈ I, interior (F i) = ∅) :
    ∃ x ∈ U, ∀ i ∈ I, x ∉ F i := by
  classical
  induction I using Finset.induction_on generalizing U with
  | empty =>
      obtain ⟨x, hx⟩ := hU_ne
      exact ⟨x, hx, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
      have hne_diff : (U \ F a).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hsub : U ⊆ interior (F a) := interior_maximal hemp hU_open
        rw [hint a (Finset.mem_insert_self a s)] at hsub
        obtain ⟨x, hx⟩ := hU_ne
        exact hsub hx
      have hopen_diff : IsOpen (U \ F a) := hU_open.sdiff (hclosed a (Finset.mem_insert_self a s))
      obtain ⟨x, hx, hxs⟩ := ih hopen_diff hne_diff
        (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
        (fun i hi => hint i (Finset.mem_insert_of_mem hi))
      refine ⟨x, hx.1, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hx.2
      · exact hxs i his

/-- Coordinate-0 slice of a compact convex set `C ⊆ Fin (m + 1) → ℝ` at a height `t`. -/
def topSlice {m : ℕ} (C : Set (Fin (m + 1) → ℝ)) : Set (Fin m → ℝ) :=
  slice C (sSup (proj0 C))

def botSlice {m : ℕ} (C : Set (Fin (m + 1) → ℝ)) : Set (Fin m → ℝ) :=
  slice C (sInf (proj0 C))

/-- Cone-interior lemma: if `C ⊆ Fin (m + 1) → ℝ` is convex with `x₀ ∈ interior C` (`x₀ 0 < t`),
and `y ∈ interior (slice C t)` with `slice C t ⊆ ...`, then any ray from `(t, y)` going slightly
below `t` enters `interior C`. -/
lemma mem_interior_of_mem_interior_slice_below {m : ℕ} {C : Set (Fin (m + 1) → ℝ)}
    (hC_conv : Convex ℝ C) {x₀ : Fin (m + 1) → ℝ} (hx₀ : x₀ ∈ interior C)
    {t : ℝ} {y : Fin m → ℝ} (hy : y ∈ interior (slice C t)) (hx₀_lt : x₀ 0 < t)
    {v : Fin (m + 1) → ℝ} (hv_neg : v 0 < 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y + δ • v ∈ interior C := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy)
  set Δ : ℝ := t - x₀ 0
  have hΔ : 0 < Δ := by linarith
  set c : ℝ := (-v 0) / Δ
  have hc : 0 < c := div_pos (by linarith) hΔ
  set M : ℝ := ‖Fin.tail v‖ + c * ‖y - Fin.tail x₀‖ + 1
  have hM : 0 < M := by positivity
  set δ₀ : ℝ := min (1 / (2 * c)) (r / (2 * M))
  have hδ₀ : 0 < δ₀ := lt_min (div_pos one_pos (by positivity)) (div_pos hr (by positivity))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  set lam : ℝ := δ * c
  have hlam0 : 0 < lam := mul_pos hδ.1 hc
  have hlam_half : lam < 1 / 2 := by
    have h1 : δ < 1 / (2 * c) := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    calc lam = δ * c := rfl
      _ < (1 / (2 * c)) * c := mul_lt_mul_of_pos_right h1 hc
      _ = 1 / 2 := by field_simp [hc.ne']
  have h1mlam : 1 / 2 < 1 - lam := by linarith
  set y' : Fin m → ℝ := (1 - lam)⁻¹ • (y + δ • Fin.tail v - lam • Fin.tail x₀)
  have hy'_dist : dist y' y < r := by
    rw [dist_eq_norm]
    have hdiff : y' - y = (1 - lam)⁻¹ • (δ • Fin.tail v + lam • (y - Fin.tail x₀)) := by
      have hne : (1 - lam) ≠ 0 := by linarith
      have hsub : y + δ • Fin.tail v - lam • Fin.tail x₀ - (1 - lam) • y =
          δ • Fin.tail v + lam • (y - Fin.tail x₀) := by module
      calc y' - y
          = (1 - lam)⁻¹ • (y + δ • Fin.tail v - lam • Fin.tail x₀) -
              (1 - lam)⁻¹ • ((1 - lam) • y) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (1 - lam)⁻¹ • (y + δ • Fin.tail v - lam • Fin.tail x₀ - (1 - lam) • y) :=
              (smul_sub _ _ _).symm
        _ = (1 - lam)⁻¹ • (δ • Fin.tail v + lam • (y - Fin.tail x₀)) := by rw [hsub]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    have hnum : ‖δ • Fin.tail v + lam • (y - Fin.tail x₀)‖ ≤ δ * M := by
      calc ‖δ • Fin.tail v + lam • (y - Fin.tail x₀)‖
          ≤ ‖δ • Fin.tail v‖ + ‖lam • (y - Fin.tail x₀)‖ := norm_add_le _ _
        _ = δ * ‖Fin.tail v‖ + (δ * c) * ‖y - Fin.tail x₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ.1, abs_of_pos hlam0]
        _ ≤ δ * M := by
            dsimp only [M]; nlinarith [hδ.1]
    have hinv_le : (1 - lam)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have hδ_le : δ < r / (2 * M) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    calc (1 - lam)⁻¹ * ‖δ • Fin.tail v + lam • (y - Fin.tail x₀)‖
        ≤ 2 * (δ * M) := mul_le_mul hinv_le hnum (norm_nonneg _) two_pos.le
      _ < 2 * ((r / (2 * M)) * M) := by
          apply mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hδ_le hM) two_pos
      _ = r := by field_simp [hM.ne']
  have hy'_mem : y' ∈ slice C t := interior_subset (hball hy'_dist)
  have hcomb : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y + δ • v =
      (1 - lam) • Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y' + lam • x₀ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
      have hlamΔ : lam * Δ = -δ * v 0 := by
        dsimp only [lam, c]; field_simp [hΔ.ne']
      dsimp only [Δ] at hlamΔ
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
      have hne : (1 - lam) ≠ 0 := by linarith
      have hy'j : y' j = (1 - lam)⁻¹ * (y j + δ * v j.succ - lam * x₀ j.succ) := by
        simp [y', Fin.tail]
      rw [hy'j, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      ring
  rw [hcomb]
  have hmem := hC_conv.openSegment_closure_interior_subset_interior (subset_closure hy'_mem) hx₀
  exact hmem ⟨1 - lam, lam, by linarith, hlam0, by ring, rfl⟩

/-- Reflection of `Fin (m + 1) → ℝ` negating coordinate `0`. -/
def flip0 {m : ℕ} : (Fin (m + 1) → ℝ) ≃ₗᵢ[ℝ] (Fin (m + 1) → ℝ) where
  toFun x := Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-x 0) (Fin.tail x)
  invFun x := Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-x 0) (Fin.tail x)
  left_inv x := by
    ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
  right_inv x := by
    ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
  map_add' x y := by
    ext i; refine Fin.cases ?_ (fun j => by simp [Fin.tail]) i
    simp; ring
  map_smul' r x := by
    ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
  norm_map' x := by
    rw [Pi.norm_def, Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ => ?_
    refine Fin.cases ?_ (fun j => by simp [Fin.tail]) i
    simp

/-- For a compact convex set `A ⊆ Fin (m + 1) → ℝ` with nonempty interior,
`proj0 A = Icc (sInf (proj0 A)) (sSup (proj0 A))` and its endpoints match `proj0 (interior A)`. -/
lemma proj0_compact_convex_eq_Icc {m : ℕ} {A : Set (Fin (m + 1) → ℝ)}
    (hAc : IsCompact A) (hAv : Convex ℝ A) (hAi : (interior A).Nonempty) :
    proj0 A = Icc (sInf (proj0 A)) (sSup (proj0 A)) ∧
    sInf (proj0 A) = sInf (proj0 (interior A)) ∧
    sSup (proj0 A) = sSup (proj0 (interior A)) ∧
    sInf (proj0 A) < sSup (proj0 A) := by
  have hcl : closure (interior A) = A := by
    rw [hAv.closure_interior_eq_closure_of_nonempty_interior hAi, hAc.isClosed.closure_eq]
  have hnice : IsNice (interior A) :=
    ⟨hAi, isOpen_interior, hAc.isBounded.subset interior_subset, hAv.interior⟩
  obtain ⟨h1, hlt⟩ := isNice_real_eq_Ioo (isNice_proj0 hnice)
  set a₁ : ℝ := sInf (proj0 (interior A))
  set a₂ : ℝ := sSup (proj0 (interior A))
  have hcomp_p : IsCompact (proj0 A) := hAc.image (continuous_apply 0)
  have hcl_p : closure (proj0 (interior A)) = proj0 A := by
    refine Set.Subset.antisymm (closure_minimal (Set.image_mono interior_subset) hcomp_p.isClosed) ?_
    have hsub := image_closure_subset_closure_image (f := fun x : Fin (m + 1) → ℝ => x 0)
      (s := interior A) (continuous_apply 0)
    rwa [hcl] at hsub
  have hIcc : proj0 A = Icc a₁ a₂ := by
    rw [← hcl_p, h1, closure_Ioo hlt.ne]
  have hinf : sInf (proj0 A) = a₁ := by rw [hIcc, csInf_Icc hlt.le]
  have hsup : sSup (proj0 A) = a₂ := by rw [hIcc, csSup_Icc hlt.le]
  exact ⟨by rw [hinf, hsup]; exact hIcc, hinf, hsup, by rw [hinf, hsup]; exact hlt⟩

/-- Top-face and bottom-face `(m - 1)`-volumes of a convex body `K ⊆ Fin (m + 1) → ℝ` are equal
whenever `K` is dissected into finitely many centrally symmetric full-dimensional compact convex
pieces with pairwise disjoint interiors. -/
theorem topSlice_volume_eq_botSlice_volume_of_symm_dissection {m : ℕ}
    {K : Set (Fin (m + 1) → ℝ)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty)
    {ι : Type*} (I : Finset ι) (C : ι → Set (Fin (m + 1) → ℝ))
    (hC_comp : ∀ i ∈ I, IsCompact (C i))
    (hC_conv : ∀ i ∈ I, Convex ℝ (C i))
    (hC_int : ∀ i ∈ I, (interior (C i)).Nonempty)
    (hC_symm : ∀ i ∈ I, ∃ p : Fin (m + 1) → ℝ, ∀ x ∈ C i, 2 • p - x ∈ C i)
    (hC_cov : K = ⋃ i ∈ I, C i)
    (hC_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (interior (C i)) (interior (C j))) :
    volume (topSlice K) = volume (botSlice K) := by
  classical
  have hprojK_eq := proj0_compact_convex_eq_Icc hK_comp hK_conv hK_int
  have hC_proj : ∀ i ∈ I, sInf (proj0 (C i)) < sSup (proj0 (C i)) ∧
      sInf (proj0 K) ≤ sInf (proj0 (C i)) ∧ sSup (proj0 (C i)) ≤ sSup (proj0 K) ∧
      (∀ x ∈ C i, sInf (proj0 (C i)) ≤ x 0 ∧ x 0 ≤ sSup (proj0 (C i))) := by
    intro i hi
    obtain ⟨hIcc, _, _, hlt⟩ := proj0_compact_convex_eq_Icc (hC_comp i hi) (hC_conv i hi) (hC_int i hi)
    have hsub : proj0 (C i) ⊆ proj0 K := Set.image_mono (by rw [hC_cov]; exact Set.subset_biUnion_of_mem hi)
    have hne : (proj0 (C i)).Nonempty := (hC_int i hi).mono interior_subset |>.image _
    refine ⟨hlt,
      csInf_le_csInf (hK_comp.image (continuous_apply 0)).isBounded.bddBelow hne hsub,
      csSup_le_csSup (hK_comp.image (continuous_apply 0)).isBounded.bddAbove hne hsub,
      fun x hx => ?_⟩
    have hx0 : x 0 ∈ proj0 (C i) := ⟨x, hx, rfl⟩
    rw [hIcc] at hx0
    exact hx0
  -- Each piece's top and bottom face have equal m-dimensional volume by central symmetry.
  have hpiece_eq : ∀ i ∈ I, volume (topSlice (C i)) = volume (botSlice (C i)) := by
    intro i hi
    obtain ⟨p, hp⟩ := hC_symm i hi
    have hmid : sInf (proj0 (C i)) + sSup (proj0 (C i)) = 2 * p 0 := by
      have hne : (proj0 (C i)).Nonempty := (hC_int i hi).mono interior_subset |>.image _
      have hbddA : BddAbove (proj0 (C i)) := ((hC_comp i hi).image (continuous_apply 0)).isBounded.bddAbove
      have hbddB : BddBelow (proj0 (C i)) := ((hC_comp i hi).image (continuous_apply 0)).isBounded.bddBelow
      have h1 : 2 * p 0 - sSup (proj0 (C i)) ∈ proj0 (C i) := by
        obtain ⟨x, hx, hx0⟩ := (hC_comp i hi).image (continuous_apply 0) |>.isClosed.csSup_mem hne hbddA
        have hx0' : x 0 = sSup (proj0 (C i)) := hx0
        have hx' : 2 • p - x ∈ C i := hp x hx
        refine ⟨2 • p - x, hx', ?_⟩
        simp only [Pi.sub_apply, two_smul, Pi.add_apply, hx0']; ring
      have h2 : 2 * p 0 - sInf (proj0 (C i)) ∈ proj0 (C i) := by
        obtain ⟨x, hx, hx0⟩ := (hC_comp i hi).image (continuous_apply 0) |>.isClosed.csInf_mem hne hbddB
        have hx0' : x 0 = sInf (proj0 (C i)) := hx0
        have hx' : 2 • p - x ∈ C i := hp x hx
        refine ⟨2 • p - x, hx', ?_⟩
        simp only [Pi.sub_apply, two_smul, Pi.add_apply, hx0']; ring
      have hle1 : sInf (proj0 (C i)) ≤ 2 * p 0 - sSup (proj0 (C i)) := csInf_le hbddB h1
      have hle2 : 2 * p 0 - sInf (proj0 (C i)) ≤ sSup (proj0 (C i)) := le_csSup hbddA h2
      linarith
    have hmap : (fun y : Fin m → ℝ => 2 • Fin.tail p - y) '' topSlice (C i) = botSlice (C i) := by
      ext z
      simp only [Set.mem_image, topSlice, botSlice, slice, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hmem := hp _ hy
        have heq : 2 • p - Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sSup (proj0 (C i))) y =
            Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 (C i))) (2 • Fin.tail p - y) := by
          ext k; refine Fin.cases ?_ (fun j => by simp [Fin.tail]) k
          simp only [Pi.sub_apply, Fin.cons_zero, two_smul, Pi.add_apply]; linarith
        rwa [← heq]
      · intro hz
        refine ⟨2 • Fin.tail p - z, ?_, by module⟩
        have hmem := hp _ hz
        have heq : 2 • p - Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 (C i))) z =
            Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sSup (proj0 (C i))) (2 • Fin.tail p - z) := by
          ext k; refine Fin.cases ?_ (fun j => by simp [Fin.tail]) k
          simp only [Pi.sub_apply, Fin.cons_zero, two_smul, Pi.add_apply]; linarith
        rwa [← heq]
    have htop_meas : MeasurableSet (topSlice (C i)) := by
      have hcons_cont : Continuous (fun y : Fin m → ℝ =>
          Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sSup (proj0 (C i))) y) :=
        continuous_fin_cons.comp (continuous_const.prodMk continuous_id)
      exact ((hC_comp i hi).isClosed.preimage hcons_cont).measurableSet
    have hvol_refl : volume ((fun y : Fin m → ℝ => 2 • Fin.tail p - y) '' topSlice (C i)) =
        volume (topSlice (C i)) := by
      have h1 : (fun y : Fin m → ℝ => 2 • Fin.tail p - y) '' topSlice (C i) =
          (fun y => -(2 • Fin.tail p) + y) ⁻¹' (-topSlice (C i)) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_neg]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have heq : -(-(2 • Fin.tail p) + (2 • Fin.tail p - y)) = y := by abel
          rwa [heq]
        · intro hz
          exact ⟨-(-(2 • Fin.tail p) + z), hz, by abel⟩
      rw [h1, measure_preimage_add]
      have hneg : -topSlice (C i) = (-1 : ℝ) • topSlice (C i) := by
        ext x; simp
      rw [hneg, Measure.addHaar_smul]
      simp
    rw [← hmap, hvol_refl]
  -- Helper: convexity, closedness, and finite volume of any slice of a compact convex set.
  have hslice_props : ∀ {A : Set (Fin (m + 1) → ℝ)} (hAc : IsCompact A) (hAv : Convex ℝ A) (t : ℝ),
      IsClosed (slice A t) ∧ Convex ℝ (slice A t) ∧ volume (slice A t) < ⊤ ∧
      volume (frontier (slice A t)) = 0 := by
    intro A hAc hAv t
    have hcons_cont : Continuous (fun y : Fin m → ℝ => Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y) :=
      continuous_fin_cons.comp (continuous_const.prodMk continuous_id)
    have hcl : IsClosed (slice A t) := hAc.isClosed.preimage hcons_cont
    have hconv : Convex ℝ (slice A t) := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      change Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t (a • y₁ + b • y₂) ∈ A
      have hcomb : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t (a • y₁ + b • y₂) =
          a • Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y₁ +
          b • Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y₂ := by
        ext k; refine Fin.cases ?_ (fun j => by simp) k
        simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc t = (a + b) * t := by rw [hab, one_mul]
          _ = a * t + b * t := add_mul a b t
      rw [hcomb]; exact hAv hy₁ hy₂ ha hb hab
    have hbdd : Bornology.IsBounded (slice A t) := by
      obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall 0
      refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := R)).subset fun y hy => ?_
      have h1 : ‖Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
      have h2 : ‖y‖ ≤ ‖Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j; simpa using norm_le_pi_norm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y) j.succ
      simpa [Metric.mem_closedBall, dist_zero_right] using h2.trans h1
    exact ⟨hcl, hconv, hbdd.measure_lt_top, hconv.addHaar_frontier volume⟩
  -- Helper: measure of a finite union of pairwise a.e.-disjoint measurable sets equals the sum.
  have hsum_union : ∀ (J : Finset ι) (F : ι → Set (Fin m → ℝ)),
      (∀ i ∈ J, MeasurableSet (F i)) →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → volume (F i ∩ F j) = 0) →
      volume (⋃ i ∈ J, F i) = ∑ i ∈ J, volume (F i) := by
    intro J F hFm hF0
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hinter0 : volume (F a ∩ ⋃ i ∈ s, F i) = 0 := by
          rw [Set.inter_iUnion₂]
          refine le_antisymm ?_ bot_le
          calc volume (⋃ i ∈ s, F a ∩ F i)
              ≤ ∑ i ∈ s, volume (F a ∩ F i) := measure_biUnion_finset_le s _
            _ = 0 := Finset.sum_eq_zero fun i hi =>
                hF0 a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
        have hdisj : AEDisjoint volume (F a) (⋃ i ∈ s, F i) := hinter0
        rw [measure_union₀ (Finset.measurableSet_biUnion s fun i hi =>
          hFm i (Finset.mem_insert_of_mem hi)).nullMeasurableSet hdisj,
          ih (fun i hi => hFm i (Finset.mem_insert_of_mem hi))
            (fun i hi j hj hne => hF0 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)]
  have hflip_int : ∀ A : Set (Fin (m + 1) → ℝ), interior (flip0 '' A) = flip0 '' interior A := fun A =>
    (flip0.toHomeomorph.image_interior A).symm
  have hflip_invol : ∀ x : Fin (m + 1) → ℝ, flip0 (flip0 x) = x := fun x => flip0.symm_apply_apply x
  -- Step A: Same-height top slices (and symmetrically bottom slices) have measure-zero pairwise overlap.
  have htop_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → sSup (proj0 (C i)) = sSup (proj0 (C j)) →
      volume (topSlice (C i) ∩ topSlice (C j)) = 0 := by
    intro i hi j hj hne hteq
    have hint_disj : Disjoint (interior (topSlice (C i))) (interior (topSlice (C j))) := by
      rw [Set.disjoint_left]
      intro y hyi hyj
      obtain ⟨xi, hxi⟩ := hC_int i hi
      obtain ⟨xj, hxj⟩ := hC_int j hj
      have hxi_lt : xi 0 < sSup (proj0 (C i)) := by
        obtain ⟨_, _, hsup_eq, _⟩ := proj0_compact_convex_eq_Icc (hC_comp i hi) (hC_conv i hi) (hC_int i hi)
        obtain ⟨h1, _⟩ := isNice_real_eq_Ioo (isNice_proj0 (⟨hC_int i hi, isOpen_interior,
          (hC_comp i hi).isBounded.subset interior_subset, (hC_conv i hi).interior⟩ : IsNice (interior (C i))))
        have hxi_p : xi 0 ∈ proj0 (interior (C i)) := ⟨xi, hxi, rfl⟩
        rw [h1, ← hsup_eq] at hxi_p; exact hxi_p.2
      have hxj_lt : xj 0 < sSup (proj0 (C j)) := by
        obtain ⟨_, _, hsup_eq, _⟩ := proj0_compact_convex_eq_Icc (hC_comp j hj) (hC_conv j hj) (hC_int j hj)
        obtain ⟨h1, _⟩ := isNice_real_eq_Ioo (isNice_proj0 (⟨hC_int j hj, isOpen_interior,
          (hC_comp j hj).isBounded.subset interior_subset, (hC_conv j hj).interior⟩ : IsNice (interior (C j))))
        have hxj_p : xj 0 ∈ proj0 (interior (C j)) := ⟨xj, hxj, rfl⟩
        rw [h1, ← hsup_eq] at hxj_p; exact hxj_p.2
      set e0 : Fin (m + 1) → ℝ := Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-1) 0
      have he0 : e0 0 < 0 := by simp [e0]
      obtain ⟨δ₁, hδ₁, h1⟩ := mem_interior_of_mem_interior_slice_below (hC_conv i hi) hxi hyi hxi_lt he0
      obtain ⟨δ₂, hδ₂, h2⟩ := mem_interior_of_mem_interior_slice_below (hC_conv j hj) hxj hyj hxj_lt he0
      set δ : ℝ := min δ₁ δ₂ / 2
      have hδ0 : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
      have hm1 := h1 δ ⟨hδ0, lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)⟩
      have hm2 := h2 δ ⟨hδ0, lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)⟩
      rw [← hteq] at hm2
      exact Set.disjoint_left.mp (hC_disj i hi j hj hne) hm1 hm2
    have hsub : topSlice (C i) ∩ topSlice (C j) ⊆ frontier (topSlice (C i)) ∪ frontier (topSlice (C j)) := by
      rintro y ⟨hyi, hyj⟩
      by_cases hi' : y ∈ interior (topSlice (C i))
      · right
        have hnot : y ∉ interior (topSlice (C j)) := fun hj' => Set.disjoint_left.mp hint_disj hi' hj'
        exact ⟨subset_closure hyj, hnot⟩
      · left; exact ⟨subset_closure hyi, hi'⟩
    refine le_antisymm ?_ bot_le
    calc volume (topSlice (C i) ∩ topSlice (C j))
        ≤ volume (frontier (topSlice (C i)) ∪ frontier (topSlice (C j))) := measure_mono hsub
      _ ≤ volume (frontier (topSlice (C i))) + volume (frontier (topSlice (C j))) := measure_union_le _ _
      _ = 0 := by
          dsimp only [topSlice]
          rw [(hslice_props (hC_comp i hi) (hC_conv i hi) _).2.2.2,
            (hslice_props (hC_comp j hj) (hC_conv j hj) _).2.2.2, add_zero]
  have hbot_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → sInf (proj0 (C i)) = sInf (proj0 (C j)) →
      volume (botSlice (C i) ∩ botSlice (C j)) = 0 := by
    intro i hi j hj hne hteq
    have hint_disj : Disjoint (interior (botSlice (C i))) (interior (botSlice (C j))) := by
      rw [Set.disjoint_left]
      intro y hyi hyj
      have hflip_slice : ∀ (A : Set (Fin (m + 1) → ℝ)) (t : ℝ), slice (flip0 '' A) (-t) = slice A t := by
        intro A t; ext z; simp only [slice, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨x, hx, hxEq⟩
          have : x = Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t z := by
            have h1 := congr_arg flip0 hxEq
            rw [hflip_invol] at h1
            rw [h1]; ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
          rwa [← this]
        · intro hz
          refine ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t z, hz, ?_⟩
          ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
      obtain ⟨xi, hxi⟩ := hC_int i hi
      obtain ⟨xj, hxj⟩ := hC_int j hj
      have hxi_gt : sInf (proj0 (C i)) < xi 0 := by
        obtain ⟨_, hinf_eq, _, _⟩ := proj0_compact_convex_eq_Icc (hC_comp i hi) (hC_conv i hi) (hC_int i hi)
        obtain ⟨h1, _⟩ := isNice_real_eq_Ioo (isNice_proj0 (⟨hC_int i hi, isOpen_interior,
          (hC_comp i hi).isBounded.subset interior_subset, (hC_conv i hi).interior⟩ : IsNice (interior (C i))))
        have hxi_p : xi 0 ∈ proj0 (interior (C i)) := ⟨xi, hxi, rfl⟩
        rw [h1, ← hinf_eq] at hxi_p; exact hxi_p.1
      have hxj_gt : sInf (proj0 (C j)) < xj 0 := by
        obtain ⟨_, hinf_eq, _, _⟩ := proj0_compact_convex_eq_Icc (hC_comp j hj) (hC_conv j hj) (hC_int j hj)
        obtain ⟨h1, _⟩ := isNice_real_eq_Ioo (isNice_proj0 (⟨hC_int j hj, isOpen_interior,
          (hC_comp j hj).isBounded.subset interior_subset, (hC_conv j hj).interior⟩ : IsNice (interior (C j))))
        have hxj_p : xj 0 ∈ proj0 (interior (C j)) := ⟨xj, hxj, rfl⟩
        rw [h1, ← hinf_eq] at hxj_p; exact hxj_p.1
      set e0 : Fin (m + 1) → ℝ := Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-1) 0
      have he0 : e0 0 < 0 := by simp [e0]
      have hyi' : y ∈ interior (slice (flip0 '' C i) (-sInf (proj0 (C i)))) := by rwa [hflip_slice]
      have hyj' : y ∈ interior (slice (flip0 '' C j) (-sInf (proj0 (C j)))) := by rwa [hflip_slice]
      have hxi' : flip0 xi ∈ interior (flip0 '' C i) := by rw [hflip_int]; exact ⟨xi, hxi, rfl⟩
      have hxj' : flip0 xj ∈ interior (flip0 '' C j) := by rw [hflip_int]; exact ⟨xj, hxj, rfl⟩
      obtain ⟨δ₁, hδ₁, h1⟩ := mem_interior_of_mem_interior_slice_below
        ((hC_conv i hi).linear_image flip0.toLinearMap) hxi' hyi' (by simp [flip0, hxi_gt]) he0
      obtain ⟨δ₂, hδ₂, h2⟩ := mem_interior_of_mem_interior_slice_below
        ((hC_conv j hj).linear_image flip0.toLinearMap) hxj' hyj' (by simp [flip0, hxj_gt]) he0
      set δ : ℝ := min δ₁ δ₂ / 2
      have hδ0 : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
      have hm1 : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-sInf (proj0 (C i))) y + δ • e0 ∈
          interior (flip0 '' C i) :=
        h1 δ ⟨hδ0, lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)⟩
      have hm2 : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-sInf (proj0 (C j))) y + δ • e0 ∈
          interior (flip0 '' C j) :=
        h2 δ ⟨hδ0, lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)⟩
      rw [← hteq] at hm2
      rw [hflip_int] at hm1 hm2
      obtain ⟨z₁, hz₁, hEq1⟩ := hm1
      obtain ⟨z₂, hz₂, hEq2⟩ := hm2
      have hzEq : z₁ = z₂ := flip0.injective (hEq1.trans hEq2.symm)
      exact Set.disjoint_left.mp (hC_disj i hi j hj hne) hz₁ (hzEq ▸ hz₂)
    have hsub : botSlice (C i) ∩ botSlice (C j) ⊆ frontier (botSlice (C i)) ∪ frontier (botSlice (C j)) := by
      rintro y ⟨hyi, hyj⟩
      by_cases hi' : y ∈ interior (botSlice (C i))
      · right; exact ⟨subset_closure hyj, fun hj' => Set.disjoint_left.mp hint_disj hi' hj'⟩
      · left; exact ⟨subset_closure hyi, hi'⟩
    refine le_antisymm ?_ bot_le
    calc volume (botSlice (C i) ∩ botSlice (C j))
        ≤ volume (frontier (botSlice (C i)) ∪ frontier (botSlice (C j))) := measure_mono hsub
      _ ≤ volume (frontier (botSlice (C i))) + volume (frontier (botSlice (C j))) := measure_union_le _ _
      _ = 0 := by
          dsimp only [botSlice]
          rw [(hslice_props (hC_comp i hi) (hC_conv i hi) _).2.2.2,
            (hslice_props (hC_comp j hj) (hC_conv j hj) _).2.2.2, add_zero]
  -- Step B: At every interior height `t ∈ (sInf (proj0 K), sSup (proj0 K))`, top and bottom slices match a.e.
  have hinterior_one_way : ∀ {K' : Set (Fin (m + 1) → ℝ)} (hK'c : IsCompact K') (hK'v : Convex ℝ K')
      (hK'i : (interior K').Nonempty) (C' : ι → Set (Fin (m + 1) → ℝ))
      (hC'c : ∀ i ∈ I, IsCompact (C' i)) (hC'v : ∀ i ∈ I, Convex ℝ (C' i))
      (hC'i : ∀ i ∈ I, (interior (C' i)).Nonempty)
      (hC'cov : K' = ⋃ i ∈ I, C' i)
      (hC'disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (interior (C' i)) (interior (C' j)))
      (t : ℝ) (ht : t ∈ Ioo (sInf (proj0 K')) (sSup (proj0 K'))),
      volume (⋃ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), topSlice (C' i)) ≤
        volume (⋃ j ∈ I.filter (fun j => sInf (proj0 (C' j)) = t), botSlice (C' j)) := by
    intro K' hK'c hK'v hK'i C' hC'c hC'v hC'i hC'cov hC'disj t ht
    have hK'nice : IsNice (interior K') :=
      ⟨hK'i, isOpen_interior, hK'c.isBounded.subset interior_subset, hK'v.interior⟩
    have hK'cl : closure (interior K') = K' := by
      rw [hK'v.closure_interior_eq_closure_of_nonempty_interior hK'i, hK'c.isClosed.closure_eq]
    have ht_proj : t ∈ proj0 (interior K') := by
      obtain ⟨_, hinf, hsup, _⟩ := proj0_compact_convex_eq_Icc hK'c hK'v hK'i
      obtain ⟨h1, _⟩ := isNice_real_eq_Ioo (isNice_proj0 hK'nice)
      rw [h1, ← hinf, ← hsup]; exact ht
    have hpt_match : ∀ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t),
        ∀ y ∈ interior (topSlice (C' i)), y ∈ slice (interior K') t →
        ∃ j ∈ I.filter (fun j => sInf (proj0 (C' j)) = t), y ∈ botSlice (C' j) := by
      intro i hi y hy_int hy_K
      have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
      have hti : sSup (proj0 (C' i)) = t := (Finset.mem_filter.mp hi).2
      have hopenK : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y ∈ interior K' := hy_K
      obtain ⟨ε₀, hε₀, hballK⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hopenK)
      let seq : ℕ → Fin (m + 1) → ℝ := fun n =>
        Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (t + ε₀ / (2 * ((n : ℝ) + 1))) y
      have hseq_K : ∀ n : ℕ, seq n ∈ K' := fun n => by
        refine interior_subset (hballK ?_)
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε₀]
        intro k
        refine Fin.cases ?_ (fun r => by simp [seq, hε₀]) k
        simp only [Pi.sub_apply, Fin.cons_zero, seq, add_sub_cancel_left, Real.norm_eq_abs,
          abs_of_pos (div_pos hε₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)))]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
        nlinarith
      have hseq_ex : ∀ n : ℕ, ∃ j ∈ I, seq n ∈ C' j := fun n => by
        have hm := hseq_K n
        rw [hC'cov, Set.mem_iUnion₂] at hm
        obtain ⟨j, hj, hmem⟩ := hm
        exact ⟨j, hj, hmem⟩
      let pick : ℕ → ι := fun n => (hseq_ex n).choose
      have hpick_mem : ∀ n, pick n ∈ I := fun n => (hseq_ex n).choose_spec.1
      have hpick_in : ∀ n, seq n ∈ C' (pick n) := fun n => (hseq_ex n).choose_spec.2
      have hinf_fiber : ∃ j ∈ I, ∀ N : ℕ, ∃ n ≥ N, pick n = j := by
        by_contra hall
        push Not at hall
        let Nmax : ℕ := I.sup fun j => if h : j ∈ I then (hall j h).choose else 0
        have hlt : pick Nmax ∈ I := hpick_mem Nmax
        have hbound : (hall (pick Nmax) hlt).choose ≤ Nmax := by
          have := Finset.le_sup (f := fun j => if h : j ∈ I then (hall j h).choose else 0) hlt
          simpa [hlt] using this
        exact (hall (pick Nmax) hlt).choose_spec Nmax hbound rfl
      obtain ⟨j, hjI, hj_inf⟩ := hinf_fiber
      have hj_ne_i : j ≠ i := by
        intro heq
        subst heq
        obtain ⟨n, _, hn⟩ := hj_inf 0
        have hmem := hpick_in n; rw [hn] at hmem
        have hbdd : BddAbove (proj0 (C' j)) := ((hC'c j hjI).image (continuous_apply 0)).isBounded.bddAbove
        have hle : (seq n) 0 ≤ sSup (proj0 (C' j)) := le_csSup hbdd ⟨seq n, hmem, rfl⟩
        have hgt : t < (seq n) 0 := by simp [seq]; positivity
        linarith
      have hy_Cj : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y ∈ C' j := by
        rw [← (hC'c j hjI).isClosed.closure_eq, Metric.mem_closure_iff]
        intro r hr
        obtain ⟨N, hN⟩ := exists_nat_gt (ε₀ / (2 * r))
        obtain ⟨n, hnN, hn⟩ := hj_inf N
        refine ⟨seq n, hn ▸ hpick_in n, ?_⟩
        rw [dist_eq_norm, pi_norm_lt_iff hr]
        intro k
        refine Fin.cases ?_ (fun s => by simp [seq, hr]) k
        simp only [Pi.sub_apply, Fin.cons_zero, seq, sub_add_cancel_left, norm_neg, Real.norm_eq_abs,
          abs_of_pos (div_pos hε₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)))]
        have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
        have h1 : ε₀ / (2 * r) < (n : ℝ) + 1 := by linarith
        have h2 : ε₀ < ((n : ℝ) + 1) * (2 * r) := (div_lt_iff₀ (by positivity)).mp h1
        linarith
      have hinf_le : sInf (proj0 (C' j)) ≤ t :=
        csInf_le ((hC'c j hjI).image (continuous_apply 0)).isBounded.bddBelow
          ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y, hy_Cj, by simp⟩
      have hinf_eq : sInf (proj0 (C' j)) = t := by
        refine le_antisymm hinf_le ?_
        by_contra hlt
        push Not at hlt
        obtain ⟨_, hinfj, hsupj, hltj⟩ := proj0_compact_convex_eq_Icc (hC'c j hjI) (hC'v j hjI) (hC'i j hjI)
        have hCj_nice : IsNice (interior (C' j)) :=
          ⟨hC'i j hjI, isOpen_interior, (hC'c j hjI).isBounded.subset interior_subset, (hC'v j hjI).interior⟩
        obtain ⟨h1j, _⟩ := isNice_real_eq_Ioo (isNice_proj0 hCj_nice)
        have hex_xj : ∃ xj ∈ interior (C' j), xj 0 < t := by
          set mid : ℝ := min ((sInf (proj0 (C' j)) + t) / 2)
            ((sInf (proj0 (C' j)) + sSup (proj0 (C' j))) / 2)
          have hmid : mid ∈ proj0 (interior (C' j)) := by
            rw [h1j, ← hinfj, ← hsupj]
            refine ⟨lt_min (by linarith) (by linarith),
              lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
          obtain ⟨xj, hxj, hxj0⟩ := hmid
          have hxj0' : xj 0 = mid := hxj0
          refine ⟨xj, hxj, ?_⟩
          rw [hxj0']
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        obtain ⟨xj, hxj, hxj_lt⟩ := hex_xj
        obtain ⟨xi, hxi⟩ := hC'i i hiI
        have hxi_lt : xi 0 < t := by
          obtain ⟨_, _, hsupi, _⟩ := proj0_compact_convex_eq_Icc (hC'c i hiI) (hC'v i hiI) (hC'i i hiI)
          obtain ⟨h1i, _⟩ := isNice_real_eq_Ioo (isNice_proj0 (⟨hC'i i hiI, isOpen_interior,
            (hC'c i hiI).isBounded.subset interior_subset, (hC'v i hiI).interior⟩ : IsNice (interior (C' i))))
          have hxi_p : xi 0 ∈ proj0 (interior (C' i)) := ⟨xi, hxi, rfl⟩
          rw [h1i, ← hsupi, hti] at hxi_p; exact hxi_p.2
        set v : Fin (m + 1) → ℝ := xj - Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y
        have hv_neg : v 0 < 0 := by simp [v, hxj_lt]
        have hy_int' : y ∈ interior (slice (C' i) t) := by rwa [topSlice, hti] at hy_int
        obtain ⟨δ₀, hδ₀, hcone⟩ := mem_interior_of_mem_interior_slice_below (hC'v i hiI) hxi hy_int' hxi_lt hv_neg
        set δ : ℝ := min (δ₀ / 2) (1 / 2)
        have hδ0 : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
        have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
        have hm_i : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y + δ • v ∈ interior (C' i) :=
          hcone δ ⟨hδ0, hδ_lt⟩
        have hm_j : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y + δ • v ∈ interior (C' j) := by
          have heq : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y + δ • v =
              (1 - δ) • Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y + δ • xj := by dsimp only [v]; module
          rw [heq]
          exact (hC'v j hjI).openSegment_closure_interior_subset_interior (subset_closure hy_Cj) hxj
            ⟨1 - δ, δ, by linarith, hδ0, by ring, rfl⟩
        exact Set.disjoint_left.mp (hC'disj i hiI j hjI hj_ne_i.symm) hm_i hm_j
      exact ⟨j, Finset.mem_filter.mpr ⟨hjI, hinf_eq⟩, by rw [botSlice, hinf_eq]; exact hy_Cj⟩
    have hdiff_sub : (⋃ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), topSlice (C' i)) ⊆
        (⋃ j ∈ I.filter (fun j => sInf (proj0 (C' j)) = t), botSlice (C' j)) ∪
        ((⋃ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), frontier (topSlice (C' i))) ∪
          frontier (slice (interior K') t)) := by
      intro y hy
      rw [Set.mem_iUnion₂] at hy
      obtain ⟨i, hi, hyi⟩ := hy
      by_cases hy_int : y ∈ interior (topSlice (C' i))
      · by_cases hy_K : y ∈ slice (interior K') t
        · left
          obtain ⟨j, hj, hyj⟩ := hpt_match i hi y hy_int hy_K
          exact Set.mem_iUnion₂.mpr ⟨j, hj, hyj⟩
        · right; right
          have hy_clK : y ∈ closure (slice (interior K') t) := by
            rw [← closure_slice_eq hK'nice ht_proj, hK'cl]
            have hiI := (Finset.mem_filter.mp hi).1
            have hti := (Finset.mem_filter.mp hi).2
            rw [hC'cov]; exact Set.mem_iUnion₂.mpr ⟨i, hiI, by rwa [topSlice, hti] at hyi⟩
          exact ⟨hy_clK, by rwa [(isNice_slice hK'nice ht_proj).2.1.interior_eq]⟩
      · right; left
        exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨subset_closure hyi, hy_int⟩⟩
    have herr0 : volume ((⋃ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), frontier (topSlice (C' i))) ∪
        frontier (slice (interior K') t)) = 0 := by
      refine le_antisymm ?_ bot_le
      calc volume _
          ≤ volume (⋃ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), frontier (topSlice (C' i))) +
              volume (frontier (slice (interior K') t)) := measure_union_le _ _
        _ ≤ (∑ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), volume (frontier (topSlice (C' i)))) +
              volume (frontier (slice (interior K') t)) :=
            add_le_add (measure_biUnion_finset_le _ _) le_rfl
        _ = 0 := by
            rw [Finset.sum_eq_zero fun i hi => by
              dsimp only [topSlice]
              exact (hslice_props (hC'c i (Finset.mem_filter.mp hi).1) (hC'v i (Finset.mem_filter.mp hi).1) _).2.2.2,
              (isNice_slice hK'nice ht_proj).2.2.2.addHaar_frontier volume, add_zero]
    calc volume (⋃ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), topSlice (C' i))
        ≤ volume ((⋃ j ∈ I.filter (fun j => sInf (proj0 (C' j)) = t), botSlice (C' j)) ∪ _) :=
          measure_mono hdiff_sub
      _ ≤ volume (⋃ j ∈ I.filter (fun j => sInf (proj0 (C' j)) = t), botSlice (C' j)) +
            volume ((⋃ i ∈ I.filter (fun i => sSup (proj0 (C' i)) = t), frontier (topSlice (C' i))) ∪
              frontier (slice (interior K') t)) := measure_union_le _ _
      _ = volume (⋃ j ∈ I.filter (fun j => sInf (proj0 (C' j)) = t), botSlice (C' j)) := by rw [herr0, add_zero]
  have hinterior_eq : ∀ t ∈ Ioo (sInf (proj0 K)) (sSup (proj0 K)),
      ∑ i ∈ I.filter (fun i => sSup (proj0 (C i)) = t), volume (topSlice (C i)) =
        ∑ j ∈ I.filter (fun j => sInf (proj0 (C j)) = t), volume (botSlice (C j)) := by
    intro t ht
    have hL : volume (⋃ i ∈ I.filter (fun i => sSup (proj0 (C i)) = t), topSlice (C i)) =
        ∑ i ∈ I.filter (fun i => sSup (proj0 (C i)) = t), volume (topSlice (C i)) :=
      hsum_union _ _ (fun i hi => (hslice_props (hC_comp i (Finset.mem_filter.mp hi).1)
        (hC_conv i (Finset.mem_filter.mp hi).1) _).1.measurableSet)
        (fun i hi j hj hne => htop_disj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
          ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
    have hR : volume (⋃ j ∈ I.filter (fun j => sInf (proj0 (C j)) = t), botSlice (C j)) =
        ∑ j ∈ I.filter (fun j => sInf (proj0 (C j)) = t), volume (botSlice (C j)) :=
      hsum_union _ _ (fun j hj => (hslice_props (hC_comp j (Finset.mem_filter.mp hj).1)
        (hC_conv j (Finset.mem_filter.mp hj).1) _).1.measurableSet)
        (fun i hi j hj hne => hbot_disj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
          ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
    rw [← hL, ← hR]
    refine le_antisymm (hinterior_one_way hK_comp hK_conv hK_int C hC_comp hC_conv hC_int hC_cov hC_disj t ht) ?_
    have hflip_proj : ∀ A : Set (Fin (m + 1) → ℝ), proj0 (flip0 '' A) = -(proj0 A) := fun A => by
      ext r; simp only [proj0, Set.mem_image, Set.mem_neg]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [flip0]⟩
      · rintro ⟨x, hx, hx0⟩; exact ⟨flip0 x, ⟨x, hx, rfl⟩, by simp [flip0, hx0]⟩
    have hflip_sup : ∀ A : Set (Fin (m + 1) → ℝ), sSup (proj0 (flip0 '' A)) = -sInf (proj0 A) := fun A => by
      rw [hflip_proj, Real.sSup_neg]
    have hflip_inf : ∀ A : Set (Fin (m + 1) → ℝ), sInf (proj0 (flip0 '' A)) = -sSup (proj0 A) := fun A => by
      rw [hflip_proj, Real.sInf_neg]
    have hflip_top : ∀ A : Set (Fin (m + 1) → ℝ), topSlice (flip0 '' A) = botSlice A := fun A => by
      ext z; simp only [topSlice, botSlice, slice, Set.mem_ofPred_eq, hflip_sup, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hxEq⟩
        have : x = Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 A)) z := by
          have h1 := congr_arg flip0 hxEq
          rw [hflip_invol] at h1
          rw [h1]; ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
        rwa [← this]
      · intro hz; refine ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 A)) z, hz, ?_⟩
        ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
    have hflip_bot : ∀ A : Set (Fin (m + 1) → ℝ), botSlice (flip0 '' A) = topSlice A := fun A => by
      ext z; simp only [topSlice, botSlice, slice, Set.mem_ofPred_eq, hflip_inf, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hxEq⟩
        have : x = Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sSup (proj0 A)) z := by
          have h1 := congr_arg flip0 hxEq
          rw [hflip_invol] at h1
          rw [h1]; ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
        rwa [← this]
      · intro hz; refine ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sSup (proj0 A)) z, hz, ?_⟩
        ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
    have hrev := hinterior_one_way (hK_comp.image flip0.continuous) (hK_conv.linear_image flip0.toLinearMap)
      (by rw [hflip_int]; exact hK_int.image _)
      (fun i => flip0 '' C i)
      (fun i hi => (hC_comp i hi).image flip0.continuous)
      (fun i hi => (hC_conv i hi).linear_image flip0.toLinearMap)
      (fun i hi => by rw [hflip_int]; exact (hC_int i hi).image _)
      (by rw [hC_cov, Set.image_iUnion₂])
      (fun i hi j hj hne => by
        rw [hflip_int, hflip_int]
        exact Set.disjoint_image_of_injective flip0.injective (hC_disj i hi j hj hne))
      (-t) ⟨by rw [hflip_inf]; linarith [ht.2], by rw [hflip_sup]; linarith [ht.1]⟩
    simpa only [hflip_sup, hflip_inf, neg_inj, hflip_top, hflip_bot] using hrev
  -- Step C: Exact boundary decompositions at `sSup (proj0 K)` and `sInf (proj0 K)`.
  have htopK_eq : topSlice K = ⋃ i ∈ I.filter (fun i => sSup (proj0 (C i)) = sSup (proj0 K)), topSlice (C i) := by
    ext y
    simp only [topSlice, slice, Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_filter]
    constructor
    · intro hy
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp ((Set.ext_iff.mp hC_cov _).mp hy)
      have hge : sSup (proj0 K) ≤ sSup (proj0 (C i)) :=
        le_csSup ((hC_comp i hi).image (continuous_apply 0)).isBounded.bddAbove
          ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sSup (proj0 K)) y, hyi, by simp⟩
      have heq : sSup (proj0 (C i)) = sSup (proj0 K) := le_antisymm (hC_proj i hi).2.2.1 hge
      exact ⟨i, ⟨hi, heq⟩, by rw [heq]; exact hyi⟩
    · rintro ⟨i, ⟨hi, heq⟩, hyi⟩
      have hyi' : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sSup (proj0 K)) y ∈ C i := by rwa [heq] at hyi
      exact (Set.ext_iff.mp hC_cov _).mpr (Set.mem_iUnion₂.mpr ⟨i, hi, hyi'⟩)
  have hbotK_eq : botSlice K = ⋃ j ∈ I.filter (fun j => sInf (proj0 (C j)) = sInf (proj0 K)), botSlice (C j) := by
    ext y
    simp only [botSlice, slice, Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_filter]
    constructor
    · intro hy
      obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp ((Set.ext_iff.mp hC_cov _).mp hy)
      have hle : sInf (proj0 (C j)) ≤ sInf (proj0 K) :=
        csInf_le ((hC_comp j hj).image (continuous_apply 0)).isBounded.bddBelow
          ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 K)) y, hyj, by simp⟩
      have heq : sInf (proj0 (C j)) = sInf (proj0 K) := le_antisymm hle (hC_proj j hj).2.1
      exact ⟨j, ⟨hj, heq⟩, by rw [heq]; exact hyj⟩
    · rintro ⟨j, ⟨hj, heq⟩, hyj⟩
      have hyj' : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 K)) y ∈ C j := by rwa [heq] at hyj
      exact (Set.ext_iff.mp hC_cov _).mpr (Set.mem_iUnion₂.mpr ⟨j, hj, hyj'⟩)
  have hvol_topK : volume (topSlice K) =
      ∑ i ∈ I.filter (fun i => sSup (proj0 (C i)) = sSup (proj0 K)), volume (topSlice (C i)) := by
    rw [htopK_eq]
    exact hsum_union _ _ (fun i hi => (hslice_props (hC_comp i (Finset.mem_filter.mp hi).1)
      (hC_conv i (Finset.mem_filter.mp hi).1) _).1.measurableSet)
      (fun i hi j hj hne => htop_disj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have hvol_botK : volume (botSlice K) =
      ∑ j ∈ I.filter (fun j => sInf (proj0 (C j)) = sInf (proj0 K)), volume (botSlice (C j)) := by
    rw [hbotK_eq]
    exact hsum_union _ _ (fun j hj => (hslice_props (hC_comp j (Finset.mem_filter.mp hj).1)
      (hC_conv j (Finset.mem_filter.mp hj).1) _).1.measurableSet)
      (fun i hi j hj hne => hbot_disj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  -- Step D: Partition the total sums into boundary height + interior heights, and cancel!
  let T_int : Finset ℝ :=
    ((I.image fun i => sSup (proj0 (C i))) ∪ (I.image fun i => sInf (proj0 (C i)))).filter
      (fun t => sInf (proj0 K) < t ∧ t < sSup (proj0 K))
  have htop_part : (∑ i ∈ I, volume (topSlice (C i))) =
      volume (topSlice K) + ∑ t ∈ T_int, ∑ i ∈ I.filter (fun i => sSup (proj0 (C i)) = t), volume (topSlice (C i)) := by
    rw [hvol_topK, ← Finset.sum_filter_add_sum_filter_not I (fun i => sSup (proj0 (C i)) = sSup (proj0 K))]
    congr 1
    rw [← Finset.sum_biUnion (fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
      hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, T_int, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hiI, hne⟩
      have hpr := hC_proj i hiI
      have hlt_sup : sSup (proj0 (C i)) < sSup (proj0 K) := lt_of_le_of_ne hpr.2.2.1 hne
      have hgt_inf : sInf (proj0 K) < sSup (proj0 (C i)) := lt_of_le_of_lt hpr.2.1 hpr.1
      exact ⟨sSup (proj0 (C i)), ⟨Or.inl ⟨i, hiI, rfl⟩, hgt_inf, hlt_sup⟩, hiI, rfl⟩
    · rintro ⟨t, ⟨_, _, hlt⟩, hiI, hteq⟩
      exact ⟨hiI, by linarith⟩
  have hbot_part : (∑ i ∈ I, volume (botSlice (C i))) =
      volume (botSlice K) + ∑ t ∈ T_int, ∑ j ∈ I.filter (fun j => sInf (proj0 (C j)) = t), volume (botSlice (C j)) := by
    rw [hvol_botK, ← Finset.sum_filter_add_sum_filter_not I (fun i => sInf (proj0 (C i)) = sInf (proj0 K))]
    congr 1
    rw [← Finset.sum_biUnion (fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun i hi₁ hi₂ =>
      hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, T_int, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hiI, hne⟩
      have hpr := hC_proj i hiI
      have hgt_inf : sInf (proj0 K) < sInf (proj0 (C i)) := lt_of_le_of_ne hpr.2.1 (Ne.symm hne)
      have hlt_sup : sInf (proj0 (C i)) < sSup (proj0 K) := lt_of_lt_of_le hpr.1 hpr.2.2.1
      exact ⟨sInf (proj0 (C i)), ⟨Or.inr ⟨i, hiI, rfl⟩, hgt_inf, hlt_sup⟩, hiI, rfl⟩
    · rintro ⟨t, ⟨_, hgt, _⟩, hiI, hteq⟩
      exact ⟨hiI, by linarith⟩
  have htot_eq : (∑ i ∈ I, volume (topSlice (C i))) = ∑ i ∈ I, volume (botSlice (C i)) :=
    Finset.sum_congr rfl hpiece_eq
  have hint_sum_eq : (∑ t ∈ T_int, ∑ i ∈ I.filter (fun i => sSup (proj0 (C i)) = t), volume (topSlice (C i))) =
      ∑ t ∈ T_int, ∑ j ∈ I.filter (fun j => sInf (proj0 (C j)) = t), volume (botSlice (C j)) :=
    Finset.sum_congr rfl fun t ht => hinterior_eq t (Finset.mem_filter.mp ht).2
  have hfin_int : (∑ t ∈ T_int, ∑ i ∈ I.filter (fun i => sSup (proj0 (C i)) = t), volume (topSlice (C i))) ≠ ⊤ := by
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun t _ => ENNReal.sum_lt_top.mpr fun i hi => ?_)
    exact (hslice_props (hC_comp i (Finset.mem_filter.mp hi).1) (hC_conv i (Finset.mem_filter.mp hi).1) _).2.2.1
  rw [htop_part, hbot_part, ← hint_sum_eq] at htot_eq
  exact (ENNReal.add_left_inj hfin_int).mp htot_eq

/-- Construct a measure-preserving coordinate frame `Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ)`
whose coordinate `0` is `x ↦ ⟪ν, x⟫` for any unit vector `ν`. -/
lemma exists_frame_with_dir {m : ℕ} {ν : EuclideanSpace ℝ (Fin (m + 1))} (hν : ‖ν‖ = 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ),
      MeasurePreserving Φ volume volume ∧
      (∀ x, Φ x 0 = ⟪ν, x⟫) ∧
      (∀ x y, ∑ i : Fin (m + 1), Φ x i * Φ y i = ⟪x, y⟫) := by
  have horth : Orthonormal ℝ
      (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict (fun _ : Fin (m + 1) => ν)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj; subst hi; subst hj
    simp [hν]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b 0 = ν := hb 0 (Set.mem_singleton _)
  let toPiC : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toContinuousLinearEquiv
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    b.repr.toContinuousLinearEquiv.trans toPiC
  have hmp : MeasurePreserving Φ volume volume := by
    have hmp_pi : MeasurePreserving toPiC volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
    change MeasurePreserving (⇑toPiC ∘ ⇑b.repr) volume volume
    exact hmp_pi.comp b.repr.measurePreserving
  refine ⟨Φ, hmp, fun x => ?_, fun x y => ?_⟩
  · change (b.repr x) 0 = ⟪ν, x⟫
    rw [b.repr_apply_apply, hb0]
  · have h1 : ⟪b.repr x, b.repr y⟫ = ⟪x, y⟫ := b.repr.inner_map_map x y
    rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (b.repr x) i * (b.repr y) i = (b.repr y) i * (b.repr x) i
    ring

/-- Derivative of `(t / c) ^ n` for natural `n` (via product rule, zero extra imports). -/
lemma hasDerivAt_div_pow {c : ℝ} (hc : c ≠ 0) :
    ∀ (n : ℕ) (s : ℝ),
      HasDerivAt (fun t : ℝ => (t / c) ^ n) ((n : ℝ) * (s / c) ^ (n - 1) * (1 / c)) s
  | 0, s => by simpa using hasDerivAt_const s (1 : ℝ)
  | 1, s => by simpa using (hasDerivAt_id s).div_const c
  | n + 2, s => by
      have h1 := hasDerivAt_div_pow hc (n + 1) s
      have h2 : HasDerivAt (fun t : ℝ => t / c) (1 / c) s := by simpa using (hasDerivAt_id s).div_const c
      have hmul : HasDerivAt (fun t : ℝ => (t / c) ^ (n + 1) * (t / c))
          (((n + 1 : ℕ) : ℝ) * (s / c) ^ (n + 1 - 1) * (1 / c) * (s / c) +
            (s / c) ^ (n + 1) * (1 / c)) s := h1.mul h2
      have hfun : (fun t : ℝ => (t / c) ^ (n + 1) * (t / c)) = fun t => (t / c) ^ (n + 2) := by
        ext t; exact (pow_succ (t / c) (n + 1)).symm
      rw [hfun] at hmul
      convert hmul using 1
      have hsub1 : n + 2 - 1 = n + 1 := rfl
      have hsub2 : n + 1 - 1 = n := rfl
      rw [hsub1, hsub2, pow_succ]
      push_cast
      ring

/-- Elementary quadratic remainder bound `(1 + x)^n ≤ 1 + n*x + n^2*(1 + M)^n * x^2` for `0 ≤ x ≤ M`. -/
lemma pow_one_add_le_quad {M : ℝ} (hM : 0 ≤ M) :
    ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ M →
      (1 + x) ^ n ≤ 1 + (n : ℝ) * x + (n : ℝ) ^ 2 * (1 + M) ^ n * x ^ 2
  | 0, x, _, _ => by simp
  | n + 1, x, hx0, hxM => by
      have ih := pow_one_add_le_quad hM n hx0 hxM
      have h1x : 1 + x ≤ 1 + M := by linarith
      have hpow_ge1 : (1 : ℝ) ≤ (1 + M) ^ n := one_le_pow₀ (by linarith)
      have hid : (1 + x) ^ (n + 1) = (1 + x) * (1 + x) ^ n := by rw [pow_succ, mul_comm]
      rw [hid, Nat.cast_add, Nat.cast_one, pow_succ (1 + M) n]
      have h1 : (1 + x) * (1 + x) ^ n ≤ (1 + x) * (1 + (n : ℝ) * x + (n : ℝ) ^ 2 * (1 + M) ^ n * x ^ 2) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 : (1 + x) * ((n : ℝ) ^ 2 * (1 + M) ^ n * x ^ 2) ≤ (n : ℝ) ^ 2 * ((1 + M) ^ n * (1 + M)) * x ^ 2 := by
        have h3 : (1 + x) * (1 + M) ^ n ≤ (1 + M) ^ n * (1 + M) := by nlinarith
        have h4 : ((1 + x) * (1 + M) ^ n) * ((n : ℝ) ^ 2 * x ^ 2) ≤
            ((1 + M) ^ n * (1 + M)) * ((n : ℝ) ^ 2 * x ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        linarith
      have h3 : (n : ℝ) * x ^ 2 ≤ (2 * (n : ℝ) + 1) * ((1 + M) ^ n * (1 + M)) * x ^ 2 := by
        have hge : (1 : ℝ) ≤ (1 + M) ^ n * (1 + M) := by nlinarith
        have hle_n : (n : ℝ) ≤ (2 * (n : ℝ) + 1) * ((1 + M) ^ n * (1 + M)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact mul_le_mul_of_nonneg_right hle_n (sq_nonneg x)
      have hsq : ((n : ℝ) + 1) ^ 2 = (n : ℝ) ^ 2 + (2 * (n : ℝ) + 1) := by ring
      rw [hsq]
      linarith

/-- Radial pyramid associated with a facet normal `a` of `conv S`. -/
def radialPyr {m : ℕ} (S : Finset (EuclideanSpace ℝ (Fin (m + 1))))
    (a : EuclideanSpace ℝ (Fin (m + 1))) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  { x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) |
    ∀ a' ∈ facetNormals S, ⟪a', x⟫ ≤ ⟪a, x⟫ }

/-- Decomposition of a full-dimensional polytope `K = conv S` (`0 ∈ int K`) into radial pyramids
with pairwise measure-zero overlap. -/
lemma radial_pyramid_decomp {m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin (m + 1)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))))) :
    (facetNormals S).Nonempty ∧
    (∀ a ∈ facetNormals S, IsClosed (radialPyr S a)) ∧
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) = ⋃ a ∈ facetNormals S, radialPyr S a ∧
    volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))) =
      ∑ a ∈ facetNormals S, volume (radialPyr S a) := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))
  set H : Finset (EuclideanSpace ℝ (Fin (m + 1))) := facetNormals S
  have hK_comp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hH_ne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
    let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (max R 0 + 1)
    have he0_K : e0 ∈ K := by
      rw [mem_convexHull_iff_facetNormals h0]
      intro u hu
      have hu' : u ∈ H := hu
      rw [hemp] at hu'
      exact (Finset.notMem_empty _ hu').elim
    have hle : ‖e0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR he0_K
    have hnorm : ‖e0‖ = max R 0 + 1 := by
      simp [e0, PiLp.norm_single, abs_of_pos (by positivity : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]
  have hPyr_closed : ∀ a ∈ H, IsClosed (radialPyr S a) := fun a _ => by
    have hEq : radialPyr S a = K ∩ ⋂ a' ∈ H, { x | ⟪a', x⟫ ≤ ⟪a, x⟫ } := by
      ext x; simp [radialPyr, K, H]
    rw [hEq]
    exact hK_closed.inter (isClosed_iInter fun a' => isClosed_iInter fun _ =>
      isClosed_le (innerSL ℝ a').continuous (innerSL ℝ a).continuous)
  have hPyr_cov : K = ⋃ a ∈ H, radialPyr S a := by
    ext x; constructor
    · intro hxK
      obtain ⟨a, haH, hamax⟩ := Finset.exists_max_image H (fun a => ⟪a, x⟫) hH_ne
      exact Set.mem_iUnion₂.mpr ⟨a, haH, hxK, hamax⟩
    · intro hx; obtain ⟨a, _, hxK, _⟩ := Set.mem_iUnion₂.mp hx; exact hxK
  have hPyr_disj : ∀ a₁ ∈ H, ∀ a₂ ∈ H, a₁ ≠ a₂ → volume (radialPyr S a₁ ∩ radialPyr S a₂) = 0 := by
    intro a₁ ha₁ a₂ ha₂ hne
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := (Submodule.span ℝ ({a₁ - a₂} : Set _))ᗮ
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hmem : a₁ - a₂ ∈ W := by rw [htop]; trivial
      have h0' : ⟪a₁ - a₂, a₁ - a₂⟫ = 0 := hmem (a₁ - a₂) (Submodule.subset_span (Set.mem_singleton _))
      exact hne (sub_eq_zero.mp (inner_self_eq_zero.mp h0'))
    have hsub : radialPyr S a₁ ∩ radialPyr S a₂ ⊆ (W : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
      rintro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      have heq : ⟪a₁, x⟫ = ⟪a₂, x⟫ := le_antisymm (h2 a₁ ha₁) (h1 a₂ ha₂)
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨r, rfl⟩ := hy
      rw [real_inner_smul_left, inner_sub_left, heq, sub_self, mul_zero]
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    exact le_of_eq (Measure.addHaar_submodule volume W hW_ne_top)
  have hvol_sum : volume K = ∑ a ∈ H, volume (radialPyr S a) := by
    rw [hPyr_cov]
    have haux : ∀ J : Finset (EuclideanSpace ℝ (Fin (m + 1))), J ⊆ H →
        volume (⋃ a ∈ J, radialPyr S a) = ∑ a ∈ J, volume (radialPyr S a) := by
      intro J hJH
      induction J using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have hsH : s ⊆ H := fun b hb => hJH (Finset.mem_insert_of_mem hb)
          have haH : a ∈ H := hJH (Finset.mem_insert_self a s)
          have hinter0 : volume (radialPyr S a ∩ ⋃ b ∈ s, radialPyr S b) = 0 := by
            rw [Set.inter_iUnion₂]
            refine le_antisymm ?_ bot_le
            calc volume (⋃ b ∈ s, radialPyr S a ∩ radialPyr S b)
                ≤ ∑ b ∈ s, volume (radialPyr S a ∩ radialPyr S b) := measure_biUnion_finset_le s _
              _ = 0 := Finset.sum_eq_zero fun b hb =>
                  hPyr_disj a haH b (hsH hb) (fun h => ha (h ▸ hb))
          have hdisj : AEDisjoint volume (radialPyr S a) (⋃ b ∈ s, radialPyr S b) := hinter0
          rw [measure_union₀ (Finset.measurableSet_biUnion s fun b hb =>
            (hPyr_closed b (hsH hb)).measurableSet).nullMeasurableSet hdisj, ih hsH]
    exact haux H (Finset.Subset.refl H)
  exact ⟨hH_ne, hPyr_closed, hPyr_cov, hvol_sum⟩

/-- Volume formula for a radial pyramid: `vol(Pyr b) = (‖b‖⁻¹ / (m + 1)) * vol(topSlice (Ψ '' K))`. -/
lemma radial_pyramid_volume {m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin (m + 1)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    {b : EuclideanSpace ℝ (Fin (m + 1))} (hbH : b ∈ facetNormals S)
    (Ψ : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (hΨ_mp : MeasurePreserving Ψ volume volume) (hΨ_0 : ∀ x, Ψ x 0 = ⟪‖b‖⁻¹ • b, x⟫) :
    (volume (radialPyr S b)).toReal =
      (‖b‖⁻¹ / ((m + 1 : ℕ) : ℝ)) *
        (volume (topSlice (Ψ '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))))).toReal := by
  set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hK_comp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hPyr_cl : IsClosed (radialPyr S b) := (radial_pyramid_decomp h0).2.1 b hbH
  have hPyr_comp : IsCompact (radialPyr S b) :=
    IsCompact.of_isClosed_subset hK_comp hPyr_cl fun _ hx => hx.1
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (facetNormal_ne_zero (Nat.succ_pos m) hbH)
  set hb_inv : ℝ := ‖b‖⁻¹
  have hhb_inv_pos : 0 < hb_inv := inv_pos.mpr hb_pos
  have hsup_b : sSup (proj0 (Ψ '' K)) = hb_inv := by
    have hne : (proj0 (Ψ '' K)).Nonempty :=
      ⟨0, Ψ 0, ⟨0, interior_subset h0, rfl⟩, by simp [map_zero]⟩
    have hle : ∀ r ∈ proj0 (Ψ '' K), r ≤ hb_inv := by
      rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
      change Ψ x 0 ≤ hb_inv
      rw [hΨ_0, real_inner_smul_left]
      have h1 : ⟪b, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 x).mp hxK b hbH
      nlinarith
    obtain ⟨x₀, hx₀K, hx₀b, _⟩ := relintFacet_nonempty (Nat.succ_pos m) hbH
    exact le_antisymm (csSup_le hne hle)
      (le_csSup ⟨hb_inv, hle⟩ ⟨Ψ x₀, ⟨x₀, hx₀K, rfl⟩, by change Ψ x₀ 0 = hb_inv; rw [hΨ_0, real_inner_smul_left, hx₀b, mul_one]⟩)
  have hvol_eq : volume (radialPyr S b) = volume (Ψ '' radialPyr S b) := by
    have hpre : Ψ ⁻¹' (Ψ '' radialPyr S b) = radialPyr S b := Set.preimage_image_eq _ Ψ.injective
    simpa [hpre] using (hΨ_mp.measure_preimage_emb Ψ.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Ψ '' radialPyr S b))
  have hPyr_meas : MeasurableSet (Ψ '' radialPyr S b) := (hPyr_comp.image Ψ.continuous).isClosed.measurableSet
  have hPyr_fin : volume (Ψ '' radialPyr S b) < ⊤ := by
    rw [← hvol_eq]
    exact (measure_mono (fun _ hx => hx.1)).trans_lt hK_comp.isBounded.measure_lt_top
  have hslice_eq : ∀ s ∈ Ioo (0 : ℝ) hb_inv,
      slice (Ψ '' radialPyr S b) s = (s / hb_inv) • topSlice (Ψ '' K) := by
    intro s hs
    ext y
    simp only [slice, topSlice, Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_image, hsup_b]
    have hs0 : 0 < s := hs.1
    have hrat_pos : 0 < s / hb_inv := div_pos hs0 hhb_inv_pos
    constructor
    · rintro ⟨x, ⟨hxK, hxmax⟩, hxΨ⟩
      refine ⟨(hb_inv / s) • y, ?_, by rw [smul_smul]; field_simp [hs0.ne', hhb_inv_pos.ne']; simp⟩
      refine ⟨(hb_inv / s) • x, ?_, ?_⟩
      · rw [mem_convexHull_iff_facetNormals h0]
        intro a' ha'
        rw [inner_smul_right]
        have hbx : ⟪b, x⟫ = s / hb_inv := by
          have h1 := congr_fun hxΨ 0
          rw [hΨ_0, real_inner_smul_left] at h1
          simp only [Fin.cons_zero] at h1
          have h2 : ⟪b, x⟫ = ‖b‖ * s := (inv_mul_eq_iff_eq_mul₀ hb_pos.ne').mp h1
          dsimp only [hb_inv]; rw [h2]; field_simp [hb_pos.ne']
        have h1 : ⟪a', x⟫ ≤ s / hb_inv := hbx ▸ hxmax a' ha'
        have h2 : (hb_inv / s) * (s / hb_inv) = 1 := by field_simp [hs0.ne', hhb_inv_pos.ne']
        nlinarith [div_pos hhb_inv_pos hs0]
      · rw [map_smul, hxΨ]
        ext k; refine Fin.cases ?_ (fun j => by simp) k
        simp only [Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
        field_simp [hs0.ne']
    · rintro ⟨z, ⟨x, hxK, hxΨ⟩, rfl⟩
      refine ⟨(s / hb_inv) • x, ⟨?_, ?_⟩, ?_⟩
      · have h1 : (s / hb_inv) • x = (1 - s / hb_inv) • (0 : EuclideanSpace ℝ (Fin (m + 1))) + (s / hb_inv) • x := by
          simp
        rw [h1]
        have hle1 : s / hb_inv ≤ 1 := (div_le_one hhb_inv_pos).mpr hs.2.le
        exact hK_conv (interior_subset h0) hxK (by linarith) hrat_pos.le (by ring)
      · intro a' ha'
        rw [inner_smul_right, inner_smul_right]
        have hbx : ⟪b, x⟫ = 1 := by
          have h1 := congr_fun hxΨ 0
          rw [hΨ_0, real_inner_smul_left] at h1
          simp only [Fin.cons_zero] at h1
          dsimp only [hb_inv] at h1
          exact ((inv_mul_eq_iff_eq_mul₀ hb_pos.ne').mp h1).trans (mul_inv_cancel₀ hb_pos.ne')
        have ha'x : ⟪a', x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 x).mp hxK a' ha'
        rw [hbx]; exact mul_le_mul_of_nonneg_left ha'x hrat_pos.le
      · rw [map_smul, hxΨ]
        ext k; refine Fin.cases ?_ (fun j => by simp) k
        simp only [Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
        field_simp [hhb_inv_pos.ne']
  have hslice_empty : ∀ s : ℝ, s ∉ Icc (0 : ℝ) hb_inv → slice (Ψ '' radialPyr S b) s = ∅ := by
    intro s hs
    ext y; simp only [slice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.mem_image]
    rintro ⟨x, ⟨hxK, hxmax⟩, hxΨ⟩
    have h1 : ⟪b, x⟫ = ‖b‖ * s := by
      have h0' := congr_fun hxΨ 0
      rw [hΨ_0, real_inner_smul_left] at h0'
      simp only [Fin.cons_zero] at h0'
      exact (inv_mul_eq_iff_eq_mul₀ hb_pos.ne').mp h0'
    have hle1 : s ≤ hb_inv := by
      have h2 : ⟪b, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 x).mp hxK b hbH
      rw [h1] at h2
      have h3 : s ≤ 1 / ‖b‖ := (le_div_iff₀ hb_pos).mpr (by linarith)
      simpa [hb_inv, one_div] using h3
    have hge0 : 0 ≤ s := by
      by_contra hlt; push Not at hlt
      have hbx_neg : ⟪b, x⟫ < 0 := by rw [h1]; nlinarith
      have hall_neg : ∀ a' ∈ facetNormals S, ⟪a', x⟫ < 0 := fun a' ha' => lt_of_le_of_lt (hxmax a' ha') hbx_neg
      have hscale : ∀ t : ℝ, 0 ≤ t → t • x ∈ K := fun t ht => by
        rw [mem_convexHull_iff_facetNormals h0]
        intro a' ha'; rw [inner_smul_right]; nlinarith [hall_neg a' ha']
      have hx_ne : x ≠ 0 := by intro h0x; rw [h0x, inner_zero_right] at hbx_neg; linarith
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
      have hmem := hscale ((max R 0 + 1) / ‖x‖) (div_nonneg (by positivity) (norm_nonneg _))
      have hnorm : ‖((max R 0 + 1) / ‖x‖) • x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx_ne)] at hnorm
      linarith [le_max_left R 0]
    exact hs ⟨hge0, hle1⟩
  have hmp_pi := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hint_pyr : Integrable ((Ψ '' radialPyr S b).indicator (1 : (Fin (m + 1) → ℝ) → ℝ)) volume :=
    (integrableOn_const hPyr_fin.ne).integrable_indicator hPyr_meas
  have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      (Ψ '' radialPyr S b).indicator (1 : (Fin (m + 1) → ℝ) → ℝ)
        (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) p.1 p.2)) (volume.prod volume) := by
    have h := (hmp_pi.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurableEmbedding).mpr hint_pyr
    rw [Measure.volume_eq_prod] at h
    exact h.congr (Eventually.of_forall fun p => by simp only [Function.comp_apply, piFinSuccAbove_zero_symm_eq])
  have hvol_fub : (volume (Ψ '' radialPyr S b)).toReal =
      ∫ s : ℝ, (volume (slice (Ψ '' radialPyr S b) s)).toReal := by
    have h1 : (volume (Ψ '' radialPyr S b)).toReal =
        ∫ x : Fin (m + 1) → ℝ, (Ψ '' radialPyr S b).indicator (1 : (Fin (m + 1) → ℝ) → ℝ) x := by
      rw [integral_indicator_one hPyr_meas, Measure.real_def]
    rw [h1, ← hmp_pi.integral_comp']
    have h2 : (∫ p : ℝ × (Fin m → ℝ), (Ψ '' radialPyr S b).indicator (1 : (Fin (m + 1) → ℝ) → ℝ)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p)) =
        ∫ s : ℝ, ∫ y : Fin m → ℝ, (Ψ '' radialPyr S b).indicator (1 : (Fin (m + 1) → ℝ) → ℝ)
          (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) s y) := by
      simp_rw [piFinSuccAbove_zero_symm_eq]
      rw [Measure.volume_eq_prod]
      exact MeasureTheory.integral_prod _ hint_prod
    rw [h2]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have hcons_cont : Continuous (fun y : Fin m → ℝ => Fin.cons (α := fun _ : Fin (m + 1) => ℝ) s y) :=
      continuous_fin_cons.comp (continuous_const.prodMk continuous_id)
    have hsm : MeasurableSet (slice (Ψ '' radialPyr S b) s) :=
      ((hPyr_comp.image Ψ.continuous).isClosed.preimage hcons_cont).measurableSet
    have hEq : (fun y : Fin m → ℝ => (Ψ '' radialPyr S b).indicator (1 : (Fin (m + 1) → ℝ) → ℝ)
        (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) s y)) =
        (slice (Ψ '' radialPyr S b) s).indicator (1 : (Fin m → ℝ) → ℝ) := by
      ext y
      by_cases hy : y ∈ slice (Ψ '' radialPyr S b) s
      · have hy' : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) s y ∈ Ψ '' radialPyr S b := hy
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      · have hy' : Fin.cons (α := fun _ : Fin (m + 1) => ℝ) s y ∉ Ψ '' radialPyr S b := hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    dsimp only
    rw [hEq, integral_indicator_one hsm, Measure.real_def]
  rw [hvol_eq, hvol_fub]
  have hsupp : ∀ s : ℝ, s ∉ Icc (0 : ℝ) hb_inv → (volume (slice (Ψ '' radialPyr S b) s)).toReal = 0 := fun s hs => by
    rw [hslice_empty s hs]; simp
  have h_eq_Ioo : (∫ s : ℝ, (volume (slice (Ψ '' radialPyr S b) s)).toReal) =
      ∫ s in Ioo (0 : ℝ) hb_inv, (volume (slice (Ψ '' radialPyr S b) s)).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h_eq_Ioo]
  have hcongr_Ioo : (∫ s in Ioo (0 : ℝ) hb_inv, (volume (slice (Ψ '' radialPyr S b) s)).toReal) =
      ∫ s in Ioo (0 : ℝ) hb_inv, (s / hb_inv) ^ m * (volume (topSlice (Ψ '' K))).toReal := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [hslice_eq s hs, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Module.finrank_fin_fun,
      abs_of_pos (pow_pos (div_pos hs.1 hhb_inv_pos) m)]
  rw [hcongr_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hhb_inv_pos.le, intervalIntegral.integral_mul_const]
  congr 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := hb_inv)
    (f := fun s : ℝ => (s / hb_inv) ^ (m + 1) * hb_inv / ((m + 1 : ℕ) : ℝ))
    (f' := fun s : ℝ => (s / hb_inv) ^ m)
    (fun s _ => by
      have hd2 := hasDerivAt_div_pow hhb_inv_pos.ne' (m + 1) s
      have hd3 := (hd2.mul_const hb_inv).div_const ((m + 1 : ℕ) : ℝ)
      have hsimp : (((m + 1 : ℕ) : ℝ) * (s / hb_inv) ^ (m + 1 - 1) * (1 / hb_inv)) * hb_inv / ((m + 1 : ℕ) : ℝ) =
          (s / hb_inv) ^ m := by
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        simp only [Nat.add_sub_cancel]; field_simp [hm1, hhb_inv_pos.ne']
      rwa [hsimp] at hd3)
    (((continuous_id.div_const hb_inv).pow m).intervalIntegrable 0 hb_inv)
  rw [hftc, zero_div, zero_pow (Nat.succ_ne_zero m), div_self hhb_inv_pos.ne', one_pow,
    one_mul, zero_mul, zero_div, sub_zero]

/-- Existence of the opposite facet normal `a' ∈ facetNormals S` with matching weighted pyramid volume. -/
lemma opposite_facet_normal_exists {m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin (m + 1)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hopp : ∀ (ν : EuclideanSpace ℝ (Fin (m + 1))), ‖ν‖ = 1 →
      ∀ (Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ)),
      MeasurePreserving Φ volume volume → (∀ x, Φ x 0 = ⟪ν, x⟫) →
      volume (topSlice (Φ '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))))) =
        volume (botSlice (Φ '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))))))
    {a : EuclideanSpace ℝ (Fin (m + 1))} (haH : a ∈ facetNormals S) :
    ∃ a' ∈ facetNormals S,
      (‖a'‖⁻¹ • a' = -(‖a‖⁻¹ • a)) ∧
      (∀ y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))), ⟪-a, y⟫ ≤ ‖a‖ * ‖a'‖⁻¹) ∧
      (volume (radialPyr S a)).toReal * (‖a‖ * ‖a'‖⁻¹) = (volume (radialPyr S a')).toReal := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))
  set U : Set (EuclideanSpace ℝ (Fin (m + 1))) := interior K
  set H : Finset (EuclideanSpace ℝ (Fin (m + 1))) := facetNormals S
  have hK_comp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hU_nice : IsNice U := ⟨⟨0, h0⟩, isOpen_interior, hK_comp.isBounded.subset interior_subset, hK_conv.interior⟩
  have hH_nonempty : H.Nonempty := (radial_pyramid_decomp h0).1
  have ha_ne : a ≠ 0 := facetNormal_ne_zero (Nat.succ_pos m) haH
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  set ν : EuclideanSpace ℝ (Fin (m + 1)) := ‖a‖⁻¹ • a
  have hν : ‖ν‖ = 1 := by
    dsimp only [ν]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha_pos.ne']
  obtain ⟨Φ, hΦ_mp, hΦ_0, hΦ_inn⟩ := exists_frame_with_dir hν
  have hha_sup : sSup (proj0 (Φ '' K)) = ‖a‖⁻¹ := by
    have hne : (proj0 (Φ '' K)).Nonempty :=
      ⟨0, Φ 0, ⟨0, interior_subset h0, rfl⟩, by simp [map_zero]⟩
    have hle : ∀ r ∈ proj0 (Φ '' K), r ≤ ‖a‖⁻¹ := by
      rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
      change Φ x 0 ≤ ‖a‖⁻¹
      rw [hΦ_0]; dsimp only [ν]; rw [real_inner_smul_left]
      have h1 : ⟪a, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 x).mp hxK a haH
      nlinarith [inv_pos.mpr ha_pos]
    obtain ⟨x₀, hx₀K, hx₀a, _⟩ := relintFacet_nonempty (Nat.succ_pos m) haH
    exact le_antisymm (csSup_le hne hle)
      (le_csSup ⟨‖a‖⁻¹, hle⟩ ⟨Φ x₀, ⟨x₀, hx₀K, rfl⟩, by change Φ x₀ 0 = ‖a‖⁻¹; rw [hΦ_0]; dsimp only [ν]; rw [real_inner_smul_left, hx₀a, mul_one]⟩)
  have htop_pos : 0 < volume (topSlice (Φ '' K)) := by
    obtain ⟨x₀, hx₀K, hx₀a, hx₀lt⟩ := relintFacet_nonempty (Nat.succ_pos m) haH
    let Hother : Finset (EuclideanSpace ℝ (Fin (m + 1))) := H.erase a
    have hgap : ∃ δ > 0, ∀ u' ∈ Hother, ⟪u', x₀⟫ ≤ 1 - δ := by
      by_cases hemp : Hother.Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image Hother (fun u' => 1 - ⟪u', x₀⟫) hemp
        refine ⟨1 - ⟪u₀, x₀⟫, by linarith [hx₀lt u₀ (Finset.mem_erase.mp hu₀).2 (Finset.mem_erase.mp hu₀).1],
          fun u' hu' => by linarith [hmin u' hu']⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ⟨1, one_pos, fun u' hu' => by rw [hemp] at hu'; exact (Finset.notMem_empty _ hu').elim⟩
    obtain ⟨δ, hδ, hgap⟩ := hgap
    set M_norm : ℝ := H.sup' hH_nonempty (fun u' => ‖u'‖) + 1
    have hM_pos : 0 < M_norm := by
      have : 0 ≤ H.sup' hH_nonempty (fun u' => ‖u'‖) :=
        le_trans (norm_nonneg _) (Finset.le_sup' (fun u' => ‖u'‖) haH)
      linarith
    obtain ⟨C, hC0, hC⟩ := Φ.symm.toContinuousLinearMap.bound
    set r : ℝ := δ / (2 * M_norm * (C + 1))
    have hr : 0 < r := div_pos hδ (by positivity)
    have hball : Metric.ball (Fin.tail (Φ x₀)) r ⊆ topSlice (Φ '' K) := fun y hy => by
      rw [topSlice, slice, Set.mem_ofPred_eq, hha_sup]
      set z : EuclideanSpace ℝ (Fin (m + 1)) :=
        Φ.symm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) ‖a‖⁻¹ y)
      refine ⟨z, ?_, Φ.apply_symm_apply _⟩
      rw [mem_convexHull_iff_facetNormals h0]
      intro u' hu'
      by_cases heq : u' = a
      · rw [heq]
        have h1 := congr_fun (Φ.apply_symm_apply (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) ‖a‖⁻¹ y)) 0
        change Φ z 0 = ‖a‖⁻¹ at h1
        rw [hΦ_0] at h1; dsimp only [ν] at h1; rw [real_inner_smul_left] at h1
        have hax : ⟪a, z⟫ = 1 :=
          ((inv_mul_eq_iff_eq_mul₀ ha_pos.ne').mp h1).trans (mul_inv_cancel₀ ha_pos.ne')
        linarith
      · have hu'_oth : u' ∈ Hother := Finset.mem_erase.mpr ⟨heq, hu'⟩
        have hΦx₀ : Φ x₀ = Fin.cons (α := fun _ : Fin (m + 1) => ℝ) ‖a‖⁻¹ (Fin.tail (Φ x₀)) := by
          ext k; refine Fin.cases ?_ (fun j => by simp [Fin.tail]) k
          rw [hΦ_0]; dsimp only [ν]; rw [real_inner_smul_left, hx₀a, mul_one]; simp
        have hdiff_norm : ‖z - x₀‖ ≤ C * r := by
          have h1 : z - x₀ = Φ.symm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) 0 (y - Fin.tail (Φ x₀))) := by
            have h2 : Φ z - Φ x₀ = Fin.cons (α := fun _ : Fin (m + 1) => ℝ) 0 (y - Fin.tail (Φ x₀)) := by
              rw [Φ.apply_symm_apply, hΦx₀]
              ext k; refine Fin.cases (by simp) (fun j => by simp) k
            rw [← h2, ← map_sub, Φ.symm_apply_apply]
          rw [h1]
          have h3 : ‖Fin.cons (α := fun _ : Fin (m + 1) => ℝ) 0 (y - Fin.tail (Φ x₀))‖ ≤ r := by
            rw [pi_norm_le_iff_of_nonneg hr.le]
            intro k; refine Fin.cases (by simp [hr.le]) (fun j => ?_) k
            have hlt : ‖y - Fin.tail (Φ x₀)‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy
            have hj := (norm_le_pi_norm (y - Fin.tail (Φ x₀)) j).trans hlt.le
            simpa [Fin.cons_succ] using hj
          exact (hC _).trans (mul_le_mul_of_nonneg_left h3 hC0.le)
        have hu'_le_M : ‖u'‖ ≤ M_norm := (Finset.le_sup' (fun w => ‖w‖) hu').trans (by linarith)
        have hinner_diff : ⟪u', z - x₀⟫ ≤ ‖u'‖ * ‖z - x₀‖ := real_inner_le_norm _ _
        have hprod : ‖u'‖ * ‖z - x₀‖ ≤ δ / 2 := by
          calc ‖u'‖ * ‖z - x₀‖ ≤ M_norm * (C * r) :=
                mul_le_mul hu'_le_M hdiff_norm (norm_nonneg _) hM_pos.le
            _ ≤ M_norm * ((C + 1) * r) := by nlinarith [hM_pos, hr]
            _ = δ / 2 := by dsimp only [r]; field_simp [hM_pos.ne', (by positivity : (0 : ℝ) < C + 1).ne']
        have := hgap u' hu'_oth
        rw [inner_sub_right] at hinner_diff
        linarith
    exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self hr⟩) (measure_mono hball)
  have hbot_pos : 0 < volume (botSlice (Φ '' K)) := by
    rw [← hopp ν hν Φ hΦ_mp hΦ_0]; exact htop_pos
  set h_opp : ℝ := -sInf (proj0 (Φ '' K))
  have h_opp_pos : 0 < h_opp := by
    have hΦU_nice : IsNice (Φ '' U) :=
      ⟨hU_nice.1.image Φ, Φ.toHomeomorph.isOpenMap _ isOpen_interior,
        Φ.lipschitz.isBounded_image hU_nice.2.2.1, hU_nice.2.2.2.linear_image Φ.toLinearMap⟩
    obtain ⟨h1, _⟩ := isNice_real_eq_Ioo (isNice_proj0 hΦU_nice)
    have h0_mem : (0 : ℝ) ∈ proj0 (Φ '' U) := ⟨Φ 0, ⟨0, h0, rfl⟩, by simp [map_zero]⟩
    have h0_Ioo : (0 : ℝ) ∈ Ioo (sInf (proj0 (Φ '' U))) (sSup (proj0 (Φ '' U))) := by rwa [← h1]
    have hle : sInf (proj0 (Φ '' K)) ≤ sInf (proj0 (Φ '' U)) :=
      csInf_le_csInf ((hK_comp.image Φ.continuous).image (continuous_apply 0)).isBounded.bddBelow
        ⟨0, h0_mem⟩ (Set.image_mono (Set.image_mono interior_subset))
    dsimp only [h_opp]; linarith [h0_Ioo.1]
  set a' : EuclideanSpace ℝ (Fin (m + 1)) := h_opp⁻¹ • (-ν)
  have ha'_norm : ‖a'‖ = h_opp⁻¹ := by
    dsimp only [a']
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h_opp_pos, norm_neg, hν, mul_one]
  have ha'_le : ∀ s ∈ S, ⟪a', s⟫ ≤ 1 := fun s hs => by
    dsimp only [a']; rw [real_inner_smul_left, inner_neg_left]
    have hbdd : BddBelow (proj0 (Φ '' K)) :=
      ((hK_comp.image Φ.continuous).image (continuous_apply 0)).isBounded.bddBelow
    have hge : sInf (proj0 (Φ '' K)) ≤ ⟪ν, s⟫ := by
      rw [← hΦ_0]
      exact csInf_le hbdd ⟨Φ s, ⟨s, subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) hs, rfl⟩, rfl⟩
    have hle_opp : -⟪ν, s⟫ ≤ h_opp := by dsimp only [h_opp]; linarith
    calc h_opp⁻¹ * -⟪ν, s⟫ ≤ h_opp⁻¹ * h_opp := mul_le_mul_of_nonneg_left hle_opp (inv_nonneg.mpr h_opp_pos.le)
      _ = 1 := inv_mul_cancel₀ h_opp_pos.ne'
  have ha'_H : a' ∈ H := by
    rw [mem_facetNormals]
    refine ⟨ha'_le, ?_⟩
    by_contra hne_top
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
      Submodule.span ℝ { s : EuclideanSpace ℝ (Fin (m + 1)) | s ∈ S ∧ ⟪a', s⟫ = 1 }
    have hW_orth_ne : Wᗮ ≠ ⊥ := by
      intro hbot; apply hne_top
      have := congr_arg Submodule.orthogonal hbot; simpa [W] using this
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
    have hbot_in_W : ∀ y ∈ botSlice (Φ '' K), Φ.symm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-h_opp) y) ∈ W := by
      intro y hy
      obtain ⟨x, hxK, hxΦ⟩ := hy
      have hx_eq : x = Φ.symm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-h_opp) y) := by
        have h1 : sInf (proj0 (Φ '' K)) = -h_opp := by dsimp only [h_opp]; ring
        rw [h1] at hxΦ; rw [← hxΦ, Φ.symm_apply_apply]
      rw [← hx_eq]
      have hx_facet : x ∈ facet K a' := by
        refine ⟨hxK, ?_⟩
        have h0' := congr_fun hxΦ 0
        rw [hΦ_0] at h0'; simp only [Fin.cons_zero] at h0'
        dsimp only [a']; rw [real_inner_smul_left, inner_neg_left, h0']
        have : -sInf (proj0 (Φ '' K)) = h_opp := rfl
        rw [this, inv_mul_cancel₀ h_opp_pos.ne']
      rw [facet_eq_convexHull_tight ha'_le] at hx_facet
      have hsub : ((S.filter fun s => ⟪a', s⟫ = 1 : Finset _) : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ (W : Set _) := by
        intro s hs; exact Submodule.subset_span (Finset.mem_filter.mp hs)
      exact convexHull_min hsub W.convex hx_facet
    have hbot_ne : (botSlice (Φ '' K)).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hbot_pos; exact lt_irrefl _ hbot_pos
    obtain ⟨y₀, hy₀⟩ := hbot_ne
    set x₀ := Φ.symm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-h_opp) y₀)
    have hx₀_W : x₀ ∈ W := hbot_in_W y₀ hy₀
    have htail_ne : Fin.tail (Φ w) ≠ 0 := by
      intro h0t
      have hwx₀ : ⟪w, x₀⟫ = 0 := by rw [real_inner_comm]; exact hw_orth x₀ hx₀_W
      have hsum := hΦ_inn w x₀
      rw [Fin.sum_univ_succ, hΦ_0, Φ.apply_symm_apply] at hsum
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      have htail_sum : ∑ j : Fin m, Φ w j.succ * y₀ j = 0 := Finset.sum_eq_zero fun j _ => by
        have := congr_fun h0t j; simp [Fin.tail] at this; rw [this, zero_mul]
      rw [htail_sum, add_zero] at hsum
      have hνw : ⟪ν, w⟫ = 0 := by nlinarith [h_opp_pos, hwx₀, hsum]
      have hw0 : Φ w = 0 := by
        ext k; refine Fin.cases ?_ (fun j => ?_) k
        · rw [hΦ_0, hνw]; rfl
        · have := congr_fun h0t j; simpa [Fin.tail] using this
      exact hw_ne (Φ.injective (hw0.trans (map_zero Φ).symm))
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ j : Fin m, Φ w j.succ * z j
        map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r z => by simp [Finset.mul_sum]; congr 1; ext j; ring }
    have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have hmem : Fin.tail (Φ w) ∈ LinearMap.ker L := by rw [htop]; trivial
      have h0' : ∑ j : Fin m, (Φ w j.succ) ^ 2 = 0 := by
        have h1 : L (Fin.tail (Φ w)) = 0 := hmem
        simpa [L, Fin.tail, sq] using h1
      have hall : ∀ j : Fin m, (Φ w j.succ) ^ 2 = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp h0' j (Finset.mem_univ j)
      exact htail_ne (funext fun j => sq_eq_zero_iff.mp (hall j))
    have hsub_hyp : botSlice (Φ '' K) ⊆ (fun z => y₀ + z) '' (LinearMap.ker L : Set (Fin m → ℝ)) := by
      intro y hy
      refine ⟨y - y₀, ?_, add_sub_cancel y₀ y⟩
      change L (y - y₀) = 0
      have hw1 : ⟪w, Φ.symm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-h_opp) y)⟫ = 0 := by
        rw [real_inner_comm]; exact hw_orth _ (hbot_in_W y hy)
      have hw0 : ⟪w, x₀⟫ = 0 := by rw [real_inner_comm]; exact hw_orth x₀ hx₀_W
      have hs1 := hΦ_inn w (Φ.symm (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (-h_opp) y))
      have hs0 := hΦ_inn w x₀
      rw [Fin.sum_univ_succ, Φ.apply_symm_apply] at hs1 hs0
      simp only [Fin.cons_zero, Fin.cons_succ] at hs1 hs0
      dsimp only [L]
      have hsum_sub : ∑ j : Fin m, Φ w j.succ * (y j - y₀ j) =
          (∑ j : Fin m, Φ w j.succ * y j) - ∑ j : Fin m, Φ w j.succ * y₀ j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      change ∑ j : Fin m, Φ w j.succ * (y j - y₀ j) = 0
      rw [hsum_sub]; linarith
    have hvol_zero : volume (botSlice (Φ '' K)) = 0 := by
      refine le_antisymm ((measure_mono hsub_hyp).trans ?_) bot_le
      have hpre : (fun z => y₀ + z) '' (LinearMap.ker L : Set (Fin m → ℝ)) =
          (fun z => -y₀ + z) ⁻¹' (LinearMap.ker L : Set (Fin m → ℝ)) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; simpa using hu
        · intro hz; exact ⟨-y₀ + z, hz, by abel⟩
      rw [hpre, measure_preimage_add, Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne_top]
    rw [hvol_zero] at hbot_pos
    exact lt_irrefl _ hbot_pos
  have hdir_a' : ‖a'‖⁻¹ • a' = -(‖a‖⁻¹ • a) := by
    rw [ha'_norm, inv_inv]
    dsimp only [a']
    rw [smul_smul, mul_inv_cancel₀ h_opp_pos.ne', one_smul]
  have hle_neg : ∀ y ∈ K, ⟪-a, y⟫ ≤ ‖a‖ * ‖a'‖⁻¹ := fun y hy => by
    have h1 : ⟪a', y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 y).mp hy a' ha'_H
    have ha_eq : -a = (‖a‖ * ‖a'‖⁻¹) • a' := by
      rw [ha'_norm, inv_inv]
      dsimp only [a', ν]
      rw [smul_neg, smul_neg, smul_smul, smul_smul]
      have hsc : ‖a‖ * h_opp * h_opp⁻¹ * ‖a‖⁻¹ = 1 := by field_simp [ha_pos.ne', h_opp_pos.ne']
      rw [hsc, one_smul]
    rw [ha_eq, real_inner_smul_left]
    have hpos : 0 ≤ ‖a‖ * ‖a'‖⁻¹ := by positivity
    nlinarith
  let Φ' : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    Φ.trans flip0.toContinuousLinearEquiv
  have hΦ'_mp : MeasurePreserving Φ' volume volume := by
    have hmp_flip : MeasurePreserving (flip0 (m := m)) volume volume := by
      have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
      have h3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
      let fE : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
        { toFun := fun x => (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
            (flip0 ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)) x))
          invFun := fun x => (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
            (flip0 ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)) x))
          left_inv := fun x => by ext k; refine Fin.cases (by simp [flip0]) (fun j => by simp [flip0]) k
          right_inv := fun x => by ext k; refine Fin.cases (by simp [flip0]) (fun j => by simp [flip0]) k
          map_add' := fun x y => by
            ext k; refine Fin.cases ?_ (fun j => by simp [flip0, Fin.tail]) k
            simp [flip0]; ring
          map_smul' := fun r x => by ext k; refine Fin.cases (by simp [flip0]) (fun j => by simp [flip0, Fin.tail]) k
          norm_map' := fun x => by
            change ‖(WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
              (flip0 ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)) x))‖ = ‖x‖
            have hsq : ‖((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
                (flip0 ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)) x)))‖ ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun k _ => ?_
              refine Fin.cases ?_ (fun j => by simp [flip0, Fin.tail]) k
              simp [flip0]
            nlinarith [norm_nonneg ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
              (flip0 ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)) x))), norm_nonneg x] }
      have hcomp := h3.comp (fE.measurePreserving.comp h1)
      have hfun : (⇑(MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm ∘
          (⇑fE ∘ ⇑(MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.symm)) = ⇑(flip0 (m := m)) := by
        ext x k; refine Fin.cases (by simp [fE, flip0]) (fun j => by simp [fE, flip0, Fin.tail]) k
      rwa [hfun] at hcomp
    change MeasurePreserving (⇑flip0 ∘ ⇑Φ) volume volume
    exact hmp_flip.comp hΦ_mp
  have hΦ'_0 : ∀ x, Φ' x 0 = ⟪‖a'‖⁻¹ • a', x⟫ := fun x => by
    rw [hdir_a', inner_neg_left]
    change flip0 (Φ x) 0 = -⟪ν, x⟫
    simp [flip0, hΦ_0]
  have hvol_a := radial_pyramid_volume h0 haH Φ hΦ_mp hΦ_0
  have hvol_a' := radial_pyramid_volume h0 ha'_H Φ' hΦ'_mp hΦ'_0
  have htop'_eq_bot : topSlice (Φ' '' K) = botSlice (Φ '' K) := by
    have himg' : Φ' '' K = flip0 '' (Φ '' K) := by
      ext z; simp only [Set.mem_image, Φ']; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [himg']
    have hflip_proj : proj0 (flip0 '' (Φ '' K)) = -(proj0 (Φ '' K)) := by
      ext r; simp only [proj0, Set.mem_image, Set.mem_neg]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [flip0]⟩
      · rintro ⟨x, hx, hx0⟩; exact ⟨flip0 x, ⟨x, hx, rfl⟩, by simp [flip0, hx0]⟩
    ext z; simp only [topSlice, botSlice, slice, Set.mem_ofPred_eq, hflip_proj, Real.sSup_neg, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxEq⟩
      have h1 := congr_arg flip0 hxEq
      have hinvol : flip0 (flip0 x) = x := flip0.symm_apply_apply x
      rw [hinvol] at h1
      have : x = Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 (Φ '' K))) z := by
        rw [h1]; ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
      rwa [← this]
    · intro hz
      refine ⟨Fin.cons (α := fun _ : Fin (m + 1) => ℝ) (sInf (proj0 (Φ '' K))) z, hz, ?_⟩
      ext k; refine Fin.cases (by simp [flip0]) (fun r => by simp [flip0]) k
  have hface_eq : volume (topSlice (Φ' '' K)) = volume (topSlice (Φ '' K)) := by
    rw [htop'_eq_bot, hopp ν hν Φ hΦ_mp hΦ_0]
  refine ⟨a', ha'_H, hdir_a', hle_neg, ?_⟩
  rw [hvol_a, hvol_a', hface_eq]
  change ‖a‖⁻¹ / ↑(m + 1) * (volume (topSlice (⇑Φ '' K))).toReal * (‖a‖ * ‖a'‖⁻¹) =
    ‖a'‖⁻¹ / ↑(m + 1) * (volume (topSlice (⇑Φ '' K))).toReal
  field_simp [ha_pos.ne']

/-- Scaling a bounded set in a real normed space preserves boundedness. -/
lemma isBounded_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : Bornology.IsBounded A) (c : ℝ) : Bornology.IsBounded (c • A) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := |c| * R)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
  simpa [Metric.mem_closedBall, dist_zero_right, norm_smul] using
    mul_le_mul_of_nonneg_left hyR (abs_nonneg c)

/-- If a compact convex body `K ⊆ ℝ^(m+1)` (`0 ∈ int K`) satisfies the quadratic Minkowski sum
bound `vol(K + ε (-K)) ≤ (1 + (m+1) ε) vol K + C ε²` for all `ε ∈ (0, 1)`, then `K` is
centrally symmetric around an interior point `c ∈ interior K`. -/
lemma centrally_symmetric_of_minkowski_quad_bound {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ interior K)
    {Cconst : ℝ} (hC_nonneg : 0 ≤ Cconst)
    (hvol_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (volume (K + ε • (-K))).toReal ≤
        (1 + ((m + 1 : ℕ) : ℝ) * ε) * (volume K).toReal + Cconst * ε ^ 2) :
    ∃ c ∈ interior K, ∀ x ∈ K, 2 • c - x ∈ K := by
  set U : Set (EuclideanSpace ℝ (Fin (m + 1))) := interior K
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hU_nice : IsNice U := ⟨⟨0, h0⟩, isOpen_interior, hK_comp.isBounded.subset interior_subset, hK_conv.interior⟩
  have hU_cl : closure U = K := by
    rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩, hK_closed.closure_eq]
  have hvol_U_eq_K : volume U = volume K := by
    have hfr : volume (frontier K) = 0 := hK_conv.addHaar_frontier volume
    have hunion : K = U ∪ frontier K :=
      calc K = closure K := hK_closed.closure_eq.symm
        _ = U ∪ frontier K := closure_eq_interior_union_frontier K
    refine le_antisymm (measure_mono interior_subset) ?_
    have heq : volume K = volume (U ∪ frontier K) := congr_arg volume hunion
    calc volume K = volume (U ∪ frontier K) := heq
      _ ≤ volume U + volume (frontier K) := measure_union_le _ _
      _ = volume U := by rw [hfr, add_zero]
  have hvol_U_pos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (IsNice.measure_pos hU_nice).ne' (IsNice.measure_lt_top hU_nice).ne
  set f : ℝ → ℝ := fun t =>
    (volume ((1 - t) • U + t • (-U))).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) -
      (volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ))
  have hf_half_step : ∀ t ∈ Ioo (0 : ℝ) 1, f t / 2 ≤ f (t / 2) := by
    intro t ht
    have hUt_nice : IsNice ((1 - t) • U + t • (-U)) := by
      have h1 : IsNice ((1 - t) • U) :=
        ⟨⟨(1 - t) • 0, 0, h0, rfl⟩,
          (Homeomorph.smulOfNeZero (1 - t) (by linarith [ht.2])).isOpenMap _ hU_nice.2.1,
          isBounded_smul_real hU_nice.2.2.1 (1 - t), hU_nice.2.2.2.smul _⟩
      have h2 : IsNice (t • (-U)) :=
        ⟨⟨t • 0, 0, by simpa using h0, rfl⟩,
          (Homeomorph.smulOfNeZero t ht.1.ne').isOpenMap _ hU_nice.neg.2.1,
          isBounded_smul_real hU_nice.neg.2.2.1 t, hU_nice.neg.2.2.2.smul _⟩
      refine ⟨h1.1.add h2.1, h1.2.1.add_right, h1.2.2.1.add h2.2.2.1, h1.2.2.2.add h2.2.2.2⟩
    have hsub : halfAvg U ((1 - t) • U + t • (-U)) ⊆ (1 - t / 2) • U + (t / 2) • (-U) := by
      rintro z ⟨x₁, hx₁, _, ⟨_, ⟨x₂, hx₂, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      have hcoeff_pos : 0 < 1 - t / 2 := by linarith [ht.2]
      set u₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
        ((1 / 2) / (1 - t / 2)) • x₁ + (((1 - t) / 2) / (1 - t / 2)) • x₂
      have hu₀ : u₀ ∈ U := hU_nice.2.2.2 hx₁ hx₂ (by positivity) (div_nonneg (by linarith [ht.2]) hcoeff_pos.le) (by
        rw [← add_div]
        have h2 : (1 / 2 : ℝ) + (1 - t) / 2 = 1 - t / 2 := by ring
        rw [h2, div_self hcoeff_pos.ne'])
      refine ⟨(1 - t / 2) • u₀, ⟨u₀, hu₀, rfl⟩, (t / 2) • y, ⟨y, hy, rfl⟩, ?_⟩
      dsimp only [u₀]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hcoeff_pos.ne', mul_div_cancel₀ _ hcoeff_pos.ne']
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    let toPiC : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toContinuousLinearEquiv
    have hmp : MeasurePreserving toPiC volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
    have hvol_pi : ∀ A : Set (EuclideanSpace ℝ (Fin (m + 1))), volume (toPiC '' A) = volume A := fun A => by
      have hpre : toPiC ⁻¹' (toPiC '' A) = A := Set.preimage_image_eq A toPiC.injective
      simpa [hpre] using (hmp.measure_preimage_emb toPiC.toHomeomorph.toMeasurableEquiv.measurableEmbedding (toPiC '' A)).symm
    have hnice_pi : ∀ {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}, IsNice A → IsNice (toPiC '' A) := fun hA =>
      ⟨hA.1.image toPiC, toPiC.toHomeomorph.isOpenMap _ hA.2.1,
        toPiC.lipschitz.isBounded_image hA.2.2.1, hA.2.2.2.linear_image toPiC.toLinearMap⟩
    have hhalf_pi : toPiC '' halfAvg U ((1 - t) • U + t • (-U)) =
        halfAvg (toPiC '' U) (toPiC '' ((1 - t) • U + t • (-U))) := by
      ext y; simp only [Set.mem_image, mem_halfAvg]
      constructor
      · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
        exact ⟨toPiC x₁, ⟨x₁, hx₁, rfl⟩, toPiC x₂, ⟨x₂, hx₂, rfl⟩, by rw [map_smul, map_add]⟩
      · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
        exact ⟨(2⁻¹ : ℝ) • (x₁ + x₂), ⟨x₁, hx₁, x₂, hx₂, rfl⟩, by rw [map_smul, map_add]⟩
    have hbm := brunn_minkowski_half_le (m + 1) (Nat.succ_pos m) (hnice_pi hU_nice) (hnice_pi hUt_nice)
    rw [← hhalf_pi, hvol_pi, hvol_pi, hvol_pi] at hbm
    have hmono : (volume (halfAvg U ((1 - t) • U + t • (-U)))).toReal ≤
        (volume ((1 - t / 2) • U + (t / 2) • (-U))).toReal := by
      have hfin : volume ((1 - t / 2) • U + (t / 2) • (-U)) < ⊤ :=
        ((isBounded_smul_real hU_nice.2.2.1 _).add (isBounded_smul_real hU_nice.neg.2.2.1 _)).measure_lt_top
      exact ENNReal.toReal_mono hfin.ne (measure_mono hsub)
    have hr := Real.rpow_le_rpow ENNReal.toReal_nonneg hmono (by positivity : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ))
    dsimp only [f]; linarith
  have hf_iter : ∀ k : ℕ, f (1 / 2) / (2 : ℝ) ^ k ≤ f (1 / (2 : ℝ) ^ (k + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have ht : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_lt_one (by positivity)]
          have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
          linarith [pow_one (2 : ℝ)]
        have hstep := hf_half_step (1 / (2 : ℝ) ^ (k + 1)) ht
        have hdiv : (1 : ℝ) / (2 : ℝ) ^ (k + 1) / 2 = 1 / (2 : ℝ) ^ (k + 2) := by rw [div_div, ← pow_succ]
        rw [hdiv] at hstep
        have hpow : f (1 / 2) / (2 : ℝ) ^ (k + 1) = (f (1 / 2) / (2 : ℝ) ^ k) / 2 := by rw [pow_succ, div_div]
        rw [hpow]; linarith
  have hf_upper : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      f t ≤ (Cconst / (volume U).toReal * ((volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)))) * (4 * t ^ 2) := by
    intro t ht
    set ε : ℝ := t / (1 - t)
    have hε : ε ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht.1 (by linarith [ht.2]), (div_lt_one (by linarith [ht.2])).mpr (by linarith [ht.2])⟩
    have h1pe : 1 + ε = (1 - t)⁻¹ := by
      dsimp only [ε]; field_simp [(by linarith [ht.2] : 1 - t ≠ 0)]; ring
    have hscale : (1 - t) • U + t • (-U) = (1 - t) • (U + ε • (-U)) := by
      ext z; simp only [Set.mem_add, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨x + ε • y, ⟨x, hx, ε • y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
        rw [smul_add, smul_smul]; dsimp only [ε]
        rw [mul_div_cancel₀ _ (by linarith [ht.2] : 1 - t ≠ 0)]
      · rintro ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        refine ⟨(1 - t) • x, ⟨x, hx, rfl⟩, t • y, ⟨y, hy, rfl⟩, ?_⟩
        rw [smul_add, smul_smul]; dsimp only [ε]
        rw [mul_div_cancel₀ _ (by linarith [ht.2] : 1 - t ≠ 0)]
    have hsub_K : U + ε • (-U) ⊆ K + ε • (-K) :=
      Set.add_subset_add interior_subset (Set.smul_set_mono (Set.neg_subset_neg.mpr interior_subset))
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    have hvol_le1 : (volume ((1 - t) • U + t • (-U))).toReal ≤
        (1 - t) ^ (m + 1) * (volume (K + ε • (-K))).toReal := by
      rw [hscale, Measure.addHaar_smul, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos h1mt_pos _),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1mt_pos.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1mt_pos.le _)
      have hfin : volume (K + ε • (-K)) < ⊤ :=
        (hK_comp.isBounded.add (isBounded_smul_real hK_comp.isBounded.neg ε)).measure_lt_top
      exact ENNReal.toReal_mono hfin.ne (measure_mono hsub_K)
    have hbern : 1 + ((m + 1 : ℕ) : ℝ) * ε ≤ (1 + ε) ^ (m + 1) := by
      have h := one_add_mul_le_pow (by linarith [hε.1] : (-2 : ℝ) ≤ ε) (m + 1)
      linarith
    have h1mt_pow : (1 - t) ^ (m + 1) * (1 + ε) ^ (m + 1) = 1 := by
      rw [← mul_pow, h1pe, mul_inv_cancel₀ h1mt_pos.ne', one_pow]
    have hvol_le2 : (volume ((1 - t) • U + t • (-U))).toReal ≤
        (volume U).toReal + Cconst * (4 * t ^ 2) := by
      have hv := hvol_eps ε hε
      rw [← hvol_U_eq_K] at hv
      have h1 : (1 - t) ^ (m + 1) * ((1 + ((m + 1 : ℕ) : ℝ) * ε) * (volume U).toReal) ≤ (volume U).toReal := by
        calc (1 - t) ^ (m + 1) * ((1 + ((m + 1 : ℕ) : ℝ) * ε) * (volume U).toReal)
            ≤ (1 - t) ^ (m + 1) * ((1 + ε) ^ (m + 1) * (volume U).toReal) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbern hvol_U_pos.le) (pow_nonneg h1mt_pos.le _)
          _ = ((1 - t) ^ (m + 1) * (1 + ε) ^ (m + 1)) * (volume U).toReal := by ring
          _ = (volume U).toReal := by rw [h1mt_pow, one_mul]
      have h2 : (1 - t) ^ (m + 1) * (Cconst * ε ^ 2) ≤ Cconst * (4 * t ^ 2) := by
        have h1mt_le1 : (1 - t) ^ (m + 1) ≤ 1 := pow_le_one₀ h1mt_pos.le (by linarith [ht.1])
        have hε_le : ε ≤ 2 * t := by
          dsimp only [ε]; rw [div_le_iff₀ h1mt_pos]; nlinarith [ht.1, ht.2]
        have hε2 : ε ^ 2 ≤ 4 * t ^ 2 := by nlinarith [hε.1, ht.1]
        have h3 : Cconst * ε ^ 2 ≤ Cconst * (4 * t ^ 2) := mul_le_mul_of_nonneg_left hε2 hC_nonneg
        exact (mul_le_of_le_one_left (mul_nonneg hC_nonneg (sq_nonneg ε)) h1mt_le1).trans h3
      have hmul := mul_le_mul_of_nonneg_left hv (pow_nonneg h1mt_pos.le (m + 1))
      linarith
    set s : ℝ := Cconst * (4 * t ^ 2) / (volume U).toReal
    have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hC_nonneg (by positivity)) hvol_U_pos.le
    have h1s_le : (1 + s) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤ 1 + s := by
      have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h1 : (1 + s) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤ (1 + s) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (div_le_one_of_le₀ hm1_ge1 (by linarith))
      simpa using h1
    have hprod_le : (volume ((1 - t) • U + t • (-U))).toReal ≤ (volume U).toReal * (1 + s) := by
      dsimp only [s]; field_simp [hvol_U_pos.ne']; linarith
    have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hprod_le (by positivity : 0 ≤ 1 / ((m + 1 : ℕ) : ℝ))
    rw [Real.mul_rpow hvol_U_pos.le (by linarith)] at hrpow
    have hstep : (volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) * (1 + s) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤
        (volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) * (1 + s) :=
      mul_le_mul_of_nonneg_left h1s_le (by positivity)
    dsimp only [f, s] at hrpow hstep ⊢
    have hcalc : (volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) * (1 + Cconst * (4 * t ^ 2) / (volume U).toReal) -
        (volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) =
        Cconst / (volume U).toReal * (volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) * (4 * t ^ 2) := by
      field_simp [hvol_U_pos.ne']; ring
    linarith
  have hf_half_le : f (1 / 2) ≤ 0 := by
    by_contra hpos; push Not at hpos
    set M := Cconst / (volume U).toReal * ((volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)))
    obtain ⟨k, hk⟩ := exists_nat_gt (M / f (1 / 2) + 1)
    have h1 := hf_iter (k + 1)
    have ht_mem : (1 : ℝ) / (2 : ℝ) ^ (k + 2) ∈ Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) two_pos, one_mul, one_mul]
      have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h3 : f (1 / 2) / (2 : ℝ) ^ (k + 1) ≤ M * (4 * (1 / (2 : ℝ) ^ (k + 2)) ^ 2) := h1.trans (hf_upper _ ht_mem)
    have hpow_simp : 4 * (1 / (2 : ℝ) ^ (k + 2)) ^ 2 = 1 / ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) := by
      rw [div_pow, one_pow, pow_succ, pow_succ]; ring
    rw [hpow_simp] at h3
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have h4 : f (1 / 2) ≤ M / (2 : ℝ) ^ (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_right h3 h2k_pos.le
      have hL : f (1 / 2) / (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = f (1 / 2) := div_mul_cancel₀ _ h2k_pos.ne'
      have hR : M * (1 / ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1))) * (2 : ℝ) ^ (k + 1) = M / (2 : ℝ) ^ (k + 1) := by
        field_simp [h2k_pos.ne']
      linarith
    have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have hnat : k < 2 ^ (k + 1) :=
        lt_trans (Nat.lt_two_pow_self (n := k)) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
      exact_mod_cast hnat
    have h5 : M / (2 : ℝ) ^ (k + 1) < f (1 / 2) := by
      rw [div_lt_iff₀ h2k_pos]
      have h6 : M / f (1 / 2) < (2 : ℝ) ^ (k + 1) := by linarith
      have h7 := (div_lt_iff₀ hpos).mp h6
      linarith
    linarith
  have hvol_half_le : volume (halfAvg U (-U)) ≤ volume U := by
    have hhalf_eq : (1 - (1 / 2 : ℝ)) • U + (1 / 2 : ℝ) • (-U) = halfAvg U (-U) := by
      rw [halfAvg_eq_smul_add]; ext z; simp only [Set.mem_add, Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by module⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨(1 - 1 / 2 : ℝ) • x, ⟨x, hx, rfl⟩, (1 / 2 : ℝ) • y, ⟨y, hy, rfl⟩, by module⟩
    dsimp only [f] at hf_half_le; rw [hhalf_eq] at hf_half_le
    have hpow := pow_le_pow_left₀ (by positivity) (show (volume (halfAvg U (-U))).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤
      (volume U).toReal ^ (1 / ((m + 1 : ℕ) : ℝ)) by linarith) (m + 1)
    have hsimp : ∀ r : ℝ, 0 ≤ r → (r ^ (1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) = r := fun r hr => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), Real.rpow_one]
    rw [hsimp _ ENNReal.toReal_nonneg, hsimp _ ENNReal.toReal_nonneg] at hpow
    exact (ENNReal.toReal_le_toReal (IsNice.measure_lt_top (hU_nice.halfAvg hU_nice.neg)).ne
      (IsNice.measure_lt_top hU_nice).ne).mp hpow
  have hvol_U_neg : volume U = volume (-U) := by
    have hmp := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin (m + 1)))).measurePreserving
    have hpre : (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin (m + 1)))) ⁻¹' U = -U := by
      ext x; simp [Set.mem_neg]
    simpa [hpre] using (hmp.measure_preimage hU_nice.2.1.nullMeasurableSet).symm
  have htrans := brunn_minkowski_half_eq_euclid (Nat.succ_pos m) hU_nice hU_nice.neg hvol_U_neg hvol_half_le
  set t : EuclideanSpace ℝ (Fin (m + 1)) := centroid (-U) - centroid U
  set c : EuclideanSpace ℝ (Fin (m + 1)) := (2⁻¹ : ℝ) • (-t)
  have hsym_U : ∀ x ∈ U, 2 • c - x ∈ U := by
    intro x hx
    have h1 : -x ∈ -U := by simpa using hx
    rw [htrans] at h1; obtain ⟨y, hy, hyx⟩ := h1
    have hEq : 2 • c - x = y := by
      have h2 : 2 • c = -t := by dsimp only [c]; rw [two_smul]; module
      rw [h2]; calc -t - x = -x - t := by abel
        _ = (y + t) - t := by rw [← hyx]
        _ = y := by abel
    rwa [hEq]
  have hc_mem : c ∈ U := by
    have hx₁ : 2 • c - 0 ∈ U := hsym_U 0 h0
    have hmid : (2⁻¹ : ℝ) • (0 : EuclideanSpace ℝ (Fin (m + 1))) + (2⁻¹ : ℝ) • (2 • c - 0) = c := by
      rw [sub_zero, two_smul]; module
    rw [← hmid]
    exact hU_nice.2.2.2 h0 hx₁ (by norm_num) (by norm_num) (by norm_num)
  have hsym_K : ∀ x ∈ K, 2 • c - x ∈ K := by
    intro x hx
    rw [← hU_cl] at hx ⊢
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (m + 1)) => 2 • c - y) :=
      continuous_const.sub continuous_id
    have hsub : (fun y => 2 • c - y) '' closure U ⊆ closure ((fun y => 2 • c - y) '' U) :=
      image_closure_subset_closure_image hcont
    exact (closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hsym_U y hy)) (hsub ⟨x, hx, rfl⟩)
  exact ⟨c, hc_mem, hsym_K⟩

/-- Opposite-face-area central symmetry theorem (`m + 1 ≥ 1`). -/
theorem polytope_centrally_symmetric_of_opposite_face_vols {m : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (m + 1)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hopp : ∀ (ν : EuclideanSpace ℝ (Fin (m + 1))), ‖ν‖ = 1 →
      ∀ (Φ : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ)),
      MeasurePreserving Φ volume volume → (∀ x, Φ x 0 = ⟪ν, x⟫) →
      volume (topSlice (Φ '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))))) =
        volume (botSlice (Φ '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))))) :
    ∃ c ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))),
      ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))), 2 • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (m + 1))))
  set H : Finset (EuclideanSpace ℝ (Fin (m + 1))) := facetNormals S
  have hK_comp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨hH_nonempty, hPyr_closed, _, hvol_K_sum⟩ := radial_pyramid_decomp h0
  let opp : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun a => if h : a ∈ H then (opposite_facet_normal_exists h0 hopp h).choose else 0
  have hopp_mem : ∀ a ∈ H, opp a ∈ H := fun a ha => by
    dsimp only [opp]; rw [dif_pos ha]; exact (opposite_facet_normal_exists h0 hopp ha).choose_spec.1
  have hopp_dir : ∀ a ∈ H, ‖opp a‖⁻¹ • opp a = -(‖a‖⁻¹ • a) := fun a ha => by
    dsimp only [opp]; rw [dif_pos ha]; exact (opposite_facet_normal_exists h0 hopp ha).choose_spec.2.1
  have hopp_le : ∀ a ∈ H, ∀ y ∈ K, ⟪-a, y⟫ ≤ ‖a‖ * ‖opp a‖⁻¹ := fun a ha => by
    dsimp only [opp]; rw [dif_pos ha]; exact (opposite_facet_normal_exists h0 hopp ha).choose_spec.2.2.1
  have hopp_vol : ∀ a ∈ H, (volume (radialPyr S a)).toReal * (‖a‖ * ‖opp a‖⁻¹) = (volume (radialPyr S (opp a))).toReal := fun a ha => by
    dsimp only [opp]; rw [dif_pos ha]; exact (opposite_facet_normal_exists h0 hopp ha).choose_spec.2.2.2
  have hunit_inj : ∀ a₁ ∈ H, ∀ a₂ ∈ H, ‖a₁‖⁻¹ • a₁ = ‖a₂‖⁻¹ • a₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ hdir
    have h1_pos : 0 < ‖a₁‖ := norm_pos_iff.mpr (facetNormal_ne_zero (Nat.succ_pos m) ha₁)
    have h2_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr (facetNormal_ne_zero (Nat.succ_pos m) ha₂)
    have ha₂_eq : a₂ = (‖a₂‖ * ‖a₁‖⁻¹) • a₁ := by
      calc a₂ = ‖a₂‖ • (‖a₂‖⁻¹ • a₂) := by rw [smul_smul, mul_inv_cancel₀ h2_pos.ne', one_smul]
        _ = ‖a₂‖ • (‖a₁‖⁻¹ • a₁) := by rw [hdir]
        _ = (‖a₂‖ * ‖a₁‖⁻¹) • a₁ := by rw [smul_smul]
    obtain ⟨x₁, hx₁K, hx₁a₁, _⟩ := relintFacet_nonempty (Nat.succ_pos m) ha₁
    obtain ⟨x₂, hx₂K, hx₂a₂, _⟩ := relintFacet_nonempty (Nat.succ_pos m) ha₂
    have hle1 : ‖a₂‖ * ‖a₁‖⁻¹ ≤ 1 := by
      have h := (mem_convexHull_iff_facetNormals h0 x₁).mp hx₁K a₂ ha₂
      rw [ha₂_eq, real_inner_smul_left, hx₁a₁, mul_one] at h; exact h
    have hle2 : 1 ≤ ‖a₂‖ * ‖a₁‖⁻¹ := by
      have h := (mem_convexHull_iff_facetNormals h0 x₂).mp hx₂K a₁ ha₁
      rw [ha₂_eq, real_inner_smul_left] at hx₂a₂
      have hpos : 0 < ‖a₂‖ * ‖a₁‖⁻¹ := by positivity
      nlinarith
    rw [ha₂_eq, le_antisymm hle1 hle2, one_smul]
  have hopp_invol : ∀ a ∈ H, opp (opp a) = a := fun a ha =>
    hunit_inj _ (hopp_mem _ (hopp_mem a ha)) a ha (by rw [hopp_dir _ (hopp_mem a ha), hopp_dir a ha, neg_neg])
  have hsum_r_vol : (∑ a ∈ H, (volume (radialPyr S a)).toReal * (‖a‖ * ‖opp a‖⁻¹)) = (volume K).toReal := by
    have h1 : (∑ a ∈ H, (volume (radialPyr S a)).toReal * (‖a‖ * ‖opp a‖⁻¹)) =
        ∑ a ∈ H, (volume (radialPyr S (opp a))).toReal :=
      Finset.sum_congr rfl fun a ha => hopp_vol a ha
    rw [h1]
    have hbij : (∑ a ∈ H, (volume (radialPyr S (opp a))).toReal) = ∑ a ∈ H, (volume (radialPyr S a)).toReal :=
      Finset.sum_bij (fun a _ => opp a) (fun a ha => hopp_mem a ha)
        (fun a₁ ha₁ a₂ ha₂ heq => by rw [← hopp_invol a₁ ha₁, ← hopp_invol a₂ ha₂, heq])
        (fun b hb => ⟨opp b, hopp_mem b hb, hopp_invol b hb⟩) (fun _ _ => rfl)
    rw [hbij, hvol_K_sum, ENNReal.toReal_sum fun a _ =>
      ((measure_mono (fun _ hx => hx.1)).trans_lt hK_comp.isBounded.measure_lt_top).ne]
  set rmax : ℝ := H.sup' hH_nonempty (fun a => ‖a‖ * ‖opp a‖⁻¹)
  have hrmax_nonneg : 0 ≤ rmax :=
    le_trans (by positivity) (Finset.le_sup' (fun a => ‖a‖ * ‖opp a‖⁻¹) hH_nonempty.choose_spec)
  set Cconst : ℝ := (((m + 1 : ℕ) : ℝ) ^ 2 * (1 + rmax) ^ (m + 1) * rmax ^ 2) * (volume K).toReal
  have hC_nonneg : 0 ≤ Cconst := by positivity
  refine centrally_symmetric_of_minkowski_quad_bound hK_comp hK_conv h0 hC_nonneg fun ε hε => ?_
  let Pε : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    { x | ∀ a ∈ H, ⟪a, x⟫ ≤ 1 + ε * (‖a‖ * ‖opp a‖⁻¹) }
  have hsub1 : K + ε • (-K) ⊆ Pε := by
    rintro _ ⟨x, hxK, _, ⟨y, hyK, rfl⟩, rfl⟩ a haH
    have h1 : ⟪a, x⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 x).mp hxK a haH
    have hy' : -y ∈ K := by simpa using hyK
    have h2 : ⟪a, y⟫ ≤ ‖a‖ * ‖opp a‖⁻¹ := by
      simpa [inner_neg_left, inner_neg_right] using hopp_le a haH (-y) hy'
    rw [inner_add_right, inner_smul_right]; nlinarith [hε.1]
  have hsub2 : Pε ⊆ K ∪ ⋃ a ∈ H, ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) • radialPyr S a) \ radialPyr S a := by
    intro x hxP
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · right
      obtain ⟨a, haH, hamax⟩ := Finset.exists_max_image H (fun a => ⟪a, x⟫) hH_nonempty
      refine Set.mem_iUnion₂.mpr ⟨a, haH, ?_, fun hxPyr => hxK hxPyr.1⟩
      set lam : ℝ := 1 + ε * (‖a‖ * ‖opp a‖⁻¹)
      have hlam_pos : 0 < lam := by
        dsimp only [lam]
        linarith [mul_nonneg hε.1.le (mul_nonneg (norm_nonneg a) (inv_nonneg.mpr (norm_nonneg (opp a))))]
      refine ⟨lam⁻¹ • x, ⟨?_, ?_⟩, by change lam • (lam⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]⟩
      · rw [mem_convexHull_iff_facetNormals h0]
        intro a' ha'; rw [inner_smul_right]
        calc lam⁻¹ * ⟪a', x⟫ ≤ lam⁻¹ * lam := mul_le_mul_of_nonneg_left ((hamax a' ha').trans (hxP a haH)) (inv_nonneg.mpr hlam_pos.le)
          _ = 1 := inv_mul_cancel₀ hlam_pos.ne'
      · intro a' ha'; rw [inner_smul_right, inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hamax a' ha') (inv_nonneg.mpr hlam_pos.le)
  have hfrust_vol : ∀ a ∈ H,
      volume (((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) • radialPyr S a) \ radialPyr S a) =
        ENNReal.ofReal ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) - 1) * volume (radialPyr S a) := by
    intro a haH
    set lam : ℝ := 1 + ε * (‖a‖ * ‖opp a‖⁻¹)
    have hlam_ge1 : 1 ≤ lam := by
      dsimp only [lam]
      linarith [mul_nonneg hε.1.le (mul_nonneg (norm_nonneg a) (inv_nonneg.mpr (norm_nonneg (opp a))))]
    have hPyr_sub : radialPyr S a ⊆ lam • radialPyr S a := by
      intro x hx
      refine ⟨lam⁻¹ • x, ⟨?_, ?_⟩, by change lam • (lam⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ (by linarith : lam ≠ 0), one_smul]⟩
      · have h1 : lam⁻¹ • x = (1 - lam⁻¹) • (0 : EuclideanSpace ℝ (Fin (m + 1))) + lam⁻¹ • x := by simp
        rw [h1]
        exact hK_conv (interior_subset h0) hx.1 (by linarith [inv_le_one_of_one_le₀ hlam_ge1])
          (inv_nonneg.mpr (by linarith)) (by ring)
      · intro a' ha'; rw [inner_smul_right, inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hx.2 a' ha') (inv_nonneg.mpr (by linarith))
    have hPyr_fin : volume (radialPyr S a) < ⊤ :=
      (measure_mono (fun _ hx => hx.1)).trans_lt hK_comp.isBounded.measure_lt_top
    rw [measure_sdiff hPyr_sub (hPyr_closed a haH).nullMeasurableSet hPyr_fin.ne,
      Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos (by linarith : 0 < lam) _)]
    calc ENNReal.ofReal (lam ^ (m + 1)) * volume (radialPyr S a) - volume (radialPyr S a)
        = ENNReal.ofReal (lam ^ (m + 1)) * volume (radialPyr S a) - ENNReal.ofReal 1 * volume (radialPyr S a) := by simp
      _ = (ENNReal.ofReal (lam ^ (m + 1)) - ENNReal.ofReal 1) * volume (radialPyr S a) :=
          (ENNReal.sub_mul (fun _ _ => hPyr_fin.ne)).symm
      _ = ENNReal.ofReal (lam ^ (m + 1) - 1) * volume (radialPyr S a) := by rw [ENNReal.ofReal_sub _ zero_le_one]
  have hvol_Pε_le : volume Pε ≤
      volume K + ∑ a ∈ H, ENNReal.ofReal ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) - 1) * volume (radialPyr S a) := by
    calc volume Pε
        ≤ volume (K ∪ ⋃ a ∈ H, ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) • radialPyr S a) \ radialPyr S a) := measure_mono hsub2
      _ ≤ volume K + volume (⋃ a ∈ H, ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) • radialPyr S a) \ radialPyr S a) := measure_union_le _ _
      _ ≤ volume K + ∑ a ∈ H, volume (((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) • radialPyr S a) \ radialPyr S a) :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ = volume K + ∑ a ∈ H, ENNReal.ofReal ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) - 1) * volume (radialPyr S a) := by
          congr 1; exact Finset.sum_congr rfl hfrust_vol
  have hfin_rhs : volume K + ∑ a ∈ H,
      ENNReal.ofReal ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) - 1) * volume (radialPyr S a) ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨hK_comp.isBounded.measure_lt_top.ne, ne_of_lt (ENNReal.sum_lt_top.mpr fun a _ => ?_)⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (fun _ hx => hx.1)).trans_lt hK_comp.isBounded.measure_lt_top)
  have htoReal := ENNReal.toReal_mono hfin_rhs ((measure_mono hsub1).trans hvol_Pε_le)
  rw [ENNReal.toReal_add hK_comp.isBounded.measure_lt_top.ne
    (ne_of_lt (ENNReal.sum_lt_top.mpr fun a _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono (fun _ hx => hx.1)).trans_lt hK_comp.isBounded.measure_lt_top))),
    ENNReal.toReal_sum fun a _ => (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (fun _ hx => hx.1)).trans_lt hK_comp.isBounded.measure_lt_top)).ne] at htoReal
  have hsum_le : ∑ a ∈ H,
      (ENNReal.ofReal ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) - 1) * volume (radialPyr S a)).toReal ≤
      ((m + 1 : ℕ) : ℝ) * ε * (volume K).toReal + Cconst * ε ^ 2 := by
    calc ∑ a ∈ H, (ENNReal.ofReal ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) - 1) * volume (radialPyr S a)).toReal
        = ∑ a ∈ H, ((1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) - 1) * (volume (radialPyr S a)).toReal := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hlam_ge1 : 1 ≤ 1 + ε * (‖a‖ * ‖opp a‖⁻¹) := by
            linarith [mul_nonneg hε.1.le (mul_nonneg (norm_nonneg a) (inv_nonneg.mpr (norm_nonneg (opp a))))]
          have hge1 : (1 : ℝ) ≤ (1 + ε * (‖a‖ * ‖opp a‖⁻¹)) ^ (m + 1) := one_le_pow₀ hlam_ge1
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      _ ≤ ∑ a ∈ H, (((m + 1 : ℕ) : ℝ) * (ε * (‖a‖ * ‖opp a‖⁻¹)) +
            ((m + 1 : ℕ) : ℝ) ^ 2 * (1 + rmax) ^ (m + 1) * rmax ^ 2 * ε ^ 2) *
            (volume (radialPyr S a)).toReal := by
          refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          have hra_le : ‖a‖ * ‖opp a‖⁻¹ ≤ rmax := Finset.le_sup' (fun b => ‖b‖ * ‖opp b‖⁻¹) ha
          have hx_le : ε * (‖a‖ * ‖opp a‖⁻¹) ≤ rmax := by nlinarith [hε.1, hε.2, hra_le, hrmax_nonneg]
          have hq := pow_one_add_le_quad hrmax_nonneg (m + 1)
            (mul_nonneg hε.1.le (by positivity)) hx_le
          have hsq_le : (ε * (‖a‖ * ‖opp a‖⁻¹)) ^ 2 ≤ rmax ^ 2 * ε ^ 2 := by
            rw [mul_pow, mul_comm (rmax ^ 2)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hra_le 2) (sq_nonneg ε)
          have hc_pos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (1 + rmax) ^ (m + 1) := by positivity
          nlinarith
      _ = ((m + 1 : ℕ) : ℝ) * ε * (∑ a ∈ H, (volume (radialPyr S a)).toReal * (‖a‖ * ‖opp a‖⁻¹)) +
            ((m + 1 : ℕ) : ℝ) ^ 2 * (1 + rmax) ^ (m + 1) * rmax ^ 2 * ε ^ 2 *
              (∑ a ∈ H, (volume (radialPyr S a)).toReal) := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ((m + 1 : ℕ) : ℝ) * ε * (volume K).toReal + Cconst * ε ^ 2 := by
          have hsum_v : (∑ a ∈ H, (volume (radialPyr S a)).toReal) = (volume K).toReal := by
            rw [← ENNReal.toReal_sum fun a _ =>
              ((measure_mono (fun _ hx => hx.1)).trans_lt hK_comp.isBounded.measure_lt_top).ne, ← hvol_K_sum]
          rw [hsum_r_vol, hsum_v]
          dsimp only [Cconst]; ring
  linarith

/-- Uniqueness of the center of symmetry of a nonempty bounded set. -/
lemma center_unique_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set E} (hF_ne : F.Nonempty) (hF_bdd : Bornology.IsBounded F)
    {c₁ c₂ : E} (h1 : ∀ x ∈ F, 2 • c₁ - x ∈ F) (h2 : ∀ x ∈ F, 2 • c₂ - x ∈ F) : c₁ = c₂ := by
  obtain ⟨x₀, hx₀⟩ := hF_ne
  obtain ⟨R, hR⟩ := hF_bdd.subset_closedBall 0
  have hstep : ∀ n : ℕ, x₀ + (2 * (n : ℝ)) • (c₂ - c₁) ∈ F := by
    intro n
    induction n with
    | zero => simpa using hx₀
    | succ n ih =>
        have hmem := h2 _ (h1 _ ih)
        have heq : 2 • c₂ - (2 • c₁ - (x₀ + (2 * (n : ℝ)) • (c₂ - c₁))) =
            x₀ + (2 * ((n + 1 : ℕ) : ℝ)) • (c₂ - c₁) := by
          rw [two_smul, two_smul, Nat.cast_add, Nat.cast_one]; module
        rwa [heq] at hmem
  by_contra hne
  have hpos : 0 < ‖c₂ - c₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖x₀‖ + 1) / (2 * ‖c₂ - c₁‖))
  have hm := hR (hstep n)
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  have htri : ‖(2 * (n : ℝ)) • (c₂ - c₁)‖ ≤ R + ‖x₀‖ := by
    have h1 := norm_sub_le (x₀ + (2 * (n : ℝ)) • (c₂ - c₁)) x₀
    have heq : x₀ + (2 * (n : ℝ)) • (c₂ - c₁) - x₀ = (2 * (n : ℝ)) • (c₂ - c₁) := by abel
    rw [heq] at h1
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at htri
  have hgt : R + ‖x₀‖ + 1 < 2 * (n : ℝ) * ‖c₂ - c₁‖ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * ‖c₂ - c₁‖)).mp hn
    linarith
  linarith

/-- Every `x ∈ relintFacet S u` of a centered parallelohedron is touched by a tile `v +ᵥ P`
(`v ∈ lattice b`) with `⟪u, v⟫ = 2`. -/
lemma exists_touching_lattice_vec_on_relintFacet {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ facetNormals S)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ relintFacet S u) :
    ∃ v ∈ lattice b, ⟪u, v⟫ = 2 ∧ x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hu_ne : u ≠ 0 := facetNormal_ne_zero hd hu
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall 0
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n => x + (1 / ((n : ℝ) + 1)) • u
  have hseq_not_P : ∀ n : ℕ, seq n ∉ P := fun n hmem => by
    have hle : ⟪u, seq n⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hmem u hu
    dsimp only [seq] at hle
    rw [inner_add_right, inner_smul_right, hx.2.1, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < 1 / ((n : ℝ) + 1) * ‖u‖ ^ 2 := by positivity
    linarith
  let pick : ℕ → EuclideanSpace ℝ (Fin d) := fun n => (hcov (seq n)).choose
  have hpick_L : ∀ n, pick n ∈ lattice b := fun n => (hcov (seq n)).choose_spec.1
  have hpick_P : ∀ n, seq n - pick n ∈ P := fun n => (hcov (seq n)).choose_spec.2
  have hpick_ne0 : ∀ n, pick n ≠ 0 := fun n h0v => by
    have hm := hpick_P n; rw [h0v, sub_zero] at hm; exact hseq_not_P n hm
  have hpick_bdd : ∀ n, ‖pick n‖ ≤ ‖x‖ + ‖u‖ + R := fun n => by
    have h1 : ‖seq n - pick n‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hpick_P n)
    have h2 : ‖seq n‖ ≤ ‖x‖ + ‖u‖ := by
      dsimp only [seq]
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      calc ‖x + (1 / ((n : ℝ) + 1)) • u‖ ≤ ‖x‖ + ‖(1 / ((n : ℝ) + 1)) • u‖ := norm_add_le _ _
        _ = ‖x‖ + (1 / ((n : ℝ) + 1)) * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ ‖x‖ + 1 * ‖u‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv (norm_nonneg u))
        _ = ‖x‖ + ‖u‖ := by rw [one_mul]
    have h3 : pick n = seq n - (seq n - pick n) := by abel
    rw [h3]; linarith [norm_sub_le (seq n) (seq n - pick n)]
  let Lfin : Finset (EuclideanSpace ℝ (Fin d)) :=
    (finite_lattice_inter_closedBall b (‖x‖ + ‖u‖ + R)).toFinset
  have hpick_fin : ∀ n, pick n ∈ Lfin := fun n =>
    (Set.Finite.mem_toFinset _).mpr ⟨hpick_L n, hpick_bdd n⟩
  have hinf : ∃ v ∈ Lfin, ∀ N : ℕ, ∃ n ≥ N, pick n = v := by
    by_contra hall; push Not at hall
    let Nmax : ℕ := Lfin.sup fun v => if h : v ∈ Lfin then (hall v h).choose else 0
    have hlt := hpick_fin Nmax
    have hbound : (hall (pick Nmax) hlt).choose ≤ Nmax := by
      have := Finset.le_sup (f := fun v => if h : v ∈ Lfin then (hall v h).choose else 0) hlt
      simpa [hlt] using this
    exact (hall (pick Nmax) hlt).choose_spec Nmax hbound rfl
  obtain ⟨v, hv_fin, hv_inf⟩ := hinf
  have hv_L : v ∈ lattice b := ((Set.Finite.mem_toFinset _).mp hv_fin).1
  have hv_ne0 : v ≠ 0 := by
    obtain ⟨n, _, hn⟩ := hv_inf 0; rw [← hn]; exact hpick_ne0 n
  have hxv_P : x - v ∈ P := by
    rw [← hP_comp.isClosed.closure_eq, Metric.mem_closure_iff]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (‖u‖ / r)
    obtain ⟨n, hnN, hn⟩ := hv_inf N
    refine ⟨seq n - v, hn ▸ hpick_P n, ?_⟩
    rw [dist_eq_norm, show x - v - (seq n - v) = -((1 / ((n : ℝ) + 1)) • u) by dsimp only [seq]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
    have h1 : ‖u‖ / r < (n : ℝ) + 1 := by linarith
    have h2 : ‖u‖ < ((n : ℝ) + 1) * r := (div_lt_iff₀ hr).mp h1
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith
  have hneg_u : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
  have huv_le2 : ⟪u, v⟫ ≤ 2 := by
    have h1 : ⟪-u, x - v⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hxv_P (-u) hneg_u
    rw [inner_neg_left, inner_sub_right, hx.2.1] at h1
    linarith
  have huv_eq2 : ⟪u, v⟫ = 2 := by
    refine le_antisymm huv_le2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨yneg, hyneg_P, hyneg_u, _⟩ := relintFacet_nonempty hd hneg_u
    have hyneg_u' : ⟪u, yneg⟫ = -1 := by rw [inner_neg_left] at hyneg_u; linarith
    have huxv_gt : -1 < ⟪u, x - v⟫ := by rw [inner_sub_right, hx.2.1]; linarith
    set s : ℝ := min (1 / 2) ((⟪u, x - v⟫ + 1) / 2)
    have hs0 : 0 < s := lt_min (by norm_num) (by linarith)
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set z₀ : EuclideanSpace ℝ (Fin d) := (1 - s) • yneg + s • (0 : EuclideanSpace ℝ (Fin d))
    have hz₀_int : z₀ ∈ interior P :=
      hP_conv.openSegment_closure_interior_subset_interior (subset_closure hyneg_P) h0
        ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩
    have huz₀_lt : ⟪u, z₀⟫ < ⟪u, x - v⟫ := by
      dsimp only [z₀]; rw [inner_add_right, inner_smul_right, inner_smul_right, hyneg_u', inner_zero_right]
      have hs_le : s ≤ (⟪u, x - v⟫ + 1) / 2 := min_le_right _ _
      linarith
    -- For small `δ ∈ (0, 1)`, `w_δ := v + (1 - δ) • (x - v) + δ • z₀` lies in `int P ∩ (v +ᵥ int P)`!
    let Hother : Finset (EuclideanSpace ℝ (Fin d)) := (facetNormals S).erase u
    have hgap : ∃ η > 0, ∀ u' ∈ Hother, ⟪u', x⟫ ≤ 1 - η := by
      by_cases hemp : Hother.Nonempty
      · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image Hother (fun u' => 1 - ⟪u', x⟫) hemp
        refine ⟨1 - ⟪u₀, x⟫, by linarith [hx.2.2 u₀ (Finset.mem_erase.mp hu₀).2 (Finset.mem_erase.mp hu₀).1],
          fun u' hu' => by linarith [hmin u' hu']⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ⟨1, one_pos, fun u' hu' => by rw [hemp] at hu'; exact (Finset.notMem_empty _ hu').elim⟩
    obtain ⟨η, hη, hgap⟩ := hgap
    set M_diff : ℝ := (facetNormals S).sup' ⟨u, hu⟩ (fun u' => |⟪u', z₀ - (x - v)⟫|) + 1
    have hM_pos : 0 < M_diff := by
      have : 0 ≤ (facetNormals S).sup' ⟨u, hu⟩ (fun u' => |⟪u', z₀ - (x - v)⟫|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun u' => |⟪u', z₀ - (x - v)⟫|) hu)
      linarith
    set δ : ℝ := min (1 / 2) (η / (2 * M_diff))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη (by positivity))
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set q : EuclideanSpace ℝ (Fin d) := (1 - δ) • (x - v) + δ • z₀
    have hq_int : q ∈ interior P :=
      hP_conv.openSegment_closure_interior_subset_interior (subset_closure hxv_P) hz₀_int
        ⟨1 - δ, δ, by linarith, hδ0, by ring, rfl⟩
    have hvq_eq : v + q = x + δ • (z₀ - (x - v)) := by dsimp only [q]; module
    have hvq_int : v + q ∈ interior P := by
      rw [mem_interior_convexHull_iff_facetNormals hd h0]
      intro u' hu'
      rw [hvq_eq, inner_add_right, inner_smul_right]
      by_cases heq : u' = u
      · rw [heq, hx.2.1, inner_sub_right]; nlinarith [hδ0, huz₀_lt]
      · have hu'_oth : u' ∈ Hother := Finset.mem_erase.mpr ⟨heq, hu'⟩
        have hle_M : ⟪u', z₀ - (x - v)⟫ ≤ M_diff :=
          (le_abs_self _).trans ((Finset.le_sup' (fun w => |⟪w, z₀ - (x - v)⟫|) hu').trans (by linarith))
        have hδ_le : δ ≤ η / (2 * M_diff) := min_le_right _ _
        have hprod : δ * ⟪u', z₀ - (x - v)⟫ ≤ η / 2 := by
          calc δ * ⟪u', z₀ - (x - v)⟫ ≤ δ * M_diff := mul_le_mul_of_nonneg_left hle_M hδ0.le
            _ ≤ (η / (2 * M_diff)) * M_diff := mul_le_mul_of_nonneg_right hδ_le hM_pos.le
            _ = η / 2 := by field_simp [hM_pos.ne']
        linarith [hgap u' hu'_oth]
    have h0L : (0 : EuclideanSpace ℝ (Fin d)) ∈ lattice b := Submodule.zero_mem _
    exact Set.disjoint_left.mp (hdisj 0 h0L v hv_L hv_ne0.symm)
      ⟨v + q, hvq_int, by simp⟩ ⟨q, hq_int, rfl⟩
  exact ⟨v, hv_L, huv_eq2, hxv_P⟩

/-- Isometric affine chart `(ι, π)` between `ℝ^(k+1)` and the hyperplane `{x ∈ ℝ^(k+2) | ⟪u, x⟫ = 1}`. -/
lemma exists_hyperplane_chart {k : ℕ} {u : EuclideanSpace ℝ (Fin (k + 2))} (hu_ne : u ≠ 0) :
    ∃ (ι : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 2)))
      (π : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))),
      (∀ z, ⟪u, ι z⟫ = 1) ∧
      (∀ z, π (ι z) = z) ∧
      (∀ x, ⟪u, x⟫ = 1 → ι (π x) = x) ∧
      (∀ z₁ z₂, dist (ι z₁) (ι z₂) = dist z₁ z₂) ∧
      Continuous ι ∧
      (∀ z₁ z₂ (a b : ℝ), a + b = 1 → ι (a • z₁ + b • z₂) = a • ι z₁ + b • ι z₂) ∧
      (∀ z₁ z₂, ι (2 • z₁ - z₂) = 2 • ι z₁ - ι z₂) ∧
      (∀ u' : EuclideanSpace ℝ (Fin (k + 2)), π u' = 0 →
        u' = (⟪u, u'⟫ / ‖u‖ ^ 2) • u) ∧
      (∀ (u' : EuclideanSpace ℝ (Fin (k + 2))) (z : EuclideanSpace ℝ (Fin (k + 1))) (r : ℝ),
        ⟪u', ι (z + r • π u')⟫ = ⟪u', ι z⟫ + r * ‖π u'‖ ^ 2) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set νu : EuclideanSpace ℝ (Fin (k + 2)) := ‖u‖⁻¹ • u
  have hνu : ‖νu‖ = 1 := by
    dsimp only [νu]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have horth : Orthonormal ℝ
      (({(0 : Fin (k + 2))} : Set (Fin (k + 2))).domRestrict (fun _ : Fin (k + 2) => νu)) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj; subst hi; subst hj; simp [hνu]
  obtain ⟨e, he⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have he0 : e 0 = νu := he 0 (Set.mem_singleton _)
  set p₀ : EuclideanSpace ℝ (Fin (k + 2)) := (‖u‖ ^ 2)⁻¹ • u
  have hp₀_u : ⟪u, p₀⟫ = 1 := by
    dsimp only [p₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 hu_pos.ne')]
  let L_u : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    { toFun := fun z => ∑ j : Fin (k + 1), z j • e j.succ
      map_add' := fun z₁ z₂ => by
        change ∑ j : Fin (k + 1), (z₁ j + z₂ j) • e j.succ =
          (∑ j : Fin (k + 1), z₁ j • e j.succ) + ∑ j : Fin (k + 1), z₂ j • e j.succ
        simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        change ∑ j : Fin (k + 1), (r * z j) • e j.succ = r • ∑ j : Fin (k + 1), z j • e j.succ
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [smul_smul] }
  let π : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    { toFun := fun x => (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).symm fun j => ⟪e j.succ, x⟫
      map_add' := fun x y => by ext j; simp [inner_add_right]
      map_smul' := fun r x => by ext j; simp [inner_smul_right] }
  have hL_orth_u : ∀ z, ⟪u, L_u z⟫ = 0 := fun z => by
    change ⟪u, ∑ j : Fin (k + 1), z j • e j.succ⟫ = 0
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right]
    have h1 : ⟪e 0, e j.succ⟫ = 0 := e.orthonormal.2 (Fin.succ_ne_zero j).symm
    rw [he0] at h1; dsimp only [νu] at h1; rw [real_inner_smul_left] at h1
    have h2 : ⟪u, e j.succ⟫ = 0 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hu_pos.ne')
    rw [h2, mul_zero]
  have hL_norm : ∀ z, ‖L_u z‖ = ‖z‖ := fun z => by
    have hsq : ‖L_u z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      change ⟪∑ j : Fin (k + 1), z j • e j.succ, ∑ j : Fin (k + 1), z j • e j.succ⟫ = ∑ i, ‖z i‖ ^ 2
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j.succ,
          one_pow, mul_one, Real.norm_eq_abs, sq_abs, sq]
      · intro j' _ hne
        rw [real_inner_smul_left, inner_smul_right, e.orthonormal.2 (Fin.succ_injective _ |>.ne hne.symm),
          mul_zero, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    nlinarith [norm_nonneg (L_u z), norm_nonneg z]
  have hπL : ∀ z, π (L_u z) = z := fun z => by
    ext j; change ⟪e j.succ, ∑ i : Fin (k + 1), z i • e i.succ⟫ = z j
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j.succ, one_pow, mul_one]
    · intro i _ hne
      rw [inner_smul_right, e.orthonormal.2 (Fin.succ_injective _ |>.ne hne.symm), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ j)).elim
  have hπp₀ : π p₀ = 0 := by
    ext j; change ⟪e j.succ, (‖u‖ ^ 2)⁻¹ • u⟫ = 0
    rw [inner_smul_right]
    have h1 : ⟪e j.succ, e 0⟫ = 0 := e.orthonormal.2 (Fin.succ_ne_zero j)
    rw [he0] at h1; dsimp only [νu] at h1; rw [inner_smul_right] at h1
    have h2 : ⟪e j.succ, u⟫ = 0 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hu_pos.ne')
    rw [h2, mul_zero]
  let ι : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 2)) := fun z => p₀ + L_u z
  refine ⟨ι, π,
    fun z => by dsimp only [ι]; rw [inner_add_right, hp₀_u, hL_orth_u, add_zero],
    fun z => by dsimp only [ι]; rw [map_add, hπp₀, zero_add, hπL],
    fun x hux => ?_,
    fun z₁ z₂ => by
      rw [dist_eq_norm, dist_eq_norm, show ι z₁ - ι z₂ = L_u (z₁ - z₂) by dsimp only [ι]; rw [map_sub]; abel, hL_norm],
    continuous_const.add L_u.toContinuousLinearMap.continuous,
    fun z₁ z₂ a b hab => by
      dsimp only [ι]; rw [map_add, map_smul, map_smul]
      calc p₀ + (a • L_u z₁ + b • L_u z₂)
          = (a + b) • p₀ + (a • L_u z₁ + b • L_u z₂) := by rw [hab, one_smul]
        _ = a • (p₀ + L_u z₁) + b • (p₀ + L_u z₂) := by module,
    fun z₁ z₂ => by
      dsimp only [ι]; rw [two_smul, two_smul, map_sub, map_add]; abel,
    fun u' hu'0 => ?_,
    fun u' z r => ?_⟩
  · have hrep := e.sum_repr' x
    rw [Fin.sum_univ_succ] at hrep
    have h0term : ⟪e 0, x⟫ • e 0 = p₀ := by
      rw [he0]; dsimp only [νu, p₀]
      rw [real_inner_smul_left, hux, mul_one, smul_smul, ← mul_inv, sq]
    rw [h0term] at hrep
    exact hrep
  · have hrep := e.sum_repr' u'
    rw [Fin.sum_univ_succ, he0] at hrep
    have hrest : ∑ j : Fin (k + 1), ⟪e j.succ, u'⟫ • e j.succ = 0 := Finset.sum_eq_zero fun j _ => by
      have hj : (π u') j = 0 := by rw [hu'0]; rfl
      change ⟪e j.succ, u'⟫ = 0 at hj
      rw [hj, zero_smul]
    rw [hrest, add_zero] at hrep
    conv_lhs => rw [← hrep]
    dsimp only [νu]
    rw [real_inner_smul_left, smul_smul]
    congr 1; field_simp [hu_pos.ne']
  · have hdiff : ι (z + r • π u') = ι z + r • L_u (π u') := by
      dsimp only [ι]; rw [map_add, map_smul]; abel
    rw [hdiff, inner_add_right, inner_smul_right]
    congr 2
    change ⟪u', ∑ j : Fin (k + 1), (π u') j • e j.succ⟫ = ‖π u'‖ ^ 2
    rw [inner_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm (e j.succ) u']
    change ⟪e j.succ, u'⟫ * ⟪e j.succ, u'⟫ = ‖⟪e j.succ, u'⟫‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, sq]

/-- Every facet of a centered parallelohedron in dimension `d ≥ 2` is centrally symmetric around
a unique point `c ∈ relintFacet S u`. -/
theorem parallelohedron_facets_centrally_symmetric {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))))
    {u : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ facetNormals S) :
    ∃ c ∈ relintFacet S u,
      ∀ x ∈ facet (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) u,
        2 • c - x ∈ facet (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) u := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_symm : ∀ x ∈ P, -x ∈ P := by
    intro x hx
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u' hu'
    have h1 := hx (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
    simpa [inner_neg_left, inner_neg_right] using h1
  have hu_ne : u ≠ 0 := facetNormal_ne_zero (Nat.succ_pos _) hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  obtain ⟨ι, π, hι_u, hπι, hιπ, hι_dist, hι_cont, hι_aff, hι_refl_pt, hπ_ker, hι_step⟩ :=
    exists_hyperplane_chart hu_ne
  let S_u : Finset (EuclideanSpace ℝ (Fin (k + 1))) := (S.filter (fun s => ⟪u, s⟫ = 1)).image π
  set K_u : Set (EuclideanSpace ℝ (Fin (k + 1))) := convexHull ℝ (S_u : Set (EuclideanSpace ℝ (Fin (k + 1))))
  have hKu_eq : K_u = ι ⁻¹' (facet P u) := by
    have himg : ι '' K_u = facet P u := by
      rw [facet_eq_convexHull_tight (mem_facetNormals.mp hu).1]
      have haff : ∀ A : Set (EuclideanSpace ℝ (Fin (k + 1))),
          ι '' convexHull ℝ A = convexHull ℝ (ι '' A) := fun A => by
        refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          have hsub : A ⊆ ι ⁻¹' convexHull ℝ (ι '' A) := fun a ha => subset_convexHull ℝ _ ⟨a, ha, rfl⟩
          have hconv : Convex ℝ (ι ⁻¹' convexHull ℝ (ι '' A)) := fun z₁ hz₁ z₂ hz₂ a b ha hb hab => by
            change ι (a • z₁ + b • z₂) ∈ convexHull ℝ (ι '' A)
            rw [hι_aff z₁ z₂ a b hab]
            exact convex_convexHull ℝ _ hz₁ hz₂ ha hb hab
          exact convexHull_min hsub hconv hz
        · refine convexHull_min (Set.image_mono (subset_convexHull ℝ _)) ?_
          rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
          exact ⟨a • z₁ + b • z₂, convex_convexHull ℝ _ hz₁ hz₂ ha hb hab, hι_aff z₁ z₂ a b hab⟩
      rw [show K_u = convexHull ℝ (S_u : Set _) from rfl, haff]
      congr 1
      ext x; simp only [Set.mem_image, Finset.mem_coe, S_u, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨s, ⟨hsS, hsu⟩, rfl⟩, rfl⟩; rw [hιπ s hsu]; exact ⟨hsS, hsu⟩
      · rintro ⟨hsS, hsu⟩; exact ⟨π x, ⟨x, ⟨hsS, hsu⟩, rfl⟩, hιπ x hsu⟩
    ext z; rw [Set.mem_preimage, ← himg]
    refine ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, hwz⟩ => ?_⟩
    have hw_eq : w = z := by rw [← hπι w, hwz, hπι]
    exact hw_eq ▸ hw
  have hKu_comp : IsCompact K_u := S_u.finite_toSet.isCompact_convexHull ℝ
  have hKu_conv : Convex ℝ K_u := convex_convexHull ℝ _
  have hKu_int_eq : interior K_u = ι ⁻¹' (relintFacet S u) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      have hzK : z ∈ K_u := interior_subset hz
      have hιzF : ι z ∈ facet P u := by rwa [hKu_eq] at hzK
      refine ⟨hιzF.1, hιzF.2, fun u' hu' hne => ?_⟩
      have hle : ⟪u', ι z⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hιzF.1 u' hu'
      refine lt_of_le_of_ne hle fun heq => hne ?_
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
      have hπu'_zero : π u' = 0 := by
        by_contra hne0
        have hpos : 0 < ‖π u'‖ := norm_pos_iff.mpr hne0
        set z' : EuclideanSpace ℝ (Fin (k + 1)) := z + (r / (2 * ‖π u'‖)) • π u'
        have hz'K : z' ∈ K_u := interior_subset (hball (by
          rw [Metric.mem_ball, dist_eq_norm, show z' - z = (r / (2 * ‖π u'‖)) • π u' by dsimp only [z']; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
          field_simp [hpos.ne']; linarith))
        have hιz'P : ι z' ∈ P := (by rwa [hKu_eq] at hz'K : ι z' ∈ facet P u).1
        have hle' : ⟪u', ι z'⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hιz'P u' hu'
        have hstep := hι_step u' z (r / (2 * ‖π u'‖))
        have hpos2 : 0 < r / (2 * ‖π u'‖) * ‖π u'‖ ^ 2 := by positivity
        dsimp only [z'] at hle'
        linarith
      have hu'_par := hπ_ker u' hπu'_zero
      have h1 : ⟪u', ι z⟫ = ⟪u, u'⟫ / ‖u‖ ^ 2 := by
        conv_lhs => rw [hu'_par]
        rw [real_inner_smul_left, hι_u, mul_one]
      have hsc : ⟪u, u'⟫ / ‖u‖ ^ 2 = 1 := by linarith
      rw [hu'_par, hsc, one_smul]
    · intro z hz
      let Hother : Finset (EuclideanSpace ℝ (Fin (k + 2))) := (facetNormals S).erase u
      have hgap : ∃ δ > 0, ∀ u' ∈ Hother, ⟪u', ι z⟫ ≤ 1 - δ := by
        by_cases hemp : Hother.Nonempty
        · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image Hother (fun u' => 1 - ⟪u', ι z⟫) hemp
          refine ⟨1 - ⟪u₀, ι z⟫, by linarith [hz.2.2 u₀ (Finset.mem_erase.mp hu₀).2 (Finset.mem_erase.mp hu₀).1],
            fun u' hu' => by linarith [hmin u' hu']⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact ⟨1, one_pos, fun u' hu' => by rw [hemp] at hu'; exact (Finset.notMem_empty _ hu').elim⟩
      obtain ⟨δ, hδ, hgap⟩ := hgap
      set M_norm : ℝ := (facetNormals S).sup' ⟨u, hu⟩ (fun u' => ‖u'‖) + 1
      have hM_pos : 0 < M_norm := by
        have : 0 ≤ (facetNormals S).sup' ⟨u, hu⟩ (fun u' => ‖u'‖) :=
          le_trans (norm_nonneg _) (Finset.le_sup' (fun u' => ‖u'‖) hu)
        linarith
      refine mem_interior.mpr ⟨Metric.ball z (δ / (2 * M_norm)), fun w hw => ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (div_pos hδ (by positivity))⟩
      rw [hKu_eq]; refine ⟨?_, hι_u w⟩
      rw [mem_convexHull_iff_facetNormals h0]
      intro u' hu'
      by_cases heq : u' = u
      · rw [heq, hι_u]
      · have hu'_oth : u' ∈ Hother := Finset.mem_erase.mpr ⟨heq, hu'⟩
        have hdw : ‖ι w - ι z‖ < δ / (2 * M_norm) := by rw [← dist_eq_norm, hι_dist]; exact hw
        have hinner : ⟪u', ι w - ι z⟫ ≤ ‖u'‖ * ‖ι w - ι z‖ := real_inner_le_norm _ _
        have hu'_le : ‖u'‖ ≤ M_norm := (Finset.le_sup' (fun w' => ‖w'‖) hu').trans (by linarith)
        have hprod : ‖u'‖ * ‖ι w - ι z‖ ≤ δ / 2 := by
          calc ‖u'‖ * ‖ι w - ι z‖ ≤ M_norm * (δ / (2 * M_norm)) :=
                mul_le_mul hu'_le hdw.le (norm_nonneg _) hM_pos.le
            _ = δ / 2 := by field_simp [hM_pos.ne']
        rw [inner_sub_right] at hinner
        linarith [hgap u' hu'_oth]
  obtain ⟨x₀, hx₀⟩ := relintFacet_nonempty (Nat.succ_pos _) hu
  set z₀ : EuclideanSpace ℝ (Fin (k + 1)) := π x₀
  have hz₀_int : z₀ ∈ interior K_u := by
    rw [hKu_int_eq]; change ι (π x₀) ∈ relintFacet S u; rwa [hιπ x₀ hx₀.2.1]
  have hKu_cl : closure (interior K_u) = K_u := by
    rw [hKu_conv.closure_interior_eq_closure_of_nonempty_interior ⟨z₀, hz₀_int⟩, hKu_comp.isClosed.closure_eq]
  obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall 0
  let V_all : Finset (EuclideanSpace ℝ (Fin (k + 2))) :=
    ((finite_lattice_inter_closedBall b (2 * R + 1)).toFinset).filter (fun v => ⟪u, v⟫ = 2)
  let C : EuclideanSpace ℝ (Fin (k + 2)) → Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    fun v => ι ⁻¹' (facet P u ∩ ((fun x => v + x) '' P))
  let V_full : Finset (EuclideanSpace ℝ (Fin (k + 2))) :=
    V_all.filter (fun v => (interior (C v)).Nonempty)
  have hC_comp : ∀ v ∈ V_all, IsCompact (C v) := fun v _ => by
    have hcl : IsClosed (C v) :=
      (hP_comp.isClosed.inter (isClosed_eq (innerSL ℝ u).continuous continuous_const) |>.inter
        (hP_comp.image (continuous_const.add continuous_id)).isClosed).preimage hι_cont
    exact IsCompact.of_isClosed_subset hKu_comp hcl fun z hz => by rw [hKu_eq]; exact hz.1
  have hC_conv : ∀ v ∈ V_all, Convex ℝ (C v) := fun v _ z₁ hz₁ z₂ hz₂ a b ha hb hab => by
    change ι (a • z₁ + b • z₂) ∈ facet P u ∩ ((fun x => v + x) '' P)
    rw [hι_aff z₁ z₂ a b hab]
    refine ⟨⟨hP_conv hz₁.1.1 hz₂.1.1 ha hb hab, ?_⟩, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hz₁.1.2, hz₂.1.2]; linarith
    · rcases hz₁.2 with ⟨x₁, hx₁, h1⟩; rcases hz₂.2 with ⟨x₂, hx₂, h2⟩
      dsimp only at h1 h2
      refine ⟨a • x₁ + b • x₂, hP_conv hx₁ hx₂ ha hb hab, ?_⟩
      calc v + (a • x₁ + b • x₂) = (a + b) • v + (a • x₁ + b • x₂) := by rw [hab, one_smul]
        _ = a • (v + x₁) + b • (v + x₂) := by module
        _ = a • ι z₁ + b • ι z₂ := by rw [h1, h2]
  have hC_symm : ∀ v ∈ V_all, ∃ p : EuclideanSpace ℝ (Fin (k + 1)), ∀ z ∈ C v, 2 • p - z ∈ C v := by
    intro v hv
    have huv : ⟪u, v⟫ = 2 := (Finset.mem_filter.mp hv).2
    have hmid_u : ⟪u, (2⁻¹ : ℝ) • v⟫ = 1 := by rw [inner_smul_right, huv]; norm_num
    refine ⟨π ((2⁻¹ : ℝ) • v), fun z hz => ?_⟩
    have hι_refl : ι (2 • π ((2⁻¹ : ℝ) • v) - z) = v - ι z := by
      rw [hι_refl_pt, hιπ _ hmid_u]
      have h2 : 2 • ((2⁻¹ : ℝ) • v) = v := by rw [two_smul]; module
      rw [h2]
    change ι (2 • π ((2⁻¹ : ℝ) • v) - z) ∈ facet P u ∩ ((fun x => v + x) '' P)
    rw [hι_refl]
    rcases hz.2 with ⟨y, hyP, hvy⟩
    dsimp only at hvy
    have hvy_eq : v - ι z = -y := by rw [← hvy]; abel
    refine ⟨⟨by rw [hvy_eq]; exact hP_symm y hyP, by rw [inner_sub_right, huv, hz.1.2]; norm_num⟩,
      ⟨-ι z, hP_symm _ hz.1.1, (sub_eq_add_neg v (ι z)).symm⟩⟩
  have hC_cov : K_u = ⋃ v ∈ V_full, C v := by
    refine Set.Subset.antisymm ?_ ?_
    · have hcl_union : IsClosed (⋃ v ∈ V_full, C v) :=
        isClosed_biUnion_finset fun v hv => (hC_comp v (Finset.mem_filter.mp hv).1).isClosed
      rw [← hKu_cl]
      refine closure_minimal ?_ hcl_union
      intro z hz
      rw [← hcl_union.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let V_empty : Finset (EuclideanSpace ℝ (Fin (k + 2))) := V_all \ V_full
      have hopen : IsOpen (Metric.ball z ε ∩ interior K_u) := Metric.isOpen_ball.inter isOpen_interior
      have hne : (Metric.ball z ε ∩ interior K_u).Nonempty := ⟨z, Metric.mem_ball_self hε, hz⟩
      obtain ⟨w, ⟨hw_ball, hw_int⟩, hw_not⟩ := exists_mem_open_not_mem_finset_closed_empty_interior hopen hne V_empty C
        (fun v hv => (hC_comp v (Finset.mem_sdiff.mp hv).1).isClosed)
        (fun v hv => Set.not_nonempty_iff_eq_empty.mp fun hne' =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hne'⟩))
      have hιw_rel : ι w ∈ relintFacet S u := by rwa [hKu_int_eq] at hw_int
      obtain ⟨v, hvL, huv, hwv_P⟩ := exists_touching_lattice_vec_on_relintFacet (Nat.succ_pos _) hS_symm h0 b hcov hdisj hu hιw_rel
      have hv_norm : ‖v‖ ≤ 2 * R + 1 := by
        have h1 : ‖ι w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hιw_rel.1
        have h2 : ‖ι w - v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hwv_P
        have h3 : v = ι w - (ι w - v) := by abel
        rw [h3]; linarith [norm_sub_le (ι w) (ι w - v)]
      have hv_all : v ∈ V_all :=
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hvL, hv_norm⟩, huv⟩
      have hw_Cv : w ∈ C v := ⟨⟨hιw_rel.1, hιw_rel.2.1⟩, ⟨ι w - v, hwv_P, add_sub_cancel v (ι w)⟩⟩
      have hv_full : v ∈ V_full := by
        by_contra hnot
        exact hw_not v (Finset.mem_sdiff.mpr ⟨hv_all, hnot⟩) hw_Cv
      exact ⟨w, Set.mem_iUnion₂.mpr ⟨v, hv_full, hw_Cv⟩, by rwa [dist_comm]⟩
    · intro z hz
      obtain ⟨v, _, hzv⟩ := Set.mem_iUnion₂.mp hz
      rw [hKu_eq]; exact hzv.1
  have hC_disj : ∀ v₁ ∈ V_full, ∀ v₂ ∈ V_full, v₁ ≠ v₂ → Disjoint (interior (C v₁)) (interior (C v₂)) := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hcone_tile : ∀ v ∈ V_all, z ∈ interior (C v) →
        ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ι z + δ • u ∈ (fun x => v + x) '' interior P := by
      intro v hv hz_int
      have huv : ⟪u, v⟫ = 2 := (Finset.mem_filter.mp hv).2
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz_int)
      set M : ℝ := ‖ι z - v‖ * ‖u‖ ^ 2 + ‖u‖ + 1
      have hM : 0 < M := by positivity
      set δ₀ : ℝ := min (1 / (2 * ‖u‖ ^ 2)) (r / (2 * M))
      have hδ₀ : 0 < δ₀ := lt_min (div_pos one_pos (by positivity)) (div_pos hr (by positivity))
      refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
      set lam : ℝ := δ * ‖u‖ ^ 2
      have hlam0 : 0 < lam := mul_pos hδ.1 (by positivity)
      have hlam_half : lam < 1 / 2 := by
        have h1 : δ < 1 / (2 * ‖u‖ ^ 2) := lt_of_lt_of_le hδ.2 (min_le_left _ _)
        calc lam = δ * ‖u‖ ^ 2 := rfl
          _ < (1 / (2 * ‖u‖ ^ 2)) * ‖u‖ ^ 2 := mul_lt_mul_of_pos_right h1 (by positivity)
          _ = 1 / 2 := by field_simp [(pow_ne_zero 2 hu_pos.ne')]
      set x' : EuclideanSpace ℝ (Fin (k + 2)) := v + (1 - lam)⁻¹ • (ι z + δ • u - v)
      have hx'_u : ⟪u, x'⟫ = 1 := by
        dsimp only [x']
        rw [inner_add_right, inner_smul_right, inner_sub_right, inner_add_right, inner_smul_right,
          hι_u, huv, real_inner_self_eq_norm_sq]
        have hne' : 1 - lam ≠ 0 := by linarith
        have h1 : 1 + δ * ‖u‖ ^ 2 - 2 = -(1 - lam) := by dsimp only [lam]; ring
        rw [h1, mul_neg, inv_mul_cancel₀ hne']; ring
      have hx'_dist : dist (π x') z < r := by
        rw [← hι_dist, hιπ x' hx'_u, dist_eq_norm]
        have hdiff : x' - ι z = (1 - lam)⁻¹ • (lam • (ι z - v) + δ • u) := by
          dsimp only [x']
          have hne' : 1 - lam ≠ 0 := by linarith
          have h1 : v - ι z = (1 - lam)⁻¹ • ((1 - lam) • (v - ι z)) := by
            rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
          calc v + (1 - lam)⁻¹ • (ι z + δ • u - v) - ι z
              = (v - ι z) + (1 - lam)⁻¹ • (ι z + δ • u - v) := by abel
            _ = (1 - lam)⁻¹ • ((1 - lam) • (v - ι z)) + (1 - lam)⁻¹ • (ι z + δ • u - v) := by
                congr 1
            _ = (1 - lam)⁻¹ • ((1 - lam) • (v - ι z) + (ι z + δ • u - v)) := by rw [← smul_add]
            _ = (1 - lam)⁻¹ • (lam • (ι z - v) + δ • u) := by congr 1; module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
        have hinv_le : (1 - lam)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        have hnum : ‖lam • (ι z - v) + δ • u‖ ≤ δ * M := by
          calc ‖lam • (ι z - v) + δ • u‖ ≤ ‖lam • (ι z - v)‖ + ‖δ • u‖ := norm_add_le _ _
            _ = (δ * ‖u‖ ^ 2) * ‖ι z - v‖ + δ * ‖u‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam0, abs_of_pos hδ.1]
            _ = δ * (‖ι z - v‖ * ‖u‖ ^ 2 + ‖u‖) := by ring
            _ ≤ δ * M := by dsimp only [M]; nlinarith [hδ.1]
        have hδ_le : δ < r / (2 * M) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
        calc (1 - lam)⁻¹ * ‖lam • (ι z - v) + δ • u‖
            ≤ 2 * (δ * M) := mul_le_mul hinv_le hnum (norm_nonneg _) two_pos.le
          _ < 2 * ((r / (2 * M)) * M) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hδ_le hM) two_pos
          _ = r := by field_simp [hM.ne']
      have hx'_Cv : π x' ∈ C v := interior_subset (hball hx'_dist)
      have hx'_vP : x' - v ∈ P := by
        have hm := hx'_Cv.2
        rw [hιπ x' hx'_u] at hm
        obtain ⟨y, hyP, hvy⟩ := hm
        dsimp only at hvy
        have : x' - v = y := by rw [← hvy]; abel
        rwa [this]
      refine ⟨ι z + δ • u - v, ?_, add_sub_cancel v (ι z + δ • u)⟩
      have hcomb : ι z + δ • u - v = (1 - lam) • (x' - v) + lam • (0 : EuclideanSpace ℝ (Fin (k + 2))) := by
        dsimp only [x']
        rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (by linarith : 1 - lam ≠ 0), one_smul, smul_zero, add_zero]
      rw [hcomb]
      exact hP_conv.openSegment_closure_interior_subset_interior (subset_closure hx'_vP) h0
        ⟨1 - lam, lam, by linarith, hlam0, by ring, rfl⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := hcone_tile v₁ (Finset.mem_filter.mp hv₁).1 hz₁
    obtain ⟨δ₂, hδ₂, h2⟩ := hcone_tile v₂ (Finset.mem_filter.mp hv₂).1 hz₂
    set δ : ℝ := min δ₁ δ₂ / 2
    have hδ0 : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
    have hv₁L : v₁ ∈ lattice b := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1).1
    have hv₂L : v₂ ∈ lattice b := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1).1
    exact Set.disjoint_left.mp (hdisj v₁ hv₁L v₂ hv₂L hne)
      (h1 δ ⟨hδ0, lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)⟩)
      (h2 δ ⟨hδ0, lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)⟩)
  let S_shift : Finset (EuclideanSpace ℝ (Fin (k + 1))) := S_u.image (fun s => s - z₀)
  have hK_shift_eq : convexHull ℝ (S_shift : Set (EuclideanSpace ℝ (Fin (k + 1)))) =
      (Homeomorph.subRight z₀) '' K_u := by
    let T : EuclideanSpace ℝ (Fin (k + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (-z₀)
    have hT_apply : ∀ z, T z = z - z₀ := fun z => by change -z₀ + z = z - z₀; abel
    have hS_eq : (S_shift : Set _) = T.toAffineMap '' (S_u : Set _) := by ext y; simp [S_shift, hT_apply]
    rw [hS_eq, ← AffineMap.image_convexHull T.toAffineMap]
    ext y; simp [hT_apply, K_u]
  have h0_shift : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈
      interior (convexHull ℝ (S_shift : Set (EuclideanSpace ℝ (Fin (k + 1))))) := by
    rw [hK_shift_eq, ← (Homeomorph.subRight z₀).image_interior]
    exact ⟨z₀, hz₀_int, sub_self z₀⟩
  have hopp_shift : ∀ (ν : EuclideanSpace ℝ (Fin (k + 1))), ‖ν‖ = 1 →
      ∀ (Φ : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] (Fin (k + 1) → ℝ)),
      MeasurePreserving Φ volume volume → (∀ x, Φ x 0 = ⟪ν, x⟫) →
      volume (topSlice (Φ '' convexHull ℝ (S_shift : Set (EuclideanSpace ℝ (Fin (k + 1)))))) =
        volume (botSlice (Φ '' convexHull ℝ (S_shift : Set (EuclideanSpace ℝ (Fin (k + 1)))))) := by
    intro ν _ Φ _ _
    let Htr : EuclideanSpace ℝ (Fin (k + 1)) ≃ₜ (Fin (k + 1) → ℝ) :=
      (Homeomorph.subRight z₀).trans Φ.toHomeomorph
    have htr_eq : ∀ A : Set (EuclideanSpace ℝ (Fin (k + 1))),
        Htr '' A = Φ '' ((Homeomorph.subRight z₀) '' A) := fun A => by
      ext y; simp only [Set.mem_image, Htr, Homeomorph.trans_apply, Homeomorph.subRight_apply]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z - z₀, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
    have htr_conv : ∀ {A : Set (EuclideanSpace ℝ (Fin (k + 1)))}, Convex ℝ A → Convex ℝ (Htr '' A) := by
      intro A hA
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
      refine ⟨a • z₁ + b • z₂, hA hz₁ hz₂ ha hb hab, ?_⟩
      change Φ (a • z₁ + b • z₂ - z₀) = a • Φ (z₁ - z₀) + b • Φ (z₂ - z₀)
      have hcomb : a • z₁ + b • z₂ - z₀ = a • (z₁ - z₀) + b • (z₂ - z₀) := by
        calc a • z₁ + b • z₂ - z₀ = a • z₁ + b • z₂ - (a + b) • z₀ := by rw [hab, one_smul]
          _ = a • (z₁ - z₀) + b • (z₂ - z₀) := by module
      rw [hcomb, map_add, map_smul, map_smul]
    rw [hK_shift_eq, ← htr_eq]
    refine topSlice_volume_eq_botSlice_volume_of_symm_dissection
      (hKu_comp.image Htr.continuous) (htr_conv hKu_conv)
      (by rw [← Htr.image_interior]; exact ⟨Htr z₀, z₀, hz₀_int, rfl⟩)
      V_full (fun v => Htr '' C v)
      (fun v hv => (hC_comp v (Finset.mem_filter.mp hv).1).image Htr.continuous)
      (fun v hv => htr_conv (hC_conv v (Finset.mem_filter.mp hv).1))
      (fun v hv => by rw [← Htr.image_interior]; exact ((Finset.mem_filter.mp hv).2).image Htr)
      (fun v hv => by
        obtain ⟨p, hp⟩ := hC_symm v (Finset.mem_filter.mp hv).1
        refine ⟨Htr p, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨2 • p - z, hp z hz, ?_⟩
        change Φ (2 • p - z - z₀) = 2 • Φ (p - z₀) - Φ (z - z₀)
        have hsub : 2 • p - z - z₀ = 2 • (p - z₀) - (z - z₀) := by rw [two_smul, two_smul]; module
        rw [hsub, map_sub, map_nsmul])
      (by rw [hC_cov, Set.image_iUnion₂])
      (fun v₁ hv₁ v₂ hv₂ hne => by
        rw [← Htr.image_interior, ← Htr.image_interior]
        exact Set.disjoint_image_of_injective Htr.injective (hC_disj v₁ hv₁ v₂ hv₂ hne))
  obtain ⟨c_s, hc_s_int, hc_s_symm⟩ := polytope_centrally_symmetric_of_opposite_face_vols h0_shift hopp_shift
  set c_u : EuclideanSpace ℝ (Fin (k + 1)) := c_s + z₀
  have hc_u_int : c_u ∈ interior K_u := by
    rw [hK_shift_eq, ← (Homeomorph.subRight z₀).image_interior] at hc_s_int
    obtain ⟨w, hw, hws⟩ := hc_s_int
    have : w = c_u := by dsimp only [c_u]; rw [← hws]; change w = w - z₀ + z₀; abel
    rwa [← this]
  refine ⟨ι c_u, by rwa [hKu_int_eq] at hc_u_int, fun x hx => ?_⟩
  have hz_Ku : π x ∈ K_u := by rw [hKu_eq]; change ι (π x) ∈ facet P u; rwa [hιπ x hx.2]
  have hmem_s : π x - z₀ ∈ convexHull ℝ (S_shift : Set (EuclideanSpace ℝ (Fin (k + 1)))) := by
    rw [hK_shift_eq]; exact ⟨π x, hz_Ku, rfl⟩
  have hrefl_s := hc_s_symm (π x - z₀) hmem_s
  rw [hK_shift_eq] at hrefl_s
  obtain ⟨w, hw_Ku, hw_eq⟩ := hrefl_s
  have hw_refl : w = 2 • c_u - π x := by
    have h1 : w - z₀ = 2 • c_s - (π x - z₀) := hw_eq
    dsimp only [c_u]; rw [two_smul] at h1; rw [two_smul]
    calc w = (w - z₀) + z₀ := by abel
      _ = (c_s + c_s - (π x - z₀)) + z₀ := by rw [h1]
      _ = c_s + z₀ + (c_s + z₀) - π x := by abel
  have hι_w : ι w ∈ facet P u := by rwa [hKu_eq] at hw_Ku
  have hι_eq : ι w = 2 • ι c_u - x := by
    rw [hw_refl, hι_refl_pt, hιπ x hx.2]
  rwa [← hι_eq]

/- ### Section 5A: Active Normals, Facet Translation Vectors, and Cyclic Belt Geometry -/

/-- The finite set of active facet normals at a point `x`. -/
noncomputable def activeNormals {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  by classical exact (facetNormals S).filter (fun u => ⟪u, x⟫ = 1)

/-- The relative interior of a ridge (`(d - 2)`-face) defined by two facet normals `u₁, u₂`. -/
def relintRidge {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) |
    ⟪u₁, x⟫ = 1 ∧ ⟪u₂, x⟫ = 1 ∧ ∀ u' ∈ facetNormals S, u' ≠ u₁ → u' ≠ u₂ → ⟪u', x⟫ < 1}

lemma mem_activeNormals {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {x u : EuclideanSpace ℝ (Fin d)} :
    u ∈ activeNormals S x ↔ u ∈ facetNormals S ∧ ⟪u, x⟫ = 1 := by
  classical simp [activeNormals]

lemma facetNormal_not_pos_smul {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S)
    (t : ℝ) (ht : 0 < t) (heq : u₂ = t • u₁) : u₁ = u₂ := by
  obtain ⟨x₁, hx₁⟩ := relintFacet_nonempty hd hu₁
  obtain ⟨x₂, hx₂⟩ := relintFacet_nonempty hd hu₂
  have h1 : ⟪u₂, x₁⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx₁.1 u₂ hu₂
  have h2 : ⟪u₁, x₂⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx₂.1 u₁ hu₁
  rw [heq, real_inner_smul_left, hx₁.2.1, mul_one] at h1
  have h3 : t * ⟪u₁, x₂⟫ = 1 := by rw [← real_inner_smul_left, ← heq]; exact hx₂.2.1
  have ht1 : t = 1 := by nlinarith
  rw [heq, ht1, one_smul]

lemma facetNormal_ne_neg_of_active {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {x u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : u₁ ∈ activeNormals S x) (h2 : u₂ ∈ activeNormals S x) : u₁ ≠ -u₂ := by
  intro heq
  have ha1 := (mem_activeNormals.mp h1).2
  have ha2 := (mem_activeNormals.mp h2).2
  rw [heq, inner_neg_left] at ha1; linarith

lemma active_eq_pair_of_finrank_two {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : u₁ ∈ activeNormals S x) (h2 : u₂ ∈ activeNormals S x) (hne : u₁ ≠ u₂)
    (hsub : ∀ u ∈ activeNormals S x, u ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ u ∈ activeNormals S x, u = u₁ ∨ u = u₂ := by
  intro u hu
  by_contra hnot
  push Not at hnot
  obtain ⟨hnu1, hnu2⟩ := hnot
  have hu_span := hsub u hu
  rw [Submodule.mem_span_pair] at hu_span
  obtain ⟨a, b, hab⟩ := hu_span
  have hsum1 : a + b = 1 := by
    have h := (mem_activeNormals.mp hu).2
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (mem_activeNormals.mp h1).2, (mem_activeNormals.mp h2).2] at h
    linarith
  have hno_pos_comb : ∀ {w₁ w₂ w₃ : EuclideanSpace ℝ (Fin d)},
      w₁ ∈ facetNormals S → w₂ ∈ facetNormals S → w₃ ∈ facetNormals S →
      w₃ ≠ w₁ → w₃ ≠ w₂ → ∀ {p q : ℝ}, 0 < p → 0 < q → p + q = 1 → p • w₁ + q • w₂ ≠ w₃ := by
    intro w₁ w₂ w₃ hw₁ hw₂ hw₃ hne₁ hne₂ p q hp hq hpq hcomb
    obtain ⟨y, hy⟩ := relintFacet_nonempty hd hw₃
    have hle1 : ⟪w₁, y⟫ < 1 := hy.2.2 w₁ hw₁ hne₁.symm
    have hle2 : ⟪w₂, y⟫ < 1 := hy.2.2 w₂ hw₂ hne₂.symm
    have hy3 : ⟪w₃, y⟫ = 1 := hy.2.1
    rw [← hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hy3
    nlinarith
  have huH := (mem_activeNormals.mp hu).1
  have h1H := (mem_activeNormals.mp h1).1
  have h2H := (mem_activeNormals.mp h2).1
  by_cases ha0 : a = 0
  · rw [ha0, zero_add] at hsum1; rw [ha0, zero_smul, zero_add, hsum1, one_smul] at hab; exact hnu2 hab.symm
  · by_cases hb0 : b = 0
    · rw [hb0, add_zero] at hsum1; rw [hb0, zero_smul, add_zero, hsum1, one_smul] at hab; exact hnu1 hab.symm
    · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · have hb_gt : 1 < b := by linarith
        have hb_pos : 0 < b := by linarith
        refine hno_pos_comb h1H huH h2H hne.symm hnu2.symm
          (p := -a / b) (q := 1 / b) (div_pos (by linarith) hb_pos) (div_pos one_pos hb_pos)
          (by field_simp [hb_pos.ne']; linarith) ?_
        rw [← hab, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        have hca : -a / b + 1 / b * a = 0 := by field_simp [hb_pos.ne']; ring
        have hcb : 1 / b * b = 1 := by field_simp [hb_pos.ne']
        rw [hca, zero_smul, zero_add, hcb, one_smul]
      · rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
        · have ha_gt : 1 < a := by linarith
          refine hno_pos_comb h2H huH h1H hne hnu1.symm
            (p := -b / a) (q := 1 / a) (div_pos (by linarith) ha_pos) (div_pos one_pos ha_pos)
            (by field_simp [ha_pos.ne']; linarith) ?_
          rw [← hab, smul_add, smul_smul, smul_smul]
          have hca : 1 / a * a = 1 := by field_simp [ha_pos.ne']
          have hcb : -b / a + 1 / a * b = 0 := by field_simp [ha_pos.ne']; ring
          calc (-b / a) • u₂ + ((1 / a * a) • u₁ + (1 / a * b) • u₂)
              = (1 / a * a) • u₁ + (-b / a + 1 / a * b) • u₂ := by rw [add_smul]; abel
            _ = u₁ := by rw [hca, hcb, one_smul, zero_smul, add_zero]
        · exact hno_pos_comb h1H h2H huH hnu1 hnu2 ha_pos hb_pos hsum1 hab

lemma relintRidge_ball_orth {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    {u₁ u₂ x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ relintRidge S u₁ u₂) :
    ∃ r > 0, ∀ z : EuclideanSpace ℝ (Fin d),
      ⟪u₁, z⟫ = 0 → ⟪u₂, z⟫ = 0 → ‖z‖ < r → x + z ∈ relintRidge S u₁ u₂ := by
  classical
  let Hother := ((facetNormals S).erase u₁).erase u₂
  have hgap : ∃ δ > 0, ∀ u' ∈ Hother, ⟪u', x⟫ ≤ 1 - δ := by
    by_cases hemp : Hother.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image Hother (fun u' => 1 - ⟪u', x⟫) hemp
      have hu₀_ne2 : u₀ ≠ u₂ := (Finset.mem_erase.mp hu₀).1
      have hu₀_ne1 : u₀ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).1
      have hu₀H : u₀ ∈ facetNormals S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₀).2).2
      refine ⟨1 - ⟪u₀, x⟫, by linarith [hx.2.2.2 u₀ hu₀H hu₀_ne1 hu₀_ne2],
        fun u' hu' => by linarith [hmin u' hu']⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1, one_pos, fun u' hu' => by rw [hemp] at hu'; exact (Finset.notMem_empty _ hu').elim⟩
  obtain ⟨δ, hδ, hgap⟩ := hgap
  set M : ℝ := (∑ u' ∈ facetNormals S, ‖u'‖) + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ u' ∈ facetNormals S, ‖u'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨δ / (2 * M), div_pos hδ (by positivity), fun z hz1 hz2 hzn => ?_⟩
  have hother : ∀ u' ∈ facetNormals S, u' ≠ u₁ → u' ≠ u₂ → ⟪u', x + z⟫ < 1 := by
    intro u' hu' h1 h2
    have hu'_oth : u' ∈ Hother := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu'⟩⟩
    have hleM : ‖u'‖ ≤ M := by
      have : ‖u'‖ ≤ ∑ w ∈ facetNormals S, ‖w‖ :=
        Finset.single_le_sum (f := fun w => ‖w‖) (fun _ _ => norm_nonneg _) hu'
      linarith
    have h1' : ⟪u', z⟫ ≤ ‖u'‖ * ‖z‖ := real_inner_le_norm u' z
    have h2' : ‖u'‖ * ‖z‖ ≤ δ / 2 := by
      calc ‖u'‖ * ‖z‖ ≤ M * (δ / (2 * M)) := mul_le_mul hleM hzn.le (norm_nonneg _) hM.le
        _ = δ / 2 := by field_simp [hM.ne']
    rw [inner_add_right]; linarith [hgap u' hu'_oth]
  have hu1_eq : ⟪u₁, x + z⟫ = 1 := by rw [inner_add_right, hx.2.1, hz1, add_zero]
  have hu2_eq : ⟪u₂, x + z⟫ = 1 := by rw [inner_add_right, hx.2.2.1, hz2, add_zero]
  refine ⟨?_, hu1_eq, hu2_eq, hother⟩
  rw [mem_convexHull_iff_facetNormals h0]
  intro u' hu'
  by_cases h1 : u' = u₁
  · rw [h1, hu1_eq]
  · by_cases h2 : u' = u₂
    · rw [h2, hu2_eq]
    · exact (hother u' hu' h1 h2).le

/-- Bundled facet-center and facet-translation data for a centered parallelohedron in dim `k + 2`. -/
lemma exists_facet_center_vectors {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))) :
    ∃ (c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))),
      (∀ u ∈ facetNormals S, c u ∈ relintFacet S u) ∧
      (∀ u ∈ facetNormals S, v u = 2 • c u) ∧
      (∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
        v u - x ∈ facet (convexHull ℝ (S : Set _)) u) ∧
      (∀ u ∈ facetNormals S, v (-u) = -v u) ∧
      (∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2) ∧
      (∀ u ∈ facetNormals S, ∀ x,
        x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - v u ∈ facet (convexHull ℝ (S : Set _)) (-u)) ∧
      (∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u)) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_symm : ∀ x ∈ P, -x ∈ P := by
    intro x hx
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u' hu'
    simpa [inner_neg_left, inner_neg_right] using hx (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
  have hex : ∀ u : EuclideanSpace ℝ (Fin (k + 2)),
      ∃ c, u ∈ facetNormals S → c ∈ relintFacet S u ∧ ∀ x ∈ facet P u, 2 • c - x ∈ facet P u := by
    intro u
    by_cases hu : u ∈ facetNormals S
    · obtain ⟨c, hc1, hc2⟩ := parallelohedron_facets_centrally_symmetric hS_symm h0 b hcov hdisj hu
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose c hc using hex
  let v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) := fun u => 2 • c u
  have hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u := fun u hu => (hc u hu).1
  have hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet P u, v u - x ∈ facet P u := fun u hu => (hc u hu).2
  have hc_neg : ∀ u ∈ facetNormals S, c (-u) = -c u := by
    intro u hu
    have hneg_u : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
    have hbd : Bornology.IsBounded (facet P (-u)) := hP_comp.isBounded.subset fun _ hx => hx.1
    have hne : (facet P (-u)).Nonempty := ⟨c (-u), (hc_rel (-u) hneg_u).1, (hc_rel (-u) hneg_u).2.1⟩
    have hneg_symm : ∀ x ∈ facet P (-u), 2 • (-c u) - x ∈ facet P (-u) := by
      intro x hx
      have hmx : -x ∈ facet P u := ⟨hP_symm x hx.1, by
        have := hx.2; rw [inner_neg_left] at this; rw [inner_neg_right]; linarith⟩
      have h1 := hv_symm u hu (-x) hmx
      have heq : 2 • (-c u) - x = -(v u - (-x)) := by dsimp only [v]; rw [two_smul, two_smul]; abel
      rw [heq]
      exact ⟨hP_symm _ h1.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact h1.2⟩
    exact center_unique_of_bounded hne hbd (hc (-u) hneg_u).2 hneg_symm
  have hv_neg : ∀ u ∈ facetNormals S, v (-u) = -v u := fun u hu => by
    dsimp only [v]; rw [hc_neg u hu, smul_neg]
  have hv_inn : ∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2 := fun u hu => by
    dsimp only [v]; rw [two_smul, inner_add_right, (hc_rel u hu).2.1]; norm_num
  have hfacet_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ facet P u ↔ x - v u ∈ facet P (-u) := by
    intro u hu x
    have hneg_u : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
    constructor
    · intro hx
      have h1 := hv_symm u hu x hx
      have heq : x - v u = -(v u - x) := by abel
      rw [heq]
      exact ⟨hP_symm _ h1.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact h1.2⟩
    · intro hx
      have h1 : -(x - v u) ∈ facet P u := ⟨hP_symm _ hx.1, by
        have := hx.2; rw [inner_neg_left] at this; rw [inner_neg_right]; linarith⟩
      have h2 := hv_symm u hu (-(x - v u)) h1
      have heq : v u - (-(x - v u)) = x := by abel
      rwa [heq] at h2
  have hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u) := by
    have hfwd : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u → x - v u ∈ relintFacet S (-u) := by
      intro u hu x hx
      have hu_ne : u ≠ 0 := facetNormal_ne_zero (Nat.succ_pos _) hu
      have hneg_u : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
      have hF : x - v u ∈ facet P (-u) := (hfacet_shift u hu x).mp ⟨hx.1, hx.2.1⟩
      refine ⟨hF.1, hF.2, fun u' hu' hne => ?_⟩
      have hle : ⟪u', x - v u⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hF.1 u' hu'
      refine lt_of_le_of_ne hle fun heq => ?_
      -- Use hyperplane chart on `u`: `x` has an open ball in `facet P u`, hence `x - v u` has one in `facet P (-u)`
      obtain ⟨ι, π, hι_u, hπι, hιπ, hι_dist, _, _, _, hπ_ker, hι_step⟩ := exists_hyperplane_chart hu_ne
      -- Gap for `x` on `H \ {u}` gives radius `r > 0`
      let Hother := (facetNormals S).erase u
      have hgap : ∃ δ > 0, ∀ w ∈ Hother, ⟪w, x⟫ ≤ 1 - δ := by
        by_cases hemp : Hother.Nonempty
        · obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image Hother (fun w => 1 - ⟪w, x⟫) hemp
          refine ⟨1 - ⟪w₀, x⟫, by linarith [hx.2.2 w₀ (Finset.mem_erase.mp hw₀).2 (Finset.mem_erase.mp hw₀).1],
            fun w hw => by linarith [hmin w hw]⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact ⟨1, one_pos, fun w hw => by rw [hemp] at hw; exact (Finset.notMem_empty _ hw).elim⟩
      obtain ⟨δ, hδ, hgap⟩ := hgap
      set M : ℝ := (∑ w ∈ facetNormals S, ‖w‖) + 1
      have hM : 0 < M := by
        have : 0 ≤ ∑ w ∈ facetNormals S, ‖w‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      have hπ_zero : π u' = 0 := by
        by_contra hne0
        have hpos : 0 < ‖π u'‖ := norm_pos_iff.mpr hne0
        set r : ℝ := δ / (2 * M * ‖π u'‖)
        have hr : 0 < r := div_pos hδ (by positivity)
        set x' : EuclideanSpace ℝ (Fin (k + 2)) := ι (π x + r • π u')
        have hx'_dist : ‖x' - x‖ ≤ δ / (2 * M) := by
          have h1 : x' - x = ι (π x + r • π u') - ι (π x) := by rw [hιπ x hx.2.1]
          rw [h1, ← dist_eq_norm, hι_dist, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          have hval : r * ‖π u'‖ = δ / (2 * M) := by dsimp only [r]; field_simp [hM.ne', hpos.ne']
          exact hval.le
        have hx'_F : x' ∈ facet P u := by
          refine ⟨?_, hι_u _⟩
          rw [mem_convexHull_iff_facetNormals h0]
          intro w hw
          by_cases hwu : w = u
          · rw [hwu, hι_u]
          · have hw_oth : w ∈ Hother := Finset.mem_erase.mpr ⟨hwu, hw⟩
            have hwM : ‖w‖ ≤ M := by
              have : ‖w‖ ≤ ∑ a ∈ facetNormals S, ‖a‖ :=
                Finset.single_le_sum (f := fun a => ‖a‖) (fun _ _ => norm_nonneg _) hw
              linarith
            have h1 : ⟪w, x' - x⟫ ≤ ‖w‖ * ‖x' - x‖ := real_inner_le_norm _ _
            have h2 : ‖w‖ * ‖x' - x‖ ≤ δ / 2 := by
              calc ‖w‖ * ‖x' - x‖ ≤ M * (δ / (2 * M)) := mul_le_mul hwM hx'_dist (norm_nonneg _) hM.le
                _ = δ / 2 := by field_simp [hM.ne']
            rw [inner_sub_right] at h1; linarith [hgap w hw_oth]
        have hx'_shift : x' - v u ∈ facet P (-u) := (hfacet_shift u hu x').mp hx'_F
        have hle' : ⟪u', x' - v u⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx'_shift.1 u' hu'
        have hstep := hι_step u' (π x) r
        rw [hιπ x hx.2.1] at hstep
        have hstep' : ⟪u', x' - v u⟫ = ⟪u', x - v u⟫ + r * ‖π u'‖ ^ 2 := by
          rw [inner_sub_right, inner_sub_right]; dsimp only [x']; linarith
        have hpos2 : 0 < r * ‖π u'‖ ^ 2 := by positivity
        linarith
      have hu'_par := hπ_ker u' hπ_zero
      have hval : ⟪u', x - v u⟫ = -(⟪u, u'⟫ / ‖u‖ ^ 2) := by
        conv_lhs => rw [hu'_par]
        rw [real_inner_smul_left, inner_sub_right, hx.2.1, hv_inn u hu]; ring
      have hsc : ⟪u, u'⟫ / ‖u‖ ^ 2 = -1 := by linarith
      apply hne; rw [hu'_par, hsc, neg_one_smul]
    intro u hu x
    have hneg_u : -u ∈ facetNormals S := (neg_mem_facetNormals_of_symm hS_symm).mpr hu
    refine ⟨hfwd u hu x, fun h => ?_⟩
    have h1 := hfwd (-u) hneg_u (x - v u) h
    rw [hv_neg u hu, neg_neg, sub_neg_eq_add, sub_add_cancel] at h1
    exact h1
  exact ⟨c, v, hc_rel, fun _ _ => rfl, hv_symm, hv_neg, hv_inn, hfacet_shift, hrelint_shift⟩

/-- Explicit Gram–Schmidt orthonormal basis `(e₁, e₂)` of the 2D plane spanned by linearly
independent vectors `u₁, u₂`, with `e₁ = ‖u₁‖⁻¹ • u₁` and `⟪e₂, u₂⟫ > 0`. -/
lemma exists_plane_orthonormal_basis {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : u₁ ≠ 0) (hnotpar : ∀ t : ℝ, u₂ ≠ t • u₁) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin d),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))) ∧
      e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))) ∧
      e₁ = ‖u₁‖⁻¹ • u₁ ∧ 0 < ⟪e₂, u₂⟫ ∧
      (∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))),
        w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) := by
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁
  set e₁ : EuclideanSpace ℝ (Fin d) := ‖u₁‖⁻¹ • u₁
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₁_pos), inv_mul_cancel₀ hu₁_pos.ne']
  set w₂ : EuclideanSpace ℝ (Fin d) := u₂ - ⟪e₁, u₂⟫ • e₁
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have : u₂ = (⟪e₁, u₂⟫ * ‖u₁‖⁻¹) • u₁ := by
      have h1 : u₂ = ⟪e₁, u₂⟫ • e₁ := sub_eq_zero.mp h0
      conv_lhs => rw [h1]
      dsimp only [e₁]; rw [smul_smul]
    exact hnotpar _ this
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  set e₂ : EuclideanSpace ℝ (Fin d) := ‖w₂‖⁻¹ • w₂
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₂_pos), inv_mul_cancel₀ hw₂_pos.ne']
  have he₁₂_orth : ⟪e₁, e₂⟫ = 0 := by
    dsimp only [e₂, w₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm,
      one_pow, mul_one, sub_self, mul_zero]
  have he₁_mem : e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  have he₂_mem : e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := by
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) (Submodule.smul_mem _ _ he₁_mem))
  have he₂_u₂ : 0 < ⟪e₂, u₂⟫ := by
    have h1 : ⟪w₂, u₂⟫ = ‖w₂‖ ^ 2 := by
      have horth : ⟪w₂, ⟪e₁, u₂⟫ • e₁⟫ = 0 := by
        rw [inner_smul_right]
        have hwe : ⟪w₂, e₁⟫ = 0 := by
          rw [real_inner_comm]; dsimp only [w₂]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one, sub_self]
        rw [hwe, mul_zero]
      have hdecomp : u₂ = w₂ + ⟪e₁, u₂⟫ • e₁ := by dsimp only [w₂]; abel
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
    dsimp only [e₂]; rw [real_inner_smul_left, h1]
    have : ‖w₂‖⁻¹ * ‖w₂‖ ^ 2 = ‖w₂‖ := by field_simp [hw₂_pos.ne']
    rw [this]; exact hw₂_pos
  refine ⟨e₁, e₂, he₁_norm, he₂_norm, he₁₂_orth, he₁_mem, he₂_mem, rfl, he₂_u₂, fun w hw => ?_⟩
  rw [Submodule.mem_span_pair] at hw
  obtain ⟨a, b, rfl⟩ := hw
  have hu₁_eq : u₁ = ‖u₁‖ • e₁ := by dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hu₁_pos.ne', one_smul]
  have hu₂_eq : u₂ = ⟪e₁, u₂⟫ • e₁ + ‖w₂‖ • e₂ := by
    have h2 : ‖w₂‖ • e₂ = w₂ := by dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hw₂_pos.ne', one_smul]
    rw [h2]; dsimp only [w₂]; abel
  have hcomb : a • u₁ + b • u₂ = (a * ‖u₁‖ + b * ⟪e₁, u₂⟫) • e₁ + (b * ‖w₂‖) • e₂ := by
    conv_lhs => rw [hu₁_eq, hu₂_eq]
    module
  have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂_orth]
  have h1 : ⟪e₁, (a * ‖u₁‖ + b * ⟪e₁, u₂⟫) • e₁ + (b * ‖w₂‖) • e₂⟫ = a * ‖u₁‖ + b * ⟪e₁, u₂⟫ := by
    rw [inner_add_right, inner_smul_right e₁ e₁, inner_smul_right e₁ e₂, he11, he₁₂_orth]; ring
  have h2 : ⟪e₂, (a * ‖u₁‖ + b * ⟪e₁, u₂⟫) • e₁ + (b * ‖w₂‖) • e₂⟫ = b * ‖w₂‖ := by
    rw [inner_add_right, inner_smul_right e₂ e₁, inner_smul_right e₂ e₂, he21, he22]; ring
  rw [hcomb, h1, h2]

/-- Oriented 2D determinant with respect to an orthonormal pair `(e₁, e₂)`. -/
noncomputable def det2 {d : ℕ} (e₁ e₂ w₁ w₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪e₁, w₁⟫ * ⟪e₂, w₂⟫ - ⟪e₂, w₁⟫ * ⟪e₁, w₂⟫

lemma sin_nonpos_of_pi_le {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) : Real.sin x ≤ 0 := by
  rw [← neg_nonneg, ← Real.sin_sub_pi]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- Angle in `[0, 2π)` of a vector in the 2D plane spanned by `(e₁, e₂)`. -/
noncomputable def planeAng {d : ℕ} (e₁ e₂ w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let a := Complex.arg ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  if 0 ≤ a then a else a + 2 * Real.pi

lemma planeAng_mem_Ico {d : ℕ} (e₁ e₂ w : EuclideanSpace ℝ (Fin d)) :
    planeAng e₁ e₂ w ∈ Ico 0 (2 * Real.pi) := by
  dsimp only [planeAng]
  set a := Complex.arg ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  have hle : a ≤ Real.pi := Complex.arg_le_pi _
  have hgt : -Real.pi < a := Complex.neg_pi_lt_arg _
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

lemma planeAng_cos_sin {d : ℕ} {e₁ e₂ w : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hw_span : w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) (hw : w ≠ 0) :
    Real.cos (planeAng e₁ e₂ w) = ⟪e₁, w⟫ / ‖w‖ ∧
    Real.sin (planeAng e₁ e₂ w) = ⟪e₂, w⟫ / ‖w‖ := by
  set z : ℂ := ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  have hz_norm : ‖z‖ = ‖w‖ := by
    have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
      have h1 : ‖z‖ ^ 2 = ⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [z]; ring
      have h2 : ‖w‖ ^ 2 = ⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [hw_span]
        have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
        have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
        have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          he11, he22, he₁₂, he21]
        ring
      rw [h1, h2]
    nlinarith [norm_nonneg z, norm_nonneg w]
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; exact hw (norm_eq_zero.mp hz_norm.symm)
  dsimp only [planeAng]
  split_ifs
  · exact ⟨by rw [Complex.cos_arg hz_ne, hz_norm], by rw [Complex.sin_arg, hz_norm]⟩
  · exact ⟨by rw [Real.cos_add_two_pi, Complex.cos_arg hz_ne, hz_norm],
           by rw [Real.sin_add_two_pi, Complex.sin_arg, hz_norm]⟩

lemma det2_eq_norm_mul_sin {d : ℕ} {e₁ e₂ w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hw₁_span : w₁ = ⟪e₁, w₁⟫ • e₁ + ⟪e₂, w₁⟫ • e₂) (hw₁ : w₁ ≠ 0)
    (hw₂_span : w₂ = ⟪e₁, w₂⟫ • e₁ + ⟪e₂, w₂⟫ • e₂) (hw₂ : w₂ ≠ 0) :
    det2 e₁ e₂ w₁ w₂ = ‖w₁‖ * ‖w₂‖ * Real.sin (planeAng e₁ e₂ w₂ - planeAng e₁ e₂ w₁) := by
  obtain ⟨hc1, hs1⟩ := planeAng_cos_sin he₁ he₂ he₁₂ hw₁_span hw₁
  obtain ⟨hc2, hs2⟩ := planeAng_cos_sin he₁ he₂ he₁₂ hw₂_span hw₂
  have h1 : ‖w₁‖ ≠ 0 := norm_ne_zero_iff.mpr hw₁
  have h2 : ‖w₂‖ ≠ 0 := norm_ne_zero_iff.mpr hw₂
  rw [Real.sin_sub, hs2, hc1, hc2, hs1]; dsimp only [det2]
  field_simp [h1, h2]

lemma planeAng_neg {d : ℕ} {e₁ e₂ w : EuclideanSpace ℝ (Fin d)}
    (hw_span : w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) (hw : w ≠ 0) :
    (planeAng e₁ e₂ w < Real.pi → planeAng e₁ e₂ (-w) = planeAng e₁ e₂ w + Real.pi) ∧
    (Real.pi ≤ planeAng e₁ e₂ w → planeAng e₁ e₂ (-w) = planeAng e₁ e₂ w - Real.pi) := by
  set z : ℂ := ⟨⟪e₁, w⟫, ⟪e₂, w⟫⟩
  have hneg_z : (⟨⟪e₁, -w⟫, ⟪e₂, -w⟫⟩ : ℂ) = -z := by
    apply Complex.ext <;> simp [z, inner_neg_right]
  have hz_ne : z ≠ 0 := by
    intro h0; apply hw
    have hre : ⟪e₁, w⟫ = 0 := by simpa [z] using congr_arg Complex.re h0
    have him : ⟪e₂, w⟫ = 0 := by simpa [z] using congr_arg Complex.im h0
    rw [hw_span, hre, him, zero_smul, zero_smul, add_zero]
  constructor
  · intro hlt
    dsimp only [planeAng] at hlt ⊢
    rw [hneg_z]
    have harg_nonneg : 0 ≤ Complex.arg z := by
      by_contra hneg; push Not at hneg
      rw [if_neg (not_le.mpr hneg)] at hlt
      linarith [Complex.neg_pi_lt_arg z]
    rw [if_pos harg_nonneg] at hlt ⊢
    change Complex.arg z < Real.pi at hlt
    by_cases him0 : z.im = 0
    · have hre_pos : 0 < z.re := by
        rcases lt_trichotomy z.re 0 with hre_neg | hre0 | hre_pos
        · have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
          rw [hz_eq, Complex.arg_ofReal_of_neg hre_neg] at hlt; linarith
        · exfalso; exact hz_ne (Complex.ext hre0 him0)
        · exact hre_pos
      have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
      have harg_z : Complex.arg z = 0 := by rw [hz_eq, Complex.arg_ofReal_of_nonneg hre_pos.le]
      have harg_nz : Complex.arg (-z) = Real.pi := by
        rw [hz_eq, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hre_pos)]
      rw [harg_z, harg_nz, if_pos Real.pi_pos.le, zero_add]
    · have him_pos : 0 < z.im := by
        rcases lt_or_gt_of_ne him0 with him_neg | him_pos
        · exfalso; exact not_lt.mpr harg_nonneg (Complex.arg_neg_iff.mpr him_neg)
        · exact him_pos
      have harg_nz : Complex.arg (-z) = Complex.arg z - Real.pi :=
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos
      rw [harg_nz, if_neg (by linarith)]; ring
  · intro hge
    dsimp only [planeAng] at hge ⊢
    rw [hneg_z]
    by_cases harg_neg : Complex.arg z < 0
    · rw [if_neg (not_le.mpr harg_neg)] at hge ⊢
      have him_neg : z.im < 0 := Complex.arg_neg_iff.mp harg_neg
      have harg_nz : Complex.arg (-z) = Complex.arg z + Real.pi :=
        Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg
      have hnonneg : 0 ≤ Complex.arg z + Real.pi := by linarith [Complex.neg_pi_lt_arg z]
      rw [harg_nz, if_pos hnonneg]; ring
    · push Not at harg_neg
      rw [if_pos harg_neg] at hge ⊢
      have harg_pi : Complex.arg z = Real.pi := le_antisymm (Complex.arg_le_pi z) hge
      have him0 : z.im = 0 := by
        have hs := Complex.sin_arg z
        rw [harg_pi, Real.sin_pi] at hs
        have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
        exact (div_eq_zero_iff.mp hs.symm).resolve_right hnz
      have hre_neg : z.re < 0 := by
        have hc := Complex.cos_arg hz_ne
        rw [harg_pi, Real.cos_pi] at hc
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        have : z.re = -‖z‖ := by field_simp [hpos.ne'] at hc; linarith
        linarith
      have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him0]
      have harg_nz : Complex.arg (-z) = 0 := by
        rw [hz_eq, ← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (neg_nonneg.mpr hre_neg.le)]
      rw [harg_nz, if_pos le_rfl, harg_pi, sub_self]

lemma ridge_reflect_step {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    (hS_symm : ∀ s ∈ S, -s ∈ S)
    {u₁ u₂ x : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx : x ∈ relintRidge S u₁ u₂) :
    ∃ u₃ ∈ facetNormals S, u₃ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ∧ u₃ ≠ u₂ ∧
      v u₂ - x ∈ relintRidge S u₂ u₃ ∧
      (∃ a b : ℝ, a < 0 ∧ u₃ = a • u₁ + b • u₂) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  set x' : EuclideanSpace ℝ (Fin (k + 2)) := v u₂ - x
  have hxF2 : x ∈ facet P u₂ := ⟨hx.1, hx.2.2.1⟩
  have hx'F2 : x' ∈ facet P u₂ := hv_symm u₂ hu₂ x hxF2
  -- Every `u' ∈ activeNormals S x'` lies in `W`
  obtain ⟨r, hr, hball⟩ := relintRidge_ball_orth h0 hx
  have hact_W : ∀ u' ∈ activeNormals S x', u' ∈ W := by
    intro u' hu'
    have hperp : ∀ z : EuclideanSpace ℝ (Fin (k + 2)), ⟪u₁, z⟫ = 0 → ⟪u₂, z⟫ = 0 → ⟪u', z⟫ = 0 := by
      intro z hz1 hz2
      by_contra hnz
      have hz_ne : z ≠ 0 := fun h => hnz (by rw [h, inner_zero_right])
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      set t : ℝ := r / (2 * ‖z‖)
      have ht : 0 < t := div_pos hr (by positivity)
      have hplus_norm : ‖t • z‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; dsimp only [t]; field_simp [hz_pos.ne']; linarith
      have hminus_norm : ‖(-t) • z‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]; dsimp only [t]; field_simp [hz_pos.ne']; linarith
      have hp : x + t • z ∈ facet P u₂ := by
        have h := hball (t • z) (by rw [inner_smul_right, hz1, mul_zero])
          (by rw [inner_smul_right, hz2, mul_zero]) hplus_norm
        exact ⟨h.1, h.2.2.1⟩
      have hm : x + (-t) • z ∈ facet P u₂ := by
        have h := hball ((-t) • z) (by rw [inner_smul_right, hz1, mul_zero])
          (by rw [inner_smul_right, hz2, mul_zero]) hminus_norm
        exact ⟨h.1, h.2.2.1⟩
      have hp' : x' - t • z ∈ P := by
        have h := (hv_symm u₂ hu₂ _ hp).1
        have heq : v u₂ - (x + t • z) = x' - t • z := by dsimp only [x']; abel
        rwa [heq] at h
      have hm' : x' + t • z ∈ P := by
        have h := (hv_symm u₂ hu₂ _ hm).1
        have heq : v u₂ - (x + (-t) • z) = x' + t • z := by dsimp only [x']; rw [neg_smul]; abel
        rwa [heq] at h
      have hle1 : ⟪u', x' - t • z⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hp' u' (mem_activeNormals.mp hu').1
      have hle2 : ⟪u', x' + t • z⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hm' u' (mem_activeNormals.mp hu').1
      rw [inner_sub_right, inner_smul_right, (mem_activeNormals.mp hu').2] at hle1
      rw [inner_add_right, inner_smul_right, (mem_activeNormals.mp hu').2] at hle2
      have : t * ⟪u', z⟫ = 0 := by linarith
      exact hnz ((mul_eq_zero.mp this).resolve_left ht.ne')
    have hu'_mem : u' ∈ Wᗮᗮ := by
      intro z hz
      rw [real_inner_comm]
      exact hperp z (hz u₁ (Submodule.subset_span (Set.mem_insert _ _)))
        (hz u₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    rwa [Submodule.orthogonal_orthogonal] at hu'_mem
  -- `x'` is NOT in `relintFacet S u₂`, so there exists `u₃ ∈ activeNormals S x'` with `u₃ ≠ u₂`
  have hx'_not_rel : x' ∉ relintFacet S u₂ := by
    intro hrel
    have hshift : x' - v u₂ ∈ relintFacet S (-u₂) := (hrelint_shift u₂ hu₂ x').mp hrel
    have heq : x' - v u₂ = -x := by dsimp only [x']; abel
    rw [heq] at hshift
    have h1 := hshift.2.2 (-u₁) ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁) (neg_injective.ne hne)
    rw [inner_neg_left, inner_neg_right, hx.2.1] at h1
    linarith
  have hex3 : ∃ u₃ ∈ activeNormals S x', u₃ ≠ u₂ := by
    by_contra hall; push Not at hall
    apply hx'_not_rel
    refine ⟨hx'F2.1, hx'F2.2, fun u' hu' hne' => ?_⟩
    have hle : ⟪u', x'⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx'F2.1 u' hu'
    refine lt_of_le_of_ne hle fun heq => hne' (hall u' (mem_activeNormals.mpr ⟨hu', heq⟩))
  obtain ⟨u₃, hu₃_act, hu₃_ne2⟩ := hex3
  have hu₃H : u₃ ∈ facetNormals S := (mem_activeNormals.mp hu₃_act).1
  have hu₃W : u₃ ∈ W := hact_W u₃ hu₃_act
  have hu₂_act : u₂ ∈ activeNormals S x' := mem_activeNormals.mpr ⟨hu₂, hx'F2.2⟩
  -- Since `u₃ ∈ W` and `u₃ ≠ ±u₂`, `span {u₂, u₃} = W`
  have hu₃_span : u₃ ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := hu₃W
  rw [Submodule.mem_span_pair] at hu₃_span
  obtain ⟨a, b, hab⟩ := hu₃_span
  have hu1_x' : ⟪u₁, x'⟫ < 1 := by
    have hc1 : ⟪u₁, c u₂⟫ < 1 := (hc_rel u₂ hu₂).2.2 u₁ hu₁ hne
    dsimp only [x']; rw [hv_eq u₂ hu₂, two_smul, inner_sub_right, inner_add_right, hx.2.1]; linarith
  have hu3_x : ⟪u₃, x⟫ < 1 := by
    have hc3 : ⟪u₃, c u₂⟫ < 1 := (hc_rel u₂ hu₂).2.2 u₃ hu₃H hu₃_ne2
    have h1 : ⟪u₃, x'⟫ = 1 := (mem_activeNormals.mp hu₃_act).2
    dsimp only [x'] at h1; rw [hv_eq u₂ hu₂, two_smul, inner_sub_right, inner_add_right] at h1; linarith
  have ha_neg : a < 0 := by
    have hdiff : ⟪u₃, x' - x⟫ = a * ⟪u₁, x' - x⟫ + b * ⟪u₂, x' - x⟫ := by
      rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h2 : ⟪u₂, x' - x⟫ = 0 := by rw [inner_sub_right, hx'F2.2, hx.2.2.1, sub_self]
    have h1 : ⟪u₁, x' - x⟫ < 0 := by rw [inner_sub_right, hx.2.1]; linarith
    have h3 : 0 < ⟪u₃, x' - x⟫ := by rw [inner_sub_right, (mem_activeNormals.mp hu₃_act).2]; linarith
    rw [h2, mul_zero, add_zero] at hdiff
    nlinarith
  have hW_eq : W ≤ Submodule.span ℝ ({u₂, u₃} : Set _) := by
    rw [Submodule.span_le]
    intro w hw
    rcases hw with rfl | rfl
    · rw [SetLike.mem_coe, Submodule.mem_span_pair]
      refine ⟨-b / a, 1 / a, ?_⟩
      rw [← hab, smul_add, smul_smul, smul_smul]
      have hca : 1 / a * a = 1 := by field_simp [ha_neg.ne]
      have hcb : -b / a + 1 / a * b = 0 := by field_simp [ha_neg.ne]; ring
      calc (-b / a) • u₂ + ((1 / a * a) • w + (1 / a * b) • u₂)
          = (1 / a * a) • w + (-b / a + 1 / a * b) • u₂ := by rw [add_smul]; abel
        _ = w := by rw [hca, hcb, one_smul, zero_smul, add_zero]
    · exact Submodule.subset_span (Set.mem_insert _ _)
  have hpair := active_eq_pair_of_finrank_two (Nat.succ_pos _) hu₂_act hu₃_act hu₃_ne2.symm
    (fun u hu => hW_eq (hact_W u hu))
  refine ⟨u₃, hu₃H, hu₃W, hu₃_ne2, ⟨hx'F2.1, hx'F2.2, (mem_activeNormals.mp hu₃_act).2, fun u' hu' h2' h3' => ?_⟩,
    a, b, ha_neg, hab.symm⟩
  have hle : ⟪u', x'⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hx'F2.1 u' hu'
  refine lt_of_le_of_ne hle fun heq => ?_
  rcases hpair u' (mem_activeNormals.mpr ⟨hu', heq⟩) with rfl | rfl
  · exact h2' rfl
  · exact h3' rfl

/-- No belt normal can lie strictly inside the positive cone spanned by two consecutive active
belt normals of a ridge. -/
lemma no_belt_normal_between {d : ℕ} (hd : 0 < d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    {e₁ e₂ u_a u_b u' x : EuclideanSpace ℝ (Fin d)}
    (h_span : ∀ w ∈ ({u_a, u_b, u'} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (hu_aH : u_a ∈ facetNormals S) (hu_bH : u_b ∈ facetNormals S) (hu'H : u' ∈ facetNormals S)
    (hx : x ∈ relintRidge S u_a u_b)
    (hab : 0 < det2 e₁ e₂ u_a u_b)
    (h1 : 0 < det2 e₁ e₂ u_a u') (h2 : 0 < det2 e₁ e₂ u' u_b) : False := by
  set D := det2 e₁ e₂ u_a u_b
  set c₁ := det2 e₁ e₂ u' u_b / D
  set c₂ := det2 e₁ e₂ u_a u' / D
  have hc₁ : 0 < c₁ := div_pos h2 hab
  have hc₂ : 0 < c₂ := div_pos h1 hab
  have hcomb : u' = c₁ • u_a + c₂ • u_b := by
    have hsp_a := h_span u_a (Set.mem_insert _ _)
    have hsp_b := h_span u_b (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hsp_u := h_span u' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [hsp_u]; conv_rhs => rw [hsp_a, hsp_b]
    have h1' : ⟪e₁, u'⟫ = c₁ * ⟪e₁, u_a⟫ + c₂ * ⟪e₁, u_b⟫ := by
      have hD : D ≠ 0 := hab.ne'
      dsimp only [c₁, c₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
      dsimp only [D, det2]; ring
    have h2' : ⟪e₂, u'⟫ = c₁ * ⟪e₂, u_a⟫ + c₂ * ⟪e₂, u_b⟫ := by
      have hD : D ≠ 0 := hab.ne'
      dsimp only [c₁, c₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
      dsimp only [D, det2]; ring
    rw [h1', h2']; module
  obtain ⟨y, hy⟩ := relintFacet_nonempty hd hu'H
  have hya : ⟪u_a, y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hy.1 u_a hu_aH
  have hyb : ⟪u_b, y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals h0 _).mp hy.1 u_b hu_bH
  have hy' : 1 = c₁ * ⟪u_a, y⟫ + c₂ * ⟪u_b, y⟫ := by
    have := hy.2.1; rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left] at this; exact this.symm
  have hsum_ge : 1 ≤ c₁ + c₂ := by nlinarith
  have hne_a : u' ≠ u_a := by intro h; rw [h] at h1; dsimp only [det2] at h1; linarith
  have hne_b : u' ≠ u_b := by intro h; rw [h] at h2; dsimp only [det2] at h2; linarith
  have hx' : ⟪u', x⟫ < 1 := hx.2.2.2 u' hu'H hne_a hne_b
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.2.1, hx.2.2.1] at hx'
  linarith

/-- Cyclic ordering and ridge-reflection structure of a belt of facet normals lying in the
2D plane `W = span {u₁, u₂}` of a ridge `relintRidge S u₁ u₂`. -/
lemma belt_cyclic_structure {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂) :
    let W := Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin (k + 2))))
    ∃ (e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))) (m : ℕ) (_ : 2 ≤ m)
      (u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2)))
      (θ : Fin (2 * m) → ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      e₁ ∈ W ∧ e₂ ∈ W ∧ (∀ w ∈ W, w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂) ∧
      Function.Injective u ∧
      (∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ ∃ j, u j = w) ∧
      u ⟨0, by omega⟩ = u₁ ∧
      u ⟨1, by omega⟩ = u₂ ∧
      (∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j) ∧
      (∀ j : Fin (2 * m), θ j = planeAng e₁ e₂ (u j)) ∧
      StrictMono θ ∧
      θ ⟨0, by omega⟩ = 0 ∧
      (∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi) ∧
      (∀ j : Fin (2 * m), ∃ x ∈ relintRidge S (u j) (u ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩), True) := by
  classical
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have hu₁_ne : u₁ ≠ 0 := facetNormal_ne_zero (Nat.succ_pos _) hu₁
  have hnotpar : ∀ t : ℝ, u₂ ≠ t • u₁ := by
    intro t ht
    have h1 := hx₀.2.1; have h2 := hx₀.2.2.1
    rw [ht, real_inner_smul_left, h1, mul_one] at h2
    rw [h2, one_smul] at ht; exact hne ht.symm
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂, he₁W, he₂W, he₁_eq, he₂_u₂, hW_span⟩ :=
    exists_plane_orthonormal_basis hu₁_ne hnotpar
  let B : Finset (EuclideanSpace ℝ (Fin (k + 2))) := (facetNormals S).filter (fun w => w ∈ W)
  have hB_mem : ∀ w, w ∈ B ↔ w ∈ facetNormals S ∧ w ∈ W := fun w => by simp [B]
  have hB_symm : ∀ w ∈ B, -w ∈ B := fun w hw => by
    rw [hB_mem] at hw ⊢
    exact ⟨(neg_mem_facetNormals_of_symm hS_symm).mpr hw.1, Submodule.neg_mem W hw.2⟩
  have hB_ne0 : ∀ w ∈ B, w ≠ 0 := fun w hw => facetNormal_ne_zero (Nat.succ_pos _) (hB_mem w |>.mp hw).1
  -- `planeAng e₁ e₂` is injective on `B`!
  have hang_inj : Set.InjOn (planeAng e₁ e₂) (B : Set _) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1_mem := (hB_mem w₁).mp hw₁
    have h2_mem := (hB_mem w₂).mp hw₂
    have h1_ne := hB_ne0 w₁ hw₁
    have h2_ne := hB_ne0 w₂ hw₂
    obtain ⟨hc1, hs1⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span w₁ h1_mem.2) h1_ne
    obtain ⟨hc2, hs2⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span w₂ h2_mem.2) h2_ne
    rw [heq] at hc1 hs1
    have hpos1 : 0 < ‖w₁‖ := norm_pos_iff.mpr h1_ne
    have hpos2 : 0 < ‖w₂‖ := norm_pos_iff.mpr h2_ne
    have hsmul : w₂ = (‖w₂‖ / ‖w₁‖) • w₁ := by
      have ha : ⟪e₁, w₂⟫ = ‖w₂‖ / ‖w₁‖ * ⟪e₁, w₁⟫ := by
        have h : ⟪e₁, w₁⟫ / ‖w₁‖ = ⟪e₁, w₂⟫ / ‖w₂‖ := hc1.symm.trans hc2
        field_simp [hpos1.ne', hpos2.ne'] at h ⊢; linarith
      have hb : ⟪e₂, w₂⟫ = ‖w₂‖ / ‖w₁‖ * ⟪e₂, w₁⟫ := by
        have h : ⟪e₂, w₁⟫ / ‖w₁‖ = ⟪e₂, w₂⟫ / ‖w₂‖ := hs1.symm.trans hs2
        field_simp [hpos1.ne', hpos2.ne'] at h ⊢; linarith
      calc w₂ = ⟪e₁, w₂⟫ • e₁ + ⟪e₂, w₂⟫ • e₂ := hW_span w₂ h2_mem.2
        _ = (‖w₂‖ / ‖w₁‖) • (⟪e₁, w₁⟫ • e₁ + ⟪e₂, w₁⟫ • e₂) := by rw [ha, hb, smul_add, smul_smul, smul_smul]
        _ = (‖w₂‖ / ‖w₁‖) • w₁ := by rw [← hW_span w₁ h1_mem.2]
    exact facetNormal_not_pos_smul (Nat.succ_pos _) h0 h1_mem.1 h2_mem.1 _ (div_pos hpos2 hpos1) hsmul
  -- Split `B` into `B_low` (`ang < π`) and `B_high` (`π ≤ ang`)
  let B_low : Finset (EuclideanSpace ℝ (Fin (k + 2))) := B.filter (fun w => planeAng e₁ e₂ w < Real.pi)
  let B_high : Finset (EuclideanSpace ℝ (Fin (k + 2))) := B.filter (fun w => Real.pi ≤ planeAng e₁ e₂ w)
  have hB_high_eq : B_high = B_low.image (fun w => -w) := by
    ext w; simp only [B_high, B_low, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hwB, hge⟩
      refine ⟨-w, ⟨hB_symm w hwB, ?_⟩, neg_neg w⟩
      have h1 := (planeAng_neg (hW_span w (hB_mem w |>.mp hwB).2) (hB_ne0 w hwB)).2 hge
      have hlt := (planeAng_mem_Ico e₁ e₂ w).2
      linarith
    · rintro ⟨y, ⟨hyB, hlt⟩, rfl⟩
      refine ⟨hB_symm y hyB, ?_⟩
      have h1 := (planeAng_neg (hW_span y (hB_mem y |>.mp hyB).2) (hB_ne0 y hyB)).1 hlt
      have hge := (planeAng_mem_Ico e₁ e₂ y).1
      linarith
  set m : ℕ := B_low.card
  have hu₁_ang : planeAng e₁ e₂ u₁ = 0 := by
    have h1 : ⟪e₁, u₁⟫ = ‖u₁‖ := by
      rw [he₁_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [(norm_pos_iff.mpr hu₁_ne).ne']
    have h2 : ⟪e₂, u₁⟫ = 0 := by
      have : u₁ = ‖u₁‖ • e₁ := by
        rw [he₁_eq, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hu₁_ne).ne', one_smul]
      rw [this, inner_smul_right, real_inner_comm, he₁₂, mul_zero]
    dsimp only [planeAng]
    have hz : (⟨⟪e₁, u₁⟫, ⟪e₂, u₁⟫⟩ : ℂ) = (‖u₁‖ : ℂ) := by apply Complex.ext <;> simp [h1, h2]
    rw [hz, Complex.arg_ofReal_of_nonneg (norm_nonneg _), if_pos le_rfl]
  have hu₂_ang_pos : 0 < planeAng e₁ e₂ u₂ ∧ planeAng e₁ e₂ u₂ < Real.pi := by
    have h2_mem : u₂ ∈ B := (hB_mem u₂).mpr ⟨hu₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    have h2_ne : u₂ ≠ 0 := hB_ne0 u₂ h2_mem
    obtain ⟨_, hs2⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span u₂ (hB_mem u₂ |>.mp h2_mem).2) h2_ne
    have hsin : 0 < Real.sin (planeAng e₁ e₂ u₂) := by rw [hs2]; exact div_pos he₂_u₂ (norm_pos_iff.mpr h2_ne)
    have hmem := planeAng_mem_Ico e₁ e₂ u₂
    constructor
    · refine lt_of_le_of_ne hmem.1 fun h0' => ?_
      rw [← h0', Real.sin_zero] at hsin; exact lt_irrefl _ hsin
    · by_contra hge; push Not at hge
      have hsin_le : Real.sin (planeAng e₁ e₂ u₂) ≤ 0 :=
        sin_nonpos_of_pi_le hge hmem.2.le
      linarith
  have hu₁_low : u₁ ∈ B_low := Finset.mem_filter.mpr
    ⟨(hB_mem u₁).mpr ⟨hu₁, Submodule.subset_span (Set.mem_insert _ _)⟩, by rw [hu₁_ang]; exact Real.pi_pos⟩
  have hu₂_low : u₂ ∈ B_low := Finset.mem_filter.mpr
    ⟨(hB_mem u₂).mpr ⟨hu₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩, hu₂_ang_pos.2⟩
  have hm_ge2 : 2 ≤ m := by
    have hsub : ({u₁, u₂} : Finset _) ⊆ B_low := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hcard : ({u₁, u₂} : Finset _).card = 2 := Finset.card_pair hne
    rw [← hcard]; exact Finset.card_le_card hsub
  -- Sort `B_low.image (planeAng e₁ e₂)` strictly increasing as `θ_low : Fin m ↪o ℝ`
  let A_low : Finset ℝ := B_low.image (planeAng e₁ e₂)
  have hA_low_card : A_low.card = m :=
    Finset.card_image_of_injOn (hang_inj.mono (by intro w hw; exact (Finset.mem_filter.mp hw).1))
  let θ_low : Fin m ↪o ℝ := A_low.orderEmbOfFin hA_low_card
  have hex_u_low : ∀ j : Fin m, ∃ w ∈ B_low, planeAng e₁ e₂ w = θ_low j := fun j => by
    have hmem : θ_low j ∈ A_low := A_low.orderEmbOfFin_mem hA_low_card j
    exact Finset.mem_image.mp hmem
  choose u_low hu_low_mem hu_low_ang using hex_u_low
  -- Define `u : Fin (2 * m) → V` and `θ : Fin (2 * m) → ℝ`
  let u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2)) := fun j =>
    if h : j.1 < m then u_low ⟨j.1, h⟩ else -u_low ⟨j.1 - m, by omega⟩
  let θ : Fin (2 * m) → ℝ := fun j => planeAng e₁ e₂ (u j)
  have hu_mem_B : ∀ j, u j ∈ B := fun j => by
    dsimp only [u]; split_ifs with h
    · exact (Finset.mem_filter.mp (hu_low_mem ⟨j.1, h⟩)).1
    · exact hB_symm _ (Finset.mem_filter.mp (hu_low_mem ⟨j.1 - m, by omega⟩)).1
  have hθ_low : ∀ j : Fin m, θ ⟨j.1, by omega⟩ = θ_low j := fun j => by
    dsimp only [θ, u]; rw [dif_pos j.2]; exact hu_low_ang j
  have hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi := fun j => by
    dsimp only [θ, u]
    rw [dif_neg (by omega), dif_pos j.2]
    have hsub : j.1 + m - m = j.1 := by omega
    have hfin : (⟨j.1 + m - m, by omega⟩ : Fin m) = j := Fin.ext hsub
    rw [hfin]
    have hmem := hu_low_mem j
    have hB' := (Finset.mem_filter.mp hmem).1
    have hlt := (Finset.mem_filter.mp hmem).2
    exact (planeAng_neg (hW_span _ (hB_mem _ |>.mp hB').2) (hB_ne0 _ hB')).1 hlt
  have hθ_strict : StrictMono θ := by
    intro a b hab
    have ha_lt := a.2; have hb_lt := b.2
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · have ha' : a = ⟨a.1, by omega⟩ := rfl
      have hb' : b = ⟨b.1, by omega⟩ := rfl
      rw [ha', hb', hθ_low ⟨a.1, ha⟩, hθ_low ⟨b.1, hb⟩]
      exact θ_low.strictMono (show (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ from hab)
    · have ha' : a = ⟨a.1, by omega⟩ := rfl
      have hb' : b = ⟨(b.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb', hθ_high ⟨b.1 - m, by omega⟩]
      have h1 : θ a < Real.pi := by
        dsimp only [θ, u]; rw [dif_pos ha]; exact (Finset.mem_filter.mp (hu_low_mem ⟨a.1, ha⟩)).2
      have h2 : 0 ≤ θ ⟨b.1 - m, by omega⟩ := (planeAng_mem_Ico e₁ e₂ _).1
      linarith
    · have : a.1 < b.1 := hab; omega
    · have ha' : a = ⟨(a.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hb' : b = ⟨(b.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha', hb', hθ_high ⟨a.1 - m, by omega⟩, hθ_high ⟨b.1 - m, by omega⟩,
        hθ_low ⟨a.1 - m, by omega⟩, hθ_low ⟨b.1 - m, by omega⟩]
      have hlt : θ_low ⟨a.1 - m, by omega⟩ < θ_low ⟨b.1 - m, by omega⟩ :=
        θ_low.strictMono (show (⟨a.1 - m, by omega⟩ : Fin m) < ⟨b.1 - m, by omega⟩ by
          have : a.1 < b.1 := hab; change a.1 - m < b.1 - m; omega)
      linarith
  have hu_inj : Function.Injective u := fun a b hab => by
    have : θ a = θ b := by dsimp only [θ]; rw [hab]
    exact hθ_strict.injective this
  have hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ ∃ j, u j = w := fun w => by
    rw [← hB_mem]
    constructor
    · intro hwB
      by_cases hlt : planeAng e₁ e₂ w < Real.pi
      · have hw_low : w ∈ B_low := Finset.mem_filter.mpr ⟨hwB, hlt⟩
        have hmemA : planeAng e₁ e₂ w ∈ A_low := Finset.mem_image_of_mem _ hw_low
        have hrange := A_low.range_orderEmbOfFin hA_low_card
        have hmemR : planeAng e₁ e₂ w ∈ Set.range θ_low := by rw [hrange]; exact hmemA
        obtain ⟨j, hj⟩ := hmemR
        refine ⟨⟨j.1, by omega⟩, ?_⟩
        dsimp only [u]; rw [dif_pos j.2]
        exact hang_inj (Finset.mem_filter.mp (hu_low_mem j)).1 hwB ((hu_low_ang j).trans hj)
      · push Not at hlt
        have hw_high : w ∈ B_high := Finset.mem_filter.mpr ⟨hwB, hlt⟩
        rw [hB_high_eq] at hw_high
        obtain ⟨y, hy_low, rfl⟩ := Finset.mem_image.mp hw_high
        have hmemA : planeAng e₁ e₂ y ∈ A_low := Finset.mem_image_of_mem _ hy_low
        have hrange := A_low.range_orderEmbOfFin hA_low_card
        have hmemR : planeAng e₁ e₂ y ∈ Set.range θ_low := by rw [hrange]; exact hmemA
        obtain ⟨j, hj⟩ := hmemR
        refine ⟨⟨j.1 + m, by omega⟩, ?_⟩
        dsimp only [u]; rw [dif_neg (by omega)]
        have hfin : (⟨j.1 + m - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
        rw [hfin]
        have hy_eq : u_low j = y := hang_inj (Finset.mem_filter.mp (hu_low_mem j)).1
          (Finset.mem_filter.mp hy_low).1 ((hu_low_ang j).trans hj)
        rw [hy_eq]
    · rintro ⟨j, rfl⟩; exact hu_mem_B j
  have hu_neg : ∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j := by
    intro j
    have hj_lt := j.2
    by_cases hj : j.1 < m
    · have hmod : (j.1 + m) % (2 * m) = j.1 + m := Nat.mod_eq_of_lt (by omega)
      dsimp only [u]
      simp only [hmod, dif_neg (show ¬(j.1 + m < m) by omega), dif_pos hj]
      have hfin : (⟨j.1 + m - m, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
    · have hmod : (j.1 + m) % (2 * m) = j.1 - m := by
        have h1 : j.1 + m = (j.1 - m) + 2 * m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      dsimp only [u]
      simp only [hmod, dif_pos (show j.1 - m < m by omega), dif_neg hj, neg_neg]
  have hu0 : u ⟨0, by omega⟩ = u₁ := by
    obtain ⟨j, hj⟩ := (hu_surj u₁).mp ⟨hu₁, Submodule.subset_span (Set.mem_insert _ _)⟩
    have hj0 : j = ⟨0, by omega⟩ := by
      by_contra hne0
      have hgt : (⟨0, by omega⟩ : Fin (2 * m)) < j := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      have hlt : θ ⟨0, by omega⟩ < θ j := hθ_strict hgt
      have hge0 : 0 ≤ θ ⟨0, by omega⟩ := (planeAng_mem_Ico e₁ e₂ _).1
      have hθj : θ j = 0 := by dsimp only [θ]; rw [hj]; exact hu₁_ang
      linarith
    rw [← hj0, hj]
  have hθ0 : θ ⟨0, by omega⟩ = 0 := by dsimp only [θ]; rw [hu0]; exact hu₁_ang
  -- Helper: positive `det2` for `0 < θ b - θ a < π` (or wrapped mod `2π`)
  have hdet2_pos_of_ang : ∀ a b : Fin (2 * m),
      (0 < θ b - θ a ∧ θ b - θ a < Real.pi) ∨ (0 < θ b + 2 * Real.pi - θ a ∧ θ b + 2 * Real.pi - θ a < Real.pi) →
      0 < det2 e₁ e₂ (u a) (u b) := by
    intro a b hcond
    have haB := hu_mem_B a; have hbB := hu_mem_B b
    rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hB_mem _ |>.mp haB).2) (hB_ne0 _ haB)
      (hW_span _ (hB_mem _ |>.mp hbB).2) (hB_ne0 _ hbB)]
    have hna : 0 < ‖u a‖ := norm_pos_iff.mpr (hB_ne0 _ haB)
    have hnb : 0 < ‖u b‖ := norm_pos_iff.mpr (hB_ne0 _ hbB)
    have hsin : 0 < Real.sin (θ b - θ a) := by
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      · rw [← Real.sin_add_two_pi (θ b - θ a), show θ b - θ a + 2 * Real.pi = θ b + 2 * Real.pi - θ a by ring]
        exact Real.sin_pos_of_pos_of_lt_pi h1 h2
    exact mul_pos (mul_pos hna hnb) hsin
  -- `u 1 = u₂` via `no_belt_normal_between`
  have hu1 : u ⟨1, by omega⟩ = u₂ := by
    obtain ⟨j₂, hj₂⟩ := (hu_surj u₂).mp ⟨hu₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    have hj₂_pos : 0 < j₂.1 := by
      by_contra h0'; push Not at h0'
      have : j₂ = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero h0')
      rw [this, hu0] at hj₂; exact hne hj₂
    have hj₂_eq1 : j₂.1 = 1 := by
      by_contra hne1
      have hgt1 : 1 < j₂.1 := by omega
      have h1lt : (⟨0, by omega⟩ : Fin (2 * m)) < ⟨1, by omega⟩ := by change 0 < 1; omega
      have h2lt : (⟨1, by omega⟩ : Fin (2 * m)) < j₂ := hgt1
      have hθ1_gt : 0 < θ ⟨1, by omega⟩ := by rw [← hθ0]; exact hθ_strict h1lt
      have hθ1_lt : θ ⟨1, by omega⟩ < θ j₂ := hθ_strict h2lt
      have hθ2_lt : θ j₂ < Real.pi := by dsimp only [θ]; rw [hj₂]; exact hu₂_ang_pos.2
      have hdet02 : 0 < det2 e₁ e₂ (u ⟨0, by omega⟩) (u j₂) :=
        hdet2_pos_of_ang _ _ (Or.inl ⟨by linarith, by linarith⟩)
      have hdet01 : 0 < det2 e₁ e₂ (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) :=
        hdet2_pos_of_ang _ _ (Or.inl ⟨by linarith, by linarith⟩)
      have hdet12 : 0 < det2 e₁ e₂ (u ⟨1, by omega⟩) (u j₂) :=
        hdet2_pos_of_ang _ _ (Or.inl ⟨by linarith, by linarith⟩)
      rw [hu0] at hdet02 hdet01
      rw [hj₂] at hdet02 hdet12
      have h1B : u ⟨1, by omega⟩ ∈ B := hu_mem_B ⟨1, by omega⟩
      exact no_belt_normal_between (Nat.succ_pos _) h0
        (fun w hw => hW_span w (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          · exact (hB_mem _ |>.mp h1B).2))
        hu₁ hu₂ (hB_mem _ |>.mp h1B).1 hx₀ hdet02 hdet01 hdet12
    have : j₂ = ⟨1, by omega⟩ := Fin.ext hj₂_eq1
    rw [← this, hj₂]
  -- By induction on `t : ℕ`, every consecutive pair `(u t, u (t + 1))` has a nonempty `relintRidge`
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hdet_next : ∀ j : Fin (2 * m), 0 < det2 e₁ e₂ (u j) (u (nextIdx j)) := by
    intro j
    have hj_lt := j.2
    by_cases hlast : j.1 + 1 < 2 * m
    · have hmod : (nextIdx j).1 = j.1 + 1 := Nat.mod_eq_of_lt hlast
      have hlt : θ j < θ (nextIdx j) := hθ_strict (show j < nextIdx j by change j.1 < (nextIdx j).1; omega)
      have hdiff_lt : θ (nextIdx j) - θ j < Real.pi := by
        by_cases hjm : j.1 < m
        · have hne_lt : nextIdx j < ⟨j.1 + m, by omega⟩ := by
            change (nextIdx j).1 < j.1 + m; omega
          have h1 := hθ_strict hne_lt
          rw [hθ_high ⟨j.1, hjm⟩] at h1; linarith
        · have hlt2 : θ (nextIdx j) < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ _).2
          have hge1 : Real.pi ≤ θ j := by
            have hj_eq : j = ⟨(j.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hj_eq, hθ_high ⟨j.1 - m, by omega⟩]
            linarith [(planeAng_mem_Ico e₁ e₂ (u ⟨j.1 - m, by omega⟩)).1]
          linarith
      exact hdet2_pos_of_ang j (nextIdx j) (Or.inl ⟨by linarith, hdiff_lt⟩)
    · have hj_last : j.1 = 2 * m - 1 := by omega
      have hmod : nextIdx j = ⟨0, by omega⟩ := Fin.ext (by
        change (j.1 + 1) % (2 * m) = 0; rw [show j.1 + 1 = 2 * m by omega, Nat.mod_self])
      rw [hmod]
      have hθ_ge : Real.pi < θ j := by
        have hlt_m : (⟨m, by omega⟩ : Fin (2 * m)) < j := by change m < j.1; omega
        have h1 := hθ_strict hlt_m
        have hm_eq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨0 + m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hm_eq, hθ_high ⟨0, by omega⟩, hθ0, zero_add] at h1
        exact h1
      have hθ_lt : θ j < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ _).2
      exact hdet2_pos_of_ang j ⟨0, by omega⟩ (Or.inr ⟨by linarith [hθ0], by linarith [hθ0]⟩)
  have hridge_all : ∀ t : ℕ, ∃ x ∈ relintRidge S
      (u ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩)
      (u (nextIdx ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩)), True := by
    intro t
    induction t with
    | zero =>
      refine ⟨x₀, ?_, trivial⟩
      have h0' : (⟨0 % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext (by simp)
      have h1' : nextIdx ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
      rw [h0', h1', hu0, hu1]; exact hx₀
    | succ t ih =>
      obtain ⟨x, hx, _⟩ := ih
      set j : Fin (2 * m) := ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩
      set j1 : Fin (2 * m) := nextIdx j
      have hj1_eq : (⟨(t + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = j1 := by
        apply Fin.ext; dsimp only [j1, nextIdx, j]; simp [Nat.add_mod]
      rw [hj1_eq]
      have hjH : u j ∈ facetNormals S := (hB_mem _ |>.mp (hu_mem_B j)).1
      have hj1H : u j1 ∈ facetNormals S := (hB_mem _ |>.mp (hu_mem_B j1)).1
      have hj_ne : u j ≠ u j1 := fun h => by
        have hdet := hdet_next j
        rw [h] at hdet; dsimp only [det2] at hdet; linarith
      obtain ⟨u₃, hu₃H, hu₃_sp, hu₃_ne, hx', a, b, ha_neg, hu₃_eq⟩ :=
        ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm hjH hj1H hj_ne hx
      have hu₃W : u₃ ∈ W := by
        have hsub : Submodule.span ℝ ({u j, u j1} : Set _) ≤ W := by
          rw [Submodule.span_le]; intro w hw
          rcases hw with rfl | rfl
          · exact (hB_mem _ |>.mp (hu_mem_B j)).2
          · exact (hB_mem _ |>.mp (hu_mem_B j1)).2
        exact hsub hu₃_sp
      obtain ⟨j₃, hj₃⟩ := (hu_surj u₃).mp ⟨hu₃H, hu₃W⟩
      have hdet13 : 0 < det2 e₁ e₂ (u j1) (u j₃) := by
        rw [hj₃, hu₃_eq]
        have hlin : det2 e₁ e₂ (u j1) (a • u j + b • u j1) = (-a) * det2 e₁ e₂ (u j) (u j1) := by
          dsimp only [det2]
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, inner_smul_right]; ring
        rw [hlin]
        exact mul_pos (by linarith) (hdet_next j)
      -- Prove `j₃ = nextIdx j1` via `no_belt_normal_between`
      have hj₃_eq : j₃ = nextIdx j1 := by
        by_contra hne3
        -- Show `nextIdx j1` lies strictly between `j1` and `j₃` in angle!
        set j2 := nextIdx j1
        have hdet12 : 0 < det2 e₁ e₂ (u j1) (u j2) := hdet_next j1
        have hsin_pos : 0 < Real.sin (θ j₃ - θ j1) := by
          rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hB_mem _ |>.mp (hu_mem_B j1)).2)
            (hB_ne0 _ (hu_mem_B j1)) (hW_span _ (hB_mem _ |>.mp (hu_mem_B j₃)).2)
            (hB_ne0 _ (hu_mem_B j₃))] at hdet13
          have hna : 0 < ‖u j1‖ := norm_pos_iff.mpr (hB_ne0 _ (hu_mem_B j1))
          have hnb : 0 < ‖u j₃‖ := norm_pos_iff.mpr (hB_ne0 _ (hu_mem_B j₃))
          nlinarith [mul_pos hna hnb]
        have hgap13 : (0 < θ j₃ - θ j1 ∧ θ j₃ - θ j1 < Real.pi) ∨
            (0 < θ j₃ + 2 * Real.pi - θ j1 ∧ θ j₃ + 2 * Real.pi - θ j1 < Real.pi) := by
          have hm1_ge : 0 ≤ θ j1 := (planeAng_mem_Ico e₁ e₂ (u j1)).1
          have hm1_lt : θ j1 < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ (u j1)).2
          have hm3_ge : 0 ≤ θ j₃ := (planeAng_mem_Ico e₁ e₂ (u j₃)).1
          have hm3_lt : θ j₃ < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ (u j₃)).2
          by_cases hle : θ j1 ≤ θ j₃
          · refine Or.inl ⟨lt_of_le_of_ne (by linarith) fun h => by
              have : θ j₃ - θ j1 = 0 := by linarith
              rw [this, Real.sin_zero] at hsin_pos; exact lt_irrefl _ hsin_pos, ?_⟩
            by_contra hge; push Not at hge
            have : Real.sin (θ j₃ - θ j1) ≤ 0 := sin_nonpos_of_pi_le hge (by linarith)
            linarith
          · push Not at hle
            refine Or.inr ⟨by linarith, ?_⟩
            by_contra hge; push Not at hge
            have hsin' : Real.sin (θ j₃ + 2 * Real.pi - θ j1) ≤ 0 :=
              sin_nonpos_of_pi_le hge (by linarith)
            have heq' : Real.sin (θ j₃ + 2 * Real.pi - θ j1) = Real.sin (θ j₃ - θ j1) := by
              rw [show θ j₃ + 2 * Real.pi - θ j1 = (θ j₃ - θ j1) + 2 * Real.pi by ring, Real.sin_add_two_pi]
            linarith
        have hdet23 : 0 < det2 e₁ e₂ (u j2) (u j₃) := by
          rcases hgap13 with ⟨hpos, hlt⟩ | ⟨hpos, hlt⟩
          · have hj1_lt_j3 : j1 < j₃ := hθ_strict.lt_iff_lt.mp (by linarith)
            have hj2_lt_j3 : j2 < j₃ := by
              have hle : j1.1 + 1 ≤ j₃.1 := hj1_lt_j3
              have hlt2m : j1.1 + 1 < 2 * m := lt_of_le_of_lt hle j₃.2
              have hj2_val : j2.1 = j1.1 + 1 := Nat.mod_eq_of_lt hlt2m
              exact lt_of_le_of_ne (by change j2.1 ≤ j₃.1; omega) (fun h => hne3 h.symm)
            have hθ12 : θ j1 < θ j2 := hθ_strict (show j1 < j2 by
              have : j1.1 + 1 < 2 * m := lt_of_le_of_lt hj1_lt_j3 j₃.2
              change j1.1 < (j1.1 + 1) % (2 * m); rw [Nat.mod_eq_of_lt this]; omega)
            have hθ23 : θ j2 < θ j₃ := hθ_strict hj2_lt_j3
            exact hdet2_pos_of_ang j2 j₃ (Or.inl ⟨by linarith, by linarith⟩)
          · by_cases hlast : j1.1 + 1 < 2 * m
            · have hj2_val : j2.1 = j1.1 + 1 := Nat.mod_eq_of_lt hlast
              have hθ12 : θ j1 < θ j2 := hθ_strict (show j1 < j2 by change j1.1 < j2.1; omega)
              have hθ2_lt : θ j2 < 2 * Real.pi := (planeAng_mem_Ico e₁ e₂ _).2
              exact hdet2_pos_of_ang j2 j₃ (Or.inr ⟨by linarith [(planeAng_mem_Ico e₁ e₂ (u j₃)).1], by linarith⟩)
            · have hj2_0 : j2 = ⟨0, by omega⟩ := Fin.ext (by
                change (j1.1 + 1) % (2 * m) = 0; rw [show j1.1 + 1 = 2 * m by omega, Nat.mod_self])
              have hj2_lt_j3 : j2 < j₃ := by
                rw [hj2_0]; exact Nat.pos_of_ne_zero (fun h => hne3 (by rw [hj2_0]; exact Fin.ext h))
              have hθ23 : θ j2 < θ j₃ := hθ_strict hj2_lt_j3
              have hθ2_0 : θ j2 = 0 := by rw [hj2_0]; exact hθ0
              exact hdet2_pos_of_ang j2 j₃ (Or.inl ⟨by linarith, by linarith [(planeAng_mem_Ico e₁ e₂ (u j1)).2]⟩)
        exact no_belt_normal_between (Nat.succ_pos _) h0
          (fun w hw => hW_span w (by
            rcases hw with rfl | rfl | rfl
            · exact (hB_mem _ |>.mp (hu_mem_B j1)).2
            · exact (hB_mem _ |>.mp (hu_mem_B j₃)).2
            · exact (hB_mem _ |>.mp (hu_mem_B j2)).2))
          hj1H (hB_mem _ |>.mp (hu_mem_B j₃)).1 (hB_mem _ |>.mp (hu_mem_B j2)).1
          (by rwa [← hj₃] at hx') hdet13 hdet12 hdet23
      rw [← hj₃_eq, hj₃]; exact ⟨v (u j1) - x, hx', trivial⟩
  refine ⟨e₁, e₂, m, hm_ge2, u, θ, he₁, he₂, he₁₂, he₁W, he₂W, hW_span, hu_inj, hu_surj,
    hu0, hu1, hu_neg, fun _ => rfl, hθ_strict, hθ0, hθ_high, fun j => ?_⟩
  obtain ⟨x, hx, _⟩ := hridge_all j.1
  have hmod : (⟨j.1 % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  rw [hmod] at hx
  exact ⟨x, hx, trivial⟩

/- ### Section 5B: Belt Length `{4, 6}` and the 6-Belt Relation `v₀ - v₁ + v₂ = 0` -/

/-- The open arc `(a, b)` wrapped modulo `2π` into `[0, 2π)`. -/
def arcOpen (a b : ℝ) : Set ℝ :=
  {t ∈ Ico 0 (2 * Real.pi) | ∃ n : ℤ, t + (n : ℝ) * (2 * Real.pi) ∈ Ioo a b}

lemma arcOpen_measurableSet (a b : ℝ) : MeasurableSet (arcOpen a b) := by
  have heq : arcOpen a b = Ico 0 (2 * Real.pi) ∩
      ⋃ n : ℤ, (fun t : ℝ => t + (n : ℝ) * (2 * Real.pi)) ⁻¹' Ioo a b := by
    ext t; constructor
    · rintro ⟨ht, n, hn⟩; exact ⟨ht, Set.mem_iUnion.mpr ⟨n, hn⟩⟩
    · rintro ⟨ht, h⟩; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h; exact ⟨ht, n, hn⟩
  rw [heq]
  exact measurableSet_Ico.inter (MeasurableSet.iUnion fun _ =>
    measurableSet_Ioo.preimage (measurable_id.add_const _))

lemma volume_arcOpen {a b : ℝ} (hab : a < b) (hle : b - a ≤ 2 * Real.pi) :
    volume (arcOpen a b) = ENNReal.ofReal (b - a) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊a / (2 * Real.pi)⌋
  set a' : ℝ := a - (k : ℝ) * (2 * Real.pi)
  set b' : ℝ := b - (k : ℝ) * (2 * Real.pi)
  have ha'0 : 0 ≤ a' := by
    have h1 : (k : ℝ) ≤ a / (2 * Real.pi) := Int.floor_le _
    rw [le_div_iff₀ h2pi] at h1; dsimp only [a']; linarith
  have ha'2 : a' < 2 * Real.pi := by
    have h1 : a / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ h2pi] at h1; dsimp only [a']; linarith
  have hdiff : b' - a' = b - a := by dsimp only [a', b']; ring
  have hshift : arcOpen a b = arcOpen a' b' := by
    ext t
    refine and_congr_right fun _ => ⟨fun ⟨n, h1, h2⟩ => ⟨n - k, ?_, ?_⟩, fun ⟨n, h1, h2⟩ => ⟨n + k, ?_, ?_⟩⟩
    · push_cast; dsimp only [a']; linarith
    · push_cast; dsimp only [b']; linarith
    · push_cast; dsimp only [a'] at h1; linarith
    · push_cast; dsimp only [b'] at h2; linarith
  rw [hshift]
  by_cases hb'2 : b' ≤ 2 * Real.pi
  · have heq : arcOpen a' b' = Ioo a' b' := by
      ext t; constructor
      · rintro ⟨⟨ht0, ht2⟩, ⟨n, hn1, hn2⟩⟩
        have hn0 : n = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
            nlinarith
        rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn1 hn2; exact ⟨hn1, hn2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨0, by simpa using h1, by simpa using h2⟩⟩
    rw [heq, Real.volume_Ioo, hdiff]
  · push Not at hb'2
    have hdisj : Disjoint (Ico 0 (b' - 2 * Real.pi)) (Ioo a' (2 * Real.pi)) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 => by linarith [ht1.2, ht2.1]
    have heq : arcOpen a' b' = Ico 0 (b' - 2 * Real.pi) ∪ Ioo a' (2 * Real.pi) := by
      ext t; constructor
      · rintro ⟨⟨ht0, ht2⟩, ⟨n, hn1, hn2⟩⟩
        have hnc : n = 0 ∨ n = 1 := by
          by_contra hnot; push Not at hnot
          rcases (show n ≤ -1 ∨ 2 ≤ n by omega) with h1 | h2
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast h1
            nlinarith
          · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
            nlinarith
        rcases hnc with rfl | rfl
        · rw [Int.cast_zero, zero_mul, add_zero] at hn1 hn2; exact Or.inr ⟨hn1, ht2⟩
        · rw [Int.cast_one, one_mul] at hn1 hn2; exact Or.inl ⟨ht0, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith⟩, ⟨1, by rw [Int.cast_one, one_mul]; linarith, by rw [Int.cast_one, one_mul]; linarith⟩⟩
        · exact ⟨⟨by linarith, h2⟩, ⟨0, by simpa using h1, by simp; linarith⟩⟩
    rw [heq, measure_union hdisj measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; linarith

lemma cos_lt_zero_iff_arcOpen {α t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) :
    Real.cos (t - α) < 0 ↔ t ∈ arcOpen (α + Real.pi / 2) (α + 3 * Real.pi / 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  constructor
  · intro hcos
    set k : ℤ := ⌊(t - α + Real.pi / 2) / (2 * Real.pi)⌋
    set s : ℝ := (t - α) - (k : ℝ) * (2 * Real.pi)
    have hs_ge : -Real.pi / 2 ≤ s := by
      have h1 := Int.floor_le ((t - α + Real.pi / 2) / (2 * Real.pi))
      rw [le_div_iff₀ h2pi] at h1; dsimp only [s]; linarith
    have hs_lt : s < 3 * Real.pi / 2 := by
      have h1 := Int.lt_floor_add_one ((t - α + Real.pi / 2) / (2 * Real.pi))
      rw [div_lt_iff₀ h2pi] at h1; dsimp only [s]; linarith
    have hcos_s : Real.cos s < 0 := by
      have : Real.cos (t - α) = Real.cos s := by
        rw [show t - α = s + (k : ℝ) * (2 * Real.pi) by dsimp only [s]; ring, Real.cos_add_int_mul_two_pi]
      linarith
    have hs_gt : Real.pi / 2 < s := by
      by_contra hle; push Not at hle
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩]
    refine ⟨ht, ⟨-k, ?_, ?_⟩⟩ <;> (push_cast; dsimp only [s] at hs_gt hs_lt; linarith)
  · rintro ⟨_, ⟨n, h1, h2⟩⟩
    rw [show Real.cos (t - α) = Real.cos (t + (n : ℝ) * (2 * Real.pi) - α) by
      rw [show t + (n : ℝ) * (2 * Real.pi) - α = (t - α) + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]]
    set s := t + (n : ℝ) * (2 * Real.pi) - α
    rw [show s = (s - Real.pi) + Real.pi by ring, Real.cos_add_pi, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩

lemma arcOpen_inter_consec {α Δ t : ℝ} (hΔ0 : 0 < Δ) (hΔpi : Δ < Real.pi) :
    t ∈ arcOpen (α + Real.pi / 2) (α + 3 * Real.pi / 2) ∩
      arcOpen (α + Δ + Real.pi / 2) (α + Δ + 3 * Real.pi / 2) ↔
    t ∈ arcOpen (α + Δ + Real.pi / 2) (α + 3 * Real.pi / 2) := by
  constructor
  · rintro ⟨⟨ht, ⟨n₁, h1a, h1b⟩⟩, ⟨_, ⟨n₂, h2a, h2b⟩⟩⟩
    have hneq : n₁ = n₂ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (show n₁ + 1 ≤ n₂ by omega)
        nlinarith [Real.pi_pos]
      · have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (show n₂ + 1 ≤ n₁ by omega)
        nlinarith [Real.pi_pos]
    subst hneq; exact ⟨ht, ⟨n₁, h2a, h1b⟩⟩
  · rintro ⟨ht, ⟨n, ha, hb⟩⟩
    exact ⟨⟨ht, ⟨n, by linarith, hb⟩⟩, ⟨ht, ⟨n, ha, by linarith⟩⟩⟩

/-- Existence of a generic point `x ∈ relintRidge S u₁ u₂` where every touching lattice tile
`w +ᵥ P` has all its active normals at `x - w` lying in `span {u₁, u₂}`. -/
lemma exists_generic_ridge_point {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    {u₁ u₂ x₀ e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁W : e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (he₂W : e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (hW_span : ∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂) :
    ∃ x ∈ relintRidge S u₁ u₂,
      ∀ w ∈ lattice b, x - w ∈ convexHull ℝ (S : Set _) →
        ∀ u' ∈ activeNormals S (x - w), u' ∈ Submodule.span ℝ ({u₁, u₂} : Set _) := by
  classical
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have h10 : (1 : Fin (k + 2)) ≠ 0 := fun h => by have := congr_arg Fin.val h; simp at this
  let s01 : Set (Fin (k + 2)) := {0, 1}
  let f01 : Fin (k + 2) → EuclideanSpace ℝ (Fin (k + 2)) := fun i => if i = 0 then e₁ else e₂
  have horth : Orthonormal ℝ (s01.domRestrict f01) := by
    constructor
    · rintro ⟨i, hi⟩; rcases hi with rfl | rfl
      · simpa [f01] using he₁
      · simpa [f01, h10] using he₂
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
      have hne' : i ≠ j := fun h => hne (Subtype.ext h)
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hne' rfl).elim
      · simpa [f01, h10] using he₁₂
      · simpa [f01, h10] using (real_inner_comm e₁ e₂ ▸ he₁₂)
      · exact (hne' rfl).elim
  obtain ⟨e, he⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he0 : e 0 = e₁ := by simpa [f01] using he 0 (Set.mem_insert _ _)
  have he1 : e 1 = e₂ := by simpa [f01, h10] using he 1 (Set.mem_insert_of_mem _ rfl)
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    { toFun := fun z => ∑ j : Fin k, z j • e j.succ.succ
      map_add' := fun z₁ z₂ => by
        change ∑ j : Fin k, (z₁ j + z₂ j) • e j.succ.succ = _; simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        change ∑ j : Fin k, (r * z j) • e j.succ.succ = r • ∑ j : Fin k, z j • e j.succ.succ
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [smul_smul] }
  have hL_orth_e : ∀ z, ⟪e₁, L z⟫ = 0 ∧ ⟪e₂, L z⟫ = 0 := fun z => by
    constructor
    · change ⟪e₁, ∑ j : Fin k, z j • e j.succ.succ⟫ = 0
      rw [inner_sum, ← he0]; refine Finset.sum_eq_zero fun j _ => by
        rw [inner_smul_right, e.orthonormal.2 (Fin.succ_ne_zero _).symm, mul_zero]
    · change ⟪e₂, ∑ j : Fin k, z j • e j.succ.succ⟫ = 0
      rw [inner_sum, ← he1]; refine Finset.sum_eq_zero fun j _ => by
        have hne : (1 : Fin (k + 2)) ≠ j.succ.succ := fun h => by have := congr_arg Fin.val h; simp at this
        rw [inner_smul_right, e.orthonormal.2 hne, mul_zero]
  have hL_norm : ∀ z, ‖L z‖ = ‖z‖ := fun z => by
    have hsq : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      change ⟪∑ j : Fin k, z j • e j.succ.succ, ∑ j : Fin k, z j • e j.succ.succ⟫ = _
      rw [sum_inner]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
          e.orthonormal.1 _, one_pow, mul_one, Real.norm_eq_abs, sq_abs, sq]
      · intro j' _ hne
        rw [real_inner_smul_left, inner_smul_right,
          e.orthonormal.2 (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hne.symm)), mul_zero, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    nlinarith [norm_nonneg (L z), norm_nonneg z]
  obtain ⟨r, hr, hball⟩ := relintRidge_ball_orth h0 hx₀
  obtain ⟨R, hR⟩ := (S.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall 0
  let V_G := (finite_lattice_inter_closedBall b (2 * R + 1)).toFinset
  let H_out := (facetNormals S).filter (fun u' => u' ∉ W)
  let A : (EuclideanSpace ℝ (Fin (k + 2)) × EuclideanSpace ℝ (Fin (k + 2))) → Set (EuclideanSpace ℝ (Fin k)) :=
    fun p => {z | ⟪p.2, x₀ + L z - p.1⟫ = 1}
  have hA_cl : ∀ p ∈ V_G ×ˢ H_out, IsClosed (A p) := fun p _ =>
    isClosed_eq ((innerSL ℝ p.2).continuous.comp
      ((continuous_const.add L.toContinuousLinearMap.continuous).sub continuous_const)) continuous_const
  have hA_int : ∀ p ∈ V_G ×ˢ H_out, interior (A p) = ∅ := by
    intro p hp
    have hp_notW : p.2 ∉ W := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hex_j : ∃ j : Fin k, ⟪p.2, e j.succ.succ⟫ ≠ 0 := by
      by_contra hall; push Not at hall; apply hp_notW
      have hrep := e.sum_repr' p.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, he0, Fin.succ_zero_eq_one, he1] at hrep
      have hrest : ∑ j : Fin k, ⟪e j.succ.succ, p.2⟫ • e j.succ.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [real_inner_comm, hall j, zero_smul]
      rw [hrest, add_zero] at hrep; rw [← hrep]
      exact Submodule.add_mem W (Submodule.smul_mem W _ he₁W) (Submodule.smul_mem W _ he₂W)
    obtain ⟨j, hj⟩ := hex_j
    rw [Set.eq_empty_iff_forall_notMem]; intro z hz
    obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
    set dj : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (ρ / 2)
    have hdj_norm : ‖dj‖ = ρ / 2 := by
      dsimp only [dj]; rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
    have hz1_mem : z ∈ A p := interior_subset hz
    have hz1 : ⟪p.2, x₀ + L z - p.1⟫ = 1 := hz1_mem
    have hz2_mem : z + dj ∈ A p := interior_subset (hB (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hdj_norm]; linarith))
    have hz2 : ⟪p.2, x₀ + L (z + dj) - p.1⟫ = 1 := hz2_mem
    have hLdj : L dj = (ρ / 2) • e j.succ.succ := by
      change ∑ i : Fin k, (EuclideanSpace.single j (ρ / 2)) i • e i.succ.succ = _
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    have hdiff : ⟪p.2, x₀ + L (z + dj) - p.1⟫ - ⟪p.2, x₀ + L z - p.1⟫ = (ρ / 2) * ⟪p.2, e j.succ.succ⟫ := by
      rw [map_add, hLdj, ← inner_sub_right]
      rw [show x₀ + (L z + (ρ / 2) • e j.succ.succ) - p.1 - (x₀ + L z - p.1) = (ρ / 2) • e j.succ.succ by abel,
        inner_smul_right]
    exact hj ((mul_eq_zero.mp (by linarith : (ρ / 2) * ⟪p.2, e j.succ.succ⟫ = 0)).resolve_left (half_pos hρ).ne')
  obtain ⟨z, hz_ball, hz_not⟩ := exists_mem_open_not_mem_finset_closed_empty_interior
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩ (V_G ×ˢ H_out) A hA_cl hA_int
  have hz_orth : ∀ w ∈ W, ⟪w, L z⟫ = 0 := fun w hw => by
    rw [hW_span w hw, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (hL_orth_e z).1, (hL_orth_e z).2]; ring
  have hx_rel : x₀ + L z ∈ relintRidge S u₁ u₂ :=
    hball (L z) (hz_orth u₁ (Submodule.subset_span (Set.mem_insert _ _)))
      (hz_orth u₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      (by rw [hL_norm]; simpa [Metric.mem_ball, dist_zero_right] using hz_ball)
  refine ⟨x₀ + L z, hx_rel, fun w hwL hxwP u' hu' => ?_⟩
  by_contra hnotW
  have hw_norm : ‖w‖ ≤ 2 * R + 1 := by
    have h1 : ‖x₀ + L z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx_rel.1
    have h2 : ‖x₀ + L z - w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxwP
    rw [show w = (x₀ + L z) - (x₀ + L z - w) by abel]; linarith [norm_sub_le (x₀ + L z) (x₀ + L z - w)]
  exact hz_not (w, u') (Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hwL, hw_norm⟩,
    Finset.mem_filter.mpr ⟨(mem_activeNormals.mp hu').1, hnotW⟩⟩) (mem_activeNormals.mp hu').2

/-- Helper classifying the active belt normals of a boundary point `y ∈ P \ interior P`
whose active normals all lie in a 2D belt plane `W`. -/
lemma belt_active_singleton_or_consec {k m : ℕ} (hm : 2 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2)))}
    {e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hW_span : ∀ w ∈ W, w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    {u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2))} {θ : Fin (2 * m) → ℝ}
    (hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ ∃ j, u j = w)
    (hu_neg : ∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j)
    (hθ_eq : ∀ j, θ j = planeAng e₁ e₂ (u j))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    {y : EuclideanSpace ℝ (Fin (k + 2))} (hyP : y ∈ convexHull ℝ (S : Set _))
    (hy_act_ne : (activeNormals S y).Nonempty)
    (hy_act_W : ∀ u' ∈ activeNormals S y, u' ∈ W) :
    (∃ j : Fin (2 * m), activeNormals S y = {u j}) ∨
    (∃ j : Fin (2 * m), activeNormals S y = {u j, u ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩}) := by
  classical
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hu_mem : ∀ j, u j ∈ facetNormals S ∧ u j ∈ W := fun j => (hu_surj (u j)).mpr ⟨j, rfl⟩
  have hu_ne0 : ∀ j, u j ≠ 0 := fun j => facetNormal_ne_zero (Nat.succ_pos _) (hu_mem j).1
  obtain ⟨ua, hua⟩ := hy_act_ne
  obtain ⟨ja, rfl⟩ := (hu_surj ua).mp ⟨(mem_activeNormals.mp hua).1, hy_act_W ua hua⟩
  by_cases hex2 : ∃ ub ∈ activeNormals S y, ub ≠ u ja
  · obtain ⟨ub, hub, hne_ab⟩ := hex2
    obtain ⟨jb, rfl⟩ := (hu_surj ub).mp ⟨(mem_activeNormals.mp hub).1, hy_act_W ub hub⟩
    have hnotopp : u jb ≠ -u ja := facetNormal_ne_neg_of_active hub hua
    have hdet_ne : det2 e₁ e₂ (u ja) (u jb) ≠ 0 := by
      intro h0'
      rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem ja).2) (hu_ne0 ja)
        (hW_span _ (hu_mem jb).2) (hu_ne0 jb), ← hθ_eq, ← hθ_eq] at h0'
      have hsin0 : Real.sin (θ jb - θ ja) = 0 := (mul_eq_zero.mp h0').resolve_left
        (mul_ne_zero (norm_ne_zero_iff.mpr (hu_ne0 ja)) (norm_ne_zero_iff.mpr (hu_ne0 jb)))
      have h1 := planeAng_mem_Ico e₁ e₂ (u ja); rw [← hθ_eq] at h1
      have h2 := planeAng_mem_Ico e₁ e₂ (u jb); rw [← hθ_eq] at h2
      rw [Real.sin_eq_zero_iff] at hsin0; obtain ⟨n, hn⟩ := hsin0
      have hnc : n = -1 ∨ n = 0 ∨ n = 1 := by
        by_contra hnot'; push Not at hnot'
        rcases (show n ≤ -2 ∨ 2 ≤ n by omega) with hle2 | hge2
        · have : (n : ℝ) ≤ -2 := by exact_mod_cast hle2
          nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
        · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge2
          nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      have hopp_of_pi : ∀ a b : Fin (2 * m), θ b - θ a = Real.pi → u b = -u a := fun a b hpi => by
        have ha_lt : a.1 < m := by
          by_contra hge; push Not at hge
          have ha' : a = ⟨(a.1 - m) + m, by omega⟩ := Fin.ext (by have := a.2; dsimp only; omega)
          have hge_pi : Real.pi ≤ θ a := by
            have h0le : 0 ≤ θ ⟨a.1 - m, by have := a.2; omega⟩ := by rw [hθ_eq]; exact (planeAng_mem_Ico e₁ e₂ _).1
            rw [ha', hθ_high ⟨a.1 - m, by have := a.2; omega⟩]; linarith
          have hb_lt := planeAng_mem_Ico e₁ e₂ (u b); rw [← hθ_eq] at hb_lt; linarith [hb_lt.2]
        have hb_eq : b = oppIdx a := hθ_strict.injective (by
          have ho : oppIdx a = ⟨a.1 + m, by omega⟩ := Fin.ext (by dsimp only [oppIdx]; exact Nat.mod_eq_of_lt (by omega))
          have hθo : θ (oppIdx a) = θ ⟨a.1 + m, by omega⟩ := congr_arg θ ho
          rw [hθo, hθ_high ⟨a.1, ha_lt⟩]; linarith)
        rw [hb_eq, hu_neg]
      rcases hnc with rfl | rfl | rfl
      · push_cast at hn; apply hnotopp; rw [hopp_of_pi jb ja (by linarith), neg_neg]
      · push_cast at hn; exact hne_ab (by rw [hθ_strict.injective (by linarith : θ jb = θ ja)])
      · push_cast at hn; exact hnotopp (hopp_of_pi ja jb (by linarith))
    have hW_sub : W ≤ Submodule.span ℝ ({u ja, u jb} : Set _) := by
      intro z hzW; rw [Submodule.mem_span_pair]
      set D := det2 e₁ e₂ (u ja) (u jb)
      refine ⟨det2 e₁ e₂ z (u jb) / D, det2 e₁ e₂ (u ja) z / D, ?_⟩
      have h1 : det2 e₁ e₂ z (u jb) / D * ⟪e₁, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₁, u jb⟫ = ⟪e₁, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]; dsimp only [D, det2]; ring
      have h2 : det2 e₁ e₂ z (u jb) / D * ⟪e₂, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₂, u jb⟫ = ⟪e₂, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]; dsimp only [D, det2]; ring
      calc (det2 e₁ e₂ z (u jb) / D) • u ja + (det2 e₁ e₂ (u ja) z / D) • u jb
          = (det2 e₁ e₂ z (u jb) / D) • (⟪e₁, u ja⟫ • e₁ + ⟪e₂, u ja⟫ • e₂) +
            (det2 e₁ e₂ (u ja) z / D) • (⟪e₁, u jb⟫ • e₁ + ⟪e₂, u jb⟫ • e₂) := by
              rw [← hW_span (u ja) (hu_mem ja).2, ← hW_span (u jb) (hu_mem jb).2]
        _ = (det2 e₁ e₂ z (u jb) / D * ⟪e₁, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₁, u jb⟫) • e₁ +
            (det2 e₁ e₂ z (u jb) / D * ⟪e₂, u ja⟫ + det2 e₁ e₂ (u ja) z / D * ⟪e₂, u jb⟫) • e₂ := by module
        _ = z := by rw [h1, h2, ← hW_span z hzW]
    have hpair := active_eq_pair_of_finrank_two (Nat.succ_pos _) hua hub hne_ab.symm
      (fun u' hu' => hW_sub (hy_act_W u' hu'))
    have hset_eq : activeNormals S y = {u ja, u jb} := by
      ext u'; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hpair u', fun h => by rcases h with rfl | rfl <;> assumption⟩
    have hy_rel : y ∈ relintRidge S (u ja) (u jb) := by
      refine ⟨hyP, (mem_activeNormals.mp hua).2, (mem_activeNormals.mp hub).2, fun u' hu' h1' h2' => ?_⟩
      refine lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hyP u' hu') fun heq => ?_
      have hm' : u' ∈ activeNormals S y := mem_activeNormals.mpr ⟨hu', heq⟩
      rw [hset_eq, Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with rfl | rfl; exact h1' rfl; exact h2' rfl
    have hdet_pos : ∀ p q : Fin (2 * m),
        (0 < θ q - θ p ∧ θ q - θ p < Real.pi) ∨
        (0 < θ q + 2 * Real.pi - θ p ∧ θ q + 2 * Real.pi - θ p < Real.pi) →
        0 < det2 e₁ e₂ (u p) (u q) := by
      intro p q hc
      rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem p).2) (hu_ne0 p)
        (hW_span _ (hu_mem q).2) (hu_ne0 q), ← hθ_eq, ← hθ_eq]
      have hs : 0 < Real.sin (θ q - θ p) := by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
        · rw [← Real.sin_add_two_pi (θ q - θ p), show θ q - θ p + 2 * Real.pi = θ q + 2 * Real.pi - θ p by ring]
          exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      exact mul_pos (mul_pos (norm_pos_iff.mpr (hu_ne0 p)) (norm_pos_iff.mpr (hu_ne0 q))) hs
    have hstep : ∀ a b : Fin (2 * m), y ∈ relintRidge S (u a) (u b) →
        0 < det2 e₁ e₂ (u a) (u b) → b = nextIdx a := by
      intro a b hrel hdet; by_contra hneb
      set a1 := nextIdx a
      have hsin : 0 < Real.sin (θ b - θ a) := by
        rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem a).2) (hu_ne0 a)
          (hW_span _ (hu_mem b).2) (hu_ne0 b), ← hθ_eq, ← hθ_eq] at hdet
        nlinarith [mul_pos (norm_pos_iff.mpr (hu_ne0 a)) (norm_pos_iff.mpr (hu_ne0 b))]
      have hm1 := planeAng_mem_Ico e₁ e₂ (u a); rw [← hθ_eq] at hm1
      have hm2 := planeAng_mem_Ico e₁ e₂ (u b); rw [← hθ_eq] at hm2
      have hdet1 : 0 < det2 e₁ e₂ (u a) (u a1) := by
        by_cases hlast : a.1 + 1 < 2 * m
        · have ha1_val : a1.1 = a.1 + 1 := Nat.mod_eq_of_lt hlast
          have hlt : θ a < θ a1 := hθ_strict (by change a.1 < a1.1; omega)
          have hdiff : θ a1 - θ a < Real.pi := by
            by_cases ham : a.1 < m
            · have hlt' : a1 < ⟨a.1 + m, by omega⟩ := by change a1.1 < a.1 + m; omega
              have h1 := hθ_strict hlt'; rw [hθ_high ⟨a.1, ham⟩] at h1; linarith
            · have ha_lt := a.2
              have ha' : a = ⟨(a.1 - m) + m, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hge : Real.pi ≤ θ a := by
                have h0le : 0 ≤ θ ⟨a.1 - m, by omega⟩ := by rw [hθ_eq]; exact (planeAng_mem_Ico e₁ e₂ _).1
                rw [ha', hθ_high ⟨a.1 - m, by omega⟩]; linarith
              have hm3 := planeAng_mem_Ico e₁ e₂ (u a1); rw [← hθ_eq] at hm3; linarith [hm3.2]
          exact hdet_pos a a1 (Or.inl ⟨by linarith, hdiff⟩)
        · have ha1_0 : a1 = ⟨0, by omega⟩ := Fin.ext (by
            have := a.2; dsimp only [a1, nextIdx]; rw [show a.1 + 1 = 2 * m by omega, Nat.mod_self])
          have hge : Real.pi < θ a := by
            have ha_lt := a.2
            have h1 := hθ_strict (show (⟨m, by omega⟩ : Fin (2 * m)) < a by change m < a.1; omega)
            have hm_eq : (⟨m, by omega⟩ : Fin (2 * m)) = ⟨0 + m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hm_eq, hθ_high ⟨0, by omega⟩, hθ0, zero_add] at h1; exact h1
          rw [ha1_0]; exact hdet_pos a ⟨0, by omega⟩ (Or.inr ⟨by linarith [hθ0, hm1.2], by linarith [hθ0]⟩)
      have hdet2 : 0 < det2 e₁ e₂ (u a1) (u b) := by
        by_cases hle : θ a ≤ θ b
        · have hlt_pi : θ b - θ a < Real.pi := by
            by_contra hge; push Not at hge
            linarith [sin_nonpos_of_pi_le hge (by linarith [hm1.1, hm2.2])]
          have ha_lt_b : a < b := hθ_strict.lt_iff_lt.mp (lt_of_le_of_ne hle fun h => by
            rw [h, sub_self, Real.sin_zero] at hsin; exact lt_irrefl _ hsin)
          have hlast : a.1 + 1 < 2 * m := lt_of_le_of_lt ha_lt_b b.2
          have ha1_val : a1.1 = a.1 + 1 := Nat.mod_eq_of_lt hlast
          have ha1_lt_b : a1 < b := lt_of_le_of_ne (by change a1.1 ≤ b.1; have : a.1 < b.1 := ha_lt_b; omega) (fun h => hneb h.symm)
          exact hdet_pos a1 b (Or.inl ⟨by linarith [hθ_strict ha1_lt_b], by linarith [hθ_strict (show a < a1 by change a.1 < a1.1; omega)]⟩)
        · push Not at hle
          have hlt_pi : θ b + 2 * Real.pi - θ a < Real.pi := by
            by_contra hge; push Not at hge
            have h1 := sin_nonpos_of_pi_le hge (by linarith [hm1.1, hm2.2])
            rw [show θ b + 2 * Real.pi - θ a = (θ b - θ a) + 2 * Real.pi by ring, Real.sin_add_two_pi] at h1; linarith
          by_cases hlast : a.1 + 1 < 2 * m
          · have ha1_val : a1.1 = a.1 + 1 := Nat.mod_eq_of_lt hlast
            have hm3 := planeAng_mem_Ico e₁ e₂ (u a1); rw [← hθ_eq] at hm3
            exact hdet_pos a1 b (Or.inr ⟨by linarith [hm2.1, hm3.2], by linarith [hθ_strict (show a < a1 by change a.1 < a1.1; omega)]⟩)
          · have ha1_0 : a1 = ⟨0, by omega⟩ := Fin.ext (by
              have := a.2; dsimp only [a1, nextIdx]; rw [show a.1 + 1 = 2 * m by omega, Nat.mod_self])
            have ha1_lt_b : a1 < b := by rw [ha1_0]; exact Nat.pos_of_ne_zero (fun h => hneb (by rw [ha1_0]; exact Fin.ext h))
            have hθa1_0 : θ a1 = 0 := by rw [ha1_0, hθ0]
            exact hdet_pos a1 b (Or.inl ⟨by linarith [hθ_strict ha1_lt_b, hθa1_0], by linarith [hm1.2, hθa1_0]⟩)
      exact no_belt_normal_between (Nat.succ_pos _) h0
        (fun z hz => hW_span z (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hu_mem a).2
          · exact (hu_mem b).2
          · exact (hu_mem a1).2))
        (hu_mem a).1 (hu_mem b).1 (hu_mem a1).1 hrel hdet hdet1 hdet2
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · have hEq := hstep jb ja ⟨hy_rel.1, hy_rel.2.2.1, hy_rel.2.1, fun u' hu' h1' h2' => hy_rel.2.2.2 u' hu' h2' h1'⟩
        (by dsimp only [det2] at hneg ⊢; linarith)
      exact Or.inr ⟨jb, by rw [hset_eq, Finset.pair_comm, hEq]⟩
    · exact Or.inr ⟨ja, by rw [hset_eq, hstep ja jb hy_rel hpos]⟩
  · push Not at hex2
    exact Or.inl ⟨ja, by ext u'; simp only [Finset.mem_singleton]; exact ⟨fun h => hex2 u' h, fun h => h ▸ hua⟩⟩

/-- Wrapping a real angle into `[0, 2π)`. -/
noncomputable def wrap2pi (s : ℝ) : ℝ :=
  s - (⌊s / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)

lemma wrap2pi_mem (s : ℝ) : wrap2pi s ∈ Ico 0 (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨?_, ?_⟩
  · have := Int.floor_le (s / (2 * Real.pi)); rw [le_div_iff₀ h2pi] at this; dsimp only [wrap2pi]; linarith
  · have := Int.lt_floor_add_one (s / (2 * Real.pi)); rw [div_lt_iff₀ h2pi] at this; dsimp only [wrap2pi]; linarith

lemma wrap2pi_mem_arcOpen (a b s : ℝ) :
    wrap2pi s ∈ arcOpen a b ↔ ∃ n : ℤ, s + (n : ℝ) * (2 * Real.pi) ∈ Ioo a b :=
  ⟨fun ⟨_, ⟨n, h1, h2⟩⟩ => ⟨n - ⌊s / (2 * Real.pi)⌋, by push_cast; dsimp only [wrap2pi] at h1; linarith,
    by push_cast; dsimp only [wrap2pi] at h2; linarith⟩,
   fun ⟨n, h1, h2⟩ => ⟨wrap2pi_mem s, ⟨n + ⌊s / (2 * Real.pi)⌋, by push_cast; dsimp only [wrap2pi]; linarith,
    by push_cast; dsimp only [wrap2pi]; linarith⟩⟩⟩

lemma cos_wrap2pi_sub (s α : ℝ) : Real.cos (wrap2pi s - α) = Real.cos (s - α) := by
  rw [show wrap2pi s - α = (s - α) + (-⌊s / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by
    dsimp only [wrap2pi]; push_cast; ring, Real.cos_add_int_mul_two_pi]

lemma cos_eq_zero_iff_int (x : ℝ) : Real.cos x = 0 ↔ ∃ n : ℤ, x = ((2 * n + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
  rw [← Real.sin_add_pi_div_two, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast; linarith
  · rintro ⟨n, hn⟩; refine ⟨n + 1, ?_⟩; push_cast at hn ⊢; linarith

/-- Angle-gap and endpoint-detection toolkit for a centrally symmetric `2m`-gon. -/
lemma belt_circle_angle_helpers {m : ℕ} (hm : 2 ≤ m)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j)) :
    ∃ δ₀ > 0, (∀ j, 2 * δ₀ ≤ Δ j) ∧ (∀ j, Δ j + 2 * δ₀ ≤ Real.pi) ∧
      (∀ (a b : Fin (2 * m)) (k' : ℤ),
        |θ a - θ b - (k' : ℝ) * Real.pi| = 0 ∨ 2 * δ₀ ≤ |θ a - θ b - (k' : ℝ) * Real.pi|) ∧
      (∀ (a b : Fin (2 * m)) (q : ℤ), θ a + (q : ℝ) * (2 * Real.pi) = θ b → a = b) ∧
      (∀ a : Fin (2 * m), ∃ q : ℤ,
        θ a + Real.pi = θ ⟨(a.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ + (q : ℝ) * (2 * Real.pi)) ∧
      (∀ (j r₁ : Fin (2 * m)) (a' b' : ℝ),
        (∃ q : ℤ, a' = θ r₁ + Real.pi / 2 + (q : ℝ) * (2 * Real.pi)) →
        wrap2pi (θ j + 3 * Real.pi / 2 + δ₀) ∈ arcOpen a' b' →
        wrap2pi (θ j + 3 * Real.pi / 2 - δ₀) ∉ arcOpen a' b' →
        r₁ = ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩) ∧
      (∀ (j r₂ : Fin (2 * m)) (a' b' : ℝ),
        (∃ q : ℤ, b' = θ r₂ + 3 * Real.pi / 2 + (q : ℝ) * (2 * Real.pi)) →
        wrap2pi (θ j + Real.pi / 2 - δ₀) ∈ arcOpen a' b' →
        wrap2pi (θ j + Real.pi / 2 + δ₀) ∉ arcOpen a' b' →
        r₂ = ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩) ∧
      (∀ (j : Fin (2 * m)) (c : ℤ) (sgn : ℝ), (sgn = δ₀ ∨ sgn = -δ₀) →
        ∀ r : Fin (2 * m), Real.cos (wrap2pi (θ j + ((2 * c + 1 : ℤ) : ℝ) * (Real.pi / 2) + sgn) - θ r) ≠ 0) := by
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2 * m))) Δ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set δ₀ : ℝ := Δ j_min / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (hΔ_pos j_min)
  have h2δ_le : ∀ j, 2 * δ₀ ≤ Δ j := fun j => by dsimp only [δ₀]; linarith [hj_min j (Finset.mem_univ j)]
  have hΔ_add_2δ : ∀ j : Fin (2 * m), Δ j + 2 * δ₀ ≤ Real.pi := fun j => by
    have hlow : ∀ i : Fin m, Δ ⟨i.1, by omega⟩ + 2 * δ₀ ≤ Real.pi := fun i => by
      set i' : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hne' : i' ≠ i := fun h => by
        have hv := congr_arg Fin.val h; dsimp only [i'] at hv; have := i.2
        by_cases hl : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv; omega
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, i'} : Finset (Fin m)))
        (fun r _ _ => (hΔ_pos ⟨r.1, by omega⟩).le)
      rw [Finset.sum_pair hne'.symm, hΔ_sum] at hsum
      linarith [h2δ_le ⟨i'.1, by omega⟩]
    by_cases hj : j.1 < m
    · exact hlow ⟨j.1, hj⟩
    · have hj_lt := j.2
      have h1 : Δ j = Δ (oppIdx ⟨j.1 - m, by omega⟩) :=
        congr_arg Δ (Fin.ext (by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      rw [h1, hΔ_opp]; exact hlow ⟨j.1 - m, by omega⟩
  have hθ_opp_mod : ∀ a : Fin (2 * m), ∃ q : ℤ, θ a + Real.pi = θ (oppIdx a) + (q : ℝ) * (2 * Real.pi) := fun a => by
    by_cases ha : a.1 < m
    · refine ⟨0, ?_⟩
      have ho : θ (oppIdx a) = θ ⟨a.1 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [oppIdx]; exact Nat.mod_eq_of_lt (by omega)))
      rw [ho, hθ_high ⟨a.1, ha⟩]; simp
    · refine ⟨1, ?_⟩; have ha_lt := a.2
      have ho : θ (oppIdx a) = θ ⟨a.1 - m, by omega⟩ := congr_arg θ (Fin.ext (by
        dsimp only [oppIdx]; rw [show a.1 + m = (a.1 - m) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
      have ha_eq : θ a = θ ⟨(a.1 - m) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
      rw [ho, ha_eq, hθ_high ⟨a.1 - m, by omega⟩]; push_cast; ring
  have hθ_mod_2pi : ∀ (a b : Fin (2 * m)) (q : ℤ), θ a + (q : ℝ) * (2 * Real.pi) = θ b → a = b := by
    intro a b q heq; have h1 := hθ_mem a; have h2 := hθ_mem b
    have hq0 : q = 0 := by
      by_contra hne'; rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
        nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      · have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
    rw [hq0, Int.cast_zero, zero_mul, add_zero] at heq; exact hθ_strict.injective heq
  have hθ_pi_gap : ∀ (a b : Fin (2 * m)) (k' : ℤ),
      |θ a - θ b - (k' : ℝ) * Real.pi| = 0 ∨ 2 * δ₀ ≤ |θ a - θ b - (k' : ℝ) * Real.pi| := by
    intro a b k'
    have hex_b' : ∃ b' : Fin (2 * m), ∃ q : ℤ, θ b + (k' : ℝ) * Real.pi = θ b' + (q : ℝ) * (2 * Real.pi) := by
      rcases Int.even_or_odd k' with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨b, q, by rw [hq]; push_cast; ring⟩
      · obtain ⟨q₀, hq₀⟩ := hθ_opp_mod b
        exact ⟨oppIdx b, q + q₀, by rw [hq]; push_cast; linarith⟩
    obtain ⟨b', q, hb'⟩ := hex_b'
    rw [show θ a - θ b - (k' : ℝ) * Real.pi = θ a - θ b' - (q : ℝ) * (2 * Real.pi) by linarith]
    have h1 := hθ_mem a; have h2 := hθ_mem b'
    by_cases hq0 : q = 0
    · rw [hq0, Int.cast_zero, zero_mul, sub_zero]
      by_cases heq : a = b'
      · rw [heq, sub_self, abs_zero]; exact Or.inl rfl
      · refine Or.inr ?_; rcases lt_or_gt_of_ne heq with hlt | hgt
        · have hθ_le : θ (nextIdx a) ≤ θ b' := hθ_strict.monotone (by
            change (a.1 + 1) % (2 * m) ≤ b'.1; rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hlt b'.2)]; exact hlt)
          have hΔa := (hθ_next a).1 (lt_of_le_of_lt hlt b'.2)
          rw [abs_of_neg (by linarith [hθ_strict hlt])]; linarith [h2δ_le a]
        · have hθ_le : θ (nextIdx b') ≤ θ a := hθ_strict.monotone (by
            change (b'.1 + 1) % (2 * m) ≤ a.1; rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hgt a.2)]; exact hgt)
          have hΔb := (hθ_next b').1 (lt_of_le_of_lt hgt a.2)
          rw [abs_of_pos (by linarith [hθ_strict hgt])]; linarith [h2δ_le b']
    · refine Or.inr ?_
      set lastIdx : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      have ha_le : θ a ≤ θ lastIdx := hθ_strict.monotone (by have := a.2; change a.1 ≤ 2 * m - 1; omega)
      have hb'_le : θ b' ≤ θ lastIdx := hθ_strict.monotone (by have := b'.2; change b'.1 ≤ 2 * m - 1; omega)
      have hΔlast : Δ lastIdx = 2 * Real.pi - θ lastIdx := by
        have h2m := (hθ_next lastIdx).2 (by dsimp only [lastIdx]; omega)
        have h0' : θ ⟨(lastIdx.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ ⟨0, by omega⟩ :=
          congr_arg θ (Fin.ext (by dsimp only [lastIdx]; rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]))
        rw [h0', hθ0] at h2m; linarith
      rcases lt_or_gt_of_ne hq0 with hqn | hqp
      · have hq1 : (q : ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
        rw [abs_of_pos (by nlinarith [Real.pi_pos, h1.1, h2.2])]
        nlinarith [Real.pi_pos, h1.1, hb'_le, hΔlast, h2δ_le lastIdx]
      · have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        rw [abs_of_neg (by nlinarith [Real.pi_pos, h1.2, h2.1])]
        nlinarith [Real.pi_pos, h2.1, ha_le, hΔlast, h2δ_le lastIdx]
  refine ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, hθ_pi_gap, hθ_mod_2pi, hθ_opp_mod, ?_, ?_, ?_⟩
  · intro j r₁ a' b' ⟨q₁, ha'⟩ hin hout
    rw [wrap2pi_mem_arcOpen] at hin hout; obtain ⟨n, hna, hnb⟩ := hin
    have hna_le : θ j + 3 * Real.pi / 2 - δ₀ + (n : ℝ) * (2 * Real.pi) ≤ a' := by
      by_contra hgt; push Not at hgt; exact hout ⟨n, hgt, by linarith⟩
    have hclose : |θ j - θ r₁ - ((2 * (q₁ - n) - 1 : ℤ) : ℝ) * Real.pi| ≤ δ₀ := by
      rw [abs_le]; push_cast; constructor <;> linarith
    rcases hθ_pi_gap j r₁ (2 * (q₁ - n) - 1) with h0' | hge
    · have heq := abs_eq_zero.mp h0'; obtain ⟨q_opp, hq_opp⟩ := hθ_opp_mod j
      exact (hθ_mod_2pi (oppIdx j) r₁ (q_opp - (q₁ - n)) (by push_cast at heq ⊢; linarith)).symm
    · linarith
  · intro j r₂ a' b' ⟨q₂, hb'⟩ hin hout
    rw [wrap2pi_mem_arcOpen] at hin hout; obtain ⟨n, hna, hnb⟩ := hin
    have hnb_ge : b' ≤ θ j + Real.pi / 2 + δ₀ + (n : ℝ) * (2 * Real.pi) := by
      by_contra hlt; push Not at hlt; exact hout ⟨n, by linarith, hlt⟩
    have hclose : |θ j - θ r₂ - ((2 * (q₂ - n) + 1 : ℤ) : ℝ) * Real.pi| ≤ δ₀ := by
      rw [abs_le]; push_cast; constructor <;> linarith
    rcases hθ_pi_gap j r₂ (2 * (q₂ - n) + 1) with h0' | hge
    · have heq := abs_eq_zero.mp h0'; obtain ⟨q_opp, hq_opp⟩ := hθ_opp_mod j
      exact (hθ_mod_2pi (oppIdx j) r₂ (q_opp - (q₂ - n) - 1) (by push_cast at heq ⊢; linarith)).symm
    · linarith
  · intro j c sgn hsgn r
    rw [cos_wrap2pi_sub, ne_eq, cos_eq_zero_iff_int]; rintro ⟨n, hn⟩
    have heq : θ j - θ r - ((n - c : ℤ) : ℝ) * Real.pi = -sgn := by push_cast at hn ⊢; linarith
    rcases hθ_pi_gap j r (n - c) with h0' | hge
    · rw [heq, abs_neg] at h0'
      rcases hsgn with rfl | rfl
      · rw [abs_of_pos hδ₀_pos] at h0'; linarith
      · rw [abs_neg, abs_of_pos hδ₀_pos] at h0'; linarith
    · rw [heq, abs_neg] at hge
      rcases hsgn with rfl | rfl
      · rw [abs_of_pos hδ₀_pos] at hge; linarith
      · rw [abs_neg, abs_of_pos hδ₀_pos] at hge; linarith

/-- Single CCW-neighbor step for a 2D circle tiling by cones of a `2m`-gon. -/
lemma belt_circle_ccw_step {m : ℕ} (hm : 2 ≤ m)
    {ι : Type*} [DecidableEq ι] (V_x : Finset ι)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j))
    (openArc : ι → Set ℝ)
    (hopenArc_disj : ∀ w₁ ∈ V_x, ∀ w₂ ∈ V_x, w₁ ≠ w₂ → Disjoint (openArc w₁) (openArc w₂))
    (hopenArc_cov : ∀ t ∈ Ico 0 (2 * Real.pi), (∀ j : Fin (2 * m), Real.cos (t - θ j) ≠ 0) →
      ∃ w ∈ V_x, t ∈ openArc w)
    (hopenArc_class : ∀ w ∈ V_x,
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) ∨
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)))
    {w : ι} (hw : w ∈ V_x) (j : Fin (2 * m))
    (hw_arc : openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) ∨
      openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) :
    let opp : Fin (2 * m) := ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
    let prev : Fin (2 * m) := ⟨(opp.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    ∃ w' ∈ V_x, openArc w' = arcOpen (θ opp + Real.pi / 2) (θ opp + 3 * Real.pi / 2) ∨
      openArc w' = arcOpen (θ prev + Δ prev + Real.pi / 2) (θ prev + 3 * Real.pi / 2) := by
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun r => ⟨(r.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun r => ⟨(r.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin (2 * m) → Fin (2 * m) := fun r => ⟨(r.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ r : Fin (2 * m), nextIdx (prevIdx r) = r := fun r => Fin.ext (by
    have := r.2; dsimp only [nextIdx, prevIdx]
    rw [show ((r.1 + 2 * m - 1) % (2 * m) + 1) % (2 * m) = (r.1 + 2 * m - 1 + 1) % (2 * m) by simp [Nat.add_mod],
      show r.1 + 2 * m - 1 + 1 = r.1 + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2])
  have hnext_inj : Function.Injective nextIdx := fun a b hab => by
    have ha := a.2; have hb := b.2; have h := congr_arg Fin.val hab; dsimp only [nextIdx] at h
    apply Fin.ext; by_cases h1 : a.1 + 1 < 2 * m <;> by_cases h2 : b.1 + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, show b.1 + 1 = 2 * m by omega, Nat.mod_self] at h; omega
    · rw [show a.1 + 1 = 2 * m by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · omega
  obtain ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, _, _, _, hleft_detect, _, hncos_shift⟩ :=
    belt_circle_angle_helpers hm θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_opp hΔ_sum hθ_next
  have hδ₀_lt_pi : δ₀ < Real.pi := by linarith [h2δ_le ⟨0, by omega⟩, hΔ_lt ⟨0, by omega⟩]
  have hC_end : ∀ r : Fin (2 * m), ∃ q : ℤ, θ r + Δ r + Real.pi / 2 = θ (nextIdx r) + Real.pi / 2 + (q : ℝ) * (2 * Real.pi) := fun r => by
    by_cases hlast : r.1 + 1 < 2 * m
    · exact ⟨0, by rw [(hθ_next r).1 hlast]; simp⟩
    · exact ⟨1, by rw [← (hθ_next r).2 hlast]; push_cast; ring⟩
  have hw_in : wrap2pi (θ j + 3 * Real.pi / 2 - δ₀) ∈ openArc w := by
    rcases hw_arc with hE | hC
    · rw [hE, wrap2pi_mem_arcOpen]; exact ⟨0, by simp; linarith, by simp; linarith⟩
    · rw [hC, wrap2pi_mem_arcOpen]
      exact ⟨0, by simp; linarith [hΔ_add_2δ j, hδ₀_pos], by simp; linarith [hδ₀_pos]⟩
  have hncos := hncos_shift j 1 δ₀ (Or.inl rfl)
  rw [show θ j + ((2 * (1 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) + δ₀ = θ j + 3 * Real.pi / 2 + δ₀ by push_cast; ring] at hncos
  obtain ⟨w', hw'Vx, hw'in⟩ := hopenArc_cov _ (wrap2pi_mem _) hncos
  have hw'_ne : w' ≠ w := fun heq => by
    subst heq; rcases hw_arc with hE | hC
    · rw [hE, wrap2pi_mem_arcOpen] at hw'in; obtain ⟨n, h1, h2⟩ := hw'in
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      · simp at h2; linarith
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    · rw [hC, wrap2pi_mem_arcOpen] at hw'in; obtain ⟨n, h1, h2⟩ := hw'in
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos, hΔ_pos j]
      · simp at h2; linarith
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
  have hw'out : wrap2pi (θ j + 3 * Real.pi / 2 - δ₀) ∉ openArc w' :=
    Set.disjoint_left.mp (hopenArc_disj w hw w' hw'Vx hw'_ne.symm) hw_in
  refine ⟨w', hw'Vx, ?_⟩
  rcases hopenArc_class w' hw'Vx with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr] at hw'in hw'out
    have := hleft_detect j r _ _ ⟨0, by simp⟩ hw'in hw'out
    rw [this] at hr; exact Or.inl hr
  · rw [hr] at hw'in hw'out
    have h1 := hleft_detect j (nextIdx r) _ _ (hC_end r) hw'in hw'out
    have hr_eq : r = prevIdx (oppIdx j) := hnext_inj (by rw [h1, hnext_prev])
    rw [hr_eq] at hr; exact Or.inr hr

/-- No-edge-cone + CCW-neighbor lemma for a 2D circle tiling by cones of a `2m`-gon (`m ≥ 4`). -/
lemma belt_circle_ccw_and_no_edge {m : ℕ} (hm4 : 4 ≤ m)
    {ι : Type*} [DecidableEq ι] (V_x : Finset ι) (w₀ : ι) (hw₀ : w₀ ∈ V_x)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j))
    (openArc : ι → Set ℝ)
    (hopenArc_sub : ∀ w ∈ V_x, openArc w ⊆ Ico 0 (2 * Real.pi))
    (hopenArc_disj : ∀ w₁ ∈ V_x, ∀ w₂ ∈ V_x, w₁ ≠ w₂ → Disjoint (openArc w₁) (openArc w₂))
    (hopenArc_cov : ∀ t ∈ Ico 0 (2 * Real.pi), (∀ j : Fin (2 * m), Real.cos (t - θ j) ≠ 0) →
      ∃ w ∈ V_x, t ∈ openArc w)
    (hopenArc_class : ∀ w ∈ V_x,
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) ∨
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)))
    (hw₀_arc : openArc w₀ = arcOpen (θ ⟨0, by omega⟩ + Δ ⟨0, by omega⟩ + Real.pi / 2)
      (θ ⟨0, by omega⟩ + 3 * Real.pi / 2)) :
    ∀ (w : ι) (_ : w ∈ V_x) (j : Fin (2 * m)),
      openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) →
      ∃ w' ∈ V_x,
        openArc w' = arcOpen
          (θ ⟨((j.1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ +
           Δ ⟨((j.1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + Real.pi / 2)
          (θ ⟨((j.1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 3 * Real.pi / 2) := by
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ j : Fin (2 * m), nextIdx (prevIdx j) = j := fun j => Fin.ext (by
    have := j.2; dsimp only [nextIdx, prevIdx]
    rw [show ((j.1 + 2 * m - 1) % (2 * m) + 1) % (2 * m) = (j.1 + 2 * m - 1 + 1) % (2 * m) by simp [Nat.add_mod],
      show j.1 + 2 * m - 1 + 1 = j.1 + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
  obtain ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, _, _, hθ_opp_mod, _, hright_detect, hncos_shift⟩ :=
    belt_circle_angle_helpers (by omega) θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_opp hΔ_sum hθ_next
  have hδ₀_lt_pi : δ₀ < Real.pi := by linarith [h2δ_le ⟨0, by omega⟩, hΔ_lt ⟨0, by omega⟩]
  have hC_end : ∀ r : Fin (2 * m), ∃ q : ℤ, θ r + Δ r + Real.pi / 2 = θ (nextIdx r) + Real.pi / 2 + (q : ℝ) * (2 * Real.pi) := fun r => by
    by_cases hlast : r.1 + 1 < 2 * m
    · exact ⟨0, by rw [(hθ_next r).1 hlast]; simp⟩
    · exact ⟨1, by rw [← (hθ_next r).2 hlast]; push_cast; ring⟩
  have hΔ_mod : ∀ s : Fin (2 * m), Δ s = Δ ⟨s.1 % m, by have := Nat.mod_lt s.1 (show 0 < m by omega); omega⟩ := fun s => by
    by_cases hs : s.1 < m
    · congr 1; exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt hs).symm)
    · have hs_lt := s.2
      have h1 : Δ s = Δ (oppIdx ⟨s.1 - m, by omega⟩) :=
        congr_arg Δ (Fin.ext (by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      rw [h1, hΔ_opp]; congr 1; apply Fin.ext; dsimp only
      conv_rhs => rw [show s.1 = (s.1 - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hccw := fun (w : ι) (hw : w ∈ V_x) (j : Fin (2 * m)) h =>
    belt_circle_ccw_step (by omega) V_x θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next
      openArc hopenArc_disj hopenArc_cov hopenArc_class hw j h
  have hno_E : ∀ w ∈ V_x, ∀ r : Fin (2 * m), openArc w ≠ arcOpen (θ r + Real.pi / 2) (θ r + 3 * Real.pi / 2) := by
    intro w hw r hE
    have hnot_oppE : ∀ w' ∈ V_x, openArc w' ≠ arcOpen (θ (oppIdx r) + Real.pi / 2) (θ (oppIdx r) + 3 * Real.pi / 2) := by
      intro w' hw' hE'
      have hne_0w : w₀ ≠ w := fun h => by
        rw [← h, hw₀_arc] at hE; have hv := congr_arg volume hE
        rw [volume_arcOpen (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [hΔ_pos ⟨0, by omega⟩, Real.pi_pos]),
          volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
          ENNReal.ofReal_eq_ofReal_iff (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [Real.pi_pos])] at hv
        linarith [hΔ_pos ⟨0, by omega⟩]
      have hne_0w' : w₀ ≠ w' := fun h => by
        rw [← h, hw₀_arc] at hE'; have hv := congr_arg volume hE'
        rw [volume_arcOpen (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [hΔ_pos ⟨0, by omega⟩, Real.pi_pos]),
          volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
          ENNReal.ofReal_eq_ofReal_iff (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [Real.pi_pos])] at hv
        linarith [hΔ_pos ⟨0, by omega⟩]
      have hne_ww' : w ≠ w' := fun h => by
        rw [← h, hE] at hE'
        have hin : wrap2pi (θ r + Real.pi) ∈ arcOpen (θ r + Real.pi / 2) (θ r + 3 * Real.pi / 2) := by
          rw [wrap2pi_mem_arcOpen]; exact ⟨0, by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
        rw [hE', wrap2pi_mem_arcOpen] at hin; obtain ⟨n, h1, h2⟩ := hin
        obtain ⟨q, hq⟩ := hθ_opp_mod r
        rcases (show n + q ≤ -1 ∨ n + q = 0 ∨ 1 ≤ n + q by omega) with hle | heq | hge
        · have hnr : ((n + q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
          push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2]
        · have hnr : (n : ℝ) + (q : ℝ) = 0 := by exact_mod_cast heq
          nlinarith [Real.pi_pos, hq, h1, h2]
        · have hnr : (1 : ℝ) ≤ ((n + q : ℤ) : ℝ) := by exact_mod_cast hge
          push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2]
      have hvol_le : volume (openArc w ∪ openArc w' ∪ openArc w₀) ≤ volume (Ico (0 : ℝ) (2 * Real.pi)) :=
        measure_mono fun t ht => by rcases ht with (ht | ht) | ht <;> exact hopenArc_sub _ (by assumption) ht
      rw [measure_union (Disjoint.union_left (hopenArc_disj w hw w₀ hw₀ hne_0w.symm)
          (hopenArc_disj w' hw' w₀ hw₀ hne_0w'.symm)) (by rw [hw₀_arc]; exact arcOpen_measurableSet _ _),
        measure_union (hopenArc_disj w hw w' hw' hne_ww') (by rw [hE']; exact arcOpen_measurableSet _ _),
        hE, hE', hw₀_arc, volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        volume_arcOpen (by linarith [hΔ_lt ⟨0, by omega⟩]) (by linarith [hΔ_pos ⟨0, by omega⟩, Real.pi_pos]),
        Real.volume_Ico, sub_zero,
        ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [hΔ_lt ⟨0, by omega⟩]),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
      linarith [hΔ_lt ⟨0, by omega⟩]
    have hw_right : wrap2pi (θ r + Real.pi / 2 + δ₀) ∈ openArc w := by
      rw [hE, wrap2pi_mem_arcOpen]; exact ⟨0, by simp; linarith, by simp; linarith⟩
    have hncos_cw := hncos_shift r 0 (-δ₀) (Or.inr rfl)
    rw [show θ r + ((2 * (0 : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) + -δ₀ = θ r + Real.pi / 2 - δ₀ by push_cast; ring] at hncos_cw
    obtain ⟨w_cw, hw_cw_Vx, hw_cw_in⟩ := hopenArc_cov _ (wrap2pi_mem _) hncos_cw
    have hcw_ne : w_cw ≠ w := fun h => by
      subst h; rw [hE, wrap2pi_mem_arcOpen] at hw_cw_in; obtain ⟨n, h1, h2⟩ := hw_cw_in
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      · linarith
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    have hcw_out : wrap2pi (θ r + Real.pi / 2 + δ₀) ∉ openArc w_cw :=
      Set.disjoint_left.mp (hopenArc_disj w hw w_cw hw_cw_Vx hcw_ne.symm) hw_right
    have hcw_C : openArc w_cw = arcOpen (θ (oppIdx r) + Δ (oppIdx r) + Real.pi / 2) (θ (oppIdx r) + 3 * Real.pi / 2) := by
      rcases hopenArc_class w_cw hw_cw_Vx with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs] at hw_cw_in hcw_out
        have hs_eq := hright_detect r s _ _ ⟨0, by simp⟩ hw_cw_in hcw_out
        rw [hs_eq] at hs; exact (hnot_oppE w_cw hw_cw_Vx hs).elim
      · rw [hs] at hw_cw_in hcw_out
        have hs_eq := hright_detect r s _ _ ⟨0, by simp⟩ hw_cw_in hcw_out
        rwa [hs_eq] at hs
    obtain ⟨w_ccw, hw_ccw_Vx, hccw_arc⟩ := hccw w hw r (Or.inl hE)
    have hccw_C := hccw_arc.resolve_left (hnot_oppE w_ccw hw_ccw_Vx)
    have hne_ccw_w : w_ccw ≠ w := fun h => by
      rw [h, hE] at hccw_C; have hv := congr_arg volume hccw_C
      rw [volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        volume_arcOpen (by linarith [hΔ_lt (prevIdx (oppIdx r))]) (by linarith [hΔ_pos (prevIdx (oppIdx r)), Real.pi_pos]),
        ENNReal.ofReal_eq_ofReal_iff (by linarith [Real.pi_pos]) (by linarith [hΔ_lt (prevIdx (oppIdx r))])] at hv
      linarith [hΔ_pos (prevIdx (oppIdx r))]
    have hne_ccw_cw : w_ccw ≠ w_cw := fun h => by
      rw [h, hcw_C] at hccw_C
      have hin : wrap2pi (θ (oppIdx r) + 3 * Real.pi / 2 - δ₀) ∈
          arcOpen (θ (oppIdx r) + Δ (oppIdx r) + Real.pi / 2) (θ (oppIdx r) + 3 * Real.pi / 2) := by
        rw [wrap2pi_mem_arcOpen]
        exact ⟨0, by simp; linarith [hΔ_add_2δ (oppIdx r), hδ₀_pos], by simp; linarith [hδ₀_pos]⟩
      rw [hccw_C, wrap2pi_mem_arcOpen] at hin; obtain ⟨n, h1, h2⟩ := hin
      obtain ⟨q, hq⟩ := hC_end (prevIdx (oppIdx r)); rw [hnext_prev] at hq
      rcases (show n - q ≤ -1 ∨ n - q = 0 ∨ 1 ≤ n - q by omega) with hle | heq | hge
      · have hnr : ((n - q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
        push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2, hΔ_lt (prevIdx (oppIdx r)), h2δ_le (prevIdx (oppIdx r)), hδ₀_lt_pi]
      · have hnr : (n : ℝ) = (q : ℝ) := by exact_mod_cast (show n = q by omega)
        nlinarith [hq, h1, h2, h2δ_le (prevIdx (oppIdx r)), hδ₀_pos]
      · have hnr : (1 : ℝ) ≤ ((n - q : ℤ) : ℝ) := by exact_mod_cast hge
        push_cast at hnr; nlinarith [Real.pi_pos, hq, h1, h2, h2δ_le (prevIdx (oppIdx r)), hδ₀_pos]
    have hvol_le : volume (openArc w ∪ openArc w_ccw ∪ openArc w_cw) ≤ volume (Ico (0 : ℝ) (2 * Real.pi)) :=
      measure_mono fun t ht => by rcases ht with (ht | ht) | ht <;> exact hopenArc_sub _ (by assumption) ht
    rw [measure_union (Disjoint.union_left (hopenArc_disj w hw w_cw hw_cw_Vx hcw_ne.symm)
        (hopenArc_disj w_ccw hw_ccw_Vx w_cw hw_cw_Vx hne_ccw_cw)) (by rw [hcw_C]; exact arcOpen_measurableSet _ _),
      measure_union (hopenArc_disj w hw w_ccw hw_ccw_Vx hne_ccw_w.symm) (by rw [hccw_C]; exact arcOpen_measurableSet _ _),
      hE, hccw_C, hcw_C,
      volume_arcOpen (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      volume_arcOpen (by linarith [hΔ_lt (prevIdx (oppIdx r))]) (by linarith [hΔ_pos (prevIdx (oppIdx r)), Real.pi_pos]),
      volume_arcOpen (by linarith [hΔ_lt (oppIdx r)]) (by linarith [hΔ_pos (oppIdx r), Real.pi_pos]),
      Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [hΔ_lt (prevIdx (oppIdx r))]),
      ← ENNReal.ofReal_add (by linarith [Real.pi_pos, hΔ_lt (prevIdx (oppIdx r))]) (by linarith [hΔ_lt (oppIdx r)]),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
    set a₁ : Fin m := ⟨(prevIdx (oppIdx r)).1 % m, Nat.mod_lt _ (by omega)⟩
    set a₂ : Fin m := ⟨(oppIdx r).1 % m, Nat.mod_lt _ (by omega)⟩
    have ha12_ne : a₁ ≠ a₂ := fun h => by
      have hval := congr_arg Fin.val h; dsimp only [a₁, a₂, prevIdx] at hval
      rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩] at hval
      have h1 : (((oppIdx r).1 + 2 * m - 1) % m + 1) % m = (oppIdx r).1 % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (oppIdx r).1 + 2 * m - 1 + 1 = (oppIdx r).1 + m * 2 by omega, Nat.add_mul_mod_self_left]
      rw [hval] at h1
      have hlt := Nat.mod_lt (oppIdx r).1 (show 0 < m by omega)
      by_cases hlt1 : (oppIdx r).1 % m + 1 < m
      · rw [Nat.mod_eq_of_lt hlt1] at h1; omega
      · rw [show (oppIdx r).1 % m + 1 = m by omega, Nat.mod_self] at h1; omega
    have hcard : ({a₁, a₂} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_pair ha12_ne, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a₃, _, ha₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₃
    have hsum3 : ∑ i ∈ ({a₁, a₂, a₃} : Finset (Fin m)), Δ ⟨i.1, by omega⟩ ≤ Real.pi := by
      rw [← hΔ_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (hΔ_pos _).le)
    rw [Finset.sum_insert (by simp [ha12_ne, Ne.symm ha₃.1]), Finset.sum_pair (Ne.symm ha₃.2)] at hsum3
    rw [hΔ_mod (prevIdx (oppIdx r)), hΔ_mod (oppIdx r)] at hvol_le
    linarith [hΔ_pos ⟨a₃.1, by omega⟩]
  intro w hw j hC
  obtain ⟨w', hw', h'⟩ := hccw w hw j (Or.inr hC)
  exact ⟨w', hw', h'.resolve_left (hno_E w' hw' (oppIdx j))⟩

/-- Pure 1D circle-packing contradiction: a centrally symmetric `2m`-gon with `m ≥ 4` cannot
have its vertex/edge cones tile `S¹` with disjoint interiors when `C 0` is present. -/
lemma belt_circle_packing_le_three {m : ℕ} (hm4 : 4 ≤ m)
    {ι : Type*} [DecidableEq ι] (V_x : Finset ι) (w₀ : ι) (hw₀ : w₀ ∈ V_x)
    (θ Δ : Fin (2 * m) → ℝ)
    (hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi))
    (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j))
    (openArc : ι → Set ℝ)
    (hopenArc_sub : ∀ w ∈ V_x, openArc w ⊆ Ico 0 (2 * Real.pi))
    (hopenArc_disj : ∀ w₁ ∈ V_x, ∀ w₂ ∈ V_x, w₁ ≠ w₂ → Disjoint (openArc w₁) (openArc w₂))
    (hopenArc_cov : ∀ t ∈ Ico 0 (2 * Real.pi), (∀ j : Fin (2 * m), Real.cos (t - θ j) ≠ 0) →
      ∃ w ∈ V_x, t ∈ openArc w)
    (hopenArc_class : ∀ w ∈ V_x,
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)) ∨
      (∃ j : Fin (2 * m), openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2)))
    (hw₀_arc : openArc w₀ = arcOpen (θ ⟨0, by omega⟩ + Δ ⟨0, by omega⟩ + Real.pi / 2)
      (θ ⟨0, by omega⟩ + 3 * Real.pi / 2)) : False := by
  have hccw_C := belt_circle_ccw_and_no_edge hm4 V_x w₀ hw₀ θ Δ hθ_mem hθ_strict hθ0 hθ_high
    hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next openArc hopenArc_sub hopenArc_disj hopenArc_cov hopenArc_class hw₀_arc
  obtain ⟨δ₀, hδ₀_pos, h2δ_le, hΔ_add_2δ, hθ_pi_gap, hθ_mod_2pi, _, _, _, _⟩ :=
    belt_circle_angle_helpers (by omega) θ Δ hθ_mem hθ_strict hθ0 hθ_high hΔ_pos hΔ_opp hΔ_sum hθ_next
  let rSeq : ℕ → Fin (2 * m) := fun t => ⟨(t * (m - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hrSeq_step : ∀ t : ℕ,
      (⟨(((rSeq t).1 + m) % (2 * m) + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = rSeq (t + 1) := fun t => by
    apply Fin.ext; dsimp only [rSeq]
    rw [show ((t * (m - 1)) % (2 * m) + m) % (2 * m) = (t * (m - 1) + m) % (2 * m) by simp [Nat.add_mod]]
    have hlt := Nat.mod_lt (t * (m - 1) + m) (show 0 < 2 * m by omega)
    rw [show (t * (m - 1) + m) % (2 * m) + 2 * m - 1 = (t * (m - 1) + m) % (2 * m) + (2 * m - 1) by omega,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show t * (m - 1) + m + (2 * m - 1) = (t + 1) * (m - 1) + 2 * m by
        have : (t + 1) * (m - 1) = t * (m - 1) + (m - 1) := by ring
        omega,
      Nat.add_mod_right]
  have htile_seq : ∀ t : ℕ, ∃ w ∈ V_x, openArc w = arcOpen (θ (rSeq t) + Δ (rSeq t) + Real.pi / 2) (θ (rSeq t) + 3 * Real.pi / 2) := by
    intro t; induction t with
    | zero => refine ⟨w₀, hw₀, ?_⟩; have : rSeq 0 = ⟨0, by omega⟩ := Fin.ext (by simp [rSeq]); rwa [this]
    | succ t ih =>
      obtain ⟨w, hw, harc⟩ := ih
      obtain ⟨w', hw', harc'⟩ := hccw_C w hw (rSeq t) harc
      exact ⟨w', hw', by rwa [hrSeq_step t] at harc'⟩
  choose wSeq hwSeq_Vx hwSeq_arc using htile_seq
  have hper_ex : ∃ K : ℕ, 0 < K ∧ (K * (m - 1)) % (2 * m) = 0 := ⟨2 * m, by omega, by rw [Nat.mul_mod_right]⟩
  set K : ℕ := Nat.find hper_ex
  have hK_spec := Nat.find_spec hper_ex
  have hm_dvd_K : m ∣ K := by
    have hcop : Nat.Coprime m (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    exact hcop.dvd_of_dvd_mul_right (dvd_trans ⟨2, by ring⟩ (Nat.dvd_of_mod_eq_zero hK_spec.2))
  obtain ⟨q, hKq⟩ := hm_dvd_K
  have hKpos : 0 < K := hK_spec.1
  have hq_pos : 0 < q := by nlinarith
  have hrSeq_inj : ∀ a b : Fin K, rSeq a.1 = rSeq b.1 → a = b := by
    intro a b hab; by_contra hne'
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab.symm (Ne.symm hne') (by have : a.1 ≠ b.1 := fun h => hne' (Fin.ext h); omega)
    have hval := congr_arg Fin.val hab; dsimp only [rSeq] at hval
    have hdvd : 2 * m ∣ (b.1 - a.1) * (m - 1) := by
      rw [Nat.sub_mul]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right (m - 1) hlt.le)).mp hval
    exact Nat.find_min hper_ex (by have := b.2; omega) ⟨by omega, Nat.mod_eq_zero_of_dvd hdvd⟩
  have hwSeq_inj : ∀ a b : Fin K, wSeq a.1 = wSeq b.1 → a = b := by
    intro a b hab
    have harc_eq : openArc (wSeq a.1) = openArc (wSeq b.1) := by rw [hab]
    rw [hwSeq_arc a.1, hwSeq_arc b.1] at harc_eq
    have hin : wrap2pi (θ (rSeq a.1) + 3 * Real.pi / 2 - δ₀) ∈
        arcOpen (θ (rSeq b.1) + Δ (rSeq b.1) + Real.pi / 2) (θ (rSeq b.1) + 3 * Real.pi / 2) := by
      rw [← harc_eq, wrap2pi_mem_arcOpen]
      exact ⟨0, by simp; linarith [hΔ_add_2δ (rSeq a.1), hδ₀_pos], by simp; linarith [hδ₀_pos]⟩
    have hout : wrap2pi (θ (rSeq a.1) + 3 * Real.pi / 2 + δ₀) ∉
        arcOpen (θ (rSeq b.1) + Δ (rSeq b.1) + Real.pi / 2) (θ (rSeq b.1) + 3 * Real.pi / 2) := by
      rw [← harc_eq, wrap2pi_mem_arcOpen]; rintro ⟨n, h1, h2⟩
      rcases (show n ≤ -1 ∨ n = 0 ∨ 1 ≤ n by omega) with hn | rfl | hn
      · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn
        nlinarith [Real.pi_pos, hΔ_pos (rSeq a.1), h2δ_le ⟨0, by omega⟩, hΔ_lt ⟨0, by omega⟩]
      · simp at h2; linarith [hδ₀_pos]
      · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    rw [wrap2pi_mem_arcOpen] at hin hout; obtain ⟨n, hna, hnb⟩ := hin
    have hnb_ge : θ (rSeq b.1) + 3 * Real.pi / 2 ≤ θ (rSeq a.1) + 3 * Real.pi / 2 + δ₀ + (n : ℝ) * (2 * Real.pi) := by
      by_contra hlt; push Not at hlt; exact hout ⟨n, by linarith, hlt⟩
    have hclose : |θ (rSeq a.1) - θ (rSeq b.1) - ((-2 * n : ℤ) : ℝ) * Real.pi| ≤ δ₀ := by
      rw [abs_le]; push_cast; constructor <;> linarith
    rcases hθ_pi_gap (rSeq a.1) (rSeq b.1) (-2 * n) with h0' | hge
    · have heq := abs_eq_zero.mp h0'
      exact hrSeq_inj a b (hθ_mod_2pi (rSeq a.1) (rSeq b.1) n (by push_cast at heq; linarith))
    · linarith
  have hvol_sum : ∑ t : Fin K, volume (openArc (wSeq t.1)) ≤ volume (Ico (0 : ℝ) (2 * Real.pi)) := by
    rw [← measure_biUnion_finset (fun a _ b _ hne' =>
        hopenArc_disj _ (hwSeq_Vx a.1) _ (hwSeq_Vx b.1) (fun h => hne' (hwSeq_inj a b h)))
      (fun a _ => by rw [hwSeq_arc a.1]; exact arcOpen_measurableSet _ _)]
    exact measure_mono fun y hy => by obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp hy; exact hopenArc_sub _ (hwSeq_Vx a.1) ha
  have hsum_real : ∑ t : Fin K, (Real.pi - Δ (rSeq t.1)) ≤ 2 * Real.pi := by
    have h1 : ∑ t : Fin K, volume (openArc (wSeq t.1)) = ENNReal.ofReal (∑ t : Fin K, (Real.pi - Δ (rSeq t.1))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun t _ => by linarith [hΔ_lt (rSeq t.1)]]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hwSeq_arc t.1, volume_arcOpen (by linarith [hΔ_lt (rSeq t.1)]) (by linarith [hΔ_pos (rSeq t.1), Real.pi_pos])]
      congr 1; ring
    rw [h1, Real.volume_Ico, sub_zero, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_sum; exact hvol_sum
  have hΔ_mod : ∀ s : Fin (2 * m), Δ s = Δ ⟨s.1 % m, by have := Nat.mod_lt s.1 (show 0 < m by omega); omega⟩ := fun s => by
    by_cases hs : s.1 < m
    · congr 1; exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt hs).symm)
    · have hs_lt := s.2
      have h1 : Δ s = Δ ⟨((s.1 - m) + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
        congr_arg Δ (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      rw [h1, hΔ_opp ⟨s.1 - m, by omega⟩]; congr 1; apply Fin.ext; dsimp only
      conv_rhs => rw [show s.1 = (s.1 - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsum_Δ : ∑ t : Fin K, Δ (rSeq t.1) = (q : ℝ) * Real.pi := by
    let e : Fin q × Fin m ≃ Fin K :=
      { toFun := fun p => ⟨p.1.1 * m + p.2.1, by rw [hKq]; have := p.1.2; have := p.2.2; nlinarith⟩
        invFun := fun t => (⟨t.1 / m, Nat.div_lt_of_lt_mul (by rw [← hKq]; exact t.2)⟩,
          ⟨t.1 % m, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · change (a.1 * m + b.1) / m = a.1; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.2, add_zero]
          · change (a.1 * m + b.1) % m = b.1; rw [Nat.mul_add_mod_of_lt b.2]
        right_inv := fun t => Fin.ext (by change t.1 / m * m + t.1 % m = t.1; rw [Nat.mul_comm]; exact Nat.div_add_mod t.1 m) }
    rw [← Fintype.sum_equiv e (fun p => Δ (rSeq (e p).1)) (fun t => Δ (rSeq t.1)) (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ a : Fin q, ∑ j : Fin m, Δ (rSeq (e (a, j)).1) = Real.pi := fun a => by
      let f : Fin m ≃ Fin m :=
        { toFun := fun j => ⟨(m - j.1) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun j => ⟨(m - j.1) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun j => Fin.ext (by
            dsimp only; have hj := j.2; by_cases h0' : j.1 = 0
            · simp [h0']
            · rw [Nat.mod_eq_of_lt (show m - j.1 < m by omega), show m - (m - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj])
          right_inv := fun j => Fin.ext (by
            dsimp only; have hj := j.2; by_cases h0' : j.1 = 0
            · simp [h0']
            · rw [Nat.mod_eq_of_lt (show m - j.1 < m by omega), show m - (m - j.1) = j.1 by omega, Nat.mod_eq_of_lt hj]) }
      rw [← hΔ_sum]
      refine Fintype.sum_equiv f _ _ fun j => ?_
      rw [hΔ_mod (rSeq (e (a, j)).1)]; congr 1; apply Fin.ext
      change (((a.1 * m + j.1) * (m - 1)) % (2 * m)) % m = (m - j.1) % m
      rw [Nat.mod_mod_of_dvd _ ⟨2, by ring⟩]
      have hj := j.2
      rw [show ((a.1 * m + j.1) * (m - 1)) % m = (j.1 * (m - 1)) % m by
        rw [add_mul, show a.1 * m * (m - 1) = m * (a.1 * (m - 1)) by ring, Nat.mul_add_mod]]
      by_cases h0' : j.1 = 0
      · simp [h0']
      · rw [Nat.mod_eq_of_lt (show m - j.1 < m by omega),
          show j.1 * (m - 1) = m * (j.1 - 1) + (m - j.1) by
            have h1 : m * (j.1 - 1) + m = j.1 * m := by
              have hj1 : j.1 = (j.1 - 1) + 1 := by omega
              conv_rhs => rw [hj1]
              rw [add_mul, one_mul, Nat.mul_comm]
            have h2 : j.1 * (m - 1) + j.1 = j.1 * m := by
              calc j.1 * (m - 1) + j.1 = j.1 * (m - 1) + j.1 * 1 := by simp
                _ = j.1 * ((m - 1) + 1) := by rw [← mul_add]
                _ = j.1 * m := by rw [Nat.sub_add_cancel (by omega)]
            omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (show m - j.1 < m by omega)]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_Δ, hKq, Nat.cast_mul] at hsum_real
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have h3le : (3 : ℝ) ≤ ((m : ℝ) - 1) * (q : ℝ) := by nlinarith
  nlinarith [Real.pi_pos, h3le, hsum_real]

/-- For a 6-belt (`m = 3`) around `relintRidge S u₁ u₂`, computes the exact reflected ridges
`x - v u₁ ∈ relintRidge S u₃ (-u₁)`, `x - v u₂ ∈ relintRidge S (-u₂) (-u₃)` and the
Venkov–McMullen 6-belt relation `v u₁ - v u₂ + v u₃ = 0`. -/
lemma six_belt_shifts_and_relation {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (hW_span : ∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (u : Fin 6 → EuclideanSpace ℝ (Fin (k + 2))) (θ : Fin 6 → ℝ)
    (hu_inj : Function.Injective u)
    (hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔ ∃ j, u j = w)
    (hu0 : u 0 = u₁) (hu1 : u 1 = u₂)
    (hu_neg : ∀ j : Fin 6, u ⟨(j.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩ = -u j)
    (hθ_eq : ∀ j, θ j = planeAng e₁ e₂ (u j))
    (hθ_strict : StrictMono θ) (hθ0 : θ 0 = 0)
    (hθ_high : ∀ j : Fin 3, θ ⟨j.1 + 3, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi) :
    let W := Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin (k + 2))))
    let u₃ := u 2
    u₃ ∈ facetNormals S ∧ u₃ ∈ W ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧ u₃ ≠ -u₁ ∧ u₃ ≠ -u₂ ∧
      (∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _)) ∧
      v u₁ - v u₂ + v u₃ = 0 ∧
      (∀ x ∈ relintRidge S u₁ u₂,
        x - v u₁ ∈ relintRidge S u₃ (-u₁) ∧ x - v u₂ ∈ relintRidge S (-u₂) (-u₃)) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  set u₃ : EuclideanSpace ℝ (Fin (k + 2)) := u 2
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_symm : ∀ x ∈ P, -x ∈ P := fun x hx => by
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u' hu'; simpa [inner_neg_left, inner_neg_right] using hx (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
  have hu_mem : ∀ j : Fin 6, u j ∈ facetNormals S ∧ u j ∈ W := fun j => (hu_surj (u j)).mpr ⟨j, rfl⟩
  have hu_ne0 : ∀ j : Fin 6, u j ≠ 0 := fun j => facetNormal_ne_zero (Nat.succ_pos _) (hu_mem j).1
  let nextIdx : Fin 6 → Fin 6 := fun j => ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin 6 → Fin 6 := fun j => ⟨(j.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩
  have hneg0 : u 3 = -u₁ := by have h := hu_neg 0; rw [hu0] at h; exact h
  have hneg1 : u 4 = -u₂ := by have h := hu_neg 1; rw [hu1] at h; exact h
  have hneg2 : u 5 = -u₃ := by have h := hu_neg 2; exact h
  have hne31 : u₃ ≠ u₁ := fun h => by rw [← hu0] at h; exact absurd (hu_inj h) (by decide)
  have hne32 : u₃ ≠ u₂ := fun h => by rw [← hu1] at h; exact absurd (hu_inj h) (by decide)
  have hne3n1 : u₃ ≠ -u₁ := fun h => by rw [← hneg0] at h; exact absurd (hu_inj h) (by decide)
  have hne3n2 : u₃ ≠ -u₂ := fun h => by rw [← hneg1] at h; exact absurd (hu_inj h) (by decide)
  have hB_eq : ∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _) := by
    intro w; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [hu_surj w]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j
      · exact Or.inl hu0
      · exact Or.inr (Or.inl hu1)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hneg0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hneg2))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, hu0⟩
      · exact ⟨1, hu1⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, hneg0⟩
      · exact ⟨4, hneg1⟩
      · exact ⟨5, hneg2⟩
  have hθ3 : θ 3 = Real.pi := by have := hθ_high 0; simpa [hθ0] using this
  have hθ4 : θ 4 = θ 1 + Real.pi := hθ_high 1
  have hθ5 : θ 5 = θ 2 + Real.pi := hθ_high 2
  have hdet_pos : ∀ j : Fin 6, 0 < det2 e₁ e₂ (u j) (u (nextIdx j)) := by
    intro j
    rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem j).2) (hu_ne0 j)
      (hW_span _ (hu_mem (nextIdx j)).2) (hu_ne0 (nextIdx j)), ← hθ_eq, ← hθ_eq]
    have hlt01 : 0 < θ 1 := by rw [← hθ0]; exact hθ_strict (by decide)
    have hlt12 : θ 1 < θ 2 := hθ_strict (by decide)
    have hlt23 : θ 2 < Real.pi := by rw [← hθ3]; exact hθ_strict (by decide)
    have hsin : 0 < Real.sin (θ (nextIdx j) - θ j) := by
      fin_cases j
      · change 0 < Real.sin (θ 1 - θ 0); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ0]) (by linarith [hθ0])
      · change 0 < Real.sin (θ 2 - θ 1); exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      · change 0 < Real.sin (θ 3 - θ 2); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ3]) (by linarith [hθ3])
      · change 0 < Real.sin (θ 4 - θ 3); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ3, hθ4]) (by linarith [hθ3, hθ4])
      · change 0 < Real.sin (θ 5 - θ 4); exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ4, hθ5]) (by linarith [hθ4, hθ5])
      · change 0 < Real.sin (θ 0 - θ 5); rw [← Real.sin_add_two_pi]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ0, hθ5]) (by linarith [hθ0, hθ5])
    exact mul_pos (mul_pos (norm_pos_iff.mpr (hu_ne0 j)) (norm_pos_iff.mpr (hu_ne0 (nextIdx j)))) hsin
  have hrefl_next : ∀ (j : Fin 6) (x : EuclideanSpace ℝ (Fin (k + 2))),
      x ∈ relintRidge S (u j) (u (nextIdx j)) →
      v (u (nextIdx j)) - x ∈ relintRidge S (u (nextIdx j)) (u (nextIdx (nextIdx j))) := by
    intro j x hx
    have hj_ne : u j ≠ u (nextIdx j) := fun h => by
      have := hu_inj h; fin_cases j <;> simp [nextIdx] at this
    obtain ⟨w₃, hw₃H, hw₃sp, _, hx', a, b, ha_neg, hw₃_eq⟩ :=
      ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm (hu_mem j).1 (hu_mem (nextIdx j)).1 hj_ne hx
    have hw₃W : w₃ ∈ W := (Submodule.span_le.mpr fun z hz => by
      rcases hz with rfl | rfl; exact (hu_mem j).2; exact (hu_mem (nextIdx j)).2) hw₃sp
    obtain ⟨j₃, hj₃⟩ := (hu_surj w₃).mp ⟨hw₃H, hw₃W⟩
    have hdet13 : 0 < det2 e₁ e₂ (u (nextIdx j)) (u j₃) := by
      rw [hj₃, hw₃_eq]
      have hlin : det2 e₁ e₂ (u (nextIdx j)) (a • u j + b • u (nextIdx j)) =
          (-a) * det2 e₁ e₂ (u j) (u (nextIdx j)) := by
        dsimp only [det2]; rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_smul_right]; ring
      rw [hlin]; exact mul_pos (by linarith) (hdet_pos j)
    have hj₃_eq : j₃ = nextIdx (nextIdx j) := by
      by_contra hne3
      have hnot_opp : j₃ ≠ oppIdx (nextIdx j) := fun heq => by
        rw [heq, hu_neg] at hdet13; dsimp only [det2] at hdet13; rw [inner_neg_right, inner_neg_right] at hdet13; linarith
      have hnot_self : j₃ ≠ nextIdx j := fun heq => by rw [heq] at hdet13; dsimp only [det2] at hdet13; linarith
      have hnot_j : j₃ ≠ j := fun heq => by rw [heq] at hdet13; have := hdet_pos j; dsimp only [det2] at hdet13 this; linarith
      have hnot_prev : j₃ ≠ oppIdx (nextIdx (nextIdx j)) := fun heq => by
        rw [heq, hu_neg] at hdet13; have := hdet_pos (nextIdx j)
        dsimp only [det2] at hdet13 this; rw [inner_neg_right, inner_neg_right] at hdet13; linarith
      have h3step : j₃ = nextIdx (nextIdx (nextIdx j)) := by
        fin_cases j <;> fin_cases j₃ <;> simp [nextIdx, oppIdx] at hne3 hnot_opp hnot_self hnot_j hnot_prev ⊢
      exact no_belt_normal_between (Nat.succ_pos _) h0
        (fun z hz => hW_span z (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hu_mem (nextIdx j)).2
          · exact (hu_mem j₃).2
          · exact (hu_mem (nextIdx (nextIdx j))).2))
        (hu_mem (nextIdx j)).1 (hu_mem j₃).1 (hu_mem (nextIdx (nextIdx j))).1
        (by rwa [← hj₃] at hx') hdet13 (hdet_pos (nextIdx j)) (by rw [h3step]; exact hdet_pos (nextIdx (nextIdx j)))
    rw [← hj₃_eq, hj₃]; exact hx'
  have hneg_ridge : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))},
      y ∈ relintRidge S a b → -y ∈ relintRidge S (-a) (-b) := by
    intro a b y hy
    refine ⟨hP_symm y hy.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.1,
      by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.2.1, fun u' hu' h1' h2' => ?_⟩
    have h := hy.2.2.2 (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
      (fun h' => h1' (by rw [← neg_neg u', h'])) (fun h' => h2' (by rw [← neg_neg u', h']))
    simpa [inner_neg_left, inner_neg_right] using h
  have hshift_rel : ∀ x ∈ relintRidge S u₁ u₂,
      x - v u₁ ∈ relintRidge S u₃ (-u₁) ∧ x - v u₂ ∈ relintRidge S (-u₂) (-u₃) := by
    intro x hx
    constructor
    · have hx_sw : x ∈ relintRidge S u₂ u₁ :=
        ⟨hx.1, hx.2.2.1, hx.2.1, fun u' hu' h1' h2' => hx.2.2.2 u' hu' h2' h1'⟩
      obtain ⟨w₃, hw₃H, hw₃sp, _, hx', a, b, ha_neg, hw₃_eq⟩ :=
        ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm hu₂ hu₁ hne.symm hx_sw
      have hw₃W : w₃ ∈ W := (Submodule.span_le.mpr fun z hz => by
        rcases hz with rfl | rfl
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · exact Submodule.subset_span (Set.mem_insert _ _)) hw₃sp
      obtain ⟨j₃, hj₃⟩ := (hu_surj w₃).mp ⟨hw₃H, hw₃W⟩
      have hdet30 : 0 < det2 e₁ e₂ (u j₃) (u 0) := by
        rw [hj₃, hw₃_eq, hu0]
        have hlin : det2 e₁ e₂ (a • u₂ + b • u₁) u₁ = (-a) * det2 e₁ e₂ u₁ u₂ := by
          dsimp only [det2]; rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_smul_right, inner_smul_right]; ring
        rw [hlin, ← hu0, ← hu1]; exact mul_pos (by linarith) (hdet_pos 0)
      have hj₃_eq : j₃ = 5 := by
        by_contra hne5
        have hnot0 : j₃ ≠ 0 := fun h => by rw [h] at hdet30; dsimp only [det2] at hdet30; linarith
        have hnot3 : j₃ ≠ 3 := fun h => by
          rw [h, hneg0, hu0] at hdet30; dsimp only [det2] at hdet30; rw [inner_neg_right, inner_neg_right] at hdet30; linarith
        have hnot1 : j₃ ≠ 1 := fun h => by
          rw [h] at hdet30; have h01 : 0 < det2 e₁ e₂ (u 0) (u 1) := hdet_pos 0
          dsimp only [det2] at hdet30 h01; linarith
        have hnot2 : j₃ ≠ 2 := fun h => by
          rw [h] at hdet30
          have h12 : 0 < det2 e₁ e₂ (u 0) (u 2) := by
            rw [det2_eq_norm_mul_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem 0).2) (hu_ne0 0)
              (hW_span _ (hu_mem 2).2) (hu_ne0 2), ← hθ_eq, ← hθ_eq, hθ0, sub_zero]
            exact mul_pos (mul_pos (norm_pos_iff.mpr (hu_ne0 0)) (norm_pos_iff.mpr (hu_ne0 2)))
              (Real.sin_pos_of_pos_of_lt_pi (by rw [← hθ0]; exact hθ_strict (by decide)) (by rw [← hθ3]; exact hθ_strict (by decide)))
          dsimp only [det2] at hdet30 h12; linarith
        have hj₃_4 : j₃ = 4 := by fin_cases j₃ <;> simp at hne5 hnot0 hnot1 hnot2 hnot3 ⊢
        have hx'_sw : v u₁ - x ∈ relintRidge S (u 4) (u 0) := by
          rw [hj₃_4] at hj₃; rw [hj₃, hu0]
          exact ⟨hx'.1, hx'.2.2.1, hx'.2.1, fun u' hu' h1' h2' => hx'.2.2.2 u' hu' h2' h1'⟩
        rw [hj₃_4] at hdet30
        exact no_belt_normal_between (Nat.succ_pos _) h0
          (fun z hz => hW_span z (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl; exact (hu_mem 4).2; exact (hu_mem 0).2; exact (hu_mem 5).2))
          (hu_mem 4).1 (hu_mem 0).1 (hu_mem 5).1 hx'_sw hdet30 (hdet_pos 4) (hdet_pos 5)
      rw [hj₃_eq, hneg2] at hj₃
      have hneg_x' := hneg_ridge (show v u₁ - x ∈ relintRidge S u₁ (-u₃) by rw [hj₃]; exact hx')
      rw [show -(v u₁ - x) = x - v u₁ by abel, neg_neg] at hneg_x'
      exact ⟨hneg_x'.1, hneg_x'.2.2.1, hneg_x'.2.1, fun u' hu' h1' h2' => hneg_x'.2.2.2 u' hu' h2' h1'⟩
    · have h1 := hrefl_next 0 x (by change x ∈ relintRidge S (u 0) (u 1); rwa [hu0, hu1])
      have h1' : v u₂ - x ∈ relintRidge S u₂ u₃ := by
        change v (u 1) - x ∈ relintRidge S (u 1) (u 2) at h1; rwa [hu1] at h1
      have h2 := hneg_ridge h1'
      rwa [show -(v u₂ - x) = x - v u₂ by abel] at h2
  have h6rel : v u₁ - v u₂ + v u₃ = 0 := by
    have hy0_rel : v u₁ - x₀ ∈ relintRidge S (-u₃) u₁ := by
      have h1 := hneg_ridge (hshift_rel x₀ hx₀).1
      rwa [show -(x₀ - v u₁) = v u₁ - x₀ by abel, neg_neg] at h1
    set y₀ := v u₁ - x₀
    have hx1_rel : v u₂ - x₀ ∈ relintRidge S u₂ u₃ := by
      have h1 := hrefl_next 0 x₀ (by change x₀ ∈ relintRidge S (u 0) (u 1); rwa [hu0, hu1])
      change v (u 1) - x₀ ∈ relintRidge S (u 1) (u 2) at h1; rwa [hu1] at h1
    have hx2_rel : v u₃ - (v u₂ - x₀) ∈ relintRidge S u₃ (-u₁) := by
      have h1 := hrefl_next 1 (v u₂ - x₀) (by change v u₂ - x₀ ∈ relintRidge S (u 1) (u 2); rwa [hu1])
      change v (u 2) - (v u₂ - x₀) ∈ relintRidge S (u 2) (u 3) at h1; rwa [hneg0] at h1
    have hspan_n3_1 : W ≤ Submodule.span ℝ ({-u₃, u₁} : Set _) := by
      have hdet : det2 e₁ e₂ (-u₃) u₁ ≠ 0 := by
        have := hdet_pos 5; rw [hneg2, show nextIdx 5 = 0 by decide, hu0] at this; exact this.ne'
      intro z hzW; rw [Submodule.mem_span_pair]
      set D := det2 e₁ e₂ (-u₃) u₁
      refine ⟨det2 e₁ e₂ z u₁ / D, det2 e₁ e₂ (-u₃) z / D, ?_⟩
      have h1 : det2 e₁ e₂ z u₁ / D * ⟪e₁, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₁, u₁⟫ = ⟪e₁, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; dsimp only [D, det2]; ring
      have h2 : det2 e₁ e₂ z u₁ / D * ⟪e₂, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₂, u₁⟫ = ⟪e₂, z⟫ := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; dsimp only [D, det2]; ring
      calc (det2 e₁ e₂ z u₁ / D) • (-u₃) + (det2 e₁ e₂ (-u₃) z / D) • u₁
          = (det2 e₁ e₂ z u₁ / D) • (⟪e₁, -u₃⟫ • e₁ + ⟪e₂, -u₃⟫ • e₂) +
            (det2 e₁ e₂ (-u₃) z / D) • (⟪e₁, u₁⟫ • e₁ + ⟪e₂, u₁⟫ • e₂) := by
              rw [← hW_span (-u₃) (Submodule.neg_mem W (hu_mem 2).2), ← hW_span u₁ (by rw [← hu0]; exact (hu_mem 0).2)]
        _ = (det2 e₁ e₂ z u₁ / D * ⟪e₁, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₁, u₁⟫) • e₁ +
            (det2 e₁ e₂ z u₁ / D * ⟪e₂, -u₃⟫ + det2 e₁ e₂ (-u₃) z / D * ⟪e₂, u₁⟫) • e₂ := by module
        _ = z := by rw [h1, h2, ← hW_span z hzW]
    let G₀ : Set (EuclideanSpace ℝ (Fin (k + 2))) := facet P (-u₃) ∩ facet P u₁
    set Δv := v u₁ - v u₂ + v u₃
    have hG₀_step : ∀ y ∈ G₀, y - Δv ∈ G₀ := by
      intro y hy
      have horth : ∀ w ∈ W, ⟪w, y - y₀⟫ = 0 := fun w hw => by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan_n3_1 hw)
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_right, hy.1.2, hy0_rel.2.1, inner_sub_right, hy.2.2, hy0_rel.2.2.1]; ring
      have hy1_F1 := hv_symm u₁ hu₁ y hy.2
      have hy1_u2 : ⟪u₂, v u₁ - y⟫ = 1 := by
        rw [show v u₁ - y = x₀ - (y - y₀) by dsimp only [y₀]; abel, inner_sub_right, hx₀.2.2.1,
          horth u₂ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)), sub_zero]
      have hy2_F2 := hv_symm u₂ hu₂ _ ⟨hy1_F1.1, hy1_u2⟩
      have hy2_u3 : ⟪u₃, v u₂ - (v u₁ - y)⟫ = 1 := by
        rw [show v u₂ - (v u₁ - y) = (v u₂ - x₀) + (y - y₀) by dsimp only [y₀]; abel, inner_add_right,
          hx1_rel.2.2.1, horth u₃ (hu_mem 2).2, add_zero]
      have hy3_F3 := hv_symm u₃ (hu_mem 2).1 _ ⟨hy2_F2.1, hy2_u3⟩
      have hy3_nu1 : ⟪-u₁, v u₃ - (v u₂ - (v u₁ - y))⟫ = 1 := by
        rw [show v u₃ - (v u₂ - (v u₁ - y)) = (v u₃ - (v u₂ - x₀)) - (y - y₀) by dsimp only [y₀]; abel,
          inner_sub_right, hx2_rel.2.2.1, horth (-u₁) (Submodule.neg_mem W (by rw [← hu0]; exact (hu_mem 0).2)), sub_zero]
      have hneg3 : y - Δv = -(v u₃ - (v u₂ - (v u₁ - y))) := by dsimp only [Δv]; abel
      rw [hneg3]
      exact ⟨⟨hP_symm _ hy3_F3.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy3_F3.2⟩,
        ⟨hP_symm _ hy3_F3.1, by rw [inner_neg_right, ← inner_neg_left]; exact hy3_nu1⟩⟩
    have hiter : ∀ n : ℕ, y₀ - (n : ℝ) • Δv ∈ G₀ := fun n => by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, zero_smul, sub_zero]
        exact ⟨⟨hy0_rel.1, hy0_rel.2.1⟩, ⟨hy0_rel.1, hy0_rel.2.2.1⟩⟩
      | succ n ih =>
        have h := hG₀_step _ ih
        rwa [show y₀ - (n : ℝ) • Δv - Δv = y₀ - ((n + 1 : ℕ) : ℝ) • Δv by push_cast; rw [add_smul, one_smul]; abel] at h
    obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall 0
    by_contra hne0
    have hpos : 0 < ‖Δv‖ := norm_pos_iff.mpr hne0
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * R + 1) / ‖Δv‖)
    have h1 : ‖y₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy0_rel.1
    have h2 : ‖y₀ - (n : ℝ) • Δv‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hiter n).1.1
    have h3 : (n : ℝ) * ‖Δv‖ ≤ 2 * R := by
      have hnorm : ‖(n : ℝ) • Δv‖ = (n : ℝ) * ‖Δv‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [← hnorm, show (n : ℝ) • Δv = y₀ - (y₀ - (n : ℝ) • Δv) by abel]
      linarith [norm_sub_le y₀ (y₀ - (n : ℝ) • Δv)]
    rw [div_lt_iff₀ hpos] at hn; linarith
  exact ⟨(hu_mem 2).1, (hu_mem 2).2, hne31, hne32, hne3n1, hne3n2, hB_eq, h6rel, hshift_rel⟩

/-- For a 4-belt (`m = 2`) around `relintRidge S u₁ u₂`, computes the three shifted ridges
`x - v u₁`, `x - v u₂`, `x - (v u₁ + v u₂)`. -/
lemma four_belt_shifts {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hB4 : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔
      w ∈ ({u₁, u₂, -u₁, -u₂} : Finset _)) :
    ∀ x ∈ relintRidge S u₁ u₂,
      x - v u₁ ∈ relintRidge S u₂ (-u₁) ∧
      x - v u₂ ∈ relintRidge S (-u₂) u₁ ∧
      x - (v u₁ + v u₂) ∈ relintRidge S (-u₁) (-u₂) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have hP_symm : ∀ x ∈ P, -x ∈ P := fun x hx => by
    rw [mem_convexHull_iff_facetNormals h0] at hx ⊢
    intro u' hu'; simpa [inner_neg_left, inner_neg_right] using hx (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
  have hneg_ridge : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))}, y ∈ relintRidge S a b → -y ∈ relintRidge S (-a) (-b) := by
    intro a b y hy
    refine ⟨hP_symm y hy.1, by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.1,
      by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hy.2.2.1, fun u' hu' h1' h2' => ?_⟩
    have h := hy.2.2.2 (-u') ((neg_mem_facetNormals_of_symm hS_symm).mpr hu')
      (fun h' => h1' (by rw [← neg_neg u', h'])) (fun h' => h2' (by rw [← neg_neg u', h']))
    simpa [inner_neg_left, inner_neg_right] using h
  intro x hx
  have hu1W : u₁ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hu2W : u₂ ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hne1n2 : u₁ ≠ -u₂ := facetNormal_ne_neg_of_active (mem_activeNormals.mpr ⟨hu₁, hx.2.1⟩) (mem_activeNormals.mpr ⟨hu₂, hx.2.2.1⟩)
  have hrefl_4 : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))},
      a ∈ facetNormals S → b ∈ facetNormals S → a ∈ W → b ∈ W → a ≠ b → a ≠ -b →
      (∀ z, z ∈ facetNormals S ∧ z ∈ W → z = a ∨ z = b ∨ z = -a ∨ z = -b) →
      y ∈ relintRidge S a b → v b - y ∈ relintRidge S b (-a) := by
    intro a b y haH hbH haW hbW hab hanb hmem4 hy
    obtain ⟨w₃, hw₃H, hw₃sp, hw₃ne, hy', c₁, c₂, hc₁_neg, hw₃_eq⟩ :=
      ridge_reflect_step h0 hc_rel hv_eq hv_symm hrelint_shift hS_symm haH hbH hab hy
    have hw₃W : w₃ ∈ W := (Submodule.span_le.mpr fun z hz => by rcases hz with rfl | rfl; exact haW; exact hbW) hw₃sp
    have hw₃_eq_na : w₃ = -a := by
      rcases hmem4 w₃ ⟨hw₃H, hw₃W⟩ with rfl | rfl | rfl | rfl
      · exfalso
        have h1 : (1 - c₁) • w₃ = c₂ • b := by
          calc (1 - c₁) • w₃ = w₃ - c₁ • w₃ := by rw [sub_smul, one_smul]
            _ = (c₁ • w₃ + c₂ • b) - c₁ • w₃ := by nth_rw 1 [hw₃_eq]
            _ = c₂ • b := by abel
        have hne1 : 1 - c₁ ≠ 0 := by linarith
        have hb_par : w₃ = (c₂ / (1 - c₁)) • b := by
          rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hne1, one_smul]
        have h2 := hy.2.1; rw [hb_par, real_inner_smul_left, hy.2.2.1, mul_one] at h2
        rw [h2, one_smul] at hb_par; exact hab hb_par
      · exact (hw₃ne rfl).elim
      · rfl
      · exfalso; exact facetNormal_ne_neg_of_active (mem_activeNormals.mpr ⟨hbH, hy'.2.1⟩)
          (mem_activeNormals.mpr ⟨hw₃H, hy'.2.2.1⟩) (neg_neg b).symm
    rwa [hw₃_eq_na] at hy'
  have hm4_12 : ∀ z, z ∈ facetNormals S ∧ z ∈ W → z = u₁ ∨ z = u₂ ∨ z = -u₁ ∨ z = -u₂ := fun z hz => by
    simpa [Finset.mem_insert, Finset.mem_singleton] using (hB4 z).mp hz
  have hm4_21 : ∀ z, z ∈ facetNormals S ∧ z ∈ W → z = u₂ ∨ z = u₁ ∨ z = -u₂ ∨ z = -u₁ := fun z hz => by
    rcases hm4_12 z hz with h | h | h | h <;> tauto
  have hm4_n12 : ∀ z, z ∈ facetNormals S ∧ z ∈ W → z = -u₁ ∨ z = u₂ ∨ z = - -u₁ ∨ z = -u₂ := fun z hz => by
    rw [neg_neg]; rcases hm4_12 z hz with h | h | h | h <;> tauto
  have hx_sw : x ∈ relintRidge S u₂ u₁ := ⟨hx.1, hx.2.2.1, hx.2.1, fun u' hu' h1' h2' => hx.2.2.2 u' hu' h2' h1'⟩
  have h1 : x - v u₁ ∈ relintRidge S u₂ (-u₁) := by
    have hr := hneg_ridge (hrefl_4 hu₂ hu₁ hu2W hu1W hne.symm (fun h => hne1n2 (by rw [h, neg_neg])) hm4_21 hx_sw)
    rw [show -(v u₁ - x) = x - v u₁ by abel, neg_neg] at hr
    exact ⟨hr.1, hr.2.2.1, hr.2.1, fun u' hu' h1' h2' => hr.2.2.2 u' hu' h2' h1'⟩
  have h2 : x - v u₂ ∈ relintRidge S (-u₂) u₁ := by
    have hr := hneg_ridge (hrefl_4 hu₁ hu₂ hu1W hu2W hne hne1n2 hm4_12 hx)
    rwa [show -(v u₂ - x) = x - v u₂ by abel, neg_neg] at hr
  have h3 : x - (v u₁ + v u₂) ∈ relintRidge S (-u₁) (-u₂) := by
    have h1_sw : x - v u₁ ∈ relintRidge S (-u₁) u₂ :=
      ⟨h1.1, h1.2.2.1, h1.2.1, fun u' hu' h1' h2' => h1.2.2.2 u' hu' h2' h1'⟩
    have hr := hneg_ridge (hrefl_4 ((neg_mem_facetNormals_of_symm hS_symm).mpr hu₁) hu₂
      (Submodule.neg_mem W hu1W) hu2W (fun h => hne1n2 (by rw [← h, neg_neg])) (fun h => hne (neg_injective h)) hm4_n12 h1_sw)
    rw [show -(v u₂ - (x - v u₁)) = x - (v u₁ + v u₂) by abel, neg_neg] at hr
    exact ⟨hr.1, hr.2.2.1, hr.2.1, fun u' hu' h1' h2' => hr.2.2.2 u' hu' h2' h1'⟩
  exact ⟨h1, h2, h3⟩

/-- Local neighborhood radius around a point `x ∈ P` in a lattice tiling `P + lattice b`. -/
lemma exists_local_tile_radius {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))))
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hxP : x ∈ convexHull ℝ (S : Set _)) :
    ∃ (V_x : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ),
      0 < ε ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ V_x ∧
      (∀ w ∈ V_x, w ∈ lattice b ∧ x - w ∈ convexHull ℝ (S : Set _)) ∧
      (∀ w ∈ lattice b, ∀ y ∈ Metric.ball x (2 * ε), y - w ∈ convexHull ℝ (S : Set _) → w ∈ V_x) ∧
      (∀ w ∈ V_x, ∀ u' ∈ facetNormals S, u' ∉ activeNormals S (x - w) →
        ∀ dir : EuclideanSpace ℝ (Fin d), ‖dir‖ = 1 → ⟪u', x + ε • dir - w⟫ < 1) := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set _)
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨R, hR⟩ := hP_comp.isBounded.subset_closedBall 0
  let V_all := (finite_lattice_inter_closedBall b (2 * R + 2)).toFinset
  let V_x := V_all.filter (fun w => x - w ∈ P)
  have h0_Vx : (0 : EuclideanSpace ℝ (Fin d)) ∈ V_x := by
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨Submodule.zero_mem _, ?_⟩, by rw [sub_zero]; exact hxP⟩
    rw [norm_zero]; linarith [show 0 ≤ R from by simpa [Metric.mem_closedBall] using hR (interior_subset h0)]
  have hε₁_ex : ∃ ε₁ > 0, ∀ w ∈ lattice b, ∀ y ∈ Metric.ball x ε₁, y - w ∈ P → w ∈ V_x := by
    let V_miss := V_all.filter (fun w => x - w ∉ P)
    have hdist : ∀ w : EuclideanSpace ℝ (Fin d), ∃ δ > 0, w ∈ V_miss → ∀ y ∈ Metric.ball x δ, y - w ∉ P := fun w => by
      by_cases hw : w ∈ V_miss
      · obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp
          ((hP_comp.isClosed.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds (Finset.mem_filter.mp hw).2)
        exact ⟨δ, hδ, fun _ y hy => hB hy⟩
      · exact ⟨1, one_pos, fun h => (hw h).elim⟩
    choose δ_f hδ_pos hδ_miss using hdist
    have hmin_ex : ∃ ε₁ > 0, ε₁ ≤ 1 ∧ ∀ w ∈ V_miss, ε₁ ≤ δ_f w := by
      by_cases hemp : V_miss.Nonempty
      · obtain ⟨w₀, hw₀, hw₀_min⟩ := Finset.exists_min_image V_miss δ_f hemp
        exact ⟨min 1 (δ_f w₀), lt_min one_pos (hδ_pos w₀), min_le_left _ _, fun w hw => (min_le_right _ _).trans (hw₀_min w hw)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ⟨1, one_pos, le_rfl, fun w hw => by rw [hemp] at hw; exact (Finset.notMem_empty _ hw).elim⟩
    obtain ⟨ε₁, hε₁, hε₁_le1, hε₁_min⟩ := hmin_ex
    refine ⟨ε₁, hε₁, fun w hwL y hy hywP => ?_⟩
    have hw_norm : ‖w‖ ≤ 2 * R + 2 := by
      have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxP
      have h2 : ‖y - w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hywP
      have h3 : ‖y - x‖ < 1 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hy) hε₁_le1
      rw [show w = x + (y - x) - (y - w) by abel]
      linarith [norm_sub_le (x + (y - x)) (y - w), norm_add_le x (y - x)]
    have hw_all : w ∈ V_all := (Set.Finite.mem_toFinset _).mpr ⟨hwL, hw_norm⟩
    by_contra hnotVx
    have hw_miss : w ∈ V_miss := Finset.mem_filter.mpr ⟨hw_all, fun h => hnotVx (Finset.mem_filter.mpr ⟨hw_all, h⟩)⟩
    exact hδ_miss w hw_miss y (Metric.ball_subset_ball (hε₁_min w hw_miss) hy) hywP
  obtain ⟨ε₁, hε₁, hε₁_cov⟩ := hε₁_ex
  let P_inact := (V_x ×ˢ facetNormals S).filter (fun p => p.2 ∉ activeNormals S (x - p.1))
  set M : ℝ := (∑ u' ∈ facetNormals S, ‖u'‖) + 1
  have hM : 0 < M := by have : 0 ≤ ∑ u' ∈ facetNormals S, ‖u'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _; linarith
  have hgap_ex : ∃ δ > 0, ∀ p ∈ P_inact, ⟪p.2, x - p.1⟫ ≤ 1 - δ := by
    by_cases hemp : P_inact.Nonempty
    · obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.exists_min_image P_inact (fun p => 1 - ⟪p.2, x - p.1⟫) hemp
      have hlt : ⟪p₀.2, x - p₀.1⟫ < 1 := lt_of_le_of_ne
        ((mem_convexHull_iff_facetNormals h0 _).mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1).1).2 p₀.2
          (Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1).2)
        fun heq => (Finset.mem_filter.mp hp₀).2 (mem_activeNormals.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1).2, heq⟩)
      exact ⟨1 - ⟪p₀.2, x - p₀.1⟫, by linarith, fun p hp => by linarith [hp₀_min p hp]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1, one_pos, fun p hp => by rw [hemp] at hp; exact (Finset.notMem_empty _ hp).elim⟩
  obtain ⟨δ_g, hδ_g, hgap⟩ := hgap_ex
  set ε : ℝ := min (ε₁ / 2) (δ_g / (2 * M))
  have hε0 : 0 < ε := lt_min (half_pos hε₁) (div_pos hδ_g (by positivity))
  refine ⟨V_x, ε, hε0, h0_Vx,
    fun w hw => ⟨((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩,
    fun w hwL y hy hywP => hε₁_cov w hwL y (Metric.ball_subset_ball (by linarith [min_le_left (ε₁ / 2) (δ_g / (2 * M))]) hy) hywP,
    fun w hw u' hu' hnot dir hdir => ?_⟩
  have hle := hgap (w, u') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hu'⟩, hnot⟩)
  have hu'M : ‖u'‖ ≤ M := by
    have := Finset.single_le_sum (f := fun a => ‖a‖) (fun _ _ => norm_nonneg _) hu'; linarith
  rw [show x + ε • dir - w = (x - w) + ε • dir by abel, inner_add_right, inner_smul_right]
  have hcs : ⟪u', dir⟫ ≤ M := (by simpa [hdir] using real_inner_le_norm u' dir : ⟪u', dir⟫ ≤ ‖u'‖).trans hu'M
  have hprod : ε * ⟪u', dir⟫ ≤ δ_g / 2 := by
    calc ε * ⟪u', dir⟫ ≤ ε * M := mul_le_mul_of_nonneg_left hcs hε0.le
      _ ≤ (δ_g / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = δ_g / 2 := by field_simp [hM.ne']
  linarith

/-- Rules out belts of length `2m ≥ 8` (`m ≥ 4`) by projecting the local lattice tiling at a
generic ridge point onto the unit circle of the 2D belt plane. -/
lemma belt_m_le_three_of_tiling {k m : ℕ} (hm4 : 4 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))))
    {u₁ u₂ x₀ e₁ e₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hx₀ : x₀ ∈ relintRidge S u₁ u₂)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁W : e₁ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (he₂W : e₂ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (hW_span : ∀ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _), w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂)
    (u : Fin (2 * m) → EuclideanSpace ℝ (Fin (k + 2))) (θ Δ : Fin (2 * m) → ℝ)
    (hu_surj : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔ ∃ j, u j = w)
    (hu0 : u ⟨0, by omega⟩ = u₁) (hu1 : u ⟨1, by omega⟩ = u₂)
    (hu_neg : ∀ j : Fin (2 * m), u ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = -u j)
    (hθ_eq : ∀ j, θ j = planeAng e₁ e₂ (u j)) (hθ_strict : StrictMono θ) (hθ0 : θ ⟨0, by omega⟩ = 0)
    (hθ_high : ∀ j : Fin m, θ ⟨j.1 + m, by omega⟩ = θ ⟨j.1, by omega⟩ + Real.pi)
    (hΔ_pos : ∀ j, 0 < Δ j) (hΔ_lt : ∀ j, Δ j < Real.pi)
    (hΔ_opp : ∀ j : Fin (2 * m), Δ ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = Δ j)
    (hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi)
    (hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ + 2 * Real.pi = θ j + Δ j)) :
    False := by
  classical
  set P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (S : Set _)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 2))) := Submodule.span ℝ ({u₁, u₂} : Set _)
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hu_mem : ∀ j, u j ∈ facetNormals S ∧ u j ∈ W := fun j => (hu_surj (u j)).mpr ⟨j, rfl⟩
  have hu_ne0 : ∀ j, u j ≠ 0 := fun j => facetNormal_ne_zero (Nat.succ_pos _) (hu_mem j).1
  have hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi) := fun j => by rw [hθ_eq]; exact planeAng_mem_Ico e₁ e₂ _
  obtain ⟨x, hx_rel, hx_gen⟩ := exists_generic_ridge_point h0 b he₁ he₂ he₁₂ he₁W he₂W hW_span hx₀
  obtain ⟨V_x, ε, hε0, h0_Vx, hVx_mem, hε_cov, hε_inact⟩ := exists_local_tile_radius h0 b hx_rel.1
  let φ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun t => Real.cos t • e₁ + Real.sin t • e₂
  have hφ_norm : ∀ t, ‖φ t‖ = 1 := fun t => by
    have hsq : ‖φ t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
      have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
      have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
      dsimp only [φ]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        he11, he22, he₁₂, he21]; nlinarith [Real.cos_sq_add_sin_sq t]
    nlinarith [norm_nonneg (φ t)]
  have hφ_inn : ∀ (j : Fin (2 * m)) (t : ℝ), ⟪u j, φ t⟫ = ‖u j‖ * Real.cos (t - θ j) := fun j t => by
    obtain ⟨hc, hs⟩ := planeAng_cos_sin he₁ he₂ he₁₂ (hW_span _ (hu_mem j).2) (hu_ne0 j)
    rw [← hθ_eq j] at hc hs
    have he11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have he22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    have he21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he₁₂]
    conv_lhs => rw [hW_span (u j) (hu_mem j).2]
    dsimp only [φ]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      he11, he22, he₁₂, he21]
    rw [Real.cos_sub, hc, hs]; field_simp [(norm_ne_zero_iff.mpr (hu_ne0 j))]; ring
  let openArc : EuclideanSpace ℝ (Fin (k + 2)) → Set ℝ := fun w => {t ∈ Ico 0 (2 * Real.pi) | x + ε • φ t - w ∈ interior P}
  have hopenArc_E : ∀ w ∈ V_x, ∀ j : Fin (2 * m), activeNormals S (x - w) = {u j} →
      openArc w = arcOpen (θ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) := fun w hw j hact => by
    have h1 : ⟪u j, x - w⟫ = 1 := (mem_activeNormals.mp (by rw [hact]; exact Finset.mem_singleton_self _)).2
    ext t; constructor
    · rintro ⟨ht, hint⟩
      have hlt := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mp hint (u j) (hu_mem j).1
      rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn] at hlt
      exact (cos_lt_zero_iff_arcOpen ht).mp (by nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j))])
    · intro harc; refine ⟨harc.1, (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' => ?_⟩
      by_cases hm : u' ∈ activeNormals S (x - w)
      · rw [hact, Finset.mem_singleton] at hm; subst hm
        rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn]
        nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j)), (cos_lt_zero_iff_arcOpen harc.1).mpr harc]
      · exact hε_inact w hw u' hu' hm (φ t) (hφ_norm t)
  have hopenArc_C : ∀ w ∈ V_x, ∀ j : Fin (2 * m), activeNormals S (x - w) = {u j, u (nextIdx j)} →
      openArc w = arcOpen (θ j + Δ j + Real.pi / 2) (θ j + 3 * Real.pi / 2) := fun w hw j hact => by
    have h1 : ⟪u j, x - w⟫ = 1 := (mem_activeNormals.mp (by rw [hact]; exact Finset.mem_insert_self _ _)).2
    have h2 : ⟪u (nextIdx j), x - w⟫ = 1 :=
      (mem_activeNormals.mp (by rw [hact]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
    have hnext_arc : arcOpen (θ (nextIdx j) + Real.pi / 2) (θ (nextIdx j) + 3 * Real.pi / 2) =
        arcOpen (θ j + Δ j + Real.pi / 2) (θ j + Δ j + 3 * Real.pi / 2) := by
      by_cases hlast : j.1 + 1 < 2 * m
      · rw [(hθ_next j).1 hlast]
      · have hmod := (hθ_next j).2 hlast
        ext t; refine and_congr_right fun _ => ⟨fun ⟨n, a, b⟩ => ⟨n + 1, by push_cast; linarith, by push_cast; linarith⟩,
          fun ⟨n, a, b⟩ => ⟨n - 1, by push_cast; linarith, by push_cast; linarith⟩⟩
    ext t; constructor
    · rintro ⟨ht, hint⟩
      have hlt1 := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mp hint (u j) (hu_mem j).1
      have hlt2 := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mp hint (u (nextIdx j)) (hu_mem (nextIdx j)).1
      rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn] at hlt1
      rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h2, hφ_inn] at hlt2
      have ha1 := (cos_lt_zero_iff_arcOpen ht).mp (show Real.cos (t - θ j) < 0 by nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j))])
      have ha2 := (cos_lt_zero_iff_arcOpen ht).mp (show Real.cos (t - θ (nextIdx j)) < 0 by nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 (nextIdx j)))])
      rw [hnext_arc] at ha2; exact (arcOpen_inter_consec (hΔ_pos j) (hΔ_lt j)).mp ⟨ha1, ha2⟩
    · intro harc; obtain ⟨ha1, ha2⟩ := (arcOpen_inter_consec (hΔ_pos j) (hΔ_lt j)).mpr harc
      rw [← hnext_arc] at ha2
      refine ⟨harc.1, (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' => ?_⟩
      by_cases hm : u' ∈ activeNormals S (x - w)
      · rw [hact, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h1, hφ_inn]
          nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 j)), (cos_lt_zero_iff_arcOpen harc.1).mpr ha1]
        · rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right, h2, hφ_inn]
          nlinarith [mul_pos hε0 (norm_pos_iff.mpr (hu_ne0 (nextIdx j))), (cos_lt_zero_iff_arcOpen harc.1).mpr ha2]
      · exact hε_inact w hw u' hu' hm (φ t) (hφ_norm t)
  have h0_act : activeNormals S (x - 0) = {u ⟨0, by omega⟩, u (nextIdx ⟨0, by omega⟩)} := by
    have h1' : nextIdx ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega))
    rw [h1', hu0, hu1]; ext u'; simp only [mem_activeNormals, sub_zero, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hH, heq⟩ => by by_contra h'; push Not at h'; linarith [hx_rel.2.2.2 u' hH h'.1 h'.2],
      fun h => by rcases h with rfl | rfl; exact ⟨hu₁, hx_rel.2.1⟩; exact ⟨hu₂, hx_rel.2.2.1⟩⟩
  exact belt_circle_packing_le_three hm4 V_x 0 h0_Vx θ Δ hθ_mem hθ_strict hθ0 hθ_high
    hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next openArc (fun _ _ _ ht => ht.1)
    (fun w₁ hw₁ w₂ hw₂ hne' => Set.disjoint_left.mpr fun t ht1 ht2 =>
      Set.disjoint_left.mp (hdisj w₁ (hVx_mem w₁ hw₁).1 w₂ (hVx_mem w₂ hw₂).1 hne')
        ⟨x + ε • φ t - w₁, ht1.2, add_sub_cancel w₁ _⟩ ⟨x + ε • φ t - w₂, ht2.2, add_sub_cancel w₂ _⟩)
    (fun t ht hncos => by
      obtain ⟨w, hwL, hmemP⟩ := hcov (x + ε • φ t)
      have hwVx : w ∈ V_x := hε_cov w hwL _ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0, hφ_norm, mul_one]
        linarith) hmemP
      refine ⟨w, hwVx, ht, (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' => ?_⟩
      by_cases hact : u' ∈ activeNormals S (x - w)
      · refine lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hmemP u' hu') fun heq => ?_
        obtain ⟨j, rfl⟩ := (hu_surj u').mp ⟨hu', hx_gen w hwL (hVx_mem w hwVx).2 u' hact⟩
        rw [show x + ε • φ t - w = (x - w) + ε • φ t by abel, inner_add_right, inner_smul_right,
          (mem_activeNormals.mp hact).2, hφ_inn] at heq
        exact hncos j ((mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : ε * (‖u j‖ * Real.cos (t - θ j)) = 0)).resolve_left hε0.ne')).resolve_left
          (norm_ne_zero_iff.mpr (hu_ne0 j)))
      · exact hε_inact w hwVx u' hu' hact (φ t) (hφ_norm t))
    (fun w hw => by
      have hwL : w ∈ lattice b := (hVx_mem w hw).1
      have hxwP : x - w ∈ P := (hVx_mem w hw).2
      have hact_ne : (activeNormals S (x - w)).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hint : x - w ∈ interior P := (mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 _).mpr fun u' hu' =>
          lt_of_le_of_ne ((mem_convexHull_iff_facetNormals h0 _).mp hxwP u' hu') fun heq =>
            by have := mem_activeNormals.mpr ⟨hu', heq⟩; rw [hemp] at this; exact Finset.notMem_empty _ this
        by_cases hw0 : w = 0
        · rw [hw0, sub_zero] at hint; linarith [(mem_interior_convexHull_iff_facetNormals (Nat.succ_pos _) h0 x).mp hint u₁ hu₁, hx_rel.2.1]
        · have hcl : x ∈ closure (interior P) := by
            rw [hP_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩, hP_comp.isClosed.closure_eq]; exact hx_rel.1
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hcl _ ((Homeomorph.addLeft w).isOpenMap _ isOpen_interior)
            ⟨x - w, hint, add_sub_cancel w x⟩
          exact Set.disjoint_left.mp (hdisj 0 (Submodule.zero_mem _) w hwL (Ne.symm hw0)) ⟨y, hy2, zero_add y⟩ hy1
      rcases belt_active_singleton_or_consec (by omega) h0 he₁ he₂ he₁₂ hW_span hu_surj hu_neg hθ_eq hθ_strict hθ0 hθ_high
        hxwP hact_ne (hx_gen w hwL hxwP) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨j, hopenArc_E w hw j hj⟩
      · exact Or.inr ⟨j, hopenArc_C w hw j hj⟩)
    (hopenArc_C 0 h0_Vx ⟨0, by omega⟩ h0_act)

/-- Venkov–McMullen Belt Theorem: every belt around a ridge of a centered parallelohedron
has length `4` or `6`, and for a `6`-belt `v u₁ - v u₂ + v u₃ = 0`. -/
theorem parallelohedron_belt_four_or_six {k : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hS_symm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
    (b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))))
    (hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))
    (hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))))
    {c v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))}
    (hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u)
    (hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u)
    (hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
      v u - x ∈ facet (convexHull ℝ (S : Set _)) u)
    (hrelint_shift : ∀ u ∈ facetNormals S, ∀ x, x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u))
    {u₁ u₂ x₀ : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁ : u₁ ∈ facetNormals S) (hu₂ : u₂ ∈ facetNormals S) (hne : u₁ ≠ u₂)
    (hx₀ : x₀ ∈ relintRidge S u₁ u₂) :
    let W := Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin (k + 2))))
    ((∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, -u₁, -u₂} : Finset _)) ∧
      ∀ x ∈ relintRidge S u₁ u₂,
        x - v u₁ ∈ relintRidge S u₂ (-u₁) ∧
        x - v u₂ ∈ relintRidge S (-u₂) u₁ ∧
        x - (v u₁ + v u₂) ∈ relintRidge S (-u₁) (-u₂)) ∨
    (∃ u₃ ∈ facetNormals S, u₃ ∈ W ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧ u₃ ≠ -u₁ ∧ u₃ ≠ -u₂ ∧
      (∀ w, w ∈ facetNormals S ∧ w ∈ W ↔ w ∈ ({u₁, u₂, u₃, -u₁, -u₂, -u₃} : Finset _)) ∧
      v u₁ - v u₂ + v u₃ = 0 ∧
      (∀ x ∈ relintRidge S u₁ u₂,
        x - v u₁ ∈ relintRidge S u₃ (-u₁) ∧
        x - v u₂ ∈ relintRidge S (-u₂) (-u₃))) := by
  classical
  obtain ⟨e₁, e₂, m, hm_ge2, u, θ, he₁, he₂, he₁₂, he₁W, he₂W, hW_span, hu_inj, hu_surj,
    hu0, hu1, hu_neg, hθ_eq, hθ_strict, hθ0, hθ_high, _⟩ :=
    belt_cyclic_structure hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hne hx₀
  let nextIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  let oppIdx : Fin (2 * m) → Fin (2 * m) := fun j => ⟨(j.1 + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hθ_mem : ∀ j, θ j ∈ Ico 0 (2 * Real.pi) := fun j => by rw [hθ_eq]; exact planeAng_mem_Ico e₁ e₂ _
  let Δ : Fin (2 * m) → ℝ := fun j => if j.1 + 1 < 2 * m then θ (nextIdx j) - θ j else 2 * Real.pi - θ j
  have hθ_next : ∀ j : Fin (2 * m),
      (j.1 + 1 < 2 * m → θ (nextIdx j) = θ j + Δ j) ∧
      (¬(j.1 + 1 < 2 * m) → θ (nextIdx j) + 2 * Real.pi = θ j + Δ j) := fun j => by
    constructor <;> intro h <;> dsimp only [Δ]
    · rw [if_pos h]; ring
    · rw [if_neg h]
      have h0' : θ (nextIdx j) = θ ⟨0, by omega⟩ := congr_arg θ (Fin.ext (by
        have := j.2; dsimp only [nextIdx]; rw [show j.1 + 1 = 2 * m by omega, Nat.mod_self]))
      rw [h0', hθ0]; ring
  have hΔ_pos : ∀ j, 0 < Δ j := fun j => by
    dsimp only [Δ]; split_ifs with h
    · linarith [hθ_strict (show j < nextIdx j by change j.1 < (j.1 + 1) % (2 * m); rw [Nat.mod_eq_of_lt h]; omega)]
    · linarith [(hθ_mem j).2]
  have hΔ_opp : ∀ j : Fin (2 * m), Δ (oppIdx j) = Δ j := fun j => by
    have hj_lt := j.2
    by_cases h1 : j.1 + 1 < m
    · have ho : (oppIdx j).1 = j.1 + m := Nat.mod_eq_of_lt (by omega)
      dsimp only [Δ]; rw [if_pos (by omega), if_pos (by omega)]
      have eA : θ (nextIdx (oppIdx j)) = θ ⟨(j.1 + 1) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [ho, Nat.mod_eq_of_lt (by omega)]; omega))
      have eB : θ (oppIdx j) = θ ⟨j.1 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
      have eC : θ (nextIdx j) = θ ⟨j.1 + 1, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)))
      rw [eA, eB, eC, hθ_high ⟨j.1 + 1, by omega⟩, hθ_high ⟨j.1, by omega⟩]; ring
    · by_cases h2 : j.1 + 1 = m
      · have ho : (oppIdx j).1 = 2 * m - 1 := by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only [Δ]; rw [if_neg (by omega), if_pos (by omega)]
        have eB : θ (oppIdx j) = θ ⟨j.1 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
        have eC : θ (nextIdx j) = θ ⟨0 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
        rw [eB, eC, hθ_high ⟨j.1, by omega⟩, hθ_high ⟨0, by omega⟩, hθ0]; ring
      · by_cases h3 : j.1 + 1 < 2 * m
        · have ho : (oppIdx j).1 = j.1 - m := by
            dsimp only [oppIdx]; rw [show j.1 + m = (j.1 - m) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp only [Δ]; rw [if_pos (by omega), if_pos h3]
          have eA : θ (nextIdx (oppIdx j)) = θ ⟨j.1 - m + 1, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [ho, Nat.mod_eq_of_lt (by omega)]))
          have eB : θ (oppIdx j) = θ ⟨j.1 - m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          have eC : θ (nextIdx j) = θ ⟨(j.1 - m + 1) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only [nextIdx]; rw [Nat.mod_eq_of_lt h3]; omega))
          have eD : θ j = θ ⟨(j.1 - m) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          rw [eA, eB, eC, eD, hθ_high ⟨j.1 - m + 1, by omega⟩, hθ_high ⟨j.1 - m, by omega⟩]; ring
        · have ho : (oppIdx j).1 = m - 1 := by
            dsimp only [oppIdx]; rw [show j.1 + m = (m - 1) + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp only [Δ]; rw [if_pos (by omega), if_neg h3]
          have eA : θ (nextIdx (oppIdx j)) = θ ⟨0 + m, by omega⟩ := congr_arg θ (Fin.ext (by
            dsimp only [nextIdx]; rw [ho, Nat.mod_eq_of_lt (by omega)]; omega))
          have eB : θ (oppIdx j) = θ ⟨m - 1, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          have eD : θ j = θ ⟨(m - 1) + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
          rw [eA, eB, eD, hθ_high ⟨0, by omega⟩, hθ_high ⟨m - 1, by omega⟩, hθ0]; ring
  have hΔ_sum : ∑ i : Fin m, Δ ⟨i.1, by omega⟩ = Real.pi := by
    have htele : ∀ n (hn : n ≤ m), ∑ i : Fin n, Δ ⟨i.1, by omega⟩ = θ ⟨n, by omega⟩ := fun n hn => by
      induction n with
      | zero => simp [hθ0]
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]
        have hstep : Δ ⟨n, by omega⟩ = θ ⟨n + 1, by omega⟩ - θ ⟨n, by omega⟩ := by
          dsimp only [Δ]; rw [if_pos (by omega)]
          rw [congr_arg θ (Fin.ext (by dsimp only [nextIdx]; exact Nat.mod_eq_of_lt (by omega)) : nextIdx ⟨n, by omega⟩ = ⟨n + 1, by omega⟩)]
        rw [hstep]; ring
    have hθm : θ ⟨m, by omega⟩ = θ ⟨0 + m, by omega⟩ := congr_arg θ (Fin.ext (by dsimp only; omega))
    rw [htele m le_rfl, hθm, hθ_high ⟨0, by omega⟩, hθ0, zero_add]
  have hΔ_lt : ∀ j, Δ j < Real.pi := fun j => by
    have hlow : ∀ i : Fin m, Δ ⟨i.1, by omega⟩ < Real.pi := fun i => by
      set i' : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hne' : i' ≠ i := fun h => by
        have hv := congr_arg Fin.val h; dsimp only [i'] at hv; have := i.2
        by_cases hl : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv; omega
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, i'} : Finset (Fin m)))
        (fun r _ _ => (hΔ_pos ⟨r.1, by omega⟩).le)
      rw [Finset.sum_pair hne'.symm, hΔ_sum] at hsum; linarith [hΔ_pos ⟨i'.1, by omega⟩]
    by_cases hj : j.1 < m
    · exact hlow ⟨j.1, hj⟩
    · have hj_lt := j.2
      rw [congr_arg Δ (Fin.ext (by dsimp only [oppIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega) : j = oppIdx ⟨j.1 - m, by omega⟩),
        hΔ_opp]; exact hlow ⟨j.1 - m, by omega⟩
  have hm_2_or_3 : m = 2 ∨ m = 3 := by
    by_contra hnot; push Not at hnot
    exact belt_m_le_three_of_tiling (by omega) h0 b hcov hdisj hu₁ hu₂ hx₀ he₁ he₂ he₁₂ he₁W he₂W hW_span
      u θ Δ hu_surj hu0 hu1 hu_neg hθ_eq hθ_strict hθ0 hθ_high hΔ_pos hΔ_lt hΔ_opp hΔ_sum hθ_next
  rcases hm_2_or_3 with rfl | rfl
  · have hu0' : u 0 = u₁ := hu0
    have hu1' : u 1 = u₂ := hu1
    have hB4 : ∀ w, w ∈ facetNormals S ∧ w ∈ Submodule.span ℝ ({u₁, u₂} : Set _) ↔ w ∈ ({u₁, u₂, -u₁, -u₂} : Finset _) := by
      intro w; simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hu_surj w]
      constructor
      · rintro ⟨j, rfl⟩; fin_cases j
        · exact Or.inl hu0'
        · exact Or.inr (Or.inl hu1')
        · exact Or.inr (Or.inr (Or.inl (by have h := hu_neg 0; rw [hu0'] at h; exact h)))
        · exact Or.inr (Or.inr (Or.inr (by have h := hu_neg 1; rw [hu1'] at h; exact h)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, hu0'⟩
        · exact ⟨1, hu1'⟩
        · exact ⟨2, by have h := hu_neg 0; rw [hu0'] at h; exact h⟩
        · exact ⟨3, by have h := hu_neg 1; rw [hu1'] at h; exact h⟩
    exact Or.inl ⟨hB4, four_belt_shifts hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift hu₁ hu₂ hne hB4⟩
  · exact Or.inr ⟨u 2, six_belt_shifts_and_relation hS_symm h0 hc_rel hv_eq hv_symm hrelint_shift
      hu₁ hu₂ hne hx₀ he₁ he₂ he₁₂ hW_span u θ hu_inj hu_surj hu0 hu1 hu_neg hθ_eq hθ_strict hθ0 hθ_high⟩

/- ### Section 6: Venkov–McMullen Covering Monodromy, Lattice Extraction, and Exposed-Face Contact -/

/- #### Section 6A: Abstract Uniform Covering Space and Grid Homotopy -/

/-- A covering-like map `π : E → V` over a subset `X ⊆ V` with a uniform local lift radius `ρ > 0`. -/
structure UniformCov {E V : Type*} [PseudoMetricSpace V] (X : Set V) where
  π : E → V
  ρ : ℝ
  hρ : 0 < ρ
  mem_X : ∀ e, π e ∈ X
  lift : E → V → E
  lift_self : ∀ e, lift e (π e) = e
  π_lift : ∀ e p, p ∈ X → dist p (π e) < ρ → π (lift e p) = p
  lift_trans : ∀ e p₁ p₂, p₁ ∈ X → p₂ ∈ X → dist p₁ (π e) < ρ / 2 → dist p₂ p₁ < ρ / 2 →
    lift (lift e p₁) p₂ = lift e p₂

/-- Iterate `U.lift` along a finite sequence of points `c 0, c 1, ..., c n`. -/
def UniformCov.chainLift {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) : ∀ (n : ℕ), E → (Fin (n + 1) → V) → E
  | 0, e, _ => e
  | n + 1, e, c => U.lift (U.chainLift n e (fun i => c i.castSucc)) (c (Fin.last (n + 1)))

lemma UniformCov.π_chainLift {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) : ∀ (n : ℕ) (e : E) (c : Fin (n + 1) → V),
    U.π e = c 0 → (∀ i, c i ∈ X) → (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) →
    U.π (U.chainLift n e c) = c (Fin.last n)
  | 0, e, c, h0, _, _ => h0
  | n + 1, e, c, h0, hcX, hstep => by
    have hprev := U.π_chainLift n e (fun i => c i.castSucc) h0 (fun i => hcX i.castSucc)
      (fun i => hstep i.castSucc)
    have hlast : dist (c (Fin.last (n + 1))) (U.π (U.chainLift n e (fun i => c i.castSucc))) < U.ρ := by
      rw [hprev]; exact lt_trans (hstep (Fin.last n)) (by linarith [U.hρ])
    exact U.π_lift _ _ (hcX _) hlast

lemma UniformCov.lift_back {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) {e : E} {p : V} (hpX : p ∈ X) (hp : dist p (U.π e) < U.ρ / 2) :
    U.lift (U.lift e p) (U.π e) = e := by
  rw [U.lift_trans e p (U.π e) hpX (U.mem_X e) hp (by rw [dist_comm]; exact hp), U.lift_self]

lemma UniformCov.square_comm {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) {e : E} {p₁₀ p₀₁ p₁₁ : V}
    (h10X : p₁₀ ∈ X) (h01X : p₀₁ ∈ X) (h11X : p₁₁ ∈ X)
    (h10 : dist p₁₀ (U.π e) < U.ρ / 2) (h01 : dist p₀₁ (U.π e) < U.ρ / 2)
    (h10_11 : dist p₁₁ p₁₀ < U.ρ / 2) (h01_11 : dist p₁₁ p₀₁ < U.ρ / 2) :
    U.lift (U.lift e p₁₀) p₁₁ = U.lift (U.lift e p₀₁) p₁₁ := by
  rw [U.lift_trans e p₁₀ p₁₁ h10X h11X h10 h10_11, U.lift_trans e p₀₁ p₁₁ h01X h11X h01 h01_11]

/-- `1 × n` strip homotopy invariance. -/
lemma UniformCov.strip_homotopy {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) : ∀ (n : ℕ) (e : E) (a b : Fin (n + 1) → V),
    U.π e = a 0 → (∀ j, a j ∈ X) → (∀ j, b j ∈ X) →
    (∀ j, dist (b j) (a j) < U.ρ / 2) →
    (∀ j : Fin n, dist (a j.succ) (a j.castSucc) < U.ρ / 2) →
    (∀ j : Fin n, dist (b j.succ) (b j.castSucc) < U.ρ / 2) →
    U.chainLift n (U.lift e (b 0)) b = U.lift (U.chainLift n e a) (b (Fin.last n))
  | 0, e, _, _, _, _, _, _, _, _ => rfl
  | n + 1, e, a, b, h0, haX, hbX, hab, ha, hb => by
    let e_n := U.chainLift n e (fun j => a j.castSucc)
    have hπn : U.π e_n = a (Fin.last n).castSucc :=
      U.π_chainLift n e (fun j => a j.castSucc) h0 (fun j => haX j.castSucc) (fun j => ha j.castSucc)
    have ih := U.strip_homotopy n e (fun j => a j.castSucc) (fun j => b j.castSucc) h0
      (fun j => haX j.castSucc) (fun j => hbX j.castSucc) (fun j => hab j.castSucc)
      (fun j => ha j.castSucc) (fun j => hb j.castSucc)
    rw [Fin.castSucc_zero] at ih
    change U.lift (U.chainLift n (U.lift e (b 0)) (fun j => b j.castSucc)) (b (Fin.last (n + 1))) =
      U.lift (U.lift e_n (a (Fin.last (n + 1)))) (b (Fin.last (n + 1)))
    rw [ih]
    exact U.square_comm (hbX _) (haX _) (hbX _)
      (by rw [hπn]; exact hab _) (by rw [hπn]; exact ha (Fin.last n))
      (hb (Fin.last n)) (hab _)

/-- Grid homotopy invariance: walking bottom-then-right equals left-then-top across an `m × n` grid
whenever every cell has step lengths `< ρ / 2`. -/
lemma UniformCov.grid_homotopy {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) : ∀ (m n : ℕ) (e : E) (g : Fin (m + 1) → Fin (n + 1) → V),
    U.π e = g 0 0 → (∀ i j, g i j ∈ X) →
    (∀ (i : Fin m) (j : Fin (n + 1)), dist (g i.succ j) (g i.castSucc j) < U.ρ / 2) →
    (∀ (i : Fin (m + 1)) (j : Fin n), dist (g i j.succ) (g i j.castSucc) < U.ρ / 2) →
    U.chainLift n (U.chainLift m e (fun i => g i 0)) (fun j => g (Fin.last m) j) =
      U.chainLift m (U.chainLift n e (fun j => g 0 j)) (fun i => g i (Fin.last n))
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, n, e, g, h0, hgX, hhor, hver => by
    let e_bm := U.chainLift m e (fun i => g i.castSucc 0)
    have hπ_bm : U.π e_bm = g (Fin.last m).castSucc 0 :=
      U.π_chainLift m e (fun i => g i.castSucc 0) h0 (fun i => hgX _ _) (fun i => hhor i.castSucc 0)
    have hstrip := U.strip_homotopy n e_bm (fun j => g (Fin.last m).castSucc j) (fun j => g (Fin.last (m + 1)) j)
      hπ_bm (fun j => hgX _ _) (fun j => hgX _ _) (fun j => hhor (Fin.last m) j)
      (fun j => hver _ j) (fun j => hver _ j)
    have ih := U.grid_homotopy m n e (fun i j => g i.castSucc j) h0 (fun i j => hgX _ _)
      (fun i j => hhor i.castSucc j) (fun i j => hver i.castSucc j)
    rw [Fin.castSucc_zero] at ih
    change U.chainLift n (U.lift e_bm (g (Fin.last (m + 1)) 0)) (fun j => g (Fin.last (m + 1)) j) =
      U.lift (U.chainLift m (U.chainLift n e (fun j => g 0 j)) (fun i => g i.castSucc (Fin.last n)))
        (g (Fin.last (m + 1)) (Fin.last n))
    rw [hstrip, ih]

/-- Constant chain lifts to the starting point. -/
lemma UniformCov.chainLift_const {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) : ∀ (n : ℕ) (e : E),
    U.chainLift n e (fun _ => U.π e) = e
  | 0, _ => rfl
  | n + 1, e => by change U.lift (U.chainLift n e (fun _ => U.π e)) (U.π e) = e; rw [U.chainLift_const n e, U.lift_self]

/-- Multiplying the number of uniform subdivisions of a path preserves its lift. -/
lemma UniformCov.subdiv_mul {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) {γ : ℝ → V} (hγX : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X)
    {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (hstep : ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      |s - t| ≤ 1 / (N : ℝ) → dist (γ s) (γ t) < U.ρ / 2)
    (e : E) (h0 : U.π e = γ 0) :
    U.chainLift N e (fun i => γ ((i.1 : ℝ) / N)) =
      U.chainLift (N * k) e (fun i => γ ((i.1 : ℝ) / (N * k : ℕ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNkpos : (0 : ℝ) < (N * k : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hN hk)
  let g : Fin (N + 1) → Fin (N * k + 1) → V := fun i j =>
    γ (max ((i.1 : ℝ) / N) ((j.1 : ℝ) / (N * k : ℕ)))
  have hmem : ∀ (i : Fin (N + 1)) (j : Fin (N * k + 1)),
      max ((i.1 : ℝ) / N) ((j.1 : ℝ) / (N * k : ℕ)) ∈ Icc (0 : ℝ) 1 := fun i j =>
    ⟨le_max_of_le_left (by positivity), max_le (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hNpos.le)
      (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hNkpos.le)⟩
  have hgrid := U.grid_homotopy N (N * k) e g (by simpa [g] using h0)
    (fun i j => hγX _ (hmem i j))
    (fun i j => hstep _ _ (hmem _ _) (hmem _ _) (by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
      rw [abs_of_pos (by positivity)]))
    (fun i j => hstep _ _ (hmem _ _) (hmem _ _) (by
      have hle : |max ((i.1 : ℝ) / N) (((j.succ.1 : ℕ) : ℝ) / (N * k : ℕ)) -
          max ((i.1 : ℝ) / N) ((j.castSucc.1 : ℝ) / (N * k : ℕ))| ≤
          |((j.succ.1 : ℕ) : ℝ) / (N * k : ℕ) - (j.castSucc.1 : ℝ) / (N * k : ℕ)| := by
        rw [max_comm ((i.1 : ℝ) / N), max_comm ((i.1 : ℝ) / N)]; exact abs_max_sub_max_le_abs _ _ _
      refine hle.trans ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le hNpos (by exact_mod_cast Nat.le_mul_of_pos_right N hk)))
  have htop : (fun j : Fin (N * k + 1) => g (Fin.last N) j) = fun _ => γ 1 := by
    ext j; dsimp only [g, Fin.val_last]; rw [div_self hNpos.ne']
    exact congr_arg γ (max_eq_left (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hNkpos.le))
  have hright : (fun i : Fin (N + 1) => g i (Fin.last (N * k))) = fun _ => γ 1 := by
    ext i; dsimp only [g, Fin.val_last]; rw [div_self hNkpos.ne']
    exact congr_arg γ (max_eq_right (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hNpos.le))
  have hbot : (fun i : Fin (N + 1) => g i 0) = fun i => γ ((i.1 : ℝ) / N) := by
    ext i; dsimp only [g]; rw [Fin.val_zero, Nat.cast_zero, zero_div]; exact congr_arg γ (max_eq_left (by positivity))
  have hleft : (fun j : Fin (N * k + 1) => g 0 j) = fun j => γ ((j.1 : ℝ) / (N * k : ℕ)) := by
    ext j; dsimp only [g]; rw [Fin.val_zero, Nat.cast_zero, zero_div]; exact congr_arg γ (max_eq_right (by positivity))
  rw [hbot, hleft, htop, hright] at hgrid
  have hπ1 : U.π (U.chainLift N e (fun i => γ ((i.1 : ℝ) / N))) = γ 1 := by
    have := U.π_chainLift N e (fun i => γ ((i.1 : ℝ) / N)) (by simpa using h0)
      (fun i => hγX _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hNpos.le⟩)
      (fun i => hstep _ _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.succ.2) hNpos.le⟩
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.castSucc.2) hNpos.le⟩ (by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
          rw [abs_of_pos (by positivity)]))
    simpa [div_self hNpos.ne'] using this
  have hπ2 : U.π (U.chainLift (N * k) e (fun j => γ ((j.1 : ℝ) / (N * k : ℕ)))) = γ 1 := by
    have := U.π_chainLift (N * k) e (fun j => γ ((j.1 : ℝ) / (N * k : ℕ))) (by simpa using h0)
      (fun j => hγX _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hNkpos.le⟩)
      (fun j => hstep _ _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.succ.2) hNkpos.le⟩
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.castSucc.2) hNkpos.le⟩ (by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
          rw [abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le hNpos (by exact_mod_cast Nat.le_mul_of_pos_right N hk)))
    rw [Fin.val_last, div_self hNkpos.ne'] at this; exact this
  conv_lhs at hgrid => rw [← hπ1]
  rw [U.chainLift_const] at hgrid
  conv_rhs at hgrid => rw [← hπ2]
  rw [U.chainLift_const] at hgrid
  exact hgrid

lemma UniformCov.chainLift_congr_len {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) {m n : ℕ} (h : m = n) (e : E) (f : ℕ → V) :
    U.chainLift m e (fun i => f i.1) = U.chainLift n e (fun i => f i.1) := by
  subst h; rfl

/-- If `U` admits a global section `σ : V → E` compatible with `U.lift` on `X`, and every `e ∈ E`
is connected to `σ (U.π e₀)` by a finite chain of `< ρ / 2` lifts, then `U.π` is injective. -/
lemma UniformCov.injective_of_section {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) (σ : V → E) (hσ_π : ∀ p ∈ X, U.π (σ p) = p)
    (hσ_lift : ∀ p₁ ∈ X, ∀ p₂ ∈ X, dist p₂ p₁ < U.ρ / 2 → U.lift (σ p₁) p₂ = σ p₂)
    (e₀ : E) (he₀ : e₀ = σ (U.π e₀))
    (hconn : ∀ e : E, ∃ (n : ℕ) (c : Fin (n + 1) → V),
      U.π e₀ = c 0 ∧ (∀ i, c i ∈ X) ∧ (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧
      U.chainLift n e₀ c = e) :
    Function.Injective U.π := by
  have hchain_σ : ∀ (n : ℕ) (c : Fin (n + 1) → V),
      (∀ i, c i ∈ X) → (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) →
      U.chainLift n (σ (c 0)) c = σ (c (Fin.last n)) := by
    intro n; induction n with
    | zero => intro c _ _; rfl
    | succ n ih =>
      intro c hcX hstep
      change U.lift (U.chainLift n (σ (c 0)) (fun i => c i.castSucc)) (c (Fin.last (n + 1))) = _
      have ih' := ih (fun i => c i.castSucc) (fun i => hcX i.castSucc) (fun i => hstep i.castSucc)
      rw [Fin.castSucc_zero] at ih'
      rw [ih']
      exact hσ_lift _ (hcX _) _ (hcX _) (hstep (Fin.last n))
  have hσ_eq : ∀ e : E, e = σ (U.π e) := by
    intro e; obtain ⟨n, c, h0, hcX, hstep, hce⟩ := hconn e
    have he' : e = σ (c (Fin.last n)) := by
      have : U.chainLift n (σ (c 0)) c = e := by rw [← h0, ← he₀]; exact hce
      exact this.symm.trans (hchain_σ n c hcX hstep)
    rw [he', hσ_π _ (hcX _)]
  intro e₁ e₂ hπ; rw [hσ_eq e₁, hσ_eq e₂, hπ]

/-- Star-shaped section lemma: if `X' ⊆ X` contracts continuously to `p₀ ∈ X'` via `H : V → ℝ → V`
(with `H p 0 = p₀`, `H p 1 = p`, `H p₀ t = p₀`), then lifting radial paths from `e₀` gives a
lift-compatible section on `C ⊆ X'`. -/
lemma UniformCov.section_of_contraction {E V : Type*} [PseudoMetricSpace V] {X X' C : Set V}
    (U : UniformCov (E := E) X) (hX'X : X' ⊆ X) (hCX' : C ⊆ X')
    {p₀ : V} (hp₀ : p₀ ∈ X') (e₀ : E) (he₀ : U.π e₀ = p₀)
    (H : V → ℝ → V) (hHX' : ∀ p ∈ X', ∀ t ∈ Icc (0 : ℝ) 1, H p t ∈ X')
    (hH0 : ∀ p ∈ X', H p 0 = p₀) (hH1 : ∀ p ∈ X', H p 1 = p)
    (hHp0 : ∀ t ∈ Icc (0 : ℝ) 1, H p₀ t = p₀)
    (hH_cont : ∀ p ∈ X', ContinuousOn (fun t => H p t) (Icc (0 : ℝ) 1))
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ U.ρ / 2)
    (hH_hom : ∀ p₁ ∈ C, ∀ p₂ ∈ C, dist p₂ p₁ < η →
      ∃ (γ : ℝ → V), (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ X') ∧ γ 0 = p₁ ∧ γ 1 = p₂ ∧
        (∀ s ∈ Icc (0 : ℝ) 1, dist (γ s) p₁ < U.ρ / 2) ∧
        ContinuousOn (fun q : ℝ × ℝ => H (γ q.1) q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ σ : V → E, σ p₀ = e₀ ∧ (∀ p ∈ X', U.π (σ p) = p) ∧
      (∀ p₁ ∈ C, ∀ p₂ ∈ C, dist p₂ p₁ < η → U.lift (σ p₁) p₂ = σ p₂) := by
  classical
  have hexN : ∀ p ∈ X', ∃ N : ℕ, 0 < N ∧ ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      |s - t| ≤ 1 / (N : ℝ) → dist (H p s) (H p t) < U.ρ / 2 := by
    intro p hp
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hH_cont p hp)
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hδ_prop⟩ := hu (U.ρ / 2) (half_pos U.hρ)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun s t hs ht hst =>
      hδ_prop s hs t ht ?_⟩
    rw [Real.dist_eq]
    have hNpos : (0 : ℝ) < max N 1 := by positivity
    have hlt : 1 / ((max N 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have h1 : 1 / δ < ((max N 1 : ℕ) : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have := (div_lt_iff₀ hδ).mp h1; linarith
    exact lt_of_le_of_lt hst hlt
  let pickN : V → ℕ := fun p => if hp : p ∈ X' then (hexN p hp).choose else 1
  have hpickN : ∀ p (hp : p ∈ X'), 0 < pickN p ∧ ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      |s - t| ≤ 1 / (pickN p : ℝ) → dist (H p s) (H p t) < U.ρ / 2 := fun p hp => by
    dsimp only [pickN]; rw [dif_pos hp]; exact (hexN p hp).choose_spec
  let σ : V → E := fun p => U.chainLift (pickN p) e₀ (fun i => H p ((i.1 : ℝ) / pickN p))
  have hσ_any : ∀ p (hp : p ∈ X') (M : ℕ), 0 < M →
      (∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        |s - t| ≤ 1 / (M : ℝ) → dist (H p s) (H p t) < U.ρ / 2) →
      σ p = U.chainLift M e₀ (fun i => H p ((i.1 : ℝ) / M)) := by
    intro p hp M hM hMstep
    have hN := hpickN p hp
    have e1 := U.subdiv_mul (fun t ht => hX'X (hHX' p hp t ht)) hN.1 hM hN.2 e₀ (by rw [he₀, hH0 p hp])
    have e2 := U.subdiv_mul (fun t ht => hX'X (hHX' p hp t ht)) hM hN.1 hMstep e₀ (by rw [he₀, hH0 p hp])
    have e3 : U.chainLift (pickN p * M) e₀ (fun i => H p ((i.1 : ℝ) / (pickN p * M : ℕ))) =
        U.chainLift (M * pickN p) e₀ (fun i => H p ((i.1 : ℝ) / (M * pickN p : ℕ))) := by
      have hcm : pickN p * M = M * pickN p := mul_comm _ _
      rw [show (fun i : Fin (pickN p * M + 1) => H p ((i.1 : ℝ) / (pickN p * M : ℕ))) =
          (fun i => H p ((i.1 : ℝ) / (M * pickN p : ℕ))) by simp [hcm]]
      exact U.chainLift_congr_len hcm e₀ (fun k => H p ((k : ℝ) / (M * pickN p : ℕ)))
    exact e1.trans (e3.trans e2.symm)
  have hσ_π : ∀ p ∈ X', U.π (σ p) = p := by
    intro p hp; have hN := hpickN p hp
    have hNp : (0 : ℝ) < pickN p := Nat.cast_pos.mpr hN.1
    have h := U.π_chainLift (pickN p) e₀ (fun i => H p ((i.1 : ℝ) / pickN p))
      (by simpa [hH0 p hp] using he₀)
      (fun i => hX'X (hHX' p hp _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hNp.le⟩))
      (fun i => hN.2 _ _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.succ.2) hNp.le⟩
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.castSucc.2) hNp.le⟩ (by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
          rw [abs_of_pos (div_pos one_pos hNp)]))
    have h1 : ((pickN p : ℕ) : ℝ) / (pickN p : ℝ) = 1 := div_self hNp.ne'
    simpa [σ, Fin.val_last, h1, hH1 p hp] using h
  refine ⟨σ, ?_, hσ_π, ?_⟩
  · have hN := hpickN p₀ hp₀
    have hNp : (0 : ℝ) < pickN p₀ := Nat.cast_pos.mpr hN.1
    have hfun : (fun i : Fin (pickN p₀ + 1) => H p₀ ((i.1 : ℝ) / pickN p₀)) = fun _ => U.π e₀ := by
      ext i; rw [he₀]; exact hHp0 _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hNp.le⟩
    dsimp only [σ]; rw [hfun, U.chainLift_const]
  · intro p₁ hp₁ p₂ hp₂ hd
    have _ := hη; have _ := hη_le
    obtain ⟨γ, hγX', hγ0, hγ1, hγ_near, hcont⟩ := hH_hom p₁ hp₁ p₂ hp₂ hd
    have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hδ_prop⟩ := hu (U.ρ / 2) (half_pos U.hρ)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    let K := max M 1
    have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
    have hKlt : 1 / (K : ℝ) < δ := by
      rw [div_lt_iff₀ hKreal]
      have h1 : 1 / δ < (K : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
      linarith [(div_lt_iff₀ hδ).mp h1]
    have hcell : ∀ s₁ t₁ s₂ t₂, s₁ ∈ Icc (0 : ℝ) 1 → t₁ ∈ Icc (0 : ℝ) 1 →
        s₂ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 →
        |s₁ - s₂| ≤ 1 / (K : ℝ) → |t₁ - t₂| ≤ 1 / (K : ℝ) →
        dist (H (γ s₁) t₁) (H (γ s₂) t₂) < U.ρ / 2 := fun s₁ t₁ s₂ t₂ hs1 ht1 hs2 ht2 hds hdt =>
      hδ_prop (s₁, t₁) ⟨hs1, ht1⟩ (s₂, t₂) ⟨hs2, ht2⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt (lt_of_le_of_lt hds hKlt) (lt_of_le_of_lt hdt hKlt))
    let g : Fin (K + 1) → Fin (K + 1) → V := fun i j => H (γ ((i.1 : ℝ) / K)) ((j.1 : ℝ) / K)
    have hmem : ∀ i : Fin (K + 1), ((i.1 : ℝ) / K) ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hKreal.le⟩
    have hgrid := U.grid_homotopy K K e₀ g (by
      dsimp only [g]; rw [Fin.val_zero, Nat.cast_zero, zero_div, hH0 _ (hγX' 0 ⟨le_rfl, zero_le_one⟩), he₀])
      (fun i j => hX'X (hHX' _ (hγX' _ (hmem i)) _ (hmem j)))
      (fun i j => hcell _ _ _ _ (hmem _) (hmem _) (hmem _) (hmem _) (by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
        rw [abs_of_pos (div_pos one_pos hKreal)]) (by simp))
      (fun i j => hcell _ _ _ _ (hmem _) (hmem _) (hmem _) (hmem _) (by simp) (by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
        rw [abs_of_pos (div_pos one_pos hKreal)]))
    have hbot : (fun i : Fin (K + 1) => g i 0) = fun _ => U.π e₀ := by
      ext i; dsimp only [g]; rw [Fin.val_zero, Nat.cast_zero, zero_div, hH0 _ (hγX' _ (hmem i)), he₀]
    have hright : (fun j : Fin (K + 1) => g (Fin.last K) j) = fun j => H p₂ ((j.1 : ℝ) / K) := by
      ext j; dsimp only [g, Fin.val_last]; rw [div_self hKreal.ne', hγ1]
    have hleft : (fun j : Fin (K + 1) => g 0 j) = fun j => H p₁ ((j.1 : ℝ) / K) := by
      ext j; dsimp only [g]; rw [Fin.val_zero, Nat.cast_zero, zero_div, hγ0]
    have htop : (fun i : Fin (K + 1) => g i (Fin.last K)) = fun i => γ ((i.1 : ℝ) / K) := by
      ext i; dsimp only [g, Fin.val_last]; rw [div_self hKreal.ne', hH1 _ (hγX' _ (hmem i))]
    rw [hbot, U.chainLift_const, hright, hleft, htop] at hgrid
    have hσ1 : σ p₁ = U.chainLift K e₀ (fun j => H p₁ ((j.1 : ℝ) / K)) :=
      hσ_any p₁ (hCX' hp₁) K hKpos fun s t hs ht hst => by
        simpa [hγ0] using hcell 0 s 0 t ⟨le_rfl, zero_le_one⟩ hs ⟨le_rfl, zero_le_one⟩ ht (by simp) hst
    have hσ2 : σ p₂ = U.chainLift K e₀ (fun j => H p₂ ((j.1 : ℝ) / K)) :=
      hσ_any p₂ (hCX' hp₂) K hKpos fun s t hs ht hst => by
        simpa [hγ1] using hcell 1 s 1 t ⟨zero_le_one, le_rfl⟩ hs ⟨zero_le_one, le_rfl⟩ ht (by simp) hst
    rw [← hσ1, ← hσ2] at hgrid
    have hγ_chain : ∀ (n : ℕ) (hn : n ≤ K),
        U.chainLift n (σ p₁) (fun i => γ ((i.1 : ℝ) / K)) = U.lift (σ p₁) (γ ((n : ℝ) / K)) := by
      intro n; induction n with
      | zero =>
        intro _
        simp only [UniformCov.chainLift, Nat.cast_zero, zero_div, hγ0]
        calc σ p₁ = U.lift (σ p₁) (U.π (σ p₁)) := (U.lift_self (σ p₁)).symm
          _ = U.lift (σ p₁) p₁ := by rw [hσ_π p₁ (hCX' hp₁)]
      | succ n ih =>
        intro hn
        have hstep_n : U.chainLift (n + 1) (σ p₁) (fun i => γ ((i.1 : ℝ) / K)) =
            U.lift (U.chainLift n (σ p₁) (fun i => γ ((i.1 : ℝ) / K))) (γ (((n + 1 : ℕ) : ℝ) / K)) := rfl
        rw [hstep_n, ih (Nat.le_of_succ_le hn)]
        have hmem_n : ((n : ℝ) / K) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_succ_le hn) hKreal.le⟩
        have hmem_n1 : (((n + 1 : ℕ) : ℝ) / K) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hKreal.le⟩
        have hstep_dist : dist (γ (((n + 1 : ℕ) : ℝ) / K)) (γ ((n : ℝ) / K)) < U.ρ / 2 := by
          have hc := hcell (((n + 1 : ℕ) : ℝ) / K) 1 ((n : ℝ) / K) 1 hmem_n1 ⟨zero_le_one, le_rfl⟩ hmem_n ⟨zero_le_one, le_rfl⟩
            (by rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_pos (div_pos one_pos hKreal)]) (by simp)
          rwa [hH1 _ (hγX' _ hmem_n1), hH1 _ (hγX' _ hmem_n)] at hc
        exact U.lift_trans (σ p₁) _ _ (hX'X (hγX' _ hmem_n)) (hX'X (hγX' _ hmem_n1))
          (by rw [hσ_π p₁ (hCX' hp₁)]; exact hγ_near _ hmem_n) hstep_dist
    have hK_eq := hγ_chain K le_rfl
    rw [div_self hKreal.ne', hγ1] at hK_eq
    rw [hK_eq] at hgrid; exact hgrid.symm

/-- Global section on all of a real normed space `V`. -/
lemma UniformCov.section_of_univ {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : UniformCov (E := E) (Set.univ : Set V)) (e₀ : E) (he₀ : U.π e₀ = 0) :
    ∃ σ : V → E, σ 0 = e₀ ∧ (∀ p, U.π (σ p) = p) ∧
      (∀ p₁ p₂, dist p₂ p₁ < U.ρ / 2 → U.lift (σ p₁) p₂ = σ p₂) := by
  obtain ⟨σ, h0, hπ, hlift⟩ := U.section_of_contraction (X' := Set.univ) (C := Set.univ)
    Subset.rfl Subset.rfl (mem_univ 0) e₀ he₀ (fun p t => t • p)
    (fun _ _ _ _ => mem_univ _) (fun _ _ => zero_smul _ _) (fun _ _ => one_smul _ _)
    (fun _ _ => smul_zero _) (fun p _ => (continuous_id.smul continuous_const).continuousOn)
    (half_pos U.hρ) le_rfl
    (fun p₁ _ p₂ _ hd => ⟨fun s => (1 - s) • p₁ + s • p₂, fun _ _ => mem_univ _,
      by simp, by simp, fun s hs => by
        rw [dist_eq_norm, show (1 - s) • p₁ + s • p₂ - p₁ = s • (p₂ - p₁) by module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) (by rwa [← dist_eq_norm]),
      (continuous_snd.smul (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul continuous_const))).continuousOn⟩)
  exact ⟨σ, h0, fun p => hπ p (mem_univ p), fun p₁ p₂ hd => hlift p₁ (mem_univ p₁) p₂ (mem_univ p₂) hd⟩

/-- Shrink the uniform lift radius of a `UniformCov`. -/
def UniformCov.shrink {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) {r : ℝ} (hr : 0 < r) (hrU : r ≤ U.ρ) : UniformCov (E := E) X where
  π := U.π
  ρ := r
  hρ := hr
  mem_X := U.mem_X
  lift := U.lift
  lift_self := U.lift_self
  π_lift := fun e p hp hd => U.π_lift e p hp (lt_of_lt_of_le hd hrU)
  lift_trans := fun e p₁ p₂ hp1 hp2 h1 h2 =>
    U.lift_trans e p₁ p₂ hp1 hp2 (lt_of_lt_of_le h1 (by linarith)) (lt_of_lt_of_le h2 (by linarith))

/-- Spherical cap contraction helper: normalized linear interpolation on a unit sphere. -/
lemma norm_seg_sphere_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hinn : -(3 / 4 : ℝ) < ⟪a, b⟫)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < ‖(1 - t) • a + t • b‖ ∧ -(3 / 4 : ℝ) < ⟪a, ‖(1 - t) • a + t • b‖⁻¹ • ((1 - t) • a + t • b)⟫ := by
  have hsq : ‖(1 - t) • a + t • b‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * ⟪a, b⟫ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      ha, hb, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have hpos_sq : 1 / 8 ≤ ‖(1 - t) • a + t • b‖ ^ 2 := by
    have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have h2 : -(3 / 4 : ℝ) * (2 * t * (1 - t)) ≤ 2 * t * (1 - t) * ⟪a, b⟫ := by nlinarith
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hnorm_pos : 0 < ‖(1 - t) • a + t • b‖ := by
    by_contra h; push Not at h
    have h0 : ‖(1 - t) • a + t • b‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0] at hpos_sq; norm_num at hpos_sq
  refine ⟨hnorm_pos, ?_⟩
  rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, ha, one_pow, mul_one]
  set c := ⟪a, b⟫
  have hc_abs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm a b; rwa [ha, hb, mul_one] at this
  have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith [(abs_le.mp hc_abs).1, (abs_le.mp hc_abs).2]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hineq : c * ‖(1 - t) • a + t • b‖ ≤ (1 - t) + t * c := by
    by_cases hsign : 0 ≤ (1 - t) + t * c
    · by_cases hc0 : c ≤ 0
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc0 hnorm_pos.le) hsign
      · push Not at hc0
        have hfac : 0 ≤ (1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c) :=
          mul_nonneg (mul_nonneg h1t h1c) (by nlinarith [ht.1])
        have hsq_le : (c * ‖(1 - t) • a + t • b‖) ^ 2 ≤ ((1 - t) + t * c) ^ 2 := by
          rw [mul_pow, hsq]
          have hdiff : ((1 - t) + t * c) ^ 2 - c ^ 2 * ((1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * c) =
              (1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c) := by ring
          linarith
        have hpos1 : 0 ≤ c * ‖(1 - t) • a + t • b‖ := mul_nonneg hc0.le hnorm_pos.le
        nlinarith only [hsq_le, hpos1, hsign]
    · push Not at hsign
      have hc0 : c < 0 := by nlinarith only [ht.1, h1t, hsign]
      have hneg1 : (1 - t) + 2 * t * c ≤ 0 := by nlinarith only [ht.1, hc0, hsign]
      have hfac : (1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1t h1c) hneg1
      have hsq_ge : ((1 - t) + t * c) ^ 2 ≤ (c * ‖(1 - t) • a + t • b‖) ^ 2 := by
        rw [mul_pow, hsq]
        have hdiff : c ^ 2 * ((1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * c) - ((1 - t) + t * c) ^ 2 =
            -((1 - t) * (1 - c ^ 2) * ((1 - t) + 2 * t * c)) := by ring
        linarith
      have hneg2 : c * ‖(1 - t) • a + t • b‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0.le hnorm_pos.le
      nlinarith only [hsq_ge, hneg2, hsign]
  have hdiv : c ≤ ‖(1 - t) • a + t • b‖⁻¹ * ((1 - t) + t * c) := by
    rw [inv_mul_eq_div, le_div_iff₀ hnorm_pos]; exact hineq
  linarith

/-- Helper: section on a spherical cap `{w ∈ S_W | -(1/4) ≤ ⟪a, w⟫}` inside `{w ∈ S_W | -(3/4) < ⟪a, w⟫}`. -/
lemma UniformCov.section_of_spherical_cap {E V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Submodule ℝ V} (U : UniformCov (E := E) {w : V | w ∈ W ∧ ‖w‖ = 1})
    (a : V) (ha : a ∈ W ∧ ‖a‖ = 1) (ea : E) (hea : U.π ea = a) :
    ∃ σ : V → E, σ a = ea ∧
      (∀ w ∈ W, ‖w‖ = 1 → -(3 / 4 : ℝ) < ⟪a, w⟫ → U.π (σ w) = w) ∧
      (∀ w₁ ∈ W, ‖w₁‖ = 1 → -(1 / 4 : ℝ) ≤ ⟪a, w₁⟫ →
        ∀ w₂ ∈ W, ‖w₂‖ = 1 → -(1 / 4 : ℝ) ≤ ⟪a, w₂⟫ →
        dist w₂ w₁ < min (U.ρ / 4) (1 / 16) → U.lift (σ w₁) w₂ = σ w₂) := by
  let S_W : Set V := {w : V | w ∈ W ∧ ‖w‖ = 1}
  let η : ℝ := min (U.ρ / 4) (1 / 16)
  have hη_pos : 0 < η := lt_min (by linarith [U.hρ]) (by norm_num)
  have hη_le : η ≤ U.ρ / 2 := le_trans (min_le_left _ _) (by linarith [U.hρ])
  have hη_16 : η ≤ 1 / 16 := min_le_right _ _
  have hnormz_near : ∀ {x y : V}, ‖x‖ = 1 → ‖y‖ = 1 → dist y x < η → ∀ s ∈ Icc (0 : ℝ) 1,
      (7 / 8 : ℝ) ≤ ‖(1 - s) • x + s • y‖ ∧
      dist (‖(1 - s) • x + s • y‖⁻¹ • ((1 - s) • x + s • y)) x < U.ρ / 2 := by
    intro x y hx hy hd s hs
    set v := (1 - s) • x + s • y
    have hvx : ‖v - x‖ ≤ dist y x := by
      rw [show v - x = s • (y - x) by dsimp only [v]; module, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1, ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg hs.2
    have hv_ge : 7 / 8 ≤ ‖v‖ := by
      have h1 : ‖x‖ - ‖v - x‖ ≤ ‖v‖ := by have := norm_sub_norm_le x v; rw [norm_sub_rev] at this; linarith
      linarith [hx, hvx, hd, hη_16]
    have hv_le : ‖v‖ ≤ 1 := by
      calc ‖v‖ ≤ ‖(1 - s) • x‖ + ‖s • y‖ := norm_add_le _ _
        _ = (1 - s) * ‖x‖ + s * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
        _ = 1 := by rw [hx, hy]; ring
    have hv_pos : 0 < ‖v‖ := by linarith
    refine ⟨hv_ge, ?_⟩
    rw [dist_eq_norm, show ‖v‖⁻¹ • v - x = (‖v‖⁻¹ - 1) • v + (v - x) by module]
    have h1 : ‖(‖v‖⁻¹ - 1) • v‖ = 1 - ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hv_pos).mpr hv_le)),
        sub_mul, inv_mul_cancel₀ hv_pos.ne', one_mul]
    have h2 : 1 - ‖v‖ ≤ ‖v - x‖ := by have := norm_sub_norm_le x v; rw [hx, norm_sub_rev] at this; linarith
    have h3 : ‖(‖v‖⁻¹ - 1) • v + (v - x)‖ ≤ 2 * dist y x := by
      calc ‖(‖v‖⁻¹ - 1) • v + (v - x)‖ ≤ ‖(‖v‖⁻¹ - 1) • v‖ + ‖v - x‖ := norm_add_le _ _
        _ ≤ 2 * dist y x := by linarith [h1, h2, hvx]
    linarith [min_le_left (U.ρ / 4) (1 / 16)]
  let X' : Set V := {w ∈ S_W | -(3 / 4 : ℝ) < ⟪a, w⟫}
  let C : Set V := {w ∈ S_W | -(1 / 4 : ℝ) ≤ ⟪a, w⟫}
  let H : V → ℝ → V := fun w t => ‖(1 - t) • a + t • w‖⁻¹ • ((1 - t) • a + t • w)
  have haX' : a ∈ X' := ⟨ha, by rw [real_inner_self_eq_norm_sq, ha.2]; norm_num⟩
  have hHX' : ∀ w ∈ X', ∀ t ∈ Icc (0 : ℝ) 1, H w t ∈ X' := fun w hw t ht => by
    obtain ⟨hpos, hinn⟩ := norm_seg_sphere_pos ha.2 hw.1.2 hw.2 ht
    refine ⟨⟨W.smul_mem _ (W.add_mem (W.smul_mem _ ha.1) (W.smul_mem _ hw.1.1)), ?_⟩, hinn⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hH_cont : ∀ w ∈ X', ContinuousOn (fun t => H w t) (Icc (0 : ℝ) 1) := fun w hw => by
    have hlin : Continuous (fun t : ℝ => (1 - t) • a + t • w) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    exact ((hlin.norm.continuousOn.inv₀ fun t ht => (norm_seg_sphere_pos ha.2 hw.1.2 hw.2 ht).1.ne').smul hlin.continuousOn)
  obtain ⟨σ, hσa, hσπ, hσlift⟩ := U.section_of_contraction (X' := X') (C := C)
    (fun _ hw => hw.1) (fun _ hw => ⟨hw.1, by linarith [hw.2]⟩) haX' ea hea H hHX'
    (fun w _ => by dsimp only [H]; simp [ha.2]) (fun w hw => by dsimp only [H]; simp [hw.1.2])
    (fun t _ => by dsimp only [H]; rw [show (1 - t) • a + t • a = a by module, ha.2, inv_one, one_smul])
    hH_cont hη_pos hη_le (fun w₁ hw₁ w₂ hw₂ hd => by
      let γ : ℝ → V := fun s => ‖(1 - s) • w₁ + s • w₂‖⁻¹ • ((1 - s) • w₁ + s • w₂)
      have hγX' : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ X' := fun s hs => by
        obtain ⟨hv_ge, _⟩ := hnormz_near hw₁.1.2 hw₂.1.2 hd s hs
        have hv_pos : 0 < ‖(1 - s) • w₁ + s • w₂‖ := by linarith
        refine ⟨⟨W.smul_mem _ (W.add_mem (W.smul_mem _ hw₁.1.1) (W.smul_mem _ hw₂.1.1)), ?_⟩, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
        · rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
          have hlin : -(1 / 4 : ℝ) ≤ (1 - s) * ⟪a, w₁⟫ + s * ⟪a, w₂⟫ := by
            nlinarith [hw₁.2, hw₂.2, hs.1, sub_nonneg.mpr hs.2]
          rw [inv_mul_eq_div, lt_div_iff₀ hv_pos]; nlinarith
      have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
        have hlin : Continuous (fun s : ℝ => (1 - s) • w₁ + s • w₂) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
        exact ((hlin.norm.continuousOn.inv₀ fun s hs => by linarith [(hnormz_near hw₁.1.2 hw₂.1.2 hd s hs).1]).smul hlin.continuousOn)
      refine ⟨γ, hγX', by dsimp only [γ]; simp [hw₁.1.2], by dsimp only [γ]; simp [hw₂.1.2],
        fun s hs => (hnormz_near hw₁.1.2 hw₂.1.2 hd s hs).2, ?_⟩
      have hq : ContinuousOn (fun q : ℝ × ℝ => (1 - q.2) • a + q.2 • γ q.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_snd).smul continuous_const).continuousOn).add
          (continuous_snd.continuousOn.smul (hγ_cont.comp continuous_fst.continuousOn (fun _ hq => hq.1)))
      exact ((hq.norm.inv₀ fun q hq => (norm_seg_sphere_pos ha.2 (hγX' q.1 hq.1).1.2 (hγX' q.1 hq.1).2 hq.2).1.ne').smul hq))
  exact ⟨σ, hσa, fun w hw hwn hlt => hσπ w ⟨⟨hw, hwn⟩, hlt⟩,
    fun w₁ hw1 hwn1 h1 w₂ hw2 hwn2 h2 hd => hσlift w₁ ⟨⟨hw1, hwn1⟩, h1⟩ w₂ ⟨⟨hw2, hwn2⟩, h2⟩ hd⟩

/-- Global lift-compatible section on the unit sphere `S_W = {w ∈ W | ‖w‖ = 1}` of any subspace `W`
with `3 ≤ Module.finrank ℝ W`. -/
lemma UniformCov.section_of_sphere {E V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {W : Submodule ℝ V} (hW : 3 ≤ Module.finrank ℝ W)
    (U : UniformCov (E := E) {w : V | w ∈ W ∧ ‖w‖ = 1})
    (p₀ : V) (hp₀ : p₀ ∈ W ∧ ‖p₀‖ = 1) (e₀ : E) (he₀ : U.π e₀ = p₀) :
    ∃ σ : V → E, σ p₀ = e₀ ∧ (∀ w ∈ W, ‖w‖ = 1 → U.π (σ w) = w) ∧
      (∀ w₁ ∈ W, ‖w₁‖ = 1 → ∀ w₂ ∈ W, ‖w₂‖ = 1 → dist w₂ w₁ < min (U.ρ / 4) (1 / 16) →
        U.lift (σ w₁) w₂ = σ w₂) := by
  let S_W : Set V := {w : V | w ∈ W ∧ ‖w‖ = 1}
  let η : ℝ := min (U.ρ / 4) (1 / 16)
  have hη_pos : 0 < η := lt_min (by linarith [U.hρ]) (by norm_num)
  have hη_le : η ≤ U.ρ / 2 := le_trans (min_le_left _ _) (by linarith [U.hρ])
  have hη_16 : η ≤ 1 / 16 := min_le_right _ _
  obtain ⟨σP, hσP0, hσPπ, hσPlift⟩ := U.section_of_spherical_cap p₀ hp₀ e₀ he₀
  let E_eq : Submodule ℝ W := (Submodule.span ℝ ({(⟨p₀, hp₀.1⟩ : W)} : Set W))ᗮ
  have hE_eq_dim : 2 ≤ Module.finrank ℝ E_eq := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({(⟨p₀, hp₀.1⟩ : W)} : Set W))
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({(⟨p₀, hp₀.1⟩ : W)} : Set W)) ≤ 1 := finrank_span_le_card _
    dsimp only [E_eq]; omega
  have hex_q0 : ∃ q₀ : V, q₀ ∈ S_W ∧ ⟪p₀, q₀⟫ = 0 := by
    have hne : E_eq ≠ ⊥ := fun h => by rw [h, finrank_bot] at hE_eq_dim; omega
    obtain ⟨⟨v, hvW⟩, hvE, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
    refine ⟨‖v‖⁻¹ • v, ⟨W.smul_mem _ hvW, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hvne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]⟩, ?_⟩
    rw [inner_smul_right]
    have horth : ⟪(⟨p₀, hp₀.1⟩ : W), (⟨v, hvW⟩ : W)⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hvE ⟨p₀, hp₀.1⟩ (Submodule.subset_span (mem_singleton _))
    change ‖v‖⁻¹ * ⟪(⟨p₀, hp₀.1⟩ : W), (⟨v, hvW⟩ : W)⟫ = 0
    rw [horth, mul_zero]
  obtain ⟨q₀, hq₀, hq₀_orth⟩ := hex_q0
  let γ_south : ℝ → V := fun t => ‖(1 - t) • q₀ + t • (-p₀)‖⁻¹ • ((1 - t) • q₀ + t • (-p₀))
  have hγs_orth : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖(1 - t) • q₀ + t • (-p₀)‖ ∧ γ_south t ∈ S_W ∧ ⟪p₀, γ_south t⟫ ≤ 0 := by
    intro t ht
    have hq0_np0 : ⟪q₀, -p₀⟫ = 0 := by rw [inner_neg_right, real_inner_comm, hq₀_orth, neg_zero]
    have hpos : 0 < ‖(1 - t) • q₀ + t • (-p₀)‖ :=
      (norm_seg_sphere_pos hq₀.2 (by rw [norm_neg, hp₀.2]) (by rw [hq0_np0]; norm_num) ht).1
    refine ⟨hpos, ⟨W.smul_mem _ (W.add_mem (W.smul_mem _ hq₀.1) (W.smul_mem _ (W.neg_mem hp₀.1))), ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · dsimp only [γ_south]
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hq₀_orth, mul_zero, zero_add,
        inner_neg_right, real_inner_self_eq_norm_sq, hp₀.2, one_pow]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (by linarith [ht.1])
  have hγs_cont : ContinuousOn γ_south (Icc (0 : ℝ) 1) := by
    have hlin : Continuous (fun t : ℝ => (1 - t) • q₀ + t • (-p₀)) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    exact ((hlin.norm.continuousOn.inv₀ fun t ht => (hγs_orth t ht).1.ne').smul hlin.continuousOn)
  have hexMs : ∃ M : ℕ, 0 < M ∧ ∀ i : Fin M,
      dist (γ_south (((i.1 + 1 : ℕ) : ℝ) / M)) (γ_south ((i.1 : ℝ) / M)) < η := by
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous hγs_cont
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hδp⟩ := hu η hη_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    refine ⟨max M 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun i => hδp _
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast i.2) (by positivity)⟩ _
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt i.2) (by positivity)⟩ ?_⟩
    rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < max M 1)]
    have h1 : 1 / δ < ((max M 1 : ℕ) : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
    linarith [(div_lt_iff₀ hδ).mp h1]
  obtain ⟨Ms, hMs_pos, hMs_step⟩ := hexMs
  have hMs_real : (0 : ℝ) < Ms := Nat.cast_pos.mpr hMs_pos
  let eN : E := U.chainLift Ms (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms))
  have heNπ : U.π eN = -p₀ := by
    have h := U.π_chainLift Ms (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms))
      (by rw [hσPπ q₀ hq₀.1 hq₀.2 (by rw [hq₀_orth]; norm_num)]; dsimp only [γ_south]; simp [hq₀.2])
      (fun i => (hγs_orth _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hMs_real.le⟩).2.1)
      (fun i => lt_of_lt_of_le (hMs_step i) hη_le)
    simpa [eN, Fin.val_last, div_self hMs_real.ne', γ_south, norm_neg, hp₀.2] using h
  obtain ⟨σN, hσN0, hσNπ, hσNlift⟩ := U.section_of_spherical_cap (-p₀) ⟨W.neg_mem hp₀.1, by rw [norm_neg, hp₀.2]⟩ eN heNπ
  have hagree_q0 : σN q₀ = σP q₀ := by
    have hwalk : ∀ (n : ℕ) (hn : n ≤ Ms),
        U.chainLift n (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms)) = σN (γ_south ((n : ℝ) / Ms)) →
        σP q₀ = σN q₀ := by
      intro n; induction n with
      | zero => intro _ heq; simpa [UniformCov.chainLift, γ_south, hq₀.2] using heq
      | succ n ih =>
        intro hn heq
        have hmem_n : ((n : ℝ) / Ms) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_succ_le hn) hMs_real.le⟩
        have hmem_n1 : (((n + 1 : ℕ) : ℝ) / Ms) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hMs_real.le⟩
        have hstep_n : dist (γ_south (((n + 1 : ℕ) : ℝ) / Ms)) (γ_south ((n : ℝ) / Ms)) < η := hMs_step ⟨n, hn⟩
        have hprev_eq : U.chainLift n (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms)) = σN (γ_south ((n : ℝ) / Ms)) := by
          have h1 : U.lift (U.chainLift n (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms))) (γ_south (((n + 1 : ℕ) : ℝ) / Ms)) =
              σN (γ_south (((n + 1 : ℕ) : ℝ) / Ms)) := heq
          have hπn : U.π (U.chainLift n (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms))) = γ_south ((n : ℝ) / Ms) := by
            have := U.π_chainLift n (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms))
              (by rw [hσPπ q₀ hq₀.1 hq₀.2 (by rw [hq₀_orth]; norm_num)]; dsimp only [γ_south]; simp [hq₀.2])
              (fun i => (hγs_orth _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast le_trans (Nat.le_of_lt_succ i.2) (Nat.le_of_succ_le hn)) hMs_real.le⟩).2.1)
              (fun i => lt_of_lt_of_le (hMs_step ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hn)⟩) hη_le)
            simpa using this
          have hback := U.lift_back (e := U.chainLift n (σP q₀) (fun i => γ_south ((i.1 : ℝ) / Ms)))
            (hγs_orth _ hmem_n1).2.1 (by rw [hπn]; exact lt_of_lt_of_le hstep_n hη_le)
          rw [hπn, h1] at hback
          have hback2 := hσNlift _ (hγs_orth _ hmem_n1).2.1.1 (hγs_orth _ hmem_n1).2.1.2
            (by rw [inner_neg_left]; linarith [(hγs_orth _ hmem_n1).2.2])
            _ (hγs_orth _ hmem_n).2.1.1 (hγs_orth _ hmem_n).2.1.2 (by rw [inner_neg_left]; linarith [(hγs_orth _ hmem_n).2.2])
            (by rw [dist_comm]; exact hstep_n)
          rw [hback2] at hback; exact hback.symm
        exact ih (Nat.le_of_succ_le hn) hprev_eq
    exact (hwalk Ms le_rfl (by
      have : γ_south ((Ms : ℝ) / Ms) = -p₀ := by rw [div_self hMs_real.ne']; dsimp only [γ_south]; simp [norm_neg, hp₀.2]
      rw [this, hσN0])).symm
  have hband_path : ∀ {w₁ w₂ : V} (γ : ℝ → V), γ 0 = w₁ → γ 1 = w₂ →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S_W ∧ -(1 / 4 : ℝ) ≤ ⟪p₀, γ t⟫ ∧ ⟪p₀, γ t⟫ ≤ 1 / 4) →
      ContinuousOn γ (Icc (0 : ℝ) 1) → σP w₁ = σN w₁ → σP w₂ = σN w₂ := by
    intro w₁ w₂ γ h0 h1 hband hcont heq1
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, hδp⟩ := hu η hη_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    let K := max M 1
    have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    have hstep : ∀ (n : ℕ), n ≤ K → σP (γ ((n : ℝ) / K)) = σN (γ ((n : ℝ) / K)) := by
      intro n; induction n with
      | zero => intro _; simpa [h0] using heq1
      | succ n ih =>
        intro hn
        have hn0 : ((n : ℝ) / K) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_succ_le hn) hKreal.le⟩
        have hn1 : (((n + 1 : ℕ) : ℝ) / K) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hKreal.le⟩
        have hdist : dist (γ (((n + 1 : ℕ) : ℝ) / K)) (γ ((n : ℝ) / K)) < η := by
          refine hδp _ hn1 _ hn0 ?_
          rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_pos (div_pos one_pos hKreal),
            div_lt_iff₀ hKreal]
          have h1' : 1 / δ < (K : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
          linarith [(div_lt_iff₀ hδ).mp h1']
        have hb0 := hband _ hn0; have hb1 := hband _ hn1
        rw [← hσPlift _ hb0.1.1 hb0.1.2 hb0.2.1 _ hb1.1.1 hb1.1.2 hb1.2.1 hdist, ih (Nat.le_of_succ_le hn),
          hσNlift _ hb0.1.1 hb0.1.2 (by rw [inner_neg_left]; linarith [hb0.2.2]) _ hb1.1.1 hb1.1.2 (by rw [inner_neg_left]; linarith [hb1.2.2]) hdist]
    simpa [div_self hKreal.ne', h1] using hstep K le_rfl
  have hagree_band : ∀ w ∈ S_W, -(1 / 4 : ℝ) ≤ ⟪p₀, w⟫ → ⟪p₀, w⟫ ≤ 1 / 4 → σP w = σN w := by
    intro w hw hlo hhi
    let proj : ℝ → V := fun t => ‖w - (t * ⟪p₀, w⟫) • p₀‖⁻¹ • (w - (t * ⟪p₀, w⟫) • p₀)
    have hproj_norm : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖w - (t * ⟪p₀, w⟫) • p₀‖ ∧
        proj t ∈ S_W ∧ -(1 / 4 : ℝ) ≤ ⟪p₀, proj t⟫ ∧ ⟪p₀, proj t⟫ ≤ 1 / 4 := by
      intro t ht
      have hsq : ‖w - (t * ⟪p₀, w⟫) • p₀‖ ^ 2 = 1 - (2 * t - t ^ 2) * ⟪p₀, w⟫ ^ 2 := by
        rw [norm_sub_sq_real, hw.2, one_pow, norm_smul, Real.norm_eq_abs, hp₀.2, mul_one, sq_abs,
          inner_smul_right, real_inner_comm]; ring
      have hge_sq : 1 / 2 ≤ ‖w - (t * ⟪p₀, w⟫) • p₀‖ ^ 2 := by
        have h1 : 2 * t - t ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (t - 1)]
        have h2 : 0 ≤ 2 * t - t ^ 2 := by nlinarith only [ht.1, ht.2]
        have h3 : ⟪p₀, w⟫ ^ 2 ≤ 1 / 16 := by nlinarith only [hlo, hhi]
        nlinarith only [hsq, h1, h2, h3]
      have hge : 1 / 2 ≤ ‖w - (t * ⟪p₀, w⟫) • p₀‖ := by
        nlinarith only [hge_sq, norm_nonneg (w - (t * ⟪p₀, w⟫) • p₀)]
      have hpos : 0 < ‖w - (t * ⟪p₀, w⟫) • p₀‖ := by linarith
      have hinn : ⟪p₀, proj t⟫ = (1 - t) * ⟪p₀, w⟫ / ‖w - (t * ⟪p₀, w⟫) • p₀‖ := by
        dsimp only [proj]; rw [inner_smul_right, inner_sub_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hp₀.2, one_pow, mul_one, inv_mul_eq_div]; ring
      have hbound : |⟪p₀, proj t⟫| ≤ 1 / 4 := by
        rw [hinn, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos hpos, div_le_iff₀ hpos]
        have hnorm_ge : 1 - t ≤ ‖w - (t * ⟪p₀, w⟫) • p₀‖ := by
          have hsq' : (1 - t) ^ 2 ≤ ‖w - (t * ⟪p₀, w⟫) • p₀‖ ^ 2 := by
            have h3 : ⟪p₀, w⟫ ^ 2 ≤ 1 := by nlinarith only [hlo, hhi]
            have h2 : 0 ≤ 2 * t - t ^ 2 := by nlinarith only [ht.1, ht.2]
            nlinarith only [hsq, h2, h3]
          nlinarith only [hsq', sub_nonneg.mpr ht.2, norm_nonneg (w - (t * ⟪p₀, w⟫) • p₀)]
        have habs : |⟪p₀, w⟫| ≤ 1 / 4 := abs_le.mpr ⟨hlo, hhi⟩
        nlinarith only [hnorm_ge, habs, abs_nonneg ⟪p₀, w⟫, sub_nonneg.mpr ht.2]
      refine ⟨hge, ⟨W.smul_mem _ (W.sub_mem hw.1 (W.smul_mem _ hp₀.1)), ?_⟩, (abs_le.mp hbound).1, (abs_le.mp hbound).2⟩
      dsimp only [proj]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let q₁ := proj 1
    have hq₁_eq : q₁ ∈ S_W ∧ ⟪p₀, q₁⟫ = 0 := by
      refine ⟨(hproj_norm 1 ⟨zero_le_one, le_rfl⟩).2.1, ?_⟩
      dsimp only [q₁, proj]; rw [one_mul, inner_smul_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hp₀.2, one_pow, mul_one, sub_self, mul_zero]
    have heq_arc : ∀ {a b : V}, a ∈ S_W → ⟪p₀, a⟫ = 0 → b ∈ S_W → ⟪p₀, b⟫ = 0 → 0 ≤ ⟪a, b⟫ →
        σP a = σN a → σP b = σN b := by
      intro a b ha ha0 hb hb0 hab heqa
      let arc : ℝ → V := fun t => ‖(1 - t) • a + t • b‖⁻¹ • ((1 - t) • a + t • b)
      have harc_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖(1 - t) • a + t • b‖ := fun t ht =>
        (norm_seg_sphere_pos ha.2 hb.2 (by linarith) ht).1
      refine hband_path arc (by dsimp only [arc]; simp [ha.2]) (by dsimp only [arc]; simp [hb.2]) (fun t ht => ?_) ?_ heqa
      · have hp := harc_pos t ht
        have h0' : ⟪p₀, arc t⟫ = 0 := by
          dsimp only [arc]; rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, ha0, hb0]; ring
        refine ⟨⟨W.smul_mem _ (W.add_mem (W.smul_mem _ ha.1) (W.smul_mem _ hb.1)), ?_⟩, by linarith, by linarith⟩
        dsimp only [arc]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      · have hlin : Continuous (fun t : ℝ => (1 - t) • a + t • b) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
        exact ((hlin.norm.continuousOn.inv₀ fun t ht => (harc_pos t ht).ne').smul hlin.continuousOn)
    have hex_q2 : ∃ q₂ : V, q₂ ∈ S_W ∧ ⟪p₀, q₂⟫ = 0 ∧ ⟪q₀, q₂⟫ = 0 := by
      let L2 : Submodule ℝ W := (Submodule.span ℝ ({(⟨p₀, hp₀.1⟩ : W), (⟨q₀, hq₀.1⟩ : W)} : Set W))ᗮ
      have hdim2 : 1 ≤ Module.finrank ℝ L2 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal
          (Submodule.span ℝ ({(⟨p₀, hp₀.1⟩ : W), (⟨q₀, hq₀.1⟩ : W)} : Set W))
        have h2 : Module.finrank ℝ (Submodule.span ℝ ({(⟨p₀, hp₀.1⟩ : W), (⟨q₀, hq₀.1⟩ : W)} : Set W)) ≤ 2 := by
          classical
          have : ({(⟨p₀, hp₀.1⟩ : W), (⟨q₀, hq₀.1⟩ : W)} : Set W) = (({⟨p₀, hp₀.1⟩, ⟨q₀, hq₀.1⟩} : Finset W) : Set W) := by simp
          rw [this]; exact (finrank_span_le_card _).trans (by simpa using Finset.card_le_two (a := (⟨p₀, hp₀.1⟩ : W)) (b := ⟨q₀, hq₀.1⟩))
        dsimp only [L2]; omega
      have hne : L2 ≠ ⊥ := fun h => by rw [h, finrank_bot] at hdim2; omega
      obtain ⟨⟨v, hvW⟩, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
      have hpv : ⟪p₀, v⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hvL ⟨p₀, hp₀.1⟩ (Submodule.subset_span (Set.mem_insert _ _))
      have hqv : ⟪q₀, v⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hvL ⟨q₀, hq₀.1⟩ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      exact ⟨‖v‖⁻¹ • v, ⟨W.smul_mem _ hvW, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hvne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]⟩,
        by rw [inner_smul_right, hpv, mul_zero], by rw [inner_smul_right, hqv, mul_zero]⟩
    obtain ⟨q₂, hq₂, hq₂_p0, hq₂_q0⟩ := hex_q2
    have hq₁_agree : σP q₁ = σN q₁ := by
      by_cases hsign : 0 ≤ ⟪q₀, q₁⟫
      · exact heq_arc hq₀ hq₀_orth hq₁_eq.1 hq₁_eq.2 hsign hagree_q0.symm
      · by_cases hsign2 : 0 ≤ ⟪q₂, q₁⟫
        · exact heq_arc hq₂ hq₂_p0 hq₁_eq.1 hq₁_eq.2 hsign2
            (heq_arc hq₀ hq₀_orth hq₂ hq₂_p0 (by linarith [hq₂_q0]) hagree_q0.symm)
        · exact heq_arc ⟨W.neg_mem hq₂.1, by rw [norm_neg, hq₂.2]⟩ (by rw [inner_neg_right, hq₂_p0, neg_zero])
            hq₁_eq.1 hq₁_eq.2 (by rw [inner_neg_left]; linarith)
            (heq_arc hq₀ hq₀_orth ⟨W.neg_mem hq₂.1, by rw [norm_neg, hq₂.2]⟩ (by rw [inner_neg_right, hq₂_p0, neg_zero])
              (by rw [inner_neg_right, hq₂_q0, neg_zero]) hagree_q0.symm)
    have hproj_cont : ContinuousOn proj (Icc (0 : ℝ) 1) := by
      have hlin : Continuous (fun t : ℝ => w - (t * ⟪p₀, w⟫) • p₀) :=
        continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)
      exact ((hlin.norm.continuousOn.inv₀ fun t ht => by linarith [(hproj_norm t ht).1]).smul hlin.continuousOn)
    exact hband_path (fun t => proj (1 - t)) (by simp [q₁]) (by dsimp only [proj]; simp [hw.2])
      (fun t ht => (hproj_norm (1 - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩).2)
      (hproj_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht => ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩)
      hq₁_agree
  let σ : V → E := fun w => if 0 ≤ ⟪p₀, w⟫ then σP w else σN w
  have hσ_eq_pos : ∀ w ∈ S_W, -(1 / 4 : ℝ) ≤ ⟪p₀, w⟫ → σ w = σP w := fun w hw hlo => by
    dsimp only [σ]; split_ifs with h
    · rfl
    · exact (hagree_band w hw hlo (by linarith)).symm
  have hσ_eq_neg : ∀ w ∈ S_W, ⟪p₀, w⟫ ≤ 1 / 4 → σ w = σN w := fun w hw hhi => by
    dsimp only [σ]; split_ifs with h
    · exact hagree_band w hw (by linarith) hhi
    · rfl
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [hσ_eq_pos p₀ hp₀ (by rw [real_inner_self_eq_norm_sq, hp₀.2]; norm_num), hσP0]
  · intro w hw hwn; dsimp only [σ]; split_ifs with h
    · exact hσPπ w hw hwn (by linarith)
    · exact hσNπ w hw hwn (by rw [inner_neg_left]; linarith)
  · intro w₁ hw1 hwn1 w₂ hw2 hwn2 hd
    have hdiff : |⟪p₀, w₂⟫ - ⟪p₀, w₁⟫| ≤ η := by
      rw [← inner_sub_right]
      calc |⟪p₀, w₂ - w₁⟫| ≤ ‖p₀‖ * ‖w₂ - w₁‖ := abs_real_inner_le_norm _ _
        _ = dist w₂ w₁ := by rw [hp₀.2, one_mul, dist_eq_norm]
        _ ≤ η := hd.le
    by_cases h1 : 0 ≤ ⟪p₀, w₁⟫
    · have h2 : -(1 / 4 : ℝ) ≤ ⟪p₀, w₂⟫ := by linarith [(abs_le.mp hdiff).1, hη_16]
      rw [hσ_eq_pos w₁ ⟨hw1, hwn1⟩ (by linarith), hσ_eq_pos w₂ ⟨hw2, hwn2⟩ h2]
      exact hσPlift w₁ hw1 hwn1 (by linarith) w₂ hw2 hwn2 h2 hd
    · push Not at h1
      have h2 : ⟪p₀, w₂⟫ ≤ 1 / 4 := by linarith [(abs_le.mp hdiff).2, hη_16]
      rw [hσ_eq_neg w₁ ⟨hw1, hwn1⟩ (by linarith), hσ_eq_neg w₂ ⟨hw2, hwn2⟩ h2]
      exact hσNlift w₁ hw1 hwn1 (by rw [inner_neg_left]; linarith) w₂ hw2 hwn2 (by rw [inner_neg_left]; linarith) hd

/- #### Section 6B: Belt Group `Γ`, Face Complex, and Facet-Step Component `CompRel` -/

/-- Bundled centered parallelohedron data in `ℝ^{k+2}` with centrally symmetric facets. -/
structure CentPara (k : ℕ) where
  S : Finset (EuclideanSpace ℝ (Fin (k + 2)))
  hS_symm : ∀ s ∈ S, -s ∈ S
  h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set _))
  b : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2)))
  hcov : ∀ x, ∃ v ∈ lattice b, x - v ∈ convexHull ℝ (S : Set _)
  hdisj : ∀ v ∈ lattice b, ∀ w ∈ lattice b, v ≠ w →
    Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set _)))
             ((fun x => w + x) '' interior (convexHull ℝ (S : Set _)))
  c : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))
  v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))
  hc_rel : ∀ u ∈ facetNormals S, c u ∈ relintFacet S u
  hv_eq : ∀ u ∈ facetNormals S, v u = 2 • c u
  hv_symm : ∀ u ∈ facetNormals S, ∀ x ∈ facet (convexHull ℝ (S : Set _)) u,
    v u - x ∈ facet (convexHull ℝ (S : Set _)) u
  hv_neg : ∀ u ∈ facetNormals S, v (-u) = -v u
  hv_inn : ∀ u ∈ facetNormals S, ⟪u, v u⟫ = 2
  hfacet_shift : ∀ u ∈ facetNormals S, ∀ x,
    x ∈ facet (convexHull ℝ (S : Set _)) u ↔ x - v u ∈ facet (convexHull ℝ (S : Set _)) (-u)
  hrelint_shift : ∀ u ∈ facetNormals S, ∀ x,
    x ∈ relintFacet S u ↔ x - v u ∈ relintFacet S (-u)

namespace CentPara

variable {k : ℕ} (CP : CentPara k)

noncomputable abbrev P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (CP.S : Set _)
noncomputable abbrev H : Finset (EuclideanSpace ℝ (Fin (k + 2))) := facetNormals CP.S

lemma neg_mem_H {u : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ CP.H) : -u ∈ CP.H :=
  (neg_mem_facetNormals_of_symm CP.hS_symm).mpr hu

lemma P_compact : IsCompact CP.P := CP.S.finite_toSet.isCompact_convexHull ℝ
lemma P_convex : Convex ℝ CP.P := convex_convexHull ℝ _

lemma P_symm {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ CP.P) : -x ∈ CP.P := by
  rw [mem_convexHull_iff_facetNormals CP.h0] at hx ⊢
  intro u hu; simpa [inner_neg_left, inner_neg_right] using hx (-u) (CP.neg_mem_H hu)

/-- Defining relations of the belt group `Γ`: opposite pairs `u + (-u) = 0` and all triples
`u₁ - u₂ + u₃ = 0` whose facet shifts satisfy `v u₁ - v u₂ + v u₃ = 0`. -/
def beltRelSet : Set (↥CP.H → ℤ) :=
  { f | ∃ u : ↥CP.H, f = Pi.single u (1 : ℤ) + Pi.single ⟨-u.1, CP.neg_mem_H u.2⟩ (1 : ℤ) } ∪
  { f | ∃ u₁ u₂ u₃ : ↥CP.H, CP.v u₁.1 - CP.v u₂.1 + CP.v u₃.1 = 0 ∧
      f = Pi.single u₁ (1 : ℤ) - Pi.single u₂ (1 : ℤ) + Pi.single u₃ (1 : ℤ) }

def beltRelSubgroup : AddSubgroup (↥CP.H → ℤ) := AddSubgroup.closure CP.beltRelSet

/-- The abelian belt group `Γ` generated by facet normals modulo opposite and 6-belt relations. -/
abbrev Γ : Type := (↥CP.H → ℤ) ⧸ CP.beltRelSubgroup

/-- The generator `[u] ∈ Γ` for a facet normal `u ∈ CP.H` (and `0` outside `CP.H`). -/
noncomputable def gen (u : EuclideanSpace ℝ (Fin (k + 2))) : CP.Γ :=
  if hu : u ∈ CP.H then QuotientAddGroup.mk (Pi.single ⟨u, hu⟩ (1 : ℤ)) else 0

lemma gen_neg {u : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ CP.H) : CP.gen (-u) = -CP.gen u := by
  have hnu := CP.neg_mem_H hu
  dsimp only [gen]; rw [dif_pos hnu, dif_pos hu]
  rw [eq_neg_iff_add_eq_zero, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl ⟨⟨u, hu⟩, add_comm _ _⟩)

lemma gen_six {u₁ u₂ u₃ : EuclideanSpace ℝ (Fin (k + 2))} (h1 : u₁ ∈ CP.H) (h2 : u₂ ∈ CP.H)
    (h3 : u₃ ∈ CP.H) (hv : CP.v u₁ - CP.v u₂ + CP.v u₃ = 0) :
    CP.gen u₁ - CP.gen u₂ + CP.gen u₃ = 0 := by
  dsimp only [gen]; rw [dif_pos h1, dif_pos h2, dif_pos h3]
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩, ⟨u₃, h3⟩, hv, rfl⟩)

/-- Canonical homomorphism `φ : Γ →+ ℝ^{k+2}` sending `gen u ↦ v u`. -/
noncomputable def φ : CP.Γ →+ EuclideanSpace ℝ (Fin (k + 2)) :=
  QuotientAddGroup.lift CP.beltRelSubgroup
    { toFun := fun f => ∑ u ∈ CP.H.attach, (f u : ℤ) • CP.v u.1
      map_zero' := Finset.sum_eq_zero fun _ _ => zero_smul ℤ _
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
    (by
      intro f hf
      have hs : ∀ w : ↥CP.H, ∑ x ∈ CP.H.attach, (Pi.single (M := fun _ => ℤ) w (1 : ℤ) x : ℤ) • CP.v x.1 = CP.v w.1 := fun w => by
        rw [Finset.sum_eq_single w]
        · simp
        · intro b _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_attach _ w)).elim
      refine AddSubgroup.closure_induction ?_
        (Finset.sum_eq_zero fun _ _ => zero_smul ℤ _)
        (fun x y _ _ hx hy => by
          change (∑ u ∈ CP.H.attach, ((x + y) u : ℤ) • CP.v u.1) = 0
          simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
          change (∑ u ∈ CP.H.attach, (x u : ℤ) • CP.v u.1) = 0 at hx
          change (∑ u ∈ CP.H.attach, (y u : ℤ) • CP.v u.1) = 0 at hy
          rw [hx, hy, add_zero])
        (fun x _ hx => by
          change (∑ u ∈ CP.H.attach, ((-x) u : ℤ) • CP.v u.1) = 0
          simp only [Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib]
          change (∑ u ∈ CP.H.attach, (x u : ℤ) • CP.v u.1) = 0 at hx
          rw [hx, neg_zero]) hf
      rintro g (⟨u, rfl⟩ | ⟨u₁, u₂, u₃, hv, rfl⟩)
      · change (∑ x ∈ CP.H.attach, ((Pi.single (M := fun _ => ℤ) u (1 : ℤ) +
          Pi.single (M := fun _ => ℤ) (⟨-u.1, CP.neg_mem_H u.2⟩ : ↥CP.H) (1 : ℤ)) x : ℤ) • CP.v x.1) = 0
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
        rw [hs u, hs ⟨-u.1, CP.neg_mem_H u.2⟩, CP.hv_neg u.1 u.2, add_neg_cancel]
      · change (∑ x ∈ CP.H.attach, ((Pi.single (M := fun _ => ℤ) u₁ (1 : ℤ) -
          Pi.single (M := fun _ => ℤ) u₂ (1 : ℤ) + Pi.single (M := fun _ => ℤ) u₃ (1 : ℤ)) x : ℤ) • CP.v x.1) = 0
        simp only [Pi.add_apply, Pi.sub_apply, add_zsmul, sub_zsmul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [hs u₁, hs u₂, hs u₃, ← sub_eq_add_neg, hv])

lemma φ_gen {u : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ CP.H) : CP.φ (CP.gen u) = CP.v u := by
  dsimp only [gen, φ]; rw [dif_pos hu, QuotientAddGroup.lift_mk]
  change ∑ x ∈ CP.H.attach, (Pi.single (M := fun _ => ℤ) (⟨u, hu⟩ : ↥CP.H) (1 : ℤ) x : ℤ) • CP.v x.1 = CP.v u
  rw [Finset.sum_eq_single ⟨u, hu⟩]
  · simp
  · intro b _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_attach _ _)).elim

lemma mem_span_gen (γ : CP.Γ) :
    γ ∈ AddSubgroup.closure (Set.range (fun u : ↥CP.H => CP.gen u.1)) := by
  refine QuotientAddGroup.induction_on γ fun f => ?_
  have hf : f = ∑ u ∈ CP.H.attach, f u • Pi.single u (1 : ℤ) := by
    ext x; rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp
    · intro b _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact (h (Finset.mem_attach _ x)).elim
  rw [hf]
  have hsum : (QuotientAddGroup.mk (∑ u ∈ CP.H.attach, f u • Pi.single u (1 : ℤ)) : CP.Γ) =
      ∑ u ∈ CP.H.attach, f u • CP.gen u.1 := by
    rw [show (QuotientAddGroup.mk : (↥CP.H → ℤ) → CP.Γ) = QuotientAddGroup.mk' CP.beltRelSubgroup from rfl,
      map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_zsmul]; congr 1; dsimp only [gen]; rw [dif_pos u.2]; rfl
  rw [hsum]
  exact AddSubgroup.sum_mem _ fun u _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨u, rfl⟩)) _

/-- Face predicates, cones, and facet-shift maps on the polytope `CP.P`. -/
def IsFace (A : Finset (EuclideanSpace ℝ (Fin (k + 2)))) : Prop :=
  ∃ x ∈ CP.P, activeNormals CP.S x = A

def relintFace (A : Finset (EuclideanSpace ℝ (Fin (k + 2)))) : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
  { x | x ∈ CP.P ∧ activeNormals CP.S x = A }

def face (A : Finset (EuclideanSpace ℝ (Fin (k + 2)))) : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
  { x | x ∈ CP.P ∧ A ⊆ activeNormals CP.S x }

def cone {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  { w | ∀ u ∈ A, ⟪u, w⟫ ≤ 0 }

def intCone {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  { w | ∀ u ∈ A, ⟪u, w⟫ < 0 }

noncomputable def activeAt {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : Finset (EuclideanSpace ℝ (Fin d)) :=
  by classical exact A.filter (fun u => ⟪u, w⟫ = 0)

def faceSpan {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (A : Set _)

noncomputable def codim {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  Module.finrank ℝ (faceSpan A)

lemma isFace_subset_H {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A) : A ⊆ CP.H := by
  obtain ⟨x, _, rfl⟩ := hA; intro u hu; exact (mem_activeNormals.mp hu).1

lemma isFace_intCone_nonempty {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A) :
    (intCone A).Nonempty := by
  obtain ⟨x, _, rfl⟩ := hA
  refine ⟨-x, fun u hu => ?_⟩
  rw [inner_neg_right, (mem_activeNormals.mp hu).2]; norm_num

lemma exists_relint_pert {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ CP.relintFace A) :
    ∃ r > 0, ∀ w, ‖w‖ < r →
      (x + w ∈ CP.P ↔ w ∈ cone A) ∧
      (x + w ∈ CP.P → activeNormals CP.S (x + w) = activeAt A w) := by
  classical
  let M : ℝ := (∑ u ∈ CP.H, ‖u‖) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _) one_pos
  have hex : ∃ δ > 0, ∀ u ∈ CP.H, u ∉ A → ⟪u, x⟫ ≤ 1 - δ := by
    let F := CP.H.filter (fun u => u ∉ A)
    by_cases hF : F.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := F.exists_min_image (fun u => 1 - ⟪u, x⟫) hF
      have hu₀H : u₀ ∈ CP.H := (Finset.mem_filter.mp hu₀).1
      have hu₀A : u₀ ∉ A := (Finset.mem_filter.mp hu₀).2
      have hlt : ⟪u₀, x⟫ < 1 := lt_of_le_of_ne ((mem_convexHull_iff_facetNormals CP.h0 x).mp hx.1 u₀ hu₀H) fun heq =>
        hu₀A (by rw [← hx.2]; exact mem_activeNormals.mpr ⟨hu₀H, heq⟩)
      exact ⟨1 - ⟪u₀, x⟫, sub_pos.mpr hlt, fun u hu huA => by
        have := hmin u (Finset.mem_filter.mpr ⟨hu, huA⟩); linarith⟩
    · exact ⟨1, one_pos, fun u hu huA => (hF ⟨u, Finset.mem_filter.mpr ⟨hu, huA⟩⟩).elim⟩
  obtain ⟨δ, hδ, hgap⟩ := hex
  refine ⟨δ / M, div_pos hδ hM, fun w hw => ?_⟩
  have hinact : ∀ u ∈ CP.H, u ∉ A → ⟪u, x + w⟫ < 1 := fun u hu huA => by
    rw [inner_add_right]
    have h1 : ⟪u, x⟫ ≤ 1 - δ := hgap u hu huA
    have h2 : ⟪u, w⟫ ≤ ‖u‖ * ‖w‖ := (le_abs_self _).trans (abs_real_inner_le_norm u w)
    have h3 : ‖u‖ ≤ M := le_trans (Finset.single_le_sum (f := fun u => ‖u‖) (fun _ _ => norm_nonneg _) hu) (by linarith)
    have h4 : ‖u‖ * ‖w‖ < δ := by
      calc ‖u‖ * ‖w‖ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ < M * (δ / M) := mul_lt_mul_of_pos_left hw hM
        _ = δ := mul_div_cancel₀ δ hM.ne'
    linarith
  have hact_eq : ∀ u ∈ A, ⟪u, x⟫ = 1 := fun u hu => (mem_activeNormals.mp (by rw [hx.2]; exact hu)).2
  constructor
  · rw [mem_convexHull_iff_facetNormals CP.h0]
    constructor
    · intro hP u hu; have h := hP u (CP.isFace_subset_H ⟨x, hx⟩ hu)
      rw [inner_add_right, hact_eq u hu] at h; linarith
    · intro hcone u hu
      by_cases huA : u ∈ A
      · rw [inner_add_right, hact_eq u huA]; linarith [hcone u huA]
      · exact (hinact u hu huA).le
  · intro hP; ext u
    have hmem : u ∈ activeAt A w ↔ u ∈ A ∧ ⟪u, w⟫ = 0 := by
      dsimp only [activeAt]; rw [Finset.mem_filter]
    rw [mem_activeNormals, hmem]
    constructor
    · rintro ⟨huH, heq⟩
      by_cases huA : u ∈ A
      · rw [inner_add_right, hact_eq u huA] at heq; exact ⟨huA, by linarith⟩
      · linarith [hinact u huH huA]
    · rintro ⟨huA, h0'⟩
      refine ⟨CP.isFace_subset_H ⟨x, hx⟩ huA, ?_⟩
      rw [inner_add_right, hact_eq u huA, h0', add_zero]

lemma activeAt_isFace {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    {w : EuclideanSpace ℝ (Fin (k + 2))} (hw : w ∈ cone A) : CP.IsFace (activeAt A w) := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨r, hr, hpert⟩ := CP.exists_relint_pert hx
  let t : ℝ := r / (2 * (‖w‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have htw_norm : ‖t • w‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, show t * ‖w‖ = r * (‖w‖ / (2 * (‖w‖ + 1))) by dsimp only [t]; ring]
    have hlt : ‖w‖ / (2 * (‖w‖ + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [norm_nonneg w]
    nlinarith
  have htw_cone : t • w ∈ cone A := fun u hu => by rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht.le (hw u hu)
  have hmemP : x + t • w ∈ CP.P := (hpert (t • w) htw_norm).1.mpr htw_cone
  refine ⟨x + t • w, hmemP, ?_⟩
  rw [(hpert (t • w) htw_norm).2 hmemP]
  ext u; simp only [activeAt, Finset.mem_filter, inner_smul_right, mul_eq_zero, ht.ne', false_or]

/-- Facet shift on faces: `shiftFace A u` is `activeNormals (x - v u)` for any `x ∈ relintFace A`. -/
noncomputable def shiftFace (A : Finset (EuclideanSpace ℝ (Fin (k + 2))))
    (u : EuclideanSpace ℝ (Fin (k + 2))) : Finset (EuclideanSpace ℝ (Fin (k + 2))) :=
  by classical exact if h : CP.IsFace A then activeNormals CP.S (h.choose - CP.v u) else ∅

lemma shiftFace_spec {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    {x u : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ CP.relintFace A) (hu : u ∈ A) :
    x - CP.v u ∈ CP.relintFace (CP.shiftFace A u) := by
  have hA : CP.IsFace A := ⟨x, hx⟩
  have huH : u ∈ CP.H := CP.isFace_subset_H hA hu
  have hsub : ∀ {y₁ y₂ : EuclideanSpace ℝ (Fin (k + 2))}, y₁ ∈ CP.relintFace A → y₂ ∈ CP.relintFace A →
      activeNormals CP.S (y₁ - CP.v u) ⊆ activeNormals CP.S (y₂ - CP.v u) := by
    intro y₁ y₂ hy1 hy2 w hw
    have hwH := (mem_activeNormals.mp hw).1
    have hw1 := (mem_activeNormals.mp hw).2
    have hy1_F : y₁ ∈ facet CP.P u := ⟨hy1.1, (mem_activeNormals.mp (by rw [hy1.2]; exact hu)).2⟩
    have hy2_F : y₂ ∈ facet CP.P u := ⟨hy2.1, (mem_activeNormals.mp (by rw [hy2.2]; exact hu)).2⟩
    obtain ⟨r, hr, hpert⟩ := CP.exists_relint_pert hy1
    let t : ℝ := r / (2 * (‖y₂ - y₁‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hnorm : ‖t • (y₂ - y₁)‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        show t * ‖y₂ - y₁‖ = r * (‖y₂ - y₁‖ / (2 * (‖y₂ - y₁‖ + 1))) by dsimp only [t]; ring]
      have hlt : ‖y₂ - y₁‖ / (2 * (‖y₂ - y₁‖ + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [norm_nonneg (y₂ - y₁)]
      nlinarith
    have horth : ∀ u' ∈ A, ⟪u', y₂ - y₁⟫ = 0 := fun u' hu' => by
      rw [inner_sub_right, (mem_activeNormals.mp (by rw [hy2.2]; exact hu')).2,
        (mem_activeNormals.mp (by rw [hy1.2]; exact hu')).2, sub_self]
    have hp : y₁ + t • (y₂ - y₁) ∈ facet CP.P u :=
      ⟨(hpert _ hnorm).1.mpr (fun u' hu' => by rw [inner_smul_right, horth u' hu', mul_zero]),
       by rw [inner_add_right, inner_smul_right, hy1_F.2, horth u hu, mul_zero, add_zero]⟩
    have hm : y₁ + (-t) • (y₂ - y₁) ∈ facet CP.P u :=
      ⟨(hpert _ (by rwa [neg_smul, norm_neg])).1.mpr (fun u' hu' => by rw [inner_smul_right, horth u' hu', mul_zero]),
       by rw [inner_add_right, inner_smul_right, hy1_F.2, horth u hu, mul_zero, add_zero]⟩
    have hp' := ((CP.hfacet_shift u huH _).mp hp).1
    have hm' := ((CP.hfacet_shift u huH _).mp hm).1
    have hle_p := (mem_convexHull_iff_facetNormals CP.h0 _).mp hp' w hwH
    have hle_m := (mem_convexHull_iff_facetNormals CP.h0 _).mp hm' w hwH
    rw [show y₁ + t • (y₂ - y₁) - CP.v u = (y₁ - CP.v u) + t • (y₂ - y₁) by abel, inner_add_right, inner_smul_right, hw1] at hle_p
    rw [show y₁ + (-t) • (y₂ - y₁) - CP.v u = (y₁ - CP.v u) - t • (y₂ - y₁) by module, inner_sub_right, inner_smul_right, hw1] at hle_m
    have hw_zero : ⟪w, y₂ - y₁⟫ = 0 := by nlinarith
    refine mem_activeNormals.mpr ⟨hwH, ?_⟩
    rw [show y₂ - CP.v u = (y₁ - CP.v u) + (y₂ - y₁) by abel, inner_add_right, hw1, hw_zero, add_zero]
  have hxF : x ∈ facet CP.P u := ⟨hx.1, (mem_activeNormals.mp (by rw [hx.2]; exact hu)).2⟩
  refine ⟨((CP.hfacet_shift u huH x).mp hxF).1, ?_⟩
  dsimp only [shiftFace]; rw [dif_pos hA]
  exact Finset.Subset.antisymm (hsub hx hA.choose_spec) (hsub hA.choose_spec hx)

lemma shiftFace_isFace {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {u : EuclideanSpace ℝ (Fin (k + 2))}
    (hA : CP.IsFace A) (hu : u ∈ A) : CP.IsFace (CP.shiftFace A u) := by
  obtain ⟨x, hx⟩ := hA; exact ⟨x - CP.v u, CP.shiftFace_spec hx hu⟩

lemma neg_mem_shiftFace {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {u : EuclideanSpace ℝ (Fin (k + 2))}
    (hA : CP.IsFace A) (hu : u ∈ A) : -u ∈ CP.shiftFace A u := by
  obtain ⟨x, hx⟩ := hA
  have hspec := CP.shiftFace_spec hx hu
  have huH := CP.isFace_subset_H ⟨x, hx⟩ hu
  have hxF : x ∈ facet CP.P u := ⟨hx.1, (mem_activeNormals.mp (by rw [hx.2]; exact hu)).2⟩
  have hnu := (CP.hfacet_shift u huH x).mp hxF
  rw [← hspec.2]; exact mem_activeNormals.mpr ⟨CP.neg_mem_H huH, hnu.2⟩

lemma shiftFace_invol {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {u : EuclideanSpace ℝ (Fin (k + 2))}
    (hA : CP.IsFace A) (hu : u ∈ A) : CP.shiftFace (CP.shiftFace A u) (-u) = A := by
  obtain ⟨x, hx⟩ := hA
  have huH := CP.isFace_subset_H ⟨x, hx⟩ hu
  have h1 := CP.shiftFace_spec hx hu
  have h2 := CP.shiftFace_spec h1 (CP.neg_mem_shiftFace ⟨x, hx⟩ hu)
  rw [CP.hv_neg u huH, sub_neg_eq_add, sub_add_cancel] at h2
  exact h2.2.symm.trans hx.2

lemma face_shift {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {u : EuclideanSpace ℝ (Fin (k + 2))}
    (hA : CP.IsFace A) (hu : u ∈ A) {z : EuclideanSpace ℝ (Fin (k + 2))} (hz : z ∈ CP.face A) :
    z - CP.v u ∈ CP.face (CP.shiftFace A u) := by
  obtain ⟨x, hx⟩ := hA
  have huH := CP.isFace_subset_H ⟨x, hx⟩ hu
  have hzF : z ∈ facet CP.P u := ⟨hz.1, (mem_activeNormals.mp (hz.2 hu)).2⟩
  refine ⟨((CP.hfacet_shift u huH z).mp hzF).1, fun w hw => ?_⟩
  have hwH : w ∈ CP.H := CP.isFace_subset_H (CP.shiftFace_isFace ⟨x, hx⟩ hu) hw
  refine mem_activeNormals.mpr ⟨hwH, ?_⟩
  have hle : ⟪w, z - CP.v u⟫ ≤ 1 := (mem_convexHull_iff_facetNormals CP.h0 _).mp ((CP.hfacet_shift u huH z).mp hzF).1 w hwH
  have hge : 1 ≤ ⟪w, z - CP.v u⟫ := by
    by_contra hlt; push Not at hlt
    have h1 := CP.shiftFace_spec hx hu
    have hwx : ⟪w, x - CP.v u⟫ = 1 := (mem_activeNormals.mp (by rw [h1.2]; exact hw)).2
    have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • z ∈ CP.relintFace A := by
      refine ⟨CP.P_convex hx.1 hz.1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
      ext u'; simp only [mem_activeNormals]
      constructor
      · rintro ⟨hu'H, heq⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right] at heq
        have hx' := (mem_convexHull_iff_facetNormals CP.h0 x).mp hx.1 u' hu'H
        have hz' := (mem_convexHull_iff_facetNormals CP.h0 z).mp hz.1 u' hu'H
        have hxeq : ⟪u', x⟫ = 1 := by linarith
        rw [← hx.2]; exact mem_activeNormals.mpr ⟨hu'H, hxeq⟩
      · intro hu'A
        refine ⟨CP.isFace_subset_H ⟨x, hx⟩ hu'A, ?_⟩
        rw [inner_add_right, inner_smul_right, inner_smul_right,
          (mem_activeNormals.mp (by rw [hx.2]; exact hu'A)).2, (mem_activeNormals.mp (hz.2 hu'A)).2]; ring
    have hmid_sh := CP.shiftFace_spec hmid hu
    have hwmid : ⟪w, ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • z) - CP.v u⟫ = 1 :=
      (mem_activeNormals.mp (by rw [hmid_sh.2]; exact hw)).2
    rw [show ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • z) - CP.v u = (2⁻¹ : ℝ) • (x - CP.v u) + (2⁻¹ : ℝ) • (z - CP.v u) by module,
      inner_add_right, inner_smul_right, inner_smul_right, hwx] at hwmid
    linarith
  exact le_antisymm hle hge

lemma faceSpan_shiftFace {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {u : EuclideanSpace ℝ (Fin (k + 2))}
    (hA : CP.IsFace A) (hu : u ∈ A) : faceSpan (CP.shiftFace A u) = faceSpan A := by
  have hsub : ∀ {B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {w : EuclideanSpace ℝ (Fin (k + 2))},
      CP.IsFace B → w ∈ B → (faceSpan B)ᗮ ≤ (faceSpan (CP.shiftFace B w))ᗮ := by
    intro B w hB hw y hy
    obtain ⟨x, hx⟩ := hB
    obtain ⟨r, hr, hpert⟩ := CP.exists_relint_pert hx
    let t : ℝ := r / (2 * (‖y‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have hnorm : ‖t • y‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        show t * ‖y‖ = r * (‖y‖ / (2 * (‖y‖ + 1))) by dsimp only [t]; ring]
      have hlt : ‖y‖ / (2 * (‖y‖ + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [norm_nonneg y]
      nlinarith
    have hyB : ∀ u' ∈ B, ⟪u', y⟫ = 0 := fun u' hu' =>
      (Submodule.mem_orthogonal _ _).mp hy u' (Submodule.subset_span hu')
    have hp : x + t • y ∈ CP.relintFace B := by
      have hP : x + t • y ∈ CP.P := (hpert _ hnorm).1.mpr (fun u' hu' => by rw [inner_smul_right, hyB u' hu', mul_zero])
      refine ⟨hP, ?_⟩
      rw [(hpert _ hnorm).2 hP]
      ext u'; simp only [activeAt, Finset.mem_filter, inner_smul_right, mul_eq_zero]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inr (hyB u' h)⟩⟩
    have h1 := CP.shiftFace_spec hx hw
    have h2 := CP.shiftFace_spec hp hw
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction (fun u' hu' => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun a b _ hb => by rw [real_inner_smul_left, hb, mul_zero]) hz
    have e1 := (mem_activeNormals.mp (by rw [h1.2]; exact hu')).2
    have e2 := (mem_activeNormals.mp (by rw [h2.2]; exact hu')).2
    rw [show x + t • y - CP.v w = (x - CP.v w) + t • y by abel, inner_add_right, inner_smul_right, e1] at e2
    exact (mul_eq_zero.mp (by linarith : t * ⟪u', y⟫ = 0)).resolve_left ht.ne'
  have heq_orth : (faceSpan (CP.shiftFace A u))ᗮ = (faceSpan A)ᗮ := by
    refine le_antisymm ?_ (hsub hA hu)
    have h2 := hsub (CP.shiftFace_isFace hA hu) (CP.neg_mem_shiftFace hA hu)
    rwa [CP.shiftFace_invol hA hu] at h2
  have := congr_arg Submodule.orthogonal heq_orth
  rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at this

lemma shiftFace_activeAt {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    {w u : EuclideanSpace ℝ (Fin (k + 2))} (hw : w ∈ cone A) (hu : u ∈ activeAt A w) :
    w ∈ cone (CP.shiftFace A u) ∧ activeAt (CP.shiftFace A u) w = CP.shiftFace (activeAt A w) u := by
  classical
  have huA : u ∈ A := (Finset.mem_filter.mp hu).1
  obtain ⟨x, hx⟩ := hA
  have hx' := CP.shiftFace_spec hx huA
  obtain ⟨r1, hr1, hpert1⟩ := CP.exists_relint_pert hx
  obtain ⟨r2, hr2, hpert2⟩ := CP.exists_relint_pert hx'
  let r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  let t : ℝ := r / (2 * (‖w‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hnorm : ‖t • w‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      show t * ‖w‖ = r * (‖w‖ / (2 * (‖w‖ + 1))) by dsimp only [t]; ring]
    have hlt : ‖w‖ / (2 * (‖w‖ + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith [norm_nonneg w]
    nlinarith
  have htw_cone : t • w ∈ cone A := fun u' hu' => by rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos ht.le (hw u' hu')
  have hmemP : x + t • w ∈ CP.P := (hpert1 _ (lt_of_lt_of_le hnorm (min_le_left _ _))).1.mpr htw_cone
  have hact1 : activeNormals CP.S (x + t • w) = activeAt A w := by
    rw [(hpert1 _ (lt_of_lt_of_le hnorm (min_le_left _ _))).2 hmemP]
    ext u'; simp only [activeAt, Finset.mem_filter, inner_smul_right, mul_eq_zero, ht.ne', false_or]
  have hrel1 : x + t • w ∈ CP.relintFace (activeAt A w) := ⟨hmemP, hact1⟩
  have hsh := CP.shiftFace_spec hrel1 hu
  have hmemP' : (x - CP.v u) + t • w ∈ CP.P := by
    rw [show (x - CP.v u) + t • w = x + t • w - CP.v u by abel]; exact hsh.1
  have htw_cone' : t • w ∈ cone (CP.shiftFace A u) :=
    (hpert2 _ (lt_of_lt_of_le hnorm (min_le_right _ _))).1.mp hmemP'
  refine ⟨fun u' hu' => ?_, ?_⟩
  · have := htw_cone' u' hu'; rw [inner_smul_right] at this
    exact nonpos_of_mul_nonpos_right this ht
  · have hact2 := (hpert2 _ (lt_of_lt_of_le hnorm (min_le_right _ _))).2 hmemP'
    rw [show (x - CP.v u) + t • w = x + t • w - CP.v u by abel, hsh.2] at hact2
    rw [hact2]; ext u'; simp only [activeAt, Finset.mem_filter, inner_smul_right, mul_eq_zero, ht.ne', false_or]

/-- The facet-step connected component of a face `A`: `(δ, B)` is reachable from `(0, A)` by
crossing facets containing the face. -/
inductive CompRel (A : Finset (EuclideanSpace ℝ (Fin (k + 2)))) :
    CP.Γ → Finset (EuclideanSpace ℝ (Fin (k + 2))) → Prop
  | base : CompRel A 0 A
  | step {δ B} : CompRel A δ B → ∀ u ∈ B, CompRel A (δ + CP.gen u) (CP.shiftFace B u)

lemma CompRel_relint {A B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ}
    (h : CP.CompRel A δ B) : ∀ x ∈ CP.relintFace A, x - CP.φ δ ∈ CP.relintFace B := by
  induction h with
  | base => intro x hx; simpa using hx
  | @step δ' B' _ u hu ih =>
    intro x hx
    have hx' := ih x hx
    have huH := CP.isFace_subset_H ⟨_, hx'⟩ hu
    rw [map_add, CP.φ_gen huH, show x - (CP.φ δ' + CP.v u) = (x - CP.φ δ') - CP.v u by abel]
    exact CP.shiftFace_spec hx' hu

lemma CompRel_isFace {A B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ}
    (hA : CP.IsFace A) (h : CP.CompRel A δ B) : CP.IsFace B := by
  obtain ⟨x, hx⟩ := hA; exact ⟨_, CP.CompRel_relint h x hx⟩

lemma CompRel_face {A B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ}
    (hA : CP.IsFace A) (h : CP.CompRel A δ B) : ∀ z ∈ CP.face A, z - CP.φ δ ∈ CP.face B := by
  induction h with
  | base => intro z hz; simpa using hz
  | @step δ' B' hprev u hu ih =>
    intro z hz
    have hB' := CP.CompRel_isFace hA hprev
    have huH := CP.isFace_subset_H hB' hu
    rw [map_add, CP.φ_gen huH, show z - (CP.φ δ' + CP.v u) = (z - CP.φ δ') - CP.v u by abel]
    exact CP.face_shift hB' hu (ih z hz)

lemma CompRel_faceSpan {A B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ}
    (hA : CP.IsFace A) (h : CP.CompRel A δ B) : faceSpan B = faceSpan A := by
  induction h with
  | base => rfl
  | @step δ' B' hprev u hu ih =>
    rw [CP.faceSpan_shiftFace (CP.CompRel_isFace hA hprev) hu, ih]

lemma CompRel_trans {A B C : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ₁ δ₂ : CP.Γ}
    (h1 : CP.CompRel A δ₁ B) (h2 : CP.CompRel B δ₂ C) : CP.CompRel A (δ₁ + δ₂) C := by
  induction h2 with
  | base => simpa using h1
  | @step δ' B' _ u hu ih => rw [← add_assoc]; exact CompRel.step ih u hu

lemma CompRel_symm {A B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ}
    (hA : CP.IsFace A) (h : CP.CompRel A δ B) : CP.CompRel B (-δ) A := by
  induction h with
  | base => simpa using CompRel.base
  | @step δ' B' hprev u hu ih =>
    have hB' := CP.CompRel_isFace hA hprev
    have huH := CP.isFace_subset_H hB' hu
    have hstep1 : CP.CompRel (CP.shiftFace B' u) (-CP.gen u) B' := by
      rw [← CP.gen_neg huH]
      have := CompRel.step (CP := CP) (A := CP.shiftFace B' u) CompRel.base (-u) (CP.neg_mem_shiftFace hB' hu)
      simpa [CP.shiftFace_invol hB' hu] using this
    rw [show -(δ' + CP.gen u) = -CP.gen u + -δ' by abel]
    exact CP.CompRel_trans hstep1 ih

lemma CompRel_eq_of_fst_eq {A B₁ B₂ : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ}
    (hA : CP.IsFace A) (h1 : CP.CompRel A δ B₁) (h2 : CP.CompRel A δ B₂) : B₁ = B₂ := by
  obtain ⟨x, hx⟩ := hA
  exact (CP.CompRel_relint h1 x hx).2.symm.trans (CP.CompRel_relint h2 x hx).2

lemma CompRel_lift_activeAt {A C : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ}
    {w : EuclideanSpace ℝ (Fin (k + 2))} (hA : CP.IsFace A) (hw : w ∈ cone A)
    (h : CP.CompRel (activeAt A w) δ C) :
    ∃ B, CP.CompRel A δ B ∧ w ∈ cone B ∧ activeAt B w = C := by
  induction h with
  | base => exact ⟨A, CompRel.base, hw, rfl⟩
  | @step δ' C' _ u hu ih =>
    obtain ⟨B', hB', hwB', hactB'⟩ := ih
    have hB'_face := CP.CompRel_isFace hA hB'
    have huB' : u ∈ activeAt B' w := by rwa [hactB']
    obtain ⟨hw_sh, hact_sh⟩ := CP.shiftFace_activeAt hB'_face hwB' huB'
    refine ⟨CP.shiftFace B' u, CompRel.step hB' u (by classical exact (Finset.mem_filter.mp huB').1),
      hw_sh, ?_⟩
    rw [hact_sh, hactB']

/- #### Section 6C: Star-Tiling Base Cases (`codim ≤ 2`) and Cone-Boundary Gluing -/

/-- A face `A` is star-tiled if its facet-step component `CompRel A` is finite and its cones
tile `ℝ^{k+2}` with pairwise disjoint open interiors. -/
def IsStarTiled (A : Finset (EuclideanSpace ℝ (Fin (k + 2)))) : Prop :=
  ({ p : CP.Γ × Finset (EuclideanSpace ℝ (Fin (k + 2))) | CP.CompRel A p.1 p.2 }).Finite ∧
  (∀ w : EuclideanSpace ℝ (Fin (k + 2)), ∃ δ B, CP.CompRel A δ B ∧ w ∈ cone B) ∧
  (∀ δ₁ B₁ δ₂ B₂, CP.CompRel A δ₁ B₁ → CP.CompRel A δ₂ B₂ →
    (intCone B₁ ∩ intCone B₂).Nonempty → δ₁ = δ₂ ∧ B₁ = B₂)

/-- Cone-boundary gluing: if `w ∈ cone B₁ ∩ cone B₂` for two members of a star-tiled face `A`
and `activeAt B₁ w` is star-tiled, then `(δ₂ - δ₁, activeAt B₂ w) ∈ CompRel (activeAt B₁ w)`. -/
lemma mem_comp_of_cone_inter {A B₁ B₂ : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ₁ δ₂ : CP.Γ}
    {w : EuclideanSpace ℝ (Fin (k + 2))} (hA : CP.IsFace A) (hAt : CP.IsStarTiled A)
    (h1 : CP.CompRel A δ₁ B₁) (h2 : CP.CompRel A δ₂ B₂)
    (hw1 : w ∈ cone B₁) (hw2 : w ∈ cone B₂)
    (hsub_t : CP.IsStarTiled (activeAt B₁ w)) :
    CP.CompRel (activeAt B₁ w) (δ₂ - δ₁) (activeAt B₂ w) := by
  classical
  have hB1 : CP.IsFace B₁ := CP.CompRel_isFace hA h1
  have hB2 : CP.IsFace B₂ := CP.CompRel_isFace hA h2
  have hint_open : IsOpen (intCone B₂) := by
    have heq : intCone B₂ = ⋂ u ∈ B₂, {v | ⟪u, v⟫ < 0} := by ext v; simp [intCone]
    rw [heq]; exact B₂.finite_toSet.isOpen_biInter fun u _ =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hvol_pos : 0 < volume (intCone B₂) := hint_open.measure_pos volume (CP.isFace_intCone_nonempty hB2)
  have hnull : volume (⋃ u ∈ (CP.H : Set _),
      ((Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin (k + 2)))))ᗮ : Set (EuclideanSpace ℝ (Fin (k + 2))))) = 0 := by
    rw [measure_biUnion_null_iff CP.H.countable_toSet]
    intro u hu
    refine Measure.addHaar_submodule volume _ ?_
    intro htop
    have hu0 : u ≠ 0 := facetNormal_ne_zero (Nat.succ_pos _) hu
    have : ⟪u, u⟫ = 0 := (Submodule.mem_orthogonal _ _).mp (by rw [htop]; trivial) u (Submodule.subset_span (mem_singleton u))
    exact hu0 (inner_self_eq_zero.mp this)
  have hex_v0 : ∃ v₀ ∈ intCone B₂, ∀ u ∈ CP.H, ⟪u, v₀⟫ ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : intCone B₂ ⊆ ⋃ u ∈ (CP.H : Set _),
        ((Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin (k + 2)))))ᗮ : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
      intro v hv; obtain ⟨u, hu, h0⟩ := hall v hv
      refine Set.mem_biUnion hu ?_
      change v ∈ (Submodule.span ℝ ({u} : Set _))ᗮ
      rw [Submodule.mem_orthogonal]; intro z hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz; rw [real_inner_smul_left, h0, mul_zero]
    exact hvol_pos.ne' (measure_mono_null hsub hnull)
  obtain ⟨v₀, hv₀_B2, hv₀_gen⟩ := hex_v0
  obtain ⟨δ', C', hC', hv₀_C'⟩ := hsub_t.2.1 v₀
  obtain ⟨B₃, hB₃, hwB₃, hactB₃⟩ := CP.CompRel_lift_activeAt hB1 hw1 hC'
  have hC'_sub : C' ⊆ CP.H := CP.isFace_subset_H (CP.CompRel_isFace (CP.activeAt_isFace hB1 hw1) hC')
  have hv₀_intC' : v₀ ∈ intCone C' := fun u hu => lt_of_le_of_ne (hv₀_C' u hu) (hv₀_gen u (hC'_sub hu))
  have hmem_act3 : ∀ u, u ∈ activeAt B₃ w ↔ u ∈ B₃ ∧ ⟪u, w⟫ = 0 := fun u => by
    dsimp only [activeAt]; rw [Finset.mem_filter]
  have hex_t : ∃ t : ℝ, 0 < t ∧ ∀ u ∈ B₃, ⟪u, w + t • v₀⟫ < 0 := by
    let G := B₃.filter (fun u => u ∉ C')
    by_cases hG : G.Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ := G.exists_min_image (fun u => (-⟪u, w⟫) / (|⟪u, v₀⟫| + 1)) hG
      have hu₀B3 : u₀ ∈ B₃ := (Finset.mem_filter.mp hu₀).1
      have hu₀nC' : u₀ ∉ C' := (Finset.mem_filter.mp hu₀).2
      have hneg : ⟪u₀, w⟫ < 0 := lt_of_le_of_ne (hwB₃ u₀ hu₀B3) fun heq =>
        hu₀nC' (hactB₃ ▸ (hmem_act3 u₀).mpr ⟨hu₀B3, heq⟩)
      let t := ((-⟪u₀, w⟫) / (|⟪u₀, v₀⟫| + 1)) / 2
      have ht : 0 < t := div_pos (div_pos (by linarith) (by positivity)) two_pos
      refine ⟨t, ht, fun u hu => ?_⟩
      rw [inner_add_right, inner_smul_right]
      by_cases huC : u ∈ C'
      · have h0' : ⟪u, w⟫ = 0 := ((hmem_act3 u).mp (hactB₃.symm ▸ huC)).2
        rw [h0', zero_add]; exact mul_neg_of_pos_of_neg ht (hv₀_intC' u huC)
      · have hle := hmin u (Finset.mem_filter.mpr ⟨hu, huC⟩)
        have hpos0 : 0 < (-⟪u₀, w⟫) / (|⟪u₀, v₀⟫| + 1) := div_pos (by linarith) (by positivity)
        have ht_lt : t < (-⟪u, w⟫) / (|⟪u, v₀⟫| + 1) := by dsimp only [t]; linarith
        have h1 : t * (|⟪u, v₀⟫| + 1) < -⟪u, w⟫ := (lt_div_iff₀ (by positivity)).mp ht_lt
        have h2 : t * ⟪u, v₀⟫ ≤ t * |⟪u, v₀⟫| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
        nlinarith
    · refine ⟨1, one_pos, fun u hu => ?_⟩
      have huC : u ∈ C' := by by_contra h'; exact hG ⟨u, Finset.mem_filter.mpr ⟨hu, h'⟩⟩
      have h0' : ⟪u, w⟫ = 0 := ((hmem_act3 u).mp (hactB₃.symm ▸ huC)).2
      rw [inner_add_right, inner_smul_right, h0', zero_add, one_mul]; exact hv₀_intC' u huC
  obtain ⟨t, ht, hwt_B3⟩ := hex_t
  have hwt_B2 : w + t • v₀ ∈ intCone B₂ := fun u hu => by
    rw [inner_add_right, inner_smul_right]
    have h1 := hw2 u hu; have h2 := mul_neg_of_pos_of_neg ht (hv₀_B2 u hu); linarith
  have heq := hAt.2.2 (δ₁ + δ') B₃ δ₂ B₂ (CP.CompRel_trans h1 hB₃) h2 ⟨w + t • v₀, hwt_B3, hwt_B2⟩
  have hδ : δ' = δ₂ - δ₁ := by rw [← heq.1]; abel
  have hC_eq : C' = activeAt B₂ w := by rw [← heq.2, hactB₃]
  rwa [hδ, hC_eq] at hC'

lemma starTiled_codim_zero {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hc : codim A = 0) : CP.IsStarTiled A := by
  have hA_empty : A = ∅ := by
    by_contra hne; obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have htop : faceSpan A = ⊥ := Submodule.finrank_eq_zero.mp hc
    have : u ∈ (⊥ : Submodule ℝ _) := htop ▸ Submodule.subset_span hu
    exact facetNormal_ne_zero (Nat.succ_pos _) (CP.isFace_subset_H hA hu) this
  subst hA_empty
  have hcomp : ∀ δ B, CP.CompRel ∅ δ B → δ = 0 ∧ B = ∅ := fun δ B h => by
    induction h with
    | base => exact ⟨rfl, rfl⟩
    | @step _ _ _ u hu ih => rw [ih.2] at hu; exact (Finset.notMem_empty _ hu).elim
  refine ⟨(Set.finite_singleton ((0 : CP.Γ), (∅ : Finset _))).subset fun p hp =>
      Prod.ext (hcomp p.1 p.2 hp).1 (hcomp p.1 p.2 hp).2,
    fun w => ⟨0, ∅, CompRel.base, fun _ h => (Finset.notMem_empty _ h).elim⟩,
    fun δ₁ B₁ δ₂ B₂ h1 h2 _ =>
      ⟨(hcomp δ₁ B₁ h1).1.trans (hcomp δ₂ B₂ h2).1.symm, (hcomp δ₁ B₁ h1).2.trans (hcomp δ₂ B₂ h2).2.symm⟩⟩

lemma starTiled_codim_one {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hc : codim A = 1) : CP.IsStarTiled A := by
  obtain ⟨x, hx⟩ := hA
  have hne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hbot : faceSpan (∅ : Finset (EuclideanSpace ℝ (Fin (k + 2)))) = ⊥ := by simp [faceSpan]
    rw [codim, hbot, finrank_bot] at hc; omega
  obtain ⟨u, huA⟩ := hne
  have huH : u ∈ CP.H := CP.isFace_subset_H ⟨x, hx⟩ huA
  have hu0 : u ≠ 0 := facetNormal_ne_zero (Nat.succ_pos _) huH
  have hA_eq : A = {u} := by
    ext u'; simp only [Finset.mem_singleton]
    refine ⟨fun hu' => ?_, fun h => h ▸ huA⟩
    have hsp_eq : Submodule.span ℝ ({u} : Set _) = faceSpan A := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.singleton_subset_iff.mpr huA)) ?_
      rw [finrank_span_singleton hu0]; exact hc.symm
    have hu'sp : u' ∈ Submodule.span ℝ ({u} : Set _) := by rw [hsp_eq]; exact Submodule.subset_span hu'
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hu'sp
    have h1 := (mem_activeNormals.mp (by rw [hx.2]; exact huA)).2
    have h2 := (mem_activeNormals.mp (by rw [hx.2]; exact hu')).2
    rw [← ht, real_inner_smul_left, h1, mul_one] at h2
    rw [← ht, h2, one_smul]
  subst hA_eq
  have hx_rel : x ∈ relintFacet CP.S u := by
    refine ⟨hx.1, (mem_activeNormals.mp (by rw [hx.2]; exact Finset.mem_singleton_self u)).2, fun u' hu' hne' => ?_⟩
    exact lt_of_le_of_ne ((mem_convexHull_iff_facetNormals CP.h0 x).mp hx.1 u' hu') fun heq =>
      hne' (Finset.mem_singleton.mp (by rw [← hx.2]; exact mem_activeNormals.mpr ⟨hu', heq⟩))
  have hsh_u : CP.shiftFace {u} u = {-u} := by
    have h1 := CP.shiftFace_spec hx (Finset.mem_singleton_self u)
    have h2 := (CP.hrelint_shift u huH x).mp hx_rel
    rw [← h1.2]; ext w; simp only [mem_activeNormals, Finset.mem_singleton]
    exact ⟨fun ⟨hwH, heq⟩ => by by_contra hne'; linarith [h2.2.2 w hwH hne'],
      fun h => h ▸ ⟨CP.neg_mem_H huH, h2.2.1⟩⟩
  have hsh_nu : CP.shiftFace {-u} (-u) = {u} := by
    have := CP.shiftFace_invol ⟨x, hx⟩ (Finset.mem_singleton_self u); rwa [hsh_u] at this
  have hstep_u : CP.CompRel {u} (CP.gen u) {-u} := by
    have h := CompRel.step (CP := CP) (A := {u}) CompRel.base u (Finset.mem_singleton_self u)
    rwa [zero_add, hsh_u] at h
  have hcomp : ∀ δ B, CP.CompRel {u} δ B → (δ = 0 ∧ B = {u}) ∨ (δ = CP.gen u ∧ B = {-u}) := by
    intro δ B h; induction h with
    | base => exact Or.inl ⟨rfl, rfl⟩
    | @step δ' B' _ w hw ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.mem_singleton.mp hw]; exact Or.inr ⟨zero_add _, hsh_u⟩
      · rw [Finset.mem_singleton.mp hw]; exact Or.inl ⟨by rw [CP.gen_neg huH, add_neg_cancel], hsh_nu⟩
  refine ⟨((Set.finite_singleton (CP.gen u, ({-u} : Finset _))).insert ((0 : CP.Γ), ({u} : Finset _))).subset fun p hp => ?_,
    fun w => ?_, fun δ₁ B₁ δ₂ B₂ h1 h2 ⟨w, hw1, hw2⟩ => ?_⟩
  · rcases hcomp p.1 p.2 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · by_cases hle : ⟪u, w⟫ ≤ 0
    · exact ⟨0, {u}, CompRel.base, fun u' hu' => by rw [Finset.mem_singleton.mp hu']; exact hle⟩
    · exact ⟨CP.gen u, {-u}, hstep_u, fun u' hu' => by rw [Finset.mem_singleton.mp hu', inner_neg_left]; linarith⟩
  · rcases hcomp δ₁ B₁ h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcomp δ₂ B₂ h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · have a := hw1 u (Finset.mem_singleton_self u); have b := hw2 (-u) (Finset.mem_singleton_self (-u))
      rw [inner_neg_left] at b; linarith
    · have a := hw1 (-u) (Finset.mem_singleton_self (-u)); have b := hw2 u (Finset.mem_singleton_self u)
      rw [inner_neg_left] at a; linarith
    · exact ⟨rfl, rfl⟩

lemma starTiled_four_belt {u₁ u₂ x : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁H : u₁ ∈ CP.H) (hu₂H : u₂ ∈ CP.H) (hx : x ∈ CP.relintFace {u₁, u₂})
    (h1 : x - CP.v u₁ ∈ relintRidge CP.S u₂ (-u₁))
    (h2 : x - CP.v u₂ ∈ relintRidge CP.S (-u₂) u₁)
    (h12 : x - (CP.v u₁ + CP.v u₂) ∈ relintRidge CP.S (-u₁) (-u₂)) :
    CP.IsStarTiled {u₁, u₂} := by
  have hact_of_ridge : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))}, a ∈ CP.H → b ∈ CP.H →
      y ∈ relintRidge CP.S a b → activeNormals CP.S y = {a, b} := by
    intro a b y ha hb hy; ext w; simp only [mem_activeNormals, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hwH, heq⟩ => by by_contra h'; push Not at h'; linarith [hy.2.2.2 w hwH h'.1 h'.2],
      fun h => by rcases h with rfl | rfl; exact ⟨ha, hy.2.1⟩; exact ⟨hb, hy.2.2.1⟩⟩
  have hnu₁H := CP.neg_mem_H hu₁H; have hnu₂H := CP.neg_mem_H hu₂H
  have hs1 : CP.shiftFace {u₁, u₂} u₁ = {u₂, -u₁} :=
    (CP.shiftFace_spec hx (Finset.mem_insert_self _ _)).2.symm.trans (hact_of_ridge hu₂H hnu₁H h1)
  have hs2 : CP.shiftFace {u₁, u₂} u₂ = {-u₂, u₁} :=
    (CP.shiftFace_spec hx (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2.symm.trans (hact_of_ridge hnu₂H hu₁H h2)
  have hs12_a : CP.shiftFace {u₂, -u₁} u₂ = {-u₁, -u₂} := by
    have hx1 : x - CP.v u₁ ∈ CP.relintFace {u₂, -u₁} := ⟨h1.1, hact_of_ridge hu₂H hnu₁H h1⟩
    have hsp := CP.shiftFace_spec hx1 (Finset.mem_insert_self _ _)
    rw [show x - CP.v u₁ - CP.v u₂ = x - (CP.v u₁ + CP.v u₂) by abel] at hsp
    exact hsp.2.symm.trans (hact_of_ridge hnu₁H hnu₂H h12)
  have hs12_b : CP.shiftFace {-u₂, u₁} u₁ = {-u₁, -u₂} := by
    have hx2 : x - CP.v u₂ ∈ CP.relintFace {-u₂, u₁} := ⟨h2.1, hact_of_ridge hnu₂H hu₁H h2⟩
    have hsp := CP.shiftFace_spec hx2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [show x - CP.v u₂ - CP.v u₁ = x - (CP.v u₁ + CP.v u₂) by abel] at hsp
    exact hsp.2.symm.trans (hact_of_ridge hnu₁H hnu₂H h12)
  have hi1 : CP.shiftFace {u₂, -u₁} (-u₁) = {u₁, u₂} := by
    have := CP.shiftFace_invol ⟨x, hx⟩ (Finset.mem_insert_self _ _); rwa [hs1] at this
  have hi2 : CP.shiftFace {-u₂, u₁} (-u₂) = {u₁, u₂} := by
    have := CP.shiftFace_invol ⟨x, hx⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); rwa [hs2] at this
  have hi12_a : CP.shiftFace {-u₁, -u₂} (-u₂) = {u₂, -u₁} := by
    have := CP.shiftFace_invol ⟨_, h1.1, hact_of_ridge hu₂H hnu₁H h1⟩ (Finset.mem_insert_self _ _); rwa [hs12_a] at this
  have hi12_b : CP.shiftFace {-u₁, -u₂} (-u₁) = {-u₂, u₁} := by
    have := CP.shiftFace_invol ⟨_, h2.1, hact_of_ridge hnu₂H hu₁H h2⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); rwa [hs12_b] at this
  have hc1 : CP.CompRel {u₁, u₂} (CP.gen u₁) {u₂, -u₁} := by
    have h := CompRel.step (CP := CP) (A := {u₁, u₂}) CompRel.base u₁ (Finset.mem_insert_self _ _)
    rwa [zero_add, hs1] at h
  have hc2 : CP.CompRel {u₁, u₂} (CP.gen u₂) {-u₂, u₁} := by
    have h := CompRel.step (CP := CP) (A := {u₁, u₂}) CompRel.base u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rwa [zero_add, hs2] at h
  have hc12 : CP.CompRel {u₁, u₂} (CP.gen u₁ + CP.gen u₂) {-u₁, -u₂} := by
    have h := CompRel.step hc1 u₂ (Finset.mem_insert_self _ _); rwa [hs12_a] at h
  have hcomp : ∀ δ B, CP.CompRel {u₁, u₂} δ B →
      (δ = 0 ∧ B = {u₁, u₂}) ∨ (δ = CP.gen u₁ ∧ B = {u₂, -u₁}) ∨
      (δ = CP.gen u₂ ∧ B = {-u₂, u₁}) ∨ (δ = CP.gen u₁ + CP.gen u₂ ∧ B = {-u₁, -u₂}) := by
    intro δ B h; induction h with
    | base => exact Or.inl ⟨rfl, rfl⟩
    | @step δ' B' _ w hw ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inl ⟨zero_add _, hs1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨zero_add _, hs2⟩))
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hs12_a⟩))
        · exact Or.inl ⟨by rw [CP.gen_neg hu₁H, add_neg_cancel], hi1⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inl ⟨by rw [CP.gen_neg hu₂H, add_neg_cancel], hi2⟩
        · exact Or.inr (Or.inr (Or.inr ⟨add_comm _ _, hs12_b⟩))
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨by rw [CP.gen_neg hu₁H]; abel, hi12_b⟩))
        · exact Or.inr (Or.inl ⟨by rw [CP.gen_neg hu₂H]; abel, hi12_a⟩)
  refine ⟨((((Set.finite_singleton (CP.gen u₁ + CP.gen u₂, ({-u₁, -u₂} : Finset _))).insert
      (CP.gen u₂, ({-u₂, u₁} : Finset _))).insert (CP.gen u₁, ({u₂, -u₁} : Finset _))).insert
      ((0 : CP.Γ), ({u₁, u₂} : Finset _))).subset fun p hp => ?_,
    fun w => ?_, fun δ₁ B₁ δ₂ B₂ h1' h2' ⟨w, hw1, hw2⟩ => ?_⟩
  · rcases hcomp p.1 p.2 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h1 h2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h1 h2)))
  · by_cases s1 : ⟪u₁, w⟫ ≤ 0 <;> by_cases s2 : ⟪u₂, w⟫ ≤ 0
    · exact ⟨0, {u₁, u₂}, CompRel.base, fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption⟩
    · exact ⟨CP.gen u₂, {-u₂, u₁}, hc2, fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl
        · rw [inner_neg_left]; linarith
        · exact s1⟩
    · exact ⟨CP.gen u₁, {u₂, -u₁}, hc1, fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl
        · exact s2
        · rw [inner_neg_left]; linarith⟩
    · exact ⟨CP.gen u₁ + CP.gen u₂, {-u₁, -u₂}, hc12, fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> (rw [inner_neg_left]; linarith)⟩
  · have hsgn : ∀ δ B, CP.CompRel {u₁, u₂} δ B → w ∈ intCone B →
        (δ = 0 ∧ B = {u₁, u₂} ∧ ⟪u₁, w⟫ < 0 ∧ ⟪u₂, w⟫ < 0) ∨
        (δ = CP.gen u₁ ∧ B = {u₂, -u₁} ∧ 0 < ⟪u₁, w⟫ ∧ ⟪u₂, w⟫ < 0) ∨
        (δ = CP.gen u₂ ∧ B = {-u₂, u₁} ∧ ⟪u₁, w⟫ < 0 ∧ 0 < ⟪u₂, w⟫) ∨
        (δ = CP.gen u₁ + CP.gen u₂ ∧ B = {-u₁, -u₂} ∧ 0 < ⟪u₁, w⟫ ∧ 0 < ⟪u₂, w⟫) := by
      intro δ B h hw
      rcases hcomp δ B h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, hw _ (Finset.mem_insert_self _ _), hw _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      · have a1 := hw _ (Finset.mem_insert_self _ _)
        have a2 := hw _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [inner_neg_left] at a2; exact Or.inr (Or.inl ⟨rfl, rfl, by linarith, a1⟩)
      · have a1 := hw _ (Finset.mem_insert_self _ _)
        have a2 := hw _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [inner_neg_left] at a1; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, a2, by linarith⟩))
      · have a1 := hw _ (Finset.mem_insert_self _ _)
        have a2 := hw _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [inner_neg_left] at a1 a2; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by linarith, by linarith⟩))
    have hdet : ∀ δ B, CP.CompRel {u₁, u₂} δ B → w ∈ intCone B →
        (⟪u₁, w⟫ < 0 → ⟪u₂, w⟫ < 0 → δ = 0 ∧ B = {u₁, u₂}) ∧
        (0 < ⟪u₁, w⟫ → ⟪u₂, w⟫ < 0 → δ = CP.gen u₁ ∧ B = {u₂, -u₁}) ∧
        (⟪u₁, w⟫ < 0 → 0 < ⟪u₂, w⟫ → δ = CP.gen u₂ ∧ B = {-u₂, u₁}) ∧
        (0 < ⟪u₁, w⟫ → 0 < ⟪u₂, w⟫ → δ = CP.gen u₁ + CP.gen u₂ ∧ B = {-u₁, -u₂}) := by
      intro δ B h hw
      rcases hsgn δ B h hw with ⟨rfl, rfl, s1, s2⟩ | ⟨rfl, rfl, s1, s2⟩ | ⟨rfl, rfl, s1, s2⟩ | ⟨rfl, rfl, s1, s2⟩
      · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h _ => absurd h (not_lt.mpr s1.le),
          fun _ h => absurd h (not_lt.mpr s2.le), fun h _ => absurd h (not_lt.mpr s1.le)⟩
      · exact ⟨fun h _ => absurd h (not_lt.mpr s1.le), fun _ _ => ⟨rfl, rfl⟩,
          fun h _ => absurd h (not_lt.mpr s1.le), fun _ h => absurd h (not_lt.mpr s2.le)⟩
      · exact ⟨fun _ h => absurd h (not_lt.mpr s2.le), fun h _ => absurd h (not_lt.mpr s1.le),
          fun _ _ => ⟨rfl, rfl⟩, fun h _ => absurd h (not_lt.mpr s1.le)⟩
      · exact ⟨fun h _ => absurd h (not_lt.mpr s1.le), fun _ h => absurd h (not_lt.mpr s2.le),
          fun h _ => absurd h (not_lt.mpr s1.le), fun _ _ => ⟨rfl, rfl⟩⟩
    rcases hsgn δ₁ B₁ h1' hw1 with ⟨rfl, rfl, s1, s2⟩ | ⟨rfl, rfl, s1, s2⟩ | ⟨rfl, rfl, s1, s2⟩ | ⟨rfl, rfl, s1, s2⟩
    · exact ((hdet δ₂ B₂ h2' hw2).1 s1 s2).imp Eq.symm Eq.symm
    · exact ((hdet δ₂ B₂ h2' hw2).2.1 s1 s2).imp Eq.symm Eq.symm
    · exact ((hdet δ₂ B₂ h2' hw2).2.2.1 s1 s2).imp Eq.symm Eq.symm
    · exact ((hdet δ₂ B₂ h2' hw2).2.2.2 s1 s2).imp Eq.symm Eq.symm

lemma starTiled_six_belt {u₁ u₂ u₃ x : EuclideanSpace ℝ (Fin (k + 2))}
    (hu₁H : u₁ ∈ CP.H) (hu₂H : u₂ ∈ CP.H) (hu₃H : u₃ ∈ CP.H)
    (hne12 : u₁ ≠ u₂) (hne31 : u₃ ≠ u₁) (hne32 : u₃ ≠ u₂) (hne3n1 : u₃ ≠ -u₁)
    (hu₃W : u₃ ∈ Submodule.span ℝ ({u₁, u₂} : Set _))
    (hx : x ∈ CP.relintFace {u₁, u₂}) (hx_ridge : x ∈ relintRidge CP.S u₁ u₂)
    (hv_rel : CP.v u₁ - CP.v u₂ + CP.v u₃ = 0)
    (h1 : x - CP.v u₁ ∈ relintRidge CP.S u₃ (-u₁))
    (h2 : x - CP.v u₂ ∈ relintRidge CP.S (-u₂) (-u₃)) :
    CP.IsStarTiled {u₁, u₂} := by
  have hact_of_ridge : ∀ {a b y : EuclideanSpace ℝ (Fin (k + 2))}, a ∈ CP.H → b ∈ CP.H →
      y ∈ relintRidge CP.S a b → activeNormals CP.S y = {a, b} := by
    intro a b y ha hb hy; ext w; simp only [mem_activeNormals, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hwH, heq⟩ => by by_contra h'; push Not at h'; linarith [hy.2.2.2 w hwH h'.1 h'.2],
      fun h => by rcases h with rfl | rfl; exact ⟨ha, hy.2.1⟩; exact ⟨hb, hy.2.2.1⟩⟩
  have hnu₁H := CP.neg_mem_H hu₁H; have hnu₂H := CP.neg_mem_H hu₂H; have hnu₃H := CP.neg_mem_H hu₃H
  have hg_rel : CP.gen u₁ - CP.gen u₂ + CP.gen u₃ = 0 := CP.gen_six hu₁H hu₂H hu₃H hv_rel
  have hs1 : CP.shiftFace {u₁, u₂} u₁ = {u₃, -u₁} :=
    (CP.shiftFace_spec hx (Finset.mem_insert_self _ _)).2.symm.trans (hact_of_ridge hu₃H hnu₁H h1)
  have hs2 : CP.shiftFace {u₁, u₂} u₂ = {-u₂, -u₃} :=
    (CP.shiftFace_spec hx (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2.symm.trans (hact_of_ridge hnu₂H hnu₃H h2)
  have hs13 : CP.shiftFace {u₃, -u₁} u₃ = {-u₂, -u₃} := by
    have hx1 : x - CP.v u₁ ∈ CP.relintFace {u₃, -u₁} := ⟨h1.1, hact_of_ridge hu₃H hnu₁H h1⟩
    have hsp := CP.shiftFace_spec hx1 (Finset.mem_insert_self _ _)
    have heq : x - CP.v u₁ - CP.v u₃ = x - CP.v u₂ := by
      have : CP.v u₁ + CP.v u₃ = CP.v u₂ := sub_eq_zero.mp (by
        rw [show (CP.v u₁ + CP.v u₃) - CP.v u₂ = CP.v u₁ - CP.v u₂ + CP.v u₃ by abel]; exact hv_rel)
      rw [show x - CP.v u₁ - CP.v u₃ = x - (CP.v u₁ + CP.v u₃) by abel, this]
    rw [heq] at hsp; exact hsp.2.symm.trans (hact_of_ridge hnu₂H hnu₃H h2)
  have hi1 : CP.shiftFace {u₃, -u₁} (-u₁) = {u₁, u₂} := by
    have := CP.shiftFace_invol ⟨x, hx⟩ (Finset.mem_insert_self _ _); rwa [hs1] at this
  have hi2 : CP.shiftFace {-u₂, -u₃} (-u₂) = {u₁, u₂} := by
    have := CP.shiftFace_invol ⟨x, hx⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); rwa [hs2] at this
  have hi13 : CP.shiftFace {-u₂, -u₃} (-u₃) = {u₃, -u₁} := by
    have := CP.shiftFace_invol ⟨_, h1.1, hact_of_ridge hu₃H hnu₁H h1⟩ (Finset.mem_insert_self _ _); rwa [hs13] at this
  have hpos_comb : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ u₂ = a • u₁ + b • u₃ := by
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp hu₃W
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at hpq
      rcases lt_trichotomy p 0 with hp | rfl | hp
      · have heq := facetNormal_not_pos_smul (Nat.succ_pos _) CP.h0 hu₁H hnu₃H (-p) (by linarith : 0 < -p)
          (by rw [← hpq, neg_smul])
        exact hne3n1 (neg_eq_iff_eq_neg.mp heq.symm)
      · rw [zero_smul] at hpq; exact facetNormal_ne_zero (Nat.succ_pos _) hu₃H hpq.symm
      · exact hne31 (facetNormal_not_pos_smul (Nat.succ_pos _) CP.h0 hu₁H hu₃H p hp hpq.symm).symm
    set a := -p / q; set b := 1 / q
    have hu2 : u₂ = a • u₁ + b • u₃ := by
      rw [← hpq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have h1' : a + b * p = 0 := by dsimp only [a, b]; field_simp [hq0]; ring
      have h2' : b * q = 1 := by dsimp only [b]; field_simp [hq0]
      rw [h1', zero_smul, zero_add, h2', one_smul]
    set y := x - CP.v u₂
    have ht3_lt : ⟪u₃, x⟫ < 1 := hx_ridge.2.2.2 u₃ hu₃H hne31 hne32
    have ht3_ge : -1 ≤ ⟪u₃, x⟫ := by
      have := (mem_convexHull_iff_facetNormals CP.h0 x).mp hx_ridge.1 (-u₃) hnu₃H
      rw [inner_neg_left] at this; linarith
    have ht1_gt : -1 < ⟪u₁, y⟫ := by
      have hne_n1_n2 : -u₁ ≠ -u₂ := fun h => hne12 (neg_inj.mp h)
      have hne_n1_n3 : -u₁ ≠ -u₃ := fun h => hne31 (neg_inj.mp h).symm
      have := h2.2.2.2 (-u₁) hnu₁H hne_n1_n2 hne_n1_n3
      rw [inner_neg_left] at this; linarith
    have ht1_le : ⟪u₁, y⟫ ≤ 1 := (mem_convexHull_iff_facetNormals CP.h0 y).mp h2.1 u₁ hu₁H
    have heq_x : 1 = a + b * ⟪u₃, x⟫ := by
      have h := hx_ridge.2.2.1
      rw [hu2, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx_ridge.2.1, mul_one] at h
      exact h.symm
    have heq_y : -1 = a * ⟪u₁, y⟫ - b := by
      have h2y : ⟪u₂, y⟫ = -1 := by have := h2.2.1; rw [inner_neg_left] at this; linarith
      have h3y : ⟪u₃, y⟫ = -1 := by have := h2.2.2.1; rw [inner_neg_left] at this; linarith
      rw [hu2, inner_add_left, real_inner_smul_left, real_inner_smul_left, h3y] at h2y
      linarith
    have hrel : a * (1 + ⟪u₁, y⟫) = b * (1 - ⟪u₃, x⟫) := by linarith
    have ha_pos : 0 < a := by
      by_contra hle; push Not at hle
      have hb_le : b ≤ 0 := by nlinarith only [hrel, hle, ht1_gt, ht3_lt]
      have h1' : 1 ≤ a - b := by nlinarith only [heq_x, hb_le, ht3_ge]
      have h2' : a - b ≤ -1 := by nlinarith only [heq_y, hle, ht1_le]
      linarith
    have hb_pos : 0 < b := by nlinarith only [hrel, ha_pos, ht1_gt, ht3_lt]
    exact ⟨a, b, ha_pos, hb_pos, hu2⟩
  obtain ⟨a, b, ha, hb, hu₂_eq⟩ := hpos_comb
  have hc1 : CP.CompRel {u₁, u₂} (CP.gen u₁) {u₃, -u₁} := by
    have h := CompRel.step (CP := CP) (A := {u₁, u₂}) CompRel.base u₁ (Finset.mem_insert_self _ _)
    rwa [zero_add, hs1] at h
  have hc2 : CP.CompRel {u₁, u₂} (CP.gen u₂) {-u₂, -u₃} := by
    have h := CompRel.step (CP := CP) (A := {u₁, u₂}) CompRel.base u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rwa [zero_add, hs2] at h
  have hg13 : CP.gen u₁ + CP.gen u₃ = CP.gen u₂ := sub_eq_zero.mp (by
    rw [show CP.gen u₁ + CP.gen u₃ - CP.gen u₂ = CP.gen u₁ - CP.gen u₂ + CP.gen u₃ by abel]; exact hg_rel)
  have hg23 : CP.gen u₂ + CP.gen (-u₃) = CP.gen u₁ := by
    rw [CP.gen_neg hu₃H, ← sub_eq_zero,
      show CP.gen u₂ + -CP.gen u₃ - CP.gen u₁ = -(CP.gen u₁ - CP.gen u₂ + CP.gen u₃) by abel,
      hg_rel, neg_zero]
  have hcomp : ∀ δ B, CP.CompRel {u₁, u₂} δ B →
      (δ = 0 ∧ B = {u₁, u₂}) ∨ (δ = CP.gen u₁ ∧ B = {u₃, -u₁}) ∨ (δ = CP.gen u₂ ∧ B = {-u₂, -u₃}) := by
    intro δ B h; induction h with
    | base => exact Or.inl ⟨rfl, rfl⟩
    | @step δ' B' _ w hw ih =>
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inl ⟨zero_add _, hs1⟩)
        · exact Or.inr (Or.inr ⟨zero_add _, hs2⟩)
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inr ⟨hg13, hs13⟩)
        · exact Or.inl ⟨by rw [CP.gen_neg hu₁H, add_neg_cancel], hi1⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inl ⟨by rw [CP.gen_neg hu₂H, add_neg_cancel], hi2⟩
        · exact Or.inr (Or.inl ⟨hg23, hi13⟩)
  refine ⟨(((Set.finite_singleton (CP.gen u₂, ({-u₂, -u₃} : Finset _))).insert
      (CP.gen u₁, ({u₃, -u₁} : Finset _))).insert ((0 : CP.Γ), ({u₁, u₂} : Finset _))).subset fun p hp => ?_,
    fun w => ?_, fun δ₁ B₁ δ₂ B₂ h1' h2' ⟨w, hw1, hw2⟩ => ?_⟩
  · rcases hcomp p.1 p.2 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Prod.ext h1 h2))
  · have hs2_eq : ⟪u₂, w⟫ = a * ⟪u₁, w⟫ + b * ⟪u₃, w⟫ := by
      rw [hu₂_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    by_cases h12' : ⟪u₁, w⟫ ≤ 0 ∧ ⟪u₂, w⟫ ≤ 0
    · exact ⟨0, {u₁, u₂}, CompRel.base, fun u hu => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl; exact h12'.1; exact h12'.2⟩
    · by_cases h31' : ⟪u₃, w⟫ ≤ 0 ∧ 0 ≤ ⟪u₁, w⟫
      · exact ⟨CP.gen u₁, {u₃, -u₁}, hc1, fun u hu => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl
          · exact h31'.1
          · rw [inner_neg_left]; linarith [h31'.2]⟩
      · push Not at h12' h31'
        have hs2_pos : 0 < ⟪u₂, w⟫ ∧ 0 < ⟪u₃, w⟫ := by
          by_cases h1le : ⟪u₁, w⟫ ≤ 0
          · have h2p := h12' h1le
            have h3p : 0 < ⟪u₃, w⟫ := by nlinarith only [ha, hb, hs2_eq, h1le, h2p]
            exact ⟨h2p, h3p⟩
          · push Not at h1le
            have h3p : 0 < ⟪u₃, w⟫ := by by_contra hle3; push Not at hle3; linarith [h31' hle3]
            have h2p : 0 < ⟪u₂, w⟫ := by nlinarith only [ha, hb, hs2_eq, h1le, h3p]
            exact ⟨h2p, h3p⟩
        exact ⟨CP.gen u₂, {-u₂, -u₃}, hc2, fun u hu => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;>
            (rw [inner_neg_left]; linarith only [hs2_pos.1, hs2_pos.2])⟩
  · have hs2_eq : ⟪u₂, w⟫ = a * ⟪u₁, w⟫ + b * ⟪u₃, w⟫ := by
      rw [hu₂_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases hcomp δ₁ B₁ h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcomp δ₂ B₂ h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      try exact ⟨rfl, rfl⟩
    all_goals
      exfalso
      have a1 := hw1 _ (Finset.mem_insert_self _ _)
      have a2 := hw1 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have b1 := hw2 _ (Finset.mem_insert_self _ _)
      have b2 := hw2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [inner_neg_left] at a1 a2 b1 b2
      nlinarith only [ha, hb, hs2_eq, a1, a2, b1, b2]

lemma starTiled_codim_two {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hc : codim A = 2) : CP.IsStarTiled A := by
  obtain ⟨x, hx⟩ := hA
  have hne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hbot : faceSpan (∅ : Finset (EuclideanSpace ℝ (Fin (k + 2)))) = ⊥ := by simp [faceSpan]
    rw [codim, hbot, finrank_bot] at hc; omega
  obtain ⟨u₁, hu₁A⟩ := hne
  have hu₁H : u₁ ∈ CP.H := CP.isFace_subset_H ⟨x, hx⟩ hu₁A
  have hex_u2 : ∃ u₂ ∈ A, u₂ ∉ Submodule.span ℝ ({u₁} : Set _) := by
    by_contra hall; push Not at hall
    have hle : faceSpan A ≤ Submodule.span ℝ ({u₁} : Set _) := Submodule.span_le.mpr hall
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({u₁} : Set _)) ≤ 1 := finrank_span_le_card _
    dsimp only [codim] at hc; omega
  obtain ⟨u₂, hu₂A, hu₂_nspan⟩ := hex_u2
  have hu₂H : u₂ ∈ CP.H := CP.isFace_subset_H ⟨x, hx⟩ hu₂A
  have hne12 : u₁ ≠ u₂ := fun h => hu₂_nspan (h ▸ Submodule.subset_span (mem_singleton u₁))
  have hspan_eq : Submodule.span ℝ ({u₁, u₂} : Set _) = faceSpan A := by
    have hle : Submodule.span ℝ ({u₁, u₂} : Set _) ≤ faceSpan A :=
      Submodule.span_mono (by intro w hw; rcases hw with rfl | rfl; exact hu₁A; exact hu₂A)
    have h1_lt : Submodule.span ℝ ({u₁} : Set _) < Submodule.span ℝ ({u₁, u₂} : Set _) :=
      lt_of_le_of_ne (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) fun heq =>
        hu₂_nspan (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have hfr1 : Module.finrank ℝ (Submodule.span ℝ ({u₁} : Set _)) = 1 :=
      finrank_span_singleton (facetNormal_ne_zero (Nat.succ_pos _) hu₁H)
    have hfr_gt := Submodule.finrank_lt_finrank_of_lt h1_lt
    have hfr_le := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by dsimp only [codim] at hc; omega)
  have hA_eq : A = {u₁, u₂} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hu => active_eq_pair_of_finrank_two (Nat.succ_pos _) (by rw [hx.2]; exact hu₁A)
      (by rw [hx.2]; exact hu₂A) hne12 (fun w hw => hspan_eq.symm ▸ Submodule.subset_span (hx.2 ▸ hw)) u (hx.2 ▸ hu),
      fun h => by rcases h with rfl | rfl; exact hu₁A; exact hu₂A⟩
  subst hA_eq
  have hx_ridge : x ∈ relintRidge CP.S u₁ u₂ := by
    refine ⟨hx.1, (mem_activeNormals.mp (by rw [hx.2]; exact Finset.mem_insert_self _ _)).2,
      (mem_activeNormals.mp (by rw [hx.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2,
      fun u hu h1 h2 => lt_of_le_of_ne ((mem_convexHull_iff_facetNormals CP.h0 x).mp hx.1 u hu) fun heq => ?_⟩
    have hm : u ∈ ({u₁, u₂} : Finset _) := hx.2 ▸ mem_activeNormals.mpr ⟨hu, heq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact h1 rfl; exact h2 rfl
  rcases parallelohedron_belt_four_or_six CP.hS_symm CP.h0 CP.b CP.hcov CP.hdisj
    CP.hc_rel CP.hv_eq CP.hv_symm CP.hrelint_shift hu₁H hu₂H hne12 hx_ridge with
    ⟨_, h4⟩ | ⟨u₃, hu₃H, hu₃W, hne31, hne32, hne3n1, _, _, hv_rel, h6⟩
  · obtain ⟨h1, h2, h12⟩ := h4 x hx_ridge
    exact CP.starTiled_four_belt hu₁H hu₂H hx h1 h2 h12
  · obtain ⟨h1, h2⟩ := h6 x hx_ridge
    exact CP.starTiled_six_belt hu₁H hu₂H hu₃H hne12 hne31 hne32 hne3n1 hu₃W hx hx_ridge hv_rel h1 h2

/- #### Section 6D: Codimension Induction via the Spherical Link Covering -/

lemma activeAt_codim_lt {A B : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (hspan : faceSpan B = faceSpan A) {w : EuclideanSpace ℝ (Fin (k + 2))}
    (hwW : w ∈ faceSpan A) (hwn : ‖w‖ = 1) : codim (activeAt B w) < codim A := by
  have hle : faceSpan (activeAt B w) ≤ faceSpan A := by
    rw [← hspan]; exact Submodule.span_mono (by intro u hu; classical exact (Finset.mem_filter.mp hu).1)
  have hne : faceSpan (activeAt B w) ≠ faceSpan A := by
    intro heq
    have horth : w ∈ (faceSpan (activeAt B w))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro z hz
      refine Submodule.span_induction (fun u hu => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun a b _ hb => by rw [real_inner_smul_left, hb, mul_zero]) hz
      classical exact (Finset.mem_filter.mp hu).2
    rw [heq] at horth
    have h0' : ⟪w, w⟫ = 0 := (Submodule.mem_orthogonal _ _).mp horth w hwW
    have : w = 0 := inner_self_eq_zero.mp h0'
    rw [this, norm_zero] at hwn; norm_num at hwn
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)

/-- Uniform non-degeneracy radius at `w₀` for all cones `cone B` (`B ⊆ CP.H`). -/
noncomputable def sphereRad (w₀ : EuclideanSpace ℝ (Fin (k + 2))) : ℝ := by
  classical
  let F := CP.H.filter (fun u => ⟪u, w₀⟫ ≠ 0)
  exact if h : F.Nonempty then min 1 (|⟪(F.exists_min_image (fun u => |⟪u, w₀⟫| / (‖u‖ + 1)) h).choose, w₀⟫| /
    (‖(F.exists_min_image (fun u => |⟪u, w₀⟫| / (‖u‖ + 1)) h).choose‖ + 1)) else 1

lemma sphereRad_pos (w₀ : EuclideanSpace ℝ (Fin (k + 2))) : 0 < CP.sphereRad w₀ := by
  classical
  dsimp only [sphereRad]; split_ifs with h
  · refine lt_min one_pos ?_
    have hm := (Finset.exists_min_image (CP.H.filter (fun u => ⟪u, w₀⟫ ≠ 0)) (fun u => |⟪u, w₀⟫| / (‖u‖ + 1)) h).choose_spec.1
    exact div_pos (abs_pos.mpr (Finset.mem_filter.mp hm).2) (by positivity)
  · exact one_pos

lemma sphereRad_le_one (w₀ : EuclideanSpace ℝ (Fin (k + 2))) : CP.sphereRad w₀ ≤ 1 := by
  classical dsimp only [sphereRad]; split_ifs; exact min_le_left _ _; exact le_rfl

lemma sphereRad_inner_sign {w₀ w u : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ CP.H)
    (hd : dist w w₀ < CP.sphereRad w₀) (hne : ⟪u, w₀⟫ ≠ 0) :
    |⟪u, w - w₀⟫| < |⟪u, w₀⟫| := by
  classical
  have hle : CP.sphereRad w₀ ≤ |⟪u, w₀⟫| / (‖u‖ + 1) := by
    dsimp only [sphereRad]
    have hmem : u ∈ CP.H.filter (fun u => ⟪u, w₀⟫ ≠ 0) := Finset.mem_filter.mpr ⟨hu, hne⟩
    rw [dif_pos ⟨u, hmem⟩]
    exact le_trans (min_le_right _ _)
      ((Finset.exists_min_image (CP.H.filter (fun u => ⟪u, w₀⟫ ≠ 0)) (fun u => |⟪u, w₀⟫| / (‖u‖ + 1)) ⟨u, hmem⟩).choose_spec.2 u hmem)
  have h1 : |⟪u, w - w₀⟫| ≤ ‖u‖ * dist w w₀ := by rw [dist_eq_norm]; exact abs_real_inner_le_norm u (w - w₀)
  have h2 : ‖u‖ * dist w w₀ < (‖u‖ + 1) * CP.sphereRad w₀ := by
    have hr := CP.sphereRad_pos w₀
    nlinarith [norm_nonneg u, dist_nonneg (x := w) (y := w₀)]
  have h3 : (‖u‖ + 1) * CP.sphereRad w₀ ≤ |⟪u, w₀⟫| := by
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ‖u‖ + 1)
    rwa [mul_div_cancel₀ _ (by positivity : ‖u‖ + 1 ≠ 0)] at this
  linarith

lemma sphereRad_cone_back {B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hBH : B ⊆ CP.H)
    {w₀ w : EuclideanSpace ℝ (Fin (k + 2))} (hd : dist w w₀ < CP.sphereRad w₀) (hw : w ∈ cone B) :
    w₀ ∈ cone B ∧ activeAt B w ⊆ activeAt B w₀ := by
  classical
  have hw0 : w₀ ∈ cone B := fun u hu => by
    by_contra hpos; push Not at hpos
    have hlt := CP.sphereRad_inner_sign (hBH hu) hd hpos.ne'
    rw [abs_of_pos hpos] at hlt
    have h1 := hw u hu
    rw [show w = w₀ + (w - w₀) by abel, inner_add_right] at h1
    linarith [(abs_lt.mp hlt).1]
  refine ⟨hw0, fun u hu => ?_⟩
  obtain ⟨huB, huw⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨huB, ?_⟩
  by_contra hne
  have hlt := CP.sphereRad_inner_sign (hBH huB) hd hne
  rw [inner_sub_right, huw, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

lemma sphereRad_cone_fwd {B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hBH : B ⊆ CP.H)
    {w₀ w : EuclideanSpace ℝ (Fin (k + 2))} (hd : dist w w₀ < CP.sphereRad w₀)
    (hw0 : w₀ ∈ cone B) (hw : w ∈ cone (activeAt B w₀)) :
    w ∈ cone B ∧ activeAt B w = activeAt (activeAt B w₀) w := by
  classical
  have hlt_neg : ∀ u ∈ B, ⟪u, w₀⟫ ≠ 0 → ⟪u, w⟫ < 0 := fun u hu hne => by
    have hneg : ⟪u, w₀⟫ < 0 := lt_of_le_of_ne (hw0 u hu) hne
    have hlt := CP.sphereRad_inner_sign (hBH hu) hd hne
    rw [abs_of_neg hneg] at hlt
    rw [show w = w₀ + (w - w₀) by abel, inner_add_right]; linarith [(abs_lt.mp hlt).2]
  have hwB : w ∈ cone B := fun u hu => by
    by_cases h0 : ⟪u, w₀⟫ = 0
    · exact hw u (Finset.mem_filter.mpr ⟨hu, h0⟩)
    · exact (hlt_neg u hu h0).le
  refine ⟨hwB, ?_⟩
  ext u; simp only [activeAt, Finset.mem_filter]
  constructor
  · rintro ⟨huB, huw⟩
    refine ⟨⟨huB, ?_⟩, huw⟩
    by_contra hne; linarith [hlt_neg u huB hne]
  · rintro ⟨⟨huB, _⟩, huw⟩; exact ⟨huB, huw⟩

/-- Raw elements of the spherical link covering space over `S_W = {w ∈ faceSpan A | ‖w‖ = 1}`. -/
def SphereRaw (A : Finset (EuclideanSpace ℝ (Fin (k + 2)))) : Type :=
  { p : (CP.Γ × Finset (EuclideanSpace ℝ (Fin (k + 2)))) × EuclideanSpace ℝ (Fin (k + 2)) //
    CP.CompRel A p.1.1 p.1.2 ∧ p.2 ∈ faceSpan A ∧ ‖p.2‖ = 1 ∧ p.2 ∈ cone p.1.2 }

def sphereSetoid {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A) :
    Setoid (CP.SphereRaw A) where
  r p q := p.1.2 = q.1.2 ∧ CP.CompRel (activeAt p.1.1.2 p.1.2) (q.1.1.1 - p.1.1.1) (activeAt q.1.1.2 q.1.2)
  iseqv :=
    ⟨fun _ => ⟨rfl, by rw [sub_self]; exact CompRel.base⟩,
     fun {p q} h => ⟨h.1.symm, by
       rw [← h.1, show p.1.1.1 - q.1.1.1 = -(q.1.1.1 - p.1.1.1) by abel]
       exact CP.CompRel_symm (CP.activeAt_isFace (CP.CompRel_isFace hA p.2.1) p.2.2.2.2) (h.1 ▸ h.2)⟩,
     fun {p q r} h1 h2 => ⟨h1.1.trans h2.1, by
       rw [show r.1.1.1 - p.1.1.1 = (q.1.1.1 - p.1.1.1) + (r.1.1.1 - q.1.1.1) by abel]
       exact CP.CompRel_trans h1.2 (h1.1.symm ▸ h2.2)⟩⟩

/-- Quotient spherical link covering space and its projection `π_S` to `S_W`. -/
abbrev SphereCov {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A) : Type :=
  Quotient (CP.sphereSetoid hA)

def sphereProj {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A) :
    CP.SphereCov hA → EuclideanSpace ℝ (Fin (k + 2)) :=
  Quotient.lift (fun p => p.1.2) (fun _ _ h => h.1)

lemma sphereProj_mem {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (e : CP.SphereCov hA) : CP.sphereProj hA e ∈ faceSpan A ∧ ‖CP.sphereProj hA e‖ = 1 :=
  Quotient.inductionOn e fun p => ⟨p.2.2.1, p.2.2.2.1⟩

/-- Retract any point `e` in `ball w₀ (sphereRad w₀)` radially onto the fiber over `w₀` (dependent core). -/
def sphereRetractAux {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    {w₀ : EuclideanSpace ℝ (Fin (k + 2))} (hw₀ : w₀ ∈ faceSpan A ∧ ‖w₀‖ = 1)
    (e : CP.SphereCov hA) (hd : dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀) : CP.SphereCov hA :=
  Quotient.hrecOn (motive := fun e => dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀ → CP.SphereCov hA) e
    (fun p hdp => Quotient.mk _ ⟨(p.1.1, w₀), p.2.1, hw₀.1, hw₀.2,
      (CP.sphereRad_cone_back (CP.isFace_subset_H (CP.CompRel_isFace hA p.2.1)) hdp p.2.2.2.2).1⟩)
    (fun p q hpq => by
      refine Function.hfunext (by rw [show CP.sphereProj hA (Quotient.mk _ p) = p.1.2 from rfl,
        show CP.sphereProj hA (Quotient.mk _ q) = q.1.2 from rfl, hpq.1]) fun hdp hdq _ => heq_of_eq ?_
      apply Quotient.sound
      refine ⟨rfl, ?_⟩
      have hBp := CP.CompRel_isFace hA p.2.1
      have hback := CP.sphereRad_cone_back (CP.isFace_subset_H hBp) hdp p.2.2.2.2
      have hlift : ∀ {B₁ B₂ : Finset (EuclideanSpace ℝ (Fin (k + 2)))} {δ : CP.Γ},
          CP.IsFace B₁ → w₀ ∈ cone B₁ → p.1.2 ∈ cone B₁ →
          CP.CompRel (activeAt B₁ p.1.2) δ B₂ →
          ∃ C, CP.CompRel (activeAt B₁ w₀) δ C ∧
            ∃ B', CP.CompRel B₁ δ B' ∧ w₀ ∈ cone B' ∧ activeAt B' w₀ = C := by
        intro B₁ B₂ δ hB₁ hw0B1 hwpB1 hrel
        induction hrel with
        | base => exact ⟨activeAt B₁ w₀, CompRel.base, B₁, CompRel.base, hw0B1, rfl⟩
        | @step δ' C' _ u hu ih =>
          obtain ⟨D, hD, B', hB', hw0B', hactB'⟩ := ih
          have hB'_f := CP.CompRel_isFace hB₁ hB'
          have hwpB' : p.1.2 ∈ cone B' ∧ activeAt B' p.1.2 = C' := by
            have := CP.CompRel_lift_activeAt hB₁ hwpB1 (by assumption)
            obtain ⟨B'', hB'', h1, h2⟩ := this
            have heq := CP.CompRel_eq_of_fst_eq hB₁ hB' hB''
            exact heq ▸ ⟨h1, h2⟩
          have hu_sub : u ∈ activeAt B' w₀ :=
            (CP.sphereRad_cone_back (CP.isFace_subset_H hB'_f) hdp hwpB'.1).2 (hwpB'.2.symm ▸ hu)
          obtain ⟨hw0_sh, hact_sh⟩ := CP.shiftFace_activeAt hB'_f hw0B' hu_sub
          exact ⟨CP.shiftFace D u, CompRel.step hD u (hactB' ▸ hu_sub),
            CP.shiftFace B' u, CompRel.step hB' u (by classical exact (Finset.mem_filter.mp hu_sub).1),
            hw0_sh, by rw [hact_sh, hactB']⟩
      obtain ⟨C, hC, B', hB', _, hactB'⟩ := hlift hBp hback.1 p.2.2.2.2 hpq.2
      have hB'_eq : B' = q.1.1.2 := CP.CompRel_eq_of_fst_eq hA
        (by have := CP.CompRel_trans p.2.1 hB'; rwa [add_sub_cancel] at this) q.2.1
      change CP.CompRel (activeAt p.1.1.2 w₀) (q.1.1.1 - p.1.1.1) (activeAt q.1.1.2 w₀)
      rw [← hB'_eq, hactB']; exact hC) hd

/-- Non-dependent radial retraction onto `w₀` (returns `e` outside the ball). -/
noncomputable def sphereRetract {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (w₀ : EuclideanSpace ℝ (Fin (k + 2))) (e : CP.SphereCov hA) : CP.SphereCov hA := by
  classical
  exact if h : (w₀ ∈ faceSpan A ∧ ‖w₀‖ = 1) ∧ dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀
    then CP.sphereRetractAux hA h.1 e h.2 else e

lemma sphereRetract_mk {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    {w₀ : EuclideanSpace ℝ (Fin (k + 2))} (hw₀ : w₀ ∈ faceSpan A ∧ ‖w₀‖ = 1)
    (p : CP.SphereRaw A) (hd : dist p.1.2 w₀ < CP.sphereRad w₀) :
    CP.sphereRetract hA w₀ (Quotient.mk _ p) =
      Quotient.mk _ ⟨(p.1.1, w₀), p.2.1, hw₀.1, hw₀.2,
        (CP.sphereRad_cone_back (CP.isFace_subset_H (CP.CompRel_isFace hA p.2.1)) hd p.2.2.2.2).1⟩ := by
  dsimp only [sphereRetract]; rw [dif_pos ⟨hw₀, hd⟩]; rfl

lemma sphereProj_retract {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    {w₀ : EuclideanSpace ℝ (Fin (k + 2))} (hw₀ : w₀ ∈ faceSpan A ∧ ‖w₀‖ = 1)
    (e : CP.SphereCov hA) (hd : dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀) :
    CP.sphereProj hA (CP.sphereRetract hA w₀ e) = w₀ := by
  induction e using Quotient.inductionOn with
  | h p => rw [CP.sphereRetract_mk hA hw₀ p hd]; rfl

lemma sphereRetract_retract {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    {w₀ w₁ : EuclideanSpace ℝ (Fin (k + 2))} (hw₀ : w₀ ∈ faceSpan A ∧ ‖w₀‖ = 1)
    (hw₁ : w₁ ∈ faceSpan A ∧ ‖w₁‖ = 1) (e : CP.SphereCov hA)
    (hd1 : dist (CP.sphereProj hA e) w₁ < CP.sphereRad w₁)
    (hd0 : dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀)
    (hd10 : dist w₁ w₀ < CP.sphereRad w₀) :
    CP.sphereRetract hA w₀ (CP.sphereRetract hA w₁ e) = CP.sphereRetract hA w₀ e := by
  induction e using Quotient.inductionOn with
  | h p =>
    rw [CP.sphereRetract_mk hA hw₁ p hd1, CP.sphereRetract_mk hA hw₀ p hd0]
    let p₁ : CP.SphereRaw A := ⟨((p.1.1.1, p.1.1.2), w₁), p.2.1, hw₁.1, hw₁.2,
      (CP.sphereRad_cone_back (CP.isFace_subset_H (CP.CompRel_isFace hA p.2.1)) hd1 p.2.2.2.2).1⟩
    exact CP.sphereRetract_mk hA hw₀ p₁ hd10

/-- Local chart lift `sphereChart0 e₀ w` around `e₀` on `ball (π e₀) (sphereRad (π e₀)) ∩ S_W`. -/
lemma sphereChart0_exists {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B)
    (e₀ : CP.SphereCov hA) {w : EuclideanSpace ℝ (Fin (k + 2))}
    (hw : w ∈ faceSpan A ∧ ‖w‖ = 1) (hd : dist w (CP.sphereProj hA e₀) < CP.sphereRad (CP.sphereProj hA e₀)) :
    ∃ e₁ : CP.SphereCov hA, CP.sphereProj hA e₁ = w ∧
      CP.sphereRetract hA (CP.sphereProj hA e₀) e₁ = e₀ := by
  induction e₀ using Quotient.inductionOn with
  | h p₀ =>
    have hB0 : CP.IsFace p₀.1.1.2 := CP.CompRel_isFace hA p₀.2.1
    have hact0_f : CP.IsFace (activeAt p₀.1.1.2 p₀.1.2) := CP.activeAt_isFace hB0 p₀.2.2.2.2
    have hact0_lt : codim (activeAt p₀.1.1.2 p₀.1.2) < codim A :=
      activeAt_codim_lt (CP.CompRel_faceSpan hA p₀.2.1) p₀.2.2.1 p₀.2.2.2.1
    obtain ⟨δ', C', hC', hwC'⟩ := (hIH _ hact0_f hact0_lt).2.1 w
    obtain ⟨B', hB', hw0B', hactB'⟩ := CP.CompRel_lift_activeAt hB0 p₀.2.2.2.2 hC'
    have hB'_f : CP.IsFace B' := CP.CompRel_isFace hB0 hB'
    have hfwd := CP.sphereRad_cone_fwd (CP.isFace_subset_H hB'_f) hd hw0B' (hactB'.symm ▸ hwC')
    let p₁ : CP.SphereRaw A := ⟨((p₀.1.1.1 + δ', B'), w), CP.CompRel_trans p₀.2.1 hB', hw.1, hw.2, hfwd.1⟩
    refine ⟨Quotient.mk _ p₁, rfl, ?_⟩
    change CP.sphereRetract hA p₀.1.2 (Quotient.mk _ p₁) = Quotient.mk _ p₀
    rw [CP.sphereRetract_mk hA ⟨p₀.2.2.1, p₀.2.2.2.1⟩ p₁ hd]
    apply Quotient.sound
    refine ⟨rfl, ?_⟩
    change CP.CompRel (activeAt B' p₀.1.2) (p₀.1.1.1 - (p₀.1.1.1 + δ')) (activeAt p₀.1.1.2 p₀.1.2)
    rw [show p₀.1.1.1 - (p₀.1.1.1 + δ') = -δ' by abel, hactB']
    exact CP.CompRel_symm hact0_f hC'

lemma sphereChart0_unique {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B)
    (e₀ e₁ e₂ : CP.SphereCov hA) {w : EuclideanSpace ℝ (Fin (k + 2))}
    (h1 : CP.sphereProj hA e₁ = w) (h2 : CP.sphereProj hA e₂ = w)
    (hd : dist w (CP.sphereProj hA e₀) < CP.sphereRad (CP.sphereProj hA e₀))
    (hr1 : CP.sphereRetract hA (CP.sphereProj hA e₀) e₁ = e₀)
    (hr2 : CP.sphereRetract hA (CP.sphereProj hA e₀) e₂ = e₀) :
    e₁ = e₂ := by
  induction e₀ using Quotient.inductionOn with
  | h p₀ =>
    induction e₁ using Quotient.inductionOn with
    | h p₁ =>
      induction e₂ using Quotient.inductionOn with
      | h p₂ =>
        change p₁.1.2 = w at h1; change p₂.1.2 = w at h2
        change CP.sphereRetract hA p₀.1.2 (Quotient.mk _ p₁) = Quotient.mk _ p₀ at hr1
        change CP.sphereRetract hA p₀.1.2 (Quotient.mk _ p₂) = Quotient.mk _ p₀ at hr2
        rw [CP.sphereRetract_mk hA ⟨p₀.2.2.1, p₀.2.2.2.1⟩ p₁ (h1.symm ▸ hd)] at hr1
        rw [CP.sphereRetract_mk hA ⟨p₀.2.2.1, p₀.2.2.2.1⟩ p₂ (h2.symm ▸ hd)] at hr2
        have hp10 := Quotient.exact hr1
        have hp20 := Quotient.exact hr2
        have hB0 : CP.IsFace p₀.1.1.2 := CP.CompRel_isFace hA p₀.2.1
        have hact0_f : CP.IsFace (activeAt p₀.1.1.2 p₀.1.2) := CP.activeAt_isFace hB0 p₀.2.2.2.2
        have hact0_lt : codim (activeAt p₀.1.1.2 p₀.1.2) < codim A :=
          activeAt_codim_lt (CP.CompRel_faceSpan hA p₀.2.1) p₀.2.2.1 p₀.2.2.2.1
        have hB1 : CP.IsFace p₁.1.1.2 := CP.CompRel_isFace hA p₁.2.1
        have hB2 : CP.IsFace p₂.1.1.2 := CP.CompRel_isFace hA p₂.2.1
        have h01 : CP.CompRel (activeAt p₀.1.1.2 p₀.1.2) (p₁.1.1.1 - p₀.1.1.1) (activeAt p₁.1.1.2 p₀.1.2) := by
          have := CP.CompRel_symm (CP.activeAt_isFace hB1 (CP.sphereRad_cone_back (CP.isFace_subset_H hB1) (h1.symm ▸ hd) p₁.2.2.2.2).1) hp10.2
          rwa [show -(p₀.1.1.1 - p₁.1.1.1) = p₁.1.1.1 - p₀.1.1.1 by abel] at this
        have h02 : CP.CompRel (activeAt p₀.1.1.2 p₀.1.2) (p₂.1.1.1 - p₀.1.1.1) (activeAt p₂.1.1.2 p₀.1.2) := by
          have := CP.CompRel_symm (CP.activeAt_isFace hB2 (CP.sphereRad_cone_back (CP.isFace_subset_H hB2) (h2.symm ▸ hd) p₂.2.2.2.2).1) hp20.2
          rwa [show -(p₀.1.1.1 - p₂.1.1.1) = p₂.1.1.1 - p₀.1.1.1 by abel] at this
        have hw1_sub : w ∈ cone (activeAt p₁.1.1.2 p₀.1.2) := fun u hu => by
          classical exact (h1 ▸ p₁.2.2.2.2) u (Finset.mem_filter.mp hu).1
        have hw2_sub : w ∈ cone (activeAt p₂.1.1.2 p₀.1.2) := fun u hu => by
          classical exact (h2 ▸ p₂.2.2.2.2) u (Finset.mem_filter.mp hu).1
        have hact1_eq : activeAt (activeAt p₁.1.1.2 p₀.1.2) w = activeAt p₁.1.1.2 w :=
          (CP.sphereRad_cone_fwd (CP.isFace_subset_H hB1) hd
            (CP.sphereRad_cone_back (CP.isFace_subset_H hB1) (h1.symm ▸ hd) p₁.2.2.2.2).1 hw1_sub).2.symm
        have hact2_eq : activeAt (activeAt p₂.1.1.2 p₀.1.2) w = activeAt p₂.1.1.2 w :=
          (CP.sphereRad_cone_fwd (CP.isFace_subset_H hB2) hd
            (CP.sphereRad_cone_back (CP.isFace_subset_H hB2) (h2.symm ▸ hd) p₂.2.2.2.2).1 hw2_sub).2.symm
        have hsub_t : CP.IsStarTiled (activeAt (activeAt p₁.1.1.2 p₀.1.2) w) := by
          rw [hact1_eq]
          exact hIH _ (CP.activeAt_isFace hB1 (h1 ▸ p₁.2.2.2.2))
            (activeAt_codim_lt (CP.CompRel_faceSpan hA p₁.2.1) (h1 ▸ p₁.2.2.1) (h1 ▸ p₁.2.2.2.1))
        have hcomp := CP.mem_comp_of_cone_inter hact0_f (hIH _ hact0_f hact0_lt) h01 h02 hw1_sub hw2_sub hsub_t
        rw [hact1_eq, hact2_eq, show (p₂.1.1.1 - p₀.1.1.1) - (p₁.1.1.1 - p₀.1.1.1) = p₂.1.1.1 - p₁.1.1.1 by abel] at hcomp
        apply Quotient.sound
        refine ⟨h1.trans h2.symm, ?_⟩
        rwa [h1, h2]

noncomputable def sphereChart0 {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B)
    (e₀ : CP.SphereCov hA) (w : EuclideanSpace ℝ (Fin (k + 2))) : CP.SphereCov hA := by
  classical
  exact if h : (w ∈ faceSpan A ∧ ‖w‖ = 1) ∧ dist w (CP.sphereProj hA e₀) < CP.sphereRad (CP.sphereProj hA e₀)
    then (CP.sphereChart0_exists hA hIH e₀ h.1 h.2).choose
    else e₀

lemma sphereChart0_spec {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B)
    (e₀ : CP.SphereCov hA) {w : EuclideanSpace ℝ (Fin (k + 2))}
    (hw : w ∈ faceSpan A ∧ ‖w‖ = 1) (hd : dist w (CP.sphereProj hA e₀) < CP.sphereRad (CP.sphereProj hA e₀)) :
    CP.sphereProj hA (CP.sphereChart0 hA hIH e₀ w) = w ∧
      CP.sphereRetract hA (CP.sphereProj hA e₀) (CP.sphereChart0 hA hIH e₀ w) = e₀ := by
  dsimp only [sphereChart0]; rw [dif_pos ⟨hw, hd⟩]
  exact (CP.sphereChart0_exists hA hIH e₀ hw hd).choose_spec

lemma sphereChart0_eq_of_retract {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B)
    (e₀ e₁ : CP.SphereCov hA)
    (hd : dist (CP.sphereProj hA e₁) (CP.sphereProj hA e₀) < CP.sphereRad (CP.sphereProj hA e₀))
    (hr : CP.sphereRetract hA (CP.sphereProj hA e₀) e₁ = e₀) :
    CP.sphereChart0 hA hIH e₀ (CP.sphereProj hA e₁) = e₁ := by
  obtain ⟨hπ, hret⟩ := CP.sphereChart0_spec hA hIH e₀ (CP.sphereProj_mem hA e₁) hd
  exact CP.sphereChart0_unique hA hIH e₀ _ e₁ hπ rfl hd hret hr

lemma sphereChart0_sub {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B)
    (e₀ : CP.SphereCov hA) {w₁ w₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hw₁ : w₁ ∈ faceSpan A ∧ ‖w₁‖ = 1) (hw₂ : w₂ ∈ faceSpan A ∧ ‖w₂‖ = 1)
    (hd1 : dist w₁ (CP.sphereProj hA e₀) < CP.sphereRad (CP.sphereProj hA e₀))
    (hd2 : dist w₂ (CP.sphereProj hA e₀) < CP.sphereRad (CP.sphereProj hA e₀))
    (hd12 : dist w₂ w₁ < CP.sphereRad w₁) :
    CP.sphereChart0 hA hIH (CP.sphereChart0 hA hIH e₀ w₁) w₂ = CP.sphereChart0 hA hIH e₀ w₂ := by
  set e₁ := CP.sphereChart0 hA hIH e₀ w₁
  obtain ⟨hπ1, hret1⟩ := CP.sphereChart0_spec hA hIH e₀ hw₁ hd1
  set e₂ := CP.sphereChart0 hA hIH e₁ w₂
  obtain ⟨hπ2, hret2⟩ := CP.sphereChart0_spec hA hIH e₁ hw₂ (by rwa [hπ1])
  obtain ⟨hπ2', hret2'⟩ := CP.sphereChart0_spec hA hIH e₀ hw₂ hd2
  refine CP.sphereChart0_unique hA hIH e₀ e₂ (CP.sphereChart0 hA hIH e₀ w₂) hπ2 hπ2' hd2 ?_ hret2'
  have hret_trans := CP.sphereRetract_retract hA (CP.sphereProj_mem hA e₀) hw₁ e₂
    (by rwa [hπ2]) (by rwa [hπ2]) hd1
  rw [← hret_trans, ← hπ1, hret2, hret1]

/-- Build the `UniformCov` structure on `S_W = {w ∈ faceSpan A | ‖w‖ = 1}` from a finite subcover. -/
lemma sphere_exists_uniformCov {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B) :
    ∃ U : UniformCov (E := CP.SphereCov hA) {w | w ∈ faceSpan A ∧ ‖w‖ = 1},
      U.π = CP.sphereProj hA ∧
      ∀ (δ : CP.Γ) (B : Finset (EuclideanSpace ℝ (Fin (k + 2)))) (hB : CP.CompRel A δ B)
        (w₁ w₂ : EuclideanSpace ℝ (Fin (k + 2)))
        (hw1 : w₁ ∈ faceSpan A ∧ ‖w₁‖ = 1) (hw2 : w₂ ∈ faceSpan A ∧ ‖w₂‖ = 1)
        (hc1 : w₁ ∈ cone B) (hc2 : w₂ ∈ cone B),
        dist w₂ w₁ < U.ρ →
        U.lift (Quotient.mk _ ⟨((δ, B), w₁), hB, hw1.1, hw1.2, hc1⟩) w₂ =
          Quotient.mk _ ⟨((δ, B), w₂), hB, hw2.1, hw2.2, hc2⟩ := by
  classical
  let S_W : Set (EuclideanSpace ℝ (Fin (k + 2))) := {w | w ∈ faceSpan A ∧ ‖w‖ = 1}
  have hS_comp : IsCompact S_W := by
    have hsp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) := isCompact_sphere 0 1
    have hcl : IsClosed (faceSpan A : Set (EuclideanSpace ℝ (Fin (k + 2)))) :=
      Submodule.closed_of_finiteDimensional (faceSpan A)
    have heq : S_W = (faceSpan A : Set _) ∩ Metric.sphere 0 1 := by ext w; simp [S_W]
    rw [heq]; exact hsp.inter_left hcl
  obtain ⟨I, hIS, hIcov⟩ := hS_comp.elim_nhds_subcover (fun w => Metric.ball w (CP.sphereRad w / 4))
    (fun w _ => Metric.ball_mem_nhds w (div_pos (CP.sphereRad_pos w) four_pos))
  let ρ : ℝ := if hI : I.Nonempty then
    min (1 / 16) (CP.sphereRad (I.exists_min_image (fun w => CP.sphereRad w / 8) hI).choose / 8) else 1 / 16
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]; split_ifs with hI
    · exact lt_min (by norm_num) (div_pos (CP.sphereRad_pos _) (by norm_num))
    · norm_num
  have hρ_16 : ρ ≤ 1 / 16 := by dsimp only [ρ]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hρ_le_I : ∀ w ∈ I, ρ ≤ CP.sphereRad w / 8 := fun w hw => by
    dsimp only [ρ]; rw [dif_pos ⟨w, hw⟩]
    exact le_trans (min_le_right _ _) ((I.exists_min_image (fun w => CP.sphereRad w / 8) ⟨w, hw⟩).choose_spec.2 w hw)
  let liftVia : EuclideanSpace ℝ (Fin (k + 2)) → CP.SphereCov hA → EuclideanSpace ℝ (Fin (k + 2)) → CP.SphereCov hA :=
    fun w₀ e p => CP.sphereChart0 hA hIH (CP.sphereRetract hA w₀ e) p
  have hliftVia_agree : ∀ {w₀ w₁ : EuclideanSpace ℝ (Fin (k + 2))} (hw₀ : w₀ ∈ S_W) (hw₁ : w₁ ∈ S_W)
      (e : CP.SphereCov hA) {p : EuclideanSpace ℝ (Fin (k + 2))} (hp : p ∈ S_W)
      (he0 : dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀ / 2)
      (he1 : dist (CP.sphereProj hA e) w₁ < CP.sphereRad w₁ / 2)
      (hdp0 : dist p (CP.sphereProj hA e) < CP.sphereRad w₀ / 4)
      (hdp1 : dist p (CP.sphereProj hA e) < CP.sphereRad w₁ / 4)
      (hdp_sm : dist p (CP.sphereProj hA e) < 1 / 8),
      liftVia w₀ e p = liftVia w₁ e p := by
    intro w₀ w₁ hw₀ hw₁ e p hp he0 he1 hdp0 hdp1 hdp_sm
    set a := CP.sphereProj hA e
    have ha : a ∈ S_W := CP.sphereProj_mem hA e
    let γ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun t =>
      ‖(1 - t) • a + t • p‖⁻¹ • ((1 - t) • a + t • p)
    have hγ_prop : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖(1 - t) • a + t • p‖ ∧ γ t ∈ S_W ∧
        dist (γ t) a ≤ 2 * dist p a := by
      intro t ht
      set v := (1 - t) • a + t • p
      have hva : ‖v - a‖ ≤ dist p a := by
        rw [show v - a = t • (p - a) by dsimp only [v]; module, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1, ← dist_eq_norm]
        exact mul_le_of_le_one_left dist_nonneg ht.2
      have hv_ge : 7 / 8 ≤ ‖v‖ := by
        have := norm_sub_norm_le a v; rw [norm_sub_rev] at this; linarith [ha.2, hva, hdp_sm]
      have hv_le : ‖v‖ ≤ 1 := by
        calc ‖v‖ ≤ ‖(1 - t) • a‖ + ‖t • p‖ := norm_add_le _ _
          _ = (1 - t) * ‖a‖ + t * ‖p‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
          _ = 1 := by rw [ha.2, hp.2]; ring
      have hv_pos : 0 < ‖v‖ := by linarith
      refine ⟨hv_pos, ⟨(faceSpan A).smul_mem _ ((faceSpan A).add_mem ((faceSpan A).smul_mem _ ha.1) ((faceSpan A).smul_mem _ hp.1)),
        by dsimp only [γ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']⟩, ?_⟩
      dsimp only [γ]; rw [dist_eq_norm, show ‖v‖⁻¹ • v - a = (‖v‖⁻¹ - 1) • v + (v - a) by module]
      have h1 : ‖(‖v‖⁻¹ - 1) • v‖ = 1 - ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hv_pos).mpr hv_le)),
          sub_mul, inv_mul_cancel₀ hv_pos.ne', one_mul]
      have h2 : 1 - ‖v‖ ≤ ‖v - a‖ := by have := norm_sub_norm_le a v; rw [ha.2, norm_sub_rev] at this; linarith
      calc ‖(‖v‖⁻¹ - 1) • v + (v - a)‖ ≤ ‖(‖v‖⁻¹ - 1) • v‖ + ‖v - a‖ := norm_add_le _ _
        _ ≤ 2 * dist p a := by linarith [h1, h2, hva]
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
      have hlin : Continuous (fun t : ℝ => (1 - t) • a + t • p) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      exact ((hlin.norm.continuousOn.inv₀ fun t ht => (hγ_prop t ht).1.ne').smul hlin.continuousOn)
    have hγ_in0 : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) w₀ < CP.sphereRad w₀ := fun t ht =>
      lt_of_le_of_lt (dist_triangle (γ t) a w₀) (by linarith [(hγ_prop t ht).2.2, he0, hdp0])
    have hγ_in1 : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) w₁ < CP.sphereRad w₁ := fun t ht =>
      lt_of_le_of_lt (dist_triangle (γ t) a w₁) (by linarith [(hγ_prop t ht).2.2, he1, hdp1])
    have he0' : dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀ := lt_trans he0 (by linarith [CP.sphereRad_pos w₀])
    have he1' : dist (CP.sphereProj hA e) w₁ < CP.sphereRad w₁ := lt_trans he1 (by linarith [CP.sphereRad_pos w₁])
    set e0_base := CP.sphereRetract hA w₀ e
    set e1_base := CP.sphereRetract hA w₁ e
    have hπ_e0 : CP.sphereProj hA e0_base = w₀ := CP.sphereProj_retract hA hw₀ e he0'
    have hπ_e1 : CP.sphereProj hA e1_base = w₁ := CP.sphereProj_retract hA hw₁ e he1'
    let f0 : ℝ → CP.SphereCov hA := fun t => CP.sphereChart0 hA hIH e0_base (γ t)
    let f1 : ℝ → CP.SphereCov hA := fun t => CP.sphereChart0 hA hIH e1_base (γ t)
    have hf_step : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (γ t₀) < CP.sphereRad (γ t₀) →
        f0 t = CP.sphereChart0 hA hIH (f0 t₀) (γ t) ∧ f1 t = CP.sphereChart0 hA hIH (f1 t₀) (γ t) := by
      intro t₀ ht0 t ht hdt
      exact ⟨(CP.sphereChart0_sub hA hIH e0_base (hγ_prop t₀ ht0).2.1 (hγ_prop t ht).2.1
          (by rw [hπ_e0]; exact hγ_in0 t₀ ht0) (by rw [hπ_e0]; exact hγ_in0 t ht) hdt).symm,
        (CP.sphereChart0_sub hA hIH e1_base (hγ_prop t₀ ht0).2.1 (hγ_prop t ht).2.1
          (by rw [hπ_e1]; exact hγ_in1 t₀ ht0) (by rw [hπ_e1]; exact hγ_in1 t ht) hdt).symm⟩
    have hf_π : ∀ t ∈ Icc (0 : ℝ) 1, CP.sphereProj hA (f0 t) = γ t ∧ CP.sphereProj hA (f1 t) = γ t := fun t ht =>
      ⟨(CP.sphereChart0_spec hA hIH e0_base (hγ_prop t ht).2.1 (by rw [hπ_e0]; exact hγ_in0 t ht)).1,
       (CP.sphereChart0_spec hA hIH e1_base (hγ_prop t ht).2.1 (by rw [hπ_e1]; exact hγ_in1 t ht)).1⟩
    have hclopen : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < δ →
        (f0 t₀ = f1 t₀ → f0 t = f1 t) ∧ (f0 t₀ ≠ f1 t₀ → f0 t ≠ f1 t) := by
      intro t₀ ht0
      have hcont_at := (Metric.continuousOn_iff.mp hγ_cont) t₀ ht0 (CP.sphereRad (γ t₀)) (CP.sphereRad_pos _)
      obtain ⟨δ, hδ, hδp⟩ := hcont_at
      refine ⟨δ, hδ, fun t ht hdt => ?_⟩
      have hdist : dist (γ t) (γ t₀) < CP.sphereRad (γ t₀) := hδp t ht (by rwa [Real.dist_eq])
      obtain ⟨hs0, hs1⟩ := hf_step t₀ ht0 t ht hdist
      refine ⟨fun heq => by rw [hs0, hs1, heq], fun hne heqt => hne ?_⟩
      have h0' := (CP.sphereChart0_spec hA hIH (f0 t₀) (hγ_prop t ht).2.1 (by rw [(hf_π t₀ ht0).1]; exact hdist)).2
      have h1' := (CP.sphereChart0_spec hA hIH (f1 t₀) (hγ_prop t ht).2.1 (by rw [(hf_π t₀ ht0).2]; exact hdist)).2
      rw [(hf_π t₀ ht0).1, ← hs0] at h0'
      rw [(hf_π t₀ ht0).2, ← hs1, ← heqt] at h1'
      exact h0'.symm.trans h1'
    have h0_eq : f0 0 = f1 0 := by
      have hγ0 : γ 0 = a := by dsimp only [γ]; simp [ha.2]
      have ha0 : CP.sphereChart0 hA hIH e0_base a = e :=
        CP.sphereChart0_eq_of_retract hA hIH e0_base e (by rw [hπ_e0]; exact he0') (by rw [hπ_e0])
      have ha1 : CP.sphereChart0 hA hIH e1_base a = e :=
        CP.sphereChart0_eq_of_retract hA hIH e1_base e (by rw [hπ_e1]; exact he1') (by rw [hπ_e1])
      dsimp only [f0, f1]; rw [hγ0, ha0, ha1]
    have h1_eq : f0 1 = f1 1 := by
      by_contra hne1
      let δf : ℝ → ℝ := fun t => if h : t ∈ Icc (0 : ℝ) 1 then (hclopen t h).choose else 1
      have hδf : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), 0 < δf t ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < δf t →
          (f0 t = f1 t → f0 s = f1 s) ∧ (f0 t ≠ f1 t → f0 s ≠ f1 s) := fun t ht => by
        dsimp only [δf]; rw [dif_pos ht]; exact (hclopen t ht).choose_spec
      let U1 : Set ℝ := ⋃ t ∈ {t ∈ Icc (0 : ℝ) 1 | f0 t = f1 t}, Metric.ball t (δf t)
      let U2 : Set ℝ := ⋃ t ∈ {t ∈ Icc (0 : ℝ) 1 | f0 t ≠ f1 t}, Metric.ball t (δf t)
      have hU1 : IsOpen U1 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hU2 : IsOpen U2 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hcovU : Icc (0 : ℝ) 1 ⊆ U1 ∪ U2 := fun t ht => by
        by_cases h : f0 t = f1 t
        · exact Or.inl (Set.mem_biUnion ⟨ht, h⟩ (Metric.mem_ball_self (hδf t ht).1))
        · exact Or.inr (Set.mem_biUnion ⟨ht, h⟩ (Metric.mem_ball_self (hδf t ht).1))
      have hneU1 : (Icc (0 : ℝ) 1 ∩ U1).Nonempty :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, Set.mem_biUnion ⟨⟨le_rfl, zero_le_one⟩, h0_eq⟩ (Metric.mem_ball_self (hδf 0 ⟨le_rfl, zero_le_one⟩).1)⟩
      have hneU2 : (Icc (0 : ℝ) 1 ∩ U2).Nonempty :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, Set.mem_biUnion ⟨⟨zero_le_one, le_rfl⟩, hne1⟩ (Metric.mem_ball_self (hδf 1 ⟨zero_le_one, le_rfl⟩).1)⟩
      obtain ⟨t, ht, ht1, ht2⟩ := isPreconnected_Icc U1 U2 hU1 hU2 hcovU hneU1 hneU2
      obtain ⟨t1, ⟨ht1_m, ht1_eq⟩, hd1⟩ := Set.mem_iUnion₂.mp ht1
      obtain ⟨t2, ⟨ht2_m, ht2_ne⟩, hd2⟩ := Set.mem_iUnion₂.mp ht2
      exact ((hδf t2 ht2_m).2 t ht (by simpa [Metric.mem_ball, Real.dist_eq] using hd2)).2 ht2_ne
        (((hδf t1 ht1_m).2 t ht (by simpa [Metric.mem_ball, Real.dist_eq] using hd1)).1 ht1_eq)
    have hγ1 : γ 1 = p := by dsimp only [γ]; simp [hp.2]
    simpa [liftVia, f0, f1, hγ1] using h1_eq
  have hexI : ∀ w ∈ S_W, ∃ w₀ ∈ I, dist w w₀ < CP.sphereRad w₀ / 4 := fun w hw => by
    have hmem := hIcov hw; simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨w₀, hw₀I, hdist⟩ := hmem; exact ⟨w₀, hw₀I, hdist⟩
  let pickI : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun w => if h : w ∈ S_W then (hexI w h).choose else 0
  have hpickI : ∀ w (hw : w ∈ S_W), pickI w ∈ I ∧ dist w (pickI w) < CP.sphereRad (pickI w) / 4 := fun w hw => by
    dsimp only [pickI]; rw [dif_pos hw]; exact (hexI w hw).choose_spec
  let lift : CP.SphereCov hA → EuclideanSpace ℝ (Fin (k + 2)) → CP.SphereCov hA :=
    fun e p => liftVia (pickI (CP.sphereProj hA e)) e p
  have hlift_eq_via : ∀ {w₀ : EuclideanSpace ℝ (Fin (k + 2))} (hw₀I : w₀ ∈ I) (e : CP.SphereCov hA)
      {p : EuclideanSpace ℝ (Fin (k + 2))} (hp : p ∈ S_W),
      dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀ / 2 → dist p (CP.sphereProj hA e) < ρ →
      lift e p = liftVia w₀ e p := by
    intro w₀ hw₀I e p hp he0 hdp
    have hpI := hpickI (CP.sphereProj hA e) (CP.sphereProj_mem hA e)
    have hr1 := CP.sphereRad_pos (pickI (CP.sphereProj hA e))
    have hr2 := CP.sphereRad_pos w₀
    exact hliftVia_agree (hIS _ hpI.1) (hIS _ hw₀I) e hp
      (lt_trans hpI.2 (by linarith)) he0
      (lt_of_lt_of_le hdp (le_trans (hρ_le_I _ hpI.1) (by linarith)))
      (lt_of_lt_of_le hdp (le_trans (hρ_le_I _ hw₀I) (by linarith)))
      (lt_of_lt_of_le hdp (by linarith [hρ_16]))
  refine ⟨⟨CP.sphereProj hA, ρ, hρ_pos, fun e => CP.sphereProj_mem hA e, lift, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro e
    have hpI := hpickI (CP.sphereProj hA e) (CP.sphereProj_mem hA e)
    have hr1 := CP.sphereRad_pos (pickI (CP.sphereProj hA e))
    have hlt : dist (CP.sphereProj hA e) (pickI (CP.sphereProj hA e)) < CP.sphereRad (pickI (CP.sphereProj hA e)) :=
      lt_trans hpI.2 (by linarith)
    have hπr := CP.sphereProj_retract hA (hIS _ hpI.1) e hlt
    exact CP.sphereChart0_eq_of_retract hA hIH _ e (by rw [hπr]; exact hlt) (by rw [hπr])
  · intro e p hp hd
    have hpI := hpickI (CP.sphereProj hA e) (CP.sphereProj_mem hA e)
    have hr1 := CP.sphereRad_pos (pickI (CP.sphereProj hA e))
    have hlt : dist (CP.sphereProj hA e) (pickI (CP.sphereProj hA e)) < CP.sphereRad (pickI (CP.sphereProj hA e)) :=
      lt_trans hpI.2 (by linarith)
    have hdp0 : dist p (pickI (CP.sphereProj hA e)) < CP.sphereRad (pickI (CP.sphereProj hA e)) :=
      lt_of_le_of_lt (dist_triangle p (CP.sphereProj hA e) _) (by linarith [hpI.2, hρ_le_I _ hpI.1])
    exact (CP.sphereChart0_spec hA hIH _ hp (by rw [CP.sphereProj_retract hA (hIS _ hpI.1) e hlt]; exact hdp0)).1
  · intro e p₁ p₂ hp1 hp2 hd1 hd2
    have hpI := hpickI (CP.sphereProj hA e) (CP.sphereProj_mem hA e)
    set w₀ := pickI (CP.sphereProj hA e)
    have hr0 := CP.sphereRad_pos w₀
    have hlt_e : dist (CP.sphereProj hA e) w₀ < CP.sphereRad w₀ := lt_trans hpI.2 (by linarith)
    have hlt_p1 : dist p₁ w₀ < CP.sphereRad w₀ / 2 :=
      lt_of_le_of_lt (dist_triangle p₁ (CP.sphereProj hA e) w₀) (by linarith [hpI.2, hρ_le_I w₀ hpI.1])
    have hπr := CP.sphereProj_retract hA (hIS _ hpI.1) e hlt_e
    have hsp1 := CP.sphereChart0_spec hA hIH (CP.sphereRetract hA w₀ e) hp1 (by rw [hπr]; linarith)
    have hπ1 : CP.sphereProj hA (lift e p₁) = p₁ := hsp1.1
    have h1 := hlift_eq_via hpI.1 (lift e p₁) hp2 (by rw [hπ1]; exact hlt_p1) (by rw [hπ1]; linarith [hρ_pos])
    rw [h1]
    dsimp only [liftVia]
    have hret1 : CP.sphereRetract hA w₀ (lift e p₁) = CP.sphereRetract hA w₀ e := by
      have := hsp1.2; rwa [hπr] at this
    rw [hret1]
  · intro δ B hB w₁ w₂ hw1 hw2 hc1 hc2 hd
    let p₁ : CP.SphereRaw A := ⟨((δ, B), w₁), hB, hw1.1, hw1.2, hc1⟩
    let p₂ : CP.SphereRaw A := ⟨((δ, B), w₂), hB, hw2.1, hw2.2, hc2⟩
    have hpI := hpickI w₁ hw1
    set w₀ := pickI w₁
    have hr0 := CP.sphereRad_pos w₀
    have hlt1 : dist w₁ w₀ < CP.sphereRad w₀ := lt_trans hpI.2 (by linarith)
    have hlt2 : dist w₂ w₀ < CP.sphereRad w₀ :=
      lt_of_le_of_lt (dist_triangle w₂ w₁ w₀) (by linarith [hpI.2, hρ_le_I w₀ hpI.1])
    have hπr : CP.sphereProj hA (CP.sphereRetract hA w₀ (Quotient.mk _ p₁)) = w₀ :=
      CP.sphereProj_retract hA (hIS _ hpI.1) (Quotient.mk _ p₁) hlt1
    have hret_eq : CP.sphereRetract hA w₀ (Quotient.mk _ p₂) = CP.sphereRetract hA w₀ (Quotient.mk _ p₁) := by
      rw [CP.sphereRetract_mk hA (hIS _ hpI.1) p₂ hlt2, CP.sphereRetract_mk hA (hIS _ hpI.1) p₁ hlt1]
    exact CP.sphereChart0_eq_of_retract hA hIH (CP.sphereRetract hA w₀ (Quotient.mk _ p₁)) (Quotient.mk _ p₂)
      (by rw [hπr]; exact hlt2) (by rw [hπr]; exact hret_eq)

/-- Concatenation of two discrete chains in a `UniformCov`. -/
lemma chainLift_append {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) {e₀ e₁ e₂ : E}
    (h1 : ∃ (n : ℕ) (c : Fin (n + 1) → V), U.π e₀ = c 0 ∧ (∀ i, c i ∈ X) ∧
      (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧ U.chainLift n e₀ c = e₁)
    (h2 : ∃ (m : ℕ) (d : Fin (m + 1) → V), U.π e₁ = d 0 ∧ (∀ j, d j ∈ X) ∧
      (∀ j : Fin m, dist (d j.succ) (d j.castSucc) < U.ρ / 2) ∧ U.chainLift m e₁ d = e₂) :
    ∃ (N : ℕ) (f : Fin (N + 1) → V), U.π e₀ = f 0 ∧ (∀ i, f i ∈ X) ∧
      (∀ i : Fin N, dist (f i.succ) (f i.castSucc) < U.ρ / 2) ∧ U.chainLift N e₀ f = e₂ := by
  obtain ⟨n, c, hc0, hcX, hcstep, hce⟩ := h1
  obtain ⟨m, d, hd0, hdX, hdstep, hde⟩ := h2
  have hc_end : c (Fin.last n) = d 0 := by
    rw [← hd0, ← hce]; exact (U.π_chainLift n e₀ c hc0 hcX hcstep).symm
  let f : Fin (n + m + 1) → V := fun i =>
    if h : i.1 ≤ n then c ⟨i.1, Nat.lt_succ_of_le h⟩ else d ⟨i.1 - n, by omega⟩
  have hf_le : ∀ (j : ℕ) (hj : j ≤ n), f ⟨j, by omega⟩ = c ⟨j, Nat.lt_succ_of_le hj⟩ := fun j hj => by
    dsimp only [f]; exact dif_pos hj
  have hf_ge : ∀ (j : ℕ) (hj : j ≤ m), f ⟨n + j, by omega⟩ = d ⟨j, Nat.lt_succ_of_le hj⟩ := fun j hj => by
    dsimp only [f]
    by_cases h0 : j = 0
    · subst h0; rw [dif_pos (by omega)]; exact hc_end
    · rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hpref : U.chainLift n e₀ (fun i => f ⟨i.1, by omega⟩) = e₁ := by
    have : (fun i : Fin (n + 1) => f ⟨i.1, by omega⟩) = c := by
      ext i; exact hf_le i.1 (Nat.le_of_lt_succ i.2)
    rw [this, hce]
  have hlift_m : ∀ (r : ℕ) (hr : r ≤ m),
      U.chainLift (n + r) e₀ (fun i => f ⟨i.1, by omega⟩) = U.chainLift r e₁ (fun j => d ⟨j.1, by omega⟩) := by
    intro r; induction r with
    | zero => intro _; exact hpref
    | succ r ih =>
      intro hr
      change U.lift (U.chainLift (n + r) e₀ (fun i => f ⟨i.1, by omega⟩)) (f ⟨n + (r + 1), by omega⟩) =
        U.lift (U.chainLift r e₁ (fun j => d ⟨j.1, by omega⟩)) (d ⟨r + 1, by omega⟩)
      rw [ih (Nat.le_of_succ_le hr), hf_ge (r + 1) hr]
  refine ⟨n + m, f, by rw [hc0]; exact (hf_le 0 (Nat.zero_le n)).symm, fun i => by
    dsimp only [f]; split_ifs; exact hcX _; exact hdX _, fun i => ?_, ?_⟩
  · by_cases h : i.1 < n
    · have e1 : f i.castSucc = c ⟨i.1, by omega⟩ := hf_le i.1 (by omega)
      have e2 : f i.succ = c ⟨i.1 + 1, by omega⟩ := hf_le (i.1 + 1) (by omega)
      rw [e1, e2]; exact hcstep ⟨i.1, h⟩
    · have e1 : f i.castSucc = d ⟨i.1 - n, by omega⟩ := by
        have := hf_ge (i.1 - n) (by omega)
        convert this using 2; exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
      have e2 : f i.succ = d ⟨i.1 - n + 1, by omega⟩ := by
        have := hf_ge (i.1 - n + 1) (by omega)
        convert this using 2; exact Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [e1, e2]; exact hdstep ⟨i.1 - n, by omega⟩
  · simpa using (hlift_m m le_rfl).trans hde

private lemma starProjection_inner_eq {k : ℕ} (A : Finset (EuclideanSpace ℝ (Fin (k + 2))))
    (v u : EuclideanSpace ℝ (Fin (k + 2))) (hu : u ∈ faceSpan A) :
    ⟪u, (faceSpan A).starProjection v⟫ = ⟪u, v⟫ := by
  have h0' : ⟪v - (faceSpan A).starProjection v, u⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero (K := faceSpan A) v u hu
  rw [inner_sub_left, real_inner_comm u v, real_inner_comm u ((faceSpan A).starProjection v)] at h0'
  linarith

private lemma rev_chain {E V : Type*} [PseudoMetricSpace V] {X : Set V}
    (U : UniformCov (E := E) X) {e₁ e₂ : E}
    (h : ∃ (n : ℕ) (c : Fin (n + 1) → V), U.π e₁ = c 0 ∧ (∀ i, c i ∈ X) ∧
      (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧ U.chainLift n e₁ c = e₂) :
    ∃ (n : ℕ) (c : Fin (n + 1) → V), U.π e₂ = c 0 ∧ (∀ i, c i ∈ X) ∧
      (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧ U.chainLift n e₂ c = e₁ := by
  rcases h with ⟨n, c, hc0, hcX, hstep, hce⟩
  induction n generalizing e₂ with
  | zero =>
    subst hce; exact ⟨0, fun _ => U.π e₁, rfl, fun _ => U.mem_X e₁, fun i => i.elim0, rfl⟩
  | succ n ih =>
    set e_prev := U.chainLift n e₁ (fun i => c i.castSucc)
    have hπ_prev : U.π e_prev = c (Fin.last n).castSucc :=
      U.π_chainLift n e₁ (fun i => c i.castSucc) hc0 (fun i => hcX i.castSucc) (fun i => hstep i.castSucc)
    have hstep_last : dist (c (Fin.last (n + 1))) (U.π e_prev) < U.ρ / 2 := by
      rw [hπ_prev]; exact hstep (Fin.last n)
    have h1_back : U.lift e₂ (U.π e_prev) = e_prev := by
      rw [← hce]; exact U.lift_back (hcX _) hstep_last
    have hπ_e2 : U.π e₂ = c (Fin.last (n + 1)) := by
      rw [← hce]; exact U.π_lift e_prev _ (hcX _) (lt_trans hstep_last (by linarith [U.hρ]))
    have hseg : ∃ (m : ℕ) (d : Fin (m + 1) → V),
        U.π e₂ = d 0 ∧ (∀ j, d j ∈ X) ∧ (∀ j : Fin m, dist (d j.succ) (d j.castSucc) < U.ρ / 2) ∧
        U.chainLift m e₂ d = e_prev :=
      ⟨1, fun j => if j.1 = 0 then U.π e₂ else U.π e_prev, rfl,
        fun j => by fin_cases j <;> exact U.mem_X _,
        fun j => by fin_cases j; change dist (U.π e_prev) (U.π e₂) < U.ρ / 2; rw [hπ_e2, dist_comm]; exact hstep_last,
        h1_back⟩
    exact chainLift_append U hseg (ih (fun i => c i.castSucc) hc0 (fun i => hcX i.castSucc)
      (fun i => hstep i.castSucc) rfl)

private lemma sphere_same_cone_chain {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hc : 3 ≤ codim A)
    (U : UniformCov (E := CP.SphereCov hA) {w | w ∈ faceSpan A ∧ ‖w‖ = 1})
    (hUπ : U.π = CP.sphereProj hA)
    (hUcone : ∀ (δ : CP.Γ) (B : Finset (EuclideanSpace ℝ (Fin (k + 2)))) (hB : CP.CompRel A δ B)
      (w₁ w₂ : EuclideanSpace ℝ (Fin (k + 2))) (hw1 : w₁ ∈ faceSpan A ∧ ‖w₁‖ = 1)
      (hw2 : w₂ ∈ faceSpan A ∧ ‖w₂‖ = 1) (hc1 : w₁ ∈ cone B) (hc2 : w₂ ∈ cone B),
      dist w₂ w₁ < U.ρ →
      U.lift (Quotient.mk _ ⟨((δ, B), w₁), hB, hw1.1, hw1.2, hc1⟩) w₂ =
        Quotient.mk _ ⟨((δ, B), w₂), hB, hw2.1, hw2.2, hc2⟩)
    {ρ' : ℝ} (hρ'_pos : 0 < ρ') (hρ'_le : ρ' ≤ U.ρ)
    {δ : CP.Γ} {B : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hB : CP.CompRel A δ B)
    {w₁ w₂ : EuclideanSpace ℝ (Fin (k + 2))} (hw1 : w₁ ∈ faceSpan A ∧ ‖w₁‖ = 1)
    (hw2 : w₂ ∈ faceSpan A ∧ ‖w₂‖ = 1) (hc1 : w₁ ∈ cone B) (hc2 : w₂ ∈ intCone B) :
    let U' := U.shrink hρ'_pos hρ'_le
    ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
      U'.π (Quotient.mk _ ⟨((δ, B), w₁), hB, hw1.1, hw1.2, hc1⟩) = c 0 ∧
      (∀ i, c i ∈ ({w | w ∈ faceSpan A ∧ ‖w‖ = 1} : Set _)) ∧
      (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U'.ρ / 2) ∧
      U'.chainLift n (Quotient.mk _ ⟨((δ, B), w₁), hB, hw1.1, hw1.2, hc1⟩) c =
        Quotient.mk _ ⟨((δ, B), w₂), hB, hw2.1, hw2.2, fun u hu => (hc2 u hu).le⟩ := by
  intro U'
  have hB_ne : B.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hspan := CP.CompRel_faceSpan hA hB
    have hbot : faceSpan (∅ : Finset (EuclideanSpace ℝ (Fin (k + 2)))) = ⊥ := by simp [faceSpan]
    have : codim A = 0 := by dsimp only [codim]; rw [← hspan, hbot, finrank_bot]
    omega
  obtain ⟨u₀, hu₀⟩ := hB_ne
  let γ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun t =>
    ‖(1 - t) • w₁ + t • w₂‖⁻¹ • ((1 - t) • w₁ + t • w₂)
  have hγ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖(1 - t) • w₁ + t • w₂‖ := fun t ht => by
    refine norm_pos_iff.mpr fun h0 => ?_
    by_cases ht0 : t = 0
    · subst ht0; simp at h0; have := hw1.2; rw [h0, norm_zero] at this; norm_num at this
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h1 : ⟪u₀, (1 - t) • w₁ + t • w₂⟫ = 0 := by rw [h0, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right] at h1
      have ha : (1 - t) * ⟪u₀, w₁⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hc1 u₀ hu₀)
      have hb : t * ⟪u₀, w₂⟫ < 0 := mul_neg_of_pos_of_neg htpos (hc2 u₀ hu₀)
      linarith
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ faceSpan A ∧ ‖γ t‖ = 1) ∧ γ t ∈ cone B := fun t ht => by
    have hp := hγ_pos t ht
    refine ⟨⟨(faceSpan A).smul_mem _ ((faceSpan A).add_mem ((faceSpan A).smul_mem _ hw1.1) ((faceSpan A).smul_mem _ hw2.1)),
      by dsimp only [γ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']⟩,
      fun u hu => ?_⟩
    dsimp only [γ]; rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le)
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hc1 u hu))
        (mul_nonpos_of_nonneg_of_nonpos ht.1 (hc2 u hu).le))
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by
    have hlin : Continuous (fun t : ℝ => (1 - t) • w₁ + t • w₂) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    exact ((hlin.norm.continuousOn.inv₀ fun t ht => (hγ_pos t ht).ne').smul hlin.continuousOn)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δt, hδt, hδtp⟩ := hu (U'.ρ / 2) (half_pos U'.hρ)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δt)
  let N := max M 1
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hNstep : ∀ (n : ℕ) (hn : n < N), dist (γ (((n + 1 : ℕ) : ℝ) / N)) (γ ((n : ℝ) / N)) < U'.ρ / 2 := fun n hn => by
    refine hδtp _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hNreal.le⟩
      _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt hn) hNreal.le⟩ ?_
    rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
      abs_of_pos (div_pos one_pos hNreal), div_lt_iff₀ hNreal]
    have h1' : 1 / δt < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
    linarith [(div_lt_iff₀ hδt).mp h1']
  have hγ0 : γ 0 = w₁ := by dsimp only [γ]; simp [hw1.2]
  have hγ1 : γ 1 = w₂ := by dsimp only [γ]; simp [hw2.2]
  have hwalk : ∀ (n : ℕ) (hn : n ≤ N),
      U'.chainLift n (Quotient.mk _ ⟨((δ, B), w₁), hB, hw1.1, hw1.2, hc1⟩) (fun i => γ ((i.1 : ℝ) / N)) =
        Quotient.mk _ ⟨((δ, B), γ ((n : ℝ) / N)), hB, (hγ_mem _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hNreal.le⟩).1.1,
          (hγ_mem _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hNreal.le⟩).1.2,
          (hγ_mem _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hNreal.le⟩).2⟩ := by
    intro n; induction n with
    | zero =>
      intro _
      simp only [UniformCov.chainLift, Nat.cast_zero, zero_div]
      exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl hγ0.symm))
    | succ n ih =>
      intro hn
      change U'.lift (U'.chainLift n _ (fun i => γ ((i.1 : ℝ) / N))) (γ (((n + 1 : ℕ) : ℝ) / N)) = _
      rw [ih (Nat.le_of_succ_le hn)]
      have hm1 := hγ_mem ((n : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_succ_le hn) hNreal.le⟩
      have hm2 := hγ_mem (((n + 1 : ℕ) : ℝ) / N) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) hNreal.le⟩
      exact hUcone δ B hB _ _ hm1.1 hm2.1 hm1.2 hm2.2 (lt_trans (hNstep n hn) (by change ρ' / 2 < U.ρ; linarith [U.hρ, hρ'_le]))
  refine ⟨N, fun i => γ ((i.1 : ℝ) / N), by
    change U.π _ = γ ((0 : ℕ) / (N : ℝ)); rw [hUπ]; simp only [Nat.cast_zero, zero_div, hγ0]; rfl,
    fun i => (hγ_mem _ ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hNreal.le⟩).1,
    fun i => hNstep i.1 i.2, ?_⟩
  rw [hwalk N le_rfl]
  have heq : γ ((N : ℝ) / N) = w₂ := by rw [div_self hNreal.ne', hγ1]
  exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl heq))

private lemma sphere_exists_int_on_sphere {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (hc : 3 ≤ codim A) {B : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (hB : CP.IsFace B) (hspan : faceSpan B = faceSpan A) :
    ∃ w : EuclideanSpace ℝ (Fin (k + 2)), (w ∈ faceSpan A ∧ ‖w‖ = 1) ∧ w ∈ intCone B := by
  obtain ⟨v, hv⟩ := CP.isFace_intCone_nonempty hB
  set p := (faceSpan A).starProjection v
  have hp_int : p ∈ intCone B := fun u hu => by
    rw [starProjection_inner_eq A v u (hspan ▸ Submodule.subset_span hu)]; exact hv u hu
  have hB_ne : B.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hbot : faceSpan (∅ : Finset (EuclideanSpace ℝ (Fin (k + 2)))) = ⊥ := by simp [faceSpan]
    have : codim A = 0 := by dsimp only [codim]; rw [← hspan, hbot, finrank_bot]
    omega
  obtain ⟨u₀, hu₀⟩ := hB_ne
  have hp0 : p ≠ 0 := fun h0 => by have := hp_int u₀ hu₀; rw [h0, inner_zero_right] at this; linarith
  refine ⟨‖p‖⁻¹ • p, ⟨(faceSpan A).smul_mem _ (Submodule.starProjection_apply_mem (faceSpan A) v),
    by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp0)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]⟩,
    fun u hu => by rw [inner_smul_right]; exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hp0)) (hp_int u hu)⟩

private lemma sphere_comp_connected {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hc : 3 ≤ codim A)
    (U : UniformCov (E := CP.SphereCov hA) {w | w ∈ faceSpan A ∧ ‖w‖ = 1})
    (hUπ : U.π = CP.sphereProj hA)
    (hUcone : ∀ (δ : CP.Γ) (B : Finset (EuclideanSpace ℝ (Fin (k + 2)))) (hB : CP.CompRel A δ B)
      (w₁ w₂ : EuclideanSpace ℝ (Fin (k + 2))) (hw1 : w₁ ∈ faceSpan A ∧ ‖w₁‖ = 1)
      (hw2 : w₂ ∈ faceSpan A ∧ ‖w₂‖ = 1) (hc1 : w₁ ∈ cone B) (hc2 : w₂ ∈ cone B),
      dist w₂ w₁ < U.ρ →
      U.lift (Quotient.mk _ ⟨((δ, B), w₁), hB, hw1.1, hw1.2, hc1⟩) w₂ =
        Quotient.mk _ ⟨((δ, B), w₂), hB, hw2.1, hw2.2, hc2⟩)
    {ρ' : ℝ} (hρ'_pos : 0 < ρ') (hρ'_le : ρ' ≤ U.ρ)
    {p₀ : EuclideanSpace ℝ (Fin (k + 2))} (hp₀ : p₀ ∈ faceSpan A ∧ ‖p₀‖ = 1) (hp₀_int : p₀ ∈ intCone A)
    (e : CP.SphereCov hA) :
    let U' := U.shrink hρ'_pos hρ'_le
    let e₀ : CP.SphereCov hA := Quotient.mk _ ⟨((0, A), p₀), CompRel.base, hp₀.1, hp₀.2, fun u hu => (hp₀_int u hu).le⟩
    ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
      U'.π e₀ = c 0 ∧ (∀ i, c i ∈ ({w | w ∈ faceSpan A ∧ ‖w‖ = 1} : Set _)) ∧
      (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U'.ρ / 2) ∧ U'.chainLift n e₀ c = e := by
  intro U' e₀
  induction e using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨⟨⟨δ, B⟩, w⟩, hB, hw1, hw2, hcw⟩
    dsimp only at hB hw1 hw2 hcw
    revert w hw1 hw2 hcw
    induction hB with
    | base =>
      intro w hw1 hw2 hcw
      exact rev_chain U' (CP.sphere_same_cone_chain hA hc U hUπ hUcone hρ'_pos hρ'_le CompRel.base ⟨hw1, hw2⟩ hp₀ hcw hp₀_int)
    | @step δ' B' hprev u hu ih =>
      intro w hw1 hw2 hcw
      have hB'_f := CP.CompRel_isFace hA hprev
      have hB'_span := CP.CompRel_faceSpan hA hprev
      have huH := CP.isFace_subset_H hB'_f hu
      obtain ⟨xB, hxB_P, hxB_act⟩ := CP.CompRel_isFace hA hprev
      set d_wall := CP.c u - xB
      have hd_u : ⟪u, d_wall⟫ = 0 := by
        have hu_act : u ∈ activeNormals CP.S xB := hxB_act.symm ▸ hu
        rw [inner_sub_right, (CP.hc_rel u huH).2.1, (mem_activeNormals.mp hu_act).2, sub_self]
      have hd_lt : ∀ u' ∈ B', u' ≠ u → ⟪u', d_wall⟫ < 0 := fun u' hu' hne' => by
        have hu'_act : u' ∈ activeNormals CP.S xB := hxB_act.symm ▸ hu'
        rw [inner_sub_right, (mem_activeNormals.mp hu'_act).2]
        linarith [(CP.hc_rel u huH).2.2 u' (CP.isFace_subset_H ⟨xB, hxB_P, hxB_act⟩ hu') hne']
      have hex_other : ∃ u' ∈ B', u' ≠ u := by
        by_contra hall; push Not at hall
        have hle : faceSpan B' ≤ Submodule.span ℝ ({u} : Set _) :=
          Submodule.span_le.mpr fun u' hu' => by rw [hall u' hu']; exact Submodule.subset_span (mem_singleton u)
        have h1 := Submodule.finrank_mono hle
        have h2 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set _)) ≤ 1 := finrank_span_le_card _
        rw [hB'_span] at h1; dsimp only [codim] at hc; omega
      obtain ⟨u', hu', hne'⟩ := hex_other
      set p_w := (faceSpan A).starProjection d_wall
      have hp_w0 : p_w ≠ 0 := fun h0 => by
        have := hd_lt u' hu' hne'
        rw [← starProjection_inner_eq A d_wall u' (hB'_span ▸ Submodule.subset_span hu'),
          show (faceSpan A).starProjection d_wall = p_w from rfl, h0, inner_zero_right] at this
        linarith
      let wf : EuclideanSpace ℝ (Fin (k + 2)) := ‖p_w‖⁻¹ • p_w
      have hwf_S : wf ∈ faceSpan A ∧ ‖wf‖ = 1 :=
        ⟨(faceSpan A).smul_mem _ (Submodule.starProjection_apply_mem (faceSpan A) d_wall),
        by dsimp only [wf]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp_w0)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp_w0)]⟩
      have hwf_cone : wf ∈ cone B' := fun u'' hu'' => by
        dsimp only [wf]; rw [inner_smul_right, starProjection_inner_eq A d_wall u'' (hB'_span ▸ Submodule.subset_span hu'')]
        by_cases heq : u'' = u
        · rw [heq, hd_u, mul_zero]
        · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hd_lt u'' hu'' heq).le
      have hwf_act : activeAt B' wf = {u} := by
        ext u''; simp only [activeAt, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hu'', h0'⟩
          by_contra hne''; dsimp only [wf] at h0'
          rw [inner_smul_right, starProjection_inner_eq A d_wall u'' (hB'_span ▸ Submodule.subset_span hu'')] at h0'
          exact (hd_lt u'' hu'' hne'').ne ((mul_eq_zero.mp h0').resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hp_w0)))
        · intro heq; rw [heq]; refine ⟨hu, ?_⟩
          dsimp only [wf]; rw [inner_smul_right, starProjection_inner_eq A d_wall u (hB'_span ▸ Submodule.subset_span hu), hd_u, mul_zero]
      have hwf_sh := CP.shiftFace_activeAt hB'_f hwf_cone (hwf_act.symm ▸ Finset.mem_singleton_self u)
      have hwf_eq : (Quotient.mk (CP.sphereSetoid hA) ⟨((δ', B'), wf), hprev, hwf_S.1, hwf_S.2, hwf_cone⟩ : CP.SphereCov hA) =
          Quotient.mk _ ⟨((δ' + CP.gen u, CP.shiftFace B' u), wf), CompRel.step hprev u hu, hwf_S.1, hwf_S.2, hwf_sh.1⟩ := by
        apply Quotient.sound; refine ⟨rfl, ?_⟩
        change CP.CompRel (activeAt B' wf) ((δ' + CP.gen u) - δ') (activeAt (CP.shiftFace B' u) wf)
        rw [add_sub_cancel_left, hwf_sh.2, hwf_act]
        have := CompRel.step (CP := CP) (A := {u}) CompRel.base u (Finset.mem_singleton_self u)
        rwa [zero_add] at this
      obtain ⟨w_int, hw_int_S, hw_int_cone⟩ := CP.sphere_exists_int_on_sphere hc (CP.shiftFace_isFace hB'_f hu)
        (by rw [CP.faceSpan_shiftFace hB'_f hu, hB'_span])
      have h1 := ih wf hwf_S.1 hwf_S.2 hwf_cone
      rw [hwf_eq] at h1
      have h2 := CP.sphere_same_cone_chain hA hc U hUπ hUcone hρ'_pos hρ'_le (CompRel.step hprev u hu) hwf_S hw_int_S hwf_sh.1 hw_int_cone
      have h3 := rev_chain U' (CP.sphere_same_cone_chain hA hc U hUπ hUcone hρ'_pos hρ'_le (CompRel.step hprev u hu) ⟨hw1, hw2⟩ hw_int_S hcw hw_int_cone)
      exact chainLift_append U' (chainLift_append U' h1 h2) h3

/-- Inductive step of Venkov–McMullen star-tiling: for `3 ≤ codim A`, the spherical link covering
`SphereCov hA → S_W` is bijective, yielding covering, disjoint open cones, and finiteness of `CompRel A`. -/
lemma starTiled_step {A : Finset (EuclideanSpace ℝ (Fin (k + 2)))} (hA : CP.IsFace A)
    (hc : 3 ≤ codim A)
    (hIH : ∀ B, CP.IsFace B → codim B < codim A → CP.IsStarTiled B) :
    CP.IsStarTiled A := by
  classical
  let S_W : Set (EuclideanSpace ℝ (Fin (k + 2))) := {w | w ∈ faceSpan A ∧ ‖w‖ = 1}
  obtain ⟨U, hUπ, hUcone⟩ := CP.sphere_exists_uniformCov hA hIH
  obtain ⟨p₀, hp₀, hp₀_int⟩ := CP.sphere_exists_int_on_sphere hc hA rfl
  let e₀ : CP.SphereCov hA := Quotient.mk _ ⟨((0, A), p₀), CompRel.base, hp₀.1, hp₀.2, fun u hu => (hp₀_int u hu).le⟩
  obtain ⟨σ, hσ0, hσπ, hσlift⟩ := U.section_of_sphere hc p₀ hp₀ e₀ (by rw [hUπ]; rfl)
  let ρ' := min (U.ρ / 2) (1 / 8)
  have hρ'_pos : 0 < ρ' := lt_min (half_pos U.hρ) (by norm_num)
  have hρ'_le : ρ' ≤ U.ρ := le_trans (min_le_left _ _) (by linarith [U.hρ])
  let U' := U.shrink hρ'_pos hρ'_le
  have hinj : Function.Injective (CP.sphereProj hA) := by
    have := U'.injective_of_section σ (fun w hw => hσπ w hw.1 hw.2)
      (fun w₁ hw1 w₂ hw2 hd => hσlift w₁ hw1.1 hw1.2 w₂ hw2.1 hw2.2
        (lt_of_lt_of_le hd (by
          change ρ' / 2 ≤ min (U.ρ / 4) (1 / 16)
          exact le_min (by linarith [min_le_left (U.ρ / 2) (1 / 8)]) (by linarith [min_le_right (U.ρ / 2) (1 / 8)]))))
      e₀ (by rw [show U'.π e₀ = p₀ by rw [show U'.π = U.π from rfl, hUπ]; rfl, hσ0])
      (fun e => CP.sphere_comp_connected hA hc U hUπ hUcone hρ'_pos hρ'_le hp₀ hp₀_int e)
    rwa [show U'.π = CP.sphereProj hA from hUπ] at this
  -- Deduce covering, disjoint open cones, and finiteness of `CompRel A`!
  have hcov_V : ∀ w : EuclideanSpace ℝ (Fin (k + 2)), ∃ δ B, CP.CompRel A δ B ∧ w ∈ cone B := by
    intro w
    set p := (faceSpan A).starProjection w
    by_cases hp0 : p = 0
    · refine ⟨0, A, CompRel.base, fun u hu => ?_⟩
      rw [← starProjection_inner_eq A w u (Submodule.subset_span hu), show (faceSpan A).starProjection w = p from rfl, hp0, inner_zero_right]
    · let w' : EuclideanSpace ℝ (Fin (k + 2)) := ‖p‖⁻¹ • p
      have hw' : w' ∈ S_W := ⟨(faceSpan A).smul_mem _ (Submodule.starProjection_apply_mem (faceSpan A) w),
        by dsimp only [w']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp0)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]⟩
      obtain ⟨q, hq⟩ := Quotient.exists_rep (σ w')
      have hqπ : q.1.2 = w' := by
        have := hσπ w' hw'.1 hw'.2; rw [hUπ, ← hq] at this; exact this
      refine ⟨q.1.1.1, q.1.1.2, q.2.1, fun u hu => ?_⟩
      have h1 := (hqπ ▸ q.2.2.2.2) u hu
      dsimp only [w'] at h1; rw [inner_smul_right] at h1
      have h2 := nonpos_of_mul_nonpos_right h1 (inv_pos.mpr (norm_pos_iff.mpr hp0))
      rwa [starProjection_inner_eq A w u (CP.CompRel_faceSpan hA q.2.1 ▸ Submodule.subset_span hu)] at h2
  have hdisj_int : ∀ δ₁ B₁ δ₂ B₂, CP.CompRel A δ₁ B₁ → CP.CompRel A δ₂ B₂ →
      (intCone B₁ ∩ intCone B₂).Nonempty → δ₁ = δ₂ ∧ B₁ = B₂ := by
    intro δ₁ B₁ δ₂ B₂ h1 h2 ⟨w, hw1, hw2⟩
    set p := (faceSpan A).starProjection w
    have hB1_ne : B₁.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
      have hspan := CP.CompRel_faceSpan hA h1
      have hbot : faceSpan (∅ : Finset (EuclideanSpace ℝ (Fin (k + 2)))) = ⊥ := by simp [faceSpan]
      have : codim A = 0 := by dsimp only [codim]; rw [← hspan, hbot, finrank_bot]
      omega
    obtain ⟨u₀, hu₀⟩ := hB1_ne
    have hp0 : p ≠ 0 := fun h0 => by
      have := hw1 u₀ hu₀
      rw [← starProjection_inner_eq A w u₀ (CP.CompRel_faceSpan hA h1 ▸ Submodule.subset_span hu₀),
        show (faceSpan A).starProjection w = p from rfl, h0, inner_zero_right] at this
      linarith
    let w' : EuclideanSpace ℝ (Fin (k + 2)) := ‖p‖⁻¹ • p
    have hw' : w' ∈ S_W := ⟨(faceSpan A).smul_mem _ (Submodule.starProjection_apply_mem (faceSpan A) w),
      by dsimp only [w']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]⟩
    have hw'_int1 : w' ∈ intCone B₁ := fun u hu => by
      dsimp only [w']; rw [inner_smul_right, starProjection_inner_eq A w u (CP.CompRel_faceSpan hA h1 ▸ Submodule.subset_span hu)]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hp0)) (hw1 u hu)
    have hw'_int2 : w' ∈ intCone B₂ := fun u hu => by
      dsimp only [w']; rw [inner_smul_right, starProjection_inner_eq A w u (CP.CompRel_faceSpan hA h2 ▸ Submodule.subset_span hu)]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hp0)) (hw2 u hu)
    let e₁ : CP.SphereCov hA := Quotient.mk _ ⟨((δ₁, B₁), w'), h1, hw'.1, hw'.2, fun u hu => (hw'_int1 u hu).le⟩
    let e₂ : CP.SphereCov hA := Quotient.mk _ ⟨((δ₂, B₂), w'), h2, hw'.1, hw'.2, fun u hu => (hw'_int2 u hu).le⟩
    have heq := Quotient.exact (hinj (show CP.sphereProj hA e₁ = CP.sphereProj hA e₂ from rfl))
    have hact1 : activeAt B₁ w' = ∅ := by
      ext u; simp only [activeAt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hu; exact (hw'_int1 u hu).ne
    have hδ0 : δ₂ - δ₁ = 0 := by
      have hrel := heq.2
      change CP.CompRel (activeAt B₁ w') (δ₂ - δ₁) (activeAt B₂ w') at hrel
      rw [hact1] at hrel
      have : ∀ δ C, CP.CompRel ∅ δ C → δ = 0 ∧ C = ∅ := fun δ C h => by
        induction h with
        | base => exact ⟨rfl, rfl⟩
        | @step _ B _ u hu ih => rw [ih.2] at hu; exact (Finset.notMem_empty _ hu).elim
      exact (this _ _ hrel).1
    have hδeq : δ₁ = δ₂ := (sub_eq_zero.mp hδ0).symm
    exact ⟨hδeq, CP.CompRel_eq_of_fst_eq hA h1 (hδeq ▸ h2)⟩
  -- Finiteness of `CompRel A` via pairwise-disjoint positive-volume open cones in `Metric.ball 0 1`:
  have hfin : ({ p : CP.Γ × Finset (EuclideanSpace ℝ (Fin (k + 2))) | CP.CompRel A p.1 p.2 }).Finite := by
    let FacesFin := CP.H.powerset.filter (fun B => CP.IsFace B)
    have hvol_B : ∀ B ∈ FacesFin, 0 < (volume (intCone B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal := by
      intro B hB
      have hBf : CP.IsFace B := (Finset.mem_filter.mp hB).2
      have hopen : IsOpen (intCone B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) := by
        have heq : intCone B = ⋂ u ∈ B, {v | ⟪u, v⟫ < 0} := by ext v; simp [intCone]
        rw [heq]; exact (B.finite_toSet.isOpen_biInter fun u _ =>
          isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter Metric.isOpen_ball
      have hne : (intCone B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1).Nonempty := by
        obtain ⟨v, hv⟩ := CP.isFace_intCone_nonempty hBf
        let t : ℝ := 1 / (2 * (‖v‖ + 1))
        have ht : 0 < t := by positivity
        refine ⟨t • v, fun u hu => by rw [inner_smul_right]; exact mul_neg_of_pos_of_neg ht (hv u hu), ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
          show t * ‖v‖ = ‖v‖ / (2 * (‖v‖ + 1)) by dsimp only [t]; ring, div_lt_one (by positivity)]
        linarith [norm_nonneg v]
      exact ENNReal.toReal_pos (hopen.measure_pos volume hne).ne'
        ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
    have hAF : A ∈ FacesFin := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (CP.isFace_subset_H hA), hA⟩
    obtain ⟨Bmin, hBmin, hmin⟩ := FacesFin.exists_min_image
      (fun B => (volume (intCone B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal) ⟨A, hAF⟩
    set v₀ := (volume (intCone Bmin ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal
    have hv₀_pos : 0 < v₀ := hvol_B Bmin hBmin
    by_contra hinf
    obtain ⟨M, hM⟩ := exists_nat_gt ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal / v₀)
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
    have hdisj_F : Set.Pairwise (F : Set (CP.Γ × Finset (EuclideanSpace ℝ (Fin (k + 2))))) fun p q =>
        Disjoint (intCone p.2 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)
                 (intCone q.2 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) := by
      intro p hp q hq hne
      rw [Set.disjoint_left]; intro x hx1 hx2
      have heq := hdisj_int p.1 p.2 q.1 q.2 (hFsub hp) (hFsub hq) ⟨x, hx1.1, hx2.1⟩
      exact hne (Prod.ext heq.1 heq.2)
    have hmeas_F : ∀ p ∈ F, MeasurableSet (intCone p.2 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) := by
      intro p _
      have heq : intCone p.2 = ⋂ u ∈ p.2, {v | ⟪u, v⟫ < 0} := by ext v; simp [intCone]
      rw [heq]; exact ((p.2.finite_toSet.isOpen_biInter fun u _ =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter Metric.isOpen_ball).measurableSet
    have hsum_le : ∑ p ∈ F, volume (intCone p.2 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1) := by
      rw [← measure_biUnion_finset hdisj_F hmeas_F]
      exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
    have hsum_real : ∑ p ∈ F, (volume (intCone p.2 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal := by
      rw [← ENNReal.toReal_sum fun p _ => ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne]
      exact ENNReal.toReal_mono measure_ball_lt_top.ne hsum_le
    have hlow : (F.card : ℝ) * v₀ ≤ ∑ p ∈ F, (volume (intCone p.2 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal := by
      calc (F.card : ℝ) * v₀ = ∑ _ ∈ F, v₀ := by simp
        _ ≤ ∑ p ∈ F, (volume (intCone p.2 ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).toReal :=
            Finset.sum_le_sum fun p hp => hmin p.2 (Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (CP.isFace_subset_H (CP.CompRel_isFace hA (hFsub hp))), CP.CompRel_isFace hA (hFsub hp)⟩)
    rw [hFcard] at hlow
    have hlt := (div_lt_iff₀ hv₀_pos).mp hM
    have h1 : (M : ℝ) * v₀ < ((M + 1 : ℕ) : ℝ) * v₀ := by push_cast; nlinarith
    linarith
  exact ⟨hfin, hcov_V, hdisj_int⟩

/-- Venkov–McMullen Star-Tiling Theorem: EVERY face `A` of a centered parallelohedron is star-tiled. -/
theorem starTiled_all (A : Finset (EuclideanSpace ℝ (Fin (k + 2)))) (hA : CP.IsFace A) :
    CP.IsStarTiled A := by
  suffices h : ∀ (m : ℕ) (B : Finset (EuclideanSpace ℝ (Fin (k + 2)))),
      CP.IsFace B → codim B = m → CP.IsStarTiled B from h (codim A) A hA rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B hB hcm
    by_cases h0 : m = 0
    · subst h0; exact CP.starTiled_codim_zero hB hcm
    · by_cases h1 : m = 1
      · subst h1; exact CP.starTiled_codim_one hB hcm
      · by_cases h2 : m = 2
        · subst h2; exact CP.starTiled_codim_two hB hcm
        · exact CP.starTiled_step hB (by omega) fun C hC hlt => ih (codim C) (hcm ▸ hlt) C hC rfl

/- #### Section 6E: Global Polytope Covering `PolyCov`, Lattice Extraction, and Exposed-Face Contact -/

/-- Radius around `x₀` inside which every inactive facet hyperplane `⟪u, x₀⟫ < 1` remains strictly inactive. -/
noncomputable def polyRad (x₀ : EuclideanSpace ℝ (Fin (k + 2))) : ℝ := by
  classical
  let M := CP.H.filter fun u => ⟪u, x₀⟫ < 1
  exact if h : M.Nonempty
    then min 1 ((1 - ⟪(M.exists_min_image (fun u => (1 - ⟪u, x₀⟫) / (‖u‖ + 1)) h).choose, x₀⟫) /
                (‖(M.exists_min_image (fun u => (1 - ⟪u, x₀⟫) / (‖u‖ + 1)) h).choose‖ + 1))
    else 1

lemma polyRad_pos (x₀ : EuclideanSpace ℝ (Fin (k + 2))) : 0 < CP.polyRad x₀ := by
  classical
  dsimp only [polyRad]
  split_ifs with h
  · have hmem := (CP.H.filter (fun u => ⟪u, x₀⟫ < 1)).exists_min_image
      (fun u => (1 - ⟪u, x₀⟫) / (‖u‖ + 1)) h |>.choose_spec.1
    have hlt : ⟪_, x₀⟫ < 1 := (Finset.mem_filter.mp hmem).2
    exact lt_min one_pos (div_pos (sub_pos.mpr hlt) (by positivity))
  · exact one_pos

lemma polyRad_inner_lt {x₀ x u : EuclideanSpace ℝ (Fin (k + 2))} (hu : u ∈ CP.H)
    (hlt : ⟪u, x₀⟫ < 1) (hd : dist x x₀ < CP.polyRad x₀) : ⟪u, x⟫ < 1 := by
  classical
  have hle : CP.polyRad x₀ ≤ (1 - ⟪u, x₀⟫) / (‖u‖ + 1) := by
    dsimp only [polyRad]
    have hne : (CP.H.filter fun u' => ⟪u', x₀⟫ < 1).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
    rw [dif_pos hne]
    exact le_trans (min_le_right _ _) ((CP.H.filter fun u' => ⟪u', x₀⟫ < 1).exists_min_image
      (fun u' => (1 - ⟪u', x₀⟫) / (‖u'‖ + 1)) hne |>.choose_spec.2 u (Finset.mem_filter.mpr ⟨hu, hlt⟩))
  have hdist : ‖x - x₀‖ < (1 - ⟪u, x₀⟫) / (‖u‖ + 1) := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hd hle
  have hcs : ⟪u, x - x₀⟫ ≤ ‖u‖ * ‖x - x₀‖ := real_inner_le_norm u (x - x₀)
  have h1 : ‖u‖ * ‖x - x₀‖ < 1 - ⟪u, x₀⟫ := by
    have hpos : (0 : ℝ) < ‖u‖ + 1 := by positivity
    have hmul := (lt_div_iff₀ hpos).mp hdist
    nlinarith [norm_nonneg u, norm_nonneg (x - x₀)]
  rw [inner_sub_right] at hcs
  linarith

lemma polyRad_back {x₀ x : EuclideanSpace ℝ (Fin (k + 2))} (hx₀ : x₀ ∈ CP.P) (hx : x ∈ CP.P)
    (hd : dist x x₀ < CP.polyRad x₀) :
    x - x₀ ∈ cone (activeNormals CP.S x₀) ∧
      activeNormals CP.S x = activeAt (activeNormals CP.S x₀) (x - x₀) := by
  have hcone : x - x₀ ∈ cone (activeNormals CP.S x₀) := fun u hu => by
    have hu' := mem_activeNormals.mp hu
    rw [inner_sub_right, hu'.2]
    linarith [(mem_convexHull_iff_facetNormals CP.h0 x).mp hx u hu'.1]
  refine ⟨hcone, ?_⟩
  ext u; simp only [activeAt, Finset.mem_filter, mem_activeNormals]
  constructor
  · rintro ⟨huH, hux⟩
    have hle0 : ⟪u, x₀⟫ ≤ 1 := (mem_convexHull_iff_facetNormals CP.h0 x₀).mp hx₀ u huH
    have hux0 : ⟪u, x₀⟫ = 1 := le_antisymm hle0 (not_lt.mp fun hlt => (CP.polyRad_inner_lt huH hlt hd).ne hux)
    exact ⟨⟨huH, hux0⟩, by rw [inner_sub_right, hux, hux0, sub_self]⟩
  · rintro ⟨⟨huH, hux0⟩, hsub⟩
    rw [inner_sub_right] at hsub
    exact ⟨huH, by linarith⟩

lemma polyRad_fwd {x₀ x : EuclideanSpace ℝ (Fin (k + 2))} (hx₀ : x₀ ∈ CP.P)
    (hd : dist x x₀ < CP.polyRad x₀) (hcone : x - x₀ ∈ cone (activeNormals CP.S x₀)) :
    x ∈ CP.P ∧ activeNormals CP.S x = activeAt (activeNormals CP.S x₀) (x - x₀) := by
  have hx : x ∈ CP.P := by
    rw [mem_convexHull_iff_facetNormals CP.h0]
    intro u huH
    have hle0 : ⟪u, x₀⟫ ≤ 1 := (mem_convexHull_iff_facetNormals CP.h0 x₀).mp hx₀ u huH
    rcases lt_or_eq_of_le hle0 with hlt | heq
    · exact (CP.polyRad_inner_lt huH hlt hd).le
    · have hsub := hcone u (mem_activeNormals.mpr ⟨huH, heq⟩)
      rw [inner_sub_right, heq] at hsub; linarith
  exact ⟨hx, (CP.polyRad_back hx₀ hx hd).2⟩

/-- Uniform star radius around `x₀ ∈ CP.P`: minimum of `polyRad (x₀ - CP.φ δ)` over all
`(δ, B) ∈ CompRel (activeNormals CP.S x₀)`. Invariant under passing to any shifted representative! -/
noncomputable def starPolyRad (x₀ : EuclideanSpace ℝ (Fin (k + 2))) : ℝ := by
  classical
  exact if hx : x₀ ∈ CP.P then
    let S_fin := (CP.starTiled_all (activeNormals CP.S x₀) ⟨x₀, hx, rfl⟩).1.toFinset
    have hne : S_fin.Nonempty := ⟨(0, activeNormals CP.S x₀), Set.Finite.mem_toFinset _ |>.mpr CompRel.base⟩
    CP.polyRad (x₀ - CP.φ (S_fin.exists_min_image (fun p => CP.polyRad (x₀ - CP.φ p.1)) hne).choose.1)
  else 1

lemma starPolyRad_pos (x₀ : EuclideanSpace ℝ (Fin (k + 2))) : 0 < CP.starPolyRad x₀ := by
  classical
  dsimp only [starPolyRad]
  split_ifs with hx
  · exact CP.polyRad_pos _
  · exact one_pos

lemma starPolyRad_le {x₀ : EuclideanSpace ℝ (Fin (k + 2))} (hx₀ : x₀ ∈ CP.P)
    {δ : CP.Γ} {B : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (hrel : CP.CompRel (activeNormals CP.S x₀) δ B) :
    CP.starPolyRad x₀ ≤ CP.polyRad (x₀ - CP.φ δ) := by
  classical
  dsimp only [starPolyRad]; rw [dif_pos hx₀]
  set S_fin := (CP.starTiled_all (activeNormals CP.S x₀) ⟨x₀, hx₀, rfl⟩).1.toFinset
  have hne : S_fin.Nonempty := ⟨(0, activeNormals CP.S x₀), (Set.Finite.mem_toFinset _).mpr CompRel.base⟩
  exact (S_fin.exists_min_image (fun p => CP.polyRad (x₀ - CP.φ p.1)) hne).choose_spec.2
    (δ, B) ((Set.Finite.mem_toFinset _).mpr hrel)

lemma starPolyRad_le_self {x₀ : EuclideanSpace ℝ (Fin (k + 2))} (hx₀ : x₀ ∈ CP.P) :
    CP.starPolyRad x₀ ≤ CP.polyRad x₀ := by
  simpa using CP.starPolyRad_le hx₀ CompRel.base

lemma starPolyRad_shift {x₀ : EuclideanSpace ℝ (Fin (k + 2))} (hx₀ : x₀ ∈ CP.P)
    {δ : CP.Γ} {B : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
    (hrel : CP.CompRel (activeNormals CP.S x₀) δ B) :
    CP.starPolyRad (x₀ - CP.φ δ) = CP.starPolyRad x₀ := by
  have hx1_rel : x₀ - CP.φ δ ∈ CP.relintFace B := CP.CompRel_relint hrel x₀ ⟨hx₀, rfl⟩
  have hx1 : x₀ - CP.φ δ ∈ CP.P := hx1_rel.1
  have hact1 : activeNormals CP.S (x₀ - CP.φ δ) = B := hx1_rel.2
  have hle1 : ∀ {y₀ y₁ : EuclideanSpace ℝ (Fin (k + 2))} (hy₀ : y₀ ∈ CP.P)
      {δ' : CP.Γ} {B' : Finset (EuclideanSpace ℝ (Fin (k + 2)))}
      (hr : CP.CompRel (activeNormals CP.S y₀) δ' B') (hy1_eq : y₁ = y₀ - CP.φ δ'),
      CP.starPolyRad y₀ ≤ CP.starPolyRad y₁ := by
    classical
    intro y₀ y₁ hy₀ δ' B' hr hy1_eq
    subst hy1_eq
    have hy1_rel := CP.CompRel_relint hr y₀ ⟨hy₀, rfl⟩
    have hy1 : y₀ - CP.φ δ' ∈ CP.P := hy1_rel.1
    dsimp only [starPolyRad]; rw [dif_pos hy1]
    have hSfin := (CP.starTiled_all (activeNormals CP.S (y₀ - CP.φ δ')) ⟨y₀ - CP.φ δ', hy1, rfl⟩).1
    set S_fin := hSfin.toFinset
    have hne : S_fin.Nonempty := ⟨(0, activeNormals CP.S (y₀ - CP.φ δ')), hSfin.mem_toFinset.mpr CompRel.base⟩
    set p_min := (S_fin.exists_min_image (fun p => CP.polyRad ((y₀ - CP.φ δ') - CP.φ p.1)) hne).choose
    have hp_rel : CP.CompRel (activeNormals CP.S (y₀ - CP.φ δ')) p_min.1 p_min.2 :=
      hSfin.mem_toFinset.mp (S_fin.exists_min_image (fun p => CP.polyRad ((y₀ - CP.φ δ') - CP.φ p.1)) hne).choose_spec.1
    rw [hy1_rel.2] at hp_rel
    have htot : CP.CompRel (activeNormals CP.S y₀) (δ' + p_min.1) p_min.2 := CP.CompRel_trans hr hp_rel
    have heq : (y₀ - CP.φ δ') - CP.φ p_min.1 = y₀ - CP.φ (δ' + p_min.1) := by rw [map_add]; abel
    rw [heq]; exact CP.starPolyRad_le hy₀ htot
  refine le_antisymm ?_ (hle1 hx₀ hrel rfl)
  have hsymm : CP.CompRel (activeNormals CP.S (x₀ - CP.φ δ)) (-δ) (activeNormals CP.S x₀) := by
    rw [hact1]; exact CP.CompRel_symm ⟨x₀, hx₀, rfl⟩ hrel
  exact hle1 hx1 hsymm (by rw [map_neg]; abel)

/-- Raw point of the global polytope covering space: `(γ, x)` with `x ∈ CP.P`. -/
abbrev PolyRaw := { p : CP.Γ × EuclideanSpace ℝ (Fin (k + 2)) // p.2 ∈ CP.P }

/-- Glue `(γ₁, x₁)` and `(γ₂, x₂)` along shared faces via `CompRel`. -/
def polySetoid : Setoid CP.PolyRaw where
  r p₁ p₂ := CP.φ p₁.1.1 + p₁.1.2 = CP.φ p₂.1.1 + p₂.1.2 ∧
    CP.CompRel (activeNormals CP.S p₁.1.2) (p₂.1.1 - p₁.1.1) (activeNormals CP.S p₂.1.2)
  iseqv := {
    refl := fun _ => ⟨rfl, by rw [sub_self]; exact CompRel.base⟩
    symm := fun {p₁ p₂} h => ⟨h.1.symm, by
      have := CP.CompRel_symm ⟨p₁.1.2, p₁.2, rfl⟩ h.2
      rwa [neg_sub] at this⟩
    trans := fun {p₁ p₂ p₃} h12 h23 => ⟨h12.1.trans h23.1, by
      have := CP.CompRel_trans h12.2 h23.2
      rwa [show (p₂.1.1 - p₁.1.1) + (p₃.1.1 - p₂.1.1) = p₃.1.1 - p₁.1.1 by abel] at this⟩
  }

/-- Global covering space `PolyCov := (Γ × P) / ~`. -/
abbrev PolyCov := Quotient CP.polySetoid

noncomputable def polyProj : CP.PolyCov → EuclideanSpace ℝ (Fin (k + 2)) :=
  Quotient.lift (fun p => CP.φ p.1.1 + p.1.2) fun _ _ h => h.1

noncomputable def polyRadE : CP.PolyCov → ℝ :=
  Quotient.lift (fun p => CP.starPolyRad p.1.2) fun p₁ p₂ h => by
    have hshift : p₂.1.2 = p₁.1.2 - CP.φ (p₂.1.1 - p₁.1.1) := by
      rw [map_sub]; apply eq_sub_of_add_eq
      rw [show p₂.1.2 + (CP.φ p₂.1.1 - CP.φ p₁.1.1) = (CP.φ p₂.1.1 + p₂.1.2) - CP.φ p₁.1.1 by abel,
        ← h.1, add_sub_cancel_left]
    rw [hshift]; exact (CP.starPolyRad_shift p₁.2 h.2).symm

lemma polyRadE_pos (e : CP.PolyCov) : 0 < CP.polyRadE e :=
  Quotient.inductionOn e fun p => CP.starPolyRad_pos p.1.2

/-- Two points `e₀, e₁ ∈ PolyCov` share a common tile `γ`. -/
def InStar (e₀ e₁ : CP.PolyCov) : Prop :=
  ∃ (γ : CP.Γ) (x₀ x₁ : EuclideanSpace ℝ (Fin (k + 2))) (hx₀ : x₀ ∈ CP.P) (hx₁ : x₁ ∈ CP.P),
    e₀ = Quotient.mk CP.polySetoid ⟨(γ, x₀), hx₀⟩ ∧
    e₁ = Quotient.mk CP.polySetoid ⟨(γ, x₁), hx₁⟩

lemma polyChart0_exists (e₀ : CP.PolyCov) {q : EuclideanSpace ℝ (Fin (k + 2))}
    (hd : dist q (CP.polyProj e₀) < CP.polyRadE e₀) :
    ∃ e₁ : CP.PolyCov, CP.polyProj e₁ = q ∧ CP.InStar e₀ e₁ := by
  induction e₀ using Quotient.inductionOn with
  | h p₀ =>
    rcases p₀ with ⟨⟨γ₀, x₀⟩, hx₀⟩
    set w := q - (CP.φ γ₀ + x₀)
    have hw_norm : ‖w‖ < CP.starPolyRad x₀ := by
      change dist q (CP.φ γ₀ + x₀) < CP.starPolyRad x₀ at hd
      rwa [dist_eq_norm] at hd
    obtain ⟨δ', B', hrel, hwB'⟩ := (CP.starTiled_all (activeNormals CP.S x₀) ⟨x₀, hx₀, rfl⟩).2.1 w
    have hx0'_rel := CP.CompRel_relint hrel x₀ ⟨hx₀, rfl⟩
    set x₀' := x₀ - CP.φ δ'
    have hd' : dist (x₀' + w) x₀' < CP.polyRad x₀' := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hw_norm (CP.starPolyRad_le hx₀ hrel)
    have hfwd := CP.polyRad_fwd hx0'_rel.1 hd' (by rw [add_sub_cancel_left, hx0'_rel.2]; exact hwB')
    refine ⟨Quotient.mk _ ⟨(γ₀ + δ', x₀' + w), hfwd.1⟩, ?_,
      γ₀ + δ', x₀', x₀' + w, hx0'_rel.1, hfwd.1, ?_, rfl⟩
    · change CP.φ (γ₀ + δ') + (x₀' + w) = q
      rw [map_add]; dsimp only [x₀', w]; abel
    · apply Quotient.sound
      refine ⟨by rw [map_add]; dsimp only [x₀']; abel, ?_⟩
      change CP.CompRel (activeNormals CP.S x₀) ((γ₀ + δ') - γ₀) (activeNormals CP.S x₀')
      rw [add_sub_cancel_left, hx0'_rel.2]; exact hrel

lemma polyChart0_unique (e₀ e₁ e₂ : CP.PolyCov) {q : EuclideanSpace ℝ (Fin (k + 2))}
    (h1 : CP.polyProj e₁ = q) (h2 : CP.polyProj e₂ = q)
    (hd : dist q (CP.polyProj e₀) < CP.polyRadE e₀)
    (hs1 : CP.InStar e₀ e₁) (hs2 : CP.InStar e₀ e₂) : e₁ = e₂ := by
  rcases hs1 with ⟨γ₁, x₀₁, x₁, hx₀₁, hx₁, he01, he1⟩
  rcases hs2 with ⟨γ₂, x₀₂, x₂, hx₀₂, hx₂, he02, he2⟩
  subst he1; subst he2
  have h0eq := Quotient.exact (he01.symm.trans he02)
  change CP.φ γ₁ + x₀₁ = CP.φ γ₂ + x₀₂ ∧
    CP.CompRel (activeNormals CP.S x₀₁) (γ₂ - γ₁) (activeNormals CP.S x₀₂) at h0eq
  set w := q - CP.polyProj e₀
  have hx1_eq : x₁ = x₀₁ + w := by
    have hq1 : CP.φ γ₁ + x₁ = q := h1
    have hq0 : CP.φ γ₁ + x₀₁ = CP.polyProj e₀ := congrArg CP.polyProj he01.symm
    dsimp only [w]; rw [← hq1, ← hq0]; abel
  have hx2_eq : x₂ = x₀₂ + w := by
    have hq2 : CP.φ γ₂ + x₂ = q := h2
    have hq0 : CP.φ γ₂ + x₀₂ = CP.polyProj e₀ := congrArg CP.polyProj he02.symm
    dsimp only [w]; rw [← hq2, ← hq0]; abel
  have hrad1 : dist x₁ x₀₁ < CP.polyRad x₀₁ := by
    rw [hx1_eq, dist_eq_norm, add_sub_cancel_left]
    have hre1 : CP.polyRadE e₀ = CP.starPolyRad x₀₁ := congrArg CP.polyRadE he01
    exact lt_of_lt_of_le (by simpa [w, dist_eq_norm, hre1] using hd) (CP.starPolyRad_le_self hx₀₁)
  have hrad2 : dist x₂ x₀₂ < CP.polyRad x₀₂ := by
    rw [hx2_eq, dist_eq_norm, add_sub_cancel_left]
    have hre2 : CP.polyRadE e₀ = CP.starPolyRad x₀₂ := congrArg CP.polyRadE he02
    exact lt_of_lt_of_le (by simpa [w, dist_eq_norm, hre2] using hd) (CP.starPolyRad_le_self hx₀₂)
  have hb1 := CP.polyRad_back hx₀₁ hx₁ hrad1
  have hb2 := CP.polyRad_back hx₀₂ hx₂ hrad2
  rw [hx1_eq, add_sub_cancel_left] at hb1
  rw [hx2_eq, add_sub_cancel_left] at hb2
  have hcomp := CP.mem_comp_of_cone_inter ⟨x₀₁, hx₀₁, rfl⟩ (CP.starTiled_all _ ⟨x₀₁, hx₀₁, rfl⟩)
    CompRel.base h0eq.2 hb1.1 hb2.1 (CP.starTiled_all _ (CP.activeAt_isFace ⟨x₀₁, hx₀₁, rfl⟩ hb1.1))
  rw [sub_zero, ← hb1.2, ← hb2.2, ← hx1_eq, ← hx2_eq] at hcomp
  exact Quotient.sound ⟨h1.trans h2.symm, hcomp⟩

noncomputable def polyChart0 (e₀ : CP.PolyCov) (q : EuclideanSpace ℝ (Fin (k + 2))) : CP.PolyCov := by
  classical
  exact if h : dist q (CP.polyProj e₀) < CP.polyRadE e₀
    then (CP.polyChart0_exists e₀ h).choose
    else e₀

lemma polyChart0_spec (e₀ : CP.PolyCov) {q : EuclideanSpace ℝ (Fin (k + 2))}
    (hd : dist q (CP.polyProj e₀) < CP.polyRadE e₀) :
    CP.polyProj (CP.polyChart0 e₀ q) = q ∧ CP.InStar e₀ (CP.polyChart0 e₀ q) := by
  dsimp only [polyChart0]; rw [dif_pos hd]
  exact (CP.polyChart0_exists e₀ hd).choose_spec

lemma polyChart0_eq_of_inStar (e₀ e₁ : CP.PolyCov)
    (hd : dist (CP.polyProj e₁) (CP.polyProj e₀) < CP.polyRadE e₀) (hs : CP.InStar e₀ e₁) :
    CP.polyChart0 e₀ (CP.polyProj e₁) = e₁ := by
  obtain ⟨hπ, hs0⟩ := CP.polyChart0_spec e₀ hd
  exact CP.polyChart0_unique e₀ _ e₁ hπ rfl hd hs0 hs

lemma polyChart0_sub (e₀ : CP.PolyCov) {q₁ q₂ : EuclideanSpace ℝ (Fin (k + 2))}
    (hd1 : dist q₁ (CP.polyProj e₀) < CP.polyRadE e₀)
    (hd2 : dist q₂ (CP.polyProj e₀) < CP.polyRadE e₀)
    (hd12 : dist q₂ q₁ < CP.polyRadE (CP.polyChart0 e₀ q₁)) :
    CP.polyChart0 (CP.polyChart0 e₀ q₁) q₂ = CP.polyChart0 e₀ q₂ := by
  set e₁ := CP.polyChart0 e₀ q₁
  obtain ⟨hπ1, hs01⟩ := CP.polyChart0_spec e₀ hd1
  set e₂ := CP.polyChart0 e₁ q₂
  obtain ⟨hπ2, hs12⟩ := CP.polyChart0_spec e₁ (by rwa [hπ1])
  obtain ⟨hπ2', hs02'⟩ := CP.polyChart0_spec e₀ hd2
  refine CP.polyChart0_unique e₀ e₂ (CP.polyChart0 e₀ q₂) hπ2 hπ2' hd2 ?_ hs02'
  -- Prove `InStar e₀ e₂` by lifting `CompRel` from `e₁` to `e₀`!
  rcases hs01 with ⟨γ₁, x₀₁, x₁, hx₀₁, hx₁, he0, he1a⟩
  rcases hs12 with ⟨γ₂, x₁', x₂, hx₁', hx₂, he1b, he2⟩
  have h1eq := Quotient.exact (he1a.symm.trans he1b)
  change CP.φ γ₁ + x₁ = CP.φ γ₂ + x₁' ∧
    CP.CompRel (activeNormals CP.S x₁) (γ₂ - γ₁) (activeNormals CP.S x₁') at h1eq
  have hd_x1 : dist x₁ x₀₁ < CP.polyRad x₀₁ := by
    have hre : CP.polyRadE e₀ = CP.starPolyRad x₀₁ := congrArg CP.polyRadE he0
    have hq1 : CP.φ γ₁ + x₁ = q₁ := by rw [← hπ1, he1a]; rfl
    have hq0 : CP.φ γ₁ + x₀₁ = CP.polyProj e₀ := congrArg CP.polyProj he0.symm
    have heq_sub : x₁ - x₀₁ = q₁ - CP.polyProj e₀ := by rw [← hq1, ← hq0]; abel
    rw [dist_eq_norm, heq_sub, ← dist_eq_norm]
    exact lt_of_lt_of_le (hre ▸ hd1) (CP.starPolyRad_le_self hx₀₁)
  have hb1 := CP.polyRad_back hx₀₁ hx₁ hd_x1
  have hcomp_lift : CP.CompRel (activeAt (activeNormals CP.S x₀₁) (x₁ - x₀₁)) (γ₂ - γ₁) (activeNormals CP.S x₁') := by
    rw [← hb1.2]; exact h1eq.2
  obtain ⟨B₂, hB₂, _, _⟩ := CP.CompRel_lift_activeAt ⟨x₀₁, hx₀₁, rfl⟩ hb1.1 hcomp_lift
  have hx02_rel := CP.CompRel_relint hB₂ x₀₁ ⟨hx₀₁, rfl⟩
  refine ⟨γ₂, x₀₁ - CP.φ (γ₂ - γ₁), x₂, hx02_rel.1, hx₂, ?_, he2⟩
  rw [he0]; apply Quotient.sound
  refine ⟨by change CP.φ γ₁ + x₀₁ = CP.φ γ₂ + (x₀₁ - CP.φ (γ₂ - γ₁)); rw [map_sub]; abel, ?_⟩
  change CP.CompRel (activeNormals CP.S x₀₁) (γ₂ - γ₁) (activeNormals CP.S (x₀₁ - CP.φ (γ₂ - γ₁)))
  rw [hx02_rel.2]; exact hB₂

lemma polyChart0_agree (e₁ e₂ : CP.PolyCov) {q p : EuclideanSpace ℝ (Fin (k + 2))}
    (hdq1 : dist q (CP.polyProj e₁) < CP.polyRadE e₁)
    (hdq2 : dist q (CP.polyProj e₂) < CP.polyRadE e₂)
    (hdp1 : dist p (CP.polyProj e₁) < CP.polyRadE e₁)
    (hdp2 : dist p (CP.polyProj e₂) < CP.polyRadE e₂)
    (heq : CP.polyChart0 e₁ q = CP.polyChart0 e₂ q) :
    CP.polyChart0 e₁ p = CP.polyChart0 e₂ p := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun t => (1 - t) • q + t • p
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hγ_in1 : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (CP.polyProj e₁) < CP.polyRadE e₁ := fun t ht =>
    (convex_ball (CP.polyProj e₁) (CP.polyRadE e₁)) hdq1 hdp1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_in2 : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) (CP.polyProj e₂) < CP.polyRadE e₂ := fun t ht =>
    (convex_ball (CP.polyProj e₂) (CP.polyRadE e₂)) hdq2 hdp2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let f₁ : ℝ → CP.PolyCov := fun t => CP.polyChart0 e₁ (γ t)
  let f₂ : ℝ → CP.PolyCov := fun t => CP.polyChart0 e₂ (γ t)
  have hf_sub : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, dist t t₀ < δ →
      f₁ t = CP.polyChart0 (f₁ t₀) (γ t) ∧ f₂ t = CP.polyChart0 (f₂ t₀) (γ t) ∧
      dist (γ t) (γ t₀) < min (CP.polyRadE (f₁ t₀)) (CP.polyRadE (f₂ t₀)) := by
    intro t₀ ht₀
    set r₀ := min (CP.polyRadE (f₁ t₀)) (CP.polyRadE (f₂ t₀))
    have hr₀ : 0 < r₀ := lt_min (CP.polyRadE_pos _) (CP.polyRadE_pos _)
    obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt r₀ hr₀
    refine ⟨δ, hδ, fun t ht hdt => ?_⟩
    have hgt : dist (γ t) (γ t₀) < r₀ := hδp hdt
    refine ⟨(CP.polyChart0_sub e₁ (hγ_in1 t₀ ht₀) (hγ_in1 t ht) (lt_of_lt_of_le hgt (min_le_left _ _))).symm,
      (CP.polyChart0_sub e₂ (hγ_in2 t₀ ht₀) (hγ_in2 t ht) (lt_of_lt_of_le hgt (min_le_right _ _))).symm, hgt⟩
  have hsep : ∀ {a b c : CP.PolyCov}, CP.polyProj a = CP.polyProj b →
      dist (CP.polyProj c) (CP.polyProj a) < min (CP.polyRadE a) (CP.polyRadE b) →
      CP.InStar a c → CP.InStar b c → a = b := by
    intro a b c hπab hrad hsa hsb
    rcases hsa with ⟨γ₁, xa, xc1, hxa, hxc1, ha, hc1⟩
    rcases hsb with ⟨γ₂, xb, xc2, hxb, hxc2, hb, hc2⟩
    have hceq := Quotient.exact (hc1.symm.trans hc2)
    change CP.φ γ₁ + xc1 = CP.φ γ₂ + xc2 ∧
      CP.CompRel (activeNormals CP.S xc1) (γ₂ - γ₁) (activeNormals CP.S xc2) at hceq
    have hπeq : CP.φ γ₁ + xa = CP.φ γ₂ + xb := by
      have h1 : CP.φ γ₁ + xa = CP.polyProj a := congrArg CP.polyProj ha.symm
      have h2 : CP.φ γ₂ + xb = CP.polyProj b := congrArg CP.polyProj hb.symm
      rw [h1, h2, hπab]
    have hda : dist xc1 xa < CP.polyRad xa := by
      have h1 : CP.φ γ₁ + xc1 = CP.polyProj c := congrArg CP.polyProj hc1.symm
      have h2 : CP.φ γ₁ + xa = CP.polyProj a := congrArg CP.polyProj ha.symm
      have hsub : xc1 - xa = CP.polyProj c - CP.polyProj a := by rw [← h1, ← h2]; abel
      have hre : CP.polyRadE a = CP.starPolyRad xa := congrArg CP.polyRadE ha
      rw [dist_eq_norm, hsub, ← dist_eq_norm]
      exact lt_of_lt_of_le (lt_of_lt_of_le hrad (hre ▸ min_le_left _ _)) (CP.starPolyRad_le_self hxa)
    have hba := CP.polyRad_back hxa hxc1 hda
    have hlift_rel : CP.CompRel (activeAt (activeNormals CP.S xa) (xc1 - xa)) (γ₂ - γ₁) (activeNormals CP.S xc2) := by
      rw [← hba.2]; exact hceq.2
    obtain ⟨B', hB', _, _⟩ := CP.CompRel_lift_activeAt ⟨xa, hxa, rfl⟩ hba.1 hlift_rel
    have hrel_xb := CP.CompRel_relint hB' xa ⟨hxa, rfl⟩
    have hxb_eq : xa - CP.φ (γ₂ - γ₁) = xb := by
      rw [map_sub]; apply sub_eq_of_eq_add
      rw [show xb + (CP.φ γ₂ - CP.φ γ₁) = (CP.φ γ₂ + xb) - CP.φ γ₁ by abel, ← hπeq, add_sub_cancel_left]
    rw [hxb_eq] at hrel_xb
    rw [ha, hb]; apply Quotient.sound
    exact ⟨hπeq, hrel_xb.2 ▸ hB'⟩
  -- Open-closed partition of `Icc 0 1`:
  let U1 : Set ℝ := ⋃ (t₀ : ℝ) (_ : t₀ ∈ Icc (0 : ℝ) 1) (_ : f₁ t₀ = f₂ t₀),
    Metric.ball t₀ (hf_sub t₀ ‹_›).choose
  let U2 : Set ℝ := ⋃ (t₀ : ℝ) (_ : t₀ ∈ Icc (0 : ℝ) 1) (_ : f₁ t₀ ≠ f₂ t₀),
    Metric.ball t₀ (hf_sub t₀ ‹_›).choose
  have hU1_open : IsOpen U1 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU2_open : IsOpen U2 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU1_eq : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U1 → f₁ t = f₂ t := by
    intro t ht htU; simp only [U1, mem_iUnion] at htU
    obtain ⟨t₀, ht₀, heq0, hdt⟩ := htU
    have hs := (hf_sub t₀ ht₀).choose_spec.2 t ht hdt
    rw [hs.1, hs.2.1, heq0]
  have hU2_ne : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U2 → f₁ t ≠ f₂ t := by
    intro t ht htU heqt; simp only [U2, mem_iUnion] at htU
    obtain ⟨t₀, ht₀, hne0, hdt⟩ := htU
    have hs := (hf_sub t₀ ht₀).choose_spec.2 t ht hdt
    have hπ10 : CP.polyProj (f₁ t₀) = γ t₀ := (CP.polyChart0_spec e₁ (hγ_in1 t₀ ht₀)).1
    have hπ20 : CP.polyProj (f₂ t₀) = γ t₀ := (CP.polyChart0_spec e₂ (hγ_in2 t₀ ht₀)).1
    have hπt : CP.polyProj (f₁ t) = γ t := (CP.polyChart0_spec e₁ (hγ_in1 t ht)).1
    have hs1 : CP.InStar (f₁ t₀) (f₁ t) := by
      rw [hs.1]; exact (CP.polyChart0_spec (f₁ t₀) (by rw [hπ10]; exact lt_of_lt_of_le hs.2.2 (min_le_left _ _))).2
    have hs2 : CP.InStar (f₂ t₀) (f₁ t) := by
      rw [heqt, hs.2.1]; exact (CP.polyChart0_spec (f₂ t₀) (by rw [hπ20]; exact lt_of_lt_of_le hs.2.2 (min_le_right _ _))).2
    exact hne0 (hsep (hπ10.trans hπ20.symm) (by rw [hπt, hπ10]; exact hs.2.2) hs1 hs2)
  have hcov : Icc (0 : ℝ) 1 ⊆ U1 ∪ U2 := fun t ht => by
    by_cases h : f₁ t = f₂ t
    · exact Or.inl (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, mem_iUnion.mpr ⟨h, Metric.mem_ball_self (hf_sub t ht).choose_spec.1⟩⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, mem_iUnion.mpr ⟨h, Metric.mem_ball_self (hf_sub t ht).choose_spec.1⟩⟩⟩)
  have h0_U1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ U1 :=
    ⟨left_mem_Icc.mpr zero_le_one, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨left_mem_Icc.mpr zero_le_one,
      mem_iUnion.mpr ⟨by dsimp only [f₁, f₂, γ]; simp [heq], Metric.mem_ball_self (hf_sub 0 (left_mem_Icc.mpr zero_le_one)).choose_spec.1⟩⟩⟩⟩
  have hdisj : (Icc (0 : ℝ) 1 ∩ (U1 ∩ U2)).Nonempty → False := fun ⟨t, ht, h1, h2⟩ => hU2_ne t ht h2 (hU1_eq t ht h1)
  have hU2_emp : ¬(Icc (0 : ℝ) 1 ∩ U2).Nonempty := fun hne2 =>
    hdisj (isPreconnected_Icc U1 U2 hU1_open hU2_open hcov ⟨0, h0_U1⟩ hne2)
  have h1_in : (1 : ℝ) ∈ U1 := (hcov (right_mem_Icc.mpr zero_le_one)).resolve_right fun h2 =>
    hU2_emp ⟨1, right_mem_Icc.mpr zero_le_one, h2⟩
  have hres := hU1_eq 1 (right_mem_Icc.mpr zero_le_one) h1_in
  dsimp only [f₁, f₂, γ] at hres; simpa using hres

/-- Existence of a `UniformCov Set.univ` structure on `PolyCov` (lifting along any same-tile step). -/
lemma poly_exists_uniformCov :
    ∃ U : UniformCov (E := CP.PolyCov) (Set.univ : Set (EuclideanSpace ℝ (Fin (k + 2)))),
      U.π = CP.polyProj ∧
      (∀ (γ : CP.Γ) (x₁ x₂ : EuclideanSpace ℝ (Fin (k + 2))) (hx₁ : x₁ ∈ CP.P) (hx₂ : x₂ ∈ CP.P),
        dist x₂ x₁ < U.ρ →
        U.lift (Quotient.mk CP.polySetoid ⟨(γ, x₁), hx₁⟩) (CP.φ γ + x₂) =
          Quotient.mk CP.polySetoid ⟨(γ, x₂), hx₂⟩) := by
  classical
  have hcov_P : CP.P ⊆ ⋃ x ∈ CP.P, Metric.ball x (CP.starPolyRad x / 4) := fun x hx =>
    mem_biUnion hx (Metric.mem_ball_self (by linarith [CP.starPolyRad_pos x]))
  obtain ⟨I, hIP, hIfin, hIcov⟩ := CP.P_compact.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hcov_P
  have h0P : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ CP.P := interior_subset CP.h0
  have hIne : I.Nonempty := by
    have h0' := hIcov h0P; simp only [mem_iUnion] at h0'
    obtain ⟨x, hxI, _⟩ := h0'; exact ⟨x, hxI⟩
  obtain ⟨x_min, hx_min, hmin⟩ := hIfin.toFinset.exists_min_image
    (fun x => CP.starPolyRad x / 8) (hIfin.toFinset_nonempty.mpr hIne)
  set ρ := CP.starPolyRad x_min / 8
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [CP.starPolyRad_pos x_min]
  have hρ_le : ∀ x ∈ I, ρ ≤ CP.starPolyRad x / 8 := fun x hx =>
    hmin x (hIfin.mem_toFinset.mpr hx)
  -- Every `e ∈ PolyCov` has a base point `e_base` with `dist (π e) (π e_base) < polyRadE e_base / 4`, `8 * ρ ≤ polyRadE e_base`, `InStar e_base e`:
  have hbase_ex : ∀ e : CP.PolyCov, ∃ e_base : CP.PolyCov,
      dist (CP.polyProj e) (CP.polyProj e_base) < CP.polyRadE e_base / 4 ∧
      8 * ρ ≤ CP.polyRadE e_base ∧ CP.InStar e_base e := by
    intro e
    induction e using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨⟨γ, x⟩, hx⟩
      have hx' := hIcov hx; simp only [mem_iUnion] at hx'
      obtain ⟨x₀, hx₀I, hdx⟩ := hx'
      refine ⟨Quotient.mk _ ⟨(γ, x₀), hIP hx₀I⟩, ?_, ?_, γ, x₀, x, hIP hx₀I, hx, rfl, rfl⟩
      · change dist (CP.φ γ + x) (CP.φ γ + x₀) < CP.starPolyRad x₀ / 4
        rwa [dist_add_left]
      · change 8 * ρ ≤ CP.starPolyRad x₀; linarith [hρ_le x₀ hx₀I]
  let liftFn : CP.PolyCov → EuclideanSpace ℝ (Fin (k + 2)) → CP.PolyCov := fun e p =>
    CP.polyChart0 (hbase_ex e).choose p
  have hlift_eq_any : ∀ (e e_b : CP.PolyCov) (p : EuclideanSpace ℝ (Fin (k + 2))),
      dist p (CP.polyProj e) < ρ →
      dist (CP.polyProj e) (CP.polyProj e_b) < CP.polyRadE e_b / 4 →
      8 * ρ ≤ CP.polyRadE e_b → CP.InStar e_b e →
      liftFn e p = CP.polyChart0 e_b p := by
    intro e e_b p hdp hde h8 hs
    set e_a := (hbase_ex e).choose
    obtain ⟨hdea, h8a, hsa⟩ := (hbase_ex e).choose_spec
    have hqa : dist (CP.polyProj e) (CP.polyProj e_a) < CP.polyRadE e_a := by
      linarith [CP.polyRadE_pos e_a]
    have hqb : dist (CP.polyProj e) (CP.polyProj e_b) < CP.polyRadE e_b := by
      linarith [CP.polyRadE_pos e_b]
    have hpa : dist p (CP.polyProj e_a) < CP.polyRadE e_a :=
      lt_of_le_of_lt (dist_triangle p (CP.polyProj e) (CP.polyProj e_a)) (by linarith)
    have hpb : dist p (CP.polyProj e_b) < CP.polyRadE e_b :=
      lt_of_le_of_lt (dist_triangle p (CP.polyProj e) (CP.polyProj e_b)) (by linarith)
    have heq_e : CP.polyChart0 e_a (CP.polyProj e) = CP.polyChart0 e_b (CP.polyProj e) := by
      rw [CP.polyChart0_eq_of_inStar e_a e hqa hsa, CP.polyChart0_eq_of_inStar e_b e hqb hs]
    exact CP.polyChart0_agree e_a e_b hqa hqb hpa hpb heq_e
  refine ⟨{
    π := CP.polyProj
    ρ := ρ
    hρ := hρ_pos
    mem_X := fun _ => mem_univ _
    lift := liftFn
    lift_self := fun e => by
      set e_a := (hbase_ex e).choose
      obtain ⟨hdea, _, hsa⟩ := (hbase_ex e).choose_spec
      exact CP.polyChart0_eq_of_inStar e_a e (by linarith [CP.polyRadE_pos e_a]) hsa
    π_lift := fun e p _ hdp => by
      set e_a := (hbase_ex e).choose
      obtain ⟨hdea, h8a, _⟩ := (hbase_ex e).choose_spec
      have hpa : dist p (CP.polyProj e_a) < CP.polyRadE e_a :=
        lt_of_le_of_lt (dist_triangle p (CP.polyProj e) (CP.polyProj e_a)) (by linarith)
      exact (CP.polyChart0_spec e_a hpa).1
    lift_trans := fun e p₁ p₂ _ _ h1 h2 => by
      set e_a := (hbase_ex e).choose
      obtain ⟨hdea, h8a, hsa⟩ := (hbase_ex e).choose_spec
      set e₁ := liftFn e p₁
      set e_b := (hbase_ex e₁).choose
      obtain ⟨hdeb, h8b, hsb⟩ := (hbase_ex e₁).choose_spec
      have hπ1 : CP.polyProj e₁ = p₁ := by
        have hpa1 : dist p₁ (CP.polyProj e_a) < CP.polyRadE e_a :=
          lt_of_le_of_lt (dist_triangle p₁ (CP.polyProj e) (CP.polyProj e_a)) (by linarith)
        exact (CP.polyChart0_spec e_a hpa1).1
      have hp1a_tight : dist p₁ (CP.polyProj e_a) < ρ / 2 + CP.polyRadE e_a / 4 :=
        lt_of_le_of_lt (dist_triangle p₁ (CP.polyProj e) (CP.polyProj e_a)) (by linarith)
      have hp1a : dist p₁ (CP.polyProj e_a) < CP.polyRadE e_a := by linarith
      have hp2a : dist p₂ (CP.polyProj e_a) < CP.polyRadE e_a :=
        lt_of_le_of_lt (dist_triangle p₂ p₁ (CP.polyProj e_a)) (by linarith)
      have hp1b : dist p₁ (CP.polyProj e_b) < CP.polyRadE e_b := by
        rw [← hπ1]; linarith [CP.polyRadE_pos e_b]
      have hp2b : dist p₂ (CP.polyProj e_b) < CP.polyRadE e_b :=
        lt_of_le_of_lt (dist_triangle p₂ p₁ (CP.polyProj e_b)) (by
          have hdeb' : dist p₁ (CP.polyProj e_b) < CP.polyRadE e_b / 4 := by rwa [← hπ1]
          linarith)
      have heq1 : CP.polyChart0 e_b p₁ = CP.polyChart0 e_a p₁ := by
        have h1' := CP.polyChart0_eq_of_inStar e_b e₁ (by linarith [CP.polyRadE_pos e_b]) hsb
        rw [hπ1] at h1'; exact h1'
      exact CP.polyChart0_agree e_b e_a hp1b hp1a hp2b hp2a heq1
  }, rfl, ?_⟩
  intro γ x₁ x₂ hx₁ hx₂ hd
  have hx1' := hIcov hx₁; simp only [mem_iUnion] at hx1'
  obtain ⟨x₀, hx₀I, hdx⟩ := hx1'
  set e₁ : CP.PolyCov := Quotient.mk _ ⟨(γ, x₁), hx₁⟩
  set e_b : CP.PolyCov := Quotient.mk _ ⟨(γ, x₀), hIP hx₀I⟩
  have h1 : dist (CP.φ γ + x₂) (CP.polyProj e₁) < ρ := by
    change dist (CP.φ γ + x₂) (CP.φ γ + x₁) < ρ; rwa [dist_add_left]
  have h2 : dist (CP.polyProj e₁) (CP.polyProj e_b) < CP.polyRadE e_b / 4 := by
    change dist (CP.φ γ + x₁) (CP.φ γ + x₀) < CP.starPolyRad x₀ / 4; rwa [dist_add_left]
  have h8 : 8 * ρ ≤ CP.polyRadE e_b := by change 8 * ρ ≤ CP.starPolyRad x₀; linarith [hρ_le x₀ hx₀I]
  change liftFn e₁ (CP.φ γ + x₂) = _
  rw [hlift_eq_any e₁ e_b (CP.φ γ + x₂) h1 h2 h8 ⟨γ, x₀, x₁, hIP hx₀I, hx₁, rfl, rfl⟩]
  have hpb : dist (CP.φ γ + x₂) (CP.polyProj e_b) < CP.polyRadE e_b :=
    lt_of_le_of_lt (dist_triangle (CP.φ γ + x₂) (CP.polyProj e₁) (CP.polyProj e_b)) (by linarith)
  exact CP.polyChart0_eq_of_inStar e_b (Quotient.mk _ ⟨(γ, x₂), hx₂⟩) hpb ⟨γ, x₀, x₂, hIP hx₀I, hx₂, rfl, rfl⟩

/-- `polyProj : PolyCov → ℝ^{k+2}` is bijective! -/
theorem polyProj_bijective : Function.Bijective CP.polyProj := by
  obtain ⟨U, hUπ, hUtile⟩ := CP.poly_exists_uniformCov
  have h0P : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ CP.P := interior_subset CP.h0
  let e₀ : CP.PolyCov := Quotient.mk _ ⟨(0, 0), h0P⟩
  have he₀ : U.π e₀ = 0 := by rw [hUπ]; change CP.φ 0 + 0 = 0; simp
  obtain ⟨σ, hσ0, hσπ, hσlift⟩ := U.section_of_univ e₀ he₀
  -- Same-tile chain helper:
  have hsame_tile : ∀ (γ : CP.Γ) (x₁ x₂ : EuclideanSpace ℝ (Fin (k + 2))) (hx₁ : x₁ ∈ CP.P) (hx₂ : x₂ ∈ CP.P),
      ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
        U.π (Quotient.mk _ ⟨(γ, x₁), hx₁⟩) = c 0 ∧ (∀ i, c i ∈ (Set.univ : Set _)) ∧
        (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧
        U.chainLift n (Quotient.mk _ ⟨(γ, x₁), hx₁⟩) c = Quotient.mk _ ⟨(γ, x₂), hx₂⟩ := by
    intro γ x₁ x₂ hx₁ hx₂
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * ‖x₂ - x₁‖ / U.ρ)
    let N := max M 1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    let pt : ℕ → EuclideanSpace ℝ (Fin (k + 2)) := fun j =>
      (1 - (j : ℝ) / N) • x₁ + ((j : ℝ) / N) • x₂
    have hpt_P : ∀ j ≤ N, pt j ∈ CP.P := fun j hj =>
      CP.P_convex hx₁ hx₂ (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hj) hNpos.le))
        (by positivity) (sub_add_cancel 1 _)
    have hstep : ∀ j < N, dist (pt (j + 1)) (pt j) < U.ρ / 2 := fun j _ => by
      have hdiff : pt (j + 1) - pt j = ((N : ℝ)⁻¹) • (x₂ - x₁) := by
        dsimp only [pt]; push_cast; rw [add_div]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
      have h1 : 2 * ‖x₂ - x₁‖ / U.ρ < N := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
      have h2 := (div_lt_iff₀ U.hρ).mp h1
      rw [inv_mul_lt_iff₀ hNpos]; linarith
    have hwalk : ∀ (j : ℕ) (hj : j ≤ N),
        U.chainLift j (Quotient.mk _ ⟨(γ, x₁), hx₁⟩) (fun i => CP.φ γ + pt i.1) =
          Quotient.mk _ ⟨(γ, pt j), hpt_P j hj⟩ := by
      intro j; induction j with
      | zero =>
        intro _
        simp only [UniformCov.chainLift]
        congr 1; apply Subtype.ext; exact Prod.ext rfl (by dsimp only [pt]; simp)
      | succ j ih =>
        intro hj
        change U.lift (U.chainLift j _ (fun i => CP.φ γ + pt i.1)) (CP.φ γ + pt (j + 1)) = _
        rw [ih (Nat.le_of_succ_le hj)]
        exact hUtile γ (pt j) (pt (j + 1)) (hpt_P j (Nat.le_of_succ_le hj)) (hpt_P (j + 1) hj)
          (lt_trans (hstep j hj) (half_lt_self U.hρ))
    refine ⟨N, fun i => CP.φ γ + pt i.1, by rw [hUπ]; change CP.φ γ + x₁ = CP.φ γ + pt 0; dsimp only [pt]; simp,
      fun _ => mem_univ _, fun i => by rw [dist_add_left]; exact hstep i.1 i.2, ?_⟩
    rw [hwalk N le_rfl]
    exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (by dsimp only [pt]; rw [div_self hNpos.ne']; simp)))
  -- Connect every `[γ, 0]` to `[0, 0]` by induction on `CP.mem_span_gen`:
  have hzero_conn : ∀ γ : CP.Γ,
      ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
        U.π e₀ = c 0 ∧ (∀ i, c i ∈ (Set.univ : Set _)) ∧
        (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧
        U.chainLift n e₀ c = Quotient.mk _ ⟨(γ, 0), h0P⟩ := by
    have hstep_gen : ∀ (γ : CP.Γ) (u : EuclideanSpace ℝ (Fin (k + 2))) (hu : u ∈ CP.H),
        ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
          U.π (Quotient.mk _ ⟨(γ, 0), h0P⟩) = c 0 ∧ (∀ i, c i ∈ (Set.univ : Set _)) ∧
          (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧
          U.chainLift n (Quotient.mk _ ⟨(γ, 0), h0P⟩) c = Quotient.mk _ ⟨(γ + CP.gen u, 0), h0P⟩ := by
      intro γ u hu
      have hcu_P : CP.c u ∈ CP.P := (CP.hc_rel u hu).1
      have hncu_P : -CP.c u ∈ CP.P := CP.P_symm hcu_P
      have hact_c : activeNormals CP.S (CP.c u) = {u} := by
        ext u'; simp only [mem_activeNormals, Finset.mem_singleton]
        constructor
        · rintro ⟨hu', h1⟩
          by_contra hne; linarith [(CP.hc_rel u hu).2.2 u' hu' hne]
        · intro heq; rw [heq]; exact ⟨hu, (CP.hc_rel u hu).2.1⟩
      have hsh_eq : (Quotient.mk CP.polySetoid ⟨(γ, CP.c u), hcu_P⟩ : CP.PolyCov) =
          Quotient.mk CP.polySetoid ⟨(γ + CP.gen u, -CP.c u), hncu_P⟩ := by
        apply Quotient.sound
        have hrel_u : CP.CompRel {u} (CP.gen u) (CP.shiftFace {u} u) := by
          have := CompRel.step (CP := CP) (A := {u}) CompRel.base u (Finset.mem_singleton_self u)
          rwa [zero_add] at this
        have hsh_c := CP.CompRel_relint hrel_u (CP.c u) ⟨hcu_P, hact_c⟩
        have hsub_c : CP.c u - CP.φ (CP.gen u) = -CP.c u := by
          rw [CP.φ_gen hu, CP.hv_eq u hu]; module
        rw [hsub_c] at hsh_c
        refine ⟨by rw [map_add, CP.φ_gen hu, CP.hv_eq u hu]; module, ?_⟩
        change CP.CompRel (activeNormals CP.S (CP.c u)) ((γ + CP.gen u) - γ) (activeNormals CP.S (-CP.c u))
        rw [add_sub_cancel_left, hact_c, hsh_c.2]; exact hrel_u
      have h1 := hsame_tile γ 0 (CP.c u) h0P hcu_P
      rw [hsh_eq] at h1
      exact chainLift_append U h1 (hsame_tile (γ + CP.gen u) (-CP.c u) 0 hncu_P h0P)
    -- Prove `∀ γ γ₀, chain [γ₀, 0] → [γ₀ + γ, 0]` by `AddSubgroup.closure_induction`:
    have hshift_conn : ∀ (γ : CP.Γ) (γ₀ : CP.Γ),
        ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
          U.π (Quotient.mk _ ⟨(γ₀, 0), h0P⟩) = c 0 ∧ (∀ i, c i ∈ (Set.univ : Set _)) ∧
          (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧
          U.chainLift n (Quotient.mk _ ⟨(γ₀, 0), h0P⟩) c = Quotient.mk _ ⟨(γ₀ + γ, 0), h0P⟩ := by
      intro γ
      refine AddSubgroup.closure_induction (p := fun γ _ => ∀ γ₀ : CP.Γ,
          ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
            U.π (Quotient.mk _ ⟨(γ₀, 0), h0P⟩) = c 0 ∧ (∀ i, c i ∈ (Set.univ : Set _)) ∧
            (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧
            U.chainLift n (Quotient.mk _ ⟨(γ₀, 0), h0P⟩) c = Quotient.mk _ ⟨(γ₀ + γ, 0), h0P⟩)
        ?_ ?_ ?_ ?_ (CP.mem_span_gen γ)
      · rintro _ ⟨u, rfl⟩ γ₀
        exact hstep_gen γ₀ u.1 u.2
      · intro γ₀
        refine ⟨0, fun _ => U.π (Quotient.mk _ ⟨(γ₀, 0), h0P⟩), rfl, fun _ => mem_univ _, fun i => i.elim0, ?_⟩
        simp [UniformCov.chainLift]
      · intro γ₁ γ₂ _ _ ih₁ ih₂ γ₀
        have h1 := ih₁ γ₀
        have h2 := ih₂ (γ₀ + γ₁)
        rw [add_assoc] at h2
        exact chainLift_append U h1 h2
      · intro γ₁ _ ih γ₀
        have hback := ih (γ₀ + (-γ₁))
        rw [add_assoc, neg_add_cancel, add_zero] at hback
        exact rev_chain U hback
    intro γ
    simpa [e₀] using hshift_conn γ 0
  have hconn : ∀ e : CP.PolyCov,
      ∃ (n : ℕ) (c : Fin (n + 1) → EuclideanSpace ℝ (Fin (k + 2))),
        U.π e₀ = c 0 ∧ (∀ i, c i ∈ (Set.univ : Set _)) ∧
        (∀ i : Fin n, dist (c i.succ) (c i.castSucc) < U.ρ / 2) ∧ U.chainLift n e₀ c = e := by
    intro e
    induction e using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨⟨γ, x⟩, hx⟩
      exact chainLift_append U (hzero_conn γ) (hsame_tile γ 0 x h0P hx)
  have hinj : Function.Injective CP.polyProj := by
    have := U.injective_of_section σ (fun p _ => hσπ p) (fun p₁ _ p₂ _ hd => hσlift p₁ p₂ hd) e₀
      (by rw [he₀, hσ0]) hconn
    rwa [hUπ] at this
  have hsurj : Function.Surjective CP.polyProj := fun p => ⟨σ p, by rw [← hUπ]; exact hσπ p⟩
  exact ⟨hinj, hsurj⟩

/-- Every centered parallelohedron in `ℝ^{k+2}` admits a lattice basis `b'` whose translates
`P + lattice b'` tile `ℝ^{k+2}` face-to-face (every nonempty contact with `v ∈ lattice b' \ {0}`
is an exposed face of `P`). -/
theorem exists_face_to_face_basis :
    ∃ b' : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))),
      (∀ x, ∃ u ∈ lattice b', x - u ∈ CP.P) ∧
      (∀ u ∈ CP.H, CP.v u ∈ lattice b') ∧
      (∀ v ∈ lattice b', v ≠ 0 → (∃ z ∈ CP.P, z - v ∈ CP.P) →
        ∃ (f : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] ℝ) (t : ℝ), f ≠ 0 ∧
          ∀ z ∈ CP.P, f z ≤ t ∧ (f z = t ↔ z - v ∈ CP.P)) := by
  have hbij := CP.polyProj_bijective
  have hcomp_empty : ∀ (δ : CP.Γ) (C : Finset (EuclideanSpace ℝ (Fin (k + 2)))),
      CP.CompRel ∅ δ C → δ = 0 ∧ C = ∅ := fun δ C h => by
    induction h with
    | base => exact ⟨rfl, rfl⟩
    | @step _ B _ u hu ih => rw [ih.2] at hu; exact (Finset.notMem_empty _ hu).elim
  -- Define the lattice `L := range CP.φ` as a `ℤ`-submodule of `ℝ^{k+2}`:
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin (k + 2))) := (AddMonoidHom.range CP.φ).toIntSubmodule
  have hmem_L : ∀ v, v ∈ L ↔ ∃ γ : CP.Γ, CP.φ γ = v := fun _ => Iff.rfl
  -- Covering by `L`:
  have hcov_L : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), ∃ v ∈ L, x - v ∈ CP.P := by
    intro x
    obtain ⟨e, he⟩ := hbij.2 x
    obtain ⟨p, rfl⟩ := Quotient.exists_rep e
    rcases p with ⟨⟨γ, y⟩, hy⟩
    change CP.φ γ + y = x at he
    refine ⟨CP.φ γ, ⟨γ, rfl⟩, ?_⟩
    rw [show x - CP.φ γ = y by rw [← he]; abel]
    exact hy
  -- Positive lower bound on nonzero elements of `L` → `DiscreteTopology L`:
  obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp CP.h0)
  have hL_sep : ∀ v ∈ L, v ≠ 0 → 2 * r_in ≤ ‖v‖ := by
    rintro v ⟨γ, rfl⟩ hne
    by_contra hlt; push Not at hlt
    have hhalf_in : (2⁻¹ : ℝ) • CP.φ γ ∈ interior CP.P := by
      refine interior_maximal hr_in_sub Metric.isOpen_ball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith
    have hnhalf_in : -((2⁻¹ : ℝ) • CP.φ γ) ∈ interior CP.P := by
      refine interior_maximal hr_in_sub Metric.isOpen_ball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith
    have hact_pos : activeNormals CP.S ((2⁻¹ : ℝ) • CP.φ γ) = ∅ := by
      ext u; simp only [mem_activeNormals, Finset.notMem_empty, iff_false, not_and]
      intro hu
      exact (lt_of_lt_of_le (by
        have hopen := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hhalf_in)
        obtain ⟨ε, hε, hball⟩ := hopen
        have hu_ne : u ≠ 0 := facetNormal_ne_zero (by omega) hu
        have hmem_P : (2⁻¹ : ℝ) • CP.φ γ + (ε / (2 * ‖u‖)) • u ∈ CP.P :=
          hball (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos hε (by positivity)),
              show ε / (2 * ‖u‖) * ‖u‖ = ε / 2 by field_simp [norm_ne_zero_iff.mpr hu_ne]]
            linarith)
        have hle := (mem_convexHull_iff_facetNormals CP.h0 _).mp hmem_P u hu
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
        rw [inner_smul_right]
        have hpos_term : 0 < ε / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
        linarith) le_rfl).ne
    have hproj_eq : CP.polyProj (Quotient.mk _ ⟨(0, (2⁻¹ : ℝ) • CP.φ γ), interior_subset hhalf_in⟩) =
        CP.polyProj (Quotient.mk _ ⟨(γ, -((2⁻¹ : ℝ) • CP.φ γ)), interior_subset hnhalf_in⟩) := by
      change CP.φ 0 + (2⁻¹ : ℝ) • CP.φ γ = CP.φ γ + -((2⁻¹ : ℝ) • CP.φ γ)
      rw [map_zero, zero_add]; module
    have hq := Quotient.exact (hbij.1 hproj_eq)
    have hrel := hq.2
    change CP.CompRel (activeNormals CP.S ((2⁻¹ : ℝ) • CP.φ γ)) (γ - 0) _ at hrel
    rw [hact_pos, sub_zero] at hrel
    have hγ0 : γ = 0 := (hcomp_empty _ _ hrel).1
    exact hne (by rw [hγ0, map_zero])
  have hL_disc : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have heq : ({a} : Set L) = Subtype.val ⁻¹' Metric.ball a.1 (2 * r_in) := by
      ext b; simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      constructor
      · rintro rfl; rw [sub_self, norm_zero]; linarith
      · intro hlt
        by_contra hne
        have hsub_ne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr fun h => hne (Subtype.ext h)
        linarith [hL_sep (b.1 - a.1) (L.sub_mem b.2 a.2) hsub_ne]
    rw [heq]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  -- `L` spans `ℝ^{k+2}` over `ℝ`:
  have hL_span : Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin (k + 2)))) = ⊤ := by
    obtain ⟨R, hR⟩ := CP.P_compact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (k + 2)))
    by_contra hne_top
    have hex_out : ∃ w : EuclideanSpace ℝ (Fin (k + 2)), w ∉ Submodule.span ℝ (L : Set _) := by
      by_contra hall; push Not at hall
      exact hne_top (eq_top_iff.mpr fun w _ => hall w)
    obtain ⟨w, hw⟩ := hex_out
    let S_L := Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin (k + 2))))
    set w₀ := w - S_L.starProjection w
    have hw₀_ne : w₀ ≠ 0 := fun h0 => by
      have : w = S_L.starProjection w := sub_eq_zero.mp h0
      exact hw (this ▸ Submodule.starProjection_apply_mem S_L w)
    have hw₀_orth : ∀ v ∈ L, ⟪w₀, v⟫ = 0 := fun v hv =>
      Submodule.starProjection_inner_eq_zero (K := S_L) w v (Submodule.subset_span hv)
    let x := ((max R 0 + 1) / ‖w₀‖) • w₀
    obtain ⟨v, hvL, hxv⟩ := hcov_L x
    have hnorm : ‖x - v‖ ≤ R := by
      have := hR hxv; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hcs : ⟪w₀, x - v⟫ ≤ ‖w₀‖ * ‖x - v‖ := real_inner_le_norm w₀ (x - v)
    have hval : ⟪w₀, x - v⟫ = (max R 0 + 1) * ‖w₀‖ := by
      rw [inner_sub_right, hw₀_orth v hvL, sub_zero]
      dsimp only [x]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hw₀_ne]
    have hnw : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    nlinarith [le_max_left R 0]
  have hZL : IsZLattice ℝ L := ⟨hL_span⟩
  have hL_fin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hL_free : Module.Free ℤ L := ZLattice.module_free ℝ L
  let bL : Module.Basis (Fin (k + 2)) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin, Fintype.card_fin]))
  let b' : Module.Basis (Fin (k + 2)) ℝ (EuclideanSpace ℝ (Fin (k + 2))) := bL.ofZLatticeBasis ℝ L
  have hb'_lat : lattice b' = (L : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
    dsimp only [lattice, b']
    exact congrArg SetLike.coe (bL.ofZLatticeBasis_span ℝ)
  refine ⟨b', fun x => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨v, hvL, hxv⟩ := hcov_L x
    exact ⟨v, hb'_lat.symm ▸ hvL, hxv⟩
  · have hvL : CP.v u ∈ L := by
      refine ⟨QuotientAddGroup.mk (Pi.single (M := fun _ => ℤ) ⟨u, hu⟩ (1 : ℤ)), ?_⟩
      change ∑ x ∈ CP.H.attach, (Pi.single (M := fun _ => ℤ) ⟨u, hu⟩ (1 : ℤ) x : ℤ) • CP.v x.1 = CP.v u
      rw [Finset.sum_eq_single ⟨u, hu⟩]
      · simp
      · intro b _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_attach _ ⟨u, hu⟩)).elim
    exact hb'_lat.symm ▸ hvL
  · intro v hv_lat hv_ne ⟨z_any, hz_any_P, hz_any_vP⟩
    have hvL : v ∈ L := SetLike.mem_coe.mp (hb'_lat ▸ hv_lat)
    obtain ⟨γ, rfl⟩ := (hmem_L v).mp hvL
    have hγ_ne : γ ≠ 0 := fun h0 => hv_ne (by rw [h0, map_zero])
    -- Pick `z₀ ∈ CP.P ∩ (CP.φ γ + CP.P)` minimizing `(activeNormals CP.S z₀).card`:
    let N_set : Set ℕ := { n | ∃ z ∈ CP.P, z - CP.φ γ ∈ CP.P ∧ (activeNormals CP.S z).card = n }
    have hN_ne : N_set.Nonempty := ⟨(activeNormals CP.S z_any).card, z_any, hz_any_P, hz_any_vP, rfl⟩
    obtain ⟨z₀, hz₀_P, hz₀_vP, hz₀_card⟩ := Nat.sInf_mem hN_ne
    have hz₀_min : ∀ z ∈ CP.P, z - CP.φ γ ∈ CP.P →
        (activeNormals CP.S z₀).card ≤ (activeNormals CP.S z).card := fun z hzP hzvP => by
      rw [hz₀_card]; exact Nat.sInf_le ⟨z, hzP, hzvP, rfl⟩
    set I := activeNormals CP.S z₀
    have hproj_z₀ : CP.polyProj (Quotient.mk _ ⟨(0, z₀), hz₀_P⟩) =
        CP.polyProj (Quotient.mk _ ⟨(γ, z₀ - CP.φ γ), hz₀_vP⟩) := by
      change CP.φ 0 + z₀ = CP.φ γ + (z₀ - CP.φ γ); rw [map_zero, zero_add]; abel
    have hrel_z₀ : CP.CompRel I γ (activeNormals CP.S (z₀ - CP.φ γ)) := by
      have := (Quotient.exact (hbij.1 hproj_z₀)).2
      change CP.CompRel (activeNormals CP.S z₀) (γ - 0) (activeNormals CP.S (z₀ - CP.φ γ)) at this
      rwa [sub_zero] at this
    have hI_ne : I.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hrel_z₀
      exact hγ_ne (hcomp_empty _ _ hrel_z₀).1
    have hI_sub : I ⊆ facetNormals CP.S := CP.isFace_subset_H ⟨z₀, hz₀_P, rfl⟩
    obtain ⟨f, t, hf_ne, hf_spec⟩ := exposed_face_of_active_normals hI_sub hI_ne
      ⟨z₀, hz₀_P, fun u hu => (mem_activeNormals.mp hu).2⟩
    refine ⟨f, t, hf_ne, fun z hzP => ⟨(hf_spec z hzP).1, ?_⟩⟩
    rw [(hf_spec z hzP).2]
    constructor
    · intro htight
      have hz_face : z ∈ CP.face I := ⟨hzP, fun u hu => mem_activeNormals.mpr ⟨hI_sub hu, htight u hu⟩⟩
      exact (CP.CompRel_face ⟨z₀, hz₀_P, rfl⟩ hrel_z₀ z hz_face).1
    · intro hzvP u huI
      let zm := (2⁻¹ : ℝ) • z₀ + (2⁻¹ : ℝ) • z
      have hzm_P : zm ∈ CP.P := CP.P_convex hz₀_P hzP (by norm_num) (by norm_num) (by norm_num)
      have hzm_vP : zm - CP.φ γ ∈ CP.P := by
        have : zm - CP.φ γ = (2⁻¹ : ℝ) • (z₀ - CP.φ γ) + (2⁻¹ : ℝ) • (z - CP.φ γ) := by
          dsimp only [zm]; module
        rw [this]; exact CP.P_convex hz₀_vP hzvP (by norm_num) (by norm_num) (by norm_num)
      have hsub_zm : activeNormals CP.S zm ⊆ I := fun u' hu' => by
        have ⟨hu'H, hu'1⟩ := mem_activeNormals.mp hu'
        have hle0 := (mem_convexHull_iff_facetNormals CP.h0 z₀).mp hz₀_P u' hu'H
        have hle1 := (mem_convexHull_iff_facetNormals CP.h0 z).mp hzP u' hu'H
        dsimp only [zm] at hu'1
        rw [inner_add_right, inner_smul_right, inner_smul_right] at hu'1
        exact mem_activeNormals.mpr ⟨hu'H, by linarith⟩
      have heq_zm : activeNormals CP.S zm = I :=
        Finset.eq_of_subset_of_card_le hsub_zm (hz₀_min zm hzm_P hzm_vP)
      have hu_zm : u ∈ activeNormals CP.S zm := heq_zm.symm ▸ huI
      have ⟨huH, hu1⟩ := mem_activeNormals.mp hu_zm
      have hle0 := (mem_convexHull_iff_facetNormals CP.h0 z₀).mp hz₀_P u huH
      have hle1 := (mem_convexHull_iff_facetNormals CP.h0 z).mp hzP u huH
      dsimp only [zm] at hu1
      rw [inner_add_right, inner_smul_right, inner_smul_right] at hu1
      linarith

end CentPara

end ParallelohedronFaceToFaceH1

/- ### Section 6F: Final Main Theorem (`OMA.solution`) -/

open ParallelohedronFaceToFaceH1 Set in
open scoped RealInnerProductSpace Pointwise in
theorem OMA.solution : OMA.R_wp_voronoi_diagram_R1_H2_R1_H3_R1.H1 := by
  intro d hd F
  dsimp only
  intro h0_int htile _hnotpar
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  let P : Set (EuclideanSpace ℝ (Fin (k + 2))) := convexHull ℝ (F : Set _)
  obtain ⟨b₀, hcov_union, hdisj_union⟩ := htile
  have hcov₀ : ∀ x, ∃ v ∈ lattice b₀, x - v ∈ P := by
    intro x
    have hx : x ∈ ⋃ t ∈ Submodule.span ℤ (Set.range b₀), (fun y => t + y) '' P :=
      hcov_union.symm ▸ Set.mem_univ x
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hx
    obtain ⟨v, hv, y, hy, rfl⟩ := hx
    exact ⟨v, hv, by simpa [add_sub_cancel_left] using hy⟩
  have hadd_int : ∀ a : EuclideanSpace ℝ (Fin (k + 2)),
      interior ((fun x => a + x) '' P) = (fun x => a + x) '' interior P := fun a =>
    ((Homeomorph.addLeft a).image_interior P).symm
  have hdisj₀ : ∀ v ∈ lattice b₀, ∀ w ∈ lattice b₀, v ≠ w →
      Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P) := by
    intro v hv w hw hne
    have h1 : Disjoint (interior ((fun x => v + x) '' P)) (interior ((fun x => w + x) '' P)) :=
      hdisj_union v hv w hw hne
    rwa [hadd_int v, hadd_int w] at h1
  have hPara : IsParallelohedron P := ⟨⟨F, rfl⟩, ⟨0, h0_int⟩, ⟨b₀, hcov₀, hdisj₀⟩⟩
  obtain ⟨c, hc_int, hc_symm⟩ := parallelohedron_centrally_symmetric (by omega : 0 < k + 2) hPara
  classical
  let S : Finset (EuclideanSpace ℝ (Fin (k + 2))) :=
    F.image (fun x => x - c) ∪ F.image (fun x => c - x)
  have hS_symm : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    simp only [S, Finset.mem_union, Finset.mem_image] at hs ⊢
    rcases hs with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, (neg_sub x c).symm⟩
    · exact Or.inl ⟨x, hx, (neg_sub c x).symm⟩
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_shift : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))) = (fun x => x - c) '' P := by
    apply Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro s hs
        simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_image] at hs
        rcases hs with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact ⟨x, subset_convexHull ℝ _ hx, rfl⟩
        · exact ⟨c + c - x, hc_symm x (subset_convexHull ℝ _ hx),
            by dsimp only; rw [sub_right_comm, add_sub_cancel_right]⟩
      · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        rcases hy₁ with ⟨x₁, hx₁, rfl⟩
        rcases hy₂ with ⟨x₂, hx₂, rfl⟩
        refine ⟨a • x₁ + b • x₂, hP_conv hx₁ hx₂ ha hb hab, ?_⟩
        dsimp only
        rw [smul_sub, smul_sub, show a • x₁ - a • c + (b • x₂ - b • c) =
          a • x₁ + b • x₂ - (a + b) • c by module, hab, one_smul]
    · rintro _ ⟨x, hx, rfl⟩
      have hsub : (F : Set (EuclideanSpace ℝ (Fin (k + 2)))) ⊆
          (fun y => y + c) '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
        intro s hs
        refine ⟨s - c, subset_convexHull ℝ _ ?_, sub_add_cancel s c⟩
        simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨s, hs, rfl⟩
      have hconv_img : Convex ℝ ((fun y => y + c) '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        rcases hy₁ with ⟨z₁, hz₁, rfl⟩
        rcases hy₂ with ⟨z₂, hz₂, rfl⟩
        refine ⟨a • z₁ + b • z₂, convex_convexHull ℝ _ hz₁ hz₂ ha hb hab, ?_⟩
        rw [smul_add, smul_add, show a • z₁ + a • c + (b • z₂ + b • c) =
          a • z₁ + b • z₂ + (a + b) • c by module, hab, one_smul]
      obtain ⟨y, hy, hyx⟩ := convexHull_min hsub hconv_img hx
      dsimp only at hyx ⊢
      rw [← hyx, add_sub_cancel_right]
      exact hy
  have hint_shift : interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))) =
      (fun x => x - c) '' interior P := by
    rw [hP_shift]
    exact ((Homeomorph.subRight c).image_interior P).symm
  have h0 : (0 : EuclideanSpace ℝ (Fin (k + 2))) ∈ interior (convexHull ℝ (S : Set _)) := by
    rw [hint_shift]; exact ⟨c, hc_int, sub_self c⟩
  have hcov_S : ∀ x, ∃ v ∈ lattice b₀, x - v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
    intro x
    obtain ⟨v, hv, hxv⟩ := hcov₀ (x + c)
    refine ⟨v, hv, hP_shift ▸ ⟨x + c - v, hxv, by dsimp only; rw [add_sub_right_comm, add_sub_cancel_right]⟩⟩
  have hdisj_S : ∀ v ∈ lattice b₀, ∀ w ∈ lattice b₀, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2))))))
               ((fun x => w + x) '' interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin (k + 2)))))) := by
    intro v hv w hw hne
    rw [Set.disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz⟩
    rw [hint_shift] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases hx₂ with ⟨y₂, hy₂, rfl⟩
    dsimp only at hz
    have heq : v + y₁ = w + y₂ := by
      have : (v + y₁) - c = (w + y₂) - c := by simpa [add_sub_assoc] using hz.symm
      exact sub_left_inj.mp this
    exact Set.disjoint_left.mp (hdisj₀ v hv w hw hne) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq.symm⟩
  obtain ⟨cF, vF, hc_rel, hv_eq, hv_symm, hv_neg, hv_inn, hfacet_shift, hrelint_shift⟩ :=
    exists_facet_center_vectors hS_symm h0 b₀ hcov_S hdisj_S
  let CP : CentPara k := {
    S := S
    hS_symm := hS_symm
    h0 := h0
    b := b₀
    hcov := hcov_S
    hdisj := hdisj_S
    c := cF
    v := vF
    hc_rel := hc_rel
    hv_eq := hv_eq
    hv_symm := hv_symm
    hv_neg := hv_neg
    hv_inn := hv_inn
    hfacet_shift := hfacet_shift
    hrelint_shift := hrelint_shift
  }
  obtain ⟨b', hcov', hv_in_b', hface'⟩ := CP.exists_face_to_face_basis
  have hmem_shift : ∀ x, x - c ∈ CP.P ↔ x ∈ P := fun x => by
    change x - c ∈ convexHull ℝ (S : Set _) ↔ x ∈ P
    rw [hP_shift]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← sub_left_inj.mp hyx], fun hx => ⟨x, hx, rfl⟩⟩
  let m : ℕ := CP.H.card
  let eH : Fin m ≃ ↥CP.H := (CP.H.equivFin).symm
  let n : Fin m → EuclideanSpace ℝ (Fin (k + 2)) := fun i => (eH i).1
  let v : Fin m → EuclideanSpace ℝ (Fin (k + 2)) := fun i => CP.v (eH i).1
  refine ⟨m, b', c, v, n, ?_, ?_, ?_, ?_⟩
  · constructor
    · ext x
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, exists_prop]
      obtain ⟨u, hu, hxu⟩ := hcov' (x - c)
      refine ⟨u, hu, x - u, (hmem_shift (x - u)).mp ?_, add_sub_cancel u x⟩
      simpa [sub_right_comm] using hxu
    · intro t ht u hu hne
      change Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => u + x) '' P))
      rw [hadd_int t, hadd_int u]
      rw [Set.disjoint_left]
      rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz⟩
      have hdiff_L : u - t ∈ lattice b' :=
        Submodule.sub_mem (Submodule.span ℤ (Set.range b')) hu ht
      have hdiff_ne : u - t ≠ 0 := sub_ne_zero.mpr hne.symm
      have hx₁_int : x₁ - c ∈ interior CP.P := by
        rw [hint_shift]; exact ⟨x₁, hx₁, rfl⟩
      have hx₁_P : x₁ - c ∈ CP.P := interior_subset hx₁_int
      have hx₂_P : (x₁ - c) - (u - t) ∈ CP.P := by
        have heq : (x₁ - c) - (u - t) = x₂ - c := by
          have : t + x₁ = u + x₂ := hz.symm
          have h1 : x₁ - (u - t) = x₂ := by
            have := congrArg (fun q => q - u) this
            rw [add_sub_cancel_left] at this
            rw [← this]; abel
          rw [← h1]; abel
        rw [heq]; exact (hmem_shift x₂).mpr (interior_subset hx₂)
      obtain ⟨f, α, hf_ne, hf_spec⟩ := hface' (u - t) hdiff_L hdiff_ne ⟨x₁ - c, hx₁_P, hx₂_P⟩
      have htight : f (x₁ - c) = α := (hf_spec (x₁ - c) hx₁_P).2.mpr hx₂_P
      obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
        by_contra hall; push Not at hall; exact hf_ne (LinearMap.ext hall)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₁_int)
      let dir := if 0 < f w then w else -w
      have hdir_pos : 0 < f dir := by
        dsimp only [dir]
        split_ifs with hpos
        · exact hpos
        · rw [map_neg]; linarith [lt_of_le_of_ne (le_of_not_gt hpos) hw]
      have hdir_ne : dir ≠ 0 := fun h0 => by rw [h0, map_zero] at hdir_pos; exact lt_irrefl 0 hdir_pos
      let ε : ℝ := δ / (2 * ‖dir‖)
      have hε_pos : 0 < ε := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hdir_ne))
      have hmem_ball : (x₁ - c) + ε • dir ∈ Metric.ball (x₁ - c) δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        have hdn : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
        have : ε * ‖dir‖ = δ / 2 := by dsimp only [ε]; field_simp [hdn.ne']
        linarith
      have hle := (hf_spec ((x₁ - c) + ε • dir) (hball hmem_ball)).1
      rw [map_add, map_smul, smul_eq_mul, htight] at hle
      nlinarith
  · intro x
    rw [← hmem_shift x, mem_convexHull_iff_facetNormals CP.h0]
    constructor
    · intro hx i
      have h1 := hx (eH i).1 (eH i).2
      have h2 := CP.hv_inn (eH i).1 (eH i).2
      change 2 * ⟪(eH i).1, x - c⟫ ≤ ⟪(eH i).1, CP.v (eH i).1⟫
      linarith
    · intro hx u hu
      have h1 := hx (eH.symm ⟨u, hu⟩)
      have h2 := CP.hv_inn u hu
      have heq : (eH (eH.symm ⟨u, hu⟩)).1 = u := by simp
      change 2 * ⟪(eH (eH.symm ⟨u, hu⟩)).1, x - c⟫ ≤ ⟪(eH (eH.symm ⟨u, hu⟩)).1, CP.v (eH (eH.symm ⟨u, hu⟩)).1⟫ at h1
      rw [heq, h2] at h1
      linarith
  · intro x
    constructor
    · intro hx
      have := hc_symm (c + x) hx
      convert this using 1
      abel
    · intro hx
      have := hc_symm (c - x) hx
      convert this using 1
      abel
  · intro i
    have hiH : (eH i).1 ∈ CP.H := (eH i).2
    have hv_inn_i : ⟪n i, v i⟫ = 2 := CP.hv_inn (eH i).1 hiH
    have hc_eq : (1 / 2 : ℝ) • v i = CP.c (eH i).1 := by
      change (1 / 2 : ℝ) • CP.v (eH i).1 = CP.c (eH i).1
      rw [CP.hv_eq (eH i).1 hiH]
      module
    refine ⟨hv_in_b' (eH i).1 hiH, by linarith, ?_, ?_⟩
    · have hrel := CP.hc_rel (eH i).1 hiH
      obtain ⟨hcP, hcu, hstrict⟩ := hrel
      let others := CP.H.filter (fun u' => u' ≠ n i)
      let r : ℝ :=
        if ho : others.Nonempty then
          min 1 (others.inf' ho (fun u' => (1 - ⟪u', CP.c (eH i).1⟫) / (‖u'‖ + 1)))
        else 1
      have hr_pos : 0 < r := by
        dsimp only [r]
        split_ifs with ho
        · refine lt_min zero_lt_one ((Finset.lt_inf'_iff ho).mpr fun u' hu' => ?_)
          obtain ⟨hu'H, hu'ne⟩ := Finset.mem_filter.mp hu'
          exact div_pos (sub_pos.mpr (hstrict u' hu'H hu'ne)) (by positivity)
        · exact zero_lt_one
      refine ⟨r, hr_pos, fun y hy_perp hy_norm => ?_⟩
      rw [← hmem_shift, mem_convexHull_iff_facetNormals CP.h0]
      have hsub : c + (1 / 2 : ℝ) • v i + y - c = CP.c (eH i).1 + y := by
        rw [← hc_eq]; abel
      rw [hsub]
      intro u' hu'H
      by_cases hu'eq : u' = n i
      · rw [hu'eq, inner_add_right, hy_perp, add_zero]
        exact le_of_eq hcu
      · have hu'o : u' ∈ others := Finset.mem_filter.mpr ⟨hu'H, hu'eq⟩
        have ho : others.Nonempty := ⟨u', hu'o⟩
        have hr_le : r ≤ (1 - ⟪u', CP.c (eH i).1⟫) / (‖u'‖ + 1) := by
          dsimp only [r]
          rw [dif_pos ho]
          exact (min_le_right _ _).trans (Finset.inf'_le (fun w => (1 - ⟪w, CP.c (eH i).1⟫) / (‖w‖ + 1)) hu'o)
        have hdot : ⟪u', y⟫ ≤ ‖u'‖ * ‖y‖ := real_inner_le_norm u' y
        have hden : 0 < ‖u'‖ + 1 := by positivity
        have h1 : ‖u'‖ * ‖y‖ < (‖u'‖ + 1) * r := by
          have : ‖u'‖ * ‖y‖ ≤ ‖u'‖ * r := mul_le_mul_of_nonneg_left hy_norm.le (norm_nonneg _)
          nlinarith [norm_nonneg u']
        have h2 : (‖u'‖ + 1) * r ≤ 1 - ⟪u', CP.c (eH i).1⟫ := by
          rwa [le_div_iff₀ hden, mul_comm] at hr_le
        rw [inner_add_right]
        linarith
    · intro x hx htight
      have hxP : x - c ∈ CP.P := (hmem_shift x).mpr hx
      have hux : ⟪n i, x - c⟫ = 1 := by linarith
      have hfac_mem : x - c ∈ facet CP.P (eH i).1 := ⟨hxP, hux⟩
      have hsh := (CP.hfacet_shift (eH i).1 hiH (x - c)).mp hfac_mem
      have hmemP : (x - c) - v i ∈ CP.P := hsh.1
      rw [← hmem_shift]
      have hrew : (x - v i) - c = (x - c) - v i := by abel
      rwa [hrew]
