import OMAReductions.R_finance_convex_body_complete_mixability_R3
import Mathlib

/-!
# Purely integer lattice tests for the low-dimensional step

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex and Google Antigravity.
Original statement by @nlhoahiep. This file targets the low-dimensional step
(2 <= d < 9000) of merged reduction #399384 (R3.H2). Both hypotheses remain open.

H1 isolates the planar three-copy case (d = 2, n = 3). H2 covers dimensions
3 <= d < 9000 at the critical count n = d + 1. Neither hypothesis mentions
measure theory, topology, real numbers, or convex bodies. For each nonempty
midpoint-rounded finite lattice set A in Z^d, bounding radius r on near(A),
positive integer energy weight c0, and finite list of integer affine cuts
(u, t), one tuple b of n points in near(A) must satisfy all 2d signed
coordinate bounds together with the single price inequality for
c0 * (d * r^2 - sum a_j^2) + sum |u . a - t|.

Full derivation and equivalence with Wang's problem:
https://github.com/Magicalliuning/math-research-supplements
-/

namespace OMA.R_finance_convex_body_complete_mixability_R3_H2_R1

open OMA.S_finance_convex_body_complete_mixability
open OMA.R_finance_convex_body_complete_mixability_R3
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Pointwise RealInnerProductSpace

def H1 : Prop :=
  ∀ d : ℕ, d = 2 →
      let n := d + 1
      ∀ A : Finset (Fin d → ℤ), A.Nonempty →
        (∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2 * c i| ≤ 1) →
        let nearA := A.biUnion fun a => Fintype.piFinset fun i =>
          Finset.Icc (a i - ((d : ℤ) + 2)) (a i + ((d : ℤ) + 2))
        ∀ r : ℤ, (∀ a ∈ nearA, ∀ j, |a j| ≤ r) →
        ∀ c₀ : ℕ, 0 < c₀ →
        ∀ cuts : List ((Fin d → ℤ) × ℤ),
          ∃ b : Fin n → Fin d → ℤ, (∀ i, b i ∈ nearA) ∧
            (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
              (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
                n * ∑ a ∈ nearA, (r + s * a j + 1)) ∧
            (A.card : ℤ) * ∑ i,
                ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
                  (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum) ≤
              n * ∑ a ∈ nearA,
                ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
                  (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum)

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d < 9000 →
      let n := d + 1
      ∀ A : Finset (Fin d → ℤ), A.Nonempty →
        (∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2 * c i| ≤ 1) →
        let nearA := A.biUnion fun a => Fintype.piFinset fun i =>
          Finset.Icc (a i - ((d : ℤ) + 2)) (a i + ((d : ℤ) + 2))
        ∀ r : ℤ, (∀ a ∈ nearA, ∀ j, |a j| ≤ r) →
        ∀ c₀ : ℕ, 0 < c₀ →
        ∀ cuts : List ((Fin d → ℤ) × ℤ),
          ∃ b : Fin n → Fin d → ℤ, (∀ i, b i ∈ nearA) ∧
            (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
              (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
                n * ∑ a ∈ nearA, (r + s * a j + 1)) ∧
            (A.card : ℤ) * ∑ i,
                ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
                  (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum) ≤
              n * ∑ a ∈ nearA,
                ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
                  (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum)

namespace Positive
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma price {I : Type} [Fintype I] (L : (I → ℝ) →L[ℝ] ℝ)
    {u : ℝ} (hu : ∀ x ≤ (0 : I → ℝ), L x < u) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ x : I → ℝ, L x = ∑ i, a i * x i := by
  classical
  refine ⟨fun i => L (Pi.single i 1),?_,?_⟩
  · intro i
    by_contra! hn
    let t := u / L (Pi.single i 1)
    have hu0 := hu 0 le_rfl
    rw [map_zero] at hu0
    have ht : t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hu0.le hn.le
    have hle : t • (Pi.single i (1:ℝ) : I → ℝ) ≤ 0 := by
      intro j
      exact mul_nonpos_of_nonpos_of_nonneg ht ((show (0:I → ℝ) ≤ Pi.single i 1 from Pi.single_nonneg.mpr zero_le_one) j)
    have hlt := hu _ hle
    unfold t at hlt
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne] at hlt
    exact hlt.false
  intro x
  calc
    L x = L (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, L (Pi.single i 1) * x i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 by
        rw [← Pi.single_smul,smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]

variable [CompactSpace X] {I : Type}

theorem simultaneous (T : I → BoundedContinuousFunction X ℝ)
    (h : ∀ (s : Finset I) (a : ↥s → ℝ), (∀ i, 0 ≤ a i) →
      ∃ x : X, ∑ i : ↥s, a i * T i.val x ≤ 0) :
    ∃ p : ProbabilityMeasure X, ∀ i, (∫ x, T i x ∂(p : Measure X)) ≤ 0 := by
  classical
  let C (i : I) := {p : ProbabilityMeasure X | (∫ x, T i x ∂(p : Measure X)) ≤ 0}
  have hc (i : I) : IsClosed (C i) :=
    isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T i))
      continuous_const
  have hs (s : Finset I) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    let A (p : ProbabilityMeasure X) (j : ↥s) := ∫ x, T j.val x ∂(p : Measure X)
    have ha : Continuous A := continuous_pi fun j =>
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction _
    have hv : Convex ℝ (range A) := by
      rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b h₁ h₂ he
      let r : ProbabilityMeasure X :=
        ⟨ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X), by
          constructor
          simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
            ← ENNReal.ofReal_add h₁ h₂,he,ENNReal.ofReal_one]⟩
      refine ⟨r,?_⟩
      funext i
      let f := T i.val
      change (∫ x, f x ∂(ENNReal.ofReal a • (p : Measure X) +
        ENNReal.ofReal b • (q : Measure X))) = a * (∫ x, f x ∂(p : Measure X)) +
          b * (∫ x, f x ∂(q : Measure X))
      rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
          ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
          integral_smul_measure,ENNReal.toReal_ofReal h₁,ENNReal.toReal_ofReal h₂]
      rfl
    by_cases hd : Disjoint (Iic (0 : ↥s → ℝ)) (range A)
    · obtain ⟨L,u,v,h₁,h₂,h₃⟩ := geometric_hahn_banach_closed_compact
        (convex_Iic _) isClosed_Iic hv (isCompact_range ha) hd
      obtain ⟨a,hn,he⟩ := price L h₁
      obtain ⟨x,hx⟩ := h s a hn
      let p : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩
      have hA : A p = fun i => T i.val x := by
        funext i
        exact integral_dirac (T i.val) x
      have hl := (h₁ _ (show (0 : ↥s → ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl)).trans
        (h₂.trans (h₃ _ (mem_range_self p)))
      rw [map_zero,hA,he] at hl
      exact (hl.not_ge hx).elim
    obtain ⟨y,hy,p,rfl⟩ := not_disjoint_iff.mp hd
    exact ⟨p,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hy ⟨i,hi⟩⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.inter_iInter_nonempty C hc hs
  exact ⟨p,fun i => mem_iInter.mp hp i⟩

end Positive

section RealLine
variable {μ ν : Measure ℝ} {B : ℝ}
lemma abs_int [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) (t : ℝ) :
    Integrable (fun x => |x-t|) μ := by
  apply Integrable.of_bound (by fun_prop) (B+|t|)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans (add_le_add hx le_rfl)

lemma sq_int [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) :
    Integrable (fun x => x^2) μ := by
  apply Integrable.of_bound (by fun_prop) (B^2)
  filter_upwards [hμ] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx _)

lemma pot_cont [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) : Continuous (fun t => ∫ x, |x-t| ∂μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,
    ← integral_sub (abs_int hμ s) (abs_int hμ t),← Real.norm_eq_abs]
  have ht := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => |x-s| - |x-t|) (C := |s-t|) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_left,
        abs_sub_comm]))
  simpa only [probReal_univ,mul_one] using ht

lemma area_id {x : ℝ} (hx : |x| ≤ B) :
    (∫ t in -B..B, |x-t|) = x^2+B^2 := by
  have hc : Continuous (fun t => |x-t|) := by fun_prop
  obtain ⟨l,r⟩ := abs_le.mp hx
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-B) x) (hc.intervalIntegrable x B)]
  have h1 : (∫ t in -B..x, |x-t|) = ∫ t in -B..x, x-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le l] at ht
    exact abs_of_nonneg (sub_nonneg.mpr ht.2)
  have h2 : (∫ t in x..B, |x-t|) = ∫ t in x..B, t-x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le r] at ht
    exact (abs_of_nonpos (sub_nonpos.mpr ht.1)).trans (neg_sub _ _)
  rw [h1,h2,intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_sub
    ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  change (x - -B)*x - (∫ t in -B..x, t) + ((∫ t in x..B, t) - (B-x)*x) = _
  rw [integral_id,integral_id]
  ring

lemma area_pot [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, |x| ≤ B) (hb : 0 < B) :
    (∫ t in -B..B, (∫ x, |x-t| ∂μ)) = (∫ x, x^2 ∂μ) + B^2 := by
  have hle : -B ≤ B := by linarith
  let ρ : Measure ℝ := volume.restrict (Ioc (-B) B)
  have : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hi : Integrable (Function.uncurry fun t x : ℝ => |x-t|) (ρ.prod μ) := by
    apply Integrable.of_bound (by unfold Function.uncurry; fun_prop) (B+B)
    have hh : ∀ᵐ t ∂ρ, |t| ≤ B := (ae_restrict_mem measurableSet_Ioc).mono
      fun _ ht => abs_le.mpr ⟨ht.1.le,ht.2⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
      Measure.quasiMeasurePreserving_snd.ae hμ] with p hp hq
    rw [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add hq hp)
  rw [intervalIntegral.integral_of_le hle]
  rw [integral_integral_swap hi]
  have he : (∫ x, ∫ t, |x-t| ∂ρ ∂μ) = (∫ x, x^2+B^2 ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    rw [← area_id hx,intervalIntegral.integral_of_le hle]
  rw [he,integral_add (sq_int hμ) (integrable_const _),integral_const,probReal_univ,one_smul]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem square_le (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t, (∫ x, |x-t| ∂μ) ≤ (∫ x, |x-t| ∂ν)) : (∫ x, x^2 ∂μ) ≤ ∫ x, x^2 ∂ν := by
  let R := |B|+1
  have hr : 0 < R := by unfold R; positivity
  have hb : B ≤ R := (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)
  have he := intervalIntegral.integral_mono_on (μ := volume) (show -R ≤ R by linarith)
    ((pot_cont hm).intervalIntegrable _ _) ((pot_cont hn).intervalIntegrable _ _)
    (fun t _ => h t)
  rw [area_pot (hm.mono fun _ hx => hx.trans hb) hr,
    area_pot (hn.mono fun _ hx => hx.trans hb) hr] at he
  exact le_of_add_le_add_right he

theorem pot_exact (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t, (∫ x, |x-t| ∂μ) ≤ (∫ x, |x-t| ∂ν))
    (hs : (∫ x, x^2 ∂ν) ≤ ∫ x, x^2 ∂μ) (t : ℝ) : (∫ x, |x-t| ∂μ) = (∫ x, |x-t| ∂ν) := by
  let R := |B|+|t|+1
  have hr : 0 < R := by unfold R; positivity
  have hb : B ≤ R := by unfold R; linarith [le_abs_self B,abs_nonneg t]
  have ht : t ∈ Icc (-R) R := abs_le.mp (by unfold R; linarith [abs_nonneg B])
  refine (h t).eq_or_lt.resolve_right fun hlt => ?_
  have he := intervalIntegral.integral_pos (f := fun u => (∫ x, |x-u| ∂ν) - (∫ x, |x-u| ∂μ))
    (show -R < R by linarith) ((pot_cont hn).sub (pot_cont hm)).continuousOn
    (fun u _ => sub_nonneg.mpr (h u)) ⟨t,ht,sub_pos.mpr hlt⟩
  rw [intervalIntegral.integral_sub ((pot_cont hn).intervalIntegrable _ _)
    ((pot_cont hm).intervalIntegrable _ _),area_pot (hn.mono fun _ hx => hx.trans hb) hr,
      area_pot (hm.mono fun _ hx => hx.trans hb) hr] at he
  linarith

lemma law_of_pot (hm : ∀ᵐ x ∂μ, |x| ≤ B) (hn : ∀ᵐ x ∂ν, |x| ≤ B)
    (h : ∀ t : ℝ, (∫ x, |x-t| ∂μ) = ∫ x, |x-t| ∂ν) : μ = ν := by
  let eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  let diff (t : ℝ) (n : ℕ) (x : ℝ) := (|x-(t+eps n)|-|x-t|) / eps n
  let signAt (t x : ℝ) := if x ≤ t then (1:ℝ) else -1
  have eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

  have diff_le (t : ℝ) (n : ℕ) (x : ℝ) : ‖diff t n x‖ ≤ 1 := by
    unfold diff
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (eps_pos n),div_le_iff₀ (eps_pos n),one_mul]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
    rw [show x-(t+eps n)-(x-t) = -eps n by ring,abs_neg,abs_of_pos (eps_pos n)]

  have diff_lim (t x : ℝ) : Tendsto (fun n => diff t n x) atTop (𝓝 (signAt t x)) := by
    apply tendsto_const_nhds.congr'
    by_cases h : x ≤ t
    · filter_upwards with n
      unfold diff signAt
      rw [if_pos h,abs_of_nonpos (by linarith [eps_pos n] : x-(t+eps n) ≤ 0),
        abs_of_nonpos (sub_nonpos.mpr h),eq_div_iff (eps_pos n).ne']
      ring
    have he : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [he.eventually_lt_const (sub_pos.mpr (lt_of_not_ge h))] with n hn
    unfold diff signAt
    rw [if_neg h,abs_of_nonneg (by linarith : 0 ≤ x-(t+eps n)),
      abs_of_nonneg (by linarith : 0 ≤ x-t),eq_div_iff (eps_pos n).ne']
    ring

  have pot_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : ∀ᵐ x ∂μ, |x| ≤ B) (t : ℝ) :
      Tendsto (fun n => ((∫ x, |x-(t+eps n)| ∂μ)-(∫ x, |x-t| ∂μ)) / eps n) atTop
        (𝓝 (2 * μ.real (Iic t) - 1)) := by
    have hlim : Tendsto (fun n => ∫ x, diff t n x ∂μ) atTop (𝓝 (∫ x, signAt t x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (show Continuous (diff t n) by unfold diff; fun_prop).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall (diff_le t n))
        (Eventually.of_forall (diff_lim t))
    have ht : (∫ x, signAt t x ∂μ) = 2 * μ.real (Iic t) - 1 := by
      have he : signAt t = fun x => (Iic t).indicator (fun _ => (2:ℝ)) x - 1 := by
        funext x
        by_cases h : x ≤ t
        · unfold signAt
          rw [if_pos h,indicator_of_mem (show x ∈ Iic t from h)]; norm_num
        · unfold signAt
          rw [if_neg h,indicator_of_notMem (show x ∉ Iic t from h)]; norm_num
      rw [he,integral_sub ((integrable_const _).indicator measurableSet_Iic)
        (integrable_const _),integral_indicator measurableSet_Iic,
        setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_comm]
    rw [ht] at hlim
    apply hlim.congr'
    filter_upwards with n
    rw [← integral_sub (abs_int hm _) (abs_int hm _),← integral_div]

  apply Measure.ext_of_Iic
  intro t
  have ht := pot_deriv hm t
  simp only [h] at ht
  have he := tendsto_nhds_unique ht (pot_deriv hn t)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (Iic t) = ν.real (Iic t)
  linarith

end RealLine

section VectorLaw
variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
  {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
lemma proj_bound (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K)
    (hn : ∀ᵐ x ∂ν, x ∈ K) (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) :
    ∃ B, (∀ᵐ x ∂μ.map L, |x| ≤ B) ∧ ∀ᵐ x ∂ν.map L, |x| ≤ B := by
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn L.continuous.continuousOn
  have ht (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) : |L x| ≤ B := hb x hx
  have hc : MeasurableSet {x : ℝ | |x| ≤ B} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  exact ⟨B,(ae_map_iff L.continuous.measurable.aemeasurable hc).mpr (hm.mono ht),
    (ae_map_iff L.continuous.measurable.aemeasurable hc).mpr (hn.mono ht)⟩

lemma map_sq (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) (μ : Measure ((EuclideanSpace ℝ (Fin d)))) :
    (∫ x, x^2 ∂μ.map L) = ∫ x, (L x)^2 ∂μ :=
  integral_map L.continuous.measurable.aemeasurable
    (show Continuous fun x : ℝ => x^2 by fun_prop).aestronglyMeasurable

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma coordinate_sum (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :
    (∫ x, ‖A x‖^2 ∂μ) = ∑ i : Fin d, ∫ x, (A x i)^2 ∂μ := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact integral_finsetSum _ (fun i _ =>
    int_on_support hk hm (show Continuous fun x => (A x i)^2 by fun_prop))

theorem trace_unique (hk : IsCompact K) (hm : ∀ᵐ x ∂μ, x ∈ K) (hn : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) (t : ℝ), (∫ x, |L x-t| ∂μ) ≤ ∫ x, |L x-t| ∂ν)
    (he : (∫ x, ‖x‖^2 ∂ν) ≤ ∫ x, ‖x‖^2 ∂μ) : μ = ν := by
  have proj (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) (t : ℝ) : (∫ x, |x-t| ∂μ.map L) ≤ ∫ x, |x-t| ∂ν.map L := by
    have hc : Continuous fun x : ℝ => |x-t| := by fun_prop
    rw [integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    exact h L t
  have variance (L : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) :
      (∫ x, (L x)^2 ∂μ) ≤ ∫ x, (L x)^2 ∂ν := by
    have := Measure.isProbabilityMeasure_map (μ := μ) L.continuous.measurable.aemeasurable
    have := Measure.isProbabilityMeasure_map (μ := ν) L.continuous.measurable.aemeasurable
    obtain ⟨B,hμ,hν⟩ := proj_bound hk hm hn L
    rw [← map_sq,← map_sq]
    exact square_le hμ hν (proj L)
  have lift (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d))) :
      (∫ x, ‖A x‖^2 ∂μ) ≤ ∫ x, ‖A x‖^2 ∂ν := by
    rw [coordinate_sum hk hm A,coordinate_sum hk hn A]
    exact Finset.sum_le_sum fun i _ => variance ((EuclideanSpace.proj i).comp A)
  let residual (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d)) :=
    (‖v‖^2 : ℝ) • ContinuousLinearMap.id ℝ ((EuclideanSpace ℝ (Fin d))) - (innerSL ℝ v).smulRight v
  let energy (x : EuclideanSpace ℝ (Fin d)) := ‖x‖^2
  have energy_cont : Continuous energy := by unfold energy; fun_prop
  have residual_norm (v x : EuclideanSpace ℝ (Fin d)) :
      ‖residual v x‖^2 = (‖v‖^2)^2 * energy x - ‖v‖^2 * ⟪v,x⟫^2 := by
    change ‖(‖v‖^2 : ℝ) • x - ⟪v,x⟫ • v‖^2 = _
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm v x,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),mul_pow (|⟪v,x⟫|),sq_abs]
    unfold energy
    ring

  have residual_mean {μ : Measure ((EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ] (hm : ∀ᵐ x ∂μ, x ∈ K) (v : EuclideanSpace ℝ (Fin d)) :
      (∫ x, ‖residual v x‖^2 ∂μ) = (‖v‖^2)^2 * (∫ x, energy x ∂μ)
        - ‖v‖^2 * ∫ x, ⟪v,x⟫^2 ∂μ := by
    simp only [residual_norm]
    have hi := int_on_support hk hm (show Continuous (fun x => ⟪v,x⟫^2) by fun_prop)
    rw [integral_sub ((int_on_support hk hm energy_cont).const_mul _) (hi.const_mul _),
      integral_const_mul,integral_const_mul]

  have reverse (v : EuclideanSpace ℝ (Fin d)) :
      (∫ x, ⟪v,x⟫^2 ∂ν) ≤ ∫ x, ⟪v,x⟫^2 ∂μ := by
    by_cases hv : v = 0
    · simp [hv]
    have hle := lift (residual v)
    rw [residual_mean hm,residual_mean hn] at hle
    change (∫ x, energy x ∂ν) ≤ ∫ x, energy x ∂μ at he
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (‖v‖^2))]
  apply Measure.ext_of_charFunDual
  funext L
  let v := (InnerProductSpace.toDual ℝ ((EuclideanSpace ℝ (Fin d)))).symm L
  have hv (x : EuclideanSpace ℝ (Fin d)) : L x = ⟪v,x⟫ :=
    (congrArg (fun f : ((EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) => f x) ((InnerProductSpace.toDual ℝ ((EuclideanSpace ℝ (Fin d)))).apply_symm_apply L)).symm
  have := Measure.isProbabilityMeasure_map (μ := μ) L.continuous.measurable.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) L.continuous.measurable.aemeasurable
  obtain ⟨B,hμ,hν⟩ := proj_bound hk hm hn L
  have hs : (∫ x, x^2 ∂ν.map L) ≤ ∫ x, x^2 ∂μ.map L := by
    rw [map_sq,map_sq]
    simp only [hv]
    exact reverse v
  have hp := law_of_pot hμ hν (pot_exact hμ hν (proj L) hs)
  have hc := congrArg (fun σ => charFunDual σ (ContinuousLinearMap.id ℝ ℝ)) hp
  simp only [charFunDual_map] at hc
  exact hc

end VectorLaw

section Recovery
variable {d n : ℕ} {K : Set ((EuclideanSpace ℝ (Fin d)))}

set_option maxHeartbeats 1400000 in
lemma recover (hk : IsConvexBody K) (hn : 0 < n)
    (h : ∀ (I : Type) [Fintype I] (q : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)),
      let f := fun x : EuclideanSpace ℝ (Fin d) => (∑ j, |(q j).1 x - (q j).2|) - ‖x‖^2
      ∃ x : Fin n → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ K) ∧
        (∑ i, x i) = n • (∫ z, z ∂uniformOn K) ∧
        (∑ i, f (x i)) ≤ (n:ℝ) * ∫ z, f z ∂uniformOn K) :
    ∃ π : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x => x i) = uniformOn K) ∧
      ∀ᵐ x ∂π, (∀ i, x i ∈ K) ∧ ∑ i, x i = n • ∫ z, z ∂uniformOn K := by
  have := uniformOn_probability hk
  let c₀ := ∫ z, z ∂uniformOn K
  let C : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = n • c₀}
  have hc : IsCompact C := fixedSum_compact hk.1 _
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let width (q : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) := |q.1 x - q.2|
  let energy (x : EuclideanSpace ℝ (Fin d)) := ‖x‖^2
  let price (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (x : EuclideanSpace ℝ (Fin d)) :=
    match q with
    | none => -energy x
    | some a => width a x
  let pay (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (x : EuclideanSpace ℝ (Fin d)) :=
    price q x - ∫ y, price q y ∂uniformOn K
  have price_cont (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : Continuous (price q) := by
    cases q with
    | none => exact (show Continuous energy by unfold energy; fun_prop).neg
    | some a => exact (show Continuous (width a) by unfold width; fun_prop)
  have pay_cont (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : Continuous (pay q) :=
    (price_cont q).sub continuous_const
  have at_center (q : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) : pay (some q) c₀ ≤ 0 := by
    change |q.1 c₀ - q.2| - (∫ x, |q.1 x - q.2| ∂uniformOn K) ≤ 0
    rw [sub_nonpos,← Real.norm_eq_abs]
    have hi := q.1.integrable_comp (id_int hk)
    have he : q.1 c₀-q.2 = ∫ x, q.1 x - q.2 ∂uniformOn K := by
      rw [integral_sub hi (integrable_const _),q.1.integral_comp_comm (id_int hk),
        integral_const,probReal_univ,one_smul]
    rw [he]
    exact norm_integral_le_integral_norm (fun x => q.1 x - q.2)
  let weightE (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (w : ℝ) :=
    match q with
    | none => w
    | some _ => 0
  let scaledCut (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (w c : ℝ) : ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ) :=
    match q with
    | none => (0,0)
    | some (L,t) => ((w/c) • L, (w/c)*t)
  have split_price (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (x : EuclideanSpace ℝ (Fin d)) :
      w * price q x = c * width (scaledCut q w c) x - weightE q w * energy x := by
    rcases q with _|⟨L,t⟩
    · simp [price,weightE,scaledCut,width]
    · change w * |L x - t| = c * |(w/c) * L x - (w/c)*t| - 0*energy x
      rw [zero_mul,sub_zero,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hw hc.le),
        ← mul_assoc,mul_div_cancel₀ _ hc.ne']

  have aggregate (I : Type) [Fintype I] (q : I → Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) (w : I → ℝ)
      (hw : ∀ j, 0 ≤ w j) :
      ∃ x ∈ C, ∑ i, ∑ j, w j * pay (q j) (x i) ≤ 0 := by
    let score (r : I → ((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)) (x : EuclideanSpace ℝ (Fin d)) := (∑ j, width (r j) x) - energy x
    let c := ∑ j, weightE (q j) (w j)
    have hn₀ (i) : 0 ≤ weightE (q i) (w i) := by
      have hi := hw i
      unfold weightE
      split <;> first | assumption | exact le_rfl
    have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hn₀ i
    rcases hc.eq_or_lt with h0|hp
    · refine ⟨fun _ => c₀,⟨fun _ => center_mem hk,by simp⟩,?_⟩
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      have he : weightE (q j) (w j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun k _ => hn₀ k)).mp
          h0.symm j (Finset.mem_univ _)
      cases hj : q j with
      | none =>
        rw [hj] at he
        change w j = 0 at he
        rw [he,zero_mul]
      | some u => exact mul_nonpos_of_nonneg_of_nonpos (hw j) (at_center u)
    let r (j : I) := scaledCut (q j) (w j) c
    have he (x) : (∑ j, w j * price (q j) x) = c * score r x  := by
      have heq : ∑ j, weightE (q j) (w j) = c := rfl
      simp only [fun j => split_price (q j) hp (hw j) x,Finset.sum_sub_distrib,
        ← Finset.mul_sum,← Finset.sum_mul,heq,score,mul_sub,r]
    have he' : (∑ j, w j * ∫ y, price (q j) y ∂uniformOn K) =
        c * ∫ y, score r y ∂uniformOn K := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ (fun i _ =>
        (int_on_body hk (price_cont (q i))).const_mul (w i))]
      simp only [he]
    obtain ⟨x,hx,hx₀,hb⟩ := h I r
    refine ⟨x,⟨hx,hx₀⟩,?_⟩
    have eq (z) : (∑ j, w j * pay (q j) z) =
        c * (score r z - ∫ y, score r y ∂uniformOn K) := by
      simp only [pay,mul_sub,Finset.sum_sub_distrib,he,he']
    simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hb)

  have : NeZero n := ⟨hn.ne'⟩
  let T (r : Fin n × Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) : BoundedContinuousFunction C ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : C => pay r.2 (x.val r.1),
      (pay_cont _).comp ((continuous_apply r.1).comp continuous_subtype_val)⟩
  have hT (s : Finset (Fin n × Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ)))) (a : ↥s → ℝ) (ha : ∀ i, 0 ≤ a i) :
      ∃ x : C, ∑ i : ↥s, a i * T i.val x ≤ 0 := by
    obtain ⟨x,hx,hl⟩ := aggregate ↥s (fun j => j.val.2) a ha
    let S (k : Fin n) := ∑ j : ↥s, a j * pay j.val.2 (x (j.val.1+k))
    have hle : ∑ k, S k ≤ ∑ _ : Fin n, (0:ℝ) := by
      unfold S
      rw [Finset.sum_comm,Finset.sum_const_zero]
      rw [Finset.sum_comm] at hl
      refine le_trans (le_of_eq ?_) hl
      exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addLeft j.val.1)
        (fun i => a j * pay j.val.2 (x i))
    obtain ⟨k,_,hk'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
    exact ⟨⟨fun i => x (i+k),fun i => hx.1 _,(Equiv.sum_comp (Equiv.addRight k) x).trans hx.2⟩,hk'⟩
  obtain ⟨p,hp⟩ := Positive.simultaneous T hT
  have hm : Measurable (Subtype.val : C → Fin n → EuclideanSpace ℝ (Fin d)) := measurable_subtype_coe
  let π := (p : Measure C).map Subtype.val
  have hπ : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hx : ∀ᵐ x ∂π, x ∈ C := by
    apply (ae_map_iff hm.aemeasurable hc.measurableSet).mpr
    exact Eventually.of_forall fun x => x.property
  refine ⟨π,hπ,fun i => ?_,hx⟩
  let μ := π.map (fun x => x i)
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  have hh : ∀ᵐ x ∂μ, x ∈ K :=
    (ae_map_iff (μ := π) (f := fun x => x i) (p := fun x => x ∈ K)
      (measurable_pi_apply i).aemeasurable hk.1.measurableSet).mpr
      (hx.mono fun _ ht => ht.1 i)
  have hl (q : Option (((EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × ℝ))) :
      (∫ x, price q x ∂μ) ≤ ∫ x, price q x ∂uniformOn K := by
    have he : (∫ x, pay q x ∂μ) ≤ 0 := by
      have hf : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) => pay q (x i) :=
        (pay_cont q).comp (continuous_apply i)
      unfold μ π
      rw [integral_map (measurable_pi_apply i).aemeasurable
        (pay_cont q).aestronglyMeasurable,integral_map hm.aemeasurable hf.aestronglyMeasurable]
      exact hp (i,q)
    unfold pay at he
    rw [integral_sub (int_on_support hk.1 hh (price_cont q)) (integrable_const _),
      integral_const,probReal_univ,one_smul] at he
    exact sub_nonpos.mp he
  apply trace_unique hk.1 hh (uniformOn_ae hk.1) (fun L t => hl (some (L,t)))
  have ht := hl none
  change (∫ x, -energy x ∂μ) ≤ ∫ x, -energy x ∂uniformOn K at ht
  rw [integral_neg,integral_neg,neg_le_neg_iff] at ht
  exact ht

end Recovery


section GridProof

variable {d n : ℕ}

private lemma scale_pos (m : ℕ) : (0 : ℝ) < (m : ℝ) + 1 := by positivity

private lemma scale_one (m : ℕ) : (1 : ℝ) ≤ (m : ℝ) + 1 := by simp

private lemma inv_scale_zero : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma near_iff' {A : Finset (Fin d → ℤ)} {z : Fin d → ℤ} :
    z ∈ (A.biUnion fun a => Fintype.piFinset fun i =>
      Finset.Icc (a i - ((d : ℤ) + 2)) (a i + ((d : ℤ) + 2))) ↔
    ∃ a ∈ A, ∀ i, |z i - a i| ≤ (d : ℤ) + 2 := by
  rw [Finset.mem_biUnion]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, abs_le]
  omega

private lemma subset_near' (A : Finset (Fin d → ℤ)) :
    A ⊆ A.biUnion fun a => Fintype.piFinset fun i =>
      Finset.Icc (a i - ((d : ℤ) + 2)) (a i + ((d : ℤ) + 2)) :=
  fun a ha => near_iff'.mpr ⟨a, ha, fun _ => by simp; omega⟩

private lemma index_meas' : Measurable (fun x : Fin d → ℝ => fun i => ⌊x i⌋) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).floor

private lemma tile_volume' (a : Fin d → ℤ) :
    (volume : Measure (Fin d → ℝ)) {x | (fun i => ⌊x i⌋) = a} = 1 := by
  have heq : {x : Fin d → ℝ | (fun i => ⌊x i⌋) = a} =
      univ.pi fun i => Ico (a i : ℝ) (a i + 1) := by
    ext x
    simp only [mem_ofPred_eq, funext_iff, Int.floor_eq_iff, Set.mem_pi,
      mem_univ, true_implies, mem_Ico]
  rw [heq, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ico]

private lemma cell_sum' (A : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    (∫ x in ⋃ a ∈ A, {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a}, f (fun i => ⌊x i⌋)) =
      ∑ a ∈ A, f a := by
  let tile (a : Fin d → ℤ) := {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a}
  have hm (a : Fin d → ℤ) : MeasurableSet (tile a) := index_meas' (measurableSet_singleton a)
  have hd : (A : Set (Fin d → ℤ)).PairwiseDisjoint tile := fun a _ b _ h =>
    disjoint_left.mpr fun x ha hb => h ((show (fun i => ⌊x i⌋) = a from ha).symm.trans hb)
  have he (a : Fin d → ℤ) : Set.EqOn (fun x => f (fun i => ⌊x i⌋)) (fun _ => f a) (tile a) :=
    fun x hx => congrArg f hx
  have hi (a : Fin d → ℤ) : IntegrableOn (fun x => f (fun i => ⌊x i⌋)) (tile a) :=
    (integrableOn_const (C := f a) (μ := volume) (by rw [tile_volume']; exact ENNReal.one_ne_top)).congr_fun
      (he a).symm (hm a)
  rw [integral_biUnion_finset A (fun a _ => hm a) hd (fun a _ => hi a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [setIntegral_congr_fun (hm a) (he a), setIntegral_const, measureReal_def,
    tile_volume', ENNReal.toReal_one, one_smul]

private lemma index_error' (x : Fin d → ℝ) :
    dist (fun i => (⌊x i⌋ : ℝ)) x ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one (x i)], by linarith [Int.floor_le (x i)]⟩

private lemma rounded_indices' {K : Set (Fin d → ℝ)} (hv : Convex ℝ K)
    (A : Finset (Fin d → ℤ)) (he : (A : Set (Fin d → ℤ)) = (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' K) :
    ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2 * c i| ≤ 1 := by
  intro u hu v hv'
  obtain ⟨a, ha, rfl⟩ := (show u ∈ (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' K by rwa [← he])
  obtain ⟨b, hb, rfl⟩ := (show v ∈ (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' K by rwa [← he])
  let z : Fin d → ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hz : z ∈ K := hv ha hb (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun i => ⌊z i⌋,
    show (fun i => ⌊z i⌋) ∈ (A : Set (Fin d → ℤ)) by rw [he]; exact mem_image_of_mem _ hz,
    fun i => ?_⟩
  let k : ℤ := ⌊a i⌋ + ⌊b i⌋ - 2 * ⌊z i⌋
  have hk : (-2 : ℝ) < k ∧ (k : ℝ) < 2 := by
    have hh : z i = 1 / 2 * a i + 1 / 2 * b i := rfl
    unfold k
    push_cast
    constructor <;> linarith [Int.floor_le (a i), Int.lt_floor_add_one (a i),
      Int.floor_le (b i), Int.lt_floor_add_one (b i), Int.floor_le (z i), Int.lt_floor_add_one (z i)]
  have hk' : -2 < k ∧ k < 2 := by exact_mod_cast hk
  change |k| ≤ 1
  rw [abs_le]
  omega

private lemma finite_indices' {C : Set (Fin d → ℝ)} (hc : IsCompact C) :
    ((fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' C).Finite := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  apply (Set.Finite.pi (fun _ : Fin d => finite_Icc ⌊-r⌋ ⌊r⌋)).subset
  rintro _ ⟨x, hx, rfl⟩ i _
  have hh := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp (hr hx))
  rw [Real.norm_eq_abs, abs_le] at hh
  exact ⟨Int.floor_mono hh.1, Int.floor_mono hh.2⟩

private lemma int_floor_div_tendsto (a : ℝ) :
    Tendsto (fun m : ℕ => (⌊((m : ℝ) + 1) * a⌋ : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 a) := by
  have hlow : ∀ m : ℕ, a - ((m : ℝ) + 1)⁻¹ ≤ (⌊((m : ℝ) + 1) * a⌋ : ℝ) / ((m : ℝ) + 1) := fun m => by
    have hs := scale_pos m
    have h1 := (Int.lt_floor_add_one (((m : ℝ) + 1) * a)).le
    have h2 : a - ((m : ℝ) + 1)⁻¹ = (((m : ℝ) + 1) * a - 1) / ((m : ℝ) + 1) := by field_simp [hs.ne']
    rw [h2, div_le_div_iff_of_pos_right hs]
    linarith
  have hup : ∀ m : ℕ, (⌊((m : ℝ) + 1) * a⌋ : ℝ) / ((m : ℝ) + 1) ≤ a := fun m => by
    have hs := scale_pos m
    exact (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have hl : Tendsto (fun m : ℕ => a - ((m : ℝ) + 1)⁻¹) atTop (𝓝 a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub inv_scale_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup

private lemma int_floor_div_abs_le (a : ℝ) (m : ℕ) :
    |(⌊((m : ℝ) + 1) * a⌋ : ℝ) / ((m : ℝ) + 1)| ≤ |a| + 1 := by
  have hs := scale_pos m
  have hi : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (scale_one m)
  rw [abs_le]
  constructor
  · have h1 := (Int.lt_floor_add_one (((m : ℝ) + 1) * a)).le
    have h2 : a - ((m : ℝ) + 1)⁻¹ ≤ (⌊((m : ℝ) + 1) * a⌋ : ℝ) / ((m : ℝ) + 1) := by
      have he : a - ((m : ℝ) + 1)⁻¹ = (((m : ℝ) + 1) * a - 1) / ((m : ℝ) + 1) := by field_simp [hs.ne']
      rw [he, div_le_div_iff_of_pos_right hs]
      linarith
    linarith [neg_abs_le a]
  · have h2 : (⌊((m : ℝ) + 1) * a⌋ : ℝ) / ((m : ℝ) + 1) ≤ a :=
      (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact Int.floor_le _)
    linarith [le_abs_self a]

set_option maxHeartbeats 1600000 in
private lemma exact_of_grid {K : Set (EuclideanSpace ℝ (Fin d))} (hd : 2 ≤ d) (hc : IsConvexBody K)
    (hg : ∀ A : Finset (Fin d → ℤ), A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∀ i, |a i + b i - 2 * c i| ≤ 1) →
      let nearA := A.biUnion fun a => Fintype.piFinset fun i =>
        Finset.Icc (a i - ((d : ℤ) + 2)) (a i + ((d : ℤ) + 2))
      ∀ r : ℤ, (∀ a ∈ nearA, ∀ j, |a j| ≤ r) →
      ∀ c₀ : ℕ, 0 < c₀ →
      ∀ cuts : List ((Fin d → ℤ) × ℤ),
        ∃ b : Fin (d + 1) → Fin d → ℤ, (∀ i, b i ∈ nearA) ∧
          (∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
            (A.card : ℤ) * ∑ i, (r + s * b i j) ≤
              (d + 1) * ∑ a ∈ nearA, (r + s * a j + 1)) ∧
          (A.card : ℤ) * ∑ i,
              ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
                (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum) ≤
            (d + 1) * ∑ a ∈ nearA,
              ((c₀ : ℤ) * ((d : ℤ) * r ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
                (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum)) :
    ∃ π : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x => x i) = uniformOn K) ∧
      ∀ᵐ x ∂π, (∀ i, x i ∈ K) ∧ ∑ i, x i = (d + 1) • ∫ z, z ∂uniformOn K := by
  let n := d + 1
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let K' : Set (Fin d → ℝ) := e '' K
  have hK'comp : IsCompact K' := hc.1.image e.continuous
  have hK'conv : Convex ℝ K' := hc.2.1.linear_image e.toLinearEquiv.toLinearMap
  have hK'ne : K'.Nonempty := (hc.2.2.mono interior_subset).image e
  have hvolK : volume K' = volume K := by
    rw [← hmp.measure_preimage hK'comp.measurableSet.nullMeasurableSet, preimage_image_eq K e.injective]
  have hvol_pos : 0 < volume.real K' := by
    rw [measureReal_def, hvolK]
    exact ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hc.2.2).trans_le (measure_mono interior_subset)).ne'
      hc.1.measure_lt_top.ne
  have hmap_u : (uniformOn K).map e = (volume K')⁻¹ • volume.restrict K' := by
    have hr := Measure.restrict_map (μ := volume) hmp.measurable hK'comp.measurableSet
    rw [preimage_image_eq K e.injective, hmp.map_eq] at hr
    rw [uniformOn, Measure.map_smul, hvolK, hr]
  let sc (m : ℕ) : ℝ := (m : ℝ) + 1
  let wt (m : ℕ) : ℝ := (sc m ^ d)⁻¹
  let pos (m : ℕ) (a : Fin d → ℤ) : Fin d → ℝ := (sc m)⁻¹ • fun i => (a i : ℝ)
  let cell (m : ℕ) (x : Fin d → ℝ) : Fin d → ℤ := fun i => ⌊sc m * x i⌋
  let nearF (A : Finset (Fin d → ℤ)) := A.biUnion fun a => Fintype.piFinset fun i =>
    Finset.Icc (a i - ((d : ℤ) + 2)) (a i + ((d : ℤ) + 2))
  let sites (m : ℕ) : Finset (Fin d → ℤ) :=
    (finite_indices' (hK'comp.image (f := fun x : Fin d → ℝ => sc m • x) (by fun_prop))).toFinset
  have sites_eq (m : ℕ) : (sites m : Set (Fin d → ℤ)) =
      (fun x : Fin d → ℝ => fun i => ⌊x i⌋) '' (sc m • K') := by
    unfold sites; rw [Set.Finite.coe_toFinset]; rfl
  have sites_mem (m : ℕ) (a : Fin d → ℤ) : a ∈ sites m ↔ ∃ x ∈ K', cell m x = a := by
    change a ∈ (sites m : Set (Fin d → ℤ)) ↔ _
    rw [sites_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_smul_set.mp hy
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact mem_image_of_mem _ (mem_smul_set.mpr ⟨x, hx, rfl⟩)
  have sites_ne (m : ℕ) : (sites m).Nonempty := by
    obtain ⟨x, hx⟩ := hK'ne
    exact ⟨cell m x, (sites_mem m _).mpr ⟨x, hx, rfl⟩⟩
  have sites_rd (m : ℕ) : ∀ a ∈ sites m, ∀ b ∈ sites m, ∃ c ∈ sites m, ∀ i, |a i + b i - 2 * c i| ≤ 1 :=
    rounded_indices' (hK'conv.smul _) _ (sites_eq m)
  let outer (m : ℕ) := nearF (sites m)
  let region (m : ℕ) (A : Finset (Fin d → ℤ)) := {x : Fin d → ℝ | cell m x ∈ A}
  let patch := cthickening ((d : ℝ) + 4) K'
  have hpatch : IsCompact patch := hK'comp.cthickening
  have cell_meas (m : ℕ) : Measurable (cell m) :=
    index_meas'.comp (f := fun x : Fin d → ℝ => sc m • x) (by fun_prop)
  have region_meas (m : ℕ) (A : Finset (Fin d → ℤ)) : MeasurableSet (region m A) :=
    (cell_meas m) A.finite_toSet.measurableSet
  have region_sum (m : ℕ) (A : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
      (∫ x in region m A, f (cell m x)) = wt m * ∑ a ∈ A, f a := by
    have hsr : sc m • region m A = ⋃ a ∈ A, {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a} := by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem₀ (scale_pos m).ne']
      change cell m ((sc m)⁻¹ • x) ∈ A ↔ x ∈ ⋃ a ∈ A, {y : Fin d → ℝ | (fun i => ⌊y i⌋) = a}
      have heq : cell m ((sc m)⁻¹ • x) = fun i => ⌊x i⌋ := by
        funext i
        change ⌊sc m * ((sc m)⁻¹ * x i)⌋ = ⌊x i⌋
        rw [← mul_assoc, mul_inv_cancel₀ (scale_pos m).ne', one_mul]
      rw [heq]
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
    have he := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (fun i => ⌊x i⌋))
      (region m A) (scale_pos m)
    rw [hsr, cell_sum', Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at he
    exact he
  have pos_cell (m : ℕ) (x : Fin d → ℝ) : dist (pos m (cell m x)) x ≤ (sc m)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left (index_error' (sc m • x)) (inv_pos.mpr (scale_pos m)).le
    rw [mul_one, ← Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le,
      ← dist_smul₀, inv_smul_smul₀ (scale_pos m).ne',
      Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le] at h
    exact h
  have outer_close (m : ℕ) (a : Fin d → ℤ) (ha : a ∈ outer m) :
      ∃ y ∈ K', dist (pos m a) y ≤ (sc m)⁻¹ * ((d : ℝ) + 3) := by
    obtain ⟨z, hz, he⟩ := near_iff'.mp ha
    obtain ⟨y, hy, rfl⟩ := (sites_mem m z).mp hz
    have hdz : dist (fun i => (a i : ℝ)) (fun i => (cell m y i : ℝ)) ≤ (d : ℝ) + 2 :=
      (dist_pi_le_iff (by positivity)).mpr fun i => by
        rw [Real.dist_eq]; exact_mod_cast he i
    have ht : dist (pos m a) (pos m (cell m y)) ≤ (sc m)⁻¹ * ((d : ℝ) + 2) := by
      rw [show pos m a = (sc m)⁻¹ • fun i => (a i : ℝ) from rfl,
        show pos m (cell m y) = (sc m)⁻¹ • fun i => (cell m y i : ℝ) from rfl,
        dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr (scale_pos m)).le]
      exact mul_le_mul_of_nonneg_left hdz (inv_pos.mpr (scale_pos m)).le
    exact ⟨y, hy, (dist_triangle _ (pos m (cell m y)) _).trans
      ((add_le_add ht (pos_cell m y)).trans (by linarith))⟩
  have region_close (m : ℕ) (x : Fin d → ℝ) (hx : x ∈ region m (outer m)) :
      ∃ y ∈ K', dist x y ≤ (sc m)⁻¹ * ((d : ℝ) + 4) := by
    obtain ⟨y, hy, he⟩ := outer_close m (cell m x) hx
    have hu := pos_cell m x
    rw [dist_comm] at hu
    exact ⟨y, hy, (dist_triangle _ (pos m (cell m x)) _).trans
      ((add_le_add hu he).trans (by linarith))⟩
  have outer_patch (m : ℕ) (a : Fin d → ℤ) (ha : a ∈ outer m) : pos m a ∈ patch := by
    obtain ⟨y, hy, he⟩ := outer_close m a ha
    exact mem_cthickening_of_dist_le _ _ _ _ hy (he.trans
      ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (scale_one m))).trans (by linarith)))
  have region_patch (m : ℕ) : region m (outer m) ⊆ patch := fun x hx => by
    obtain ⟨y, hy, he⟩ := region_close m x hx
    exact mem_cthickening_of_dist_le _ _ _ _ hy
      (he.trans (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (scale_one m))))
  have inner_mass (m : ℕ) : volume.real K' ≤ wt m * (sites m).card := by
    have hsub : K' ⊆ region m (sites m) := fun x hx => (sites_mem m _).mpr ⟨x, hx, rfl⟩
    have hreg : volume.real (region m (sites m)) = wt m * (sites m).card := by
      simpa only [setIntegral_const, smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
        using region_sum m (sites m) (fun _ => 1)
    rw [← hreg]
    refine measureReal_mono hsub ?_
    exact (measure_mono (show region m (sites m) ⊆ patch from fun x hx =>
      region_patch m (subset_near' (sites m) hx))).trans_lt hpatch.measure_lt_top |>.ne
  have region_stable (x : Fin d → ℝ) : ∀ᶠ m in atTop, x ∈ region m (outer m) ↔ x ∈ K' := by
    by_cases hx : x ∈ K'
    · exact Eventually.of_forall fun m => iff_of_true
        (subset_near' (sites m) ((sites_mem m _).mpr ⟨x, hx, rfl⟩)) hx
    have hp : 0 < infDist x K' :=
      (infDist_pos_iff_notMem_closure hK'ne).mp (by rwa [hK'comp.isClosed.closure_eq])
    have ht := inv_scale_zero.mul_const ((d : ℝ) + 4)
    rw [zero_mul] at ht
    filter_upwards [ht.eventually_lt_const hp] with m hm
    refine iff_of_false (fun hh => ?_) hx
    obtain ⟨y, hy, he⟩ := region_close m x hh
    exact hm.not_ge ((infDist_le_dist_of_mem hy).trans he)
  have quadrature (g : (Fin d → ℝ) → ℝ) (hgc : Continuous g) :
      Tendsto (fun m => wt m * ∑ a ∈ outer m, g (pos m a)) atTop (𝓝 (∫ x in K', g x)) := by
    let F (m : ℕ) := (region m (outer m)).indicator (fun x => g (pos m (cell m x)))
    obtain ⟨C, hC⟩ := hpatch.bddAbove_image hgc.norm.continuousOn
    let b := patch.indicator (fun _ => max C 0)
    have hb : Integrable b := (integrableOn_const (C := max C 0) hpatch.measure_lt_top.ne).integrable_indicator
      hpatch.measurableSet
    have hm (m : ℕ) : AEStronglyMeasurable (F m) volume :=
      ((measurable_of_countable (fun a => g (pos m a))).comp (cell_meas m)).aestronglyMeasurable.indicator
        (region_meas m _)
    have hh (m : ℕ) : ∀ᵐ x ∂volume, ‖F m x‖ ≤ b x := Eventually.of_forall fun x => by
      by_cases hx : x ∈ region m (outer m)
      · unfold F b
        rw [indicator_of_mem hx, indicator_of_mem (region_patch m hx)]
        exact (hC (mem_image_of_mem _ (outer_patch m _ hx))).trans (le_max_left _ _)
      · unfold F
        rw [indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun _ _ => le_max_right _ _) x
    have hl : ∀ᵐ x ∂volume, Tendsto (fun m => F m x) atTop (𝓝 (K'.indicator g x)) :=
      Eventually.of_forall fun x => by
        have hpl : Tendsto (fun m => pos m (cell m x)) atTop (𝓝 x) :=
          tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun m => pos_cell m x) inv_scale_zero)
        by_cases hx : x ∈ K'
        · rw [indicator_of_mem hx]
          apply ((hgc.tendsto x).comp hpl).congr'
          filter_upwards [region_stable x] with m hm
          dsimp only [F, Function.comp_apply]; rw [indicator_of_mem (hm.mpr hx)]
        · rw [indicator_of_notMem hx]
          apply tendsto_const_nhds.congr'
          filter_upwards [region_stable x] with m hm
          unfold F; rw [indicator_of_notMem (hm.not.mpr hx)]
    have he (m : ℕ) : (∫ x, F m x) = wt m * ∑ a ∈ outer m, g (pos m a) := by
      unfold F; rw [integral_indicator (region_meas m _)]
      exact region_sum m (outer m) (fun a => g (pos m a))
    simpa only [integral_indicator hK'comp.measurableSet, he] using
      tendsto_integral_of_dominated_convergence b hm hb hh hl
  have mass_limit : Tendsto (fun m => wt m * (outer m).card) atTop (𝓝 (volume.real K')) := by
    simpa only [setIntegral_const, smul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
      using quadrature (fun _ => 1) continuous_const
  obtain ⟨r₀, hr₀⟩ := hpatch.isBounded.subset_closedBall 0
  obtain ⟨R₀, hR₀⟩ := exists_int_gt r₀
  let R : ℤ := max R₀ 0
  have hR (m : ℕ) (a : Fin d → ℤ) (ha : a ∈ outer m) (j : Fin d) : |a j| ≤ ((m : ℤ) + 1) * R := by
    have hh := (norm_le_pi_norm (pos m a) j).trans
      ((mem_closedBall_zero_iff.mp (hr₀ (outer_patch m a ha))).trans hR₀.le)
    change ‖(sc m)⁻¹ * (a j : ℝ)‖ ≤ (R₀ : ℝ) at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (scale_pos m)),
      inv_mul_le_iff₀ (scale_pos m)] at hh
    have h1 : |(a j : ℝ)| ≤ (((m : ℤ) + 1) * R₀ : ℤ) := by
      simpa only [sc, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] using hh
    have h2 : |a j| ≤ ((m : ℤ) + 1) * R₀ := by exact_mod_cast h1
    exact h2.trans (mul_le_mul_of_nonneg_left (le_max_left R₀ 0) (by omega))
  have hK'bound (y : Fin d → ℝ) (hy : y ∈ K') (j : Fin d) : |y j| ≤ (R : ℝ) := by
    have hle (m : ℕ) : |pos m (cell m y) j| ≤ (R : ℝ) := by
      have ha : cell m y ∈ outer m := subset_near' (sites m) ((sites_mem m _).mpr ⟨y, hy, rfl⟩)
      have hh : |(cell m y j : ℝ)| ≤ (((m : ℤ) + 1) * R : ℤ) := by exact_mod_cast hR m _ ha j
      rw [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] at hh
      change |(sc m)⁻¹ * (cell m y j : ℝ)| ≤ (R : ℝ)
      rw [abs_mul, abs_of_pos (inv_pos.mpr (scale_pos m)), inv_mul_le_iff₀ (scale_pos m)]
      exact hh
    have hpl : Tendsto (fun m => pos m (cell m y)) atTop (𝓝 y) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun m => pos_cell m y) inv_scale_zero)
    exact le_of_tendsto (((continuous_abs.comp (continuous_apply j)).tendsto y).comp hpl)
      (Eventually.of_forall hle)
  let slack (m : ℕ) : ℝ := (n : ℝ) * (wt m * (outer m).card + volume.real K') * (sc m)⁻¹
  have slack_zero : Tendsto slack atTop (𝓝 0) := by
    have h := (((mass_limit.add_const (volume.real K')).const_mul (n : ℝ)).mul inv_scale_zero)
    rw [mul_zero] at h; exact h
  have outer_limit {x : ℕ → Fin d → ℝ} {y : Fin d → ℝ} {φ : ℕ → ℕ}
      (hx : ∀ m, ∃ a ∈ outer (φ m), x m = pos (φ m) a)
      (hφ : Tendsto φ atTop atTop) (hy : Tendsto x atTop (𝓝 y)) : y ∈ K' := by
    have he := ((continuous_infDist_pt K').tendsto y).comp hy
    have ht := (inv_scale_zero.comp hφ).mul_const ((d : ℝ) + 3)
    rw [zero_mul] at ht
    have hl : infDist y K' ≤ 0 := le_of_tendsto_of_tendsto he ht (Eventually.of_forall fun m => by
      obtain ⟨a, ha, h⟩ := hx m
      obtain ⟨z, hz, hz'⟩ := outer_close (φ m) a ha
      change infDist (x m) K' ≤ _
      rw [h]; exact (infDist_le_dist_of_mem hz).trans hz')
    have hu := (mem_closure_iff_infDist_zero hK'ne).mpr (hl.antisymm infDist_nonneg)
    rwa [hK'comp.isClosed.closure_eq] at hu
  let μK : Measure (Fin d → ℝ) := (volume K')⁻¹ • volume.restrict K'
  have hμK_prob : IsProbabilityMeasure μK := by
    change IsProbabilityMeasure ((volume K')⁻¹ • volume.restrict K')
    rw [← hmap_u]
    have := uniformOn_probability hc
    exact Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  let cK : Fin d → ℝ := ∫ y, y ∂μK
  have hcK : cK = e (∫ z, z ∂uniformOn K) := by
    unfold cK μK
    rw [← hmap_u, integral_map e.continuous.measurable.aemeasurable
      (show Continuous (fun x : Fin d → ℝ => x) from continuous_id).aestronglyMeasurable]
    exact e.toContinuousLinearMap.integral_comp_comm (id_int hc)
  let realStruct (c₀ : ℕ) (L : List ((Fin d → ℤ) × ℤ)) (y : Fin d → ℝ) : ℝ :=
    (c₀ : ℝ) * ((d : ℝ) * (R : ℝ) ^ 2 - ∑ j : Fin d, (y j) ^ 2) +
      (L.map fun t => |(∑ j : Fin d, (t.1 j : ℝ) * y j) - (t.2 : ℝ)|).sum
  have realStruct_cont (c₀ : ℕ) (L : List ((Fin d → ℤ) × ℤ)) : Continuous (realStruct c₀ L) := by
    unfold realStruct
    refine Continuous.add (by fun_prop) ?_
    induction L with
    | nil => exact continuous_const
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Continuous.add (by fun_prop) ih
  have struct_tuple (c₀ : ℕ) (hc₀ : 0 < c₀) (L : List ((Fin d → ℤ) × ℤ)) :
      ∃ x : Fin n → Fin d → ℝ, (∀ i, x i ∈ K') ∧ (∑ i, x i) = (n : ℝ) • cK ∧
        ∑ i, realStruct c₀ L (x i) ≤ (n : ℝ) * ∫ y, realStruct c₀ L y ∂μK := by
    let G := realStruct c₀ L
    have hG : Continuous G := realStruct_cont c₀ L
    have hword (m : ℕ) : ∃ z : Fin n → Fin d → ℝ,
        (∀ i, ∃ a ∈ outer m, z i = pos m a) ∧
        volume.real K' * ∑ i, G (z i) ≤ (n : ℝ) * (wt m * ∑ a ∈ outer m, G (pos m a)) ∧
        ∀ (j : Fin d) (s : ℤ), s = 1 ∨ s = -1 →
          volume.real K' * ∑ i, ((R : ℝ) + (s : ℝ) * z i j) ≤
            (n : ℝ) * (wt m * ∑ a ∈ outer m, ((R : ℝ) + (s : ℝ) * pos m a j)) + slack m := by
      let cuts : List ((Fin d → ℤ) × ℤ) :=
        L.map fun t => (fun j => ((m : ℤ) + 1) * t.1 j, ((m : ℤ) + 1) ^ 2 * t.2)
      obtain ⟨b, hb, hcoord, hf⟩ := hg (sites m) (sites_ne m) (sites_rd m)
        (((m : ℤ) + 1) * R) (hR m) c₀ hc₀ cuts
      refine ⟨fun i => pos m (b i), fun i => ⟨b i, hb i, rfl⟩, ?_, ?_⟩
      · have hcut_sc (M : List ((Fin d → ℤ) × ℤ)) (a : Fin d → ℤ) :
            (((M.map fun t => (fun j => ((m : ℤ) + 1) * t.1 j, ((m : ℤ) + 1) ^ 2 * t.2)).map
              fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℝ) =
            sc m ^ 2 * (M.map fun t => |(∑ j : Fin d, (t.1 j : ℝ) * pos m a j) - (t.2 : ℝ)|).sum := by
          induction M with
          | nil => simp
          | cons hd tl ih =>
            rw [List.map_cons, List.map_cons, List.sum_cons, Int.cast_add, ih,
              List.map_cons, List.sum_cons, mul_add]
            have hs := scale_pos m
            simp only [Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow,
              Int.cast_add, Int.cast_natCast, Int.cast_one, pos, Pi.smul_apply, smul_eq_mul]
            have hfac :
                (∑ j : Fin d, ((m : ℝ) + 1) * (hd.1 j : ℝ) * (a j : ℝ)) -
                  ((m : ℝ) + 1) ^ 2 * (hd.2 : ℝ) =
                sc m ^ 2 * ((∑ j : Fin d, (hd.1 j : ℝ) * ((sc m)⁻¹ * (a j : ℝ))) - (hd.2 : ℝ)) := by
              rw [mul_sub, Finset.mul_sum]
              refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (by unfold sc; ring)
              unfold sc; field_simp [hs.ne']
            rw [hfac, abs_mul, abs_of_pos (pow_pos hs 2)]
        have hrew (a : Fin d → ℤ) :
            ((c₀ : ℤ) * ((d : ℤ) * (((m : ℤ) + 1) * R) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℝ) =
            sc m ^ 2 * G (pos m a) := by
          have hs := scale_pos m
          change _ = sc m ^ 2 * realStruct c₀ L (pos m a)
          unfold realStruct
          rw [mul_add]
          refine congrArg₂ _ ?_ (by simpa [cuts] using hcut_sc L a)
          simp only [pos, Pi.smul_apply, smul_eq_mul]
          have hsum :
              (∑ j : Fin d, ((sc m)⁻¹ * (a j : ℝ)) ^ 2) =
              (sc m ^ 2)⁻¹ * ∑ j : Fin d, (a j : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, inv_pow]
          push_cast [sc]
          rw [hsum]
          unfold sc
          field_simp [hs.ne']
        have hs : 0 < sc m ^ 2 := pow_pos (scale_pos m) 2
        have hfr : ((sites m).card : ℝ) *
            ∑ i, ((c₀ : ℤ) * ((d : ℤ) * (((m : ℤ) + 1) * R) ^ 2 - ∑ j : Fin d, (b i j) ^ 2) +
              (cuts.map fun c => |(∑ j : Fin d, c.1 j * b i j) - c.2|).sum : ℝ) ≤
            (n : ℝ) * ∑ a ∈ outer m,
              ((c₀ : ℤ) * ((d : ℤ) * (((m : ℤ) + 1) * R) ^ 2 - ∑ j : Fin d, (a j) ^ 2) +
                (cuts.map fun c => |(∑ j : Fin d, c.1 j * a j) - c.2|).sum : ℝ) := by
          exact_mod_cast hf
        simp only [hrew, ← Finset.mul_sum] at hfr
        have hdiv : ((sites m).card : ℝ) * ∑ i, G (pos m (b i)) ≤
            (n : ℝ) * ∑ a ∈ outer m, G (pos m a) :=
          le_of_mul_le_mul_left (show sc m ^ 2 * (((sites m).card : ℝ) * ∑ i, G (pos m (b i))) ≤
            sc m ^ 2 * ((n : ℝ) * ∑ a ∈ outer m, G (pos m a)) by linarith) hs
        have hnn : 0 ≤ ∑ i, G (pos m (b i)) := Finset.sum_nonneg fun i _ => by
          have hE : 0 ≤ (d : ℝ) * (R : ℝ) ^ 2 - ∑ j : Fin d, (pos m (b i) j) ^ 2 := by
            have hle : ∑ j : Fin d, (pos m (b i) j) ^ 2 ≤ ∑ _ : Fin d, (R : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hh : |(b i j : ℝ)| ≤ (((m : ℤ) + 1) * R : ℤ) := by exact_mod_cast hR m _ (hb i) j
              rw [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] at hh
              have hbnd : |pos m (b i) j| ≤ (R : ℝ) := by
                change |(sc m)⁻¹ * (b i j : ℝ)| ≤ (R : ℝ)
                rw [abs_mul, abs_of_pos (inv_pos.mpr (scale_pos m)), inv_mul_le_iff₀ (scale_pos m)]
                exact hh
              rw [← sq_abs (pos m (b i) j)]
              exact pow_le_pow_left₀ (abs_nonneg _) hbnd 2
            simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using sub_nonneg.mpr hle
          have hL : 0 ≤ (L.map fun t => |(∑ j : Fin d, (t.1 j : ℝ) * pos m (b i) j) - (t.2 : ℝ)|).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hE) hL
        calc
          volume.real K' * ∑ i, G (pos m (b i))
            ≤ (wt m * (sites m).card) * ∑ i, G (pos m (b i)) :=
              mul_le_mul_of_nonneg_right (inner_mass m) hnn
          _ = wt m * (((sites m).card : ℝ) * ∑ i, G (pos m (b i))) := by ring
          _ ≤ wt m * ((n : ℝ) * ∑ a ∈ outer m, G (pos m a)) :=
              mul_le_mul_of_nonneg_left hdiv (inv_pos.mpr (pow_pos (scale_pos m) d)).le
          _ = (n : ℝ) * (wt m * ∑ a ∈ outer m, G (pos m a)) := by ring
      · intro j s hs
        have hst := scale_pos m
        let t := (sc m)⁻¹
        have ht : 0 < t := inv_pos.mpr hst
        have hcast (a : Fin d → ℤ) :
            (R : ℝ) + (s : ℝ) * pos m a j = t * ((((m : ℤ) + 1) * R + s * a j : ℤ) : ℝ) := by
          simp only [pos, Pi.smul_apply, smul_eq_mul, t, Int.cast_add, Int.cast_mul,
            Int.cast_natCast, Int.cast_one]
          rw [mul_add, ← mul_assoc (sc m)⁻¹ (sc m), inv_mul_cancel₀ hst.ne']
          unfold sc; ring
        have hnn : 0 ≤ ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) :=
          Finset.sum_nonneg fun i _ => by
            have hu := abs_le.mp (hR m _ (hb i) j)
            have hi : 0 ≤ ((m : ℤ) + 1) * R + s * b i j := by
              rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega
            exact_mod_cast hi
        have he : ((sites m).card : ℝ) * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) ≤
            (n : ℝ) * ∑ a ∈ outer m, ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ) := by
          exact_mod_cast hcoord j s hs
        have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          show (R : ℝ) + (s : ℝ) * pos m (b i) j ≤
            t * ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + t by
            rw [hcast]; exact le_add_of_nonneg_right ht.le
        have hy := Finset.sum_le_sum (s := outer m) fun a _ =>
          show t * ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ) ≤
            ((R : ℝ) + (s : ℝ) * pos m a j) + t by
            rw [hcast, Int.cast_add, Int.cast_one, mul_add, mul_one]
        have hx' : ∑ i, ((R : ℝ) + (s : ℝ) * pos m (b i) j) ≤
            t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + (n : ℝ) * t := by
          calc
            ∑ i, ((R : ℝ) + (s : ℝ) * pos m (b i) j)
              ≤ ∑ i, (t * ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + t) := hx
            _ = t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + (n : ℝ) * t := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hy
        have hw : 0 ≤ wt m := (inv_pos.mpr (pow_pos hst d)).le
        calc
          volume.real K' * ∑ i, ((R : ℝ) + (s : ℝ) * pos m (b i) j)
            ≤ volume.real K' * (t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ) + n * t) :=
              mul_le_mul_of_nonneg_left hx' measureReal_nonneg
          _ = volume.real K' * (t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ)) + volume.real K' * (n * t) := by ring
          _ ≤ (wt m * (sites m).card) * (t * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ)) + volume.real K' * (n * t) :=
              add_le_add (mul_le_mul_of_nonneg_right (inner_mass m) (mul_nonneg ht.le hnn)) le_rfl
          _ = (wt m * t) * (((sites m).card : ℝ) * ∑ i, ((((m : ℤ) + 1) * R + s * b i j : ℤ) : ℝ)) + volume.real K' * (n * t) := by ring
          _ ≤ (wt m * t) * ((n : ℝ) * ∑ a ∈ outer m, ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ)) + volume.real K' * (n * t) :=
              add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hw ht.le)) le_rfl
          _ = ((n : ℝ) * wt m) * (t * ∑ a ∈ outer m, ((((m : ℤ) + 1) * R + s * a j + 1 : ℤ) : ℝ)) + volume.real K' * (n * t) := by ring
          _ ≤ ((n : ℝ) * wt m) * ((∑ a ∈ outer m, ((R : ℝ) + (s : ℝ) * pos m a j)) + (outer m).card * t) + volume.real K' * (n * t) :=
              add_le_add (mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg n) hw)) le_rfl
          _ = (n : ℝ) * (wt m * ∑ a ∈ outer m, ((R : ℝ) + (s : ℝ) * pos m a j)) + slack m := by
              unfold slack t sc; ring
    choose z hz hl hcoord using hword
    have hmem (m : ℕ) (i : Fin n) : z m i ∈ patch := by
      obtain ⟨a, ha, hy⟩ := hz m i; rw [hy]; exact outer_patch m a ha
    obtain ⟨x, _, φ, hφ, ht⟩ := (isCompact_pi_infinite (fun _ : Fin n => hpatch)).isSeqCompact (x := z) hmem
    refine ⟨x, fun i => outer_limit (fun m => hz (φ m) i) hφ.tendsto_atTop (((continuous_apply i).tendsto x).comp ht), ?_, ?_⟩
    · funext j
      have hs (s : ℤ) (hs : s = 1 ∨ s = -1) :
          (n : ℝ) * R + (s : ℝ) * (∑ i, x i j) ≤ (n : ℝ) * ((R : ℝ) + (s : ℝ) * cK j) := by
        let af (y : Fin d → ℝ) : ℝ := (R : ℝ) + (s : ℝ) * y j
        have haf : Continuous af := by unfold af; fun_prop
        have hc' : Continuous (fun y : Fin n → Fin d → ℝ => ∑ i, af (y i)) :=
          continuous_finsetSum _ fun i _ => haf.comp (continuous_apply i)
        have hr := (((quadrature af haf).const_mul (n : ℝ)).add slack_zero).comp hφ.tendsto_atTop
        rw [add_zero] at hr
        have hh : volume.real K' * ∑ i, af (x i) ≤ (n : ℝ) * ∫ y in K', af y :=
          le_of_tendsto_of_tendsto (((hc'.tendsto x).comp ht).const_mul (volume.real K')) hr
            (Eventually.of_forall fun m => hcoord (φ m) j s hs)
        have hdiv : ∑ i, af (x i) ≤ (n : ℝ) * ∫ y, af y ∂μK := by
          unfold μK
          rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
            mul_left_comm (n : ℝ), le_inv_mul_iff₀ hvol_pos]
          exact hh
        have hint_id : Integrable (fun y : Fin d → ℝ => y) μK := by
          have hi := (show Continuous (fun y : Fin d → ℝ => y) from continuous_id).continuousOn.integrableOn_compact
            (μ := μK) hK'comp
          have hsupp : ∀ᵐ y ∂μK, y ∈ K' :=
            (ae_restrict_mem hK'comp.measurableSet).filter_mono Measure.smul_absolutelyContinuous.ae_le
          rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hsupp] at hi
        let Lproj : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
        have hia : (∫ y, af y ∂μK) = (R : ℝ) + (s : ℝ) * cK j := by
          change (∫ y, (R : ℝ) + (s : ℝ) * Lproj y ∂μK) = (R : ℝ) + (s : ℝ) * Lproj cK
          rw [integral_add (integrable_const _) ((Lproj.integrable_comp hint_id).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            Lproj.integral_comp_comm hint_id]
        rw [hia] at hdiv
        simpa only [af, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using hdiv
      have h₁ := hs 1 (Or.inl rfl)
      have h₂ := hs (-1) (Or.inr rfl)
      rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at h₁ h₂
      linarith only [h₁, h₂]
    · have hc' : Continuous (fun y : Fin n → Fin d → ℝ => ∑ i, G (y i)) :=
        continuous_finsetSum _ fun i _ => hG.comp (continuous_apply i)
      have hh : volume.real K' * ∑ i, G (x i) ≤ (n : ℝ) * ∫ y in K', G y :=
        le_of_tendsto_of_tendsto (((hc'.tendsto x).comp ht).const_mul (volume.real K'))
          (((quadrature G hG).const_mul (n : ℝ)).comp hφ.tendsto_atTop)
          (Eventually.of_forall fun m => hl (φ m))
      unfold μK
      rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul,
        mul_left_comm (n : ℝ), le_inv_mul_iff₀ hvol_pos]
      exact hh
  apply recover hc (by omega)
  intro I _ q
  let u (j : I) : Fin d → ℝ := fun k => (q j).1 (e.symm (Pi.single k 1))
  let t (j : I) : ℝ := (q j).2
  let target (y : Fin d → ℝ) : ℝ :=
    ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (y k) ^ 2) +
      ∑ j : I, |(∑ k : Fin d, u j k * y k) - t j|
  have htarget_eq (x : EuclideanSpace ℝ (Fin d)) :
      target (e x) = (d : ℝ) * (R : ℝ) ^ 2 + ((∑ j : I, |(q j).1 x - (q j).2|) - ‖x‖ ^ 2) := by
    have hnorm : ∑ k : Fin d, (e x k) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have hlin (j : I) : ∑ k : Fin d, u j k * e x k = (q j).1 x := by
      have hy : e x = ∑ k : Fin d, e x k • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
        calc
          e x = ∑ k : Fin d, (Pi.single k (e x k) : Fin d → ℝ) := (Finset.univ_sum_single (e x)).symm
          _ = ∑ k : Fin d, e x k • (Pi.single k (1 : ℝ) : Fin d → ℝ) :=
            Finset.sum_congr rfl fun k _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      have hmap := congrArg (fun z => (q j).1 (e.symm z)) hy
      rw [e.symm_apply_apply, map_sum, map_sum] at hmap
      rw [hmap]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    unfold target
    rw [hnorm]
    simp only [hlin, t]
    ring
  let v (m : ℕ) (j : I) : Fin d → ℤ := fun k => ⌊sc m * u j k⌋
  let s (m : ℕ) (j : I) : ℤ := ⌊sc m * t j⌋
  let L (m : ℕ) : List ((Fin d → ℤ) × ℤ) :=
    (Finset.univ : Finset I).toList.map fun j => (v m j, s m j)
  let approx (m : ℕ) (y : Fin d → ℝ) : ℝ := (sc m)⁻¹ * realStruct (m + 1) (L m) y
  have happrox_eq (m : ℕ) (y : Fin d → ℝ) :
      approx m y = ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (y k) ^ 2) +
        ∑ j : I, |(∑ k : Fin d, ((v m j k : ℝ) / sc m) * y k) - ((s m j : ℝ) / sc m)| := by
    have hs := scale_pos m
    unfold approx realStruct L
    rw [List.map_map]
    change (sc m)⁻¹ * (((m + 1 : ℕ) : ℝ) * ((d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (y k) ^ 2) +
      ((Finset.univ : Finset I).toList.map fun j =>
        |(∑ k : Fin d, (v m j k : ℝ) * y k) - (s m j : ℝ)|).sum) = _
    rw [Finset.sum_map_toList, mul_add, Finset.mul_sum]
    have hsm : ((m + 1 : ℕ) : ℝ) = sc m := by simp [sc]
    refine congrArg₂ _ (by rw [hsm, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfac : (∑ k : Fin d, (v m j k : ℝ) * y k) - (s m j : ℝ) =
        sc m * ((∑ k : Fin d, ((v m j k : ℝ) / sc m) * y k) - ((s m j : ℝ) / sc m)) := by
      rw [mul_sub, Finset.mul_sum]
      refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc, mul_div_cancel₀ _ hs.ne']) (mul_div_cancel₀ _ hs.ne').symm
    rw [hfac, abs_mul, abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have happrox_tendsto {y : ℕ → Fin d → ℝ} {y₀ : Fin d → ℝ} {φ : ℕ → ℕ}
      (hφ : Tendsto φ atTop atTop) (hy : Tendsto y atTop (𝓝 y₀)) :
      Tendsto (fun m => approx (φ m) (y m)) atTop (𝓝 (target y₀)) := by
    simp only [happrox_eq]
    refine Tendsto.add
      (((show Continuous (fun z : Fin d → ℝ => (d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2) by fun_prop).tendsto y₀).comp hy)
      (tendsto_finsetSum Finset.univ fun j _ => Tendsto.abs (Tendsto.sub ?_ ((int_floor_div_tendsto (t j)).comp hφ)))
    exact tendsto_finsetSum Finset.univ fun k _ =>
      ((int_floor_div_tendsto (u j k)).comp hφ).mul (((continuous_apply k).tendsto y₀).comp hy)
  have hwords (m : ℕ) : ∃ y : Fin n → Fin d → ℝ,
      (∀ i, y i ∈ K') ∧ (∑ i, y i) = (n : ℝ) • cK ∧
      ∑ i, approx m (y i) ≤ (n : ℝ) * ∫ z, approx m z ∂μK := by
    obtain ⟨y, hy, hs, hl⟩ := struct_tuple (m + 1) (Nat.succ_pos m) (L m)
    refine ⟨y, hy, hs, ?_⟩
    unfold approx
    simp only [← Finset.mul_sum, integral_const_mul]
    rw [mul_left_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hl (inv_pos.mpr (scale_pos m)).le
  choose y hy hs hl using hwords
  obtain ⟨y₀, _, φ, hφ, ht⟩ := (isCompact_pi_infinite (fun _ : Fin n => hK'comp)).isSeqCompact (x := y) hy
  have hy₀_mem (i : Fin n) : y₀ i ∈ K' :=
    hK'comp.isClosed.mem_of_tendsto (((continuous_apply i).tendsto y₀).comp ht)
      (Eventually.of_forall fun m => hy (φ m) i)
  have hy₀_sum : ∑ i, y₀ i = (n : ℝ) • cK :=
    tendsto_nhds_unique (((continuous_finsetSum _ fun i _ => continuous_apply i).tendsto y₀).comp ht)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hs (φ m)).symm))
  have hint : Tendsto (fun m => ∫ z, approx (φ m) z ∂μK) atTop (𝓝 (∫ z, target z ∂μK)) := by
    let B : ℝ := ((d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2) +
      ∑ j : I, ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1))
    have hsupp : ∀ᵐ z ∂μK, z ∈ K' :=
      (ae_restrict_mem hK'comp.measurableSet).filter_mono Measure.smul_absolutelyContinuous.ae_le
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (continuous_const.mul (realStruct_cont _ _)).aestronglyMeasurable) (integrable_const B) ?_ ?_
    · intro m
      filter_upwards [hsupp] with z hz
      rw [happrox_eq, Real.norm_eq_abs]
      have hsq : ∑ k : Fin d, (z k) ^ 2 ≤ (d : ℝ) * (R : ℝ) ^ 2 := by
        have hle : ∑ k : Fin d, (z k) ^ 2 ≤ ∑ _ : Fin d, (R : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq_abs (z k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK'bound z hz k) 2
        simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hle
      have hE : |(d : ℝ) * (R : ℝ) ^ 2 - ∑ k : Fin d, (z k) ^ 2| ≤
          (d : ℝ) * (R : ℝ) ^ 2 + (d : ℝ) * (R : ℝ) ^ 2 := by
        have h2 : 0 ≤ ∑ k : Fin d, (z k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        rw [abs_of_nonneg (sub_nonneg.mpr hsq)]; linarith
      have hT : abs (∑ j : I, |(∑ k : Fin d, ((v (φ m) j k : ℝ) / sc (φ m)) * z k) - ((s (φ m) j : ℝ) / sc (φ m))|) ≤
          ∑ j : I, ((∑ k : Fin d, (|u j k| + 1) * (R : ℝ)) + (|t j| + 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ (int_floor_div_abs_le (t j) (φ m)))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (int_floor_div_abs_le (u j k) (φ m)) (hK'bound z hz k)
          (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add hE hT)
    · exact Eventually.of_forall fun z => happrox_tendsto (y := fun _ => z) hφ.tendsto_atTop tendsto_const_nhds
  have hlim_lhs : Tendsto (fun m => ∑ i, approx (φ m) (y (φ m) i)) atTop (𝓝 (∑ i, target (y₀ i))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      happrox_tendsto hφ.tendsto_atTop (((continuous_apply i).tendsto y₀).comp ht)
  have hfinal : ∑ i, target (y₀ i) ≤ (n : ℝ) * ∫ z, target z ∂μK :=
    le_of_tendsto_of_tendsto hlim_lhs (hint.const_mul (n : ℝ)) (Eventually.of_forall fun m => hl (φ m))
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i => e.symm (y₀ i)
  refine ⟨x, fun i => ?_, ?_, ?_⟩
  · obtain ⟨z, hz, he⟩ := hy₀_mem i
    dsimp only [x]; rw [← he, e.symm_apply_apply]; exact hz
  · dsimp only [x]
    rw [← map_sum, hy₀_sum, hcK, map_smul, e.symm_apply_apply, Nat.cast_smul_eq_nsmul]
  · have htc : Continuous target := by unfold target; fun_prop
    rw [show μK = (uniformOn K).map e from hmap_u.symm,
      integral_map e.continuous.measurable.aemeasurable htc.aestronglyMeasurable] at hfinal
    have := uniformOn_probability hc
    have hL : ∑ i, target (y₀ i) =
        (n : ℝ) * ((d : ℝ) * (R : ℝ) ^ 2) + ∑ i, ((∑ j : I, |(q j).1 (x i) - (q j).2|) - ‖x i‖ ^ 2) := by
      have hi (i : Fin n) : target (y₀ i) =
          (d : ℝ) * (R : ℝ) ^ 2 + ((∑ j : I, |(q j).1 (x i) - (q j).2|) - ‖x i‖ ^ 2) := by
        simpa only [x, e.apply_symm_apply] using htarget_eq (x i)
      simp only [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfc : Continuous fun z : EuclideanSpace ℝ (Fin d) => (∑ j : I, |(q j).1 z - (q j).2|) - ‖z‖ ^ 2 := by fun_prop
    have hI : (∫ z, target (e z) ∂uniformOn K) =
        (d : ℝ) * (R : ℝ) ^ 2 + ∫ z, ((∑ j : I, |(q j).1 z - (q j).2|) - ‖z‖ ^ 2) ∂uniformOn K := by
      simp only [htarget_eq]
      rw [integral_add (integrable_const _) (int_on_body hc hfc), integral_const, probReal_univ, one_smul]
    rw [hL, hI, mul_add] at hfinal
    linarith

end GridProof

theorem main : H1 → H2 → OMA.R_finance_convex_body_complete_mixability_R3.H2 := by
  intro h1 h2 d k K A B hd hd' hk hK _ _ _ _ _ _ _ _ _
  have hgrid := if he : d = 2 then he ▸ h1 2 rfl else h2 d (by omega) hd'
  obtain ⟨π, hπ, hm, hx⟩ := exact_of_grid hd hK hgrid
  have := uniformOn_probability hK
  exact (show ∀ m : ℕ, m = d + 1 →
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin d))) (π' : Measure (Fin m → EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure π' ∧
      ν.restrict (A : Set (EuclideanSpace ℝ (Fin d)))ᶜ ≤ uniformOn K ∧
      (∀ i, π'.map (fun x => x i) = ν) ∧
      ∀ᵐ x ∂π', (∀ i, x i ∈ K) ∧ ∑ i, x i = m • ∫ y, y ∂uniformOn K by
    rintro _ rfl
    exact ⟨uniformOn K, π, this, hπ, Measure.restrict_le_self, hm, hx⟩) (k + 2) hk

end OMA.R_finance_convex_body_complete_mixability_R3_H2_R1
