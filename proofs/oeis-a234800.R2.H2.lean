import OMAReductions.R_oeis_a234800_R2
import Mathlib

/- 改写自 open-math-agents 的 oeis-a234800.R1（gemini）及其 H2 证明，Apache-2.0。
   先在 4+iy 周围取半径 3.039 的圆盘。它在 Re z < 1 的部分完全落在单位区间内。
   再以 0.97+iy 为中心，比较 0.49+iy 与 0.51+iy 的对数上界和函数方程。
   这一步只假设整个临界带内没有零点，不需要 RH。 -/
namespace OMA.Proof_oeis_a234800_R1_H2

open Complex Filter Metric Set Topology
open scoped BigOperators Real Nat

-- ### Part 1: Euler-Maclaurin analytic continuation and polynomial growth

private noncomputable def J (m : ℕ) (s : ℂ) : ℂ :=
  ((((m + 2 : ℝ) : ℂ) ^ (1 - s) - ((m + 1 : ℝ) : ℂ) ^ (1 - s)) / (1 - s)) +
    ((m + 1 : ℝ) : ℂ) * ((((m + 2 : ℝ) : ℂ) ^ (-s) - ((m + 1 : ℝ) : ℂ) ^ (-s)) / s)

private def stripV : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re} \ {1}

private lemma isOpen_stripV : IsOpen stripV :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

private lemma isPreconnected_stripV : IsPreconnected stripV := by
  let V₁ : Set ℂ := {s : ℂ | (1 : ℝ) < s.re}
  let V₂ : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re ∧ 0 < s.im}
  let V₃ : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re ∧ s.im < 0}
  let V₄ : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re ∧ s.re < 1}
  have h1 : IsPreconnected V₁ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    change (1 : ℝ) < (a • x + b • y).re
    simp only [add_re, smul_re, smul_eq_mul]
    have hx' : (1 : ℝ) < x.re := hx
    have hy' : (1 : ℝ) < y.re := hy
    rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h2 : IsPreconnected V₂ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    obtain ⟨hx1, hx2⟩ : (1 / 4 : ℝ) < x.re ∧ 0 < x.im := hx
    obtain ⟨hy1, hy2⟩ : (1 / 4 : ℝ) < y.re ∧ 0 < y.im := hy
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) < (a • x + b • y).re
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
    · change 0 < (a • x + b • y).im
      simp only [add_im, smul_im, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h3 : IsPreconnected V₃ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    obtain ⟨hx1, hx2⟩ : (1 / 4 : ℝ) < x.re ∧ x.im < 0 := hx
    obtain ⟨hy1, hy2⟩ : (1 / 4 : ℝ) < y.re ∧ y.im < 0 := hy
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) < (a • x + b • y).re
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
    · change (a • x + b • y).im < 0
      simp only [add_im, smul_im, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h4 : IsPreconnected V₄ := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    obtain ⟨hx1, hx2⟩ : (1 / 4 : ℝ) < x.re ∧ x.re < 1 := hx
    obtain ⟨hy1, hy2⟩ : (1 / 4 : ℝ) < y.re ∧ y.re < 1 := hy
    refine ⟨?_, ?_⟩
    · change (1 / 4 : ℝ) < (a • x + b • y).re
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
    · change (a • x + b • y).re < 1
      simp only [add_re, smul_re, smul_eq_mul]; rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h12 : IsPreconnected (V₁ ∪ V₂) :=
    h1.union (2 + I) (by simp [V₁]) (by simp [V₂]; norm_num) h2
  have h123 : IsPreconnected ((V₁ ∪ V₂) ∪ V₃) :=
    h12.union (2 - I) (Or.inl (by simp [V₁])) (by simp [V₃]; norm_num) h3
  have h1234 : IsPreconnected (((V₁ ∪ V₂) ∪ V₃) ∪ V₄) :=
    h123.union ((1 / 2 : ℂ) + I)
      (Or.inl (Or.inr (by simp [V₂]; norm_num)))
      (by simp [V₄]; norm_num) h4
  have heq : stripV = (((V₁ ∪ V₂) ∪ V₃) ∪ V₄) := by
    ext s
    simp only [stripV, V₁, V₂, V₃, V₄, Set.mem_sdiff, Set.mem_setOf_eq, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · have him : s.im ≠ 0 := by
          intro h0; apply hne; apply Complex.ext <;> simp [heq1, h0]
        rcases lt_or_gt_of_ne him with hneg | hpos
        · exact Or.inl (Or.inr ⟨hre, hneg⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hpos⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
    · rintro (((hgt | ⟨hre, hpos⟩) | ⟨hre, hneg⟩) | ⟨hre, hlt⟩)
      · exact ⟨by linarith, fun h => by subst h; simp at hgt⟩
      · exact ⟨hre, fun h => by subst h; simp at hpos⟩
      · exact ⟨hre, fun h => by subst h; simp at hneg⟩
      · exact ⟨hre, fun h => by subst h; simp at hlt⟩
  rw [heq]
  exact h1234

private lemma mem_stripV_ne_zero {s : ℂ} (hs : s ∈ stripV) : s ≠ 0 := by
  intro h; subst h; have := hs.1; simp at this; norm_num at this

private lemma mem_stripV_one_sub_ne_zero {s : ℂ} (hs : s ∈ stripV) : 1 - s ≠ 0 := by
  intro h; exact hs.2 (sub_eq_zero.mp h).symm

private lemma differentiableOn_J (m : ℕ) : DifferentiableOn ℂ (J m) stripV := by
  intro s hs
  have hs0 : s ≠ 0 := mem_stripV_ne_zero hs
  have hs1 : 1 - s ≠ 0 := mem_stripV_one_sub_ne_zero hs
  have hm1 : ((m + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (m + 1 : ℝ) ≠ 0 by positivity)
  have hm2 : ((m + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (m + 2 : ℝ) ≠ 0 by positivity)
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => ((m + 2 : ℝ) : ℂ) ^ (1 - w)) s :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hm2)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => ((m + 1 : ℝ) : ℂ) ^ (1 - w)) s :=
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hm1)
  have hd3 : DifferentiableAt ℂ (fun w : ℂ => ((m + 2 : ℝ) : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hm2)
  have hd4 : DifferentiableAt ℂ (fun w : ℂ => ((m + 1 : ℝ) : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hm1)
  have h1 : DifferentiableAt ℂ
      (fun w : ℂ => (((m + 2 : ℝ) : ℂ) ^ (1 - w) - ((m + 1 : ℝ) : ℂ) ^ (1 - w)) / (1 - w)) s :=
    (hd1.sub hd2).div ((differentiableAt_const 1).sub differentiableAt_id) hs1
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ => ((m + 1 : ℝ) : ℂ) * ((((m + 2 : ℝ) : ℂ) ^ (-w) - ((m + 1 : ℝ) : ℂ) ^ (-w)) / w)) s :=
    (differentiableAt_const _).mul ((hd3.sub hd4).div differentiableAt_id hs0)
  exact (h1.add h2).differentiableWithinAt

private lemma J_eq_integral (m : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : 1 - s ≠ 0) :
    J m s = ∫ u in (0 : ℝ)..(1 : ℝ),
      (u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
  let P : ℝ → ℂ := fun u =>
    (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (1 - s) / (1 - s) +
      ((m + 1 : ℝ) : ℂ) * ((((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) / s)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt P ((u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 < (m + 1 : ℝ) + u := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) m)]
    have hslit : (((m + 1 : ℝ) + u : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hpos)
    have hne : (((m + 1 : ℝ) + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hlin : HasDerivAt (fun x : ℝ => (m + 1 : ℝ) + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (m + 1 : ℝ)
    have hpow1 : HasDerivAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (1 - s))
        ((1 - s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ ((1 - s) - 1)) u := by
      have hc : HasDerivAt (fun z : ℂ => z ^ (1 - s))
          ((1 - s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ ((1 - s) - 1)) (((m + 1 : ℝ) + u : ℝ) : ℂ) := by
        simpa using (hasDerivAt_id (((m + 1 : ℝ) + u : ℝ) : ℂ)).cpow_const (c := 1 - s) hslit
      simpa [Function.comp_def] using hc.comp_ofReal.scomp u hlin
    have hpow2 : HasDerivAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-s))
        ((-s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)) u := by
      have hc : HasDerivAt (fun z : ℂ => z ^ (-s))
          ((-s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)) (((m + 1 : ℝ) + u : ℝ) : ℂ) := by
        simpa using (hasDerivAt_id (((m + 1 : ℝ) + u : ℝ) : ℂ)).cpow_const (c := -s) hslit
      simpa [Function.comp_def] using hc.comp_ofReal.scomp u hlin
    have ht1 : HasDerivAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s)) u := by
      have heq : ((1 - s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ ((1 - s) - 1)) / (1 - s) =
          (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) := by
        rw [show (1 - s) - 1 = -s by ring]; field_simp [hs1]
      rw [← heq]
      exact hpow1.div_const (1 - s)
    have ht2 : HasDerivAt
        (fun x : ℝ => ((m + 1 : ℝ) : ℂ) * ((((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-s) / s))
        (-((m + 1 : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))) u := by
      have heq : ((m + 1 : ℝ) : ℂ) * (((-s) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)) / s) =
          -((m + 1 : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
        rw [show -s - 1 = -(s + 1) by ring]; field_simp [hs0]
      rw [← heq]
      exact (hpow2.div_const s).const_mul ((m + 1 : ℝ) : ℂ)
    have hsplit : (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) +
        (-((m + 1 : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))) =
        (u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
      have h1 : (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-s) =
          (((m + 1 : ℝ) + u : ℝ) : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)) := by
        conv_lhs => rw [show -s = 1 + (-(s + 1)) by ring]
        rw [Complex.cpow_add _ _ hne, Complex.cpow_one]
      rw [h1]
      push_cast
      ring
    rw [← hsplit]
    exact ht1.add ht2
  have hcont : ContinuousOn
      (fun u : ℝ => (u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1)))
      (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 < (m + 1 : ℝ) + u := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) m)]
    have hslit : (((m + 1 : ℝ) + u : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hpos)
    have h1 : ContinuousAt (fun x : ℝ => (x : ℂ)) u := Complex.continuous_ofReal.continuousAt
    have hlin : HasDerivAt (fun x : ℝ => (m + 1 : ℝ) + x) 1 u := by
      simpa using (hasDerivAt_id u).const_add (m + 1 : ℝ)
    have h3 : ContinuousAt (fun x : ℝ => (((m + 1 : ℝ) + x : ℝ) : ℂ) ^ (-(s + 1))) u :=
      (((hasDerivAt_id (((m + 1 : ℝ) + u : ℝ) : ℂ)).cpow_const (c := -(s + 1)) hslit).comp_ofReal.scomp u hlin).continuousAt
    exact (h1.mul h3).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  dsimp only [P, J]
  have hadd1 : (m + 1 : ℝ) + 1 = (m + 2 : ℝ) := by ring
  have hadd0 : (m + 1 : ℝ) + 0 = (m + 1 : ℝ) := by ring
  rw [hadd1, hadd0]
  ring

private lemma norm_J_le (m : ℕ) {s : ℂ} (hs : s ∈ stripV) :
    ‖J m s‖ ≤ ((m + 1 : ℝ) ^ (-(s.re + 1))) := by
  rw [J_eq_integral m (mem_stripV_ne_zero hs) (mem_stripV_one_sub_ne_zero hs)]
  have hle : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖(u : ℂ) * (((m + 1 : ℝ) + u : ℝ) : ℂ) ^ (-(s + 1))‖ ≤ (m + 1 : ℝ) ^ (-(s.re + 1)) := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 < (m + 1 : ℝ) + u := by linarith [hu.1, (Nat.cast_nonneg (α := ℝ) m)]
    have hmpos : 0 < (m + 1 : ℝ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hs_re : (1 / 4 : ℝ) < s.re := hs.1
    have hneg : -(s.re + 1) ≤ 0 := by linarith
    have hrpow : ((m + 1 : ℝ) + u) ^ (-(s.re + 1)) ≤ (m + 1 : ℝ) ^ (-(s.re + 1)) :=
      Real.rpow_le_rpow_of_nonpos hmpos (by linarith [hu.1]) hneg
    calc u * ((m + 1 : ℝ) + u) ^ (-(s.re + 1))
        ≤ 1 * ((m + 1 : ℝ) + u) ^ (-(s.re + 1)) :=
          mul_le_mul_of_nonneg_right hu.2 (Real.rpow_nonneg hpos.le _)
      _ = ((m + 1 : ℝ) + u) ^ (-(s.re + 1)) := one_mul _
      _ ≤ (m + 1 : ℝ) ^ (-(s.re + 1)) := hrpow
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa using h

private lemma norm_J_le_uniform (m : ℕ) {s : ℂ} (hs : s ∈ stripV) :
    ‖J m s‖ ≤ ((m + 1 : ℝ) ^ (-(5 / 4 : ℝ))) := by
  refine (norm_J_le m hs).trans ?_
  have hge : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs_re : (1 / 4 : ℝ) < s.re := hs.1
  exact Real.rpow_le_rpow_of_exponent_le hge (by linarith)

private lemma summable_rpow_neg_gt_one {p : ℝ} (hp : 1 < p) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have h2 := h1.comp_injective (Nat.succ_injective)
  refine h2.congr fun m => ?_
  simp only [Function.comp_def, Nat.cast_succ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]

private lemma differentiableOn_tsum_J :
    DifferentiableOn ℂ (fun s => ∑' m : ℕ, J m s) stripV :=
  differentiableOn_tsum_of_summable_norm (summable_rpow_neg_gt_one (by norm_num : (1 : ℝ) < 5 / 4))
    differentiableOn_J isOpen_stripV (fun m s hs => norm_J_le_uniform m hs)

private lemma partial_sum_J {s : ℂ} (hs0 : s ≠ 0) (hs1 : 1 - s ≠ 0) (N : ℕ) :
    s / (s - 1) - s * ∑ m ∈ Finset.range N, J m s =
      ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s +
        s / (s - 1) * ((N + 1 : ℝ) : ℂ) ^ (1 - s) -
        (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, Finset.sum_range_succ]
    have hne : s - 1 ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
    have hstep : -s * J N s =
        s / (s - 1) * (((N + 2 : ℝ) : ℂ) ^ (1 - s) - ((N + 1 : ℝ) : ℂ) ^ (1 - s)) +
          ((N + 1 : ℝ) : ℂ) * (((N + 1 : ℝ) : ℂ) ^ (-s) - ((N + 2 : ℝ) : ℂ) ^ (-s)) := by
      dsimp only [J]
      have hdiv : -s / (1 - s) = s / (s - 1) := by field_simp [hs1, hne]; ring
      field_simp [hs0, hs1, hne]
      ring
    have hinv : (1 : ℂ) / ((N + 1 : ℝ) : ℂ) ^ s = ((N + 1 : ℝ) : ℂ) ^ (-s) := by
      rw [Complex.cpow_neg, one_div]
    have hN1 : ((N + 1 : ℕ) : ℝ) + 1 = (N + 2 : ℝ) := by push_cast; ring
    have hN0 : ((N + 1 : ℕ) : ℂ) = ((N + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, hN1, hN0]
    have hNcast : ((N + 1 : ℝ) : ℂ) = (N : ℂ) + 1 := by push_cast; rfl
    rw [hNcast] at hstep ⊢
    linear_combination hstep

private lemma riemannZeta_eq_eulerMaclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * ∑' m : ℕ, J m s := by
  have hsV : s ∈ stripV := ⟨show (1 / 4 : ℝ) < s.re by linarith, fun h => by subst h; simp at hs⟩
  have hs0 : s ≠ 0 := mem_stripV_ne_zero hsV
  have hs1 : 1 - s ≠ 0 := mem_stripV_one_sub_ne_zero hsV
  have hsumJ : Summable (fun m : ℕ => J m s) :=
    Summable.of_norm_bounded (summable_rpow_neg_gt_one (by norm_num : (1 : ℝ) < 5 / 4))
      (fun m => norm_J_le_uniform m hsV)
  have hsumZ : Summable (fun m : ℕ => (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s) := by
    have h1 := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
    refine h1.congr fun m => ?_
    simp
  have hLHS : Tendsto (fun N : ℕ => s / (s - 1) - s * ∑ m ∈ Finset.range N, J m s)
      atTop (𝓝 (s / (s - 1) - s * ∑' m : ℕ, J m s)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hsumJ.hasSum.tendsto_sum_nat)
  have hZ : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have htsum_eq : (∑' m : ℕ, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s) =
        ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + 1) ^ s := by
      congr 1; ext m; push_cast; rfl
    rw [← htsum_eq]
    exact hsumZ.hasSum.tendsto_sum_nat
  have hpow0 : Tendsto (fun N : ℕ => ((N + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : (1 - s).re = 1 - s.re := by simp
    have hneg : 1 - s.re < 0 := by linarith
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine (h1.comp h2).congr fun N => ?_
      simp only [Function.comp_def]
      congr 1; ring
    refine hr.congr fun N => ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
  have htail : Tendsto (fun N : ℕ => (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine (h1.comp h2).congr fun N => ?_
      simp only [Function.comp_def]
      congr 1; ring
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hr
    rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    have hle : (N : ℝ) ≤ (N + 1 : ℝ) := by linarith
    calc (N : ℝ) * (N + 1 : ℝ) ^ (-s.re)
        ≤ (N + 1 : ℝ) * (N + 1 : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
      _ = (N + 1 : ℝ) ^ (1 + (-s.re)) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
      _ = (N + 1 : ℝ) ^ (1 - s.re) := by rw [sub_eq_add_neg]
  have hRHS : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s +
        s / (s - 1) * ((N + 1 : ℝ) : ℂ) ^ (1 - s) -
        (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    simpa using (hZ.add (tendsto_const_nhds.mul hpow0)).sub htail
  have hEq : (fun N : ℕ => s / (s - 1) - s * ∑ m ∈ Finset.range N, J m s) =
      (fun N : ℕ => ∑ m ∈ Finset.range N, (1 : ℂ) / ((m + 1 : ℝ) : ℂ) ^ s +
        s / (s - 1) * ((N + 1 : ℝ) : ℂ) ^ (1 - s) -
        (N : ℂ) * ((N + 1 : ℝ) : ℂ) ^ (-s)) :=
    funext (partial_sum_J hs0 hs1)
  rw [hEq] at hLHS
  exact tendsto_nhds_unique hRHS hLHS

private lemma riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : s ∈ stripV) :
    riemannZeta s = s / (s - 1) - s * ∑' m : ℕ, J m s := by
  let G : ℂ → ℂ := fun w => w / (w - 1) - w * ∑' m : ℕ, J m w
  have hG_diff : DifferentiableOn ℂ G stripV := by
    have hdiv : DifferentiableOn ℂ (fun w : ℂ => w / (w - 1)) stripV :=
      differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const (1 : ℂ)))
        (fun w hw => sub_ne_zero.mpr hw.2)
    exact hdiv.sub (differentiableOn_id.mul differentiableOn_tsum_J)
  have hG_ana : AnalyticOnNhd ℂ G stripV := hG_diff.analyticOnNhd isOpen_stripV
  have hZ_ana : AnalyticOnNhd ℂ riemannZeta stripV :=
    analyticOn_riemannZeta.mono (fun w hw => hw.2)
  have h2mem : (2 : ℂ) ∈ stripV := ⟨by norm_num, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] G := by
    have hopen : IsOpen {w : ℂ | (1 : ℝ) < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact riemannZeta_eq_eulerMaclaurin_of_one_lt_re hw
  exact hZ_ana.eqOn_of_preconnected_of_eventuallyEq hG_ana isPreconnected_stripV h2mem hev hs

private lemma norm_riemannZeta_le_two_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hmaj : HasSum (fun n : ℕ =>
      if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) 2 := by
    have htele : HasSum (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) = 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      · intro k
        have : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by gcongr; norm_num
        linarith
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num]
    exact htele
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤
      if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn1 : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hn1, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hpow : ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) hs
      have hdiff : 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
          1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; push_cast; ring
      rw [hdiff]
      have hmul : ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [show ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]]
        gcongr; norm_num
      exact one_div_le_one_div_of_le (by positivity) (hmul.trans hpow)
  have hns : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) :=
    hmaj.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (if n = 0 then (1 : ℝ) else 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) :=
        Summable.tsum_le_tsum hle hns hmaj.summable
    _ = 2 := hmaj.tsum_eq

private lemma poly_growth_zeta :
    ∃ C > 0, ∃ A : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A := by
  let S0 : ℝ := ∑' m : ℕ, ((m + 1 : ℝ) ^ (-(3 / 2 : ℝ)))
  have hS0_sum : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_rpow_neg_gt_one (by norm_num : (1 : ℝ) < 3 / 2)
  have hS0_nonneg : 0 ≤ S0 := tsum_nonneg fun m => Real.rpow_nonneg (by positivity) _
  refine ⟨2 + 2 * S0, by linarith, 1, fun s hre him => ?_⟩
  rw [Real.rpow_one]
  by_cases hre2 : 2 ≤ s.re
  · have h2 := norm_riemannZeta_le_two_of_two_le_re hre2
    nlinarith
  · push Not at hre2
    have hsV : s ∈ stripV :=
      ⟨show (1 / 4 : ℝ) < s.re by linarith, fun h => by subst h; simp at him; norm_num at him⟩
    rw [riemannZeta_eq_eulerMaclaurin hsV]
    have hs1_norm : 2 ≤ ‖s - 1‖ := by
      have h1 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at h1
      exact him.trans h1
    have hs1_ne : s - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hs1_norm; linarith
    have hfrac : ‖s / (s - 1)‖ ≤ 3 / 2 := by
      have heq : s / (s - 1) = 1 + 1 / (s - 1) := by field_simp [hs1_ne]; ring
      rw [heq]
      calc ‖(1 : ℂ) + 1 / (s - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
        _ = 1 + 1 / ‖s - 1‖ := by simp
        _ ≤ 1 + 1 / 2 := by gcongr
        _ = 3 / 2 := by norm_num
    have hs_norm : ‖s‖ ≤ 2 * |s.im| := by
      have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have h2 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have htsum_norm : ‖∑' m : ℕ, J m s‖ ≤ S0 := by
      have hle : ∀ m : ℕ, ‖J m s‖ ≤ (m + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := fun m =>
        (norm_J_le m hsV).trans (Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
      have hns : Summable (fun m : ℕ => ‖J m s‖) :=
        hS0_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      exact (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hle hns hS0_sum)
    calc ‖s / (s - 1) - s * ∑' m : ℕ, J m s‖
        ≤ ‖s / (s - 1)‖ + ‖s * ∑' m : ℕ, J m s‖ := norm_sub_le _ _
      _ = ‖s / (s - 1)‖ + ‖s‖ * ‖∑' m : ℕ, J m s‖ := by rw [norm_mul]
      _ ≤ 3 / 2 + (2 * |s.im|) * S0 := by gcongr
      _ ≤ (2 + 2 * S0) * |s.im| := by nlinarith

-- ### Part 2: Two-sided functional-equation symmetry via GammaSeq and reflection

private lemma norm_cos_pi_div_two_bounds {s : ℂ} (ht : 2 ≤ s.im) :
    (1 / 4 : ℝ) * Real.exp (Real.pi * s.im / 2) ≤ ‖Complex.cos (Real.pi * s / 2)‖ ∧
      ‖Complex.cos (Real.pi * s / 2)‖ ≤ Real.exp (Real.pi * s.im / 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdef : Complex.cos (Real.pi * s / 2) =
      (Complex.exp (Real.pi * s / 2 * I) + Complex.exp (-(Real.pi * s / 2 * I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hre1 : (Real.pi * s / 2 * I).re = -(Real.pi * s.im / 2) := by
    simp [mul_re, div_ofNat_re]
  have hre2 : (-(Real.pi * s / 2 * I)).re = Real.pi * s.im / 2 := by
    rw [neg_re, hre1]; ring
  have hn1 : ‖Complex.exp (Real.pi * s / 2 * I)‖ = Real.exp (-(Real.pi * s.im / 2)) := by
    rw [Complex.norm_exp, hre1]
  have hn2 : ‖Complex.exp (-(Real.pi * s / 2 * I))‖ = Real.exp (Real.pi * s.im / 2) := by
    rw [Complex.norm_exp, hre2]
  have hratio : Real.exp (-(Real.pi * s.im / 2)) ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * s.im / 2) := by
    have hgt : (2 : ℝ) ≤ Real.exp (Real.pi * s.im) := by
      have h1 : Real.pi * s.im + 1 ≤ Real.exp (Real.pi * s.im) :=
        Real.add_one_le_exp _
      nlinarith
    have hmul : Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im) =
        Real.exp (Real.pi * s.im / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-(Real.pi * s.im / 2))]
  rw [hdef, norm_div, Complex.norm_ofNat]
  constructor
  · have htri : ‖Complex.exp (-(Real.pi * s / 2 * I))‖ - ‖Complex.exp (Real.pi * s / 2 * I)‖ ≤
        ‖Complex.exp (Real.pi * s / 2 * I) + Complex.exp (-(Real.pi * s / 2 * I))‖ := by
      have := norm_sub_norm_le (Complex.exp (-(Real.pi * s / 2 * I)))
        (-Complex.exp (Real.pi * s / 2 * I))
      simpa [add_comm, sub_neg_eq_add] using this
    rw [hn1, hn2] at htri
    linarith
  · have htri := norm_add_le (Complex.exp (Real.pi * s / 2 * I))
      (Complex.exp (-(Real.pi * s / 2 * I)))
    rw [hn1, hn2] at htri
    linarith [Real.exp_pos (Real.pi * s.im / 2)]

private lemma norm_Gamma_half_bounds {t : ℝ} (ht : 2 ≤ t) :
    Real.sqrt Real.pi * Real.exp (-(Real.pi * t / 2)) ≤ ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ∧
      ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ≤
        Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * t / 2)) := by
  let w : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1w : 1 - w = starRingEnd ℂ w := by
    apply Complex.ext
    · simp [w]; norm_num
    · simp [w]
  have href := Complex.Gamma_mul_Gamma_one_sub w
  rw [h1w, Complex.Gamma_conj] at href
  have hsq : ‖Complex.Gamma w‖ ^ 2 = Real.pi / ‖Complex.sin (Real.pi * w)‖ := by
    have hnorm := congrArg norm href
    simp only [norm_mul, Complex.norm_conj, norm_div, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, ← sq] at hnorm
    exact hnorm
  have hsin : Complex.sin (Real.pi * w) = Complex.cos ((Real.pi * t : ℝ) * I) := by
    have harg : (Real.pi : ℂ) * w = ((Real.pi * t : ℝ) : ℂ) * I + Real.pi / 2 := by
      dsimp [w]; push_cast; ring
    rw [harg, Complex.sin_add_pi_div_two]
  have hsin_norm_lo : (1 / 2 : ℝ) * Real.exp (Real.pi * t) ≤ ‖Complex.sin (Real.pi * w)‖ := by
    rw [hsin, Complex.cos]
    have h1 : ((Real.pi * t : ℝ) : ℂ) * I * I = -((Real.pi * t : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    have h2 : -(((Real.pi * t : ℝ) : ℂ) * I) * I = ((Real.pi * t : ℝ) : ℂ) := by
      rw [neg_mul, h1, neg_neg]
    rw [h1, h2]
    have hpos_sum : (((Real.exp (-(Real.pi * t)) + Real.exp (Real.pi * t)) / 2 : ℝ) : ℂ) =
        (Complex.exp (-((Real.pi * t : ℝ) : ℂ)) + Complex.exp ((Real.pi * t : ℝ) : ℂ)) / 2 := by
      push_cast; rfl
    rw [← hpos_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.exp_pos (-(Real.pi * t))]
  have hsin_norm_hi : ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * t) := by
    rw [hsin, Complex.cos]
    have h1 : ((Real.pi * t : ℝ) : ℂ) * I * I = -((Real.pi * t : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I]; ring
    have h2 : -(((Real.pi * t : ℝ) : ℂ) * I) * I = ((Real.pi * t : ℝ) : ℂ) := by
      rw [neg_mul, h1, neg_neg]
    rw [h1, h2]
    have hpos_sum : (((Real.exp (-(Real.pi * t)) + Real.exp (Real.pi * t)) / 2 : ℝ) : ℂ) =
        (Complex.exp (-((Real.pi * t : ℝ) : ℂ)) + Complex.exp ((Real.pi * t : ℝ) : ℂ)) / 2 := by
      push_cast; rfl
    rw [← hpos_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : Real.exp (-(Real.pi * t)) ≤ Real.exp (Real.pi * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hsin_pos : 0 < ‖Complex.sin (Real.pi * w)‖ := lt_of_lt_of_le (by positivity) hsin_norm_lo
  have hsq_lo : Real.pi * Real.exp (-(Real.pi * t)) ≤ ‖Complex.Gamma w‖ ^ 2 := by
    rw [hsq, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le hsin_pos hsin_norm_hi
  have hsq_hi : ‖Complex.Gamma w‖ ^ 2 ≤ 2 * Real.pi * Real.exp (-(Real.pi * t)) := by
    rw [hsq]
    have h1 : Real.pi / ‖Complex.sin (Real.pi * w)‖ ≤ Real.pi / ((1 / 2 : ℝ) * Real.exp (Real.pi * t)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin_norm_lo
    refine h1.trans_eq ?_
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos (Real.pi * t)).ne']
  have hexp_sq : Real.exp (-(Real.pi * t)) = (Real.exp (-(Real.pi * t / 2))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  constructor
  · have h := Real.sqrt_le_sqrt hsq_lo
    rw [Real.sqrt_sq (norm_nonneg _), hexp_sq, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (Real.exp_pos _).le] at h
    exact h
  · have h := Real.sqrt_le_sqrt hsq_hi
    rw [Real.sqrt_sq (norm_nonneg _), hexp_sq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Real.exp_pos _).le] at h
    exact h

private lemma norm_GammaSeq_sq {z : ℂ} {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq z n‖ ^ 2 =
      (n : ℝ) ^ (2 * z.re) * (n ! : ℝ) ^ 2 /
        ∏ k ∈ Finset.range (n + 1), ((z.re + k) ^ 2 + z.im ^ 2) := by
  rw [Complex.GammaSeq, norm_div, norm_mul, div_pow, mul_pow]
  have h1 : ‖(n : ℂ) ^ z‖ ^ 2 = (n : ℝ) ^ (2 * z.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have h2 : ‖(n ! : ℂ)‖ ^ 2 = (n ! : ℝ) ^ 2 := by
    rw [Complex.norm_natCast]
  have h3 : ‖∏ j ∈ Finset.range (n + 1), (z + j)‖ ^ 2 =
      ∏ k ∈ Finset.range (n + 1), ((z.re + k) ^ 2 + z.im ^ 2) := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [h1, h2, h3]

private noncomputable def logSq (t x : ℝ) : ℝ := Real.log (x ^ 2 + t ^ 2)
private noncomputable def derivLogSq (t x : ℝ) : ℝ := 2 * x / (x ^ 2 + t ^ 2)

private lemma hasDerivAt_logSq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (logSq t) (derivLogSq t x) x := by
  have hpos : x ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (t ^ 2))
  change HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + t ^ 2)) (2 * x / (x ^ 2 + t ^ 2)) x
  exact hd.log hpos

private lemma derivLogSq_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ derivLogSq t x := by
  dsimp [derivLogSq]; positivity

private lemma derivLogSq_le_inv {t x : ℝ} (ht : 0 < t) (_hx : 0 ≤ x) :
    derivLogSq t x ≤ 1 / t := by
  dsimp [derivLogSq]
  rw [div_le_div_iff₀ (by positivity) ht]
  nlinarith [sq_nonneg (x - t)]

private lemma derivLogSq_mono {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    derivLogSq t a ≤ derivLogSq t b := by
  dsimp [derivLogSq]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : a * b ≤ t ^ 2 := by nlinarith
  nlinarith

private lemma derivLogSq_anti {t a b : ℝ} (ht : 0 < t) (ha : t ≤ a) (hab : a ≤ b) :
    derivLogSq t b ≤ derivLogSq t a := by
  dsimp [derivLogSq]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : t ^ 2 ≤ a * b := by nlinarith
  nlinarith

private lemma abs_sum_logSq_diff_le {σ t : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) (ht : 2 ≤ t) (N : ℕ) :
    |(∑ k ∈ Finset.range N, (logSq t (k + σ) - logSq t (k + 1 / 2))) -
      (σ - 1 / 2) * (logSq t N - logSq t 0)| ≤ (σ - 1 / 2) * (3 / t) := by
  have ht0 : 0 < t := by linarith
  have htele : logSq t N - logSq t 0 = ∑ k ∈ Finset.range N, (logSq t (k + 1) - logSq t k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast; ring
  rw [htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let m : ℕ := Nat.floor t
  let B : ℕ → ℝ := fun k =>
    if k < m then derivLogSq t (k + 1) - derivLogSq t k
    else if k = m then 1 / t
    else derivLogSq t k - derivLogSq t (k + 1)
  have hterm : ∀ k : ℕ,
      |(logSq t (k + σ) - logSq t (k + 1 / 2)) - (σ - 1 / 2) * (logSq t (k + 1) - logSq t k)| ≤
        (σ - 1 / 2) * B k := by
    intro k
    rcases eq_or_lt_of_le hσ1 with rfl | hσlt
    · simp
    · obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope (logSq t) (derivLogSq t)
        (by linarith : (k : ℝ) + 1 / 2 < (k : ℝ) + σ)
        (fun x _ => (hasDerivAt_logSq ht0 x).continuousAt.continuousWithinAt)
        (fun x _ => hasDerivAt_logSq ht0 x)
      obtain ⟨v, hv, hdv⟩ := exists_hasDerivAt_eq_slope (logSq t) (derivLogSq t)
        (by linarith : (k : ℝ) < (k : ℝ) + 1)
        (fun x _ => (hasDerivAt_logSq ht0 x).continuousAt.continuousWithinAt)
        (fun x _ => hasDerivAt_logSq ht0 x)
      have h1 : logSq t (k + σ) - logSq t (k + 1 / 2) = (σ - 1 / 2) * derivLogSq t u := by
        have hsub : ((k : ℝ) + σ) - ((k : ℝ) + 1 / 2) = σ - 1 / 2 := by ring
        rw [hsub] at hdu
        have hne : σ - 1 / 2 ≠ 0 := by linarith
        have hdu' := (eq_div_iff hne).mp hdu
        linarith
      have h2 : logSq t (k + 1) - logSq t k = derivLogSq t v := by
        have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
        rw [hsub, div_one] at hdv
        exact hdv.symm
      rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < σ - 1 / 2)]
      gcongr
      have hu_lo : (k : ℝ) ≤ u := by linarith [hu.1]
      have hu_hi : u ≤ (k : ℝ) + 1 := by linarith [hu.2]
      have hv_lo : (k : ℝ) ≤ v := hv.1.le
      have hv_hi : v ≤ (k : ℝ) + 1 := hv.2.le
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp only [B]
      by_cases hkm : k < m
      · rw [if_pos hkm]
        have hk1t : (k : ℝ) + 1 ≤ t := by
          have : (k + 1 : ℕ) ≤ m := hkm
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le ht0.le) |> fun h => by
            simpa [Nat.cast_add] using h
        have hulo : derivLogSq t k ≤ derivLogSq t u :=
          derivLogSq_mono ht0 hk0 hu_lo (hu_hi.trans hk1t)
        have huhi : derivLogSq t u ≤ derivLogSq t (k + 1) :=
          derivLogSq_mono ht0 (by linarith) hu_hi hk1t
        have hvlo : derivLogSq t k ≤ derivLogSq t v :=
          derivLogSq_mono ht0 hk0 hv_lo (hv_hi.trans hk1t)
        have hvhi : derivLogSq t v ≤ derivLogSq t (k + 1) :=
          derivLogSq_mono ht0 (by linarith) hv_hi hk1t
        rw [abs_le]; constructor <;> linarith
      · rw [if_neg hkm]
        by_cases hkeq : k = m
        · rw [if_pos hkeq]
          have h1u := derivLogSq_nonneg ht0 (show (0 : ℝ) ≤ u by linarith)
          have h2u := derivLogSq_le_inv ht0 (show (0 : ℝ) ≤ u by linarith)
          have h1v := derivLogSq_nonneg ht0 (show (0 : ℝ) ≤ v by linarith)
          have h2v := derivLogSq_le_inv ht0 (show (0 : ℝ) ≤ v by linarith)
          rw [abs_le]; constructor <;> linarith
        · rw [if_neg hkeq]
          have htk : t ≤ (k : ℝ) := by
            have hlt : m < k := by omega
            have h1 : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
            have h2 : (m + 1 : ℕ) ≤ k := hlt
            have h3 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
            linarith
          have hulo : derivLogSq t (k + 1) ≤ derivLogSq t u :=
            derivLogSq_anti ht0 (htk.trans hu_lo) hu_hi
          have huhi : derivLogSq t u ≤ derivLogSq t k :=
            derivLogSq_anti ht0 htk hu_lo
          have hvlo : derivLogSq t (k + 1) ≤ derivLogSq t v :=
            derivLogSq_anti ht0 (htk.trans hv_lo) hv_hi
          have hvhi : derivLogSq t v ≤ derivLogSq t k :=
            derivLogSq_anti ht0 htk hv_lo
          rw [abs_le]; constructor <;> linarith
  have hsumB : ∑ k ∈ Finset.range N, B k ≤ 3 / t := by
    have hformula : ∀ n : ℕ, ∑ k ∈ Finset.range n, B k =
        if n ≤ m then derivLogSq t n
        else derivLogSq t m + 1 / t + (derivLogSq t (m + 1) - derivLogSq t n) := by
      intro n
      induction n with
      | zero =>
        simp [derivLogSq]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hnm : n < m
        · have hle1 : n ≤ m := hnm.le
          have hle2 : n + 1 ≤ m := hnm
          rw [if_pos hle1, if_pos hle2]
          dsimp only [B]; rw [if_pos hnm]; push_cast; ring
        · by_cases hneq : n = m
          · rw [hneq]
            have hle1 : m ≤ m := le_rfl
            have hle2 : ¬ (m + 1 ≤ m) := by omega
            rw [if_pos hle1, if_neg hle2]
            dsimp only [B]; rw [if_neg (lt_irrefl m), if_pos rfl]; push_cast; ring
          · have hle1 : ¬ (n ≤ m) := by omega
            have hle2 : ¬ (n + 1 ≤ m) := by omega
            rw [if_neg hle1, if_neg hle2]
            dsimp only [B]; rw [if_neg hnm, if_neg hneq]; push_cast; ring
    have h3t : 3 / t = 1 / t + 1 / t + 1 / t := by ring
    rw [hformula N, h3t]
    split_ifs
    · have h1 := derivLogSq_le_inv ht0 (Nat.cast_nonneg N)
      have h2 : (0 : ℝ) < 1 / t := by positivity
      linarith
    · have h1 := derivLogSq_le_inv ht0 (Nat.cast_nonneg m)
      have h2 := derivLogSq_le_inv ht0 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      have h3 := derivLogSq_nonneg ht0 (Nat.cast_nonneg N)
      linarith
  calc |∑ k ∈ Finset.range N,
          ((logSq t (k + σ) - logSq t (k + 1 / 2)) - (σ - 1 / 2) * (logSq t (k + 1) - logSq t k))|
      ≤ ∑ k ∈ Finset.range N,
          |(logSq t (k + σ) - logSq t (k + 1 / 2)) - (σ - 1 / 2) * (logSq t (k + 1) - logSq t k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (σ - 1 / 2) * B k := Finset.sum_le_sum fun k _ => hterm k
    _ = (σ - 1 / 2) * ∑ k ∈ Finset.range N, B k := (Finset.mul_sum _ _ _).symm
    _ ≤ (σ - 1 / 2) * (3 / t) :=
        mul_le_mul_of_nonneg_left hsumB (by linarith)

private lemma norm_Gamma_ratio_bounds {σ t : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 1) (ht : 2 ≤ t) :
    Real.exp (-3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ ≤
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        Real.exp (3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma (1 / 2 + (t : ℂ) * I)‖ := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let w : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have ht0 : 0 < t := by linarith
  have hw_pos : 0 < ‖Complex.Gamma w‖ := by
    have hlo := (norm_Gamma_half_bounds ht).1
    exact lt_of_lt_of_le (by positivity) hlo
  have hlim_s : Tendsto (fun n : ℕ => ‖Complex.GammaSeq s n‖ ^ 2) atTop (𝓝 (‖Complex.Gamma s‖ ^ 2)) :=
    ((Complex.GammaSeq_tendsto_Gamma s).norm).pow 2
  have hlim_w : Tendsto (fun n : ℕ => ‖Complex.GammaSeq w n‖ ^ 2) atTop (𝓝 (‖Complex.Gamma w‖ ^ 2)) :=
    ((Complex.GammaSeq_tendsto_Gamma w).norm).pow 2
  have hlim_rat : Tendsto (fun n : ℕ => ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2)
      atTop (𝓝 (‖Complex.Gamma s‖ ^ 2 / ‖Complex.Gamma w‖ ^ 2)) :=
    hlim_s.div hlim_w (pow_ne_zero 2 hw_pos.ne')
  have hterm_bounds : ∀ n : ℕ, 0 < n →
      Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2) ≤
        ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 ∧
      ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 ≤
        Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2) := by
    intro n hn
    have hfac_ne : (n ! : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hprod_s_pos : 0 < ∏ k ∈ Finset.range (n + 1), ((σ + k) ^ 2 + t ^ 2) :=
      Finset.prod_pos fun k _ => by positivity
    have hprod_w_pos : 0 < ∏ k ∈ Finset.range (n + 1), ((1 / 2 + k) ^ 2 + t ^ 2) :=
      Finset.prod_pos fun k _ => by positivity
    have hrat_eq : ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 =
        (n : ℝ) ^ (2 * (σ - 1 / 2)) *
          (∏ k ∈ Finset.range (n + 1), ((1 / 2 + k) ^ 2 + t ^ 2)) /
          (∏ k ∈ Finset.range (n + 1), ((σ + k) ^ 2 + t ^ 2)) := by
      rw [norm_GammaSeq_sq hn, norm_GammaSeq_sq hn]
      have hsre : s.re = σ := by simp [s]
      have hsim : s.im = t := by simp [s]
      have hwre : w.re = 1 / 2 := by simp [w]
      have hwim : w.im = t := by simp [w]
      rw [hsre, hsim, hwre, hwim]
      have hpow : (n : ℝ) ^ (2 * σ) / (n : ℝ) ^ (2 * (1 / 2 : ℝ)) = (n : ℝ) ^ (2 * (σ - 1 / 2)) := by
        rw [← Real.rpow_sub (by positivity)]; congr 1; ring
      rw [div_div_div_comm, mul_div_mul_right _ _ hfac_ne, hpow, div_div_eq_mul_div]
    have hrat_pos : 0 < ‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2 := by
      rw [hrat_eq]; positivity
    have hlog_eq : Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2) =
        2 * (σ - 1 / 2) * Real.log n -
          ∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2)) := by
      rw [hrat_eq, Real.log_div (by positivity) hprod_s_pos.ne',
        Real.log_mul (by positivity) hprod_w_pos.ne',
        Real.log_rpow (by positivity),
        Real.log_prod (fun k _ => by positivity),
        Real.log_prod (fun k _ => by positivity),
        add_sub_assoc, ← Finset.sum_sub_distrib]
      have hneg : ∑ k ∈ Finset.range (n + 1),
            (Real.log ((1 / 2 + (k : ℝ)) ^ 2 + t ^ 2) - Real.log ((σ + (k : ℝ)) ^ 2 + t ^ 2)) =
          -∑ k ∈ Finset.range (n + 1), (logSq t ((k : ℝ) + σ) - logSq t ((k : ℝ) + 1 / 2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [logSq, add_comm (k : ℝ)]
        ring
      rw [hneg, ← sub_eq_add_neg]
    have herr := abs_sum_logSq_diff_le hσ1 hσ2 ht (n + 1)
    have herr34 : (σ - 1 / 2) * (3 / t) ≤ 3 / 4 := by
      have h1 : 3 / t ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
      nlinarith
    have habs : |(∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2))) -
        (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0)| ≤ 3 / 4 :=
      herr.trans herr34
    have hlog_target : Real.log (t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2)) =
        2 * (σ - 1 / 2) * Real.log n - (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdenpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2 := by positivity
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_rpow ht0, Real.log_rpow (by positivity),
        Real.log_div (by positivity) hdenpos.ne', Real.log_pow]
      have hl0 : logSq t 0 = 2 * Real.log t := by
        dsimp [logSq]; rw [zero_pow (by norm_num), zero_add, Real.log_pow]; push_cast; ring
      rw [hl0]
      dsimp [logSq]
      push_cast
      ring
    have hdiff_abs : |Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2) -
        Real.log (t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))| ≤ 3 / 4 := by
      rw [hlog_eq, hlog_target]
      have hrew : 2 * (σ - 1 / 2) * Real.log n -
            ∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2)) -
          (2 * (σ - 1 / 2) * Real.log n -
            (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0)) =
          -((∑ k ∈ Finset.range (n + 1), (logSq t (k + σ) - logSq t (k + 1 / 2))) -
            (σ - 1 / 2) * (logSq t (n + 1 : ℕ) - logSq t 0)) := by ring
      rw [hrew, abs_neg]
      exact habs
    have htarget_pos : 0 < t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2) := by positivity
    rw [abs_le] at hdiff_abs
    constructor
    · have h1 := Real.exp_le_exp.mpr (by linarith [hdiff_abs.1] :
        (-3 / 4 : ℝ) + Real.log (t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2)) ≤
        Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2))
      rw [Real.exp_add, Real.exp_log htarget_pos, Real.exp_log hrat_pos] at h1
      linarith
    · have h1 := Real.exp_le_exp.mpr (by linarith [hdiff_abs.2] :
        Real.log (‖Complex.GammaSeq s n‖ ^ 2 / ‖Complex.GammaSeq w n‖ ^ 2) ≤
        (3 / 4 : ℝ) + Real.log (t ^ (2 * (σ - 1 / 2)) *
          ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2)))
      rw [Real.exp_add, Real.exp_log htarget_pos, Real.exp_log hrat_pos] at h1
      linarith
  have hfrac_lim : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)))
      atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2 + (t / (n : ℝ)) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hinv0
      have h2 : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (h1.pow 2).add (h2.pow 2)
    have hrec : Tendsto (fun n : ℕ => 1 / ((1 + 1 / (n : ℝ)) ^ 2 + (t / (n : ℝ)) ^ 2))
        atTop (𝓝 1) := by
      simpa [one_div] using hden.inv₀ one_ne_zero
    refine hrec.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn0]
  have hrpow_lim : Tendsto
      (fun n : ℕ => ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))
      atTop (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (σ - 1 / 2)) 1 :=
      Real.continuousAt_rpow_const 1 (σ - 1 / 2) (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using hc.tendsto.comp hfrac_lim
  have hlo_sq : Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)) ≤
      ‖Complex.Gamma s‖ ^ 2 / ‖Complex.Gamma w‖ ^ 2 := by
    have hlim_lo : Tendsto (fun n : ℕ => Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))
        atTop (𝓝 (Real.exp (-3 / 4) * t ^ (2 * (σ - 1 / 2)))) := by
      simpa using tendsto_const_nhds.mul hrpow_lim
    exact le_of_tendsto_of_tendsto hlim_lo hlim_rat
      (eventually_gt_atTop 0 |>.mono fun n hn => (hterm_bounds n hn).1)
  have hhi_sq : ‖Complex.Gamma s‖ ^ 2 / ‖Complex.Gamma w‖ ^ 2 ≤
      Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)) := by
    have hlim_hi : Tendsto (fun n : ℕ => Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)) *
        ((n : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) ^ 2 + t ^ 2)) ^ (σ - 1 / 2))
        atTop (𝓝 (Real.exp (3 / 4) * t ^ (2 * (σ - 1 / 2)))) := by
      simpa using tendsto_const_nhds.mul hrpow_lim
    exact le_of_tendsto_of_tendsto hlim_rat hlim_hi
      (eventually_gt_atTop 0 |>.mono fun n hn => (hterm_bounds n hn).2)
  have hlo_mul : (Real.exp (-3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma w‖) ^ 2 ≤
      ‖Complex.Gamma s‖ ^ 2 := by
    have h1 := (le_div_iff₀ (pow_pos hw_pos 2)).mp hlo_sq
    refine le_trans ?_ h1
    have he1 : (Real.exp (-3 / 8)) ^ 2 = Real.exp (-3 / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : (t ^ (σ - 1 / 2)) ^ 2 = t ^ (2 * (σ - 1 / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, he1, he2]
  have hhi_mul : ‖Complex.Gamma s‖ ^ 2 ≤
      (Real.exp (3 / 8) * t ^ (σ - 1 / 2) * ‖Complex.Gamma w‖) ^ 2 := by
    have h1 := (div_le_iff₀ (pow_pos hw_pos 2)).mp hhi_sq
    refine h1.trans ?_
    have he1 : (Real.exp (3 / 8)) ^ 2 = Real.exp (3 / 4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : (t ^ (σ - 1 / 2)) ^ 2 = t ^ (2 * (σ - 1 / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, he1, he2]
  constructor
  · have h := Real.sqrt_le_sqrt hlo_mul
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
  · have h := Real.sqrt_le_sqrt hhi_mul
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h

private lemma fe_symmetry_pos_im {s : ℂ} (hre1 : 1 / 2 ≤ s.re) (hre2 : s.re ≤ 1) (ht : 2 ≤ s.im) :
    (Real.exp (-3 / 8) * Real.sqrt Real.pi / (4 * Real.pi)) * s.im ^ (s.re - 1 / 2) *
        ‖riemannZeta s‖ ≤ ‖riemannZeta (1 - s)‖ ∧
      ‖riemannZeta (1 - s)‖ ≤
        (2 * Real.exp (3 / 8) * Real.sqrt (2 * Real.pi)) * s.im ^ (s.re - 1 / 2) *
          ‖riemannZeta s‖ := by
  have hne_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hfe := riemannZeta_one_sub hne_neg hne1
  have hnorm_fe : ‖riemannZeta (1 - s)‖ =
      2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖ *
        ‖Complex.cos (Real.pi * s / 2)‖ * ‖riemannZeta s‖ := by
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have h2pi : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) = (((2 * Real.pi : ℝ) : ℂ) ^ (-s)) := by
      push_cast; rfl
    rw [h2pi, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  have h2pi_gt1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2pi_lo : (2 * Real.pi) ^ (-1 : ℝ) ≤ (2 * Real.pi) ^ (-s.re) :=
    Real.rpow_le_rpow_of_exponent_le h2pi_gt1.le (by linarith)
  have h2pi_hi : (2 * Real.pi) ^ (-s.re) ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le h2pi_gt1.le (by linarith : -s.re ≤ 0)
    simpa using this
  have h2pi_lo' : 1 / Real.pi ≤ 2 * (2 * Real.pi) ^ (-s.re) := by
    have heq : (2 * Real.pi) ^ (-1 : ℝ) = (2 * Real.pi)⁻¹ := Real.rpow_neg_one _
    rw [heq] at h2pi_lo
    have hcalc : 2 * (2 * Real.pi)⁻¹ = 1 / Real.pi := by field_simp [Real.pi_pos.ne']
    linarith
  have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
  have hG_rat := norm_Gamma_ratio_bounds hre1 hre2 ht
  rw [← hs_eq] at hG_rat
  have hG_half := norm_Gamma_half_bounds ht
  have hcos := norm_cos_pi_div_two_bounds ht
  have hexp_cancel : Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hGcos_lo : Real.exp (-3 / 8) * Real.sqrt Real.pi / 4 * s.im ^ (s.re - 1 / 2) ≤
      ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ := by
    have hG_lo : Real.exp (-3 / 8) * s.im ^ (s.re - 1 / 2) *
        (Real.sqrt Real.pi * Real.exp (-(Real.pi * s.im / 2))) ≤ ‖Complex.Gamma s‖ :=
      le_trans (mul_le_mul_of_nonneg_left hG_half.1 (by positivity)) hG_rat.1
    have hmul := mul_le_mul hG_lo hcos.1 (by positivity) (norm_nonneg _)
    refine le_trans ?_ hmul
    have hrew : Real.exp (-3 / 8) * s.im ^ (s.re - 1 / 2) *
          (Real.sqrt Real.pi * Real.exp (-(Real.pi * s.im / 2))) *
          (1 / 4 * Real.exp (Real.pi * s.im / 2)) =
        Real.exp (-3 / 8) * Real.sqrt Real.pi / 4 * s.im ^ (s.re - 1 / 2) *
          (Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im / 2)) := by ring
    rw [hrew, hexp_cancel, mul_one]
  have hGcos_hi : ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ ≤
      Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2) := by
    have hG_hi : ‖Complex.Gamma s‖ ≤
        Real.exp (3 / 8) * s.im ^ (s.re - 1 / 2) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * s.im / 2))) :=
      hG_rat.2.trans (mul_le_mul_of_nonneg_left hG_half.2 (by positivity))
    have hmul := mul_le_mul hG_hi hcos.2 (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have hrew : Real.exp (3 / 8) * s.im ^ (s.re - 1 / 2) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * s.im / 2))) *
          Real.exp (Real.pi * s.im / 2) =
        Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2) *
          (Real.exp (-(Real.pi * s.im / 2)) * Real.exp (Real.pi * s.im / 2)) := by ring
    rw [hrew, hexp_cancel, mul_one]
  rw [hnorm_fe]
  constructor
  · have h1 := mul_le_mul h2pi_lo' hGcos_lo (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (riemannZeta s))
    calc Real.exp (-3 / 8) * Real.sqrt Real.pi / (4 * Real.pi) * s.im ^ (s.re - 1 / 2) *
            ‖riemannZeta s‖
        = 1 / Real.pi * (Real.exp (-3 / 8) * Real.sqrt Real.pi / 4 * s.im ^ (s.re - 1 / 2)) *
            ‖riemannZeta s‖ := by ring
      _ ≤ 2 * (2 * Real.pi) ^ (-s.re) * (‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖) *
            ‖riemannZeta s‖ := h2
      _ = 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ *
            ‖riemannZeta s‖ := by ring
  · have h2pi_hi' : 2 * (2 * Real.pi) ^ (-s.re) ≤ 2 := by linarith
    have h1 := mul_le_mul h2pi_hi' hGcos_hi (by positivity) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (riemannZeta s))
    calc 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖ *
            ‖riemannZeta s‖
        = 2 * (2 * Real.pi) ^ (-s.re) * (‖Complex.Gamma s‖ * ‖Complex.cos (Real.pi * s / 2)‖) *
            ‖riemannZeta s‖ := by ring
      _ ≤ 2 * (Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2)) *
            ‖riemannZeta s‖ := h2
      _ = 2 * Real.exp (3 / 8) * Real.sqrt (2 * Real.pi) * s.im ^ (s.re - 1 / 2) *
            ‖riemannZeta s‖ := by ring

private lemma fe_symmetry :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
      c * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ ≤ ‖riemannZeta (1 - s)‖ ∧
      ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ := by
  refine ⟨Real.exp (-3 / 8) * Real.sqrt Real.pi / (4 * Real.pi),
    2 * Real.exp (3 / 8) * Real.sqrt (2 * Real.pi), by positivity, by positivity, ?_⟩
  intro s hre1 hre2 him
  by_cases hpos : 0 ≤ s.im
  · rw [abs_of_nonneg hpos] at him ⊢
    exact fe_symmetry_pos_im hre1 hre2 him
  · push Not at hpos
    have hneg : |s.im| = -s.im := abs_of_neg hpos
    let s' : ℂ := starRingEnd ℂ s
    have hs'_re : s'.re = s.re := rfl
    have hs'_im : s'.im = |s.im| := by simp [s', hneg]
    have h := fe_symmetry_pos_im (s := s') (by rwa [hs'_re]) (by rwa [hs'_re]) (by rwa [hs'_im])
    have h1 : ‖riemannZeta s'‖ = ‖riemannZeta s‖ := by
      dsimp [s']; rw [riemannZeta_conj, Complex.norm_conj]
    have h2 : ‖riemannZeta (1 - s')‖ = ‖riemannZeta (1 - s)‖ := by
      have hc : 1 - s' = starRingEnd ℂ (1 - s) := by simp [s']
      rw [hc, riemannZeta_conj, Complex.norm_conj]
    rwa [hs'_re, hs'_im, h1, h2] at h

end OMA.Proof_oeis_a234800_R1_H2


namespace OMA.StripGap

open Complex Filter Metric Set Topology
open scoped BigOperators

private lemma norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
  have hs1 : 1 < s.re := by linarith
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs; linarith
  have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ s) := by
    have h1 := LSeriesSummable_one_iff.mpr hs1
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, hs_ne]
    · simp [LSeries.term_of_ne_zero hn]
  have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs1]; exact hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  have h01 : ∑ i ∈ Finset.range 2, (1 : ℂ) / (i : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs_ne]
  rw [h01] at hshift
  have hmaj_sum : HasSum (fun n : ℕ =>
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) (3 / 4 : ℝ) := by
    have htele : HasSum (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) (1 / 2 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) = 1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
      · intro k
        have hle : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by
          gcongr; norm_num
        linarith
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num]
    refine htele.congr_fun fun k => ?_
    simp [Nat.add_assoc]
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ ≤
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) hs
    have hinv : 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [show ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) = ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) by norm_cast]
      exact one_div_le_one_div_of_le (by positivity) hpow
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ (2 : ℕ) = 1 / 4 := by norm_num
      linarith
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hdiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
        have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]
        push_cast; ring
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, hdiff]
      have hsq : ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [sq]
        gcongr; norm_num
      have h2 : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) ≤
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq
      have h1' : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ s.re ≤ 1 / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        simpa [Nat.add_assoc] using hinv
      linarith
  rw [← hshift.tsum_eq]
  have hnorm_sum : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖) :=
    hmaj_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
        Summable.tsum_le_tsum hle hnorm_sum hmaj_sum.summable
    _ = 3 / 4 := hmaj_sum.tsum_eq

private lemma riemannZeta_mem_slitPlane_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    riemannZeta s ∈ Complex.slitPlane := by
  have h := norm_riemannZeta_sub_one_le hs
  have hre : |(riemannZeta s).re - 1| ≤ 3 / 4 := by
    have := Complex.abs_re_le_norm (riemannZeta s - 1)
    simpa using this.trans h
  left
  linarith [(abs_le.mp hre).1]

private lemma norm_log_riemannZeta_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖Complex.log (riemannZeta s)‖ ≤ 7 := by
  have h := norm_riemannZeta_sub_one_le hs
  have hup : ‖riemannZeta s‖ ≤ 7 / 4 := by
    have := norm_sub_norm_le (riemannZeta s) 1
    simp only [norm_one] at this
    linarith
  have hlo : 1 / 4 ≤ ‖riemannZeta s‖ := by
    have := norm_sub_norm_le 1 (riemannZeta s)
    simp only [norm_one, norm_sub_rev] at this
    linarith
  have hlog : |Real.log ‖riemannZeta s‖| ≤ 3 := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖riemannZeta s‖ :=
        Real.log_le_log (by norm_num) hlo
      have h2 : Real.log (4 : ℝ) ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [one_div, Real.log_inv] at h1
      linarith
    · have h1 : Real.log ‖riemannZeta s‖ ≤ Real.log (7 / 4 : ℝ) :=
        Real.log_le_log (by linarith) hup
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
  have harg : |Complex.arg (riemannZeta s)| ≤ 4 := by
    have h1 := Complex.abs_arg_le_pi (riemannZeta s)
    linarith [Real.pi_lt_four]
  rw [Complex.log]
  calc ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ) + ((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖
      ≤ ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ)‖ + ‖((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖ :=
        norm_add_le _ _
    _ = |Real.log ‖riemannZeta s‖| + |Complex.arg (riemannZeta s)| := by
        simp [Complex.norm_real]
    _ ≤ 7 := by linarith

private lemma hadamard_three_circles {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h3R : r₃ < R)
    (hM₁ : 0 < M₁) (hM₃ : 0 < M₃)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hb₁ : ∀ z ∈ sphere c r₁, ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z ∈ sphere c r₃, ‖f z‖ ≤ M₃)
    {z : ℂ} (hz : z ∈ sphere c r₂) :
    ‖f z‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hr₃ : 0 < r₃ := hr₂.trans h23
  let a : ℝ := Real.log r₁
  let b : ℝ := Real.log r₃
  have hab : a < b := Real.log_lt_log hr₁ (h12.trans h23)
  let α : ℝ := Real.log (M₃ / M₁) / (b - a)
  let β : ℝ := Real.log M₁ - α * a
  let g : ℂ → ℂ := fun w => f (c + Complex.exp w) * Complex.exp (-((α : ℂ) * w + (β : ℂ)))
  have hmaps : MapsTo (fun w : ℂ => c + Complex.exp w) (closure (re ⁻¹' Ioo a b)) (closedBall c r₃) := by
    intro w hw
    have hw_le : w.re ≤ b := by
      have hcl : closure (re ⁻¹' Ioo a b) = re ⁻¹' Icc a b := by
        rw [← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re,
          closure_Ioo hab.ne]
      rw [hcl] at hw
      exact hw.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hw_le).trans_eq (Real.exp_log hr₃)
  have hsub : closedBall c r₃ ⊆ ball c R := closedBall_subset_ball h3R
  have hg_diff : DiffContOnCl ℂ g (re ⁻¹' Ioo a b) := by
    have hcomp_diff : DifferentiableOn ℂ (fun w : ℂ => f (c + Complex.exp w)) (re ⁻¹' Ioo a b) := by
      intro w hw
      have hw_mem : c + Complex.exp w ∈ ball c R := hsub (hmaps (subset_closure hw))
      have hf_at : DifferentiableAt ℂ f (c + Complex.exp w) :=
        hf.differentiableAt (isOpen_ball.mem_nhds hw_mem)
      exact (hf_at.comp w ((differentiableAt_const c).add Complex.differentiableAt_exp)).differentiableWithinAt
    have hcomp_cont : ContinuousOn (fun w : ℂ => f (c + Complex.exp w)) (closure (re ⁻¹' Ioo a b)) :=
      (hf.continuousOn.mono hsub).comp ((continuous_const.add Complex.continuous_exp).continuousOn) hmaps
    have hexp_diff : Differentiable ℂ (fun w : ℂ => Complex.exp (-((α : ℂ) * w + (β : ℂ)))) := by
      fun_prop
    exact ⟨hcomp_diff.mul hexp_diff.differentiableOn, hcomp_cont.mul hexp_diff.continuous.continuousOn⟩
  have hg_bdd : ∃ K : ℝ, ∀ w ∈ re ⁻¹' Ioo a b, ‖g w‖ ≤ K := by
    have hcomp : IsCompact (closedBall c r₃) := isCompact_closedBall c r₃
    obtain ⟨K₁, hK₁⟩ := hcomp.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
    let K₂ : ℝ := max (Real.exp (-(α * a + β))) (Real.exp (-(α * b + β)))
    refine ⟨max K₁ 0 * K₂, fun w hw => ?_⟩
    have hw_mem : c + Complex.exp w ∈ closedBall c r₃ := hmaps (subset_closure hw)
    have h1 : ‖f (c + Complex.exp w)‖ ≤ max K₁ 0 := (hK₁ _ hw_mem).trans (le_max_left _ _)
    have h2 : ‖Complex.exp (-((α : ℂ) * w + (β : ℂ)))‖ ≤ K₂ := by
      rw [Complex.norm_exp]
      have hre : (-((α : ℂ) * w + (β : ℂ))).re = -(α * w.re + β) := by simp
      rw [hre]
      by_cases hα : 0 ≤ α
      · exact (Real.exp_le_exp.mpr (by nlinarith [hw.1])).trans (le_max_left _ _)
      · push Not at hα
        exact (Real.exp_le_exp.mpr (by nlinarith [hw.2])).trans (le_max_right _ _)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
  have hg_growth : ∃ c₀ < Real.pi / (b - a), ∃ B : ℝ,
      g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun w => Real.exp (B * Real.exp (c₀ * |w.im|)) := by
    obtain ⟨K, hK⟩ := hg_bdd
    refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hab), 0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨max K 0, ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact (hK w hw).trans (le_max_left _ _)
  have hle_a : ∀ w : ℂ, w.re = a → ‖g w‖ ≤ 1 := by
    intro w hw
    have hsph : c + Complex.exp w ∈ sphere c r₁ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hw, Real.exp_log hr₁]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w + (β : ℂ))).re = -Real.log M₁ := by
      simp [hw, β]; ring
    rw [hre, Real.exp_neg, Real.exp_log hM₁]
    calc ‖f (c + Complex.exp w)‖ * M₁⁻¹ ≤ M₁ * M₁⁻¹ := by gcongr; exact hb₁ _ hsph
      _ = 1 := mul_inv_cancel₀ hM₁.ne'
  have hle_b : ∀ w : ℂ, w.re = b → ‖g w‖ ≤ 1 := by
    intro w hw
    have hsph : c + Complex.exp w ∈ sphere c r₃ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hw, Real.exp_log hr₃]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w + (β : ℂ))).re = -Real.log M₃ := by
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      simp only [neg_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hw, β, α]
      rw [Real.log_div hM₃.ne' hM₁.ne']
      field_simp [hba]
      ring
    rw [hre, Real.exp_neg, Real.exp_log hM₃]
    calc ‖f (c + Complex.exp w)‖ * M₃⁻¹ ≤ M₃ * M₃⁻¹ := by gcongr; exact hb₃ _ hsph
      _ = 1 := mul_inv_cancel₀ hM₃.ne'
  have hz_ne : z - c ≠ 0 := by
    intro h
    have := mem_sphere.mp hz
    rw [dist_eq_norm, h, norm_zero] at this
    linarith
  let w0 : ℂ := Complex.log (z - c)
  have hw0_re : w0.re = Real.log r₂ := by
    have hdist : ‖z - c‖ = r₂ := by simpa [mem_sphere, dist_eq_norm] using hz
    dsimp [w0]
    rw [Complex.log_re, hdist]
  have hw0_exp : c + Complex.exp w0 = z := by
    rw [Complex.exp_log hz_ne]; ring
  have hpl := PhragmenLindelof.vertical_strip hg_diff hg_growth hle_a hle_b
    (by rw [hw0_re]; exact (Real.log_lt_log hr₁ h12).le)
    (by rw [hw0_re]; exact (Real.log_lt_log hr₂ h23).le)
  have hg_w0 : ‖f z‖ * Real.exp (-(α * Real.log r₂ + β)) ≤ 1 := by
    have hre : (-((α : ℂ) * w0 + (β : ℂ))).re = -(α * Real.log r₂ + β) := by
      simp [hw0_re]
    have hnorm : ‖g w0‖ = ‖f z‖ * Real.exp (-(α * Real.log r₂ + β)) := by
      simp only [g, hw0_exp, norm_mul, Complex.norm_exp, hre]
    rwa [← hnorm]
  have hle_exp : ‖f z‖ ≤ Real.exp (α * Real.log r₂ + β) := by
    rw [Real.exp_neg] at hg_w0
    have hpos : 0 < Real.exp (α * Real.log r₂ + β) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right hg_w0 hpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
  refine hle_exp.trans_eq ?_
  let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  rw [Real.rpow_def_of_pos hM₁, Real.rpow_def_of_pos hM₃, ← Real.exp_add]
  congr 1
  have hba : b - a = Real.log (r₃ / r₁) := by dsimp [a, b]; rw [Real.log_div hr₃.ne' hr₁.ne']
  have hba_ne : Real.log (r₃ / r₁) ≠ 0 := by rw [← hba]; linarith
  have h21 : Real.log r₂ - a = Real.log (r₂ / r₁) := by dsimp [a]; rw [Real.log_div hr₂.ne' hr₁.ne']
  have hM : Real.log (M₃ / M₁) = Real.log M₃ - Real.log M₁ := Real.log_div hM₃.ne' hM₁.ne'
  dsimp only [α, β, θ]
  rw [hba, hM]
  have hr2_eq : Real.log r₂ = a + Real.log (r₂ / r₁) := by linarith [h21]
  rw [hr2_eq]
  field_simp [hba_ne]
  ring

private lemma norm_le_on_closedBall_of_sphere {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hsph : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖f z‖ ≤ M := by
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hdiff : DiffContOnCl ℂ f (ball c r) :=
    ⟨hf.mono (ball_subset_ball hrR.le),
      (hf.continuousOn.mono hsub).mono (by rw [closure_ball c hr.ne'])⟩
  have hfr : ∀ w ∈ frontier (ball c r), ‖f w‖ ≤ M := by
    intro w hw
    exact hsph w (frontier_ball_subset_sphere hw)
  have hcl : z ∈ closure (ball c r) := by rwa [closure_ball c hr.ne']
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfr hcl

private lemma log_zeta_on_ball_with_val {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hne1 : ∀ z ∈ ball c R, z ≠ 1) (hne0 : ∀ z ∈ ball c R, riemannZeta z ≠ 0)
    (v : ℂ) (hv : Complex.exp v = riemannZeta c) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball c R) ∧
      L c = v ∧
      (∀ z ∈ ball c R, HasDerivAt L (deriv riemannZeta z / riemannZeta z) z) ∧
      (∀ z ∈ ball c R, Complex.exp (L z) = riemannZeta z) := by
  have hZ_diff : DifferentiableOn ℂ riemannZeta (ball c R) :=
    fun z hz => (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hlogD_diff : DifferentiableOn ℂ (fun z => deriv riemannZeta z / riemannZeta z) (ball c R) :=
    (hZ_diff.deriv isOpen_ball).div hZ_diff hne0
  obtain ⟨L, hLc, hL_deriv⟩ := hlogD_diff.isExactOn_ball.with_val_at c v
  have hL_diff : DifferentiableOn ℂ L (ball c R) :=
    fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hexp_eq : ∀ z ∈ ball c R, Complex.exp (L z) = riemannZeta z := by
    have hconst : ∀ z ∈ ball c R,
        HasDerivAt (fun w => riemannZeta w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have h1 := (hZ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h2 := (hL_deriv z hz).neg.cexp
      have H := h1.mul h2
      have h0 : deriv riemannZeta z * Complex.exp (-L z) +
          riemannZeta z * (Complex.exp (-L z) * -(deriv riemannZeta z / riemannZeta z)) = 0 := by
        field_simp [hne0 z hz]
        ring
      change HasDerivAt (fun w => riemannZeta w * Complex.exp (-L w))
        (deriv riemannZeta z * Complex.exp (-L z) +
          riemannZeta z * (Complex.exp (-L z) * -(deriv riemannZeta z / riemannZeta z))) z at H
      rwa [h0] at H
    have hval_c : riemannZeta c * Complex.exp (-L c) = 1 := by
      rw [hLc, Complex.exp_neg, hv, mul_inv_cancel₀ (hne0 c (mem_ball_self hR))]
    intro z hz
    have hEq := (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self hR)
    rw [hval_c] at hEq
    calc Complex.exp (L z) = (riemannZeta z * Complex.exp (-L z)) * Complex.exp (L z) := by
          rw [hEq, one_mul]
      _ = riemannZeta z := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  exact ⟨L, hL_diff, hLc, hL_deriv, hexp_eq⟩

private lemma log_zeta_stage1
    (hPoly : ∃ C > 0, ∃ A : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A) :
    let θ₁ : ℝ := Real.log ((3035 / 1000 : ℝ) / 2) / Real.log ((3037 / 1000 : ℝ) / 2)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℝ, 10 ≤ y →
      let c₁ : ℂ := (4 : ℂ) + (y : ℂ) * I
      (∀ z ∈ ball c₁ (3039 / 1000), riemannZeta z ≠ 0) →
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L (ball c₁ (3039 / 1000)) ∧
        (∀ z ∈ ball c₁ (3039 / 1000), HasDerivAt L (deriv riemannZeta z / riemannZeta z) z) ∧
        (∀ z ∈ ball c₁ (3039 / 1000), Complex.exp (L z) = riemannZeta z) ∧
        (∀ z ∈ closedBall c₁ (3035 / 1000), ‖L z‖ ≤ C₁ * (Real.log y) ^ θ₁) := by
  intro θ₁
  obtain ⟨C, hC, A, hPoly⟩ := hPoly
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let R₁ : ℝ := 3039 / 1000
  let r₁ : ℝ := 2
  let r₂ : ℝ := 3035 / 1000
  let r₃ : ℝ := 3037 / 1000
  have hr₁ : 0 < r₁ := by norm_num [r₁]
  have h12 : r₁ < r₂ := by norm_num [r₁, r₂]
  have h23 : r₂ < r₃ := by norm_num [r₂, r₃]
  have h3R : r₃ < R₁ := by norm_num [r₃, R₁]
  let K_M : ℝ := max (Real.log C) 0 + A' * 2 + 1
  have hKM_pos : 0 < K_M := by dsimp [K_M]; positivity
  let K_B : ℝ := 2 * K_M * r₃ / (R₁ - r₃) + 7 * (R₁ + r₃) / (R₁ - r₃)
  have hKB_pos : 0 < K_B := by
    have : 0 < R₁ - r₃ := by norm_num [R₁, r₃]
    have : 0 < r₃ := by norm_num [r₃]
    have : 0 < R₁ := by norm_num [R₁]
    dsimp [K_B]; positivity
  let C₁ : ℝ := 7 ^ (1 - θ₁) * K_B ^ θ₁
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hKB_pos _)
  refine ⟨C₁, hC₁_pos, fun y hy => ?_⟩
  intro c₁ hZ_ne
  have hlog_ge2 : 2 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1 : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog_pos : 0 < Real.log y := by linarith
  have hball_prop : ∀ z ∈ ball c₁ R₁, 1 / 2 < z.re ∧ 2 ≤ z.im ∧ z.im ≤ 2 * y ∧ z ≠ 1 := by
    intro z hz
    have hdist : ‖z - c₁‖ < R₁ := by simpa [mem_ball, dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c₁‖ := by
      have := Complex.abs_re_le_norm (z - c₁)
      simpa [c₁] using this
    have him1 : |z.im - y| ≤ ‖z - c₁‖ := by
      have := Complex.abs_im_le_norm (z - c₁)
      simpa [c₁] using this
    have hzre : 1 / 2 < z.re := by dsimp [R₁] at hdist; linarith [(abs_le.mp hre1).1]
    have hzim_lo : 2 ≤ z.im := by dsimp [R₁] at hdist; linarith [(abs_le.mp him1).1]
    have hzim_hi : z.im ≤ 2 * y := by dsimp [R₁] at hdist; linarith [(abs_le.mp him1).2]
    have hzne1 : z ≠ 1 := by intro h; subst h; simp at hzim_lo; norm_num at hzim_lo
    exact ⟨hzre, hzim_lo, hzim_hi, hzne1⟩
  have hR₁_pos : 0 < R₁ := by norm_num [R₁]
  have hvc : Complex.exp (Complex.log (riemannZeta c₁)) = riemannZeta c₁ :=
    Complex.exp_log (hZ_ne c₁ (mem_ball_self hR₁_pos))
  obtain ⟨L, hL_diff, hLc, hL_deriv, hL_exp⟩ :=
    log_zeta_on_ball_with_val hR₁_pos (fun z hz => (hball_prop z hz).2.2.2) hZ_ne
      (Complex.log (riemannZeta c₁)) hvc
  have hball2_re : ∀ z ∈ closedBall c₁ 2, 2 ≤ z.re := by
    intro z hz
    have hdist : ‖z - c₁‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c₁‖ := by
      have := Complex.abs_re_le_norm (z - c₁)
      simpa [c₁] using this
    linarith [(abs_le.mp hre1).1]
  have hL_eq_log2 : ∀ z ∈ ball c₁ 2, L z = Complex.log (riemannZeta z) := by
    have hZ_diff : DifferentiableOn ℂ riemannZeta (ball c₁ R₁) :=
      fun z hz => (differentiableAt_riemannZeta (hball_prop z hz).2.2.2).differentiableWithinAt
    have hconst : ∀ z ∈ ball c₁ 2,
        HasDerivAt (fun w => L w - Complex.log (riemannZeta w)) 0 z := by
      intro z hz
      have hzR : z ∈ ball c₁ R₁ := ball_subset_ball (by norm_num [R₁]) hz
      have h1 := hL_deriv z hzR
      have h2 := ((hZ_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt).clog
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z (ball_subset_closedBall hz)))
      have H := h1.sub h2
      change HasDerivAt (fun w => L w - Complex.log (riemannZeta w))
        (deriv riemannZeta z / riemannZeta z - deriv riemannZeta z / riemannZeta z) z at H
      rwa [sub_self] at H
    intro z hz
    have hEq := (convex_ball c₁ 2).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self (by norm_num : (0 : ℝ) < 2))
    simp only [hLc, sub_self] at hEq
    exact sub_eq_zero.mp hEq
  have hsph2 : ∀ z ∈ sphere c₁ 2, ‖L z‖ ≤ 7 := by
    intro z hz
    have hz_cl : z ∈ closedBall c₁ 2 := sphere_subset_closedBall hz
    have hzR : z ∈ ball c₁ R₁ := closedBall_subset_ball (by norm_num [R₁]) hz_cl
    have hseq_lim : Tendsto (fun m : ℕ => c₁ + ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c₁))
        atTop (𝓝 z) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have h1r : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h1 : Tendsto (fun m : ℕ => ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1r
      simpa using (tendsto_const_nhds (x := c₁)).add (h1.mul (tendsto_const_nhds (x := z - c₁)))
    have hL_cont : ContinuousAt L z :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).continuousAt
    have hlog_cont : ContinuousAt (fun w => Complex.log (riemannZeta w)) z :=
      (Complex.differentiableAt_log
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z hz_cl))).continuousAt.comp
        (differentiableAt_riemannZeta (hball_prop z hzR).2.2.2).continuousAt
    have hev_eq : ∀ m : ℕ, L (c₁ + ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c₁)) =
        Complex.log (riemannZeta (c₁ + ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c₁))) := by
      intro m
      apply hL_eq_log2
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by
          have : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
          linarith)]
      have hzc : ‖z - c₁‖ = 2 := by simpa [mem_sphere, dist_eq_norm] using hz
      rw [hzc]
      have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hLz_eq : L z = Complex.log (riemannZeta z) :=
      tendsto_nhds_unique (hL_cont.tendsto.comp hseq_lim)
        ((hlog_cont.tendsto.comp hseq_lim).congr fun m => (hev_eq m).symm)
    rw [hLz_eq]
    exact norm_log_riemannZeta_le_of_two_le_re (hball2_re z hz_cl)
  have hLc_le : ‖L c₁‖ ≤ 7 := by
    rw [hLc]
    exact norm_log_riemannZeta_le_of_two_le_re (by simp [c₁]; norm_num)
  let M : ℝ := K_M * Real.log y
  have hM_pos : 0 < M := mul_pos hKM_pos hlog_pos
  have hre_le : ∀ w ∈ ball (0 : ℂ) R₁, (L (c₁ + w)).re ≤ M := by
    intro w hw
    have hcw : c₁ + w ∈ ball c₁ R₁ := by simpa [mem_ball, dist_eq_norm] using hw
    obtain ⟨hzre, hzim_lo, hzim_hi, _⟩ := hball_prop (c₁ + w) hcw
    have him_abs : |(c₁ + w).im| = (c₁ + w).im := abs_of_pos (by linarith)
    have hZ_le := hPoly (c₁ + w) hzre.le (by rw [him_abs]; exact hzim_lo)
    have hZ_le' : ‖riemannZeta (c₁ + w)‖ ≤ C * (2 * y) ^ A' := by
      calc ‖riemannZeta (c₁ + w)‖ ≤ C * |(c₁ + w).im| ^ A := hZ_le
        _ ≤ C * |(c₁ + w).im| ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by rw [him_abs]; linarith) (le_max_left _ _)) hC.le
        _ ≤ C * (2 * y) ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by rw [him_abs]; exact hzim_hi) hA') hC.le
    have hZ_pos : 0 < ‖riemannZeta (c₁ + w)‖ := by
      rw [← hL_exp (c₁ + w) hcw, Complex.norm_exp]; exact Real.exp_pos _
    have hre_eq : (L (c₁ + w)).re = Real.log ‖riemannZeta (c₁ + w)‖ := by
      rw [← hL_exp (c₁ + w) hcw, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    calc Real.log ‖riemannZeta (c₁ + w)‖
        ≤ Real.log (C * (2 * y) ^ A') := Real.log_le_log hZ_pos hZ_le'
      _ = Real.log C + A' * (Real.log 2 + Real.log y) := by
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.log_rpow (by linarith), Real.log_mul (by norm_num) (by linarith)]
      _ ≤ max (Real.log C) 0 + A' * (2 * Real.log y) := by
          have hlog2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [le_max_left (Real.log C) 0]
      _ ≤ K_M * Real.log y := by
          dsimp [K_M]
          nlinarith [le_max_right (Real.log C) 0]
  have hbc : ∀ z ∈ sphere c₁ r₃, ‖L z‖ ≤ K_B * Real.log y := by
    intro z hz
    have hshift_diff : DifferentiableOn ℂ (fun w => L (c₁ + w)) (ball (0 : ℂ) R₁) := by
      intro w hw
      have hcw : c₁ + w ∈ ball c₁ R₁ := by simpa [mem_ball, dist_eq_norm] using hw
      exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        ((differentiableAt_const c₁).add differentiableAt_id)).differentiableWithinAt
    have hzc_norm : ‖z - c₁‖ = r₃ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hzc_mem : z - c₁ ∈ ball (0 : ℂ) R₁ := by rw [mem_ball_zero_iff, hzc_norm]; exact h3R
    have hB := Complex.borelCaratheodory hM_pos hshift_diff hre_le hR₁_pos hzc_mem
    have hcz : c₁ + (z - c₁) = z := by ring
    rw [hcz, add_zero, hzc_norm] at hB
    have hden_pos : 0 < R₁ - r₃ := by norm_num [R₁, r₃]
    have h2 : ‖L c₁‖ * (R₁ + r₃) / (R₁ - r₃) ≤ 7 * (R₁ + r₃) / (R₁ - r₃) * Real.log y := by
      have hstep : ‖L c₁‖ * (R₁ + r₃) / (R₁ - r₃) ≤ 7 * (R₁ + r₃) / (R₁ - r₃) := by gcongr
      have hpos7 : 0 < 7 * (R₁ + r₃) / (R₁ - r₃) := div_pos (by norm_num [R₁, r₃]) hden_pos
      nlinarith
    dsimp [K_B, M] at hB ⊢
    have halg : 2 * (K_M * Real.log y) * r₃ / (R₁ - r₃) =
        2 * K_M * r₃ / (R₁ - r₃) * Real.log y := by ring
    linarith
  have hsph_r₂ : ∀ z ∈ sphere c₁ r₂, ‖L z‖ ≤ C₁ * (Real.log y) ^ θ₁ := by
    intro z hz
    have h3c := hadamard_three_circles hr₁ h12 h23 h3R
      (by norm_num : (0 : ℝ) < 7) (mul_pos hKB_pos hlog_pos) hL_diff hsph2 hbc hz
    refine h3c.trans_eq ?_
    dsimp only [C₁, θ₁, r₁, r₂, r₃]
    rw [Real.mul_rpow hKB_pos.le hlog_pos.le, mul_assoc]
  refine ⟨L, hL_diff, hL_deriv, hL_exp, fun z hz => ?_⟩
  exact norm_le_on_closedBall_of_sphere (by norm_num [r₂]) (h23.trans h3R) hL_diff hsph_r₂ hz


set_option maxHeartbeats 2000000 in
theorem inStrip : OMA.R_oeis_a234800_R2.H2 := by
  have hPoly := OMA.Proof_oeis_a234800_R1_H2.poly_growth_zeta
  have hFE := OMA.Proof_oeis_a234800_R1_H2.fe_symmetry
  obtain ⟨C₁, hC₁_pos, hStage1⟩ := log_zeta_stage1 hPoly
  rcases hPoly with ⟨C_p, hCp_pos, A, hPoly_bd⟩
  rcases hFE with ⟨c_fe, C_fe, hc_fe_pos, hC_fe_pos, hFE_bd⟩
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let θ₁ : ℝ := Real.log ((3035 / 1000 : ℝ) / 2) / Real.log ((3037 / 1000 : ℝ) / 2)
  have hθ₁_pos : 0 < θ₁ := by
    dsimp [θ₁]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hθ₁_lt1 : θ₁ < 1 := by
    dsimp [θ₁]
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let s₁ : ℝ := 1 / 250
  let s₂ : ℝ := 48 / 100
  let s₃ : ℝ := 485 / 1000
  let R₂ : ℝ := 488 / 1000
  let θ₂ : ℝ := Real.log (s₂ / s₁) / Real.log (s₃ / s₁)
  have hθ₂_pos : 0 < θ₂ := by
    dsimp [θ₂, s₁, s₂, s₃]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hθ₂_lt1 : θ₂ < 1 := by
    dsimp [θ₂, s₁, s₂, s₃]
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let β : ℝ := θ₁ * (1 - θ₂) + θ₂
  have hβ_lt1 : β < 1 := by
    dsimp [β]
    nlinarith
  let C_tot : ℝ := max C_fe 1 * C_p
  have hC_tot_pos : 0 < C_tot := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hCp_pos
  let K_M2 : ℝ := max (Real.log C_tot) 0 + (A' + 1 / 2) * 2 + 1
  have hKM2_pos : 0 < K_M2 := by dsimp [K_M2]; positivity
  let K_B2 : ℝ := 2 * K_M2 * s₃ / (R₂ - s₃) + C₁ * (R₂ + s₃) / (R₂ - s₃)
  have hKB2_pos : 0 < K_B2 := by
    have : 0 < R₂ - s₃ := by norm_num [R₂, s₃]
    have : 0 < s₃ := by norm_num [s₃]
    have : 0 < R₂ := by norm_num [R₂]
    dsimp [K_B2]; positivity
  let C₂ : ℝ := C₁ ^ (1 - θ₂) * K_B2 ^ θ₂
  have hC₂_pos : 0 < C₂ :=
    mul_pos (Real.rpow_pos_of_pos hC₁_pos _) (Real.rpow_pos_of_pos hKB2_pos _)
  have hlim : Tendsto (fun u : ℝ =>
      C₂ * (Real.log u) ^ (β - 1) + C₂ * (Real.log u) ^ (β - 1) - Real.log c_fe / Real.log u)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun v : ℝ => v ^ (β - 1)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith)
      refine h.congr fun v => ?_; congr 1; ring
    have h3 : Tendsto (fun u : ℝ => Real.log c_fe / Real.log u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2' := (h2.comp Real.tendsto_log_atTop).const_mul C₂
    simpa using (h2'.add h2').sub h3
  obtain ⟨Y₁, hY₁⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 100) (by norm_num)
  let N₀ : ℕ := Nat.ceil (max Y₁ 10) + 1
  apply eventually_atTop.2
  refine ⟨N₀, fun n hge => ?_⟩
  by_contra hno
  have exclude (z : ℂ) (hz : 0 < z.re) (l : (n : ℝ) < z.im)
      (u : z.im < (n : ℝ) + 1) : riemannZeta z ≠ 0 := by
    by_cases h : 1 ≤ z.re
    · exact riemannZeta_ne_zero_of_one_le_re h
    · exact fun h0 => hno ⟨z, hz, lt_of_not_ge h, l, u, h0⟩
  let y : ℝ := (n : ℝ) + 1 / 2
  have hy_ge_max : max Y₁ 10 ≤ y := by
    have h1 : max Y₁ 10 ≤ (Nat.ceil (max Y₁ 10) : ℝ) := Nat.le_ceil _
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have h3 : (Nat.ceil (max Y₁ 10) : ℝ) ≤ (N₀ : ℝ) := by
      dsimp [N₀]; push_cast; linarith
    dsimp [y]; linarith
  have hy10 : 10 ≤ y := (le_max_right Y₁ 10).trans hy_ge_max
  have hyY₁ : Y₁ ≤ y := (le_max_left Y₁ 10).trans hy_ge_max
  have hlog_ge2 : 2 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1 : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog_pos : 0 < Real.log y := by linarith
  let c₁ : ℂ := (4 : ℂ) + (y : ℂ) * I
  let c₂ : ℂ := (97 / 100 : ℂ) + (y : ℂ) * I
  have hfirst : ∀ z ∈ ball c₁ (3039 / 1000), riemannZeta z ≠ 0 := by
    intro z hz
    by_cases h : 1 ≤ z.re
    · exact riemannZeta_ne_zero_of_one_le_re h
    have hd : ‖z - c₁‖ < 3039 / 1000 := by simpa [mem_ball, dist_eq_norm] using hz
    have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    simp [c₁] at hsq
    have h9 : 9 ≤ (z.re-4)*(z.re-4) := by nlinarith
    have him : (z.im-y)*(z.im-y) < 1/4 := by linarith
    have hpos : 0 < z.re := by nlinarith [sq_nonneg (z.im-y)]
    apply exclude z hpos
    · dsimp [y] at him
      nlinarith
    · dsimp [y] at him
      nlinarith
  obtain ⟨L, hL_diff, hL_deriv, hL_exp, hL_cl⟩ := hStage1 y hy10 hfirst
  have hc₂_cl1 : c₂ ∈ closedBall c₁ (3035 / 1000) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : c₂ - c₁ = ((-303 / 100 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [c₁, c₂]; norm_num
      · simp [c₁, c₂]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
    norm_num
  have hc₂_ball1 : c₂ ∈ ball c₁ (3039 / 1000) := closedBall_subset_ball (by norm_num) hc₂_cl1
  have hB2_prop : ∀ z ∈ ball c₂ (49 / 100),
      0 < z.re ∧ z.re < 2 ∧ (n : ℝ) < z.im ∧ z.im < (n : ℝ) + 1 ∧ 2 ≤ z.im ∧ z.im ≤ 2 * y ∧ z ≠ 1 := by
    intro z hz
    have hdist : ‖z - c₂‖ < 49 / 100 := by simpa [mem_ball, dist_eq_norm] using hz
    have hre1 : |z.re - 97 / 100| ≤ ‖z - c₂‖ := by
      have := Complex.abs_re_le_norm (z - c₂)
      simpa [c₂] using this
    have him1 : |z.im - y| ≤ ‖z - c₂‖ := by
      have := Complex.abs_im_le_norm (z - c₂)
      simpa [c₂] using this
    have hre_lo : 0 < z.re := by linarith [(abs_le.mp hre1).1]
    have hre_hi : z.re < 2 := by linarith [(abs_le.mp hre1).2]
    have him_nlo : (n : ℝ) < z.im := by dsimp [y] at him1; linarith [(abs_le.mp him1).1]
    have him_nhi : z.im < (n : ℝ) + 1 := by dsimp [y] at him1; linarith [(abs_le.mp him1).2]
    have him_2 : 2 ≤ z.im := by linarith [(abs_le.mp him1).1]
    have him_2y : z.im ≤ 2 * y := by linarith [(abs_le.mp him1).2]
    have hne1 : z ≠ 1 := by intro h; subst h; simp at him_2; norm_num at him_2
    exact ⟨hre_lo, hre_hi, him_nlo, him_nhi, him_2, him_2y, hne1⟩
  have hB2_ne0 : ∀ z ∈ ball c₂ (49 / 100), riemannZeta z ≠ 0 := by
    intro z hz
    obtain ⟨hre_lo, _, him_nlo, him_nhi, _, _, _⟩ := hB2_prop z hz
    exact exclude z hre_lo him_nlo him_nhi
  obtain ⟨g, hg_diff, hgc₂, hg_deriv, hg_exp⟩ :=
    log_zeta_on_ball_with_val (by norm_num : (0 : ℝ) < 49 / 100)
      (fun z hz => (hB2_prop z hz).2.2.2.2.2.2) hB2_ne0 (L c₂) (hL_exp c₂ hc₂_ball1)
  have hsmall_sub1 : ball c₂ (1 / 200) ⊆ ball c₁ (3039 / 1000) := by
    intro z hz
    have hd2 : ‖z - c₂‖ < 1 / 200 := by simpa [mem_ball, dist_eq_norm] using hz
    have hd12 : ‖c₂ - c₁‖ = 303 / 100 := by
      have hsub : c₂ - c₁ = ((-303 / 100 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [c₁, c₂]; norm_num
        · simp [c₁, c₂]
      rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
      norm_num
    rw [mem_ball, dist_eq_norm]
    calc ‖z - c₁‖ = ‖(z - c₂) + (c₂ - c₁)‖ := by ring_nf
      _ ≤ ‖z - c₂‖ + ‖c₂ - c₁‖ := norm_add_le _ _
      _ < 3039 / 1000 := by linarith
  have hsmall_sub2 : ball c₂ (1 / 200) ⊆ ball c₂ (49 / 100) := ball_subset_ball (by norm_num)
  have hg_eq_L : ∀ z ∈ ball c₂ (1 / 200), g z = L z := by
    have hconst : ∀ z ∈ ball c₂ (1 / 200), HasDerivAt (fun w => g w - L w) 0 z := by
      intro z hz
      have h1 := hg_deriv z (hsmall_sub2 hz)
      have h2 := hL_deriv z (hsmall_sub1 hz)
      have H := h1.sub h2
      change HasDerivAt (fun w => g w - L w)
        (deriv riemannZeta z / riemannZeta z - deriv riemannZeta z / riemannZeta z) z at H
      rwa [sub_self] at H
    intro z hz
    have hEq := (convex_ball c₂ (1 / 200)).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 200))
    simp only [hgc₂, sub_self] at hEq
    exact sub_eq_zero.mp hEq
  have hsph_s₁ : ∀ z ∈ sphere c₂ s₁, ‖g z‖ ≤ C₁ * (Real.log y) ^ θ₁ := by
    intro z hz
    have hz_dist : ‖z - c₂‖ = 1 / 250 := by simpa [mem_sphere, dist_eq_norm, s₁] using hz
    have hz_b : z ∈ ball c₂ (1 / 200) := by
      rw [mem_ball, dist_eq_norm, hz_dist]; norm_num
    rw [hg_eq_L z hz_b]
    apply hL_cl
    rw [mem_closedBall, dist_eq_norm]
    have hd12 : ‖c₂ - c₁‖ = 303 / 100 := by
      have hsub : c₂ - c₁ = ((-303 / 100 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [c₁, c₂]; norm_num
        · simp [c₁, c₂]
      rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
      norm_num
    calc ‖z - c₁‖ = ‖(z - c₂) + (c₂ - c₁)‖ := by ring_nf
      _ ≤ ‖z - c₂‖ + ‖c₂ - c₁‖ := norm_add_le _ _
      _ ≤ 3035 / 1000 := by linarith
  let M₂ : ℝ := K_M2 * Real.log y
  have hM₂_pos : 0 < M₂ := mul_pos hKM2_pos hlog_pos
  have hre2_le : ∀ w ∈ ball (0 : ℂ) R₂, (g (c₂ + w)).re ≤ M₂ := by
    intro w hw
    have hcw_R2 : c₂ + w ∈ ball c₂ R₂ := by simpa [mem_ball, dist_eq_norm] using hw
    have hcw : c₂ + w ∈ ball c₂ (49 / 100) := ball_subset_ball (by norm_num [R₂]) hcw_R2
    obtain ⟨hre_lo, _, _, _, him_2, him_2y, _⟩ := hB2_prop (c₂ + w) hcw
    have him_abs : |(c₂ + w).im| = (c₂ + w).im := abs_of_pos (by linarith)
    have hZ_bound : ‖riemannZeta (c₂ + w)‖ ≤ C_tot * (2 * y) ^ (A' + 1 / 2) := by
      by_cases hhalf : 1 / 2 ≤ (c₂ + w).re
      · have h1 := hPoly_bd (c₂ + w) hhalf (by rw [him_abs]; exact him_2)
        have h2 : |(c₂ + w).im| ^ A ≤ (2 * y) ^ (A' + 1 / 2) := by
          calc |(c₂ + w).im| ^ A ≤ |(c₂ + w).im| ^ (A' + 1 / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by rw [him_abs]; linarith)
                  (by linarith [le_max_left A (0 : ℝ)])
            _ ≤ (2 * y) ^ (A' + 1 / 2) :=
                Real.rpow_le_rpow (by positivity) (by rw [him_abs]; exact him_2y) (by linarith)
        have h3 : C_p ≤ C_tot := by
          dsimp [C_tot]
          calc C_p = 1 * C_p := (one_mul _).symm
            _ ≤ max C_fe 1 * C_p := mul_le_mul_of_nonneg_right (le_max_right _ _) hCp_pos.le
        calc ‖riemannZeta (c₂ + w)‖ ≤ C_p * |(c₂ + w).im| ^ A := h1
          _ ≤ C_p * (2 * y) ^ (A' + 1 / 2) := mul_le_mul_of_nonneg_left h2 hCp_pos.le
          _ ≤ C_tot * (2 * y) ^ (A' + 1 / 2) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith) _)
      · push Not at hhalf
        let s : ℂ := 1 - (c₂ + w)
        have hs_re_eq : s.re = 1 - (c₂ + w).re := by simp [s]
        have hs_re1 : 1 / 2 ≤ s.re := by linarith
        have hs_re2 : s.re ≤ 1 := by linarith
        have hs_im_abs : |s.im| = (c₂ + w).im := by
          have : s.im = -(c₂ + w).im := by simp [s]
          rw [this, abs_neg, him_abs]
        have hfe := (hFE_bd s hs_re1 hs_re2 (by rw [hs_im_abs]; exact him_2)).2
        have h1s : 1 - s = c₂ + w := by dsimp [s]; ring
        rw [h1s] at hfe
        have hps := hPoly_bd s hs_re1 (by rw [hs_im_abs]; exact him_2)
        have hpow1 : |s.im| ^ (s.re - 1 / 2) ≤ (2 * y) ^ (1 / 2 : ℝ) := by
          calc |s.im| ^ (s.re - 1 / 2) ≤ |s.im| ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by rw [hs_im_abs]; linarith) (by linarith)
            _ ≤ (2 * y) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by rw [hs_im_abs]; exact him_2y) (by norm_num)
        have hpow2 : |s.im| ^ A ≤ (2 * y) ^ A' := by
          calc |s.im| ^ A ≤ |s.im| ^ A' :=
                Real.rpow_le_rpow_of_exponent_le (by rw [hs_im_abs]; linarith) (le_max_left _ _)
            _ ≤ (2 * y) ^ A' :=
                Real.rpow_le_rpow (by positivity) (by rw [hs_im_abs]; exact him_2y) hA'
        have hprod_pow : (2 * y) ^ (1 / 2 : ℝ) * (2 * y) ^ A' = (2 * y) ^ (A' + 1 / 2) := by
          rw [← Real.rpow_add (by linarith), add_comm]
        calc ‖riemannZeta (c₂ + w)‖
            ≤ C_fe * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ := hfe
          _ ≤ C_fe * (2 * y) ^ (1 / 2 : ℝ) * (C_p * (2 * y) ^ A') := by
              have ha : C_fe * |s.im| ^ (s.re - 1 / 2) ≤ C_fe * (2 * y) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hpow1 hC_fe_pos.le
              have hb : ‖riemannZeta s‖ ≤ C_p * (2 * y) ^ A' :=
                hps.trans (mul_le_mul_of_nonneg_left hpow2 hCp_pos.le)
              exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
          _ = (C_fe * C_p) * ((2 * y) ^ (1 / 2 : ℝ) * (2 * y) ^ A') := by ring
          _ = (C_fe * C_p) * (2 * y) ^ (A' + 1 / 2) := by rw [hprod_pow]
          _ ≤ C_tot * (2 * y) ^ (A' + 1 / 2) := by
              dsimp [C_tot]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hCp_pos.le)
                (Real.rpow_nonneg (by linarith) _)
    have hZ_pos : 0 < ‖riemannZeta (c₂ + w)‖ := by
      rw [← hg_exp (c₂ + w) hcw, Complex.norm_exp]; exact Real.exp_pos _
    have hre_eq : (g (c₂ + w)).re = Real.log ‖riemannZeta (c₂ + w)‖ := by
      rw [← hg_exp (c₂ + w) hcw, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    calc Real.log ‖riemannZeta (c₂ + w)‖
        ≤ Real.log (C_tot * (2 * y) ^ (A' + 1 / 2)) := Real.log_le_log hZ_pos hZ_bound
      _ = Real.log C_tot + (A' + 1 / 2) * (Real.log 2 + Real.log y) := by
          have hlog2y : Real.log (2 * y) = Real.log 2 + Real.log y :=
            Real.log_mul (by norm_num) (by linarith)
          rw [Real.log_mul hC_tot_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.log_rpow (by linarith), hlog2y]
      _ ≤ max (Real.log C_tot) 0 + (A' + 1 / 2) * (2 * Real.log y) := by
          have hlog2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [le_max_left (Real.log C_tot) 0]
      _ ≤ K_M2 * Real.log y := by
          dsimp [K_M2]
          nlinarith [le_max_right (Real.log C_tot) 0]
  have hgc₂_le : ‖g c₂‖ ≤ C₁ * Real.log y := by
    rw [hgc₂]
    have h1 := hL_cl c₂ hc₂_cl1
    have h2 : (Real.log y) ^ θ₁ ≤ Real.log y := by
      calc (Real.log y) ^ θ₁ ≤ (Real.log y) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hθ₁_lt1.le
        _ = Real.log y := Real.rpow_one _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁_pos.le)
  have hsph_s₃ : ∀ z ∈ sphere c₂ s₃, ‖g z‖ ≤ K_B2 * Real.log y := by
    intro z hz
    have hshift_diff : DifferentiableOn ℂ (fun w => g (c₂ + w)) (ball (0 : ℂ) R₂) := by
      intro w hw
      have hcw : c₂ + w ∈ ball c₂ (49 / 100) :=
        ball_subset_ball (by norm_num [R₂]) (show c₂ + w ∈ ball c₂ R₂ by simpa [mem_ball, dist_eq_norm] using hw)
      exact ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        ((differentiableAt_const c₂).add differentiableAt_id)).differentiableWithinAt
    have hzc_norm : ‖z - c₂‖ = s₃ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hzc_mem : z - c₂ ∈ ball (0 : ℂ) R₂ := by
      rw [mem_ball_zero_iff, hzc_norm]; norm_num [s₃, R₂]
    have hB := Complex.borelCaratheodory hM₂_pos hshift_diff hre2_le (by norm_num [R₂]) hzc_mem
    have hcz : c₂ + (z - c₂) = z := by ring
    rw [hcz, add_zero, hzc_norm] at hB
    have hden_pos : 0 < R₂ - s₃ := by norm_num [R₂, s₃]
    have h2 : ‖g c₂‖ * (R₂ + s₃) / (R₂ - s₃) ≤ (C₁ * (R₂ + s₃) / (R₂ - s₃)) * Real.log y := by
      have hstep : ‖g c₂‖ * (R₂ + s₃) / (R₂ - s₃) ≤
          (C₁ * Real.log y) * (R₂ + s₃) / (R₂ - s₃) := by gcongr
      linarith [show (C₁ * Real.log y) * (R₂ + s₃) / (R₂ - s₃) =
          (C₁ * (R₂ + s₃) / (R₂ - s₃)) * Real.log y by ring]
    dsimp [K_B2, M₂] at hB ⊢
    have halg : 2 * (K_M2 * Real.log y) * s₃ / (R₂ - s₃) =
        2 * K_M2 * s₃ / (R₂ - s₃) * Real.log y := by ring
    linarith
  let w_L : ℂ := (49 / 100 : ℂ) + (y : ℂ) * I
  let w_R : ℂ := (51 / 100 : ℂ) + (y : ℂ) * I
  have hwL_sph : w_L ∈ sphere c₂ s₂ := by
    rw [mem_sphere, dist_eq_norm]
    have hsub : w_L - c₂ = ((-48 / 100 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [w_L, c₂]; norm_num
      · simp [w_L, c₂]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
    norm_num [s₂]
  have hwL_ball : w_L ∈ ball c₂ (49 / 100) := by
    have h1 : w_L ∈ closedBall c₂ s₂ := sphere_subset_closedBall hwL_sph
    exact closedBall_subset_ball (by norm_num [s₂]) h1
  have hbound : ∀ z ∈ sphere c₂ s₂, ‖g z‖ ≤ C₂ * (Real.log y) ^ β := by
    intro z hz
    have h3c := hadamard_three_circles (by norm_num [s₁]) (by norm_num [s₁, s₂])
      (by norm_num [s₂, s₃]) (by norm_num [s₃])
      (mul_pos hC₁_pos (Real.rpow_pos_of_pos hlog_pos _))
      (mul_pos hKB2_pos hlog_pos)
      hg_diff hsph_s₁ hsph_s₃ hz
    refine h3c.trans_eq ?_
    dsimp only [C₂, β, θ₂]
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hlog_pos.le _),
      Real.mul_rpow hKB2_pos.le hlog_pos.le,
      ← Real.rpow_mul hlog_pos.le]
    have hcombine : (Real.log y) ^ (θ₁ * (1 - Real.log (s₂ / s₁) / Real.log (s₃ / s₁))) *
        (Real.log y) ^ (Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) =
        (Real.log y) ^ (θ₁ * (1 - Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) +
          Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) :=
      (Real.rpow_add hlog_pos _ _).symm
    linear_combination (C₁ ^ (1 - Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) *
      K_B2 ^ (Real.log (s₂ / s₁) / Real.log (s₃ / s₁))) * hcombine
  have hg_wL_le := hbound w_L hwL_sph
  have hwR_cl : w_R ∈ closedBall c₂ s₂ := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : w_R - c₂ = ((-46 / 100 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [w_R, c₂]; norm_num
      · simp [w_R, c₂]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
    norm_num [s₂]
  have hwR_ball : w_R ∈ ball c₂ (49 / 100) := closedBall_subset_ball (by norm_num [s₂]) hwR_cl
  have hLwR_le := norm_le_on_closedBall_of_sphere (by norm_num [s₂])
    (by norm_num [s₂]) hg_diff hbound hwR_cl
  let s_star : ℂ := (51 / 100 : ℂ) - (y : ℂ) * I
  have hs_star_conj : s_star = starRingEnd ℂ w_R := by
    have h1 : s_star = ((51 / 100 : ℝ) : ℂ) - (y : ℂ) * I := by dsimp [s_star]; push_cast; rfl
    have h2 : w_R = ((51 / 100 : ℝ) : ℂ) + (y : ℂ) * I := by dsimp [w_R]; push_cast; rfl
    rw [h1, h2, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hs_star_one_sub : 1 - s_star = w_L := by
    apply Complex.ext
    · simp [s_star, w_L]; norm_num
    · simp [s_star, w_L]
  have hfe_lo := (hFE_bd s_star (by simp [s_star]; norm_num) (by simp [s_star]; norm_num)
    (by simp [s_star, abs_of_pos (by linarith : (0 : ℝ) < y)]; linarith)).1
  rw [hs_star_one_sub] at hfe_lo
  have hnorm_s_star : ‖riemannZeta s_star‖ = ‖riemannZeta w_R‖ := by
    rw [hs_star_conj, riemannZeta_conj, Complex.norm_conj]
  have hs_im_eq : |s_star.im| = y := by
    simp [s_star, abs_of_pos (by linarith : (0 : ℝ) < y)]
  have hs_re_eq : s_star.re - 1 / 2 = 1 / 100 := by simp [s_star]; norm_num
  rw [hnorm_s_star, hs_im_eq, hs_re_eq] at hfe_lo
  have hZwR_pos : 0 < ‖riemannZeta w_R‖ := by
    rw [← hg_exp w_R hwR_ball, Complex.norm_exp]; exact Real.exp_pos _
  have hZwL_pos : 0 < ‖riemannZeta w_L‖ := by
    rw [← hg_exp w_L hwL_ball, Complex.norm_exp]; exact Real.exp_pos _
  have hlog_ineq : Real.log c_fe + (1 / 100 : ℝ) * Real.log y + Real.log ‖riemannZeta w_R‖ ≤
      Real.log ‖riemannZeta w_L‖ := by
    have h1 := Real.log_le_log (by positivity) hfe_lo
    rw [Real.log_mul (by positivity) hZwR_pos.ne',
      Real.log_mul hc_fe_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at h1
    exact h1
  have hlog_wR_eq : Real.log ‖riemannZeta w_R‖ = (g w_R).re := by
    rw [← hg_exp w_R hwR_ball, Complex.norm_exp, Real.log_exp]
  have hlog_wL_eq : Real.log ‖riemannZeta w_L‖ = (g w_L).re := by
    rw [← hg_exp w_L hwL_ball, Complex.norm_exp, Real.log_exp]
  rw [hlog_wR_eq, hlog_wL_eq] at hlog_ineq
  have hre_wR_lo : -(C₂ * (Real.log y) ^ β) ≤ (g w_R).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (g w_R))).1
    linarith
  have hre_wL_hi : (g w_L).re ≤ C₂ * (Real.log y) ^ β :=
    (Complex.re_le_norm (g w_L)).trans hg_wL_le
  have hmain_ineq : (1 / 100 : ℝ) * Real.log y ≤
      C₂ * (Real.log y) ^ β + C₂ * (Real.log y) ^ β - Real.log c_fe := by
    linarith
  have hdiv_ineq : (1 / 100 : ℝ) ≤
      C₂ * (Real.log y) ^ (β - 1) + C₂ * (Real.log y) ^ (β - 1) - Real.log c_fe / Real.log y := by
    have h := div_le_div_of_nonneg_right hmain_ineq hlog_pos.le
    rw [mul_div_cancel_right₀ _ hlog_pos.ne'] at h
    refine h.trans_eq ?_
    have hr2 : (Real.log y) ^ β / Real.log y = (Real.log y) ^ (β - 1) := by
      rw [Real.rpow_sub hlog_pos, Real.rpow_one]
    rw [sub_div, add_div, mul_div_assoc, hr2]
  have hsmall := hY₁ y hyY₁
  rw [Real.dist_eq, sub_zero] at hsmall
  linarith [(abs_lt.mp hsmall).2]


end OMA.StripGap

theorem OMA.solution : OMA.R_oeis_a234800_R2.H2 := OMA.StripGap.inStrip
