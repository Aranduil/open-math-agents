/-
Reduction of `wp-birch-and-swinnerton-dyer-conjecture.R1.H4.R1.H2` (Strong BSD leading-term
formula for elliptic curves over number fields `K` with `2 < [K:ℚ]`) into three clean
Mordell-Weil rank regimes:
  - `H1` (rank 0): classical value formula `L 1 = Ω * #Sha * ∏ c_v / (√|D_K| * #E(K)_tors²)`
    with `meromorphicOrderAt`, `meromorphicTrailingCoeffAt`, basis, and `regulator` eliminated;
  - `H2` (rank 1): Gross-Zagier / Kolyvagin / Zhang first-derivative formula
    `deriv L 1 = Ω * ĥ(P₀) * #Sha * ∏ c_v / (√|D_K| * #E(K)_tors²)` with `regulator P = ĥ(P₀)`
    proved unconditionally via Tate's canonical-height convergence theorem;
  - `H3` (rank ≥ 2): classical Taylor-derivative formula `L^(r)(1) / r! = ...` with
    `meromorphicTrailingCoeffAt` and `meromorphicOrderAt` eliminated.

Author: Xavier Butler (with AI research assistance).
-/
import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H4_R1
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.Height.EllipticCurve

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H4_R1_H2_R1

open scoped Classical Topology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open WeierstrassCurve NumberField IsDedekindDomain Filter

private lemma meromorphic_clean_taylor {L : ℂ → ℂ} {r : ℕ}
    (hL : Meromorphic L) (hord : meromorphicOrderAt L 1 = (r : ℕ)) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ (∀ z : ℂ, z ≠ 1 → g z = L z) ∧
      AnalyticAt ℂ g 1 ∧
      (∀ j < r, iteratedDeriv j g 1 = 0) ∧
      iteratedDeriv r g 1 ≠ 0 ∧
      iteratedDeriv r g 1 / (r.factorial : ℂ) = meromorphicTrailingCoeffAt L 1 := by
  have hordZ : meromorphicOrderAt L 1 = ((r : ℤ) : WithTop ℤ) := by simpa using hord
  obtain ⟨h, hh_anal, hh1_ne, hL_eq⟩ := (meromorphicOrderAt_eq_int_iff (hL 1)).mp hordZ
  let g : ℂ → ℂ := fun z => if z = 1 then (if r = 0 then h 1 else 0) else L z
  have hg_ne1 : ∀ z : ℂ, z ≠ 1 → g z = L z := fun z hz => if_neg hz
  have hg_nhds1 : g =ᶠ[𝓝 1] fun z => (z - 1) ^ r * h z := by
    filter_upwards [eventually_nhdsWithin_iff.mp hL_eq] with z hz
    by_cases hz1 : z = 1
    · subst hz1
      simp only [g, ite_true, sub_self]
      cases r with
      | zero => simp
      | succ k => simp
    · rw [hg_ne1 z hz1, hz hz1, zpow_natCast, smul_eq_mul]
  have hpow_anal : AnalyticAt ℂ (fun z : ℂ => (z - 1) ^ r) 1 :=
    (analyticAt_id.sub analyticAt_const).pow r
  have hg_anal : AnalyticAt ℂ g 1 := (hpow_anal.mul hh_anal).congr hg_nhds1.symm
  have hg_mero : Meromorphic g := by
    intro z
    by_cases hz1 : z = 1
    · subst hz1; exact hg_anal.meromorphicAt
    · have heq : L =ᶠ[𝓝[≠] z] g := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz1)] with w hw
        exact (hg_ne1 w hw).symm
      exact (MeromorphicAt.meromorphicAt_congr heq).mp (hL z)
  have hcoeff : meromorphicTrailingCoeffAt L 1 = h 1 :=
    hh_anal.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hh1_ne hL_eq
  have hpow_deriv : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ => (z - 1) ^ r) 1 =
      if i = r then (r.factorial : ℂ) else 0 := fun i => by
    have hshift := congrFun (iteratedDeriv_comp_sub_const i (fun z : ℂ => z ^ r) (1 : ℂ)) 1
    rw [hshift, sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  have hderiv_le : ∀ j : ℕ, j ≤ r →
      iteratedDeriv j g 1 = if j = r then (r.factorial : ℂ) * h 1 else 0 := by
    intro j hj
    rw [hg_nhds1.iteratedDeriv_eq j,
      iteratedDeriv_fun_mul (hpow_anal.contDiffAt.of_le le_top)
        (hh_anal.contDiffAt.of_le le_top)]
    by_cases hjr : j = r
    · subst hjr
      rw [if_pos rfl, Finset.sum_eq_single j]
      · simp [hpow_deriv]
      · intro i hi hne
        rw [hpow_deriv i, if_neg hne, mul_zero, zero_mul]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self j))
    · rw [if_neg hjr]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hir : i ≠ r := by
        have := Finset.mem_range.mp hi; omega
      rw [hpow_deriv i, if_neg hir, mul_zero, zero_mul]
  have hlt : ∀ j < r, iteratedDeriv j g 1 = 0 := fun j hj => by
    rw [hderiv_le j hj.le, if_neg hj.ne]
  have htop : iteratedDeriv r g 1 = (r.factorial : ℂ) * h 1 := by
    rw [hderiv_le r le_rfl, if_pos rfl]
  have hfac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  refine ⟨g, hg_mero, hg_ne1, hg_anal, hlt, ?_, ?_⟩
  · rw [htop]; exact mul_ne_zero hfac_ne hh1_ne
  · rw [htop, hcoeff, mul_div_cancel_left₀ _ hfac_ne]

private lemma logHeight_append_zero {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (a b : K) : Height.logHeight ![a, b, 0] = Height.logHeight ![a, b] := by
  simp only [Height.logHeight_eq_log_mulHeight]
  congr 1
  by_cases hab : ![a, b] = (0 : Fin 2 → K)
  · have ha : a = 0 := congrFun hab 0
    have hb : b = 0 := congrFun hab 1
    have h0 : ![a, b, 0] = (0 : Fin 3 → K) := by
      ext i; fin_cases i <;> simp [ha, hb]
    rw [hab, h0, Height.mulHeight_zero, Height.mulHeight_zero]
  · have hab0 : ![a, b, 0] ≠ (0 : Fin 3 → K) := by
      intro h0; apply hab; ext i; fin_cases i
      · exact congrFun h0 0
      · exact congrFun h0 1
    have H : ∀ v : AbsoluteValue K ℝ,
        (⨆ i : Fin 3, v (![a, b, 0] i)) = ⨆ i : Fin 2, v (![a, b] i) := fun v => by
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        fin_cases i
        · exact le_ciSup (f := fun j : Fin 2 => v (![a, b] j)) (Finite.bddAbove_range _) 0
        · exact le_ciSup (f := fun j : Fin 2 => v (![a, b] j)) (Finite.bddAbove_range _) 1
        · change v 0 ≤ _
          rw [map_zero]
          exact (v.nonneg a).trans
            (le_ciSup (f := fun j : Fin 2 => v (![a, b] j)) (Finite.bddAbove_range _) 0)
      · refine ciSup_le fun i => ?_
        fin_cases i
        · exact le_ciSup (f := fun j : Fin 3 => v (![a, b, 0] j)) (Finite.bddAbove_range _) 0
        · exact le_ciSup (f := fun j : Fin 3 => v (![a, b, 0] j)) (Finite.bddAbove_range _) 1
    simp only [Height.mulHeight_eq hab0, Height.mulHeight_eq hab, H]

private lemma xHeight_two_nsmul_eq_addSubMap {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve.Affine K} [E.IsElliptic] {x y : K} (h : E.Nonsingular x y) :
    xHeight (2 • WeierstrassCurve.Affine.Point.some x y h) =
      Height.logHeight (fun i => (WeierstrassCurve.addSubMap E i).eval ![x ^ 2, 2 * x, 1]) := by
  let N : K := x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈
  let D : K := (2 * y + E.a₁ * x + E.a₃) ^ 2
  have heq : y ^ 2 + E.a₁ * x * y + E.a₃ * y -
      (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) = 0 :=
    (WeierstrassCurve.Affine.equation_iff' x y).mp h.1
  have hD_eq : 2 * (2 * x) * x ^ 2 + E.b₂ * x ^ 2 * 1 + E.b₄ * (2 * x) * 1 + E.b₆ * 1 ^ 2 = D := by
    dsimp only [D]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * heq
  have hvec : (fun i => (WeierstrassCurve.addSubMap E i).eval ![x ^ 2, 2 * x, 1]) = ![N, D, 0] := by
    ext i
    fin_cases i
    · simp [WeierstrassCurve.addSubMap, N]; ring
    · simp [WeierstrassCurve.addSubMap]; linear_combination hD_eq
    · simp [WeierstrassCurve.addSubMap]; ring
  rw [hvec, logHeight_append_zero, ← Height.logHeight₁_div_eq_logHeight, two_nsmul]
  by_cases hy : y = E.negY x y
  · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy]
    have hD0 : D = 0 := by
      dsimp only [D]
      have hlin : 2 * y + E.a₁ * x + E.a₃ = 0 := by
        rw [WeierstrassCurve.Affine.negY] at hy; linear_combination hy
      rw [hlin, zero_pow (by norm_num)]
    rw [hD0, div_zero, Height.logHeight₁_zero]; rfl
  · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    change Height.logHeight₁ (E.addX x x (E.slope x x y y)) = Height.logHeight₁ (N / D)
    congr 1
    have hdenom : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := by
      intro h0; apply hy; rw [WeierstrassCurve.Affine.negY]; linear_combination h0
    have hD_ne : D ≠ 0 := pow_ne_zero 2 hdenom
    have hslope : E.slope x x y y = (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) /
        (2 * y + E.a₁ * x + E.a₃) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hy,
        WeierstrassCurve.Affine.evalEval_polynomialX,
        WeierstrassCurve.Affine.evalEval_polynomialY]
      congr 1; ring
    rw [WeierstrassCurve.Affine.addX, hslope, eq_div_iff hD_ne]
    dsimp only [N, D]
    have h1 : ((3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃)) ^ 2 *
        (2 * y + E.a₁ * x + E.a₃) ^ 2 = (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdenom)]
    have h2 : (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃) *
        (2 * y + E.a₁ * x + E.a₃) ^ 2 =
        (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) * (2 * y + E.a₁ * x + E.a₃) := by
      rw [sq (2 * y + E.a₁ * x + E.a₃), ← mul_assoc, div_mul_cancel₀ _ hdenom]
    simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination h1 + E.a₁ * h2 - (E.a₁ ^ 2 + 4 * E.a₂ + 8 * x) * heq

private lemma exists_xHeight_doubling_bound {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : E.Point, |xHeight (2 • P) - 4 * xHeight P| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le E
  let q : Fin 3 → MvPolynomial (Fin 2) K :=
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 1 ^ 2]
  have hq_hom : ∀ i : Fin 3, (q i).IsHomogeneous 2 := by
    intro i; fin_cases i
    · exact MvPolynomial.isHomogeneous_X_pow ..
    · exact (MvPolynomial.isHomogeneous_C_mul_X ..).mul (MvPolynomial.isHomogeneous_X ..)
    · exact MvPolynomial.isHomogeneous_X_pow ..
  obtain ⟨C₂, hC₂⟩ := Height.logHeight_eval_le' hq_hom
  refine ⟨max 0 (C₁ + 2 * max 0 C₂), le_max_left _ _, fun P => ?_⟩
  cases P with
  | zero =>
    have h0 : (2 • (WeierstrassCurve.Affine.Point.zero : E.Point)) = .zero := by
      change (2 • (0 : E.Point)) = 0; simp
    rw [h0]; simp [xHeight]
  | some x y h =>
    rw [xHeight_two_nsmul_eq_addSubMap h]
    have hstep1 := hC₁ ![x ^ 2, 2 * x, 1]
    have hlow : 2 * xHeight (WeierstrassCurve.Affine.Point.some x y h) ≤
        Height.logHeight ![x ^ 2, 2 * x, 1] := by
      change 2 * Height.logHeight₁ x ≤ Height.logHeight ![x ^ 2, 2 * x, 1]
      have h1 : (2 : ℝ) * Height.logHeight₁ x = Height.logHeight₁ (x ^ 2) := by
        simpa using (Height.logHeight₁_pow x 2).symm
      rw [h1, Height.logHeight₁_eq_logHeight]
      have hcomp : ![x ^ 2, 1] = ![x ^ 2, 2 * x, 1] ∘ (![0, 2] : Fin 2 → Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [hcomp]
      exact Height.logHeight_comp_le ![0, 2] ![x ^ 2, 2 * x, 1]
    have hup : Height.logHeight ![x ^ 2, 2 * x, 1] ≤
        2 * xHeight (WeierstrassCurve.Affine.Point.some x y h) + C₂ := by
      have heval : (fun i => (q i).eval ![x, 1]) = ![x ^ 2, 2 * x, 1] := by
        ext i; fin_cases i <;> simp [q]
      have hle := hC₂ ![x, 1]
      rw [heval, ← Height.logHeight₁_eq_logHeight] at hle
      change Height.logHeight ![x ^ 2, 2 * x, 1] ≤ 2 * Height.logHeight₁ x + C₂
      push_cast at hle
      linarith
    have hmid : |Height.logHeight ![x ^ 2, 2 * x, 1] -
        2 * xHeight (WeierstrassCurve.Affine.Point.some x y h)| ≤ max 0 C₂ := by
      rw [abs_le]; constructor <;> linarith [le_max_left (0 : ℝ) C₂, le_max_right (0 : ℝ) C₂]
    calc |Height.logHeight (fun i => (WeierstrassCurve.addSubMap E i).eval ![x ^ 2, 2 * x, 1]) -
            4 * xHeight (WeierstrassCurve.Affine.Point.some x y h)|
        = |(Height.logHeight (fun i => (WeierstrassCurve.addSubMap E i).eval ![x ^ 2, 2 * x, 1]) -
              2 * Height.logHeight ![x ^ 2, 2 * x, 1]) +
            2 * (Height.logHeight ![x ^ 2, 2 * x, 1] -
              2 * xHeight (WeierstrassCurve.Affine.Point.some x y h))| := by ring_nf
      _ ≤ |Height.logHeight (fun i => (WeierstrassCurve.addSubMap E i).eval ![x ^ 2, 2 * x, 1]) -
              2 * Height.logHeight ![x ^ 2, 2 * x, 1]| +
          |2 * (Height.logHeight ![x ^ 2, 2 * x, 1] -
              2 * xHeight (WeierstrassCurve.Affine.Point.some x y h))| := abs_add_le _ _
      _ ≤ C₁ + 2 * max 0 C₂ := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
      _ ≤ max 0 (C₁ + 2 * max 0 C₂) := le_max_right _ _

private lemma canonicalHeight_tendsto {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve.Affine K} [E.IsElliptic] (P : E.Point) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => xHeight (2 ^ n • P) / 4 ^ n) atTop (𝓝 l) := by
  obtain ⟨C, hC0, hC⟩ := exists_xHeight_doubling_bound E
  let a : ℕ → ℝ := fun n => xHeight (2 ^ n • P) / 4 ^ n
  have hstep : ∀ n : ℕ, dist (a n) (a (n + 1)) ≤ (C / 4) * (1 / 4 : ℝ) ^ n := fun n => by
    rw [Real.dist_eq, abs_sub_comm]
    dsimp only [a]
    have hpow : 2 ^ (n + 1) • P = 2 • (2 ^ n • P) := by
      rw [pow_succ, mul_nsmul]
    have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
    have hdiff : xHeight (2 ^ (n + 1) • P) / 4 ^ (n + 1) - xHeight (2 ^ n • P) / 4 ^ n =
        (xHeight (2 • (2 ^ n • P)) - 4 * xHeight (2 ^ n • P)) / 4 ^ (n + 1) := by
      rw [hpow, h4]; field_simp
    rw [hdiff, abs_div, abs_of_pos h4pos]
    have hle := div_le_div_of_nonneg_right (hC (2 ^ n • P)) h4pos.le
    calc |xHeight (2 • (2 ^ n • P)) - 4 * xHeight (2 ^ n • P)| / 4 ^ (n + 1)
        ≤ C / 4 ^ (n + 1) := hle
      _ = (C / 4) * (1 / 4 : ℝ) ^ n := by rw [h4, one_div, inv_pow]; ring
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) hstep)

private lemma canonicalHeight_nonneg {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve.Affine K} [E.IsElliptic] (P : E.Point) :
    0 ≤ canonicalHeight P := by
  obtain ⟨l, hl⟩ := canonicalHeight_tendsto P
  rw [canonicalHeight, hl.limUnder_eq]
  refine ge_of_tendsto' hl fun n => div_nonneg ?_ (by positivity)
  cases (2 ^ n • P) with
  | zero => simp [xHeight]
  | some x y h => exact Height.zero_le_logHeight₁ x

private lemma canonicalHeight_add_self {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve.Affine K} [E.IsElliptic] (P : E.Point) :
    canonicalHeight (P + P) = 4 * canonicalHeight P := by
  obtain ⟨l, hl⟩ := canonicalHeight_tendsto P
  have hl1 : Tendsto (fun n : ℕ => xHeight (2 ^ (n + 1) • P) / 4 ^ (n + 1)) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr hl
  have hl4 : Tendsto (fun n : ℕ => 4 * (xHeight (2 ^ (n + 1) • P) / 4 ^ (n + 1)))
      atTop (𝓝 (4 * l)) := hl1.const_mul 4
  have hfun : (fun n : ℕ => xHeight (2 ^ n • (P + P)) / 4 ^ n) =
      fun n : ℕ => 4 * (xHeight (2 ^ (n + 1) • P) / 4 ^ (n + 1)) := by
    funext n
    have hpt : 2 ^ n • (P + P) = 2 ^ (n + 1) • P := by
      rw [← two_nsmul, ← mul_nsmul, pow_succ']
    rw [hpt, pow_succ']
    field_simp; ring
  rw [canonicalHeight, canonicalHeight, hfun, hl4.limUnder_eq, hl.limUnder_eq]

private lemma regulator_fin_zero {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve.Affine K} (P : Fin 0 → E.Point) :
    regulator P = 1 := by
  change |Matrix.det (Matrix.of fun i j : Fin 0 =>
    (canonicalHeight (P i + P j) - canonicalHeight (P i) - canonicalHeight (P j)) / 2)| = 1
  rw [Matrix.det_isEmpty, abs_one]

private lemma regulator_fin_one {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve.Affine K} [E.IsElliptic] (P : Fin 1 → E.Point) :
    regulator P = canonicalHeight (P 0) := by
  change |Matrix.det (Matrix.of fun i j : Fin 1 =>
    (canonicalHeight (P i + P j) - canonicalHeight (P i) - canonicalHeight (P j)) / 2)| =
    canonicalHeight (P 0)
  rw [Matrix.det_fin_one, Matrix.of_apply, canonicalHeight_add_self]
  have hval : (4 * canonicalHeight (P 0) - canonicalHeight (P 0) - canonicalHeight (P 0)) / 2 =
      canonicalHeight (P 0) := by ring
  rw [hval, abs_of_nonneg (canonicalHeight_nonneg (P 0))]

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), 2 < Module.finrank ℚ K → Module.finrank ℤ E.Point = 0 →
    Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    AnalyticAt ℂ L 1 → L 1 ≠ 0 →
    L 1 = ((period E * Nat.card (sha E) * tamagawaProduct E.toProjective /
      (Real.sqrt |(discr K : ℝ)| * (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), 2 < Module.finrank ℚ K → Module.finrank ℤ E.Point = 1 →
    Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    AnalyticAt ℂ L 1 → L 1 = 0 → deriv L 1 ≠ 0 →
    ∀ (b : Module.Basis (Fin 1) ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)) (P₀ : E.Point),
      (Submodule.torsion ℤ E.Point).mkQ P₀ = b 0 →
      deriv L 1 = ((period E * canonicalHeight P₀ * Nat.card (sha E) *
        tamagawaProduct E.toProjective /
        (Real.sqrt |(discr K : ℝ)| * (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), 2 < Module.finrank ℚ K → 2 ≤ Module.finrank ℤ E.Point →
    Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    AnalyticAt ℂ L 1 → (∀ j < Module.finrank ℤ E.Point, iteratedDeriv j L 1 = 0) →
    iteratedDeriv (Module.finrank ℤ E.Point) L 1 ≠ 0 →
    ∀ (b : Module.Basis (Fin (Module.finrank ℤ E.Point)) ℤ
        (E.Point ⧸ Submodule.torsion ℤ E.Point))
      (P : Fin (Module.finrank ℤ E.Point) → E.Point),
      (∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i) →
      iteratedDeriv (Module.finrank ℤ E.Point) L 1 / ((Module.finrank ℤ E.Point).factorial : ℂ) =
        ((period E * regulator P * Nat.card (sha E) * tamagawaProduct E.toProjective /
          (Real.sqrt |(discr K : ℝ)| * (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H4_R1.H2 := by
  intro h1 h2 h3 K _ _ E _ L hdeg hL hL_eq hord b P hbP
  obtain ⟨g, hg_mero, hg_ne1, hg_anal, hg_lt, hg_ne, hg_coeff⟩ :=
    meromorphic_clean_taylor hL hord
  have hg_LSeries : ∀ s : ℂ, 3 / 2 < s.re → g s = E.LSeries s := fun s hs => by
    have hs1 : s ≠ 1 := by intro h0; rw [h0, Complex.one_re] at hs; linarith
    rw [hg_ne1 s hs1, hL_eq s hs]
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · have hg1_ne : g 1 ≠ 0 := by simpa [hr0] using hg_ne
    have hg1_coeff : meromorphicTrailingCoeffAt L 1 = g 1 := by
      simpa [hr0] using hg_coeff.symm
    have hreg : regulator P = 1 := by
      generalize Module.finrank ℤ E.Point = r at hr0 b P hbP
      subst hr0
      exact regulator_fin_zero P
    rw [hg1_coeff, hreg, mul_one]
    exact h1 K E g hdeg hr0 hg_mero hg_LSeries hg_anal hg1_ne
  · by_cases hr1 : Module.finrank ℤ E.Point = 1
    · have hg1_zero : g 1 = 0 := by
        simpa using hg_lt 0 (by omega)
      have hg'_ne : deriv g 1 ≠ 0 := by
        simpa [hr1, iteratedDeriv_one] using hg_ne
      have hg'_coeff : meromorphicTrailingCoeffAt L 1 = deriv g 1 := by
        simpa [hr1, iteratedDeriv_one] using hg_coeff.symm
      rw [hg'_coeff]
      generalize hr_eq : Module.finrank ℤ E.Point = r at hr1 b P hbP
      subst hr1
      rw [regulator_fin_one P]
      exact h2 K E g hdeg hr_eq hg_mero hg_LSeries hg_anal hg1_zero hg'_ne b (P 0) (hbP 0)
    · have hr2 : 2 ≤ Module.finrank ℤ E.Point := by omega
      rw [← hg_coeff]
      exact h3 K E g hdeg hr2 hg_mero hg_LSeries hg_anal hg_lt hg_ne b P hbP

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H4_R1_H2_R1
