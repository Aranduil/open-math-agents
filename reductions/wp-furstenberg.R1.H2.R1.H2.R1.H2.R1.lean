import OMAReductions.R_wp_furstenberg_R1_H2_R1_H2_R1
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.Extension

/-
Harmonic-ergodic reduction of `wp-furstenberg.R1.H2.R1.H2.R1.H2`
(strictly jointly ergodic singular branch with vanishing fundamental
Fourier mode `c₁(μ) = 0` and higher `{2, 3}`-coprime harmonic `k > 1` in Furstenberg's ×2 ×3 conjecture).

Author: Xavier Butler (with AI research assistance).

Unconditionally proves:
1. Two-dimensional von Neumann Mean Ergodic Theorem on `Lp ℝ 2 ν` for the
   commuting Koopman isometries `(U₂, U₃)` of `(mulBy 2, mulBy 3)`: for every
   jointly ergodic `(×2, ×3)`-invariant probability measure `ν` and continuous
   `f : C(Circle1, ℝ)`, the 2D Cesàro averages
   `A_N f(x) = N⁻² ∑_{i < N} ∑_{j < N} f((mulBy 2)^[i] ((mulBy 3)^[j] x))`
   converge in `L²(ν)` to the constant `∫ f dν`.
2. Exact Joint-Ergodic Dichotomy (`eq_or_mutuallySingular_of_joint_ergodic`):
   any two jointly ergodic `(×2, ×3)`-invariant probability measures `μ, ν` on
   `AddCircle (1 : ℝ)` satisfy `μ = ν ∨ μ ⟂ₘ ν` (extracting an a.e.-convergent
   subsequence from `L²(ν)` convergence, transporting a.e. convergence along
   `Measure.AbsolutelyContinuous μ ν`, applying dominated convergence, and invoking Riesz-Markov uniqueness).
3. Reflection Symmetry Dichotomy without individual ergodicity: for `μ⁻ := Measure.map Neg.neg μ`,
   either `μ = μ⁻` (forcing purely real Fourier spectrum `∀ n : ℤ, (∫ fourier n x ∂μ).im = 0`)
   or `μ ⟂ₘ μ⁻`.
4. Exact strict nontrivial `×2`-invariant and `×3`-invariant measurable partitions
   extracted from `¬ Ergodic (mulBy 2) μ` and `¬ Ergodic (mulBy 3) μ`, plus the
   quantitative Gram-antichain syndetic lacunary correlation obstruction along `k * (3^d - 2^d)`.

Splits the remaining `c₁(μ) = 0, k > 1` strictly jointly ergodic singular core cleanly into:
- `H1`: reflection-symmetric (`Measure.map Neg.neg μ = μ`, purely real Fourier spectrum),
- `H2`: reflection-singular (`μ ⟂ₘ Measure.map Neg.neg μ`).
-/

namespace OMA.R_wp_furstenberg_R1_H2_R1_H2_R1_H2_R1

noncomputable section

open MeasureTheory Set Filter Finset ComplexConjugate OMA.S_wp_furstenberg

private lemma fourier_mulBy (r : ℕ) (n : ℤ) (x : Circle1) :
    fourier (T := (1 : ℝ)) n (mulBy r x) = fourier (T := (1 : ℝ)) ((r : ℤ) * n) x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    have hmul : mulBy r (t : Circle1) = ((r : ℝ) * t : Circle1) := by
      simp only [mulBy, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hmul, fourier_coe_apply, fourier_coe_apply]
    congr 1
    push_cast
    ring

private lemma integral_fourier_mulBy {μ : Measure Circle1} {r : ℕ}
    (hr : MeasurePreserving (mulBy r) μ μ) (n : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) ((r : ℤ) * n) x ∂μ := by
  have hcont : Continuous (fun x : Circle1 => fourier (T := (1 : ℝ)) n x) := (fourier n).continuous
  have h1 : (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) n (mulBy r x) ∂μ := by
    conv_lhs => rw [← hr.map_eq]
    exact integral_map hr.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [h1]
  congr 1
  ext x
  exact fourier_mulBy r n x

private lemma strip_pow (μ : Measure Circle1) {r : ℕ}
    (hr : MeasurePreserving (mulBy r) μ μ) (k : ℤ) (a : ℕ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (k * (r : ℤ) ^ a) x ∂μ) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) k x ∂μ := by
  induction a with
  | zero => simp
  | succ a ih =>
    have heq : k * (r : ℤ) ^ (a + 1) = (r : ℤ) * (k * (r : ℤ) ^ a) := by
      rw [pow_succ]
      ring
    rw [heq, ← integral_fourier_mulBy hr, ih]

private lemma strip_both (μ : Measure Circle1)
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (k : ℤ) (a b : ℕ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (k * 2 ^ a * 3 ^ b) x ∂μ) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) k x ∂μ := by
  exact (strip_pow μ h₃ (k * 2 ^ a) b).trans (strip_pow μ h₂ k a)

private lemma integral_fourier_neg (μ : Measure Circle1) (n : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (-n) x ∂μ) =
      starRingEnd ℂ (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) := by
  have hpt : (fun x : Circle1 => fourier (T := (1 : ℝ)) (-n) x) =
      fun x => starRingEnd ℂ (fourier (T := (1 : ℝ)) n x) := by
    ext x
    simp only [fourier_neg]
  rw [hpt, integral_conj]

private lemma separated_set (P : ℕ → Prop)
    (gaps : ∀ L : ℕ, ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L → P d)
    (m : ℕ) : ∃ S : Finset ℕ, S.card = m ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → P (j - i) := by
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, h⟩ := ih
    let B := S.sup id
    have bd (i : ℕ) (hi : i ∈ S) : i ≤ B := le_sup (f := id) hi
    obtain ⟨a, ha⟩ := gaps (B + 1)
    let x := a + (B + 1)
    have hx : x ∉ S := fun hi => by have := bd x hi; unfold x at *; omega
    refine ⟨insert x S, by rw [card_insert_of_notMem hx, hS], ?_⟩
    intro i hi j hj hij
    have hj' : j ≤ x := by
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · have := bd j hj; unfold x; omega
    have hi' := (mem_insert.mp hi).resolve_left (ne_of_lt (hij.trans_le hj'))
    rcases mem_insert.mp hj with rfl | hj
    · have := bd i hi'
      apply ha <;> unfold x <;> omega
    · exact h i hi' j hj hij

private lemma square_mean_bound (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (g : Circle1 → ℂ) (hg : Continuous g) :
    ‖∫ x, g x ∂μ‖ ^ 2 ≤ (∫ x, g x * conj (g x) ∂μ).re := by
  let c := ‖∫ x, g x ∂μ‖
  have h := hg.norm.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hsq : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (hg.norm.pow 2).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hi := integral_mono (h.const_mul (2 * c)) (hsq.add (integrable_const (c ^ 2)))
    (show (fun x => 2 * c * ‖g x‖) ≤ (fun x => ‖g x‖ ^ 2) + (fun _ => c ^ 2) from
      fun x => by change 2 * c * ‖g x‖ ≤ ‖g x‖ ^ 2 + c ^ 2; nlinarith [sq_nonneg (c - ‖g x‖)])
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hsq (integrable_const _), integral_const] at hi
  have hk : c ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm _
  simp only [probReal_univ, one_smul] at hi
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal, Complex.ofReal_re]
  change c ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ c by unfold c; positivity)]

private lemma gram_bound (μ : Measure Circle1) [IsProbabilityMeasure μ] (S : Finset ℕ)
    (f : ℕ → ℤ) (z : ℂ)
    (hz : ∀ i ∈ S, (∫ x, fourier (T := (1 : ℝ)) (f i) x ∂μ) = z)
    (ε : ℝ) (he : 0 ≤ ε)
    (ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (∫ x, fourier (T := (1 : ℝ)) (f i - f j) x ∂μ).re ≤ ε) :
    (S.card : ℝ) ^ 2 * ‖z‖ ^ 2 ≤ S.card * (1 + S.card * ε) := by
  let g := fun x : Circle1 => ∑ i ∈ S, fourier (T := (1 : ℝ)) (f i) x
  have hint (k : ℤ) : Integrable (fourier (T := (1 : ℝ)) k) μ :=
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := square_mean_bound μ g (by unfold g; fun_prop)
  have mean : (∫ x, g x ∂μ) = (S.card : ℂ) * z := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hint (f i)), sum_congr rfl hz]
    simp
  have prod (x : Circle1) : g x * conj (g x) =
      ∑ i ∈ S, ∑ j ∈ S, fourier (T := (1 : ℝ)) (f i - f j) x := by
    simp only [g, map_sum, sum_mul, mul_sum, sub_eq_add_neg, fourier_add, fourier_neg]
    rw [sum_comm]
  rw [mean, norm_mul, Complex.norm_natCast, mul_pow] at h
  apply h.trans
  simp_rw [prod]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint (f i - f j))),
    Complex.re_sum]
  apply le_trans _ (show (∑ _i ∈ S, (1 + (S.card : ℝ) * ε)) ≤ _ by simp; exact le_of_eq (by ring))
  apply sum_le_sum
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hint (f i - f j)), Complex.re_sum]
  calc
    _ ≤ ∑ j ∈ S, ((if i = j then (1 : ℝ) else 0) + ε) := by
      apply sum_le_sum
      intro j hj
      by_cases e : i = j
      · subst j
        simp [he]
      · simpa [e] using ho i hi j hj e
    _ = _ := by simp [sum_add_distrib, hi]

private lemma syndetic_lacunary_of_fourier_ne_zero (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (k : ℤ) (ε : ℝ) (he : 0 ≤ ε)
    (hlt : ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) k x ∂μ‖ ^ 2) :
    ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
      ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) (k * (3 ^ d - 2 ^ d)) x ∂μ).re := by
  by_contra hno
  push Not at hno
  let w := ‖∫ x : Circle1, fourier (T := (1 : ℝ)) k x ∂μ‖ ^ 2
  have hw : 0 < w - ε := sub_pos.mpr hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (w - ε))
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
  obtain ⟨S, hS, hg'⟩ := separated_set _ hno m
  let B := S.sup id
  let f := fun i : ℕ => k * 2 ^ (B - i) * 3 ^ i
  have ht (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hij : j < i) :
      (∫ x, fourier (T := (1 : ℝ)) (f i - f j) x ∂μ).re ≤ ε := by
    have hb : i ≤ B := le_sup (f := id) hi
    have eq : f i - f j = k * (3 ^ (i - j) - 2 ^ (i - j)) * 2 ^ (B - i) * 3 ^ j := by
      unfold f
      rw [show B - j = i - j + (B - i) by omega, pow_add,
        show (3 : ℤ) ^ i = 3 ^ (i - j) * 3 ^ j by rw [← pow_add, Nat.sub_add_cancel hij.le]]
      ring
    rw [eq, strip_both μ h₂ h₃]
    exact hg' j hj i hi hij
  have ho (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (hne : i ≠ j) :
      (∫ x, fourier (T := (1 : ℝ)) (f i - f j) x ∂μ).re ≤ ε := by
    rcases lt_or_gt_of_ne hne with l | l
    · rw [← neg_sub (f j) (f i)]
      simp only [fourier_neg, integral_conj, Complex.conj_re]
      exact ht j hj i hi l
    · exact ht i hi j hj l
  have q := gram_bound μ S f _ (fun i _ => strip_both μ h₂ h₃ k (B - i) i) ε he ho
  rw [hS] at q
  have hlt2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hw).mp hm) hm0
  change (m : ℝ) ^ 2 * w ≤ _ at q
  linarith

private lemma neg_comm_mulBy (r : ℕ) (x : Circle1) :
    mulBy r (-x) = -(mulBy r x) := by
  simp only [mulBy, smul_neg]

private lemma mulBy_comm : Function.Commute (mulBy 2) (mulBy 3) := fun x => by
  simp only [mulBy, smul_smul]
  rfl

private lemma cesaro2D_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U₂ U₃ : H →ₗᵢ[ℝ] H) (N : ℕ) (x : H) :
    ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)‖ ≤
      ‖x‖ := by
  by_cases hN : N = 0
  · subst hN
    simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hiter : ∀ (U : H →ₗᵢ[ℝ] H) (m : ℕ) (y : H), ‖U^[m] y‖ = ‖y‖ := by
    intro U m
    induction m with
    | zero => intro y; rfl
    | succ m ih => intro y; rw [Function.iterate_succ_apply', U.norm_map, ih]
  have hsum : ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)‖ ≤
      (N : ℝ) ^ 2 * ‖x‖ := by
    calc
      ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)‖
          ≤ ∑ i ∈ Finset.range N, ‖∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range N, ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc
          ‖∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)‖
              ≤ ∑ j ∈ Finset.range N, ‖U₂^[i] (U₃^[j] x)‖ := norm_sum_le _ _
          _ = ∑ _j ∈ Finset.range N, ‖x‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hiter U₂ i, hiter U₃ j]
      _ = (N : ℝ) ^ 2 * ‖x‖ := by
        simp [sq, mul_assoc]
  calc
    ((N : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)‖
        ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * ‖x‖) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖x‖ := by field_simp [hNpos.ne']

private lemma cesaro2D_add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U₂ U₃ : H →ₗᵢ[ℝ] H) (N : ℕ) (x y : H) :
    (((N : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (x + y)) =
      ((((N : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)) +
      ((((N : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] y)) := by
  have hadd : ∀ (U : H →ₗᵢ[ℝ] H) (m : ℕ) (a b : H), U^[m] (a + b) = U^[m] a + U^[m] b := by
    intro U m
    induction m with
    | zero => intro a b; rfl
    | succ m ih => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]
  simp_rw [hadd U₃, hadd U₂, Finset.sum_add_distrib, smul_add]

private lemma cesaro2D_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U₂ U₃ : H →ₗᵢ[ℝ] H) (N : ℕ) (c : ℝ) (x : H) :
    (((N : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (c • x)) =
      c • ((((N : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] x)) := by
  have hsmul : ∀ (U : H →ₗᵢ[ℝ] H) (m : ℕ) (a : H), U^[m] (c • a) = c • U^[m] a := by
    intro U m
    induction m with
    | zero => intro a; rfl
    | succ m ih => intro a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_smul]
  simp_rw [hsmul U₃, hsmul U₂, ← Finset.smul_sum]
  rw [smul_comm]

private lemma cesaro2D_tendsto_coboundary_left {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U₂ U₃ : H →ₗᵢ[ℝ] H) (hcomm : ∀ z : H, U₂ (U₃ z) = U₃ (U₂ z)) (y : H) :
    Filter.Tendsto
      (fun N : ℕ => (((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y)))
      Filter.atTop (nhds 0) := by
  have hiter_norm : ∀ (U : H →ₗᵢ[ℝ] H) (m : ℕ) (z : H), ‖U^[m] z‖ = ‖z‖ := by
    intro U m
    induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [Function.iterate_succ_apply', U.norm_map, ih]
  have hiter_sub : ∀ (U : H →ₗᵢ[ℝ] H) (m : ℕ) (a b : H), U^[m] (a - b) = U^[m] a - U^[m] b := by
    intro U m
    induction m with
    | zero => intro a b; rfl
    | succ m ih => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]
  have hcomm_iter : ∀ (j : ℕ) (z : H), U₃^[j] (U₂ z) = U₂ (U₃^[j] z) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, ← hcomm, Function.iterate_succ_apply']
  have hbd : ∀ N : ℕ, 0 < N →
      ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y))‖ ≤
        (2 * ‖y‖) / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Finset.sum_comm]
    have hinner : ∀ j : ℕ,
        ‖∑ i ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y))‖ ≤ 2 * ‖y‖ := by
      intro j
      have htelesc : ∑ i ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y)) =
          U₃^[j] y - U₂^[N] (U₃^[j] y) := by
        have hstep : ∀ i : ℕ, U₂^[i] (U₃^[j] (y - U₂ y)) =
            U₂^[i] (U₃^[j] y) - U₂^[i + 1] (U₃^[j] y) := by
          intro i
          rw [hiter_sub U₃, hiter_sub U₂, hcomm_iter j y, ← Function.iterate_succ_apply]
        simp_rw [hstep]
        have htel := Finset.sum_range_sub' (fun i => U₂^[i] (U₃^[j] y)) N
        simpa using htel
      rw [htelesc]
      calc
        ‖U₃^[j] y - U₂^[N] (U₃^[j] y)‖ ≤ ‖U₃^[j] y‖ + ‖U₂^[N] (U₃^[j] y)‖ := norm_sub_le _ _
        _ = ‖y‖ + ‖y‖ := by rw [hiter_norm U₂ N, hiter_norm U₃ j]
        _ = 2 * ‖y‖ := by ring
    have hsum_le : ‖∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y))‖ ≤
        (N : ℝ) * (2 * ‖y‖) := by
      calc
        ‖∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y))‖
            ≤ ∑ j ∈ Finset.range N, ‖∑ i ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range N, (2 * ‖y‖) := Finset.sum_le_sum fun j _ => hinner j
        _ = (N : ℝ) * (2 * ‖y‖) := by simp
    calc
      ((N : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y))‖
          ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (2 * ‖y‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * ‖y‖) / (N : ℝ) := by field_simp [hNpos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * ‖y‖) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  rw [dist_zero_right]
  calc
    ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₂ y))‖
        ≤ (2 * ‖y‖) / (N : ℝ) := hbd N hNpos
    _ < ε := by
      rw [div_lt_iff₀ hNR]
      have hgt : (2 * ‖y‖) / ε < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
      have hmul := (div_lt_iff₀ hε).mp hgt
      linarith

private lemma cesaro2D_tendsto_coboundary_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U₂ U₃ : H →ₗᵢ[ℝ] H) (y : H) :
    Filter.Tendsto
      (fun N : ℕ => (((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y)))
      Filter.atTop (nhds 0) := by
  have hiter_norm : ∀ (U : H →ₗᵢ[ℝ] H) (m : ℕ) (z : H), ‖U^[m] z‖ = ‖z‖ := by
    intro U m
    induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [Function.iterate_succ_apply', U.norm_map, ih]
  have hiter_sub : ∀ (U : H →ₗᵢ[ℝ] H) (m : ℕ) (a b : H), U^[m] (a - b) = U^[m] a - U^[m] b := by
    intro U m
    induction m with
    | zero => intro a b; rfl
    | succ m ih => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]
  have hbd : ∀ N : ℕ, 0 < N →
      ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y))‖ ≤
        (2 * ‖y‖) / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinner : ∀ i : ℕ,
        ‖∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y))‖ ≤ 2 * ‖y‖ := by
      intro i
      have htelesc : ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y)) =
          U₂^[i] y - U₂^[i] (U₃^[N] y) := by
        have hstep : ∀ j : ℕ, U₂^[i] (U₃^[j] (y - U₃ y)) =
            U₂^[i] (U₃^[j] y) - U₂^[i] (U₃^[j + 1] y) := by
          intro j
          rw [hiter_sub U₃, hiter_sub U₂, ← Function.iterate_succ_apply]
        simp_rw [hstep]
        have htel := Finset.sum_range_sub' (fun j => U₂^[i] (U₃^[j] y)) N
        simpa using htel
      rw [htelesc]
      calc
        ‖U₂^[i] y - U₂^[i] (U₃^[N] y)‖ ≤ ‖U₂^[i] y‖ + ‖U₂^[i] (U₃^[N] y)‖ := norm_sub_le _ _
        _ = ‖y‖ + ‖y‖ := by rw [hiter_norm U₂ i, hiter_norm U₂ i, hiter_norm U₃ N]
        _ = 2 * ‖y‖ := by ring
    have hsum_le : ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y))‖ ≤
        (N : ℝ) * (2 * ‖y‖) := by
      calc
        ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y))‖
            ≤ ∑ i ∈ Finset.range N, ‖∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range N, (2 * ‖y‖) := Finset.sum_le_sum fun i _ => hinner i
        _ = (N : ℝ) * (2 * ‖y‖) := by simp
    calc
      ((N : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y))‖
          ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (2 * ‖y‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 * ‖y‖) / (N : ℝ) := by field_simp [hNpos.ne']
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * ‖y‖) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  rw [dist_zero_right]
  calc
    ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (y - U₃ y))‖
        ≤ (2 * ‖y‖) / (N : ℝ) := hbd N hNpos
    _ < ε := by
      rw [div_lt_iff₀ hNR]
      have hgt : (2 * ‖y‖) / ε < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
      have hmul := (div_lt_iff₀ hε).mp hgt
      linarith

private lemma ae_const_of_joint_invariant (ν : Measure Circle1) [IsProbabilityMeasure ν]
    (hν₂ : MeasurePreserving (mulBy 2) ν ν) (hν₃ : MeasurePreserving (mulBy 3) ν ν)
    (hjoint : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      ν A = 0 ∨ ν Aᶜ = 0)
    (g : Circle1 → ℝ) (hg_meas : Measurable g)
    (h2 : g ∘ mulBy 2 =ᵐ[ν] g) (h3 : g ∘ mulBy 3 =ᵐ[ν] g) :
    ∃ c : ℝ, g =ᵐ[ν] fun _ => c := by
  have hdich : ∀ t : ℝ, ν {x : Circle1 | g x ≤ t} = 0 ∨ ν ({x : Circle1 | g x ≤ t})ᶜ = 0 := by
    intro t
    have hE_meas : MeasurableSet {x : Circle1 | g x ≤ t} :=
      hg_meas measurableSet_Iic
    have hE2 : mulBy 2 ⁻¹' {x : Circle1 | g x ≤ t} =ᵐ[ν] {x : Circle1 | g x ≤ t} := by
      filter_upwards [h2] with x hx
      change (g (mulBy 2 x) ≤ t) = (g x ≤ t)
      rw [show g (mulBy 2 x) = g x from hx]
    have hE3 : mulBy 3 ⁻¹' {x : Circle1 | g x ≤ t} =ᵐ[ν] {x : Circle1 | g x ≤ t} := by
      filter_upwards [h3] with x hx
      change (g (mulBy 3 x) ≤ t) = (g x ≤ t)
      rw [show g (mulBy 3 x) = g x from hx]
    exact OMA.R_wp_furstenberg_R1_H2_R1.ae_joint_of_strict mulBy_comm ν hν₂ hν₃ hjoint _ hE_meas hE2 hE3
  let S : Set ℝ := {t : ℝ | ν ({x : Circle1 | g x ≤ t})ᶜ = 0}
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hall0 : ∀ n : ℕ, ν {x : Circle1 | g x ≤ (n : ℝ)} = 0 := by
      intro n
      have hnot : (n : ℝ) ∉ S := by rw [hne]; exact Set.notMem_empty _
      exact (hdich (n : ℝ)).resolve_right hnot
    have hunion : (⋃ n : ℕ, {x : Circle1 | g x ≤ (n : ℝ)}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (g x)
      exact ⟨n, hn⟩
    have h0 : ν Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hall0
    rw [measure_univ] at h0
    exact one_ne_zero h0
  have hS_bdd : BddBelow S := by
    have hex : ∃ n : ℕ, ν {x : Circle1 | g x ≤ -(n : ℝ)} = 0 := by
      by_contra hall
      push Not at hall
      have hallc : ∀ n : ℕ, ν ({x : Circle1 | g x ≤ -(n : ℝ)})ᶜ = 0 := fun n =>
        (hdich (-(n : ℝ))).resolve_left (hall n)
      have hunion : (⋃ n : ℕ, ({x : Circle1 | g x ≤ -(n : ℝ)})ᶜ) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt (-g x)
        exact ⟨n, by linarith⟩
      have h0 : ν Set.univ = 0 := by
        rw [← hunion]
        exact measure_iUnion_null hallc
      rw [measure_univ] at h0
      exact one_ne_zero h0
    obtain ⟨n, hn0⟩ := hex
    refine ⟨-(n : ℝ), fun t ht => ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : {x : Circle1 | g x ≤ t} ⊆ {x : Circle1 | g x ≤ -(n : ℝ)} :=
      fun x hx => le_trans hx hlt.le
    have h1 : ν {x : Circle1 | g x ≤ t} = 0 := measure_mono_null hsub hn0
    have h2' : ν ({x : Circle1 | g x ≤ t})ᶜ = 0 := ht
    have huniv : ν Set.univ = 0 := by
      rw [← Set.union_compl_self {x : Circle1 | g x ≤ t}]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2']; simp)) bot_le
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  let c : ℝ := sInf S
  have hgt_null : ν {x : Circle1 | c < g x} = 0 := by
    have hsub : {x : Circle1 | c < g x} ⊆ ⋃ k : ℕ, ({x : Circle1 | g x ≤ c + 1 / ((k : ℝ) + 1)})ᶜ := by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (g x - c))
      refine ⟨k, ?_⟩
      have hpos : 0 < g x - c := sub_pos.mpr hx
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlt : 1 / (g x - c) < (k : ℝ) + 1 := lt_trans hk (by linarith)
      have hdiv : 1 / ((k : ℝ) + 1) < g x - c := by
        rw [div_lt_iff₀ hk1]
        have := (div_lt_iff₀ hpos).mp hlt
        linarith
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨t, htS, htc⟩ := Real.lt_sInf_add_pos hS_ne hpos
    have hsubc : ({x : Circle1 | g x ≤ c + 1 / ((k : ℝ) + 1)})ᶜ ⊆ ({x : Circle1 | g x ≤ t})ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      linarith
    exact measure_mono_null hsubc htS
  have hlt_null : ν {x : Circle1 | g x < c} = 0 := by
    have hsub : {x : Circle1 | g x < c} ⊆ ⋃ k : ℕ, {x : Circle1 | g x ≤ c - 1 / ((k : ℝ) + 1)} := by
      intro x hx
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (c - g x))
      refine ⟨k, ?_⟩
      have hpos : 0 < c - g x := sub_pos.mpr hx
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlt : 1 / (c - g x) < (k : ℝ) + 1 := lt_trans hk (by linarith)
      have hdiv : 1 / ((k : ℝ) + 1) < c - g x := by
        rw [div_lt_iff₀ hk1]
        have := (div_lt_iff₀ hpos).mp hlt
        linarith
      linarith
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have hnot : c - 1 / ((k : ℝ) + 1) ∉ S := by
      intro hmem
      have hle : c ≤ c - 1 / ((k : ℝ) + 1) := csInf_le hS_bdd hmem
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    exact (hdich (c - 1 / ((k : ℝ) + 1))).resolve_right hnot
  refine ⟨c, ?_⟩
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  have hsub : {x : Circle1 | ¬ g x = c} ⊆ {x : Circle1 | g x < c} ∪ {x : Circle1 | c < g x} := by
    intro x hx
    rcases lt_trichotomy (g x) c with h | h | h
    · exact Or.inl h
    · exact False.elim (hx h)
    · exact Or.inr h
  exact measure_mono_null hsub (measure_union_null hlt_null hgt_null)

private lemma eq_of_ac_of_joint_ergodic (μ ν : Measure Circle1)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ₂ : MeasurePreserving (mulBy 2) μ μ) (hμ₃ : MeasurePreserving (mulBy 3) μ μ)
    (hν₂ : MeasurePreserving (mulBy 2) ν ν) (hν₃ : MeasurePreserving (mulBy 3) ν ν)
    (hjointν : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      ν A = 0 ∨ ν Aᶜ = 0)
    (hac : Measure.AbsolutelyContinuous μ ν) :
    μ = ν := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let U₂ : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν := Lp.compMeasurePreservingₗᵢ ℝ (mulBy 2) hν₂
  let U₃ : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν := Lp.compMeasurePreservingₗᵢ ℝ (mulBy 3) hν₃
  have hU_comm : ∀ z : Lp ℝ 2 ν, U₂ (U₃ z) = U₃ (U₂ z) := by
    intro z
    apply Lp.ext
    have h1 : (U₂ (U₃ z) : Circle1 → ℝ) =ᵐ[ν] (U₃ z : Circle1 → ℝ) ∘ mulBy 2 :=
      Lp.coeFn_compMeasurePreserving (U₃ z) hν₂
    have h2 : (U₃ z : Circle1 → ℝ) =ᵐ[ν] (z : Circle1 → ℝ) ∘ mulBy 3 :=
      Lp.coeFn_compMeasurePreserving z hν₃
    have h12 : (U₂ (U₃ z) : Circle1 → ℝ) =ᵐ[ν] (z : Circle1 → ℝ) ∘ (mulBy 3 ∘ mulBy 2) :=
      h1.trans (hν₂.quasiMeasurePreserving.ae_eq_comp h2)
    have h3 : (U₃ (U₂ z) : Circle1 → ℝ) =ᵐ[ν] (U₂ z : Circle1 → ℝ) ∘ mulBy 3 :=
      Lp.coeFn_compMeasurePreserving (U₂ z) hν₃
    have h4 : (U₂ z : Circle1 → ℝ) =ᵐ[ν] (z : Circle1 → ℝ) ∘ mulBy 2 :=
      Lp.coeFn_compMeasurePreserving z hν₂
    have h34 : (U₃ (U₂ z) : Circle1 → ℝ) =ᵐ[ν] (z : Circle1 → ℝ) ∘ (mulBy 2 ∘ mulBy 3) :=
      h3.trans (hν₃.quasiMeasurePreserving.ae_eq_comp h4)
    have hcomp : mulBy 3 ∘ mulBy 2 = mulBy 2 ∘ mulBy 3 := by
      ext x
      exact (mulBy_comm x).symm
    rw [hcomp] at h12
    exact h12.trans h34.symm
  let M : Submodule ℝ (Lp ℝ 2 ν) :=
    Submodule.span ℝ (Set.range (fun h : Lp ℝ 2 ν => h - U₂ h) ∪
      Set.range (fun h : Lp ℝ 2 ν => h - U₃ h))
  let K : Submodule ℝ (Lp ℝ 2 ν) := M.topologicalClosure
  have : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  have hcesaro_M : ∀ w ∈ M,
      Filter.Tendsto
        (fun N : ℕ => (((N : ℝ) ^ 2)⁻¹ : ℝ) •
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] w))
        Filter.atTop (nhds 0) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact cesaro2D_tendsto_coboundary_left U₂ U₃ hU_comm y
      · exact cesaro2D_tendsto_coboundary_right U₂ U₃ y
    · have h0 : ∀ N : ℕ,
          (((N : ℝ) ^ 2)⁻¹ : ℝ) •
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (0 : Lp ℝ 2 ν)) = 0 := by
        intro N
        have hz : ∀ (U : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν) (m : ℕ), U^[m] 0 = 0 := by
          intro U m
          induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
        simp [hz]
      simp_rw [h0]
      exact tendsto_const_nhds
    · intro a b _ _ ha hb
      simp_rw [cesaro2D_add]
      simpa using ha.add hb
    · intro c a _ ha
      simp_rw [cesaro2D_smul]
      simpa using ha.const_smul c
  have hcesaro_K : ∀ w ∈ K,
      Filter.Tendsto
        (fun N : ℕ => (((N : ℝ) ^ 2)⁻¹ : ℝ) •
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] w))
        Filter.atTop (nhds 0) := by
    intro w hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hmM, hdist⟩ := Metric.mem_closure_iff.mp hw (ε / 2) (by positivity)
    have hmt := (Metric.tendsto_atTop.mp (hcesaro_M m hmM)) (ε / 2) (by positivity)
    obtain ⟨N₀, hN₀⟩ := hmt
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hdiff : (((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] w) =
      ((((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (w - m))) +
      ((((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] m)) := by
      rw [← cesaro2D_add, sub_add_cancel]
    rw [hdiff]
    have h1 : ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (w - m))‖ ≤ ‖w - m‖ :=
      cesaro2D_norm_le U₂ U₃ N (w - m)
    have h2 : ‖w - m‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
    have h3 : ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] m)‖ < ε / 2 := by
      simpa [dist_zero_right] using hN₀ N hN
    calc
      ‖((((N : ℝ) ^ 2)⁻¹ : ℝ) •
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (w - m))) +
          ((((N : ℝ) ^ 2)⁻¹ : ℝ) •
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] m))‖
          ≤ ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
              ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] (w - m))‖ +
            ‖(((N : ℝ) ^ 2)⁻¹ : ℝ) •
              ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] m)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) h3
      _ = ε := add_halves ε
  have horth_fix : ∀ v ∈ Kᗮ, U₂ v = v ∧ U₃ v = v := by
    intro v hv
    have hsub : M ≤ K := Submodule.le_topologicalClosure M
    have hfix : ∀ (U : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν),
        (v - U v ∈ M) → U v = v := by
      intro U hmem
      have hmemK : v - U v ∈ K := hsub hmem
      have h0 : inner ℝ (v - U v) v = 0 := (Submodule.mem_orthogonal K v).mp hv (v - U v) hmemK
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
      have hinner_eq : inner ℝ (U v) v = ‖v‖ ^ 2 := by linarith
      have hsq : ‖U v - v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, U.norm_map, hinner_eq]
        ring
      have hnorm0 : ‖U v - v‖ = 0 := by nlinarith [norm_nonneg (U v - v)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    refine ⟨hfix U₂ (Submodule.subset_span (Or.inl ⟨v, rfl⟩)),
      hfix U₃ (Submodule.subset_span (Or.inr ⟨v, rfl⟩))⟩
  let oneLp : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  have hone_fix : U₂ oneLp = oneLp ∧ U₃ oneLp = oneLp := by
    have h2 : (oneLp : Circle1 → ℝ) =ᵐ[ν] fun _ => (1 : ℝ) :=
      MemLp.coeFn_toLp (memLp_const (p := 2) (μ := ν) (1 : ℝ))
    constructor
    · apply Lp.ext
      have h1 : (U₂ oneLp : Circle1 → ℝ) =ᵐ[ν] (oneLp : Circle1 → ℝ) ∘ mulBy 2 :=
        Lp.coeFn_compMeasurePreserving oneLp hν₂
      filter_upwards [h1, hν₂.quasiMeasurePreserving.ae_eq_comp h2, h2] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      rfl
    · apply Lp.ext
      have h1 : (U₃ oneLp : Circle1 → ℝ) =ᵐ[ν] (oneLp : Circle1 → ℝ) ∘ mulBy 3 :=
        Lp.coeFn_compMeasurePreserving oneLp hν₃
      filter_upwards [h1, hν₃.quasiMeasurePreserving.ae_eq_comp h2, h2] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      rfl
  have hone_orth : oneLp ∈ Kᗮ := by
    have hM_orth : oneLp ∈ Mᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
        · rw [inner_sub_left, ← U₂.inner_map_map y oneLp, hone_fix.1, sub_self]
        · rw [inner_sub_left, ← U₃.inner_map_map y oneLp, hone_fix.2, sub_self]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hcont : Continuous (fun z : Lp ℝ 2 ν => inner ℝ z oneLp) :=
      continuous_id.inner continuous_const
    have hclosed : IsClosed {z : Lp ℝ 2 ν | inner ℝ z oneLp = 0} :=
      isClosed_eq hcont continuous_const
    have hsub : (M : Set (Lp ℝ 2 ν)) ⊆ {z : Lp ℝ 2 ν | inner ℝ z oneLp = 0} :=
      fun z hz => (Submodule.mem_orthogonal M oneLp).mp hM_orth z hz
    exact closure_minimal hsub hclosed hu
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  let fC : C(Circle1, ℝ) := f.toContinuousMap
  let fLp : Lp ℝ 2 ν := (fC.memLp ν ℝ).toLp fC
  obtain ⟨w, hwK, v, hvK, hdecomp⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) fLp
  obtain ⟨hv2, hv3⟩ := horth_fix v hvK
  have hcesaro_v : ∀ N : ℕ, 0 < N →
      (((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] v) = v := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hfix_iter : ∀ (U : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν) (hU : U v = v) (m : ℕ), U^[m] v = v := by
      intro U hU m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hU]
    simp_rw [hfix_iter U₃ hv3, hfix_iter U₂ hv2, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h1 : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (N : ℝ)) = 1 := by field_simp [hNpos.ne']
    rw [h1, one_smul]
  have htend_Lp : Filter.Tendsto
      (fun N : ℕ => (((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] fLp))
      Filter.atTop (nhds v) := by
    have htw := hcesaro_K w hwK
    have hadd : Filter.Tendsto
        (fun N : ℕ => ((((N : ℝ) ^ 2)⁻¹ : ℝ) •
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] w)) + v)
        Filter.atTop (nhds (0 + v)) := htw.add tendsto_const_nhds
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    rw [hdecomp, cesaro2D_add, hcesaro_v N hN]
  have hv_ae_const : ∃ c : ℝ, (v : Circle1 → ℝ) =ᵐ[ν] fun _ => c := by
    let g : Circle1 → ℝ := (Lp.aestronglyMeasurable v).mk v
    have hgv : (v : Circle1 → ℝ) =ᵐ[ν] g := (Lp.aestronglyMeasurable v).ae_eq_mk
    have hg_meas : Measurable g := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hg2 : g ∘ mulBy 2 =ᵐ[ν] g := by
      have h1 : (U₂ v : Circle1 → ℝ) =ᵐ[ν] (v : Circle1 → ℝ) ∘ mulBy 2 :=
        Lp.coeFn_compMeasurePreserving v hν₂
      rw [hv2] at h1
      exact (hν₂.quasiMeasurePreserving.ae_eq_comp hgv).symm.trans (h1.symm.trans hgv)
    have hg3 : g ∘ mulBy 3 =ᵐ[ν] g := by
      have h1 : (U₃ v : Circle1 → ℝ) =ᵐ[ν] (v : Circle1 → ℝ) ∘ mulBy 3 :=
        Lp.coeFn_compMeasurePreserving v hν₃
      rw [hv3] at h1
      exact (hν₃.quasiMeasurePreserving.ae_eq_comp hgv).symm.trans (h1.symm.trans hgv)
    obtain ⟨c, hc⟩ := ae_const_of_joint_invariant ν hν₂ hν₃ hjointν g hg_meas hg2 hg3
    exact ⟨c, hgv.trans hc⟩
  obtain ⟨c, hvc⟩ := hv_ae_const
  have hc_eq : c = ∫ x : Circle1, f x ∂ν := by
    have hinner1 : inner ℝ fLp oneLp = ∫ x : Circle1, f x ∂ν := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (fC.memLp (p := 2) ν ℝ),
        MemLp.coeFn_toLp (memLp_const (p := 2) (μ := ν) (1 : ℝ))] with x hx1 hx2
      rw [hx1, hx2]
      simp [fC]
    have hinner2 : inner ℝ v oneLp = c := by
      rw [L2.inner_def]
      have hcongr : (∫ x : Circle1, inner ℝ (v x) (oneLp x) ∂ν) = ∫ _x : Circle1, c ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hvc, MemLp.coeFn_toLp (memLp_const (p := 2) (μ := ν) (1 : ℝ))] with x hx1 hx2
        rw [hx1, hx2]
        simp
      rw [hcongr, integral_const, probReal_univ, one_smul]
    have hinnerw : inner ℝ w oneLp = 0 := (Submodule.mem_orthogonal K oneLp).mp hone_orth w hwK
    have hsum_in : inner ℝ fLp oneLp = inner ℝ v oneLp := by
      rw [hdecomp, inner_add_left, hinnerw, zero_add]
    rw [← hinner2, ← hsum_in, hinner1]
  let avg (N : ℕ) (x : Circle1) : ℝ :=
    (((N : ℝ) ^ 2)⁻¹ : ℝ) * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      f ((mulBy 2)^[i] ((mulBy 3)^[j] x))
  have havg_ae : ∀ N : ℕ,
      (((((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] fLp) : Lp ℝ 2 ν) : Circle1 → ℝ) =ᵐ[ν]
      avg N := by
    intro N
    have hterm : ∀ i j : ℕ,
        (U₂^[i] (U₃^[j] fLp) : Circle1 → ℝ) =ᵐ[ν]
          fun x => f ((mulBy 2)^[i] ((mulBy 3)^[j] x)) := by
      intro i j
      have hU2_iter : ∀ (m : ℕ) (z : Lp ℝ 2 ν),
          (U₂^[m] z : Circle1 → ℝ) =ᵐ[ν] (z : Circle1 → ℝ) ∘ (mulBy 2)^[m] := by
        intro m
        induction m with
        | zero => intro z; exact EventuallyEq.rfl
        | succ m ih =>
          intro z
          rw [Function.iterate_succ_apply', Function.iterate_succ]
          have h1 := Lp.coeFn_compMeasurePreserving (U₂^[m] z) hν₂
          have h2 := hν₂.quasiMeasurePreserving.ae_eq_comp (ih z)
          exact h1.trans h2
      have hU3_iter : ∀ (m : ℕ) (z : Lp ℝ 2 ν),
          (U₃^[m] z : Circle1 → ℝ) =ᵐ[ν] (z : Circle1 → ℝ) ∘ (mulBy 3)^[m] := by
        intro m
        induction m with
        | zero => intro z; exact EventuallyEq.rfl
        | succ m ih =>
          intro z
          rw [Function.iterate_succ_apply', Function.iterate_succ]
          have h1 := Lp.coeFn_compMeasurePreserving (U₃^[m] z) hν₃
          have h2 := hν₃.quasiMeasurePreserving.ae_eq_comp (ih z)
          exact h1.trans h2
      have h1 := hU2_iter i (U₃^[j] fLp)
      have h2 := (hν₂.iterate i).quasiMeasurePreserving.ae_eq_comp (hU3_iter j fLp)
      have h3 := ((hν₃.iterate j).comp (hν₂.iterate i)).quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (fC.memLp (p := 2) ν ℝ))
      have hcomm_ij : ∀ x : Circle1,
          (mulBy 3)^[j] ((mulBy 2)^[i] x) = (mulBy 2)^[i] ((mulBy 3)^[j] x) := by
        intro x
        exact (mulBy_comm.symm.iterate_left j).iterate_right i x
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      calc
        (U₂^[i] (U₃^[j] fLp) : Circle1 → ℝ) x = (U₃^[j] fLp : Circle1 → ℝ) ((mulBy 2)^[i] x) := hx1
        _ = (fLp : Circle1 → ℝ) ((mulBy 3)^[j] ((mulBy 2)^[i] x)) := hx2
        _ = fC ((mulBy 3)^[j] ((mulBy 2)^[i] x)) := hx3
        _ = f ((mulBy 2)^[i] ((mulBy 3)^[j] x)) := by rw [hcomm_ij x]; rfl
    have hsum_ae : ∀ (s : Finset ℕ) (F : ℕ → Lp ℝ 2 ν) (G : ℕ → Circle1 → ℝ),
        (∀ k ∈ s, (F k : Circle1 → ℝ) =ᵐ[ν] G k) →
        ((∑ k ∈ s, F k : Lp ℝ 2 ν) : Circle1 → ℝ) =ᵐ[ν] fun x => ∑ k ∈ s, G k x := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro F G _
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℝ 2 ν
      | @insert a s ha ih =>
        intro F G hFG
        have hae1 := Lp.coeFn_add (F a) (∑ k ∈ s, F k)
        have hae2 := hFG a (Finset.mem_insert_self a s)
        have hae3 := ih F G (fun k hk => hFG k (Finset.mem_insert_of_mem hk))
        rw [Finset.sum_insert ha]
        filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
        rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_insert ha]
    have hsmul := Lp.coeFn_smul (((N : ℝ) ^ 2)⁻¹ : ℝ)
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] fLp))
    have houter := hsum_ae (Finset.range N)
      (fun i => ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] fLp))
      (fun i x => ∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x)))
      (fun i _ => hsum_ae (Finset.range N) (fun j => U₂^[i] (U₃^[j] fLp))
        (fun j x => f ((mulBy 2)^[i] ((mulBy 3)^[j] x))) (fun j _ => hterm i j))
    filter_upwards [hsmul, houter] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have havg_cont : ∀ N : ℕ, Continuous (avg N) := by
    intro N
    unfold avg
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    exact f.continuous.comp (((continuous_nsmul 2).iterate i).comp ((continuous_nsmul 3).iterate j))
  have htend_eLp : Filter.Tendsto (fun N : ℕ => eLpNorm (avg N - fun _ => c) 2 ν)
      Filter.atTop (nhds 0) := by
    have hnorm_tend : Filter.Tendsto
        (fun N : ℕ => ‖((((N : ℝ) ^ 2)⁻¹ : ℝ) •
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] fLp)) - v‖)
        Filter.atTop (nhds 0) := by
      simpa [tendsto_iff_norm_sub_tendsto_zero] using htend_Lp
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_tend
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr fun N => ?_
    change ENNReal.ofReal ‖((((N : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] fLp)) - v‖ =
      eLpNorm (avg N - fun _ => c) 2 ν
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
      ((((N : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, U₂^[i] (U₃^[j] fLp)) v,
      havg_ae N, hvc] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2, hx3]
  have htim : TendstoInMeasure ν avg Filter.atTop (fun _ => c) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun N => (havg_cont N).aestronglyMeasurable) aestronglyMeasurable_const htend_eLp
  obtain ⟨ns, hns_mono, hns_aeν⟩ := htim.exists_seq_tendsto_ae
  have hns_aeμ : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => avg (ns k) x) Filter.atTop (nhds c) :=
    hac.ae_le hns_aeν
  have havg_bd : ∀ N : ℕ, ∀ x : Circle1, ‖avg N x‖ ≤ ‖fC‖ := by
    intro N x
    by_cases hN : N = 0
    · subst hN
      simp [avg]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    unfold avg
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x))| ≤
        (N : ℝ) ^ 2 * ‖fC‖ := by
      calc
        |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x))|
            ≤ ∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range N, ‖fC‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            |∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x))|
                ≤ ∑ j ∈ Finset.range N, |f ((mulBy 2)^[i] ((mulBy 3)^[j] x))| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range N, ‖fC‖ := Finset.sum_le_sum fun j _ =>
              ContinuousMap.norm_coe_le_norm fC _
        _ = (N : ℝ) ^ 2 * ‖fC‖ := by simp [sq, mul_assoc]
    calc
      ((N : ℝ) ^ 2)⁻¹ * |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x))|
          ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * ‖fC‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ‖fC‖ := by field_simp [hNpos.ne']
  have hdom : Filter.Tendsto (fun k => ∫ x : Circle1, avg (ns k) x ∂μ)
      Filter.atTop (nhds (∫ _x : Circle1, c ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖fC‖)
      (fun k => (havg_cont (ns k)).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun x => havg_bd (ns k) x) hns_aeμ
  have havg_int_eq : ∀ N : ℕ, 0 < N → (∫ x : Circle1, avg N x ∂μ) = ∫ x : Circle1, f x ∂μ := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    unfold avg
    rw [integral_const_mul]
    have hint_ij : ∀ i j : ℕ, Integrable (fun x : Circle1 => f ((mulBy 2)^[i] ((mulBy 3)^[j] x))) μ :=
      fun i j => (f.continuous.comp (((continuous_nsmul 2).iterate i).comp
        ((continuous_nsmul 3).iterate j))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    have hterm_eq : ∀ i j : ℕ,
        (∫ x : Circle1, f ((mulBy 2)^[i] ((mulBy 3)^[j] x)) ∂μ) = ∫ x : Circle1, f x ∂μ := by
      intro i j
      have hmp : MeasurePreserving ((mulBy 2)^[i] ∘ (mulBy 3)^[j]) μ μ :=
        (hμ₂.iterate i).comp (hμ₃.iterate j)
      have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable f.continuous.aestronglyMeasurable
      rw [hmp.map_eq] at h1
      exact h1.symm
    have hsum_eq : (∑ i ∈ Finset.range N, ∫ x : Circle1,
        ∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x)) ∂μ) =
        (N : ℝ) ^ 2 * ∫ x : Circle1, f x ∂μ := by
      have hinner : ∀ i ∈ Finset.range N,
          (∫ x : Circle1, ∑ j ∈ Finset.range N, f ((mulBy 2)^[i] ((mulBy 3)^[j] x)) ∂μ) =
            (N : ℝ) * ∫ x : Circle1, f x ∂μ := by
        intro i _
        rw [integral_finsetSum _ fun j _ => hint_ij i j]
        simp_rw [hterm_eq]
        simp
      rw [Finset.sum_congr rfl hinner]
      simp [sq, mul_assoc]
    rw [hsum_eq]
    field_simp [hNpos.ne']
  have hconst_tend : Filter.Tendsto (fun k => ∫ x : Circle1, avg (ns k) x ∂μ)
      Filter.atTop (nhds (∫ x : Circle1, f x ∂μ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with k hk
    have hnsk : 0 < ns k := lt_of_le_of_lt (Nat.zero_le (ns 0)) (hns_mono hk)
    exact (havg_int_eq (ns k) hnsk).symm
  have hfinal := tendsto_nhds_unique hconst_tend hdom
  rw [integral_const, probReal_univ, one_smul, hc_eq] at hfinal
  exact hfinal

private lemma invariant_envelope_local {α : Type*} [MeasurableSpace α]
    {f g : α → α} (hfg : Function.Commute f g) (μ ν : Measure α) [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hfν : MeasurePreserving f ν ν) (hgν : MeasurePreserving g ν ν)
    (A : Set α) (hA : MeasurableSet A) :
    ∃ E : Set α, MeasurableSet E ∧ f ⁻¹' E = E ∧ g ⁻¹' E = E ∧
      μ A ≤ μ E ∧ (ν A = 0 → ν E = 0) := by
  let tail (N : ℕ) : Set α := ⋃ i : ℕ, ⋃ j : ℕ, (f^[N + i] ∘ g^[N + j]) ⁻¹' A
  let E := ⋂ N, tail N
  have htail (N : ℕ) : MeasurableSet (tail N) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      hA.preimage (((hf.iterate (N + i)).comp (hg.iterate (N + j))).measurable)
  have hmE : MeasurableSet E := MeasurableSet.iInter htail
  have hmem (x : α) :
      x ∈ E ↔ ∀ N : ℕ, ∃ i j : ℕ, f^[N + i] (g^[N + j] x) ∈ A := by
    simp only [E, tail, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Function.comp_apply]
  have hF : f ⁻¹' E = E := by
    ext x
    simp only [Set.mem_preimage, hmem]
    constructor
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx N
      refine ⟨i + 1, j, ?_⟩
      rwa [show N + (i + 1) = (N + i).succ by omega, Function.iterate_succ_apply,
        hfg.iterate_right (N + j) x]
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx (N + 1)
      refine ⟨i, j + 1, ?_⟩
      rw [← hfg.iterate_right (N + (j + 1)) x, ← Function.iterate_succ_apply]
      rwa [show (N + i).succ = N + 1 + i by omega,
        show N + (j + 1) = N + 1 + j by omega]
  have hG : g ⁻¹' E = E := by
    ext x
    simp only [Set.mem_preimage, hmem]
    constructor
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx N
      refine ⟨i, j + 1, ?_⟩
      rwa [show N + (j + 1) = (N + j).succ by omega, Function.iterate_succ_apply]
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx (N + 1)
      refine ⟨i + 1, j, ?_⟩
      rw [← Function.iterate_succ_apply]
      rwa [show N + (i + 1) = N + 1 + i by omega,
        show (N + j).succ = N + 1 + j by omega]
  have hanti : Antitone tail := by
    intro N M hNM x hx
    simp only [tail, Set.mem_iUnion, Set.mem_preimage, Function.comp_apply] at hx ⊢
    obtain ⟨i, j, hij⟩ := hx
    refine ⟨M - N + i, M - N + j, ?_⟩
    rwa [show N + (M - N + i) = M + i by omega,
      show N + (M - N + j) = M + j by omega]
  have hlower : μ A ≤ μ E := by
    have hm : μ E = ⨅ N, μ (tail N) :=
      hanti.measure_iInter (fun i => (htail i).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
    rw [hm]
    apply le_iInf
    intro N
    calc
      μ A = μ ((f^[N + 0] ∘ g^[N + 0]) ⁻¹' A) :=
        (((hf.iterate _).comp (hg.iterate _)).measure_preimage hA.nullMeasurableSet).symm
      _ ≤ μ (tail N) := measure_mono fun x hx =>
        Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨0, hx⟩⟩
  have hnull (h : ν A = 0) : ν E = 0 := by
    have h0 : ν (tail 0) = 0 := by
      apply measure_iUnion_null
      intro i
      apply measure_iUnion_null
      intro j
      exact (((hfν.iterate _).comp (hgν.iterate _)).measure_preimage hA.nullMeasurableSet).trans h
    exact measure_mono_null (Set.iInter_subset tail 0) h0
  exact ⟨E, hmE, hF, hG, hlower, hnull⟩

private lemma reflection_dichotomy_of_joint_ergodic (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (hjoint : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) :
    Measure.map (fun x : Circle1 => -x) μ = μ ∨
      μ ⟂ₘ Measure.map (fun x : Circle1 => -x) μ := by
  let μNeg := Measure.map (fun x : Circle1 => -x) μ
  have hneg_meas : Measurable (fun x : Circle1 => -x) := continuous_neg.measurable
  have : IsProbabilityMeasure μNeg :=
    Measure.isProbabilityMeasure_map hneg_meas.aemeasurable
  have hmp_neg : ∀ r : ℕ, MeasurePreserving (mulBy r) μ μ →
      MeasurePreserving (mulBy r) μNeg μNeg := by
    intro r hr
    have hmul_meas : Measurable (mulBy r) := (continuous_nsmul r).measurable
    refine ⟨hmul_meas, ?_⟩
    change Measure.map (mulBy r) (Measure.map (fun x : Circle1 => -x) μ) =
      Measure.map (fun x : Circle1 => -x) μ
    rw [Measure.map_map hmul_meas hneg_meas]
    have hcomp : mulBy r ∘ (fun x : Circle1 => -x) = (fun x : Circle1 => -x) ∘ mulBy r := by
      ext x
      exact neg_comm_mulBy r x
    rw [hcomp, ← Measure.map_map hneg_meas hmul_meas, hr.map_eq]
  have hν₂ : MeasurePreserving (mulBy 2) μNeg μNeg := hmp_neg 2 h₂
  have hν₃ : MeasurePreserving (mulBy 3) μNeg μNeg := hmp_neg 3 h₃
  have hjointNeg : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μNeg A = 0 ∨ μNeg Aᶜ = 0 := by
    intro A hA hA2 hA3
    have hpre2 : mulBy 2 ⁻¹' ((fun x : Circle1 => -x) ⁻¹' A) = (fun x : Circle1 => -x) ⁻¹' A := by
      ext x
      simp only [Set.mem_preimage]
      rw [← neg_comm_mulBy 2 x]
      exact Set.ext_iff.mp hA2 (-x)
    have hpre3 : mulBy 3 ⁻¹' ((fun x : Circle1 => -x) ⁻¹' A) = (fun x : Circle1 => -x) ⁻¹' A := by
      ext x
      simp only [Set.mem_preimage]
      rw [← neg_comm_mulBy 3 x]
      exact Set.ext_iff.mp hA3 (-x)
    rcases hjoint _ (hA.preimage hneg_meas) hpre2 hpre3 with h0 | h1
    · left
      rw [Measure.map_apply hneg_meas hA]
      exact h0
    · right
      rw [Measure.map_apply hneg_meas hA.compl]
      exact h1
  by_cases hac : Measure.AbsolutelyContinuous μ μNeg
  · left
    exact (eq_of_ac_of_joint_ergodic μ μNeg h₂ h₃ hν₂ hν₃ hjointNeg hac).symm
  · right
    have hex : ∃ A : Set Circle1, MeasurableSet A ∧ μNeg A = 0 ∧ μ A ≠ 0 := by
      by_contra h
      push Not at h
      exact hac (Measure.AbsolutelyContinuous.mk h)
    obtain ⟨A, hA, hνA, hμA⟩ := hex
    obtain ⟨E, hE, hF, hG, hμE, hνE⟩ :=
      invariant_envelope_local mulBy_comm μ μNeg h₂ h₃ hν₂ hν₃ A hA
    have hEc : μ Eᶜ = 0 :=
      (hjoint E hE hF hG).resolve_left fun hzero => hμA (le_antisymm (hμE.trans_eq hzero) bot_le)
    exact Measure.MutuallySingular.symm ⟨E, hE, hνE hνA, hEc⟩

private lemma fourier_im_eq_zero_of_map_neg_eq (μ : Measure Circle1)
    (hsym : Measure.map (fun x : Circle1 => -x) μ = μ) (n : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ).im = 0 := by
  have hcont : Continuous (fun x : Circle1 => fourier (T := (1 : ℝ)) n x) := (fourier n).continuous
  have h1 : (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) n (-x) ∂μ := by
    conv_lhs => rw [← hsym]
    exact integral_map continuous_neg.measurable.aemeasurable hcont.aestronglyMeasurable
  have h2 : (fun x : Circle1 => fourier (T := (1 : ℝ)) n (-x)) =
      fun x => fourier (T := (1 : ℝ)) (-n) x := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      have hneg : -(r : Circle1) = ((-r : ℝ) : Circle1) := rfl
      rw [hneg, fourier_coe_apply, fourier_coe_apply]
      congr 1
      push_cast
      ring
  rw [h2, integral_fourier_neg] at h1
  have him := congrArg Complex.im h1
  rw [Complex.conj_im] at him
  linarith

private lemma exists_nontrivial_invariant_of_not_ergodic (μ : Measure Circle1)
    [IsProbabilityMeasure μ] (r : ℕ)
    (hr : MeasurePreserving (mulBy r) μ μ) (hne : ¬ Ergodic (mulBy r) μ) :
    ∃ A : Set Circle1, MeasurableSet A ∧ mulBy r ⁻¹' A = A ∧ 0 < μ A ∧ μ A < 1 := by
  by_contra hno
  push Not at hno
  apply hne
  refine ⟨hr, ⟨?_⟩⟩
  intro s hs hpre
  rw [Filter.eventuallyConst_set]
  by_cases h0 : μ s = 0
  · right
    exact MeasureTheory.ae_iff.mpr (by simpa using h0)
  · left
    have hpos : 0 < μ s := pos_iff_ne_zero.mpr h0
    have hge1 : 1 ≤ μ s := hno s hs hpre hpos
    have hle1 : μ s ≤ 1 := by
      calc μ s ≤ μ Set.univ := measure_mono (Set.subset_univ s)
        _ = 1 := measure_univ
    have heq1 : μ s = 1 := le_antisymm hle1 hge1
    have hsc0 : μ sᶜ = 0 := by
      have hadd := measure_add_measure_compl hs (μ := μ)
      rw [heq1, measure_univ] at hadd
      have hadd' : (1 : ENNReal) + μ sᶜ = 1 + 0 := by simpa only [add_zero] using hadd
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd'
    exact MeasureTheory.ae_iff.mpr hsc0

/-- Reflection-symmetric strictly jointly ergodic singular branch with `c₁(μ) = 0`,
purely real Fourier spectrum, higher `{2, 3}`-coprime active harmonic `k > 1` with
syndetic lacunary correlation peaks on `k * (3^d - 2^d)`, and explicit nontrivial
`×2`- and `×3`-invariant measurable partitions. -/
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    (∃ A : Set Circle1, MeasurableSet A ∧ mulBy 2 ⁻¹' A = A ∧ 0 < μ A ∧ μ A < 1) →
    (∃ B : Set Circle1, MeasurableSet B ∧ mulBy 3 ⁻¹' B = B ∧ 0 < μ B ∧ μ B < 1) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    Measure.map (fun x : Circle1 => -x) μ = μ →
    (∀ n : ℤ, (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ).im = 0) →
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (1 : ℤ) x ∂μ) = 0 →
    (∃ k : ℕ, 1 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ‖ ^ 2 →
        ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
          ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re) →
    False

/-- Reflection-singular strictly jointly ergodic singular branch with `c₁(μ) = 0`,
higher `{2, 3}`-coprime active harmonic `k > 1` with syndetic lacunary correlation
peaks on `k * (3^d - 2^d)`, and explicit nontrivial `×2`- and `×3`-invariant
measurable partitions. -/
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    (∃ A : Set Circle1, MeasurableSet A ∧ mulBy 2 ⁻¹' A = A ∧ 0 < μ A ∧ μ A < 1) →
    (∃ B : Set Circle1, MeasurableSet B ∧ mulBy 3 ⁻¹' B = B ∧ 0 < μ B ∧ μ B < 1) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    μ ⟂ₘ Measure.map (fun x : Circle1 => -x) μ →
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (1 : ℤ) x ∂μ) = 0 →
    (∃ k : ℕ, 1 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ‖ ^ 2 →
        ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
          ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re) →
    False

theorem main : H1 → H2 → OMA.R_wp_furstenberg_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 μ hprob h₂ h₃ hjoint hne2 hne3 hatom hsing hc1 hkex
  have : IsProbabilityMeasure μ := hprob
  have hpart2 := exists_nontrivial_invariant_of_not_ergodic μ 2 h₂ hne2
  have hpart3 := exists_nontrivial_invariant_of_not_ergodic μ 3 h₃ hne3
  obtain ⟨k, hk1, hk2, hk3, hkne⟩ := hkex
  have hmode : ∃ k : ℕ, 1 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ‖ ^ 2 →
        ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
          ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re :=
    ⟨k, hk1, hk2, hk3, hkne,
      fun ε hε hlt => syndetic_lacunary_of_fourier_ne_zero μ h₂ h₃ (k : ℤ) ε hε hlt⟩
  rcases reflection_dichotomy_of_joint_ergodic μ h₂ h₃ hjoint with hsym | hasym
  · exact h1 μ hprob h₂ h₃ hjoint hpart2 hpart3 hatom hsing hsym
      (fourier_im_eq_zero_of_map_neg_eq μ hsym) hc1 hmode
  · exact h2 μ hprob h₂ h₃ hjoint hpart2 hpart3 hatom hsing hasym hc1 hmode

end

end OMA.R_wp_furstenberg_R1_H2_R1_H2_R1_H2_R1
