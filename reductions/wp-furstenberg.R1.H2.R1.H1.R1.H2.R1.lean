import OMAReductions.R_wp_furstenberg_R1_H2_R1_H1_R1
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.Extreme

/-
Harmonic-ergodic reduction of `wp-furstenberg.R1.H2.R1.H1.R1.H2`
(individually ergodic non-Rajchman singular branch of Furstenberg's ×2 ×3 conjecture).

Author: Xavier Butler (with AI research assistance).

Unconditionally proves:
1. Exact `{2, 3}`-coprime harmonic extraction from the non-Rajchman hypothesis:
   by `mulBy 2`-invariance, `∫ fourier (2^k * n) x ∂μ = ∫ fourier n x ∂μ` is constant
   in `k`, so non-convergence to `0` implies `∫ fourier n x ∂μ ≠ 0`; conjugating and
   stripping factors of `2` and `3` produces an explicit positive `{2, 3}`-coprime
   harmonic `k : ℕ` (`0 < k`, `¬ 2 ∣ k`, `¬ 3 ∣ k`) with `∫ fourier (k : ℤ) x ∂μ ≠ 0`.
2. Quantitative Gram-antichain syndetic lacunary correlation obstruction: for every
   `0 ≤ ε < ‖∫ fourier (k : ℤ) x ∂μ‖ ^ 2`, there exists a uniform gap bound `L : ℕ`
   such that every window `(a, a + L]` contains an exponent `d` with
   `ε < (∫ x, fourier ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re`.
3. Reflection symmetry dichotomy for individually ergodic `(×2, ×3)`-invariant
   probability measures: letting `μ⁻ := Measure.map Neg.neg μ`, either `μ = μ⁻`
   (forcing every Fourier coefficient `∫ fourier n x ∂μ` to be purely real, i.e.
   `(∫ fourier n x ∂μ).im = 0`) or `μ ⟂ₘ μ⁻`.

Splits the remaining non-Rajchman singular core cleanly into:
- `H1`: `×2`-ergodic and reflection-symmetric (`Measure.map Neg.neg μ = μ`, real Fourier spectrum),
- `H2`: `×2`-ergodic and reflection-singular (`μ ⟂ₘ Measure.map Neg.neg μ`),
- `H3`: non-`×2`-ergodic, individually `×3`-ergodic (carrying `{2, 3}`-coprime active mode
  and syndetic lacunary correlation obstruction).
-/

namespace OMA.R_wp_furstenberg_R1_H2_R1_H1_R1_H2_R1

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

private lemma strip_two_three_mode {μ : Measure Circle1}
    (h2 : MeasurePreserving (mulBy 2) μ μ) (h3 : MeasurePreserving (mulBy 3) μ μ) :
    ∀ m : ℕ, 0 < m → (∫ x : Circle1, fourier (T := (1 : ℝ)) (m : ℤ) x ∂μ) ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
        (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hne
    by_cases hdiv2 : 2 ∣ m
    · rcases hdiv2 with ⟨q, rfl⟩
      have hq_pos : 0 < q := by omega
      have hq_ne : (∫ x : Circle1, fourier (T := (1 : ℝ)) (q : ℤ) x ∂μ) ≠ 0 := by
        rw [integral_fourier_mulBy h2 (q : ℤ)]
        simpa [Nat.cast_mul] using hne
      exact ih q (by omega) hq_pos hq_ne
    · by_cases hdiv3 : 3 ∣ m
      · rcases hdiv3 with ⟨q, rfl⟩
        have hq_pos : 0 < q := by omega
        have hq_ne : (∫ x : Circle1, fourier (T := (1 : ℝ)) (q : ℤ) x ∂μ) ≠ 0 := by
          rw [integral_fourier_mulBy h3 (q : ℤ)]
          simpa [Nat.cast_mul] using hne
        exact ih q (by omega) hq_pos hq_ne
      · exact ⟨m, hm, hdiv2, hdiv3, hne⟩

private lemma coprime_mode_of_non_rajchman {μ : Measure Circle1}
    (h2 : MeasurePreserving (mulBy 2) μ μ) (h3 : MeasurePreserving (mulBy 3) μ μ)
    {n : ℤ} (hn0 : n ≠ 0)
    (hnt : ¬ Filter.Tendsto
      (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ)
      Filter.atTop (nhds 0)) :
    ∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 := by
  have hne_n : (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ) ≠ 0 := by
    intro h0
    apply hnt
    have hconst : (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ) =
        fun _ => (0 : ℂ) := by
      ext k
      have heq : (2 : ℤ) ^ k * n = n * ((2 : ℕ) : ℤ) ^ k := by
        push_cast
        ring
      rw [heq, strip_pow μ h2 n k, h0]
    rw [hconst]
    exact tendsto_const_nhds
  have hpos : ∃ m : ℕ, 0 < m ∧ (∫ x : Circle1, fourier (T := (1 : ℝ)) (m : ℤ) x ∂μ) ≠ 0 := by
    by_cases hnonneg : 0 ≤ n
    · refine ⟨n.toNat, by omega, ?_⟩
      simpa [Int.toNat_of_nonneg hnonneg] using hne_n
    · refine ⟨(-n).toNat, by omega, ?_⟩
      have heq : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      rw [heq, integral_fourier_neg]
      intro h0
      exact hne_n (by simpa using congrArg (starRingEnd ℂ) h0)
  obtain ⟨m, hm_pos, hm_ne⟩ := hpos
  exact strip_two_three_mode h2 h3 m hm_pos hm_ne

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

private lemma ergodic_map_neg (μ : Measure Circle1) [IsProbabilityMeasure μ] (r : ℕ)
    (he : Ergodic (mulBy r) μ) :
    Ergodic (mulBy r) (Measure.map (fun x : Circle1 => -x) μ) := by
  have hneg_meas : Measurable (fun x : Circle1 => -x) := continuous_neg.measurable
  have hmul_meas : Measurable (mulBy r) := (continuous_nsmul r).measurable
  have hmp : MeasurePreserving (mulBy r) (Measure.map (fun x : Circle1 => -x) μ)
      (Measure.map (fun x : Circle1 => -x) μ) := by
    refine ⟨hmul_meas, ?_⟩
    rw [Measure.map_map hmul_meas hneg_meas]
    have hcomp : mulBy r ∘ (fun x : Circle1 => -x) = (fun x : Circle1 => -x) ∘ mulBy r := by
      ext x
      exact neg_comm_mulBy r x
    rw [hcomp, ← Measure.map_map hneg_meas hmul_meas, he.map_eq]
  refine ⟨hmp, ⟨?_⟩⟩
  intro s hs hpre
  have hpre' : mulBy r ⁻¹' ((fun x : Circle1 => -x) ⁻¹' s) = (fun x : Circle1 => -x) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage]
    rw [← neg_comm_mulBy r x]
    exact Set.ext_iff.mp hpre (-x)
  rw [Filter.eventuallyConst_set]
  rcases he.ae_empty_or_univ (hs.preimage hneg_meas) hpre' with h0 | h1
  · right
    have hμ0 : Measure.map (fun x : Circle1 => -x) μ s = 0 := by
      rw [Measure.map_apply hneg_meas hs]
      exact MeasureTheory.ae_eq_empty.mp h0
    exact (MeasureTheory.ae_iff.mpr (by simpa using hμ0))
  · left
    have hμc0 : Measure.map (fun x : Circle1 => -x) μ sᶜ = 0 := by
      rw [Measure.map_apply hneg_meas hs.compl]
      exact MeasureTheory.ae_eq_univ.mp h1
    exact MeasureTheory.ae_iff.mpr hμc0

private lemma single_invariant_envelope {α : Type*} [MeasurableSpace α]
    {f : α → α} (μ ν : Measure α) [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν)
    (A : Set α) (hA : MeasurableSet A) :
    ∃ E : Set α, MeasurableSet E ∧ f ⁻¹' E = E ∧ μ A ≤ μ E ∧ (ν A = 0 → ν E = 0) := by
  let tail (N : ℕ) : Set α := ⋃ i : ℕ, f^[N + i] ⁻¹' A
  let E := ⋂ N, tail N
  have htail (N : ℕ) : MeasurableSet (tail N) :=
    MeasurableSet.iUnion fun i => hA.preimage (hf.iterate (N + i)).measurable
  have hmE : MeasurableSet E := MeasurableSet.iInter htail
  have hmem (x : α) : x ∈ E ↔ ∀ N : ℕ, ∃ i : ℕ, f^[N + i] x ∈ A := by
    simp only [E, tail, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
  have hF : f ⁻¹' E = E := by
    ext x
    simp only [Set.mem_preimage, hmem]
    constructor
    · intro hx N
      obtain ⟨i, hi⟩ := hx N
      refine ⟨i + 1, ?_⟩
      rwa [show N + (i + 1) = (N + i).succ by omega, Function.iterate_succ_apply]
    · intro hx N
      obtain ⟨i, hi⟩ := hx (N + 1)
      refine ⟨i, ?_⟩
      rw [← Function.iterate_succ_apply]
      rwa [show (N + i).succ = N + 1 + i by omega]
  have hanti : Antitone tail := by
    intro N M hNM x hx
    simp only [tail, Set.mem_iUnion, Set.mem_preimage] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    refine ⟨M - N + i, ?_⟩
    rwa [show N + (M - N + i) = M + i by omega]
  have hlower : μ A ≤ μ E := by
    have hm : μ E = ⨅ N, μ (tail N) :=
      hanti.measure_iInter (fun i => (htail i).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
    rw [hm]
    apply le_iInf
    intro N
    calc
      μ A = μ (f^[N + 0] ⁻¹' A) := ((hf.iterate _).measure_preimage hA.nullMeasurableSet).symm
      _ ≤ μ (tail N) := measure_mono fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
  have hnull (h : ν A = 0) : ν E = 0 := by
    have h0 : ν (tail 0) = 0 := by
      apply measure_iUnion_null
      intro i
      exact ((hfν.iterate _).measure_preimage hA.nullMeasurableSet).trans h
    exact measure_mono_null (Set.iInter_subset tail 0) h0
  exact ⟨E, hmE, hF, hlower, hnull⟩

private lemma reflection_dichotomy_of_ergodic (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (r : ℕ) (he : Ergodic (mulBy r) μ) :
    Measure.map (fun x : Circle1 => -x) μ = μ ∨
      μ ⟂ₘ Measure.map (fun x : Circle1 => -x) μ := by
  let μNeg := Measure.map (fun x : Circle1 => -x) μ
  have : IsProbabilityMeasure μNeg :=
    Measure.isProbabilityMeasure_map continuous_neg.measurable.aemeasurable
  have heNeg : Ergodic (mulBy r) μNeg := ergodic_map_neg μ r he
  by_cases hac : Measure.AbsolutelyContinuous μ μNeg
  · left
    exact (heNeg.eq_of_absolutelyContinuous he.toMeasurePreserving hac).symm
  · right
    have hex : ∃ A : Set Circle1, MeasurableSet A ∧ μNeg A = 0 ∧ μ A ≠ 0 := by
      by_contra h
      push Not at h
      exact hac (Measure.AbsolutelyContinuous.mk h)
    obtain ⟨A, hA, hνA, hμA⟩ := hex
    obtain ⟨E, hE, hF, hμE, hνE⟩ :=
      single_invariant_envelope μ μNeg he.toMeasurePreserving heNeg.toMeasurePreserving A hA
    have hEc : μ Eᶜ = 0 := by
      rcases he.ae_empty_or_univ hE hF with h0 | h1
      · rw [MeasureTheory.ae_eq_empty] at h0
        exact False.elim (hμA (le_antisymm (hμE.trans_eq h0) bot_le))
      · rwa [MeasureTheory.ae_eq_univ] at h1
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

/-- Reflection-symmetric `×2`-ergodic singular atomless branch carrying an active
`{2, 3}`-coprime Fourier harmonic, purely real Fourier spectrum, and syndetic
lacunary positive correlation peaks. -/
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    Ergodic (mulBy 2) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    Measure.map (fun x : Circle1 => -x) μ = μ →
    (∀ n : ℤ, (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ).im = 0) →
    (∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ‖ ^ 2 →
        ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
          ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re) →
    False

/-- Reflection-singular `×2`-ergodic singular atomless branch carrying an active
`{2, 3}`-coprime Fourier harmonic and syndetic lacunary positive correlation peaks. -/
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    Ergodic (mulBy 2) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    μ ⟂ₘ Measure.map (fun x : Circle1 => -x) μ →
    (∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ‖ ^ 2 →
        ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
          ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re) →
    False

/-- Non-`×2`-ergodic, individually `×3`-ergodic singular atomless branch carrying an
active `{2, 3}`-coprime Fourier harmonic and syndetic lacunary positive correlation peaks. -/
def H3 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    ¬ Ergodic (mulBy 2) μ → Ergodic (mulBy 3) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    (∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ‖ ^ 2 →
        ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
          ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re) →
    False

theorem main : H1 → H2 → H3 → OMA.R_wp_furstenberg_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 μ hprob h₂ h₃ herg hatom hsing hnr
  have : IsProbabilityMeasure μ := hprob
  obtain ⟨n, hn0, hnt2, _⟩ := hnr
  obtain ⟨k, hk0, hk2, hk3, hkne⟩ := coprime_mode_of_non_rajchman h₂ h₃ hn0 hnt2
  have hmode : ∃ k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ) ≠ 0 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ‖∫ x : Circle1, fourier (T := (1 : ℝ)) (k : ℤ) x ∂μ‖ ^ 2 →
        ∃ L : ℕ, ∀ a : ℕ, ∃ d : ℕ, a < d ∧ d ≤ a + L ∧
          ε < (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re :=
    ⟨k, hk0, hk2, hk3, hkne,
      fun ε hε hlt => syndetic_lacunary_of_fourier_ne_zero μ h₂ h₃ (k : ℤ) ε hε hlt⟩
  by_cases he2 : Ergodic (mulBy 2) μ
  · rcases reflection_dichotomy_of_ergodic μ 2 he2 with hsym | hasym
    · exact h1 μ hprob h₂ h₃ he2 hatom hsing hsym
        (fourier_im_eq_zero_of_map_neg_eq μ hsym) hmode
    · exact h2 μ hprob h₂ h₃ he2 hatom hsing hasym hmode
  · have he3 : Ergodic (mulBy 3) μ := herg.resolve_left he2
    exact h3 μ hprob h₂ h₃ he2 he3 hatom hsing hmode

end

end OMA.R_wp_furstenberg_R1_H2_R1_H1_R1_H2_R1
