import OMAReductions.R_wp_furstenberg_R3
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.Extreme

/-
Harmonic-ergodic reduction of `wp-furstenberg.R3.H2` (lacunary correlation
obstruction for Furstenberg's ×2 ×3 conjecture).

Author: Xavier Butler (with AI research assistance).

Unconditionally proves:
1. Grand-orbit atomlessness: any jointly `(×2, ×3)`-ergodic invariant
   probability measure not concentrated on a countable set satisfies
   `∀ x : Circle1, μ {x} = 0` (via finiteness of `mulBy (2^a * 3^b)` fibers
   on `AddCircle (1 : ℝ)` and strict invariance of the countable grand orbit).
2. Lebesgue-Haar dichotomy and discharge of `μ = volume`: using cofinal
   invariant envelopes and ergodicity of `mulBy 2` for normalized Haar
   measure (`AddCircle.ergodic_nsmul`), every jointly ergodic invariant
   probability measure satisfies `μ = volume ∨ μ ⟂ₘ volume`, and `μ = volume`
   satisfies the lacunary correlation bound with `a = 0` since `3^d - 2^d > 0`
   for all `d ≥ 1`.
3. Sign symmetry, `{2, 3}`-coprime harmonic stripping, trivial block-length
   (`L = 0`) discharge, and Rajchman/vanishing-correlation discharge along
   `d ↦ ∫ fourier (k * (3^d - 2^d)) x ∂μ`.

Splits the remaining singular atomless non-Rajchman core cleanly into:
- `H1`: individually `×2`-ergodic (`Ergodic (mulBy 2) μ`),
- `H2`: non-`×2`-ergodic, individually `×3`-ergodic (`¬ Ergodic (mulBy 2) μ ∧ Ergodic (mulBy 3) μ`),
- `H3`: strictly jointly ergodic (`¬ Ergodic (mulBy 2) μ ∧ ¬ Ergodic (mulBy 3) μ`).
-/

namespace OMA.R_wp_furstenberg_R3_H2_R1

noncomputable section

open MeasureTheory Set Filter OMA.S_wp_furstenberg

private lemma finite_nsmul_eq_zero (m : ℕ) (hm : 0 < m) :
    Set.Finite {w : Circle1 | m • w = 0} := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have : Fact ((0 : ℝ) < 1) := ⟨h1⟩
  have hsub : {w : Circle1 | m • w = 0} ⊆
      Set.range (fun j : Fin m => (((j : ℕ) : ℝ) / (m : ℝ) : Circle1)) := by
    intro w hw
    have hw' : m • w = 0 := hw
    let r : ℝ := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) w).1
    have hr_lo : 0 ≤ r := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) w).2.1
    have hr_hi : r < 1 := by
      have hlt := (AddCircle.equivIco (1 : ℝ) (0 : ℝ) w).2.2
      simpa using hlt
    have hr_coe : (r : Circle1) = w := by
      exact (AddCircle.equivIco (1 : ℝ) (0 : ℝ)).symm_apply_apply w
    have hmr_zero : (((m : ℝ) * r : ℝ) : Circle1) = 0 := by
      rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul, hr_coe]
      exact hw'
    rw [AddCircle.coe_eq_zero_iff] at hmr_zero
    obtain ⟨z, hz⟩ := hmr_zero
    have hz_eq : (z : ℝ) = (m : ℝ) * r := by
      simpa using hz
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hz_nonneg : (0 : ℤ) ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := by rw [hz_eq]; exact mul_nonneg hmR.le hr_lo
      exact_mod_cast this
    have hz_lt : z < (m : ℤ) := by
      have hlt : (z : ℝ) < (m : ℝ) := by
        rw [hz_eq]
        calc (m : ℝ) * r < (m : ℝ) * 1 := mul_lt_mul_of_pos_left hr_hi hmR
          _ = (m : ℝ) := mul_one _
      exact Int.cast_lt.mp (by simpa using hlt)
    refine ⟨⟨z.toNat, by omega⟩, ?_⟩
    have htoNat : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      have h1z : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
      exact_mod_cast h1z
    rw [← hr_coe]
    dsimp only
    congr 1
    rw [htoNat, hz_eq]
    field_simp [hmR.ne']
  exact (Set.finite_range _).subset hsub

private lemma finite_nsmul_eq (m : ℕ) (hm : 0 < m) (z : Circle1) :
    Set.Finite {y : Circle1 | m • y = z} := by
  by_cases hne : ({y : Circle1 | m • y = z}).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hsub : {y : Circle1 | m • y = z} ⊆
        (fun w : Circle1 => y₀ + w) '' {w : Circle1 | m • w = 0} := by
      intro y hy
      refine ⟨y - y₀, ?_, add_sub_cancel y₀ y⟩
      change m • (y - y₀) = 0
      rw [smul_sub, hy, hy₀, sub_self]
    exact ((finite_nsmul_eq_zero m hm).image _).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

private lemma atomless_of_not_countable_support (μ : Measure Circle1)
    (hjoint : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0)
    (hnc : ¬ ∃ S : Set Circle1, S.Countable ∧ μ Sᶜ = 0) :
    ∀ x : Circle1, μ {x} = 0 := by
  intro x₀
  by_contra hne
  let S : Set Circle1 :=
    ⋃ p : ℕ × ℕ × ℕ × ℕ,
      {y : Circle1 | (2 ^ p.1 * 3 ^ p.2.1) • y = (2 ^ p.2.2.1 * 3 ^ p.2.2.2) • x₀}
  have hS_cnt : S.Countable := by
    refine Set.countable_iUnion fun p => ?_
    have hpos : 0 < 2 ^ p.1 * 3 ^ p.2.1 := by positivity
    exact (finite_nsmul_eq (2 ^ p.1 * 3 ^ p.2.1) hpos _).countable
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  have hS_mem : ∀ y : Circle1,
      y ∈ S ↔ ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀ := by
    intro y
    constructor
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨⟨a, b, c, d⟩, h⟩
      exact ⟨a, b, c, d, h⟩
    · rintro ⟨a, b, c, d, h⟩
      exact Set.mem_iUnion.mpr ⟨(a, b, c, d), h⟩
  have hS2 : mulBy 2 ⁻¹' S = S := by
    ext y
    simp only [Set.mem_preimage, hS_mem, mulBy]
    constructor
    · rintro ⟨a, b, c, d, h⟩
      refine ⟨a + 1, b, c, d, ?_⟩
      rw [pow_succ, mul_right_comm, mul_smul]
      exact h
    · rintro ⟨a, b, c, d, h⟩
      refine ⟨a, b, c + 1, d, ?_⟩
      rw [← mul_smul, mul_comm (2 ^ a * 3 ^ b) 2, mul_smul, h, ← mul_smul]
      congr 1
      ring
  have hS3 : mulBy 3 ⁻¹' S = S := by
    ext y
    simp only [Set.mem_preimage, hS_mem, mulBy]
    constructor
    · rintro ⟨a, b, c, d, h⟩
      refine ⟨a, b + 1, c, d, ?_⟩
      rw [pow_succ, ← mul_assoc, mul_smul]
      exact h
    · rintro ⟨a, b, c, d, h⟩
      refine ⟨a, b, c, d + 1, ?_⟩
      rw [← mul_smul, mul_comm (2 ^ a * 3 ^ b) 3, mul_smul, h, ← mul_smul]
      congr 1
      ring
  have hx₀S : x₀ ∈ S := (hS_mem x₀).mpr ⟨0, 0, 0, 0, by simp⟩
  have hμS : μ S ≠ 0 := by
    intro h0
    have hle : μ {x₀} ≤ μ S := measure_mono (Set.singleton_subset_iff.mpr hx₀S)
    exact hne (le_antisymm (hle.trans h0.le) bot_le)
  have hμSc : μ Sᶜ = 0 := (hjoint S hS_meas hS2 hS3).resolve_left hμS
  exact hnc ⟨S, hS_cnt, hμSc⟩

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

private lemma haar_or_singular_local (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (hjoint : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) :
    μ = volume ∨ μ ⟂ₘ volume := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (volume : Measure Circle1) :=
    ⟨by simpa only [ENNReal.ofReal_one] using AddCircle.measure_univ (1 : ℝ)⟩
  have e₂ : Ergodic (mulBy 2) (volume : Measure Circle1) := AddCircle.ergodic_nsmul (by decide)
  have e₃ : Ergodic (mulBy 3) (volume : Measure Circle1) := AddCircle.ergodic_nsmul (by decide)
  have hcomm : Function.Commute (mulBy 2) (mulBy 3) := fun x => by
    simp only [mulBy, smul_smul]
    rfl
  by_cases hac : Measure.AbsolutelyContinuous μ volume
  · exact Or.inl (e₂.eq_of_absolutelyContinuous h₂ hac)
  · have hex : ∃ A : Set Circle1, MeasurableSet A ∧ (volume : Measure Circle1) A = 0 ∧ μ A ≠ 0 := by
      by_contra h
      push Not at h
      exact hac (Measure.AbsolutelyContinuous.mk h)
    obtain ⟨A, hA, hνA, hμA⟩ := hex
    obtain ⟨E, hE, hF, hG, hμE, hνE⟩ :=
      invariant_envelope_local hcomm μ volume h₂ h₃ e₂.toMeasurePreserving e₃.toMeasurePreserving A hA
    have hEc : μ Eᶜ = 0 :=
      (hjoint E hE hF hG).resolve_left fun hzero => hμA (le_antisymm (hμE.trans_eq hzero) bot_le)
    exact Or.inr (Measure.MutuallySingular.symm ⟨E, hE, hνE hνA, hEc⟩)

private lemma integral_fourier_volume_ne_zero (n : ℤ) (hn : n ≠ 0) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1)) = 0 := by
  set a : Circle1 := (((1 : ℝ) / (2 * (n : ℝ)) : ℝ) : Circle1)
  have hshift : ∀ x : Circle1,
      fourier (T := (1 : ℝ)) n (x + a) = -fourier (T := (1 : ℝ)) n x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      have hadd : (r : Circle1) + a = ((r + 1 / (2 * (n : ℝ)) : ℝ) : Circle1) := rfl
      rw [hadd, fourier_coe_apply, fourier_coe_apply]
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hexp : 2 * Real.pi * Complex.I * (n : ℂ) * ((r + 1 / (2 * (n : ℝ)) : ℝ) : ℂ) / (1 : ℝ) =
          2 * Real.pi * Complex.I * (n : ℂ) * (r : ℂ) / (1 : ℝ) + (Real.pi : ℂ) * Complex.I := by
        push_cast
        field_simp
      rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
  have hinv : (∫ x : Circle1, fourier (T := (1 : ℝ)) n (x + a) ∂(volume : Measure Circle1)) =
      ∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1) :=
    integral_add_right_eq_self (fun x : Circle1 => fourier (T := (1 : ℝ)) n x) a
  have hneg : (∫ x : Circle1, fourier (T := (1 : ℝ)) n (x + a) ∂(volume : Measure Circle1)) =
      -(∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1)) := by
    simp_rw [hshift, integral_neg]
  have h2 : (2 : ℂ) * (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂(volume : Measure Circle1)) = 0 := by
    linear_combination hneg - hinv
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma strip_nat_two_three (m : ℕ) (hm : 0 < m) :
    ∃ a b k : ℕ, 0 < k ∧ ¬ (2 ∣ k) ∧ ¬ (3 ∣ k) ∧ m = k * 2 ^ a * 3 ^ b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h2 : 2 ∣ m
    · rcases h2 with ⟨q, rfl⟩
      have hq_pos : 0 < q := by omega
      obtain ⟨a, b, k, hk0, hk2, hk3, hqeq⟩ := ih q (by omega) hq_pos
      refine ⟨a + 1, b, k, hk0, hk2, hk3, ?_⟩
      rw [hqeq, pow_succ]
      ring
    · by_cases h3 : 3 ∣ m
      · rcases h3 with ⟨q, rfl⟩
        have hq_pos : 0 < q := by omega
        obtain ⟨a, b, k, hk0, hk2, hk3, hqeq⟩ := ih q (by omega) hq_pos
        refine ⟨a, b + 1, k, hk0, hk2, hk3, ?_⟩
        rw [hqeq, pow_succ]
        ring
      · exact ⟨0, 0, m, hm, h2, h3, by simp⟩

private lemma re_integral_fourier_neg (μ : Measure Circle1) (n : ℤ) :
    (∫ x : Circle1, fourier (T := (1 : ℝ)) (-n) x ∂μ).re =
      (∫ x : Circle1, fourier (T := (1 : ℝ)) n x ∂μ).re := by
  have hpt : (fun x : Circle1 => fourier (T := (1 : ℝ)) (-n) x) =
      fun x => starRingEnd ℂ (fourier (T := (1 : ℝ)) n x) := by
    ext x
    simp only [fourier_neg]
  rw [hpt, integral_conj, Complex.conj_re]

private lemma re_le_of_tendsto_zero (f : ℕ → ℂ)
    (ht : Filter.Tendsto f Filter.atTop (nhds 0)) (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L → (f d).re ≤ ε := by
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun d hd _ => ?_⟩
  have hlt := hN d (le_of_lt hd)
  rw [dist_zero_right] at hlt
  exact (Complex.re_le_norm (f d)).trans hlt.le

/-- Individually `×2`-ergodic singular atomless non-Rajchman branch for the
lacunary correlation obstruction along `{2, 3}`-coprime harmonics `k ≥ 1`. -/
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    Ergodic (mulBy 2) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ => ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
        Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

/-- Non-`×2`-ergodic, individually `×3`-ergodic singular atomless non-Rajchman branch
for the lacunary correlation obstruction along `{2, 3}`-coprime harmonics `k ≥ 1`. -/
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    ¬ Ergodic (mulBy 2) μ → Ergodic (mulBy 3) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ => ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
        Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

/-- Strictly jointly ergodic singular atomless non-Rajchman branch for the
lacunary correlation obstruction along `{2, 3}`-coprime harmonics `k ≥ 1`. -/
def H3 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    ¬ Ergodic (mulBy 2) μ → ¬ Ergodic (mulBy 3) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ k : ℕ, 0 < k → ¬ (2 ∣ k) → ¬ (3 ∣ k) →
    ¬ Filter.Tendsto (fun d : ℕ => ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
        Filter.atTop (nhds 0) →
    ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, 1 ≤ L →
      ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε

theorem main : H1 → H2 → H3 → OMA.R_wp_furstenberg_R3.H2 := by
  intro h1 h2 h3 μ hprob h₂ h₃ hjoint hnc k hk ε hε L
  have : IsProbabilityMeasure μ := hprob
  by_cases hL : L = 0
  · refine ⟨0, fun d hd1 hd2 => ?_⟩
    omega
  have hL1 : 1 ≤ L := by omega
  have hatom : ∀ x : Circle1, μ {x} = 0 := atomless_of_not_countable_support μ hjoint hnc
  rcases haar_or_singular_local μ h₂ h₃ hjoint with rfl | hsing
  · refine ⟨0, fun d hd _ => ?_⟩
    have hpow : (2 : ℤ) ^ d < (3 : ℤ) ^ d := by
      exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : d ≠ 0)
    have hne : k * (3 ^ d - 2 ^ d) ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr (ne_of_gt hpow))
    rw [integral_fourier_volume_ne_zero _ hne, Complex.zero_re]
    exact hε.le
  obtain ⟨a₂, b₃, k₀, hk₀_pos, hk₀2, hk₀3, habs⟩ :=
    strip_nat_two_three k.natAbs (Int.natAbs_pos.mpr hk)
  have hre_eq : ∀ d : ℕ,
      (∫ x : Circle1, fourier (T := (1 : ℝ)) (k * (3 ^ d - 2 ^ d)) x ∂μ).re =
        (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k₀ : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re := by
    intro d
    have hstrip : (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k.natAbs : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ) =
        ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k₀ : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ := by
      have hcast : (k.natAbs : ℤ) * (3 ^ d - 2 ^ d) =
          (k₀ : ℤ) * (3 ^ d - 2 ^ d) * 2 ^ a₂ * 3 ^ b₃ := by
        have h1 : (k.natAbs : ℤ) = (k₀ : ℤ) * 2 ^ a₂ * 3 ^ b₃ := by exact_mod_cast habs
        rw [h1]
        ring
      rw [hcast]
      exact OMA.R_wp_furstenberg_R3.stripBoth μ h₂ h₃ ((k₀ : ℤ) * (3 ^ d - 2 ^ d)) a₂ b₃
    rcases Int.natAbs_eq k with hpos | hneg
    · rw [← hstrip]
      congr 2
      ext x
      rw [← hpos]
    · have hk_eq : k * (3 ^ d - 2 ^ d) = -((k.natAbs : ℤ) * (3 ^ d - 2 ^ d)) := by
        nth_rw 1 [hneg]
        ring
      rw [hk_eq, re_integral_fourier_neg, hstrip]
  suffices hgoal : ∃ a : ℕ, ∀ d : ℕ, a < d → d ≤ a + L →
      (∫ x : Circle1, fourier (T := (1 : ℝ)) ((k₀ : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ).re ≤ ε by
    obtain ⟨a, ha⟩ := hgoal
    exact ⟨a, fun d hd1 hd2 => by rw [hre_eq d]; exact ha d hd1 hd2⟩
  by_cases ht : Filter.Tendsto
      (fun d : ℕ => ∫ x : Circle1, fourier (T := (1 : ℝ)) ((k₀ : ℤ) * (3 ^ d - 2 ^ d)) x ∂μ)
      Filter.atTop (nhds 0)
  · exact re_le_of_tendsto_zero _ ht ε hε L
  by_cases he2 : Ergodic (mulBy 2) μ
  · exact h1 μ hprob h₂ h₃ he2 hatom hsing k₀ hk₀_pos hk₀2 hk₀3 ht ε hε L hL1
  · by_cases he3 : Ergodic (mulBy 3) μ
    · exact h2 μ hprob h₂ h₃ he2 he3 hatom hsing k₀ hk₀_pos hk₀2 hk₀3 ht ε hε L hL1
    · exact h3 μ hprob h₂ h₃ hjoint he2 he3 hatom hsing k₀ hk₀_pos hk₀2 hk₀3 ht ε hε L hL1

end

end OMA.R_wp_furstenberg_R3_H2_R1
